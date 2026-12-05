module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.CollisionalInvariants

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Nearest-Neighbor Four-Phonon Resonant Map

Defines the effective four-phonon resonant parametrization `nearestNeighborResonantMap` and fourth
resonant wavenumber `nearestNeighborFourthFreq` for the nearest-neighbor dispersion
$\omega_\delta(\xi) = \sqrt{1 - 2\delta \cos \xi}$ (Section 7.2 of Pierre Germain,
Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of oscillator chains*,
`arXiv:2606.01358v1`), under standard Lean axioms. Establishes smoothness of the trigonometric
components on the parameter strip $|\delta| < 1/2$, continuity of `nearestNeighborResonantMap`,
the $\delta = 0$ and $\delta = 1/2$ reductions, four-phonon energy conservation, collisional
invariance of `nearestNeighborDispersion`, and fixed-$\xi_0$ involutivity of
`nearestNeighborFourthFreq`.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped Manifold

namespace Papers.arxiv_2606_01358

local instance instFactTwoPiPosNNResMap : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def liftBiperiodicSnd {E : Type*} (F : ℝ → ℝ → E)
    (h2 : ∀ x₀, Function.Periodic (fun x₂ ↦ F x₀ x₂) (2 * Real.pi))
    (x₀ : ℝ) (η : AddCircle (2 * Real.pi)) : E := (h2 x₀).lift η

private lemma liftBiperiodicSnd_periodic {E : Type*} (F : ℝ → ℝ → E)
    (h1 : ∀ x₂, Function.Periodic (fun x₀ ↦ F x₀ x₂) (2 * Real.pi))
    (h2 : ∀ x₀, Function.Periodic (fun x₂ ↦ F x₀ x₂) (2 * Real.pi))
    (η : AddCircle (2 * Real.pi)) :
    Function.Periodic (fun x₀ ↦ liftBiperiodicSnd F h2 x₀ η) (2 * Real.pi) := fun x₀ ↦ by
  induction η using QuotientAddGroup.induction_on with
  | H x₂ =>
    dsimp only [liftBiperiodicSnd]
    rw [(h2 (x₀ + 2 * Real.pi)).lift_coe, (h2 x₀).lift_coe]; exact h1 x₂ x₀

/-- Lift a $(2\pi, 2\pi)$-biperiodic function $F : \mathbb{R} \to \mathbb{R} \to E$ to
$\mathbb{T} \times \mathbb{T}$. -/
def liftBiperiodic {E : Type*} (F : ℝ → ℝ → E)
    (h1 : ∀ x₂, Function.Periodic (fun x₀ ↦ F x₀ x₂) (2 * Real.pi))
    (h2 : ∀ x₀, Function.Periodic (fun x₂ ↦ F x₀ x₂) (2 * Real.pi))
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : E :=
  (liftBiperiodicSnd_periodic F h1 h2 ξ₂).lift ξ₀

/-- Evaluation of `liftBiperiodic` on quotient representatives. -/
theorem liftBiperiodic_coe {E : Type*} (F : ℝ → ℝ → E)
    (h1 : ∀ x₂, Function.Periodic (fun x₀ ↦ F x₀ x₂) (2 * Real.pi))
    (h2 : ∀ x₀, Function.Periodic (fun x₂ ↦ F x₀ x₂) (2 * Real.pi)) (x₀ x₂ : ℝ) :
    liftBiperiodic F h1 h2 (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)) =
      F x₀ x₂ := by
  dsimp only [liftBiperiodic]; rw [Function.Periodic.lift_coe]; exact (h2 x₀).lift_coe x₂

/-- Continuity on $\mathbb{T} \times \mathbb{T}$ deduced from continuity of the lifted
map on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_uncurry_of_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → E} {F : ℝ → ℝ → E}
    (hcoe : ∀ x₀ x₂ : ℝ,
      f (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)) = F x₀ x₂)
    (hF : Continuous (Function.uncurry F)) : Continuous (Function.uncurry f) := by
  have hcomp : Function.uncurry f ∘
      Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      Function.uncurry F := funext fun ⟨x₀, x₂⟩ ↦ hcoe x₀ x₂
  have hmd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) 0 (Function.uncurry f) := by
    rw [← (AddCircle.isLocalDiffeomorph_prodMap_coe (2 * Real.pi) (2 * Real.pi) 0
      ).contMDiff_comp_iff (AddCircle.prodMap_coe_surjective (2 * Real.pi) (2 * Real.pi)) le_rfl,
      hcomp]
    exact contMDiff_iff_contDiff.mpr (contDiff_zero.mpr hF)
  exact hmd.continuous

/-- Sum of nearest-neighbor frequencies $\omega_\delta(x_0) + \omega_\delta(x_2)$. -/
def nnSumDisp (δ x₀ x₂ : ℝ) : ℝ :=
  nearestNeighborDispersionReal δ x₀ + nearestNeighborDispersionReal δ x₂

theorem nnSumDisp_def (δ x₀ x₂ : ℝ) :
    nnSumDisp δ x₀ x₂ = nearestNeighborDispersionReal δ x₀ + nearestNeighborDispersionReal δ x₂ :=
  by rfl

/-- Radicand entering the midpoint sine of the nearest-neighbor resonant branch. -/
def nnRadicand (δ x₀ x₂ : ℝ) : ℝ :=
  1 + 16 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) / nnSumDisp δ x₀ x₂ ^ 2 -
    64 * δ ^ 2 * Real.cos ((x₀ - x₂) / 2) ^ 2 * Real.sin ((x₀ + x₂) / 2) ^ 2 /
      nnSumDisp δ x₀ x₂ ^ 4

theorem nnRadicand_def (δ x₀ x₂ : ℝ) :
    nnRadicand δ x₀ x₂ =
      1 + 16 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) / nnSumDisp δ x₀ x₂ ^ 2 -
        64 * δ ^ 2 * Real.cos ((x₀ - x₂) / 2) ^ 2 * Real.sin ((x₀ + x₂) / 2) ^ 2 /
          nnSumDisp δ x₀ x₂ ^ 4 := by rfl

/-- Cosine of the midpoint resonant angle $(h_\delta(x_0, x_2) + \bar{h}_\delta(x_0, x_2)) / 2$. -/
def nnMidCos (δ x₀ x₂ : ℝ) : ℝ :=
  8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.sin ((x₀ + x₂) / 2) ^ 2 / nnSumDisp δ x₀ x₂ ^ 2 -
    Real.cos ((x₀ + x₂) / 2)

theorem nnMidCos_def (δ x₀ x₂ : ℝ) :
    nnMidCos δ x₀ x₂ =
      8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.sin ((x₀ + x₂) / 2) ^ 2 / nnSumDisp δ x₀ x₂ ^ 2 -
        Real.cos ((x₀ + x₂) / 2) := by rfl

/-- Sine of the midpoint resonant angle $(h_\delta(x_0, x_2) + \bar{h}_\delta(x_0, x_2)) / 2$. -/
def nnMidSin (δ x₀ x₂ : ℝ) : ℝ :=
  Real.sin ((x₀ + x₂) / 2) * Real.sqrt (nnRadicand δ x₀ x₂)

theorem nnMidSin_def (δ x₀ x₂ : ℝ) :
    nnMidSin δ x₀ x₂ = Real.sin ((x₀ + x₂) / 2) * Real.sqrt (nnRadicand δ x₀ x₂) := by rfl

/-- Real part $\cos h_\delta(x_0, x_2)$ of the unit-circle resonant map. -/
def nnResCos (δ x₀ x₂ : ℝ) : ℝ :=
  nnMidCos δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) + nnMidSin δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2)

theorem nnResCos_def (δ x₀ x₂ : ℝ) :
    nnResCos δ x₀ x₂ =
      nnMidCos δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) + nnMidSin δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2) :=
  by rfl

/-- Imaginary part $\sin h_\delta(x_0, x_2)$ of the unit-circle resonant map. -/
def nnResSin (δ x₀ x₂ : ℝ) : ℝ :=
  nnMidSin δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) - nnMidCos δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2)

theorem nnResSin_def (δ x₀ x₂ : ℝ) :
    nnResSin δ x₀ x₂ =
      nnMidSin δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) - nnMidCos δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2) :=
  by rfl

/-- $2\pi$-periodicity of $(\cos h_\delta, \sin h_\delta)$ in the first wavenumber. -/
theorem nnResonant_periodic_fst (δ x₂ : ℝ) :
    Function.Periodic (fun x₀ ↦ (⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ : ℂ)) (2 * Real.pi) :=
  fun x₀ ↦ by
    have hW : nnSumDisp δ (x₀ + 2 * Real.pi) x₂ = nnSumDisp δ x₀ x₂ := by
      simp [nnSumDisp, nearestNeighborDispersionReal_periodic δ x₀]
    have hu : (x₀ + 2 * Real.pi - x₂) / 2 = (x₀ - x₂) / 2 + Real.pi := by ring
    have hm : (x₀ + 2 * Real.pi + x₂) / 2 = (x₀ + x₂) / 2 + Real.pi := by ring
    have hP : nnRadicand δ (x₀ + 2 * Real.pi) x₂ = nnRadicand δ x₀ x₂ := by
      dsimp [nnRadicand]; rw [hW, hu, hm, Real.cos_add_pi, Real.cos_add_pi, Real.sin_add_pi]; ring
    have hC : nnMidCos δ (x₀ + 2 * Real.pi) x₂ = -nnMidCos δ x₀ x₂ := by
      dsimp [nnMidCos]; rw [hW, hu, hm, Real.cos_add_pi, Real.cos_add_pi, Real.sin_add_pi]; ring
    have hS : nnMidSin δ (x₀ + 2 * Real.pi) x₂ = -nnMidSin δ x₀ x₂ := by
      dsimp [nnMidSin]; rw [hm, hP, Real.sin_add_pi]; ring
    apply Complex.ext <;> dsimp [nnResCos, nnResSin] <;>
      rw [hC, hS, hu, Real.cos_add_pi, Real.sin_add_pi] <;> ring

/-- $2\pi$-periodicity of $(\cos h_\delta, \sin h_\delta)$ in the second wavenumber. -/
theorem nnResonant_periodic_snd (δ x₀ : ℝ) :
    Function.Periodic (fun x₂ ↦ (⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ : ℂ)) (2 * Real.pi) :=
  fun x₂ ↦ by
    have hW : nnSumDisp δ x₀ (x₂ + 2 * Real.pi) = nnSumDisp δ x₀ x₂ := by
      simp [nnSumDisp, nearestNeighborDispersionReal_periodic δ x₂]
    have hu : (x₀ - (x₂ + 2 * Real.pi)) / 2 = (x₀ - x₂) / 2 - Real.pi := by ring
    have hm : (x₀ + (x₂ + 2 * Real.pi)) / 2 = (x₀ + x₂) / 2 + Real.pi := by ring
    have hP : nnRadicand δ x₀ (x₂ + 2 * Real.pi) = nnRadicand δ x₀ x₂ := by
      dsimp [nnRadicand]; rw [hW, hu, hm, Real.cos_sub_pi, Real.cos_add_pi, Real.sin_add_pi]; ring
    have hC : nnMidCos δ x₀ (x₂ + 2 * Real.pi) = -nnMidCos δ x₀ x₂ := by
      dsimp [nnMidCos]; rw [hW, hu, hm, Real.cos_sub_pi, Real.cos_add_pi, Real.sin_add_pi]; ring
    have hS : nnMidSin δ x₀ (x₂ + 2 * Real.pi) = -nnMidSin δ x₀ x₂ := by
      dsimp [nnMidSin]; rw [hm, hP, Real.sin_add_pi]; ring
    apply Complex.ext <;> dsimp [nnResCos, nnResSin] <;>
      rw [hC, hS, hu, Real.cos_sub_pi, Real.sin_sub_pi] <;> ring

/-- Complex coordinate $e^{i h_\delta(\xi_0, \xi_2)}$ on $\mathbb{T} \times \mathbb{T}$. -/
def nearestNeighborResonantComplex (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℂ :=
  liftBiperiodic (fun x₀ x₂ ↦ (⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ : ℂ))
    (nnResonant_periodic_fst δ) (nnResonant_periodic_snd δ) ξ₀ ξ₂

/-- Evaluation of `nearestNeighborResonantComplex` on quotient representatives. -/
theorem nearestNeighborResonantComplex_coe (δ x₀ x₂ : ℝ) :
    nearestNeighborResonantComplex δ (x₀ : AddCircle (2 * Real.pi))
      (x₂ : AddCircle (2 * Real.pi)) = ⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ :=
  liftBiperiodic_coe _ _ _ x₀ x₂

/-- Effective four-phonon resonant parametrization $h_\delta : \mathbb{T} \times \mathbb{T} \to
\mathbb{T}$ for the nearest-neighbor dispersion $\omega_\delta(\xi) = \sqrt{1 - 2\delta \cos \xi}$
(Section 7.2, Theorem 4), coinciding with `fputResonantMap` outside $|\delta| < 1/2$. -/
def nearestNeighborResonantMap (δ : ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  if |δ| < 1 / 2 then
    (Complex.arg (nearestNeighborResonantComplex δ ξ₀ ξ₂) : AddCircle (2 * Real.pi))
  else PhononBoltzmann.fputResonantMap ξ₀ ξ₂

theorem nearestNeighborResonantMap_def (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nearestNeighborResonantMap δ ξ₀ ξ₂ =
      if |δ| < 1 / 2 then
        (Complex.arg (nearestNeighborResonantComplex δ ξ₀ ξ₂) : AddCircle (2 * Real.pi))
      else PhononBoltzmann.fputResonantMap ξ₀ ξ₂ := by rfl

/-- Fourth resonant wavenumber $\bar{h}_\delta(\xi_0, \xi_2) = \xi_0 + h_\delta(\xi_0, \xi_2) -
\xi_2$ (Section 7.2, line 2438). -/
def nearestNeighborFourthFreq (δ : ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  ξ₀ + nearestNeighborResonantMap δ ξ₀ ξ₂ - ξ₂

theorem nearestNeighborFourthFreq_def (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nearestNeighborFourthFreq δ ξ₀ ξ₂ = ξ₀ + nearestNeighborResonantMap δ ξ₀ ξ₂ - ξ₂ := by rfl

private lemma one_sub_two_mul_cos_pos {δ : ℝ} (hδ : |δ| < 1 / 2) (x : ℝ) :
    0 < 1 - 2 * δ * Real.cos x := by
  have hmul : |2 * δ * Real.cos x| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    nlinarith [Real.abs_cos_le_one x, abs_nonneg δ, abs_nonneg (Real.cos x)]
  linarith [(abs_lt.mp hmul).2]

private lemma nnDispReal_pos {δ : ℝ} (hδ : |δ| < 1 / 2) (x : ℝ) :
    0 < nearestNeighborDispersionReal δ x := by
  rw [nearestNeighborDispersionReal_def]; exact Real.sqrt_pos.mpr (one_sub_two_mul_cos_pos hδ x)

private lemma nnSumDisp_pos {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ x₂ : ℝ) :
    0 < nnSumDisp δ x₀ x₂ := add_pos (nnDispReal_pos hδ x₀) (nnDispReal_pos hδ x₂)

private lemma nnDisp_sq_add_sub {δ : ℝ} (hδ : |δ| < 1 / 2) (a b : ℝ) :
    (nearestNeighborDispersionReal δ a ^ 2 + nearestNeighborDispersionReal δ b ^ 2 =
      2 - 4 * δ * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2)) ∧
    (nearestNeighborDispersionReal δ a ^ 2 - nearestNeighborDispersionReal δ b ^ 2 =
      4 * δ * Real.sin ((a - b) / 2) * Real.sin ((a + b) / 2)) ∧
    ((nearestNeighborDispersionReal δ a * nearestNeighborDispersionReal δ b) ^ 2 =
      (2 * δ * Real.cos ((a - b) / 2) - Real.cos ((a + b) / 2)) ^ 2 +
        (1 - 4 * δ ^ 2) * Real.sin ((a + b) / 2) ^ 2) := by
  have ha : nearestNeighborDispersionReal δ a ^ 2 =
      1 - 2 * δ * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2) +
        2 * δ * Real.sin ((a - b) / 2) * Real.sin ((a + b) / 2) := by
    rw [nearestNeighborDispersionReal_def, Real.sq_sqrt (one_sub_two_mul_cos_pos hδ a).le,
      show a = (a + b) / 2 + (a - b) / 2 by ring, Real.cos_add]; ring
  have hb : nearestNeighborDispersionReal δ b ^ 2 =
      1 - 2 * δ * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2) -
        2 * δ * Real.sin ((a - b) / 2) * Real.sin ((a + b) / 2) := by
    rw [nearestNeighborDispersionReal_def, Real.sq_sqrt (one_sub_two_mul_cos_pos hδ b).le,
      show b = (a + b) / 2 - (a - b) / 2 by ring, Real.cos_sub]; ring
  refine ⟨by linarith, by linarith, ?_⟩; rw [mul_pow, ha, hb]
  have hu2 : Real.sin ((a - b) / 2) ^ 2 = 1 - Real.cos ((a - b) / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq ((a - b) / 2)
  have hm2 : Real.sin ((a + b) / 2) ^ 2 = 1 - Real.cos ((a + b) / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq ((a + b) / 2)
  calc (1 - 2 * δ * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2) +
        2 * δ * Real.sin ((a - b) / 2) * Real.sin ((a + b) / 2)) *
      (1 - 2 * δ * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2) -
        2 * δ * Real.sin ((a - b) / 2) * Real.sin ((a + b) / 2))
    _ = (1 - 2 * δ * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2)) ^ 2 -
          4 * δ ^ 2 * Real.sin ((a - b) / 2) ^ 2 * Real.sin ((a + b) / 2) ^ 2 := by ring
    _ = (2 * δ * Real.cos ((a - b) / 2) - Real.cos ((a + b) / 2)) ^ 2 +
          (1 - 4 * δ ^ 2) * Real.sin ((a + b) / 2) ^ 2 := by rw [hu2, hm2]; ring

private lemma nnRadicand_pos {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ x₂ : ℝ) :
    0 < nnRadicand δ x₀ x₂ := by
  obtain ⟨hsum, _, hS_sq⟩ := nnDisp_sq_add_sub hδ x₀ x₂
  set W₁ := nnSumDisp δ x₀ x₂
  set S := nearestNeighborDispersionReal δ x₀ * nearestNeighborDispersionReal δ x₂
  have hW₁ : 0 < W₁ := nnSumDisp_pos hδ x₀ x₂
  have hS_pos : 0 < S := mul_pos (nnDispReal_pos hδ x₀) (nnDispReal_pos hδ x₂)
  have h14 : 0 < 1 - 4 * δ ^ 2 := by have := abs_lt.mp hδ; nlinarith
  have habs_le : |2 * δ * Real.cos ((x₀ - x₂) / 2) - Real.cos ((x₀ + x₂) / 2)| ≤ S := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hS_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin ((x₀ + x₂) / 2))])
  have hle1 : 2 * δ * Real.cos ((x₀ - x₂) / 2) - Real.cos ((x₀ + x₂) / 2) ≤ S :=
    (le_abs_self _).trans habs_le
  have hle2 : Real.cos ((x₀ + x₂) / 2) - 2 * δ * Real.cos ((x₀ - x₂) / 2) ≤ S := by
    linarith [(neg_le_abs (2 * δ * Real.cos ((x₀ - x₂) / 2) - Real.cos ((x₀ + x₂) / 2))).trans
      habs_le]
  have hW₁_sq : W₁ ^ 2 = 2 - 4 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) +
      2 * S := by
    rw [show W₁ ^ 2 = nearestNeighborDispersionReal δ x₀ ^ 2 +
      nearestNeighborDispersionReal δ x₂ ^ 2 + 2 * S by dsimp [W₁, nnSumDisp, S]; ring, hsum]
  have h2δu : |2 * δ * Real.cos ((x₀ - x₂) / 2)| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    nlinarith [Real.abs_cos_le_one ((x₀ - x₂) / 2), abs_nonneg δ,
      abs_nonneg (Real.cos ((x₀ - x₂) / 2))]
  have hF₁ : 0 < W₁ ^ 2 + 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) -
      8 * δ * Real.cos ((x₀ - x₂) / 2) := by
    rw [show W₁ ^ 2 + 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) -
        8 * δ * Real.cos ((x₀ - x₂) / 2) =
      2 * (1 - Real.cos ((x₀ + x₂) / 2)) * (1 - 2 * δ * Real.cos ((x₀ - x₂) / 2)) +
        2 * (S - (2 * δ * Real.cos ((x₀ - x₂) / 2) - Real.cos ((x₀ + x₂) / 2))) by
      rw [hW₁_sq]; ring]
    have hcm : 0 ≤ 1 - Real.cos ((x₀ + x₂) / 2) := by linarith [Real.cos_le_one ((x₀ + x₂) / 2)]
    have hdu : 0 < 1 - 2 * δ * Real.cos ((x₀ - x₂) / 2) := by linarith [(abs_lt.mp h2δu).2]
    rcases eq_or_lt_of_le hcm with hcm0 | hcm_pos
    · rw [← hcm0, mul_zero, zero_mul, zero_add]; linarith [hS_pos]
    · exact add_pos_of_pos_of_nonneg (by positivity) (by linarith)
  have hF₂ : 0 < W₁ ^ 2 + 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) +
      8 * δ * Real.cos ((x₀ - x₂) / 2) := by
    rw [show W₁ ^ 2 + 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) +
        8 * δ * Real.cos ((x₀ - x₂) / 2) =
      2 * (1 + Real.cos ((x₀ + x₂) / 2)) * (1 + 2 * δ * Real.cos ((x₀ - x₂) / 2)) +
        2 * (S - (Real.cos ((x₀ + x₂) / 2) - 2 * δ * Real.cos ((x₀ - x₂) / 2))) by
      rw [hW₁_sq]; ring]
    have hcm : 0 ≤ 1 + Real.cos ((x₀ + x₂) / 2) := by
      linarith [Real.neg_one_le_cos ((x₀ + x₂) / 2)]
    have hdu : 0 < 1 + 2 * δ * Real.cos ((x₀ - x₂) / 2) := by linarith [(abs_lt.mp h2δu).1]
    rcases eq_or_lt_of_le hcm with hcm0 | hcm_pos
    · rw [← hcm0, mul_zero, zero_mul, zero_add]; linarith [hS_pos]
    · exact add_pos_of_pos_of_nonneg (by positivity) (by linarith)
  have hprod : W₁ ^ 4 * nnRadicand δ x₀ x₂ =
      (W₁ ^ 2 + 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) -
        8 * δ * Real.cos ((x₀ - x₂) / 2)) *
      (W₁ ^ 2 + 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) +
        8 * δ * Real.cos ((x₀ - x₂) / 2)) := by
    dsimp only [nnRadicand, W₁]
    field_simp [(nnSumDisp_pos hδ x₀ x₂).ne']
    linear_combination -64 * δ ^ 2 * Real.cos ((x₀ - x₂) / 2) ^ 2 *
      Real.sin_sq_add_cos_sq ((x₀ + x₂) / 2)
  exact (mul_pos_iff_of_pos_left (pow_pos hW₁ 4)).mp (hprod ▸ mul_pos hF₁ hF₂)

private lemma nnMid_sq_sum {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ x₂ : ℝ) :
    nnMidCos δ x₀ x₂ ^ 2 + nnMidSin δ x₀ x₂ ^ 2 = 1 := by
  dsimp only [nnMidCos, nnMidSin]
  rw [mul_pow, Real.sq_sqrt (nnRadicand_pos hδ x₀ x₂).le]; dsimp only [nnRadicand]
  field_simp [(nnSumDisp_pos hδ x₀ x₂).ne']
  linear_combination nnSumDisp δ x₀ x₂ ^ 4 * Real.sin_sq_add_cos_sq ((x₀ + x₂) / 2)

/-- Unit-circle identity $(\cos h_\delta)^2 + (\sin h_\delta)^2 = 1$ on the parameter strip
$|\delta| < 1/2$. -/
theorem nnResonant_sq_sum {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ x₂ : ℝ) :
    nnResCos δ x₀ x₂ ^ 2 + nnResSin δ x₀ x₂ ^ 2 = 1 := by
  dsimp only [nnResCos, nnResSin]
  nlinarith [nnMid_sq_sum hδ x₀ x₂, Real.sin_sq_add_cos_sq ((x₀ - x₂) / 2)]

private lemma coe_eq_coe_of_cos_sin {a b : ℝ}
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) := by
  apply AddCircle.homeomorphCircle'.injective
  rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk]
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]

/-- Equivalence between equality $\theta = \arg z$ in $\mathbb{T}$ and matching cosine and sine
coordinates on the unit circle. -/
theorem coe_eq_arg_iff_cos_sin {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) (θ : ℝ) :
    (θ : AddCircle (2 * Real.pi)) = (Complex.arg z : AddCircle (2 * Real.pi)) ↔
      Real.cos θ = z.re ∧ Real.sin θ = z.im := by
  have hnorm : ‖z‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq, hz, Real.sqrt_one]
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
  have hcos_arg : Real.cos (Complex.arg z) = z.re := by rw [Complex.cos_arg hzne, hnorm, div_one]
  have hsin_arg : Real.sin (Complex.arg z) = z.im := by rw [Complex.sin_arg, hnorm, div_one]
  constructor
  · intro h
    have hexp : Circle.exp θ = Circle.exp (Complex.arg z) := by
      rw [← AddCircle.homeomorphCircle'_apply_mk, ← AddCircle.homeomorphCircle'_apply_mk, h]
    have hval := congrArg Subtype.val hexp
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hval
    have hre := congrArg Complex.re hval; have him := congrArg Complex.im hval
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, Complex.add_im,
      Complex.mul_im, mul_one] at hre him
    exact ⟨hre.trans hcos_arg, him.trans hsin_arg⟩
  · rintro ⟨hc, hs⟩
    exact coe_eq_coe_of_cos_sin (hc.trans hcos_arg.symm) (hs.trans hsin_arg.symm)

private lemma homeomorphCircle'_symm_eq_arg (z : Circle) :
    AddCircle.homeomorphCircle'.symm z = (Complex.arg z.1 : AddCircle (2 * Real.pi)) := by
  apply AddCircle.homeomorphCircle'.injective
  rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
  apply Circle.ext
  have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hzne : z.1 ≠ 0 := norm_ne_zero_iff.mp (hz1 ▸ one_ne_zero)
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, Complex.add_im,
      Complex.mul_im, mul_one, Complex.cos_arg hzne, Complex.sin_arg, hz1, div_one]

/-- Open parameter strip $\{(\delta, x_0, x_2) : \delta \in (-1/2, 1/2)\}$. -/
def nnParamDom : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}

theorem nnParamDom_def :
    nnParamDom = {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} := by rfl

/-- Openness of the parameter domain `nnParamDom`. -/
theorem isOpen_nnParamDom : IsOpen nnParamDom := isOpen_Ioo.preimage continuous_fst

/-- $C^2$ regularity of `nnRadicand`, `nnResCos`, and `nnResSin` on `nnParamDom`. -/
theorem contDiffOn_nnComponents :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnRadicand q.1 q.2.1 q.2.2) nnParamDom ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnResCos q.1 q.2.1 q.2.2) nnParamDom ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnResSin q.1 q.2.1 q.2.2) nnParamDom := by
  have hdisp : ∀ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 2 g →
      ContDiffOn ℝ 2 (fun q ↦ nearestNeighborDispersionReal q.1 (g q)) nnParamDom :=
    fun g hg q hq ↦ by
      simp only [nearestNeighborDispersionReal_def]
      have hpos := one_sub_two_mul_cos_pos (abs_lt.mpr hq) (g q)
      have hin : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ 1 - 2 * p.1 * Real.cos (g p)) q :=
        contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).mul
          ((Real.contDiff_cos.comp hg).contDiffAt))
      exact ((Real.contDiffAt_sqrt hpos.ne').comp q hin).contDiffWithinAt
  have hW : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnSumDisp q.1 q.2.1 q.2.2) nnParamDom :=
    (hdisp (fun q ↦ q.2.1) (contDiff_fst.comp contDiff_snd)).add
      (hdisp (fun q ↦ q.2.2) (contDiff_snd.comp contDiff_snd))
  have hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 - q.2.2) / 2) nnParamDom :=
    (((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)).div_const 2
      ).contDiffOn
  have hm : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 + q.2.2) / 2) nnParamDom :=
    (((contDiff_fst.comp contDiff_snd).add (contDiff_snd.comp contDiff_snd)).div_const 2
      ).contDiffOn
  have hcu := Real.contDiff_cos.comp_contDiffOn hu
  have hsu := Real.contDiff_sin.comp_contDiffOn hu
  have hcm := Real.contDiff_cos.comp_contDiffOn hm
  have hsm := Real.contDiff_sin.comp_contDiffOn hm
  have hδ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.1) nnParamDom := contDiff_fst.contDiffOn
  have hW2 : ∀ q ∈ nnParamDom, nnSumDisp q.1 q.2.1 q.2.2 ^ 2 ≠ 0 :=
    fun q hq ↦ pow_ne_zero 2 (nnSumDisp_pos (abs_lt.mpr hq) q.2.1 q.2.2).ne'
  have hW4 : ∀ q ∈ nnParamDom, nnSumDisp q.1 q.2.1 q.2.2 ^ 4 ≠ 0 :=
    fun q hq ↦ pow_ne_zero 4 (nnSumDisp_pos (abs_lt.mpr hq) q.2.1 q.2.2).ne'
  have hP : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnRadicand q.1 q.2.1 q.2.2) nnParamDom :=
    (contDiffOn_const.add ((((contDiffOn_const.mul hδ).mul hcu).mul hcm).div (hW.pow 2) hW2)).sub
      ((((contDiffOn_const.mul (hδ.pow 2)).mul (hcu.pow 2)).mul (hsm.pow 2)).div (hW.pow 4) hW4)
  have hsqrtP : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt (nnRadicand q.1 q.2.1 q.2.2))
      nnParamDom := fun q hq ↦
    ((Real.contDiffAt_sqrt (nnRadicand_pos (abs_lt.mpr hq) q.2.1 q.2.2).ne').comp q
      (hP.contDiffAt (isOpen_nnParamDom.mem_nhds hq))).contDiffWithinAt
  have hMC : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnMidCos q.1 q.2.1 q.2.2) nnParamDom :=
    ((((contDiffOn_const.mul hδ).mul hcu).mul (hsm.pow 2)).div (hW.pow 2) hW2).sub hcm
  have hMS : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ nnMidSin q.1 q.2.1 q.2.2) nnParamDom :=
    hsm.mul hsqrtP
  exact ⟨hP, (hMC.mul hcu).add (hMS.mul hsu), (hMS.mul hcu).sub (hMC.mul hsu)⟩

/-- Joint continuity of `nearestNeighborResonantMap δ` on $\mathbb{T} \times \mathbb{T}$ for
$|\delta| < 1/2$. -/
theorem continuous_nearestNeighborResonantMap {δ : ℝ} (hδ : |δ| < 1 / 2) :
    Continuous (Function.uncurry (nearestNeighborResonantMap δ)) := by
  have hmem : ∀ p : ℝ × ℝ, (δ, p) ∈ nnParamDom := fun _ ↦ abs_lt.mp hδ
  have hemb : Continuous (fun p : ℝ × ℝ ↦ (δ, p)) := continuous_const.prodMk continuous_id
  have hC_contOn : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nnResCos q.1 q.2.1 q.2.2) nnParamDom :=
    contDiffOn_nnComponents.2.1.continuousOn
  have hS_contOn : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nnResSin q.1 q.2.1 q.2.2) nnParamDom :=
    contDiffOn_nnComponents.2.2.continuousOn
  have hcont_C : Continuous (fun p : ℝ × ℝ ↦ nnResCos δ p.1 p.2) :=
    (hC_contOn.comp_continuous hemb hmem).congr fun _ ↦ rfl
  have hcont_S : Continuous (fun p : ℝ × ℝ ↦ nnResSin δ p.1 p.2) :=
    (hS_contOn.comp_continuous hemb hmem).congr fun _ ↦ rfl
  have hcont_F : Continuous (Function.uncurry
      (fun x₀ x₂ : ℝ ↦ (⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ : ℂ))) := by
    refine ((Complex.continuous_ofReal.comp hcont_C).add
      ((Complex.continuous_ofReal.comp hcont_S).mul
        (continuous_const : Continuous fun _ : ℝ × ℝ ↦ Complex.I))).congr fun ⟨_, _⟩ ↦ ?_
    dsimp only [Function.uncurry]
    apply Complex.ext <;>
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_add, Complex.add_im, Complex.mul_im, mul_one]
  have hcont_Z : Continuous (Function.uncurry (nearestNeighborResonantComplex δ)) :=
    continuous_uncurry_of_coe (nearestNeighborResonantComplex_coe δ) hcont_F
  have hnorm : ∀ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
      nearestNeighborResonantComplex δ p.1 p.2 ∈ Metric.sphere (0 : ℂ) 1 := by
    rintro ⟨ξ₀, ξ₂⟩
    induction ξ₀ using QuotientAddGroup.induction_on with
    | H x₀ =>
      induction ξ₂ using QuotientAddGroup.induction_on with
      | H x₂ =>
        rw [mem_sphere_zero_iff_norm, nearestNeighborResonantComplex_coe,
          Complex.norm_eq_sqrt_sq_add_sq]
        dsimp only; rw [nnResonant_sq_sum hδ x₀ x₂, Real.sqrt_one]
  let zMap : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → Circle :=
    fun p ↦ ⟨nearestNeighborResonantComplex δ p.1 p.2, hnorm p⟩
  have hzMap : Continuous zMap := hcont_Z.subtype_mk hnorm
  refine (AddCircle.homeomorphCircle'.symm.continuous.comp hzMap).congr fun ⟨ξ₀, ξ₂⟩ ↦ ?_
  dsimp only [Function.comp_apply, Function.uncurry]
  rw [homeomorphCircle'_symm_eq_arg (zMap (ξ₀, ξ₂)), nearestNeighborResonantMap_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hδ h]

/-- At $\delta = 0$, the effective nearest-neighbor resonant map reduces to $h_0(\xi_0, \xi_2) =
\pi - \xi_0$ (Section 7.2, line 2463). -/
theorem nearestNeighborResonantMap_zero (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nearestNeighborResonantMap 0 ξ₀ ξ₂ = (Real.pi : AddCircle (2 * Real.pi)) - ξ₀ := by
  induction ξ₀ using QuotientAddGroup.induction_on with
  | H x₀ =>
    induction ξ₂ using QuotientAddGroup.induction_on with
    | H x₂ =>
      have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
      have hz0 : (⟨nnResCos 0 x₀ x₂, nnResSin 0 x₀ x₂⟩ : ℂ).re ^ 2 +
          (⟨nnResCos 0 x₀ x₂, nnResSin 0 x₀ x₂⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum h0 x₀ x₂
      rw [nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
        nearestNeighborResonantComplex_coe, ← QuotientAddGroup.mk_sub, eq_comm,
        coe_eq_arg_iff_cos_sin hz0 (Real.pi - x₀)]
      have hC : nnMidCos 0 x₀ x₂ = -Real.cos ((x₀ + x₂) / 2) := by simp [nnMidCos]
      have hS : nnMidSin 0 x₀ x₂ = Real.sin ((x₀ + x₂) / 2) := by simp [nnMidSin, nnRadicand]
      constructor
      · dsimp [nnResCos]; rw [hC, hS, Real.cos_pi_sub]
        have := Real.cos_add ((x₀ + x₂) / 2) ((x₀ - x₂) / 2)
        rw [show (x₀ + x₂) / 2 + (x₀ - x₂) / 2 = x₀ by ring] at this; linarith
      · dsimp [nnResSin]; rw [hC, hS, Real.sin_pi_sub]
        have := Real.sin_add ((x₀ + x₂) / 2) ((x₀ - x₂) / 2)
        rw [show (x₀ + x₂) / 2 + (x₀ - x₂) / 2 = x₀ by ring] at this; linarith

/-- At $\delta = 1/2$, `nearestNeighborResonantMap` equals `PhononBoltzmann.fputResonantMap`. -/
theorem nearestNeighborResonantMap_half :
    nearestNeighborResonantMap (1 / 2) = PhononBoltzmann.fputResonantMap := by
  ext ξ₀ ξ₂; rw [nearestNeighborResonantMap_def, ite_eq_right_iff.mpr]
  intro h; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h; exact absurd h (lt_irrefl _)

private lemma nnResonant_algebraic_relations {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ x₂ x₁ : ℝ)
    (hcos₁ : Real.cos x₁ = nnResCos δ x₀ x₂) (hsin₁ : Real.sin x₁ = nnResSin δ x₀ x₂) :
    let ω₀ := nearestNeighborDispersionReal δ x₀
    let ω₂ := nearestNeighborDispersionReal δ x₂
    let ω₁ := nearestNeighborDispersionReal δ x₁
    let ω₃ := nearestNeighborDispersionReal δ (x₀ + x₁ - x₂)
    let W₂ := nnSumDisp δ x₀ x₂ * Real.sqrt (nnRadicand δ x₀ x₂)
    let D := ω₀ - ω₂
    2 * (ω₃ ^ 2 + ω₁ ^ 2) = W₂ ^ 2 + D ^ 2 ∧ ω₃ ^ 2 - ω₁ ^ 2 = W₂ * D := by
  intro ω₀ ω₂ ω₁ ω₃ W₂ D
  obtain ⟨hsum₀₂, hdiff₀₂, _⟩ := nnDisp_sq_add_sub hδ x₀ x₂
  have hW₁_pos : 0 < nnSumDisp δ x₀ x₂ := nnSumDisp_pos hδ x₀ x₂
  have hcos₃ : Real.cos (x₀ + x₁ - x₂) =
      nnMidCos δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) -
        nnMidSin δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2) := by
    set u := (x₀ - x₂) / 2
    rw [show x₀ + x₁ - x₂ = x₁ + 2 * u by dsimp [u]; ring, Real.cos_add, hcos₁, hsin₁,
      Real.cos_two_mul', Real.sin_two_mul]
    change (nnMidCos δ x₀ x₂ * Real.cos u + nnMidSin δ x₀ x₂ * Real.sin u) *
        (Real.cos u ^ 2 - Real.sin u ^ 2) -
      (nnMidSin δ x₀ x₂ * Real.cos u - nnMidCos δ x₀ x₂ * Real.sin u) *
        (2 * Real.sin u * Real.cos u) =
      nnMidCos δ x₀ x₂ * Real.cos u - nnMidSin δ x₀ x₂ * Real.sin u
    linear_combination (nnMidCos δ x₀ x₂ * Real.cos u -
      nnMidSin δ x₀ x₂ * Real.sin u) * Real.sin_sq_add_cos_sq u
  have hω₁_sq : ω₁ ^ 2 = 1 - 2 * δ * (nnMidCos δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) +
      nnMidSin δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2)) := by
    dsimp [ω₁]; rw [nearestNeighborDispersionReal_def,
      Real.sq_sqrt (one_sub_two_mul_cos_pos hδ x₁).le, hcos₁]; rfl
  have hω₃_sq : ω₃ ^ 2 = 1 - 2 * δ * (nnMidCos δ x₀ x₂ * Real.cos ((x₀ - x₂) / 2) -
      nnMidSin δ x₀ x₂ * Real.sin ((x₀ - x₂) / 2)) := by
    dsimp [ω₃]; rw [nearestNeighborDispersionReal_def,
      Real.sq_sqrt (one_sub_two_mul_cos_pos hδ (x₀ + x₁ - x₂)).le, hcos₃]
  have hD_mul : nnSumDisp δ x₀ x₂ * D =
      4 * δ * Real.sin ((x₀ - x₂) / 2) * Real.sin ((x₀ + x₂) / 2) := by
    rw [show nnSumDisp δ x₀ x₂ * D = ω₀ ^ 2 - ω₂ ^ 2 by dsimp [nnSumDisp, ω₀, ω₂, D]; ring]
    exact hdiff₀₂
  have hWD_sq : nnSumDisp δ x₀ x₂ ^ 2 + D ^ 2 =
      4 - 8 * δ * Real.cos ((x₀ - x₂) / 2) * Real.cos ((x₀ + x₂) / 2) := by
    rw [show nnSumDisp δ x₀ x₂ ^ 2 + D ^ 2 = 2 * (ω₀ ^ 2 + ω₂ ^ 2) by
      dsimp [nnSumDisp, ω₀, ω₂, D]; ring, hsum₀₂]; ring
  constructor
  · have hW₂_sq : W₂ ^ 2 = nnSumDisp δ x₀ x₂ ^ 2 * nnRadicand δ x₀ x₂ := by
      dsimp [W₂]; rw [mul_pow, Real.sq_sqrt (nnRadicand_pos hδ x₀ x₂).le]
    rw [hW₂_sq, hω₃_sq, hω₁_sq]; dsimp only [nnMidCos, nnRadicand]
    field_simp [hW₁_pos.ne']; linear_combination -nnSumDisp δ x₀ x₂ ^ 2 * hWD_sq
  · rw [hω₃_sq, hω₁_sq]; dsimp only [nnMidSin, W₂]
    linear_combination -Real.sqrt (nnRadicand δ x₀ x₂) * hD_mul

/-- Four-phonon energy conservation for $|\delta| < 1/2$. -/
theorem nearestNeighborResonantMap_energy_conservation {δ : ℝ} (hδ : |δ| < 1 / 2)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nearestNeighborDispersion δ ξ₀ +
        nearestNeighborDispersion δ (nearestNeighborResonantMap δ ξ₀ ξ₂) =
      nearestNeighborDispersion δ ξ₂ +
        nearestNeighborDispersion δ (nearestNeighborFourthFreq δ ξ₀ ξ₂) := by
  induction ξ₀ using QuotientAddGroup.induction_on with
  | H x₀ =>
    induction ξ₂ using QuotientAddGroup.induction_on with
    | H x₂ =>
      set φ : ℝ → ℝ := fun t ↦ nnSumDisp t x₀ x₂ ^ 2 * nnRadicand t x₀ x₂ -
        (nearestNeighborDispersionReal t x₀ - nearestNeighborDispersionReal t x₂) ^ 2
      have hgap_ne : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), φ t ≠ 0 := fun t ht ↦ by
        have htabs : |t| < 1 / 2 := abs_lt.mpr ht
        obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective
          (nearestNeighborResonantMap t (x₀ : AddCircle (2 * Real.pi))
            (x₂ : AddCircle (2 * Real.pi)))
        have hzt : (⟨nnResCos t x₀ x₂, nnResSin t x₀ x₂⟩ : ℂ).re ^ 2 +
            (⟨nnResCos t x₀ x₂, nnResSin t x₀ x₂⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum htabs x₀ x₂
        obtain ⟨hc₁, hs₁⟩ := (coe_eq_arg_iff_cos_sin hzt y₁).mp (by
          rw [hy₁, nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd htabs h,
            nearestNeighborResonantComplex_coe])
        obtain ⟨hsum, hdiff⟩ := nnResonant_algebraic_relations htabs x₀ x₂ y₁ hc₁ hs₁
        have hW₂_sq : (nnSumDisp t x₀ x₂ * Real.sqrt (nnRadicand t x₀ x₂)) ^ 2 =
            nnSumDisp t x₀ x₂ ^ 2 * nnRadicand t x₀ x₂ := by
          rw [mul_pow, Real.sq_sqrt (nnRadicand_pos htabs x₀ x₂).le]
        have hsq : φ t ^ 2 = 16 * nearestNeighborDispersionReal t y₁ ^ 2 *
            nearestNeighborDispersionReal t (x₀ + y₁ - x₂) ^ 2 := by
          dsimp only [φ]; rw [← hW₂_sq]
          linear_combination ((nnSumDisp t x₀ x₂ * Real.sqrt (nnRadicand t x₀ x₂)) ^ 2 +
            (nearestNeighborDispersionReal t x₀ - nearestNeighborDispersionReal t x₂) ^ 2 +
            2 * (nearestNeighborDispersionReal t (x₀ + y₁ - x₂) ^ 2 +
              nearestNeighborDispersionReal t y₁ ^ 2)) * (-hsum) +
            4 * (nearestNeighborDispersionReal t (x₀ + y₁ - x₂) ^ 2 -
              nearestNeighborDispersionReal t y₁ ^ 2 +
              nnSumDisp t x₀ x₂ * Real.sqrt (nnRadicand t x₀ x₂) *
                (nearestNeighborDispersionReal t x₀ - nearestNeighborDispersionReal t x₂)) * hdiff
        have hpos : 0 < 16 * nearestNeighborDispersionReal t y₁ ^ 2 *
            nearestNeighborDispersionReal t (x₀ + y₁ - x₂) ^ 2 := by
          have := nnDispReal_pos htabs y₁; have := nnDispReal_pos htabs (x₀ + y₁ - x₂); positivity
        intro h0; rw [h0] at hsq; linarith
      have hφ_cont : ContinuousOn φ (Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
        have hcd : ∀ c : ℝ, ContinuousOn (fun t ↦ nearestNeighborDispersionReal t c)
            (Ioo (-(1 / 2) : ℝ) (1 / 2)) := fun c ↦ by
          simp only [nearestNeighborDispersionReal_def]
          exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
            ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
        have hemb : Continuous (fun t : ℝ ↦ (t, x₀, x₂)) :=
          continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (x₀, x₂))
        have hP_contOn :
            ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nnRadicand q.1 q.2.1 q.2.2) nnParamDom :=
          contDiffOn_nnComponents.1.continuousOn
        have hP : ContinuousOn (fun t ↦ nnRadicand t x₀ x₂) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
          (hP_contOn.comp hemb.continuousOn fun _ ht ↦ ht).congr fun _ _ ↦ rfl
        exact (((hcd x₀).add (hcd x₂)).pow 2 |>.mul hP).sub (((hcd x₀).sub (hcd x₂)).pow 2)
      have hφ0 : φ 0 = 4 := by
        simp [φ, nnSumDisp, nnRadicand, nearestNeighborDispersionReal_def]; norm_num
      have hφ_pos : 0 < φ δ := by
        by_contra! hle
        obtain ⟨t, ht, hφt⟩ := isPreconnected_Ioo.intermediate_value (abs_lt.mp hδ)
          (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) hφ_cont ⟨hle, by linarith [hφ0]⟩
        exact hgap_ne t ht hφt
      obtain ⟨x₁, hx₁⟩ := QuotientAddGroup.mk_surjective
        (nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)))
      have hz : (⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ : ℂ).re ^ 2 +
          (⟨nnResCos δ x₀ x₂, nnResSin δ x₀ x₂⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum hδ x₀ x₂
      obtain ⟨hcos₁, hsin₁⟩ := (coe_eq_arg_iff_cos_sin hz x₁).mp (by
        rw [hx₁, nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h,
          nearestNeighborResonantComplex_coe])
      obtain ⟨hsum, hdiff⟩ := nnResonant_algebraic_relations hδ x₀ x₂ x₁ hcos₁ hsin₁
      set ω₀ := nearestNeighborDispersionReal δ x₀
      set ω₂ := nearestNeighborDispersionReal δ x₂
      set ω₁ := nearestNeighborDispersionReal δ x₁
      set ω₃ := nearestNeighborDispersionReal δ (x₀ + x₁ - x₂)
      set W₂ := nnSumDisp δ x₀ x₂ * Real.sqrt (nnRadicand δ x₀ x₂)
      set D := ω₀ - ω₂
      have hω₁_pos : 0 < ω₁ := nnDispReal_pos hδ x₁
      have hω₃_pos : 0 < ω₃ := nnDispReal_pos hδ (x₀ + x₁ - x₂)
      have hW₂_pos : 0 < W₂ :=
        mul_pos (nnSumDisp_pos hδ x₀ x₂) (Real.sqrt_pos.mpr (nnRadicand_pos hδ x₀ x₂))
      have hW₂_gt_D : D ^ 2 < W₂ ^ 2 := by
        have hW₂_sq : W₂ ^ 2 = nnSumDisp δ x₀ x₂ ^ 2 * nnRadicand δ x₀ x₂ := by
          dsimp [W₂]; rw [mul_pow, Real.sq_sqrt (nnRadicand_pos hδ x₀ x₂).le]
        dsimp [φ] at hφ_pos; linarith
      have hfac : ((ω₃ + ω₁) ^ 2 - W₂ ^ 2) * ((ω₃ + ω₁) ^ 2 - D ^ 2) = 0 := by
        linear_combination (ω₃ + ω₁) ^ 2 * hsum - (ω₃ + ω₁) * (ω₃ - ω₁) * hdiff - W₂ * D * hdiff
      have hnot_D : (ω₃ + ω₁) ^ 2 ≠ D ^ 2 := fun heqD ↦ by
        have hsub_sq : (ω₃ - ω₁) ^ 2 = W₂ ^ 2 := by linarith [hsum]
        have h4 : 4 * ω₁ * ω₃ = (ω₃ + ω₁) ^ 2 - (ω₃ - ω₁) ^ 2 := by ring
        nlinarith [mul_pos hω₁_pos hω₃_pos]
      have hsum_eq : ω₃ + ω₁ = W₂ := by
        have hsq_eq : (ω₃ + ω₁) ^ 2 = W₂ ^ 2 :=
          (mul_eq_zero.mp hfac).elim (by intro; linarith) fun h2 ↦ absurd (by linarith) hnot_D
        nlinarith [add_pos hω₃_pos hω₁_pos]
      have hdiff_eq : ω₃ - ω₁ = D := mul_left_cancel₀ hW₂_pos.ne' <| by
        calc W₂ * (ω₃ - ω₁) = (ω₃ + ω₁) * (ω₃ - ω₁) := by rw [hsum_eq]
          _ = ω₃ ^ 2 - ω₁ ^ 2 := by ring
          _ = W₂ * D := hdiff
      rw [nearestNeighborFourthFreq_def, ← hx₁, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_sub]
      change nearestNeighborDispersion δ (x₀ : AddCircle (2 * Real.pi)) +
          nearestNeighborDispersion δ (x₁ : AddCircle (2 * Real.pi)) =
        nearestNeighborDispersion δ (x₂ : AddCircle (2 * Real.pi)) +
          nearestNeighborDispersion δ ((x₀ + x₁ - x₂ : ℝ) : AddCircle (2 * Real.pi))
      simp only [nearestNeighborDispersion_coe, ← nearestNeighborDispersionReal_def]
      dsimp [ω₀, ω₂, ω₁, ω₃, D] at hdiff_eq ⊢; linarith

/-- For $|\delta| < 1/2$, `nearestNeighborDispersion δ` is a pointwise collisional invariant. -/
theorem isCollisionalInvariant_nearestNeighborDispersion {δ : ℝ} (hδ : |δ| < 1 / 2) :
    IsCollisionalInvariant (nearestNeighborResonantMap δ) (nearestNeighborDispersion δ) := by
  rw [isCollisionalInvariant_def]; intro ξ₀ ξ₂
  have hcons := nearestNeighborResonantMap_energy_conservation hδ ξ₀ ξ₂
  rw [nearestNeighborFourthFreq_def] at hcons; linarith

private lemma coe_eq_coe_iff_sin_half_eq_zero (a b : ℝ) :
    (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) ↔
      Real.sin ((a - b) / 2) = 0 := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [zsmul_eq_mul]; linarith⟩⟩

/-- Fixed-$\xi_0$ involution property $\bar{h}_\delta(\xi_0, \bar{h}_\delta(\xi_0, \xi_2)) = \xi_2$
for $|\delta| < 1/2$. -/
theorem nearestNeighborFourthFreq_involutive {δ : ℝ} (hδ : |δ| < 1 / 2)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nearestNeighborFourthFreq δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ ξ₂) = ξ₂ := by
  by_cases hδ0 : δ = 0
  · subst hδ0; simp only [nearestNeighborFourthFreq_def, nearestNeighborResonantMap_zero]; abel
  have hquad_aux : ∀ {a ma Wa r u' : ℝ}, a = ma + u' → Wa * r = Real.sin ma →
      2 * nearestNeighborDispersionReal δ a = Wa + 4 * δ * r * Real.sin u' →
      4 * r ^ 2 * (1 - 2 * δ * Real.cos u' * Real.cos ma) =
        Real.sin ma ^ 2 + 16 * δ ^ 2 * r ^ 4 * Real.sin u' ^ 2 := by
    intro a ma Wa r u' ha hWR h2ω
    have hmulR : 2 * r * nearestNeighborDispersionReal δ a =
        Real.sin ma + 4 * δ * r ^ 2 * Real.sin u' := by linear_combination r * h2ω + hWR
    have hsqR : (2 * r * nearestNeighborDispersionReal δ a) ^ 2 =
        (Real.sin ma + 4 * δ * r ^ 2 * Real.sin u') ^ 2 := by rw [hmulR]
    have hωa_sq : nearestNeighborDispersionReal δ a ^ 2 =
        1 - 2 * δ * Real.cos u' * Real.cos ma + 2 * δ * Real.sin u' * Real.sin ma := by
      rw [nearestNeighborDispersionReal_def, Real.sq_sqrt (one_sub_two_mul_cos_pos hδ a).le,
        ha, Real.cos_add]; ring
    linear_combination hsqR - 4 * r ^ 2 * hωa_sq
  have hgen : ∀ x₀ x₂ : ℝ,
      (x₀ : AddCircle (2 * Real.pi)) ≠ (x₂ : AddCircle (2 * Real.pi)) →
      (x₀ : AddCircle (2 * Real.pi)) ≠
        nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
          (x₂ : AddCircle (2 * Real.pi)) →
      nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
        (nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
          (x₂ : AddCircle (2 * Real.pi))) = (x₂ : AddCircle (2 * Real.pi)) := by
    intro x₀ x₂ hne₂ hne₃
    obtain ⟨x₁, hx₁⟩ := QuotientAddGroup.mk_surjective
      (nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)))
    set x₃ := x₀ + x₁ - x₂
    have hx₃_coe : (x₃ : AddCircle (2 * Real.pi)) =
        nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
          (x₂ : AddCircle (2 * Real.pi)) := by
      rw [nearestNeighborFourthFreq_def, ← hx₁, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_sub]
    have hcons : nearestNeighborDispersionReal δ x₀ + nearestNeighborDispersionReal δ x₁ =
        nearestNeighborDispersionReal δ x₂ + nearestNeighborDispersionReal δ x₃ := by
      have hc := nearestNeighborResonantMap_energy_conservation hδ
        (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi))
      rw [← hx₁, ← hx₃_coe] at hc
      simpa only [nearestNeighborDispersion_coe, ← nearestNeighborDispersionReal_def] using hc
    have hsin_u' : Real.sin ((x₀ - x₃) / 2) ≠ 0 :=
      mt (coe_eq_coe_iff_sin_half_eq_zero x₀ x₃).mpr (hx₃_coe ▸ hne₃)
    set W₀ := nnSumDisp δ x₀ x₃; have hW₀_pos : 0 < W₀ := nnSumDisp_pos hδ x₀ x₃
    set W := nearestNeighborDispersionReal δ x₂ + nearestNeighborDispersionReal δ x₁
    have hW_pos : 0 < W := add_pos (nnDispReal_pos hδ x₂) (nnDispReal_pos hδ x₁)
    have hdiff_ω : nearestNeighborDispersionReal δ x₂ - nearestNeighborDispersionReal δ x₁ =
        nearestNeighborDispersionReal δ x₀ - nearestNeighborDispersionReal δ x₃ := by linarith
    have h1 := (nnDisp_sq_add_sub hδ x₂ x₁).2.1; have h2 := (nnDisp_sq_add_sub hδ x₀ x₃).2.1
    rw [show (x₂ - x₁) / 2 = (x₀ - x₃) / 2 by dsimp [x₃]; ring] at h1
    rw [show nearestNeighborDispersionReal δ x₂ ^ 2 - nearestNeighborDispersionReal δ x₁ ^ 2 =
      (nearestNeighborDispersionReal δ x₀ - nearestNeighborDispersionReal δ x₃) * W by
        rw [← hdiff_ω]; dsimp [W]; ring] at h1
    rw [show nearestNeighborDispersionReal δ x₀ ^ 2 - nearestNeighborDispersionReal δ x₃ ^ 2 =
      (nearestNeighborDispersionReal δ x₀ - nearestNeighborDispersionReal δ x₃) * W₀ by
        dsimp [W₀, nnSumDisp]; ring] at h2
    have h4δu : 4 * δ * Real.sin ((x₀ - x₃) / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hδ0) hsin_u'
    set r := Real.sin ((x₀ + x₃) / 2) / W₀
    have hR_eq : Real.sin ((x₂ + x₁) / 2) / W = r := by
      dsimp only [r]; rw [div_eq_div_iff hW_pos.ne' hW₀_pos.ne']
      exact mul_left_cancel₀ h4δu (by linear_combination W₀ * h1.symm - W * h2.symm)
    have hdiff_R : nearestNeighborDispersionReal δ x₀ - nearestNeighborDispersionReal δ x₃ =
        4 * δ * r * Real.sin ((x₀ - x₃) / 2) := by
      dsimp only [r]; field_simp [hW₀_pos.ne'] at h2 ⊢; linarith
    have hcos_ne : Real.cos ((x₂ + x₁) / 2) ≠ Real.cos ((x₀ + x₃) / 2) := fun hceq ↦ by
      have hsin_sq : Real.sin ((x₂ + x₁) / 2) ^ 2 = Real.sin ((x₀ + x₃) / 2) ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq ((x₂ + x₁) / 2) -
          Real.sin_sq_add_cos_sq ((x₀ + x₃) / 2) -
          (Real.cos ((x₂ + x₁) / 2) + Real.cos ((x₀ + x₃) / 2)) * hceq
      have hmul_sin := (div_eq_div_iff hW_pos.ne' hW₀_pos.ne').mp hR_eq
      have hsin_eq : Real.sin ((x₂ + x₁) / 2) = Real.sin ((x₀ + x₃) / 2) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs | hs
        · exact hs
        · rw [hs] at hmul_sin
          have hs0 : Real.sin ((x₀ + x₃) / 2) = 0 :=
            (mul_eq_zero.mp (show Real.sin ((x₀ + x₃) / 2) * (W + W₀) = 0 by linarith)
              ).resolve_right (by linarith)
          rw [hs, hs0, neg_zero]
      have hx₀_id : x₀ = (x₀ + x₃) / 2 + (x₀ - x₃) / 2 := by ring
      have hx₂_id : x₂ = (x₂ + x₁) / 2 + (x₀ - x₃) / 2 := by dsimp [x₃]; ring
      exact hne₂ (coe_eq_coe_of_cos_sin
        (by rw [hx₀_id, hx₂_id, Real.cos_add, Real.cos_add, hceq, hsin_eq])
        (by rw [hx₀_id, hx₂_id, Real.sin_add, Real.sin_add, hceq, hsin_eq]))
    have hcos_m : Real.cos ((x₂ + x₁) / 2) = nnMidCos δ x₀ x₃ := by
      have hq₁ := hquad_aux (a := x₂) (ma := (x₂ + x₁) / 2) (Wa := W) (r := r)
        (u' := (x₀ - x₃) / 2) (by dsimp [x₃]; ring)
        (by rw [← hR_eq, mul_div_cancel₀ _ hW_pos.ne']) (by dsimp [W]; linarith [hdiff_ω, hdiff_R])
      have hq₀ := hquad_aux (a := x₀) (ma := (x₀ + x₃) / 2) (Wa := W₀) (r := r)
        (u' := (x₀ - x₃) / 2) (by ring)
        (by dsimp [r]; rw [mul_div_cancel₀ _ hW₀_pos.ne']) (by dsimp [W₀, nnSumDisp]; linarith)
      have hsub_q : (Real.cos ((x₂ + x₁) / 2) - Real.cos ((x₀ + x₃) / 2)) *
          (Real.cos ((x₂ + x₁) / 2) + Real.cos ((x₀ + x₃) / 2) -
            8 * δ * r ^ 2 * Real.cos ((x₀ - x₃) / 2)) = 0 := by
        linear_combination hq₁ - hq₀ + Real.sin_sq_add_cos_sq ((x₂ + x₁) / 2) -
          Real.sin_sq_add_cos_sq ((x₀ + x₃) / 2)
      have hsum_c := (mul_eq_zero.mp hsub_q).resolve_left (sub_ne_zero.mpr hcos_ne)
      have hr2 : 8 * δ * r ^ 2 * Real.cos ((x₀ - x₃) / 2) =
          8 * δ * Real.cos ((x₀ - x₃) / 2) * Real.sin ((x₀ + x₃) / 2) ^ 2 / W₀ ^ 2 := by
        dsimp only [r]; field_simp [hW₀_pos.ne']
      dsimp only [nnMidCos]; change _ = 8 * δ * Real.cos ((x₀ - x₃) / 2) *
        Real.sin ((x₀ + x₃) / 2) ^ 2 / W₀ ^ 2 - Real.cos ((x₀ + x₃) / 2); linarith
    have hsin_m : Real.sin ((x₂ + x₁) / 2) = nnMidSin δ x₀ x₃ := by
      have hsq : Real.sin ((x₂ + x₁) / 2) ^ 2 = nnMidSin δ x₀ x₃ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq ((x₂ + x₁) / 2) - nnMid_sq_sum hδ x₀ x₃ -
          (Real.cos ((x₂ + x₁) / 2) + nnMidCos δ x₀ x₃) * hcos_m
      have hprod_nn : 0 ≤ Real.sin ((x₂ + x₁) / 2) * nnMidSin δ x₀ x₃ := by
        have hsm : Real.sin ((x₂ + x₁) / 2) = r * W := by
          rw [← hR_eq, div_mul_cancel₀ _ hW_pos.ne']
        rw [hsm]; dsimp only [nnMidSin, r, W₀]
        rw [show Real.sin ((x₀ + x₃) / 2) / nnSumDisp δ x₀ x₃ * W *
            (Real.sin ((x₀ + x₃) / 2) * Real.sqrt (nnRadicand δ x₀ x₃)) =
          Real.sin ((x₀ + x₃) / 2) ^ 2 *
            (W * Real.sqrt (nnRadicand δ x₀ x₃) / nnSumDisp δ x₀ x₃) by ring]
        exact mul_nonneg (sq_nonneg _)
          (div_nonneg (mul_nonneg hW_pos.le (Real.sqrt_nonneg _)) hW₀_pos.le)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs | hs
      · exact hs
      · rw [hs] at hprod_nn
        have h0 : nnMidSin δ x₀ x₃ = 0 := by nlinarith [sq_nonneg (nnMidSin δ x₀ x₃)]
        rw [hs, h0, neg_zero]
    have hx₁_eq : (x₁ : AddCircle (2 * Real.pi)) =
        nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi))
          (x₃ : AddCircle (2 * Real.pi)) := by
      have hz3 : (⟨nnResCos δ x₀ x₃, nnResSin δ x₀ x₃⟩ : ℂ).re ^ 2 +
          (⟨nnResCos δ x₀ x₃, nnResSin δ x₀ x₃⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum hδ x₀ x₃
      rw [nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h,
        nearestNeighborResonantComplex_coe, coe_eq_arg_iff_cos_sin hz3 x₁]
      have hx₁_id : x₁ = (x₂ + x₁) / 2 - (x₀ - x₃) / 2 := by dsimp [x₃]; ring
      exact ⟨by rw [hx₁_id, Real.cos_sub, hcos_m, hsin_m]; rfl,
        by rw [hx₁_id, Real.sin_sub, hcos_m, hsin_m]; rfl⟩
    rw [← hx₃_coe, nearestNeighborFourthFreq_def, ← hx₁_eq, ← QuotientAddGroup.mk_add,
      ← QuotientAddGroup.mk_sub]; congr 1; dsimp [x₃]; ring
  induction ξ₀ using QuotientAddGroup.induction_on with
  | H x₀ =>
    induction ξ₂ using QuotientAddGroup.induction_on with
    | H x₂ =>
      set c₀ := (2 * δ - Real.cos x₀) / (1 - 2 * δ * Real.cos x₀)
      have hdeg_cos : ∀ y : ℝ,
          nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
            (y : AddCircle (2 * Real.pi)) = (x₀ : AddCircle (2 * Real.pi)) →
          Real.cos y = c₀ := fun y hy ↦ by
        have hres_eq : nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi))
            (y : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) := by
          have : (x₀ : AddCircle (2 * Real.pi)) +
              (nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi))
                (y : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi))) =
              (x₀ : AddCircle (2 * Real.pi)) + 0 := by
            rw [add_zero, ← add_sub_assoc, ← nearestNeighborFourthFreq_def]; exact hy
          exact sub_eq_zero.mp (add_left_cancel this)
        have hzy : (⟨nnResCos δ x₀ y, nnResSin δ x₀ y⟩ : ℂ).re ^ 2 +
            (⟨nnResCos δ x₀ y, nnResSin δ x₀ y⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum hδ x₀ y
        obtain ⟨hcy, hsy⟩ := (coe_eq_arg_iff_cos_sin hzy y).mp (by
          rw [← hres_eq, nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h,
            nearestNeighborResonantComplex_coe])
        have hcy' : Real.cos y = Real.cos ((x₀ + y) / 2) * Real.cos ((x₀ - y) / 2) +
            Real.sin ((x₀ + y) / 2) * Real.sin ((x₀ - y) / 2) := by
          conv_lhs => rw [show y = (x₀ + y) / 2 - (x₀ - y) / 2 by ring]
          exact Real.cos_sub _ _
        have hsy' : Real.sin y = Real.sin ((x₀ + y) / 2) * Real.cos ((x₀ - y) / 2) -
            Real.cos ((x₀ + y) / 2) * Real.sin ((x₀ - y) / 2) := by
          conv_lhs => rw [show y = (x₀ + y) / 2 - (x₀ - y) / 2 by ring]
          exact Real.sin_sub _ _
        have hMC : nnMidCos δ x₀ y = Real.cos ((x₀ + y) / 2) := by
          dsimp only [nnResCos, nnResSin] at hcy hsy
          linear_combination -Real.cos ((x₀ - y) / 2) * (hcy'.symm.trans hcy) +
            Real.sin ((x₀ - y) / 2) * (hsy'.symm.trans hsy) -
            (nnMidCos δ x₀ y - Real.cos ((x₀ + y) / 2)) * Real.sin_sq_add_cos_sq ((x₀ - y) / 2)
        have hsin_my_ne : Real.sin ((x₀ + y) / 2) ≠ 0 := fun hs0 ↦ by
          have hc0 : Real.cos ((x₀ + y) / 2) = 0 := by
            dsimp only [nnMidCos] at hMC; rw [hs0] at hMC; norm_num at hMC; linarith
          have := Real.sin_sq_add_cos_sq ((x₀ + y) / 2); rw [hs0, hc0] at this; norm_num at this
        obtain ⟨hsum_y, _, hSy_sq_id⟩ := nnDisp_sq_add_sub hδ x₀ y
        set Wy := nnSumDisp δ x₀ y; have hWy_pos : 0 < Wy := nnSumDisp_pos hδ x₀ y
        set Sy := nearestNeighborDispersionReal δ x₀ * nearestNeighborDispersionReal δ y
        have hWy_sq : Wy ^ 2 =
            2 - 4 * δ * Real.cos ((x₀ - y) / 2) * Real.cos ((x₀ + y) / 2) + 2 * Sy := by
          rw [show Wy ^ 2 = nearestNeighborDispersionReal δ x₀ ^ 2 +
            nearestNeighborDispersionReal δ y ^ 2 + 2 * Sy by dsimp [Wy, nnSumDisp, Sy]; ring,
            hsum_y]
        have hSy_cos : Sy * Real.cos ((x₀ + y) / 2) =
            2 * δ * Real.cos ((x₀ - y) / 2) - Real.cos ((x₀ + y) / 2) := by
          have h1 : 8 * δ * Real.cos ((x₀ - y) / 2) * Real.sin ((x₀ + y) / 2) ^ 2 =
              2 * Real.cos ((x₀ + y) / 2) * Wy ^ 2 := by
            change 8 * δ * Real.cos ((x₀ - y) / 2) * Real.sin ((x₀ + y) / 2) ^ 2 / Wy ^ 2 -
              Real.cos ((x₀ + y) / 2) = Real.cos ((x₀ + y) / 2) at hMC
            field_simp [hWy_pos.ne'] at hMC; linarith
          rw [hWy_sq, show Real.sin ((x₀ + y) / 2) ^ 2 = 1 - Real.cos ((x₀ + y) / 2) ^ 2 by
            linear_combination Real.sin_sq_add_cos_sq ((x₀ + y) / 2)] at h1; linarith
        have hSy_val : Sy ^ 2 = 1 - 4 * δ ^ 2 := by
          have h0 : (Sy ^ 2 - (1 - 4 * δ ^ 2)) * Real.sin ((x₀ + y) / 2) ^ 2 = 0 := by
            change Sy ^ 2 = _ at hSy_sq_id
            linear_combination hSy_sq_id -
              (Sy * Real.cos ((x₀ + y) / 2) + 2 * δ * Real.cos ((x₀ - y) / 2) -
                Real.cos ((x₀ + y) / 2)) * hSy_cos +
              Sy ^ 2 * Real.sin_sq_add_cos_sq ((x₀ + y) / 2)
          have := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hsin_my_ne); linarith
        have hprod_cos : (1 - 2 * δ * Real.cos x₀) * (1 - 2 * δ * Real.cos y) = 1 - 4 * δ ^ 2 := by
          rw [← hSy_val]; dsimp [Sy]
          rw [mul_pow, nearestNeighborDispersionReal_def, nearestNeighborDispersionReal_def,
            Real.sq_sqrt (one_sub_two_mul_cos_pos hδ x₀).le,
            Real.sq_sqrt (one_sub_two_mul_cos_pos hδ y).le]
        dsimp only [c₀]; rw [eq_div_iff (one_sub_two_mul_cos_pos hδ x₀).ne']
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hδ0) (by linear_combination -hprod_cos)
      have hcos_no3 : ∀ {a b c : ℝ}, a < b → b < c → c - a < 2 * Real.pi →
          Real.cos a = c₀ → Real.cos b = c₀ → Real.cos c ≠ c₀ :=
        fun {a b c} hab hbc hca ha hb hc ↦ by
        have h1 : Real.sin ((b + a) / 2) = 0 := by
          have hd := Real.cos_sub_cos b a; rw [hb, ha, sub_self] at hd
          nlinarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < (b - a) / 2 by linarith)
            (by linarith [Real.pi_pos])]
        have h2 : Real.sin ((c + b) / 2) = 0 := by
          have hd := Real.cos_sub_cos c b; rw [hc, hb, sub_self] at hd
          nlinarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < (c - b) / 2 by linarith)
            (by linarith [Real.pi_pos])]
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h1
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h2
        have hdiff : ((n - m : ℤ) : ℝ) * Real.pi = (c - a) / 2 := by push_cast; linarith
        have hz0 : (0 : ℤ) < n - m := by
          exact_mod_cast (show (0 : ℝ) < ((n - m : ℤ) : ℝ) by nlinarith [Real.pi_pos])
        have hz1 : n - m < 1 := by
          exact_mod_cast (show ((n - m : ℤ) : ℝ) < 1 by nlinarith [Real.pi_pos])
        omega
      have hcont_4 : Continuous (nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))) :=
        (continuous_const.add ((continuous_nearestNeighborResonantMap hδ).comp
          (continuous_const.prodMk continuous_id))).sub continuous_id
      by_contra hne_goal
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_ne_fun (hcont_4.comp (hcont_4.comp (AddCircle.continuous_mk' (2 * Real.pi))))
          (AddCircle.continuous_mk' (2 * Real.pi))) x₂ hne_goal
      set s := min (ε / 2) 1
      have hs_pos : 0 < s := lt_min (by positivity) zero_lt_one
      have hs_le1 : s ≤ 1 := min_le_right _ _
      have hs_leε : s ≤ ε / 2 := min_le_left _ _
      set z : ℕ → ℝ := fun k ↦ x₂ + (k : ℝ) * (s / 5)
      have hz_mem : ∀ k : ℕ, k ≤ 4 → z k ∈ Ico x₂ (x₂ + 2 * Real.pi) ∧ z k ∈ ball x₂ ε := by
        intro k hk
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk_le : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        refine ⟨⟨by dsimp [z]; nlinarith, by dsimp [z]; nlinarith [Real.two_le_pi]⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, show z k - x₂ = (k : ℝ) * (s / 5) by dsimp [z]; ring,
          abs_of_nonneg (by positivity)]
        nlinarith
      have htry : ∀ {a b c : ℝ}, a < b → b < c → c - a < 2 * Real.pi →
          a ∈ ball x₂ ε → b ∈ ball x₂ ε → c ∈ ball x₂ ε →
          (x₀ : AddCircle (2 * Real.pi)) ≠ ↑a → (x₀ : AddCircle (2 * Real.pi)) ≠ ↑b →
          (x₀ : AddCircle (2 * Real.pi)) ≠ ↑c → False :=
        fun {a b c} hab hbc hca hba hbb hbc' ha0 hb0 hc0 ↦ by
          by_cases hca0 : Real.cos a ≠ c₀
          · exact hball hba (hgen x₀ a ha0 (fun h ↦ hca0 (hdeg_cos a h.symm)))
          · push Not at hca0
            by_cases hcb0 : Real.cos b ≠ c₀
            · exact hball hbb (hgen x₀ b hb0 (fun h ↦ hcb0 (hdeg_cos b h.symm)))
            · push Not at hcb0
              have hcc0 := hcos_no3 hab hbc hca hca0 hcb0
              exact hball hbc' (hgen x₀ c hc0 (fun h ↦ hcc0 (hdeg_cos c h.symm)))
      have hz_lt : ∀ i j : ℕ, i < j → z i < z j := fun i j hij ↦ by
        have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        dsimp [z]; nlinarith
      have hz_span : ∀ i j : ℕ, j ≤ 4 → z j - z i < 2 * Real.pi := fun i j hj ↦ by
        have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
        have hi' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        dsimp [z]; nlinarith [Real.two_le_pi]
      have hne_z : ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → i ≠ j →
          (x₀ : AddCircle (2 * Real.pi)) = ↑(z i) →
          (x₀ : AddCircle (2 * Real.pi)) ≠ ↑(z j) := fun i j hi hj hij hxi hxj ↦ by
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hz_mem i hi).1 (hz_mem j hj).1).mp
          (hxi.symm.trans hxj)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · linarith [hz_lt i j hlt]
        · linarith [hz_lt j i hgt]
      by_cases h1 : (x₀ : AddCircle (2 * Real.pi)) = ↑(z 1)
      · exact htry (hz_lt 2 3 (by norm_num)) (hz_lt 3 4 (by norm_num)) (hz_span 2 4 (by norm_num))
          (hz_mem 2 (by norm_num)).2 (hz_mem 3 (by norm_num)).2 (hz_mem 4 (by norm_num)).2
          (hne_z 1 2 (by norm_num) (by norm_num) (by norm_num) h1)
          (hne_z 1 3 (by norm_num) (by norm_num) (by norm_num) h1)
          (hne_z 1 4 (by norm_num) (by norm_num) (by norm_num) h1)
      · by_cases h2 : (x₀ : AddCircle (2 * Real.pi)) = ↑(z 2)
        · exact htry (hz_lt 1 3 (by norm_num)) (hz_lt 3 4 (by norm_num)) (hz_span 1 4 (by norm_num))
            (hz_mem 1 (by norm_num)).2 (hz_mem 3 (by norm_num)).2 (hz_mem 4 (by norm_num)).2
            h1 (hne_z 2 3 (by norm_num) (by norm_num) (by norm_num) h2)
            (hne_z 2 4 (by norm_num) (by norm_num) (by norm_num) h2)
        · by_cases h3 : (x₀ : AddCircle (2 * Real.pi)) = ↑(z 3)
          · exact htry (hz_lt 1 2 (by norm_num)) (hz_lt 2 4 (by norm_num))
              (hz_span 1 4 (by norm_num)) (hz_mem 1 (by norm_num)).2 (hz_mem 2 (by norm_num)).2
              (hz_mem 4 (by norm_num)).2 h1 h2
              (hne_z 3 4 (by norm_num) (by norm_num) (by norm_num) h3)
          · exact htry (hz_lt 1 2 (by norm_num)) (hz_lt 2 3 (by norm_num))
              (hz_span 1 3 (by norm_num)) (hz_mem 1 (by norm_num)).2 (hz_mem 2 (by norm_num)).2
              (hz_mem 3 (by norm_num)).2 h1 h2 h3


end Papers.arxiv_2606_01358

end
end
