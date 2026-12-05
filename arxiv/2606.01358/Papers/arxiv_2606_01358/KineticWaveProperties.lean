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

public import Papers.arxiv_2606_01358.RayleighJeansMoments
public import Papers.arxiv_2606_01358.ResonantSets

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.WeightedCollisionBounds
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Kinetic Wave Properties: Symmetrization, Conservation Laws, and $H$-Theorem

Formalizes the weak symmetrization, conservation, and entropy-dissipation results of Section 6
of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review
on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms:

* Four-wave cubic collision bracket `cubicCollisionBracket`, vanishing on trivial resonances
  `trivialCubicResonantSet`, and pointwise four-way algebraic symmetrization.
* Involution and Jacobian identity (`fput_involution_and_jacobian`) on the upper triangle
  $0 < x_2 < x_0 < 2\pi$ yielding the four-way weak formulation `integral_mul_fputCollisionOp`.
* Mass conservation (`phononMass_fputCollisionOp_eq_zero`), energy conservation
  (`phononEnergy_fputCollisionOp_eq_zero`), the $H$-theorem entropy dissipation identity
  `\eqref{entropydissipation}` (`fput_entropy_dissipation_eq`), nonnegativity
  (`fput_entropy_dissipation_nonneg`), and equilibrium characterization
  (`fput_entropy_dissipation_eq_zero_iff`).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosKinWave : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Kinetic Wave Equation: Symmetrization, Conservation Laws, and $H$-Theorem -/

section KineticWaveProperties

/-- Four-wave cubic collision bracket $f_1 f_2 f_3 + f_0 f_2 f_3 - f_0 f_1 f_2 - f_0 f_1 f_3$.
-/
def cubicCollisionBracket (f : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) : ℝ :=
  f ξ₁ * f ξ₂ * f ξ₃ + f ξ₀ * f ξ₂ * f ξ₃ - f ξ₀ * f ξ₁ * f ξ₂ - f ξ₀ * f ξ₁ * f ξ₃
theorem cubicCollisionBracket_def (f : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) : cubicCollisionBracket f ξ₀ ξ₁ ξ₂ ξ₃ =
      f ξ₁ * f ξ₂ * f ξ₃ + f ξ₀ * f ξ₂ * f ξ₃ - f ξ₀ * f ξ₁ * f ξ₂ -
        f ξ₀ * f ξ₁ * f ξ₃ := by rfl

/-- The cubic collision bracket vanishes identically on trivial $(-,+,+)$ resonances. -/
theorem cubicCollisionBracket_eq_zero_of_mem_trivialCubicResonantSet
    (f : AddCircle (2 * Real.pi) → ℝ) {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)}
    (htriv : (ξ₀, ξ₁, ξ₂, ξ₃) ∈ trivialCubicResonantSet) :
    cubicCollisionBracket f ξ₀ ξ₁ ξ₂ ξ₃ = 0 := by
  rw [mem_trivialCubicResonantSet] at htriv; rw [cubicCollisionBracket_def]
  rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- Decomposition of `PhononBoltzmann.fputCollisionIntegrand` into weight times
`cubicCollisionBracket`. -/
theorem fputCollisionIntegrand_eq_mul_bracket (f : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputCollisionIntegrand f ξ₀ ξ₂ =
      (fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        cubicCollisionBracket f ξ₀ (fputResonantMap ξ₀ ξ₂) ξ₂ (fputFourthFreq ξ₀ ξ₂) := by
  rw [fputCollisionIntegrand_def, cubicCollisionBracket_def]

/-- Pointwise four-way symmetrization identity for the cubic collision bracket. -/
theorem cubicCollisionBracket_four_way_symm {f₀ f₁ f₂ f₃ φ₀ φ₁ φ₂ φ₃ : ℝ}
    (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) :
    let B := f₁ * f₂ * f₃ + f₀ * f₂ * f₃ - f₀ * f₁ * f₂ - f₀ * f₁ * f₃
    (1 / 4 : ℝ) * (φ₀ + φ₁ - φ₂ - φ₃) * B =
      (1 / 4 : ℝ) * f₀ * f₁ * f₂ * f₃ * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) *
        (φ₀ + φ₁ - φ₂ - φ₃) := by
  intro B; dsimp only [B]; field_simp [hf₀, hf₁, hf₂, hf₃]; ring

/-- Pointwise entropy dissipation identity, nonnegativity, and equality characterization. -/
theorem cubicCollisionBracket_entropy_pointwise {f₀ f₁ f₂ f₃ : ℝ}
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃) :
    let B := f₁ * f₂ * f₃ + f₀ * f₂ * f₃ - f₀ * f₁ * f₂ - f₀ * f₁ * f₃
    (1 / 4 : ℝ) * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) * B =
        (1 / 4 : ℝ) * f₀ * f₁ * f₂ * f₃ * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) ^ 2 ∧
      0 ≤ (1 / 4 : ℝ) * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) * B ∧
      ((1 / 4 : ℝ) * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) * B = 0 ↔
        f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹ = 0) := by
  intro B
  have hid := cubicCollisionBracket_four_way_symm hf₀.ne' hf₁.ne' hf₂.ne' hf₃.ne'
    (φ₀ := f₀⁻¹) (φ₁ := f₁⁻¹) (φ₂ := f₂⁻¹) (φ₃ := f₃⁻¹)
  have heq : (1 / 4 : ℝ) * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) * B =
      (1 / 4 : ℝ) * f₀ * f₁ * f₂ * f₃ * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) ^ 2 := by
    dsimp only [B] at hid ⊢; linear_combination hid
  have hpos : 0 < (1 / 4 : ℝ) * f₀ * f₁ * f₂ * f₃ := by positivity
  refine ⟨heq, by rw [heq]; exact mul_nonneg hpos.le (sq_nonneg _), ?_⟩
  rw [heq, mul_eq_zero, or_iff_right hpos.ne', sq_eq_zero_iff]

private lemma fput_involution_and_jacobian {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    let x₁ := fputBranchGt x₀ x₂ + 2 * Real.pi
    let x₃ := x₀ + fputBranchGt x₀ x₂ - x₂
    (0 < x₃ ∧ x₃ < x₁ ∧ x₁ < 2 * Real.pi) ∧
      fputBranchGt x₁ x₃ + 2 * Real.pi = x₀ ∧ x₁ + fputBranchGt x₁ x₃ - x₃ = x₂ ∧
      (-deriv (fun x ↦ fputBranchGt x x₂) x₀ - deriv (fun y ↦ fputBranchGt x₀ y) x₂) *
          Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
        Real.sqrt (fputDenominatorPlus (x₁ : T) (x₃ : T)) := by
  intro x₁ x₃
  have hb := fputBranchGt_bounds_on_triangle hx₂ hlt hx₀
  have hx₁ : x₁ ∈ Ioo 0 (2 * Real.pi) := ⟨hx₂.trans hb.1.1, hb.1.2⟩
  have hx₃ : x₃ ∈ Ioo 0 (2 * Real.pi) := ⟨hb.2.1, hb.2.2.trans hx₀⟩
  have hlt13 : x₃ < x₁ := by dsimp [x₁, x₃]; linarith
  have hξ₀ : toIcoTwoPi (x₀ : T) = x₀ := toIcoTwoPi_coe_of_mem ⟨(hx₂.trans hlt).le, hx₀⟩
  have hξ₂ : toIcoTwoPi (x₂ : T) = x₂ := toIcoTwoPi_coe_of_mem ⟨hx₂.le, hlt.trans hx₀⟩
  have hξ₁ : toIcoTwoPi (x₁ : T) = x₁ := toIcoTwoPi_coe_of_mem ⟨hx₁.1.le, hx₁.2⟩
  have hξ₃ : toIcoTwoPi (x₃ : T) = x₃ := toIcoTwoPi_coe_of_mem ⟨hx₃.1.le, hx₃.2⟩
  have hres1 : fputResonantMap (x₀ : T) (x₂ : T) = (x₁ : T) := by
    rw [fputResonantMap_def, hξ₀, hξ₂, ← fputBranchGt_eq_fputResonantReal hlt.le]
    dsimp [x₁]; rw [AddCircle.coe_period, add_zero]
  have hres3 : fputFourthFreq (x₀ : T) (x₂ : T) = (x₃ : T) := by
    rw [fputFourthFreq_def, hres1]; dsimp [x₁, x₃]
    rw [AddCircle.coe_period, add_zero]
  have heff_inv : ((x₁ : T), (x₀ : T), (x₃ : T), (x₂ : T)) ∈
      effectiveCubicResonantSet fputDispersion := by
    rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet]
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul]
    have hcons := fputResonantMap_energy_conservation (x₀ : T) (x₂ : T)
    rw [hres1, hres3] at hcons
    refine ⟨⟨by dsimp [x₁, x₃]; rw [AddCircle.coe_period, add_zero]; abel,
      by linarith⟩, ?_⟩
    rintro (⟨h31, _⟩ | ⟨h30, _⟩)
    · have := congrArg toIcoTwoPi h31; rw [hξ₃, hξ₁] at this; linarith
    · have := congrArg toIcoTwoPi h30; rw [hξ₃, hξ₀] at this; linarith [hb.2.2]
  have hinv_map : fputResonantMap (x₁ : T) (x₃ : T) = (x₀ : T) := by
    have hmem := heff_inv; rw [effectiveCubicResonantSet_fputDispersion_eq] at hmem
    rcases hmem with ⟨⟨_, _⟩, _, hEq⟩
    obtain ⟨rfl, h1, rfl, _⟩ := by simpa [Prod.ext_iff] using hEq
    exact h1
  have hb_inv := fputBranchGt_bounds_on_triangle hx₃.1 hlt13 hx₁.2
  have hinv1 : fputBranchGt x₁ x₃ + 2 * Real.pi = x₀ := by
    have hcoe : ((fputBranchGt x₁ x₃ + 2 * Real.pi : ℝ) : T) = (x₀ : T) := by
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
        fputBranchGt_eq_fputResonantReal hlt13.le, ← hξ₁, ← hξ₃, ← fputResonantMap_def,
        hinv_map]
    have ht := congrArg toIcoTwoPi hcoe
    rwa [toIcoTwoPi_coe_of_mem ⟨(hx₃.1.trans hb_inv.1.1).le, hb_inv.1.2⟩, hξ₀] at ht
  have hinv2 : x₁ + fputBranchGt x₁ x₃ - x₃ = x₂ := by dsimp [x₁, x₃] at hinv1 ⊢; linarith
  set A := (x₀ - x₂) / 4; set B := (x₀ + x₂) / 4; set u := Real.tan A * Real.cos B
  have hcosA : 0 < Real.cos A :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [A]; linarith [Real.pi_pos], by dsimp [A]; linarith⟩
  have hsinA : 0 < Real.sin A :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [A]; linarith) (by dsimp [A]; linarith)
  have hsinB : 0 < Real.sin B :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [B]; linarith) (by dsimp [B]; linarith)
  have hhp := mem_fputSmoothDom_of_triangle hx₂ hlt hx₀
  have hhp_u : |u| < 1 := by
    have h := hhp; rw [fputSmoothDom_def, Set.mem_ofPred] at h; exact h.2.2
  have h1u : 1 - u ^ 2 = fputDenominatorPlus (x₀ : T) (x₂ : T) / (4 * Real.cos A ^ 2) := by
    rw [fputDenominatorPlus_eq_four_mul_cos_sq_sub, hξ₀, hξ₂,
      show (x₂ - x₀) / 4 = -A by dsimp [A]; ring, Real.cos_neg, Real.sin_neg, neg_sq]
    dsimp [u, B]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcosA.ne']
  have hsqrt_1u : Real.sqrt (1 - u ^ 2) =
      Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) / (2 * Real.cos A) := by
    rw [h1u, Real.sqrt_div (fputDenominatorPlus_pos _ _).le,
      show 4 * Real.cos A ^ 2 = (2 * Real.cos A) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hF13 : fputDenominatorPlus (x₁ : T) (x₃ : T) = 4 * Real.sin A ^ 2 * Real.sin B ^ 2 := by
    rw [fputDenominatorPlus_eq_four_mul_cos_sq_sub, hξ₁, hξ₃,
      show (x₃ - x₁) / 4 = A - Real.pi / 2 by dsimp [x₁, x₃, A]; ring,
      show (x₁ + x₃) / 4 = Real.arcsin u + Real.pi / 2 by
        dsimp [x₁, x₃, u, A, B]; rw [fputBranchGt_def]; ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_add_pi_div_two,
      neg_sq, neg_sq, Real.sin_arcsin (abs_le.mp hhp_u.le).1 (abs_le.mp hhp_u.le).2]
    dsimp [u]; rw [Real.tan_eq_sin_div_cos]
    have hsimp : 4 * Real.sin A ^ 2 -
        4 * Real.cos A ^ 2 * (Real.sin A / Real.cos A * Real.cos B) ^ 2 =
        4 * Real.sin A ^ 2 * (1 - Real.cos B ^ 2) := by
      field_simp [hcosA.ne']
    rw [hsimp, show 1 - Real.cos B ^ 2 = Real.sin B ^ 2 by
      linear_combination -Real.sin_sq_add_cos_sq B]
  have hjac : (-deriv (fun x ↦ fputBranchGt x x₂) x₀ - deriv (fun y ↦ fputBranchGt x₀ y) x₂) *
      Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
      Real.sqrt (fputDenominatorPlus (x₁ : T) (x₃ : T)) := by
    rw [(hasDerivAt_fputBranchGt_fst hhp).deriv, (hasDerivAt_fputBranchGt_snd hhp).deriv]
    change (-(-1 / 2 + (Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
        (2 * Real.sqrt (1 - u ^ 2))) -
      (1 / 2 + (-Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
        (2 * Real.sqrt (1 - u ^ 2)))) * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) = _
    rw [hsqrt_1u, hF13, show 4 * Real.sin A ^ 2 * Real.sin B ^ 2 =
        (2 * Real.sin A * Real.sin B) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.tan_eq_sin_div_cos]
    have hF02_ne := (Real.sqrt_pos.mpr (fputDenominatorPlus_pos (x₀ : T) (x₂ : T))).ne'
    field_simp [hcosA.ne', hF02_ne]; ring
  exact ⟨⟨hx₃.1, hlt13, hx₁.2⟩, hinv1, hinv2, hjac⟩

private lemma fputCollisionIntegrand_swap_symm (f : T → ℝ) (ξ₀ ξ₂ : T) :
    fputCollisionIntegrand f ξ₂ ξ₀ = -fputCollisionIntegrand f ξ₀ ξ₂ := by
  rw [fputCollisionIntegrand_def, fputCollisionIntegrand_def, fputFourthFreq_eq_swap ξ₂ ξ₀,
    fputFourthFreq_eq_swap ξ₀ ξ₂, fputDenominatorPlus_comm ξ₂ ξ₀]; ring

private lemma measurable_fputFourthFreq_uncurry : Measurable (Function.uncurry fputFourthFreq) := by
  rw [show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2]
  exact measurable_uncurry_fputResonantMap.comp measurable_swap

private lemma aestronglyMeasurable_fputCollisionIntegrand {f : T → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (Function.uncurry (fputCollisionIntegrand f))
      (brillouinMeasure.prod brillouinMeasure) := by
  have hm_res := measurable_uncurry_fputResonantMap
  have hm_4 := measurable_fputFourthFreq_uncurry
  have hm_den : Measurable (Function.uncurry fputDenominatorPlus) := by
    rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
        (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
          4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
      funext fun p ↦ fputDenominatorPlus_def p.1 p.2]
    have h1 : Measurable fun p : T × T ↦ toIcoTwoPi p.1 :=
      measurable_toIcoTwoPi.comp measurable_fst
    have h2 : Measurable fun p : T × T ↦ toIcoTwoPi p.2 :=
      measurable_toIcoTwoPi.comp measurable_snd
    fun_prop
  rw [show Function.uncurry (fputCollisionIntegrand f) = fun p : T × T ↦
      (fputDispersion p.1 * fputDispersion (Function.uncurry fputResonantMap p) *
          fputDispersion p.2 * fputDispersion (Function.uncurry fputFourthFreq p) /
          Real.sqrt (Function.uncurry fputDenominatorPlus p)) *
        (f (Function.uncurry fputResonantMap p) * f p.2 * f (Function.uncurry fputFourthFreq p) +
          f p.1 * f p.2 * f (Function.uncurry fputFourthFreq p) -
          f p.1 * f (Function.uncurry fputResonantMap p) * f p.2 -
          f p.1 * f (Function.uncurry fputResonantMap p) * f (Function.uncurry fputFourthFreq p))
      from funext fun p ↦ fputCollisionIntegrand_def f p.1 p.2]
  have hmf : Measurable f := hf.measurable
  have hmω : Measurable fputDispersion := measurable_fputDispersion
  fun_prop

/-- Uniform weight bound $0 \le W(\xi_0, \xi_2) \le 1$ for the FPUT collision kernel weight. -/
theorem fputWeight_le (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    0 ≤ fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
        fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ∧
      fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≤ 1 := by
  set a := fputDispersion ξ₀ * fputDispersion ξ₂
  have ha0 : 0 ≤ a := mul_nonneg (fputDispersion_nonneg _) (fputDispersion_nonneg _)
  have ha1 : a ≤ 1 := by
    calc fputDispersion ξ₀ * fputDispersion ξ₂ ≤ 1 * 1 :=
            mul_le_mul (fputDispersion_le_one _) (fputDispersion_le_one _)
              (fputDispersion_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb0 : 0 ≤ fputDispersion (fputResonantMap ξ₀ ξ₂) *
      fputDispersion (fputFourthFreq ξ₀ ξ₂) :=
    mul_nonneg (fputDispersion_nonneg _) (fputDispersion_nonneg _)
  have hb1 : fputDispersion (fputResonantMap ξ₀ ξ₂) *
      fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 1 :=
    (mul_le_mul (fputDispersion_le_one _) (fputDispersion_le_one _)
      (fputDispersion_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hnum_le : fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
      fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ a := by
    calc _ = a * (fputDispersion (fputResonantMap ξ₀ ξ₂) *
            fputDispersion (fputFourthFreq ξ₀ ξ₂)) := by dsimp [a]; ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb1 ha0
      _ = a := mul_one a
  have ha_sqrt : a ≤ Real.sqrt a := by
    have hsq : a ^ 2 ≤ a := by nlinarith
    exact (Real.sqrt_sq ha0).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hden := Real.sqrt_pos.mpr (fputDenominatorPlus_pos ξ₀ ξ₂)
  have hnum0 : 0 ≤ fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
      fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg (fputDispersion_nonneg _)
      (fputDispersion_nonneg _)) (fputDispersion_nonneg _)) (fputDispersion_nonneg _)
  refine ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr ?_⟩
  have h2 := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
  change 2 * Real.sqrt a ≤ Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) at h2
  linarith [Real.sqrt_nonneg a]

private lemma integrable_bdd_mul_fputCollisionIntegrand {f : T → ℝ} {ψ : T × T → ℝ} {Cψ : ℝ}
    (hf : Continuous f) (hψm : Measurable ψ) (hCψ0 : 0 ≤ Cψ) (hψb : ∀ p, |ψ p| ≤ Cψ) :
    Integrable (fun p : T × T ↦ ψ p * fputCollisionIntegrand f p.1 p.2)
      (brillouinMeasure.prod brillouinMeasure) := by
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set Cf := max Mf 0
  have hCf0 : 0 ≤ Cf := le_max_right Mf 0
  have hCf : ∀ ξ, |f ξ| ≤ Cf := fun ξ ↦ by
    rw [← Real.norm_eq_abs]; exact (hMf ξ trivial).trans (le_max_left _ _)
  refine (integrable_const (Cψ * (4 * Cf ^ 3))).mono'
    (hψm.aestronglyMeasurable.mul (aestronglyMeasurable_fputCollisionIntegrand hf))
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, fputCollisionIntegrand_def, abs_mul]
  have hw := fputWeight_le p.1 p.2
  have htri : ∀ u v w : T, |f u * f v * f w| ≤ Cf ^ 3 := fun u v w ↦ by
    have huv : |f u * f v| ≤ Cf ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hCf u) (hCf v) (abs_nonneg _) hCf0
    rw [abs_mul, show Cf ^ 3 = Cf ^ 2 * Cf by ring]
    exact mul_le_mul huv (hCf w) (abs_nonneg _) (sq_nonneg Cf)
  have hbr : |f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2) +
      f p.1 * f p.2 * f (fputFourthFreq p.1 p.2) -
      f p.1 * f (fputResonantMap p.1 p.2) * f p.2 -
      f p.1 * f (fputResonantMap p.1 p.2) * f (fputFourthFreq p.1 p.2)| ≤ 4 * Cf ^ 3 := by
    linarith [abs_sub (f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2) +
        f p.1 * f p.2 * f (fputFourthFreq p.1 p.2) -
        f p.1 * f (fputResonantMap p.1 p.2) * f p.2)
      (f p.1 * f (fputResonantMap p.1 p.2) * f (fputFourthFreq p.1 p.2)),
      abs_sub (f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2) +
        f p.1 * f p.2 * f (fputFourthFreq p.1 p.2))
      (f p.1 * f (fputResonantMap p.1 p.2) * f p.2),
      abs_add_le (f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2))
        (f p.1 * f p.2 * f (fputFourthFreq p.1 p.2)),
      htri (fputResonantMap p.1 p.2) p.2 (fputFourthFreq p.1 p.2),
      htri p.1 p.2 (fputFourthFreq p.1 p.2),
      htri p.1 (fputResonantMap p.1 p.2) p.2,
      htri p.1 (fputResonantMap p.1 p.2) (fputFourthFreq p.1 p.2)]
  have hwb : |fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
      fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)| *
      |f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2) +
        f p.1 * f p.2 * f (fputFourthFreq p.1 p.2) -
        f p.1 * f (fputResonantMap p.1 p.2) * f p.2 -
        f p.1 * f (fputResonantMap p.1 p.2) * f (fputFourthFreq p.1 p.2)| ≤ 4 * Cf ^ 3 := by
    rw [abs_of_nonneg hw.1]
    exact (mul_le_mul hw.2 hbr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul (hψb p) hwb (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCψ0

private lemma integral_fput_involution_eq {f φ : T → ℝ} (hf : Continuous f) (hφ : Continuous φ) :
    ∫ p : T × T, (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2
        ∂(brillouinMeasure.prod brillouinMeasure) =
      ∫ p : T × T, (φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) *
        fputCollisionIntegrand f p.1 p.2 ∂(brillouinMeasure.prod brillouinMeasure) := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set Cφ := max Mφ 0
  have hCφ0 : 0 ≤ Cφ := le_max_right Mφ 0
  have hCφ : ∀ ξ, |φ ξ| ≤ Cφ := fun ξ ↦ by
    rw [← Real.norm_eq_abs]; exact (hMφ ξ trivial).trans (le_max_left _ _)
  let G : T × T → ℝ := fun p ↦ (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2
  let H : T × T → ℝ := fun p ↦
    (φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) * fputCollisionIntegrand f p.1 p.2
  have hGi : Integrable G (brillouinMeasure.prod brillouinMeasure) :=
    integrable_bdd_mul_fputCollisionIntegrand (ψ := fun p : T × T ↦ φ p.1 - φ p.2) hf
      ((hφ.measurable.comp measurable_fst).sub (hφ.measurable.comp measurable_snd))
      (by positivity : 0 ≤ 2 * Cφ) fun p ↦ (abs_sub _ _).trans (by linarith [hCφ p.1, hCφ p.2])
  have hHi : Integrable H (brillouinMeasure.prod brillouinMeasure) :=
    integrable_bdd_mul_fputCollisionIntegrand
      (ψ := fun p : T × T ↦ φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) hf
      ((hφ.measurable.comp measurable_uncurry_fputResonantMap).sub
        (hφ.measurable.comp measurable_fputFourthFreq_uncurry))
      (by positivity : 0 ≤ 2 * Cφ)
      fun p ↦ (abs_sub _ _).trans
        (by linarith [hCφ (fputResonantMap p.1 p.2), hCφ (fputFourthFreq p.1 p.2)])
  change ∫ p, G p ∂(brillouinMeasure.prod brillouinMeasure) =
    ∫ p, H p ∂(brillouinMeasure.prod brillouinMeasure)
  have hG_swap : ∀ p, G p.swap = G p := fun ⟨ξ₀, ξ₂⟩ ↦ by
    dsimp [G]; rw [fputCollisionIntegrand_swap_symm]; ring
  have hH_swap : ∀ p, H p.swap = H p := fun ⟨ξ₀, ξ₂⟩ ↦ by
    dsimp [H]; rw [fputCollisionIntegrand_swap_symm, fputFourthFreq_eq_swap ξ₂ ξ₀,
      fputFourthFreq_eq_swap ξ₀ ξ₂]; ring
  have hmp_prod := measurePreserving_coe_Ioo.prod measurePreserving_coe_Ioo
  have hpull : ∀ F : T × T → ℝ, Integrable F (brillouinMeasure.prod brillouinMeasure) →
      (∀ p, F p.swap = F p) →
      ∫ p, F p ∂(brillouinMeasure.prod brillouinMeasure) =
        2 * ∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 2 * Real.pi},
          F ((q.1 : T), (q.2 : T)) := fun F hFi hFsw ↦ by
    set Tri : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 2 * Real.pi}
    set Tri' : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 2 * Real.pi}
    have hTri_m : MeasurableSet Tri :=
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))).measurableSet
    have hTri'_m : MeasurableSet Tri' :=
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))).measurableSet
    have hsq_eq : (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) =ᵐ[volume] Tri ∪ Tri' := by
      refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun q hq ↦ ?_) measure_empty⟩
      · have hsub : (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) \ (Tri ∪ Tri') ⊆
            {q : ℝ × ℝ | q.1 = q.2} := by
          rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
          rcases lt_trichotomy a b with hlt | heq | hgt
          · exact absurd (Or.inr ⟨ha.1, hlt, hb.2⟩) hnot
          · exact heq
          · exact absurd (Or.inl ⟨hb.1, hgt, ha.2⟩) hnot
        refine measure_mono_null hsub ?_
        rw [Measure.volume_eq_prod,
          Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
        simp [Set.preimage]
      · rcases hq with ⟨hq, hnot⟩
        rcases hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact hnot ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
        · exact hnot ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩
    have hFi_m := hFi.aestronglyMeasurable
    rw [← hmp_prod.map_eq] at hFi_m ⊢
    rw [integral_map hmp_prod.measurable.aemeasurable hFi_m,
      Measure.prod_restrict, ← Measure.volume_eq_prod, setIntegral_congr_set hsq_eq]
    dsimp only [Prod.map]
    have hdisj : Disjoint Tri Tri' :=
      Set.disjoint_left.mpr fun q h1 h2 ↦ lt_asymm h1.2.1 h2.2.1
    have hmp_sw : MeasurePreserving Prod.swap (volume.restrict Tri) (volume.restrict Tri') := by
      have hpre : Prod.swap ⁻¹' Tri' = Tri := by ext ⟨a, b⟩; simp [Tri, Tri']
      rw [← hpre]; exact Measure.measurePreserving_swap.restrict_preimage hTri'_m
    have hswap_int : ∫ q in Tri', F (q.1, q.2) = ∫ q in Tri, F (q.1, q.2) := by
      rw [← hmp_sw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun q : ℝ × ℝ ↦ F (q.1, q.2))]
      exact setIntegral_congr_fun hTri_m fun q _ ↦ hFsw (q.1, q.2)
    by_cases hint : IntegrableOn (fun q : ℝ × ℝ ↦ F (q.1, q.2)) Tri volume
    · have hint' : IntegrableOn (fun q : ℝ × ℝ ↦ F (q.1, q.2)) Tri' volume := by
        rw [IntegrableOn, ← hmp_sw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
        exact hint.congr_fun (fun q _ ↦ (hFsw (q.1, q.2)).symm) hTri_m
      rw [setIntegral_union hdisj hTri'_m hint hint', hswap_int]; ring
    · have hnot : ¬ IntegrableOn (fun q : ℝ × ℝ ↦ F (q.1, q.2)) (Tri ∪ Tri') volume :=
        fun h ↦ hint (h.mono_set subset_union_left)
      rw [integral_undef hnot, integral_undef hint, mul_zero]
  rw [hpull G hGi hG_swap, hpull H hHi hH_swap]; congr 1
  set Tri : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 2 * Real.pi}
  have hTri_open : IsOpen Tri := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (fputBranchGt q.1 q.2 + 2 * Real.pi, q.1 + fputBranchGt q.1 q.2 - q.2)
  have hΦ_inv : ∀ q ∈ Tri, Φ q ∈ Tri ∧ Φ (Φ q) = q := fun q hq ↦ by
    have h := fput_involution_and_jacobian hq.1 hq.2.1 hq.2.2
    exact ⟨h.1, Prod.ext h.2.1 h.2.2.1⟩
  have hΦ_img : Φ '' Tri = Tri := Set.Subset.antisymm
    (by rintro _ ⟨q, hq, rfl⟩; exact (hΦ_inv q hq).1)
    fun q hq ↦ ⟨Φ q, (hΦ_inv q hq).1, (hΦ_inv q hq).2⟩
  have hΦ_inj : InjOn Φ Tri := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    rw [← (hΦ_inv q₁ hq₁).2, ← (hΦ_inv q₂ hq₂).2, heq]
  let Φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun q ↦
    (fderiv ℝ fputBranchGt.uncurry q).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ fputBranchGt.uncurry q) -
        ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ_fd : ∀ q ∈ Tri, HasFDerivWithinAt Φ (Φ' q) Tri q := fun q hq ↦ by
    have hcd := (contDiffAt_fputBranchGt (mem_fputSmoothDom_of_triangle hq.1 hq.2.1 hq.2.2) 1
      ).differentiableAt one_ne_zero |>.hasFDerivAt
    exact ((hcd.add_const (2 * Real.pi)).prodMk
      ((hasFDerivAt_fst.add hcd).sub hasFDerivAt_snd)).hasFDerivWithinAt
  have hΦ_det : ∀ q ∈ Tri, |(Φ' q).det| =
      Real.sqrt (fputDenominatorPlus ((Φ q).1 : T) ((Φ q).2 : T)) /
        Real.sqrt (fputDenominatorPlus (q.1 : T) (q.2 : T)) := fun q hq ↦ by
    have hsm := mem_fputSmoothDom_of_triangle hq.1 hq.2.1 hq.2.2
    have hcd := ((contDiffAt_fputBranchGt hsm 1).differentiableAt one_ne_zero).hasFDerivAt
    have hd1 : fderiv ℝ fputBranchGt.uncurry q (1, 0) =
        deriv (fun x ↦ fputBranchGt x q.2) q.1 := by
      have h1a := (hcd.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).hasDerivAt
      have h1b : HasDerivAt (fun x ↦ fputBranchGt x q.2)
          ((fderiv ℝ fputBranchGt.uncurry q).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) 1) q.1 :=
        h1a.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have h1 : HasDerivAt (fun x ↦ fputBranchGt x q.2)
          (fderiv ℝ fputBranchGt.uncurry q (1, 0)) q.1 :=
        h1b.congr_deriv (by simp)
      exact h1.deriv.symm
    have hd2 : fderiv ℝ fputBranchGt.uncurry q (0, 1) =
        deriv (fun y ↦ fputBranchGt q.1 y) q.2 := by
      have h2a := (hcd.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).hasDerivAt
      have h2b : HasDerivAt (fun y ↦ fputBranchGt q.1 y)
          ((fderiv ℝ fputBranchGt.uncurry q).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) 1) q.2 :=
        h2a.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have h2 : HasDerivAt (fun y ↦ fputBranchGt q.1 y)
          (fderiv ℝ fputBranchGt.uncurry q (0, 1)) q.2 :=
        h2b.congr_deriv (by simp)
      exact h2.deriv.symm
    have hdet : (Φ' q).det = -deriv (fun x ↦ fputBranchGt x q.2) q.1 -
        deriv (fun y ↦ fputBranchGt q.1 y) q.2 := by
      change LinearMap.det (Φ' q).toLinearMap = _; rw [LinearMap.det_finTwoProd]
      simp only [ContinuousLinearMap.coe_coe, Φ', ContinuousLinearMap.prod_apply, sub_apply,
        add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hd1, hd2]; ring
    have hjac := (fput_involution_and_jacobian hq.1 hq.2.1 hq.2.2).2.2.2
    have hF02_pos : 0 < Real.sqrt (fputDenominatorPlus (q.1 : T) (q.2 : T)) :=
      Real.sqrt_pos.mpr (fputDenominatorPlus_pos _ _)
    have hval : (Φ' q).det =
        Real.sqrt (fputDenominatorPlus ((Φ q).1 : T) ((Φ q).2 : T)) /
          Real.sqrt (fputDenominatorPlus (q.1 : T) (q.2 : T)) := by
      rw [hdet, eq_div_iff hF02_pos.ne']; exact hjac
    rw [hval, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hF02_pos.le)]
  have _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure volume volume
  conv_lhs => rw [← hΦ_img]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hTri_open.measurableSet
    hΦ_fd hΦ_inj (fun q : ℝ × ℝ ↦ G ((q.1 : T), (q.2 : T)))]
  refine setIntegral_congr_fun hTri_open.measurableSet fun q hq ↦ ?_
  rw [smul_eq_mul, hΦ_det q hq]
  have hinv := fput_involution_and_jacobian hq.1 hq.2.1 hq.2.2
  have hq1 : toIcoTwoPi (q.1 : T) = q.1 := toIcoTwoPi_coe_of_mem ⟨(hq.1.trans hq.2.1).le, hq.2.2⟩
  have hq2 : toIcoTwoPi (q.2 : T) = q.2 := toIcoTwoPi_coe_of_mem ⟨hq.1.le, hq.2.1.trans hq.2.2⟩
  have hΦ1 : toIcoTwoPi ((Φ q).1 : T) = (Φ q).1 :=
    toIcoTwoPi_coe_of_mem ⟨(hinv.1.1.trans hinv.1.2.1).le, hinv.1.2.2⟩
  have hΦ2 : toIcoTwoPi ((Φ q).2 : T) = (Φ q).2 :=
    toIcoTwoPi_coe_of_mem ⟨hinv.1.1.le, hinv.1.2.1.trans hinv.1.2.2⟩
  have hm1 : fputResonantMap (q.1 : T) (q.2 : T) = ((Φ q).1 : T) := by
    rw [fputResonantMap_def, hq1, hq2, ← fputBranchGt_eq_fputResonantReal hq.2.1.le]
    dsimp [Φ]; rw [AddCircle.coe_period, add_zero]
  have hm3 : fputFourthFreq (q.1 : T) (q.2 : T) = ((Φ q).2 : T) := by
    rw [fputFourthFreq_def, hm1]; dsimp [Φ]; rw [AddCircle.coe_period, add_zero]
  have hm1' : fputResonantMap ((Φ q).1 : T) ((Φ q).2 : T) = (q.1 : T) := by
    rw [fputResonantMap_def, hΦ1, hΦ2, ← fputBranchGt_eq_fputResonantReal hinv.1.2.1.le]
    have := hinv.2.1
    rw [show fputBranchGt (Φ q).1 (Φ q).2 = q.1 - 2 * Real.pi by dsimp [Φ]; linarith,
      QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero]
  have hm3' : fputFourthFreq ((Φ q).1 : T) ((Φ q).2 : T) = (q.2 : T) := by
    rw [fputFourthFreq_def, hm1']; dsimp [Φ]; rw [AddCircle.coe_period]; abel
  have hF13_ne :=
    (Real.sqrt_pos.mpr (fputDenominatorPlus_pos ((Φ q).1 : T) ((Φ q).2 : T))).ne'
  dsimp only [G, H]
  rw [fputCollisionIntegrand_def, fputCollisionIntegrand_def, hm1, hm3, hm1', hm3']
  field_simp [hF13_ne]; ring

/-- Four-way weak formulation of the FPUT collision operator. -/
theorem integral_mul_fputCollisionOp {f φ : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) :
    ∫ ξ₀, φ ξ₀ * fputCollisionOp f ξ₀ ∂brillouinMeasure =
      (1 / 4 : ℝ) * ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        (φ p.1 + φ (fputResonantMap p.1 p.2) - φ p.2 - φ (fputFourthFreq p.1 p.2)) *
          fputCollisionIntegrand f p.1 p.2
      ∂(brillouinMeasure.prod brillouinMeasure) := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set Cφ := max Mφ 0
  have hCφ0 : 0 ≤ Cφ := le_max_right Mφ 0
  have hCφ : ∀ ξ, |φ ξ| ≤ Cφ := fun ξ ↦ by
    rw [← Real.norm_eq_abs]; exact (hMφ ξ trivial).trans (le_max_left _ _)
  have hint1 := integrable_bdd_mul_fputCollisionIntegrand (ψ := fun p : T × T ↦ φ p.1) hf
    (hφ.measurable.comp measurable_fst) hCφ0 fun p ↦ hCφ p.1
  have hint2 := integrable_bdd_mul_fputCollisionIntegrand (ψ := fun p : T × T ↦ φ p.2) hf
    (hφ.measurable.comp measurable_snd) hCφ0 fun p ↦ hCφ p.2
  have hint_a := integrable_bdd_mul_fputCollisionIntegrand
    (ψ := fun p : T × T ↦ φ p.1 - φ p.2) hf
    ((hφ.measurable.comp measurable_fst).sub (hφ.measurable.comp measurable_snd))
    (by positivity : 0 ≤ 2 * Cφ) fun p ↦ (abs_sub _ _).trans (by linarith [hCφ p.1, hCφ p.2])
  have hint_b := integrable_bdd_mul_fputCollisionIntegrand
    (ψ := fun p : T × T ↦ φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) hf
    ((hφ.measurable.comp measurable_uncurry_fputResonantMap).sub
      (hφ.measurable.comp measurable_fputFourthFreq_uncurry))
    (by positivity : 0 ≤ 2 * Cφ)
    fun p ↦ (abs_sub _ _).trans
      (by linarith [hCφ (fputResonantMap p.1 p.2), hCφ (fputFourthFreq p.1 p.2)])
  have h1 : ∫ ξ₀, φ ξ₀ * fputCollisionOp f ξ₀ ∂brillouinMeasure =
      ∫ p : T × T, φ p.1 * fputCollisionIntegrand f p.1 p.2
        ∂(brillouinMeasure.prod brillouinMeasure) := by
    rw [MeasureTheory.integral_prod _ hint1]
    exact integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ by
      dsimp only; rw [fputCollisionOp_def, ← integral_const_mul])
  have hsw : ∫ p : T × T, φ p.1 * fputCollisionIntegrand f p.1 p.2
        ∂(brillouinMeasure.prod brillouinMeasure) =
      -∫ p : T × T, φ p.2 * fputCollisionIntegrand f p.1 p.2
        ∂(brillouinMeasure.prod brillouinMeasure) := by
    conv_lhs => rw [← MeasureTheory.integral_prod_swap
      (fun p : T × T ↦ φ p.1 * fputCollisionIntegrand f p.1 p.2)]
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp [Prod.swap]; rw [fputCollisionIntegrand_swap_symm]; ring)
  have hsub := integral_sub hint1 hint2
  rw [show (fun p : T × T ↦ φ p.1 * fputCollisionIntegrand f p.1 p.2 -
      φ p.2 * fputCollisionIntegrand f p.1 p.2) =
      fun p ↦ (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2 from
    funext fun _ ↦ by ring] at hsub
  have hadd := integral_add hint_a hint_b
  rw [show (fun p : T × T ↦ (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2 +
      (φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) *
        fputCollisionIntegrand f p.1 p.2) =
      fun p ↦ (φ p.1 + φ (fputResonantMap p.1 p.2) - φ p.2 - φ (fputFourthFreq p.1 p.2)) *
        fputCollisionIntegrand f p.1 p.2 from funext fun _ ↦ by ring] at hadd
  linarith [integral_fput_involution_eq hf hφ]

/-- Conservation of phonon mass $\int_{\mathbb{T}} \mathcal{C}(f)(\xi)\,\mathrm{d}\xi = 0$
for continuous $f$. -/
theorem phononMass_fputCollisionOp_eq_zero {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    phononMass (fputCollisionOp f) = 0 := by
  have h := integral_mul_fputCollisionOp (φ := fun _ ↦ (1 : ℝ)) hf continuous_const
  rw [phononMass_def]; simpa using h

/-- Conservation of phonon energy $\int_{\mathbb{T}} \omega(\xi)\,\mathcal{C}(f)(\xi)\,\mathrm{d}\xi
= 0$ for continuous $f$. -/
theorem phononEnergy_fputCollisionOp_eq_zero {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) : phononEnergy fputDispersion (fputCollisionOp f) = 0 := by
  rw [phononEnergy_def, integral_mul_fputCollisionOp hf continuous_fputDispersion]
  have h0 : ∀ p : T × T,
      (fputDispersion p.1 + fputDispersion (fputResonantMap p.1 p.2) - fputDispersion p.2 -
        fputDispersion (fputFourthFreq p.1 p.2)) * fputCollisionIntegrand f p.1 p.2 = 0 :=
    fun p ↦ by
      rw [show fputDispersion p.1 + fputDispersion (fputResonantMap p.1 p.2) -
          fputDispersion p.2 - fputDispersion (fputFourthFreq p.1 p.2) = 0 by
        linarith [fputResonantMap_energy_conservation p.1 p.2], zero_mul]
  simp [h0]

/-- Integral $H$-theorem entropy dissipation identity for strictly positive continuous distributions
on $\mathbb{T}$. -/
theorem fput_entropy_dissipation_eq {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) (hpos : ∀ ξ, 0 < f ξ) :
    ∫ ξ₀, (f ξ₀)⁻¹ * fputCollisionOp f ξ₀ ∂brillouinMeasure =
      (1 / 4 : ℝ) * ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)) *
          (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2)) *
          ((f p.1)⁻¹ + (f (fputResonantMap p.1 p.2))⁻¹ -
            (f p.2)⁻¹ - (f (fputFourthFreq p.1 p.2))⁻¹) ^ 2
      ∂(brillouinMeasure.prod brillouinMeasure) := by
  rw [integral_mul_fputCollisionOp (φ := fun ξ ↦ (f ξ)⁻¹) hf (hf.inv₀ fun ξ ↦ (hpos ξ).ne')]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have hid := (cubicCollisionBracket_entropy_pointwise (hpos p.1)
    (hpos (fputResonantMap p.1 p.2)) (hpos p.2) (hpos (fputFourthFreq p.1 p.2))).1
  dsimp only; rw [fputCollisionIntegrand_def]; linear_combination
    (4 * (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
      fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2))) * hid

/-- $H$-theorem nonnegativity $\int_{\mathbb{T}} f^{-1} \mathcal{C}(f) \ge 0$. -/
theorem fput_entropy_dissipation_nonneg {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) (hpos : ∀ ξ, 0 < f ξ) :
    0 ≤ ∫ ξ₀, (f ξ₀)⁻¹ * fputCollisionOp f ξ₀ ∂brillouinMeasure := by
  rw [fput_entropy_dissipation_eq hf hpos]
  refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
  exact mul_nonneg (mul_nonneg (fputWeight_le p.1 p.2).1
    (mul_nonneg (mul_nonneg (mul_nonneg (hpos _).le (hpos _).le) (hpos _).le) (hpos _).le))
    (sq_nonneg _)

/-- Entropy dissipation vanishes iff $1/f$ is an a.e. collisional invariant of `fputResonantMap`.
-/
theorem fput_entropy_dissipation_eq_zero_iff {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) (hpos : ∀ ξ, 0 < f ξ) :
    ∫ ξ₀, (f ξ₀)⁻¹ * fputCollisionOp f ξ₀ ∂brillouinMeasure = 0 ↔
      IsCollisionalInvariantAE fputResonantMap (fun ξ ↦ (f ξ)⁻¹) := by
  let D : T × T → ℝ := fun p ↦
    (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
        fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)) *
      (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2)) *
      ((f p.1)⁻¹ + (f (fputResonantMap p.1 p.2))⁻¹ -
        (f p.2)⁻¹ - (f (fputFourthFreq p.1 p.2))⁻¹) ^ 2
  have hD_nn : ∀ p, 0 ≤ D p := fun p ↦
    mul_nonneg (mul_nonneg (fputWeight_le p.1 p.2).1
      (mul_nonneg (mul_nonneg (mul_nonneg (hpos _).le (hpos _).le) (hpos _).le) (hpos _).le))
      (sq_nonneg _)
  have hD_int : Integrable D (brillouinMeasure.prod brillouinMeasure) := by
    have hinv_c : Continuous fun ξ ↦ (f ξ)⁻¹ := hf.inv₀ fun ξ ↦ (hpos ξ).ne'
    obtain ⟨Mi, hMi⟩ := isCompact_univ.exists_bound_of_continuousOn hinv_c.continuousOn
    set Ci := max Mi 0
    have hCi : ∀ ξ, |(f ξ)⁻¹| ≤ Ci := fun ξ ↦ by
      rw [← Real.norm_eq_abs]; exact (hMi ξ trivial).trans (le_max_left _ _)
    have hD_eq : D = fun p ↦
        ((f p.1)⁻¹ + (f (fputResonantMap p.1 p.2))⁻¹ - (f p.2)⁻¹ -
          (f (fputFourthFreq p.1 p.2))⁻¹) * fputCollisionIntegrand f p.1 p.2 :=
      funext fun p ↦ by
        have hid := (cubicCollisionBracket_entropy_pointwise (hpos p.1)
          (hpos (fputResonantMap p.1 p.2)) (hpos p.2) (hpos (fputFourthFreq p.1 p.2))).1
        dsimp only [D]; rw [fputCollisionIntegrand_def]
        linear_combination -(4 * (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) *
          fputDispersion p.2 * fputDispersion (fputFourthFreq p.1 p.2) /
            Real.sqrt (fputDenominatorPlus p.1 p.2))) * hid
    rw [hD_eq]
    refine integrable_bdd_mul_fputCollisionIntegrand
      (ψ := fun p : T × T ↦ (f p.1)⁻¹ + (f (fputResonantMap p.1 p.2))⁻¹ - (f p.2)⁻¹ -
        (f (fputFourthFreq p.1 p.2))⁻¹) hf
      ((((hinv_c.measurable.comp measurable_fst).add
        (hinv_c.measurable.comp measurable_uncurry_fputResonantMap)).sub
        (hinv_c.measurable.comp measurable_snd)).sub
        (hinv_c.measurable.comp measurable_fputFourthFreq_uncurry))
      (show 0 ≤ 4 * Ci by have := le_max_right Mi 0; positivity) fun p ↦ by
        linarith [abs_sub ((f p.1)⁻¹ + (f (fputResonantMap p.1 p.2))⁻¹ - (f p.2)⁻¹)
            (f (fputFourthFreq p.1 p.2))⁻¹,
          abs_sub ((f p.1)⁻¹ + (f (fputResonantMap p.1 p.2))⁻¹) (f p.2)⁻¹,
          abs_add_le (f p.1)⁻¹ (f (fputResonantMap p.1 p.2))⁻¹,
          hCi p.1, hCi (fputResonantMap p.1 p.2), hCi p.2, hCi (fputFourthFreq p.1 p.2)]
  rw [fput_entropy_dissipation_eq hf hpos, mul_eq_zero,
    or_iff_right (by positivity : (1 / 4 : ℝ) ≠ 0),
    integral_eq_zero_iff_of_nonneg hD_nn hD_int, isCollisionalInvariantAE_def]
  have hae_pos : ∀ᵐ p : T × T ∂(brillouinMeasure.prod brillouinMeasure),
      0 < fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
        fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2) := by
    have hne0 : ∀ᵐ ξ : T ∂brillouinMeasure, ξ ≠ 0 := ae_ne_zero_brillouinMeasure
    have h4 : QuasiMeasurePreserving (Function.uncurry fputFourthFreq)
        (brillouinMeasure.prod brillouinMeasure) brillouinMeasure := by
      rw [show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
        funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2]
      exact quasiMeasurePreserving_fputResonantMap.comp
        Measure.measurePreserving_swap.quasiMeasurePreserving
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := brillouinMeasure)
        (ν := brillouinMeasure)).ae hne0,
      (Measure.quasiMeasurePreserving_snd (μ := brillouinMeasure)
        (ν := brillouinMeasure)).ae hne0,
      quasiMeasurePreserving_fputResonantMap.ae hne0, h4.ae hne0] with p h0 h2 h1 h3
    exact div_pos (mul_pos (mul_pos (mul_pos ((fputDispersion_pos_iff _).mpr h0)
        ((fputDispersion_pos_iff _).mpr h1)) ((fputDispersion_pos_iff _).mpr h2))
      ((fputDispersion_pos_iff _).mpr h3)) (Real.sqrt_pos.mpr (fputDenominatorPlus_pos _ _))
  constructor
  · intro hzero; filter_upwards [hzero, hae_pos] with p hp hwp
    have hprod_pos : 0 < (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) *
        fputDispersion p.2 * fputDispersion (fputFourthFreq p.1 p.2) /
          Real.sqrt (fputDenominatorPlus p.1 p.2)) *
        (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2)) :=
      mul_pos hwp (mul_pos (mul_pos (mul_pos (hpos _) (hpos _)) (hpos _)) (hpos _))
    dsimp only [D, Pi.zero_apply] at hp
    rwa [mul_eq_zero, or_iff_right hprod_pos.ne', sq_eq_zero_iff, fputFourthFreq_def] at hp
  · intro hinv; filter_upwards [hinv] with p hp
    dsimp only [D, Pi.zero_apply]; rw [fputFourthFreq_def, hp]; ring

end KineticWaveProperties

end Papers.arxiv_2606_01358

end
end
