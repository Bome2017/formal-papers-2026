module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.NonzeroThetaLinear
public import Papers.arxiv_2610_07598.SobolevModeBounds

import Papers.arxiv_2610_07598.FourierModes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shared Advective Harmonic Analysis and Bounds for `I₁` and `I₂`

Unscaled raw inner-product terms `modeAdvectInnerTerm1`..`5`, reusable `MemLp` / `A₁`-`A₂` /
exponential-Young convolution infrastructure (`sqrt_rpow_mul`, `sqrt_inv_mul`), and generic
parametric advective estimates `advect_term1_bound` (`I₁` / `J₇`) for Nangao Zhang, *Stability
threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598v1`,
Section 4), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Raw Unscaled Inner-Product Terms (`I₁..I₅` and `J₇..J₁₁`) -/

/-- Unscaled first advective inner-product term `-Re⟨f_k, N_k⟩`. -/
noncomputable def modeAdvectInnerTerm1 (D : VerticalDomain) (fk Nk : ℝ → ℂ) : ℝ := -yInnerRe D fk Nk

theorem modeAdvectInnerTerm1_def (D : VerticalDomain) (fk Nk : ℝ → ℂ) :
    modeAdvectInnerTerm1 D fk Nk = -yInnerRe D fk Nk := by rfl

/-- Unscaled second advective inner-product term `-α^{1/2} |k|^{-1/2} Re⟨∂_y f_k, ∂_y N_k⟩`. -/
noncomputable def modeAdvectInnerTerm2 (D : VerticalDomain) (α : ℝ) (k : ℤ)
    (fk Nk : ℝ → ℂ) : ℝ :=
  -α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D (dyFun fk) (dyFun Nk)

theorem modeAdvectInnerTerm2_def (D : VerticalDomain) (α : ℝ) (k : ℤ) (fk Nk : ℝ → ℂ) :
    modeAdvectInnerTerm2 D α k fk Nk =
      -α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D (dyFun fk) (dyFun Nk) := by rfl

/-- Unscaled third advective inner-product term `|k|⁻¹ Re⟨iky ∂_y f_k, N_k⟩`. -/
noncomputable def modeAdvectInnerTerm3 (D : VerticalDomain) (k : ℤ) (fk Nk : ℝ → ℂ) : ℝ :=
  |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun fk y) Nk

theorem modeAdvectInnerTerm3_def (D : VerticalDomain) (k : ℤ) (fk Nk : ℝ → ℂ) :
    modeAdvectInnerTerm3 D k fk Nk =
      |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun fk y) Nk := by rfl

/-- Unscaled fourth advective inner-product term `|k|⁻¹ Re⟨ik f_k, N_k⟩`. -/
noncomputable def modeAdvectInnerTerm4 (D : VerticalDomain) (k : ℤ) (fk Nk : ℝ → ℂ) : ℝ :=
  |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * fk y) Nk

theorem modeAdvectInnerTerm4_def (D : VerticalDomain) (k : ℤ) (fk Nk : ℝ → ℂ) :
    modeAdvectInnerTerm4 D k fk Nk =
      |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * fk y) Nk := by rfl

/-- Unscaled fifth advective inner-product term `-α^{-1/2} |k|^{1/2} Re⟨y² f_k, N_k⟩`. -/
noncomputable def modeAdvectInnerTerm5 (D : VerticalDomain) (α : ℝ) (k : ℤ)
    (fk Nk : ℝ → ℂ) : ℝ :=
  -α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * fk y) Nk

theorem modeAdvectInnerTerm5_def (D : VerticalDomain) (α : ℝ) (k : ℤ) (fk Nk : ℝ → ℂ) :
    modeAdvectInnerTerm5 D α k fk Nk = -α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * fk y) Nk := by rfl

theorem modeThetaConvectiveTerm1_eq (D : VerticalDomain) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm1 D θk Nθ = modeAdvectInnerTerm1 D θk Nθ := by
  rw [modeThetaConvectiveTerm1_def, modeAdvectInnerTerm1_def]

theorem modeThetaConvectiveTerm2_eq (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm2 D μ k θk Nθ = (2 : ℝ) ^ (-7 : ℤ) * modeAdvectInnerTerm2 D μ k θk Nθ :=
  by rw [modeThetaConvectiveTerm2_def, modeAdvectInnerTerm2_def]; ring

theorem modeThetaConvectiveTerm3_eq (D : VerticalDomain) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm3 D k θk Nθ = (2 : ℝ) ^ (-10 : ℤ) * modeAdvectInnerTerm3 D k θk Nθ :=
  by rw [modeThetaConvectiveTerm3_def, modeAdvectInnerTerm3_def]; ring

theorem modeThetaConvectiveTerm4_eq (D : VerticalDomain) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm4 D k θk Nθ = (2 : ℝ) ^ (-11 : ℤ) * modeAdvectInnerTerm4 D k θk Nθ :=
  by rw [modeThetaConvectiveTerm4_def, modeAdvectInnerTerm4_def]; ring

theorem modeThetaConvectiveTerm5_eq (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm5 D μ k θk Nθ = (2 : ℝ) ^ (-9 : ℤ) * modeAdvectInnerTerm5 D μ k θk Nθ :=
  by rw [modeThetaConvectiveTerm5_def, modeAdvectInnerTerm5_def]; ring

/-! ### 2. Reusable Calculus, `MemLp`, `A₁ / A₂`, and Series Helpers -/

theorem memLp_mul_top_left {D : VerticalDomain} {g f : ℝ → ℂ}
    (hg : MemLp g ⊤ D.measure) (hf : MemLp f 2 D.measure) : MemLp (fun y ↦ g y * f y) 2 D.measure :=
  (hf.norm.const_mul (ySupNorm D g)).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    ((ae_norm_le_ySupNorm hg).mono fun _ hy ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))

theorem memLp_mul_top_right {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g ⊤ D.measure) : MemLp (fun y ↦ f y * g y) 2 D.measure :=
  (memLp_mul_top_left hg hf).ae_eq (ae_of_all _ fun _ ↦ mul_comm _ _)

theorem memLp_top_of_reg {D : VerticalDomain} {g : ℝ → ℂ} (hg : ModeProfileRegular D g) :
    MemLp g ⊤ D.measure := memLp_top_of_memLp_dy hg.diff_g hg.memLp_g hg.memLp_dy

theorem memLp_top_dy_of_reg {D : VerticalDomain} {g : ℝ → ℂ} (hg : ModeProfileRegular D g) :
    MemLp (dyFun g) ⊤ D.measure :=
  memLp_top_of_memLp_dy hg.diff_dy hg.memLp_dy (dyFun_dyFun g ▸ hg.memLp_dyy)

theorem memLp_top_y_mul_dyFun_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    MemLp (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) ⊤ D.measure :=
  memLp_top_of_memLp_dy (fun y ↦ ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_id y)).differentiableAt).mul (regφ.diff_dy y)) regφ.memLp_y_dy
    (dyFun_y_mul_dyFun regφ.diff_dy ▸ regφ.memLp_dy.add (memLp_y_dyyFun_of_modeLap regφ hyω hlap))

theorem dyFun_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    dyFun (fun y ↦ c * f y) = fun y ↦ c * dyFun f y :=
  funext fun y ↦ by simp only [dyFun_apply]; exact ((hf y).hasDerivAt.const_mul c).deriv

theorem dyFun_mul_of_diff {f g : ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dyFun (fun y ↦ f y * g y) = fun y ↦ dyFun f y * g y + f y * dyFun g y :=
  funext fun y ↦ by simp only [dyFun_apply]; exact ((hf y).hasDerivAt.mul (hg y).hasDerivAt).deriv

theorem dyFun_sub_of_diff {f g : ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dyFun (fun y ↦ f y - g y) = fun y ↦ dyFun f y - dyFun g y :=
  funext fun y ↦ by simp only [dyFun_apply]; exact ((hf y).hasDerivAt.sub (hg y).hasDerivAt).deriv

theorem dyFun_ofReal (g : ℝ → ℝ) :
    dyFun (fun y : ℝ ↦ (g y : ℂ)) = fun y ↦ ((dyFun g y : ℝ) : ℂ) := by
  ext y; simp only [dyFun_apply]
  by_cases hd : DifferentiableAt ℝ g y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ (g z : ℂ)) y := fun hc ↦
      hd (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
      Complex.ofReal_zero]

theorem memLp_top_of_zeroReg {D : VerticalDomain} {g : ℝ → ℝ} (hg : ZeroModeRegular D g) :
    MemLp (fun y : ℝ ↦ (g y : ℂ)) ⊤ D.measure :=
  memLp_top_of_memLp_dy (fun y ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
    (hg.diff_g y).hasDerivAt).differentiableAt) (Complex.ofRealCLM.comp_memLp' hg.memLp_g)
    (dyFun_ofReal g ▸ Complex.ofRealCLM.comp_memLp' hg.memLp_dy)

theorem dyFun_eq_of_eqOn_domainSet (D : VerticalDomain) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (heq : ∀ y ∈ D.domainSet, g₁ y = g₂ y) {y : ℝ} (hy : y ∈ D.domainSet) :
    dyFun g₁ y = dyFun g₂ y := by
  have hU := D.uniqueDiffOn_domainSet y hy
  rw [dyFun_apply, dyFun_apply, ← (hg₁ y).derivWithin hU, ← (hg₂ y).derivWithin hU]
  exact derivWithin_congr heq (heq y hy)

theorem ySupNorm_const_mul {D : VerticalDomain} (c : ℂ) (g : ℝ → ℂ) :
    ySupNorm D (fun y ↦ c * g y) = ‖c‖ * ySupNorm D g := by
  rw [ySupNorm_def, show (fun y ↦ c * g y) = c • g from rfl, eLpNorm_const_smul,
    ENNReal.toReal_mul, ← ySupNorm_def]; simp [eNorm_eq_nnNorm]

theorem ySupNorm_ofReal (D : VerticalDomain) (g : ℝ → ℝ) :
    ySupNorm D (fun y : ℝ ↦ (g y : ℂ)) = ySupNorm D g := by
  rw [ySupNorm_def, ySupNorm_def]; congr 1
  by_cases hg : AEStronglyMeasurable g D.measure
  · exact le_antisymm (eLpNorm_mono_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hg)
      (ae_of_all _ fun _ ↦ by simp)) (eLpNorm_mono_ae hg (ae_of_all _ fun _ ↦ by simp))
  · rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable fun hc ↦
      hg (Complex.continuous_re.comp_aestronglyMeasurable hc)]

theorem yInnerRe_y_mul_left (D : VerticalDomain) (f₁ f₂ : ℝ → ℂ) :
    yInnerRe D (fun y ↦ (y : ℂ) * f₁ y) f₂ = yInnerRe D f₁ (fun y ↦ (y : ℂ) * f₂ y) := by
  rw [yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]; congr 2; ext y
  rw [map_mul, Complex.conj_ofReal]; ring

theorem yNorm_I_mul_intCast (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    yNorm D (fun y ↦ Complex.I * (k : ℂ) * g y) = |(k : ℝ)| * yNorm D g := by
  rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
  simp_rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

theorem abs_yInnerRe_dyFun_mul_le {D : VerticalDomain} {ψ g h : ℝ → ℂ}
    (hψ_diff : Differentiable ℝ ψ) (hψ : MemLp ψ 2 D.measure) (hdψ : MemLp (dyFun ψ) 2 D.measure)
    (hgh_diff : Differentiable ℝ fun y ↦ g y * h y) (hg_top : MemLp g ⊤ D.measure)
    (hh : MemLp h 2 D.measure) (hdgh : MemLp (dyFun fun y ↦ g y * h y) 2 D.measure)
    (hbdry : ∀ y ∈ D.boundarySet, ψ y = 0 ∨ g y * h y = 0) :
    |yInnerRe D ψ (dyFun fun y ↦ g y * h y)| ≤ yNorm D (dyFun ψ) * ySupNorm D g * yNorm D h := by
  rw [yInnerRe_comm, yInnerRe_dyFun_left (f := fun y ↦ g y * h y) hgh_diff hψ_diff
    (memLp_mul_top_left hg_top hh) hψ hdgh hdψ (fun y hy ↦ (hbdry y hy).symm), abs_neg,
    yInnerRe_comm]
  exact (abs_yInnerRe_mul_right_le hg_top hdψ hh).trans_eq (by ring)

theorem InFreqA1.rpow_le {k l : ℤ} (h : InFreqA1 k l) (p : ℝ) :
    |(k : ℝ)| ^ p ≤ max ((3 / 2 : ℝ) ^ p) ((2 : ℝ) ^ (-p)) * |(l : ℝ)| ^ p := by
  have h' := (inFreqA1_iff k l).mp h
  have hk0 : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h'.1)
  have hl0 : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h'.2.1)
  rcases le_or_gt 0 p with hp | hp
  · exact ((Real.rpow_le_rpow hk0.le h.abs_le hp).trans_eq (Real.mul_rpow (by norm_num)
      hl0.le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hl0.le p))
  · have hdiv : (2 : ℝ)⁻¹ * |(l : ℝ)| ≤ |(k : ℝ)| := by linarith [h.le_abs]
    exact ((Real.rpow_le_rpow_of_nonpos (by positivity) hdiv hp.le).trans_eq
      (by rw [Real.mul_rpow (by norm_num) hl0.le, Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hl0.le p))

private theorem InFreqA1.rpow_le_nn {k l : ℤ} (h : InFreqA1 k l) {p : ℝ} (hp : 0 ≤ p) :
    |(k : ℝ)| ^ p ≤ (3 / 2 : ℝ) ^ p * |(l : ℝ)| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) h.abs_le hp).trans_eq
    (Real.mul_rpow (by norm_num) (abs_nonneg _))

private theorem InFreqA1.sub_rpow_le {k l : ℤ} (h : InFreqA1 k l) {p : ℝ} (hp : 0 ≤ p) :
    |((k - l : ℤ) : ℝ)| ^ p ≤ (2 : ℝ) ^ (-p) * |(l : ℝ)| ^ p := by
  have h2 : (2 : ℝ) * |((k - l : ℤ) : ℝ)| ≤ |(l : ℝ)| := by
    exact_mod_cast ((inFreqA1_iff k l).mp h).2.2.2
  have hsub : |((k - l : ℤ) : ℝ)| ≤ (2 : ℝ)⁻¹ * |(l : ℝ)| := by linarith
  exact (Real.rpow_le_rpow (abs_nonneg _) hsub hp).trans_eq
    (by rw [Real.mul_rpow (by norm_num) (abs_nonneg _), Real.inv_rpow two_pos.le,
      ← Real.rpow_neg two_pos.le])

private theorem InFreqA2.lt_two_rpow {k l : ℤ} (h : InFreqA2 k l) {p : ℝ} (hp : 0 ≤ p) :
    |(l : ℝ)| ^ p ≤ (2 : ℝ) ^ p * |((k - l : ℤ) : ℝ)| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) h.lt_abs.le hp).trans_eq
    (Real.mul_rpow two_pos.le (abs_nonneg _))

private theorem InFreqA2.rpow_le_three {k l : ℤ} (h : InFreqA2 k l) {p : ℝ} (hp : 0 ≤ p) :
    |(k : ℝ)| ^ p ≤ (3 : ℝ) ^ p * |((k - l : ℤ) : ℝ)| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) h.abs_lt_three.le hp).trans_eq
    (Real.mul_rpow (by norm_num) (abs_nonneg _))

private theorem InFreqA2.one_le_two_rpow {k l : ℤ} (h : InFreqA2 k l) {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ (2 : ℝ) ^ q * |(l : ℝ)| ^ (-q) * |((k - l : ℤ) : ℝ)| ^ q := by
  have hl0 : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ((inFreqA2_iff k l).mp h).2.1)
  have h1 := mul_le_mul_of_nonneg_left (h.lt_two_rpow hq) (Real.rpow_nonneg hl0.le (-q))
  rw [← Real.rpow_add hl0, neg_add_cancel, Real.rpow_zero] at h1; exact h1.trans_eq (by ring)

theorem InFreqA1.rpow_split_le {k l : ℤ} (h : InFreqA1 k l) {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) :
    |(k : ℝ)| ^ (p₁ + p₂) ≤ (3 / 2 : ℝ) ^ p₂ * (|(k : ℝ)| ^ p₁ * |(l : ℝ)| ^ p₂) := by
  rw [Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr ((inFreqA1_iff k l).mp h).1))]
  exact (mul_le_mul_of_nonneg_left (h.rpow_le_nn hp₂) (by positivity)).trans_eq (by ring)

theorem InFreqA2.rpow_split_le {k l : ℤ} (h : InFreqA2 k l) {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) :
    |(k : ℝ)| ^ (p₁ + p₂) ≤ (3 : ℝ) ^ p₂ * (|(k : ℝ)| ^ p₁ * |((k - l : ℤ) : ℝ)| ^ p₂) := by
  rw [Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr ((inFreqA2_iff k l).mp h).1))]
  exact (mul_le_mul_of_nonneg_left (h.rpow_le_three hp₂) (by positivity)).trans_eq (by ring)

theorem InFreqA1.rpow_mul_sub_le {k l : ℤ} (h : InFreqA1 k l) {p q r : ℝ} (hq : 0 ≤ q)
    (hr : 0 ≤ r) : |(k : ℝ)| ^ (p + q) * |((k - l : ℤ) : ℝ)| ^ r ≤
      (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ (-r) * (|(k : ℝ)| ^ p * |(l : ℝ)| ^ (q + r)) := by
  have hl0 : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ((inFreqA1_iff k l).mp h).2.1)
  exact (mul_le_mul (h.rpow_split_le (p₁ := p) hq) (h.sub_rpow_le hr) (by positivity)
    (by positivity)).trans_eq (by rw [Real.rpow_add hl0]; ring)

theorem InFreqA2.rpow_mul_one_le {k l : ℤ} (h : InFreqA2 k l) {p q s : ℝ} (hq : 0 ≤ q)
    (hs : 0 ≤ s) : |(k : ℝ)| ^ (p + q) ≤ (3 : ℝ) ^ q * (2 : ℝ) ^ s *
      (|(k : ℝ)| ^ p * |(l : ℝ)| ^ (-s) * |((k - l : ℤ) : ℝ)| ^ (q + s)) := by
  have hkl0 : 0 < |((k - l : ℤ) : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (sub_ne_zero.mpr ((inFreqA2_iff k l).mp h).2.2.1))
  have hm := mul_le_mul (h.rpow_split_le (p₁ := p) hq) (h.one_le_two_rpow hs)
    zero_le_one (by positivity)
  rw [mul_one] at hm; exact hm.trans_eq (by rw [Real.rpow_add hkl0]; ring)

theorem InFreqA2.rpow_mul_l_le {k l : ℤ} (h : InFreqA2 k l) {p q r : ℝ} (hq : 0 ≤ q)
    (hr : 0 ≤ r) : |(k : ℝ)| ^ (p + q) * |(l : ℝ)| ^ r ≤
      (3 : ℝ) ^ q * (2 : ℝ) ^ r * (|(k : ℝ)| ^ p * |((k - l : ℤ) : ℝ)| ^ (q + r)) := by
  have hkl0 : 0 < |((k - l : ℤ) : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (sub_ne_zero.mpr ((inFreqA2_iff k l).mp h).2.2.1))
  exact (mul_le_mul (h.rpow_split_le (p₁ := p) hq) (h.lt_two_rpow hr) (by positivity)
    (by positivity)).trans_eq (by rw [Real.rpow_add hkl0]; ring)

theorem rpow_three_half_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : (3 / 2 : ℝ) ^ a ≤ (3 : ℝ) ^ b :=
  (Real.rpow_le_rpow (by norm_num) (by norm_num) ha).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hab)

theorem le_add_of_inFreq {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) {X A B : ℝ}
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (h1 : InFreqA1 k l → X ≤ A) (h2 : InFreqA2 k l → X ≤ B) :
    X ≤ A + B := by
  rcases inFreqA1_or_inFreqA2 hk hl hkl with h | h
  · exact (h1 h).trans (le_add_of_le_of_nonneg le_rfl hB_nn)
  · exact (h2 h).trans (le_add_of_nonneg_of_le hA_nn le_rfl)

theorem inFreq_rpow_split_le {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l)
    (p₁ p₂ : ℝ) (hp₂ : 0 ≤ p₂) : |(k : ℝ)| ^ (p₁ + p₂) ≤
      (3 / 2 : ℝ) ^ p₂ * (|(k : ℝ)| ^ p₁ * |(l : ℝ)| ^ p₂) +
        (3 : ℝ) ^ p₂ * (|(k : ℝ)| ^ p₁ * |((k - l : ℤ) : ℝ)| ^ p₂) :=
  le_add_of_inFreq hk hl hkl (by positivity) (by positivity)
    (fun h ↦ h.rpow_split_le hp₂) (fun h ↦ h.rpow_split_le hp₂)

private theorem rpow_abs_tsum_int_split_le {p c : ℝ} (hc : 0 ≤ c) {g : ℤ → ℝ}
    (hg : Summable fun l ↦ |g l|) {k : ℤ} (hk : k ≠ 0) :
    Summable (fun l : {l : ℤ // l ≠ 0} ↦ if k = l.1 then 0 else |(k : ℝ)| ^ p * c * |g l.1|) ∧
      |(k : ℝ)| ^ p * (c * |∑' l : ℤ, g l|) ≤ |(k : ℝ)| ^ p * c * |g k| +
        |(k : ℝ)| ^ p * c * |g 0| +
          ∑' l : {l : ℤ // l ≠ 0}, if k = l.1 then 0 else |(k : ℝ)| ^ p * c * |g l.1| := by
  have h0 : ∑' l : ℤ, g l = g 0 + ∑' l : {l : ℤ // l ≠ 0}, g l.1 := by
    rw [hg.of_abs.tsum_eq_add_tsum_ite 0]; congr 1
    change (∑' n : ℤ, if n = 0 then 0 else g n) = ∑' l : ({l : ℤ | l ≠ 0} : Set ℤ), g l.1
    rw [tsum_subtype]; exact tsum_congr fun l ↦ by by_cases hl : l = 0 <;> simp [Set.indicator, hl]
  have hnz : ∑' l : {l : ℤ // l ≠ 0}, g l.1 =
      g k + ∑' l : {l : ℤ // l ≠ 0}, if k = l.1 then 0 else g l.1 := by
    have hsplit := (hg.of_abs.subtype (· ≠ 0)).tsum_eq_add_tsum_ite ⟨k, hk⟩
    simp only [Function.comp_apply] at hsplit; rw [hsplit]; congr 1
    refine tsum_congr fun l ↦ ?_
    by_cases hkl : k = l.1
    · obtain rfl : l = ⟨k, hk⟩ := Subtype.ext hkl.symm; simp
    · simp [hkl, show l ≠ ⟨k, hk⟩ from fun hc' ↦ hkl (congrArg Subtype.val hc').symm]
  have hs_sub : Summable (fun l : {l : ℤ // l ≠ 0} ↦ if k = l.1 then 0 else |g l.1|) :=
    Summable.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
      (fun l ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) (hg.subtype (· ≠ 0))
  have heq : (fun l : {l : ℤ // l ≠ 0} ↦ |(k : ℝ)| ^ p * c * (if k = l.1 then 0 else |g l.1|)) =
      fun l ↦ if k = l.1 then 0 else |(k : ℝ)| ^ p * c * |g l.1| :=
    funext fun l ↦ by split_ifs <;> simp
  refine ⟨heq ▸ hs_sub.mul_left _, ?_⟩
  have hts : |∑' l : {l : ℤ // l ≠ 0}, if k = l.1 then 0 else g l.1| ≤
      ∑' l : {l : ℤ // l ≠ 0}, if k = l.1 then 0 else |g l.1| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hs_sub.congr fun l ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> simp)).trans_eq
      (tsum_congr fun l ↦ by rw [Real.norm_eq_abs]; split_ifs <;> simp)
  have habs : |∑' l : ℤ, g l| ≤
      |g k| + |g 0| + ∑' l : {l : ℤ // l ≠ 0}, if k = l.1 then 0 else |g l.1| := by
    rw [h0, hnz, add_left_comm, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hts)
  calc |(k : ℝ)| ^ p * (c * |∑' l : ℤ, g l|) = (|(k : ℝ)| ^ p * c) * |∑' l : ℤ, g l| := by ring
    _ ≤ (|(k : ℝ)| ^ p * c) * (|g k| + |g 0| +
          ∑' l : {l : ℤ // l ≠ 0}, if k = l.1 then 0 else |g l.1|) :=
        mul_le_mul_of_nonneg_left habs (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hc)
    _ = _ := by rw [mul_add, mul_add, ← tsum_mul_left, ← heq]

/-! ### 3. Exponential Young Convolutions, Cauchy-Schwarz, and Energy/Dissipation Helpers -/

/-- Exponentially weighted nonzero-mode `ℓ¹` sum bound. -/
abbrev ExpNZBound (ν μ δ₀ t : ℝ) (T : {k : ℤ // k ≠ 0} → ℝ) (B : ℝ) : Prop :=
  Summable T ∧ Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k, T k ≤ B

theorem expNZBound_zero (ν μ δ₀ t : ℝ) : ExpNZBound ν μ δ₀ t (fun _ ↦ 0) 0 := by
  simp [ExpNZBound, summable_zero]

theorem expNZBound_mono {ν μ δ₀ t B₁ B₂ : ℝ} {T F : {k : ℤ // k ≠ 0} → ℝ}
    (hT : ∀ k, 0 ≤ T k) (hpt : ∀ k, T k ≤ F k) (hB : B₁ ≤ B₂) (hF : ExpNZBound ν μ δ₀ t F B₁) :
    ExpNZBound ν μ δ₀ t T B₂ :=
  let hS := Summable.of_nonneg_of_le hT hpt hF.1
  ⟨hS, (mul_le_mul_of_nonneg_left (hS.tsum_mono hF.1 hpt)
    (Real.exp_pos _).le).trans (hF.2.trans hB)⟩

theorem expNZBound_add {ν μ δ₀ t B₁ B₂ : ℝ} {F₁ F₂ : {k : ℤ // k ≠ 0} → ℝ}
    (h1 : ExpNZBound ν μ δ₀ t F₁ B₁) (h2 : ExpNZBound ν μ δ₀ t F₂ B₂) :
    ExpNZBound ν μ δ₀ t (fun k ↦ F₁ k + F₂ k) (B₁ + B₂) :=
  ⟨h1.1.add h2.1, by rw [h1.1.tsum_add h2.1, mul_add]; exact add_le_add h1.2 h2.2⟩

theorem expNZBound_const_mul {ν μ δ₀ t c B : ℝ} (hc : 0 ≤ c) {F : {k : ℤ // k ≠ 0} → ℝ}
    (h : ExpNZBound ν μ δ₀ t F B) : ExpNZBound ν μ δ₀ t (fun k ↦ c * F k) (c * B) :=
  ⟨h.1.mul_left c, by rw [tsum_mul_left, mul_left_comm]; exact mul_le_mul_of_nonneg_left h.2 hc⟩

theorem expNZBound_tsum_add {ν μ δ₀ t B₁ B₂ : ℝ}
    {F₁ F₂ : {k : ℤ // k ≠ 0} → {l : ℤ // l ≠ 0} → ℝ}
    (h1 : (∀ k, Summable (F₁ k)) ∧ ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, F₁ k l) B₁)
    (h2 : (∀ k, Summable (F₂ k)) ∧ ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, F₂ k l) B₂) :
    (∀ k, Summable fun l ↦ F₁ k l + F₂ k l) ∧
      ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, (F₁ k l + F₂ k l)) (B₁ + B₂) :=
  ⟨fun k ↦ (h1.1 k).add (h2.1 k), by
    simpa only [← funext fun k ↦ (h1.1 k).tsum_add (h2.1 k)] using expNZBound_add h1.2 h2.2⟩

theorem expNZBound_tsum_const_mul {ν μ δ₀ t c B : ℝ} (hc : 0 ≤ c)
    {F : {k : ℤ // k ≠ 0} → {l : ℤ // l ≠ 0} → ℝ}
    (h : (∀ k, Summable (F k)) ∧ ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, F k l) B) :
    (∀ k, Summable fun l ↦ c * F k l) ∧
      ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, c * F k l) (c * B) :=
  ⟨fun k ↦ (h.1 k).mul_left c, by
    simpa only [← funext fun k ↦ tsum_mul_left (f := F k) (a := c)] using
      expNZBound_const_mul hc h.2⟩

theorem expNZBound_of_intSeries {ν μ δ₀ t p : ℝ}
    {T_abs c : ℤ → ℝ} {g : ℤ → ℤ → ℝ} {M_diag M_zero : {k : ℤ // k ≠ 0} → ℝ}
    {Maj : {k : ℤ // k ≠ 0} → {l : ℤ // l ≠ 0} → ℝ} {B_diag B_zero B_nz : ℝ}
    (hc : ∀ k : ℤ, k ≠ 0 → 0 ≤ c k)
    (hT_eq : ∀ k : {k : ℤ // k ≠ 0}, T_abs k.1 = |(k.1 : ℝ)| ^ p * (c k.1 * |∑' l : ℤ, g k.1 l|))
    (hg_sum : ∀ k : ℤ, k ≠ 0 → Summable fun l : ℤ ↦ |g k l|)
    (hdiag : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ p * c k.1 * |g k.1 k.1| ≤ M_diag k)
    (hzero : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ p * c k.1 * |g k.1 0| ≤ M_zero k)
    (hnz : ∀ k l : {k : ℤ // k ≠ 0}, k.1 ≠ l.1 → |(k.1 : ℝ)| ^ p * c k.1 * |g k.1 l.1| ≤ Maj k l)
    (hMaj_diag : ∀ k, 0 ≤ Maj k k) (hs_Maj : ∀ k, Summable (Maj k))
    (hb_diag : ExpNZBound ν μ δ₀ t M_diag B_diag) (hb_zero : ExpNZBound ν μ δ₀ t M_zero B_zero)
    (hb_nz : ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, Maj k l) B_nz) :
    ExpNZBound ν μ δ₀ t (fun k ↦ T_abs k.1) (B_diag + B_zero + B_nz) := by
  refine expNZBound_mono (fun k ↦ by rw [hT_eq k]; positivity [hc k.1 k.2]) (fun k ↦ ?_) le_rfl
    (expNZBound_add (expNZBound_add hb_diag hb_zero) hb_nz)
  have hr := rpow_abs_tsum_int_split_le (p := p) (hc k.1 k.2) (hg_sum k.1 k.2) k.2
  have hts : (∑' l : {l : ℤ // l ≠ 0}, if k.1 = l.1 then 0 else
      |(k.1 : ℝ)| ^ p * c k.1 * |g k.1 l.1|) ≤ ∑' l, Maj k l :=
    hr.1.tsum_mono (hs_Maj k) fun l ↦ by
      by_cases hkl : k.1 = l.1
      · obtain rfl : k = l := Subtype.ext hkl; simp [hMaj_diag k]
      · simp [hkl, hnz k l hkl]
  rw [hT_eq k]; linarith [hr.2, hdiag k, hzero k, hts]

theorem sqrt_const_rpow_mul {c α p D : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) :
    Real.sqrt (c * α ^ p * D) = Real.sqrt c * α ^ (p / 2) * Real.sqrt D := by
  rw [mul_assoc c, Real.sqrt_mul hc, Real.sqrt_mul (Real.rpow_nonneg hα _),
    Real.sqrt_eq_rpow (α ^ p), ← Real.rpow_mul hα, show p * (1 / 2 : ℝ) = p / 2 by ring]; ring

theorem sqrt_rpow_mul {α p D : ℝ} (hα : 0 ≤ α) :
    Real.sqrt (α ^ p * D) = α ^ (p / 2) * Real.sqrt D := by
  simpa using sqrt_const_rpow_mul zero_le_one hα (p := p) (D := D)

theorem sqrt_inv_mul {α D : ℝ} (hα : 0 < α) :
    Real.sqrt (α⁻¹ * D) = α ^ (-(1 / 2 : ℝ)) * Real.sqrt D := by
  rw [← Real.rpow_neg_one α, sqrt_rpow_mul hα.le]; norm_num

private theorem expModeBound_to_sq {ν μ p q δ₀ t A : ℝ} {x : ℤ → ℝ} (hq : 2 * q = p)
    (h : ExpModeBound ν μ p δ₀ t (fun k ↦ x k ^ 2) A) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ (|(k.1 : ℝ)| ^ q * x k.1) ^ 2) ∧
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, (|(k.1 : ℝ)| ^ q * x k.1) ^ 2 ≤ A := by
  have heq : (fun k : {k : ℤ // k ≠ 0} ↦ (|(k.1 : ℝ)| ^ q * x k.1) ^ 2) =
      fun k ↦ |(k.1 : ℝ)| ^ p * x k.1 ^ 2 := funext fun k ↦ by
    rw [mul_pow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
      mul_comm q 2, hq]
  rw [heq]; exact h

theorem expModeBound_rpow_mul {ν μ p₁ q p₂ δ₀ t A : ℝ} {x : ℤ → ℝ} (hpq : p₁ + 2 * q = p₂)
    (h : ExpModeBound ν μ p₂ δ₀ t (fun k ↦ x k ^ 2) A) :
    ExpModeBound ν μ p₁ δ₀ t (fun k ↦ (|(k : ℝ)| ^ q * x k) ^ 2) A := by
  have heq : (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ p₁ * (|(k.1 : ℝ)| ^ q * x k.1) ^ 2) =
      fun k ↦ |(k.1 : ℝ)| ^ p₂ * x k.1 ^ 2 := funext fun k ↦ by
    have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    rw [mul_pow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hk0.le, mul_comm q 2,
      ← mul_assoc, ← Real.rpow_add hk0, hpq]
  exact ⟨heq ▸ h.1, heq ▸ h.2⟩

theorem expModeBound_mul_abs {ν μ p δ₀ t A : ℝ} {x : ℤ → ℝ}
    (h : ExpModeBound ν μ (p + 2) δ₀ t (fun k ↦ x k ^ 2) A) :
    ExpModeBound ν μ p δ₀ t (fun k ↦ (|(k : ℝ)| * x k) ^ 2) A := by
  simpa only [Real.rpow_one] using
    expModeBound_rpow_mul (p₁ := p) (q := 1) (p₂ := p + 2) (by ring) h

theorem expModeBound_sq_yNorm {D : VerticalDomain} {ν μ p δ₀ t A : ℝ} {g : ℤ → ℝ → ℂ}
    (h : ExpModeBound ν μ p δ₀ t (fun k ↦ yNormSq D (g k)) A) :
    ExpModeBound ν μ p δ₀ t (fun k ↦ yNorm D (g k) ^ 2) A := by simpa only [sq_yNorm] using h

theorem expL1Bound_of_rpow {ν μ m α β A δ₀ t : ℝ} (hm : 1 / 2 < m) (hαβ : 2 * β = α)
    {x : ℤ → ℝ} (hx : ∀ k, 0 ≤ x k) (h : ExpModeBound ν μ (2 * m + α) δ₀ t (fun k ↦ x k ^ 2) A) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ β * x k) (pSeriesConst m * Real.sqrt A) :=
  exp_tsum_l1_of_bound hm (fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hx k))
    (expModeBound_rpow_mul (p₁ := 2 * m) (q := β) (p₂ := 2 * m + α) (by linarith) h)

private theorem exp_mul_sqrt_le {ν μ δ₀ t S B : ℝ}
    (h : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * S ≤ B) :
    Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * Real.sqrt S ≤ Real.sqrt B := by
  have he : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) =
      Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _), ← he]
  exact Real.sqrt_le_sqrt h

private theorem young_conv_raw_aux {ν μ δ₀ t c S1 S2 S3 B1 B2 B3 : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t) (hc : 0 ≤ c)
    {U V W : ℤ → ℝ} (hU_nn : ∀ k, 0 ≤ U k) (hV_nn : ∀ l, 0 ≤ V l) (hW_nn : ∀ r, 0 ≤ W r)
    {F : {k : ℤ // k ≠ 0} → {l : ℤ // l ≠ 0} → ℝ}
    (hcongr : ∀ k l : {x : ℤ // x ≠ 0},
      c * (if k.1 = l.1 then 0 else U k.1 * V l.1 * W (k.1 - l.1)) = F k l)
    (hY : Summable (fun p : {k : ℤ // k ≠ 0} × {l : ℤ // l ≠ 0} ↦
        if p.1.1 = p.2.1 then 0 else U p.1.1 * V p.2.1 * W (p.1.1 - p.2.1)) ∧
      ∑' p : {k : ℤ // k ≠ 0} × {l : ℤ // l ≠ 0},
        (if p.1.1 = p.2.1 then 0 else U p.1.1 * V p.2.1 * W (p.1.1 - p.2.1)) ≤ S1 * S2 * S3)
    (h1_nn : 0 ≤ S1) (h2_nn : 0 ≤ S2) (h3_nn : 0 ≤ S3)
    (h1 : Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * S1 ≤ B1)
    (h2 : Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * S2 ≤ B2)
    (h3 : Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * S3 ≤ B3) :
    (∀ k, Summable (F k)) ∧ ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, F k l) (c * (B1 * B2 * B3)) := by
  let G : {k : ℤ // k ≠ 0} × {k : ℤ // k ≠ 0} → ℝ := fun p ↦
    if p.1.1 = p.2.1 then 0 else U p.1.1 * V p.2.1 * W (p.1.1 - p.2.1)
  have hG_nn : ∀ p, 0 ≤ G p := fun p ↦ by
    dsimp [G]; split_ifs <;> positivity [hU_nn p.1.1, hV_nn p.2.1, hW_nn (p.1.1 - p.2.1)]
  have hsplit := (summable_prod_of_nonneg hG_nn).mp hY.1
  set E := Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg hδ₀ (Real.rpow_nonneg
    (by rw [kappaMin_apply]; exact le_min hν hμ) _)) ht)
  have hE2 : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) = E * E := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have hB1_nn : 0 ≤ B1 := (mul_nonneg (Real.exp_pos _).le h1_nn).trans h1
  have hB2_nn : 0 ≤ B2 := (mul_nonneg (Real.exp_pos _).le h2_nn).trans h2
  have hraw : ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l, G (k, l)) (B1 * B2 * B3) := by
    refine ⟨hsplit.2, ?_⟩; rw [← hY.1.tsum_prod' hsplit.1]
    calc Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' p, G p
        = E * E * ∑' p, G p := by rw [hE2]
      _ ≤ E * (E * E * (S1 * S2 * S3)) := (le_mul_of_one_le_left (mul_nonneg (by positivity)
          (tsum_nonneg hG_nn)) hE1).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hY.2 (by positivity)) (Real.exp_pos _).le)
      _ = (E * S1) * (E * S2) * (E * S3) := by ring
      _ ≤ B1 * B2 * B3 := mul_le_mul (mul_le_mul h1 h2 (mul_nonneg (Real.exp_pos _).le h2_nn)
          hB1_nn) h3 (mul_nonneg (Real.exp_pos _).le h3_nn) (mul_nonneg hB1_nn hB2_nn)
  have hcon : (fun k ↦ ∑' l, c * G (k, l)) = fun k ↦ ∑' l, F k l :=
    funext fun k ↦ tsum_congr (hcongr k)
  exact ⟨fun k ↦ ((hsplit.1 k).mul_left c).congr (hcongr k),
    hcon ▸ (expNZBound_tsum_const_mul hc ⟨hsplit.1, hraw⟩).2⟩

theorem cs_exp_rpow {ν μ δ₀ t r₁ r₂ p₁ p₂ p A B : ℝ} {x₁ x₂ : ℤ → ℝ}
    (hr₁ : 2 * p₁ = r₁) (hr₂ : 2 * p₂ = r₂) (hp : p₁ + p₂ = p)
    (hx₁ : ∀ k, 0 ≤ x₁ k) (hx₂ : ∀ k, 0 ≤ x₂ k)
    (h1 : ExpModeBound ν μ r₁ δ₀ t (fun k ↦ x₁ k ^ 2) A)
    (h2 : ExpModeBound ν μ r₂ δ₀ t (fun k ↦ x₂ k ^ 2) B) :
    ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ p * (x₁ k.1 * x₂ k.1))
      (Real.sqrt A * Real.sqrt B) := by
  have q1 := expModeBound_to_sq hr₁ h1; have q2 := expModeBound_to_sq hr₂ h2
  have hcs := tsum_cauchySchwarz_nonzero
    (fun k : {k : ℤ // k ≠ 0} ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hx₁ k.1))
    (fun k : {k : ℤ // k ≠ 0} ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hx₂ k.1)) q1.1 q2.1
  have heq : (fun k : {k : ℤ // k ≠ 0} ↦ (|(k.1 : ℝ)| ^ p₁ * x₁ k.1) * (|(k.1 : ℝ)| ^ p₂ * x₂ k.1))
      = fun k ↦ |(k.1 : ℝ)| ^ p * (x₁ k.1 * x₂ k.1) := funext fun k ↦ by
    rw [← hp, Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2))]; ring
  rw [heq] at hcs; refine ⟨hcs.1, ?_⟩
  set E := Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
  have hE2 : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) = E * E := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
          ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ p * (x₁ k.1 * x₂ k.1)
      ≤ E * E * (Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, (|(k.1 : ℝ)| ^ p₁ * x₁ k.1) ^ 2) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, (|(k.1 : ℝ)| ^ p₂ * x₂ k.1) ^ 2)) := by
        rw [hE2]; exact mul_le_mul_of_nonneg_left hcs.2 (by positivity)
    _ = (E * Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, (|(k.1 : ℝ)| ^ p₁ * x₁ k.1) ^ 2)) *
          (E * Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, (|(k.1 : ℝ)| ^ p₂ * x₂ k.1) ^ 2)) := by ring
    _ ≤ Real.sqrt A * Real.sqrt B :=
        mul_le_mul (exp_mul_sqrt_le q1.2) (exp_mul_sqrt_le q2.2) (by positivity) (by positivity)

theorem young_mode_l2_l2_l1 {ν μ δ₀ t c r₁ r₂ p₁ p₂ A B C : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hr₁ : 2 * p₁ = r₁) (hr₂ : 2 * p₂ = r₂)
    {u v W : ℤ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ l, 0 ≤ v l) (hW_nn : ∀ r, 0 ≤ W r)
    (hU : ExpModeBound ν μ r₁ δ₀ t (fun k ↦ u k ^ 2) A)
    (hV : ExpModeBound ν μ r₂ δ₀ t (fun l ↦ v l ^ 2) B) (hW : ExpL1Bound ν μ δ₀ t W C) :
    (∀ k : {k : ℤ // k ≠ 0}, Summable fun l : {l : ℤ // l ≠ 0} ↦
      c * (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ p₁ * |(l.1 : ℝ)| ^ p₂ *
        u k.1 * v l.1 * W (k.1 - l.1))) ∧
      ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l : {l : ℤ // l ≠ 0}, c * (if k.1 = l.1 then 0 else
        |(k.1 : ℝ)| ^ p₁ * |(l.1 : ℝ)| ^ p₂ * u k.1 * v l.1 * W (k.1 - l.1)))
        (c * (C * Real.sqrt A * Real.sqrt B)) := by
  have qU := expModeBound_to_sq hr₁ hU; have qV := expModeBound_to_sq hr₂ hV
  let U : ℤ → ℝ := fun k ↦ |(k : ℝ)| ^ p₁ * u k; let V : ℤ → ℝ := fun l ↦ |(l : ℝ)| ^ p₂ * v l
  have hu' : ∀ k, 0 ≤ U k := fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hu k)
  have hv' : ∀ l, 0 ≤ V l := fun l ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hv l)
  exact young_conv_raw_aux hν hμ hδ₀ ht hc hu' hv' hW_nn
    (fun k l ↦ by dsimp [U, V]; split_ifs <;> [simp; ring])
    (tsum_young_l2_l2_l1 hu' hv' hW_nn qU.1 qV.1 hW.1)
    (tsum_nonneg fun r : {r : ℤ // r ≠ 0} ↦ hW_nn r.1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hW.2 (exp_mul_sqrt_le qU.2) (exp_mul_sqrt_le qV.2)

theorem young_mode_l2_l1_l2 {ν μ δ₀ t c r₁ r₃ p₁ p₃ A B C : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hr₁ : 2 * p₁ = r₁) (hr₃ : 2 * p₃ = r₃)
    {u V w : ℤ → ℝ} (hu : ∀ k, 0 ≤ u k) (hV_nn : ∀ l, 0 ≤ V l) (hw : ∀ r, 0 ≤ w r)
    (hU : ExpModeBound ν μ r₁ δ₀ t (fun k ↦ u k ^ 2) A) (hV : ExpL1Bound ν μ δ₀ t V B)
    (hW : ExpModeBound ν μ r₃ δ₀ t (fun r ↦ w r ^ 2) C) :
    (∀ k : {k : ℤ // k ≠ 0}, Summable fun l : {l : ℤ // l ≠ 0} ↦
      c * (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ p₁ * V l.1 *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ p₃ * u k.1 * w (k.1 - l.1))) ∧
      ExpNZBound ν μ δ₀ t (fun k ↦ ∑' l : {l : ℤ // l ≠ 0}, c * (if k.1 = l.1 then 0 else
        |(k.1 : ℝ)| ^ p₁ * V l.1 * |((k.1 - l.1 : ℤ) : ℝ)| ^ p₃ * u k.1 * w (k.1 - l.1)))
        (c * (B * Real.sqrt A * Real.sqrt C)) := by
  have qU := expModeBound_to_sq hr₁ hU; have qW := expModeBound_to_sq hr₃ hW
  let U : ℤ → ℝ := fun k ↦ |(k : ℝ)| ^ p₁ * u k; let W : ℤ → ℝ := fun r ↦ |(r : ℝ)| ^ p₃ * w r
  have hu' : ∀ k, 0 ≤ U k := fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hu k)
  have hw' : ∀ r, 0 ≤ W r := fun r ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw r)
  exact young_conv_raw_aux hν hμ hδ₀ ht hc hu' hV_nn hw'
    (fun k l ↦ by dsimp [U, W]; split_ifs <;> [simp; ring])
    (tsum_young_l2_l1_l2 hu' hV_nn hw' qU.1 hV.1 qW.1)
    (tsum_nonneg fun l : {l : ℤ // l ≠ 0} ↦ hV_nn l.1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hV.2 (exp_mul_sqrt_le qU.2) (exp_mul_sqrt_le qW.2)

/-! ### 3b. Parameterized Energy/Dissipation Helpers and Advection Inner-Product Bounds -/

private theorem kappaMin_kappaMin_eq {ν μ α : ℝ} (hκα : kappaMin ν μ ≤ α) :
    kappaMin (kappaMin ν μ) α = kappaMin ν μ := by rw [kappaMin_apply]; exact min_eq_left hκα

private theorem scale_expMode_k {ν μ α p δ₀ t c D₁ D₂ : ℝ} {u : ℤ → ℝ} (hκα : kappaMin ν μ ≤ α)
    (hc : 0 ≤ c) (hD : D₁ ≤ D₂) (h : ExpModeBound (kappaMin ν μ) α p δ₀ t u (c * D₁)) :
    ExpModeBound ν μ p δ₀ t u (c * D₂) :=
  ⟨h.1, (by simpa only [kappaMin_kappaMin_eq hκα] using h.2 :
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ p * u k.1 ≤ c * D₁).trans
    (mul_le_mul_of_nonneg_left hD hc)⟩

private theorem scale_expL1_k {ν μ α δ₀ t c D₁ D₂ : ℝ} {u : ℤ → ℝ} (hκα : kappaMin ν μ ≤ α)
    (hc : 0 ≤ c) (hD : D₁ ≤ D₂) (h : ExpL1Bound (kappaMin ν μ) α δ₀ t u (c * D₁)) :
    ExpL1Bound ν μ δ₀ t u (c * D₂) :=
  ⟨h.1, (by simpa only [kappaMin_kappaMin_eq hκα] using h.2 :
      Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, u k.1 ≤ c * D₁).trans
    (mul_le_mul_of_nonneg_left hD hc)⟩

theorem theta_diss_l2_bounds {D : VerticalDomain} {ν μ m δ₀ t α D_f : ℝ} (hα : 0 < α)
    (hκα : kappaMin ν μ ≤ α) {fk : ℤ → ℝ → ℂ}
    (hsum_Df : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1))
    (hDf_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
        modeThetaDissipation D α k.1 (fk k.1) ≤ D_f) :
    (ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (fk k)) (α ^ (-(1 / 2 : ℝ)) * D_f) ∧
     ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D (fk k)) (α ^ (-(1 / 2 : ℝ)) * D_f) ∧
     ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D (fk k)) (α ^ (-(2 / 3 : ℝ)) * D_f) ∧
     ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (fk k)) (α ^ (-(5 / 6 : ℝ)) * D_f) ∧
     ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ yNormSq D (fk k)) (α⁻¹ * D_f)) ∧
    (ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (dyFun (fk k))) (α⁻¹ * D_f) ∧
     ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (fk k)))
       (α ^ (-(3 / 2 : ℝ)) * D_f) ∧
     ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyyFun (fk k)))
       (α ^ (-(3 / 2 : ℝ)) * D_f)) ∧
    (ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * fk k y) D_f ∧
     ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * fk k y)
       (α ^ (-(1 / 2 : ℝ)) * D_f) ∧
     ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y)
       (α ^ (-(1 / 2 : ℝ)) * D_f)) := by
  have hD : nonzeroThetaDissipation D (kappaMin ν μ) α m δ₀ t fk ≤ D_f := by
    rw [nonzeroThetaDissipation_def, kappaMin_kappaMin_eq hκα]; exact hDf_le
  obtain ⟨m1, m2, m3, m4, m5⟩ := exp_tsum_theta_le_nonzeroThetaDissipation
    (ν := kappaMin ν μ) (δ₀ := δ₀) (t := t) hα hsum_Df
  obtain ⟨d1, d2, d3⟩ := exp_tsum_dy_theta_le_nonzeroThetaDissipation
    (ν := kappaMin ν μ) (δ₀ := δ₀) (t := t) hα hsum_Df
  obtain ⟨y1, _, y3, _, y5, _⟩ := exp_tsum_y_theta_le_nonzeroThetaDissipation
    (ν := kappaMin ν μ) (δ₀ := δ₀) (t := t) hα hsum_Df
  have hy1 := scale_expMode_k hκα zero_le_one hD (by simpa only [one_mul] using y1)
  rw [one_mul] at hy1
  exact ⟨⟨scale_expMode_k hκα (by positivity) hD m1, scale_expMode_k hκα (by positivity) hD m2,
      scale_expMode_k hκα (by positivity) hD m3, scale_expMode_k hκα (by positivity) hD m4,
      scale_expMode_k hκα (by positivity) hD m5⟩,
    ⟨scale_expMode_k hκα (by positivity) hD d1, scale_expMode_k hκα (by positivity) hD d2,
      scale_expMode_k hκα (by positivity) hD d3⟩,
    ⟨hy1, scale_expMode_k hκα (by positivity) hD y3,
      scale_expMode_k hκα (by positivity) hD y5⟩⟩

theorem theta_diss_l1_bounds {D : VerticalDomain} {ν μ m δ₀ t α D_f : ℝ} (hm : 1 / 2 < m)
    (hα : 0 < α) (hκα : kappaMin ν μ ≤ α) {fk : ℤ → ℝ → ℂ}
    (hsum_Df : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1))
    (hDf_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
        modeThetaDissipation D α k.1 (fk k.1) ≤ D_f) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (fk k))
      (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fk k))
      (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * yNorm D (fk k))
      (pSeriesConst m * α ^ (-(5 / 12 : ℝ)) * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| * yNorm D (fk k))
      (pSeriesConst m * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (dyFun (fk k)))
      (pSeriesConst m * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyyFun (fk k)))
      (pSeriesConst m * α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D fun y : ℝ ↦ (y : ℂ) * fk k y)
      (pSeriesConst m * Real.sqrt D_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y)
      (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) := by
  have hs : Real.sqrt (nonzeroThetaDissipation D (kappaMin ν μ) α m δ₀ t fk) ≤ Real.sqrt D_f :=
    Real.sqrt_le_sqrt (by rw [nonzeroThetaDissipation_def, kappaMin_kappaMin_eq hκα]; exact hDf_le)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := exp_tsum_l1_theta_dissipation_bounds
    (ν := kappaMin ν μ) (δ₀ := δ₀) (t := t) hm hα hsum_Df
  have hp := pSeriesConst_nonneg m
  exact ⟨scale_expL1_k hκα (by positivity) hs h1, scale_expL1_k hκα (by positivity) hs h2,
    scale_expL1_k hκα (by positivity) hs h3, scale_expL1_k hκα (by positivity) hs h4,
    scale_expL1_k hκα (by positivity) hs h5, scale_expL1_k hκα (by positivity) hs h6,
    scale_expL1_k hκα hp hs h7, scale_expL1_k hκα (by positivity) hs h8⟩

theorem theta_energy_l1_from_bounds {D : VerticalDomain} {ν μ m δ₀ t α E_f : ℝ}
    (hm : 1 / 2 < m) (hα : 0 < α) {fk : ℤ → ℝ → ℂ}
    (hEf_bounds :
      ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (fk k)) (2 * E_f) ∧
      ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (fk k)))
        ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f) ∧
      ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * fk k y)
        ((2 : ℝ) ^ 11 * α ^ (1 / 2 : ℝ) * E_f)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (fk k)) (pSeriesConst m * Real.sqrt 2 * Real.sqrt E_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyFun (fk k)))
      (pSeriesConst m * 16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D fun y : ℝ ↦ (y : ℂ) * fk k y)
      (pSeriesConst m * 32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f) := by
  have hr1 := expL1Bound_of_rpow hm (α := 0) (β := 0) (by norm_num) (fun k ↦ yNorm_nonneg D (fk k))
    (by simpa only [add_zero] using expModeBound_sq_yNorm hEf_bounds.1)
  have hr2 := expL1Bound_of_rpow hm (α := -(1 / 2 : ℝ)) (β := -(1 / 4 : ℝ)) (by norm_num)
    (fun k ↦ yNorm_nonneg D (dyFun (fk k)))
    (by simpa only [← sub_eq_add_neg] using expModeBound_sq_yNorm hEf_bounds.2.1)
  have hr3 := expL1Bound_of_rpow hm (α := (1 / 2 : ℝ)) (β := (1 / 4 : ℝ)) (by norm_num)
    (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * fk k y) (expModeBound_sq_yNorm hEf_bounds.2.2)
  simp only [Real.rpow_zero, one_mul] at hr1; rw [Real.sqrt_mul zero_le_two] at hr1
  rw [sqrt_const_rpow_mul (by norm_num) hα.le, show Real.sqrt ((2 : ℝ) ^ 9) = 16 * Real.sqrt 2 by
      rw [show (2 : ℝ) ^ 9 = 16 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)], show (-(1 / 2 : ℝ)) / 2 = -(1 / 4 : ℝ) by norm_num] at hr2
  rw [sqrt_const_rpow_mul (by norm_num) hα.le, show Real.sqrt ((2 : ℝ) ^ 11) = 32 * Real.sqrt 2 by
      rw [show (2 : ℝ) ^ 11 = 32 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)], show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hr3
  exact ⟨⟨hr1.1, hr1.2.trans_eq (by ring)⟩, ⟨hr2.1, hr2.2.trans_eq (by ring)⟩,
    ⟨hr3.1, hr3.2.trans_eq (by ring)⟩⟩

private theorem scale_expMode {ν μ p δ₀ t c A B : ℝ} {u : ℤ → ℝ} (hc : 0 ≤ c) (hAB : A ≤ B)
    (h : ExpModeBound ν μ p δ₀ t u (c * A)) : ExpModeBound ν μ p δ₀ t u (c * B) :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hAB hc)⟩

private theorem scale_expL1 {ν μ δ₀ t c A B : ℝ} {u : ℤ → ℝ} (hc : 0 ≤ c) (hAB : A ≤ B)
    (h : ExpL1Bound ν μ δ₀ t u (c * A)) : ExpL1Bound ν μ δ₀ t u (c * B) :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hAB hc)⟩

theorem stream_l2_bounds {D : VerticalDomain} {ν μ m δ₀ t E_ω D_ω : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    {ωk φk : ℤ → ℝ → ℂ} (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k))
    (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hEω_le : nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk ≤ E_ω)
    (hDω_le : nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk ≤ D_ω) :
    ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ ySupNorm D (φk k) ^ 2) D_ω ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (2 * ν ^ (-(1 / 2 : ℝ)) * D_ω) ∧
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * E_ω) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ ySupNorm D (φk k) ^ 2)
      ((1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) * E_ω) := by
  have hsum_Eω := summable_modeOmegaEnergy_of_modeDissipation (m := m) hν hμ hreg_ω hsum_Dω
  have hpsi := exp_tsum_ySupNorm_sq_stream_le (μ := μ) (δ₀ := δ₀) (t := t) hν.le hreg_φ hsum_Dω
  obtain ⟨he1, _, he3, _, _⟩ := exp_tsum_ySupNorm_sq_stream_energy_bounds
    (μ := μ) (δ₀ := δ₀) (t := t) hν hreg_ω hreg_φ hlap hsum_Eω
  obtain ⟨hd1, _, _, _⟩ := exp_tsum_ySupNorm_sq_stream_dissipation_bounds
    (μ := μ) (δ₀ := δ₀) (t := t) hν hreg_ω hreg_φ hlap hsum_Dω
  exact ⟨⟨hpsi.1, hpsi.2.trans hDω_le⟩, scale_expMode (by positivity) hDω_le hd1,
    scale_expMode (by positivity) hEω_le he3, scale_expMode (by positivity) hEω_le he1⟩

theorem stream_l1_bounds {D : VerticalDomain} {ν μ m δ₀ t E_ω D_ω : ℝ} (hm : 1 / 2 < m)
    (hν : 0 < ν) (hμ : 0 < μ) {ωk φk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k)) (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hEω_le : nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk ≤ E_ω)
    (hDω_le : nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk ≤ D_ω) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| * ySupNorm D (φk k)) (pSeriesConst m * Real.sqrt D_ω) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk k)))
      (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)))
      (pSeriesConst m * (2 : ℝ) ^ (3 / 4 : ℝ) * ν ^ (1 / 8 : ℝ) * Real.sqrt E_ω) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (φk k))
      (pSeriesConst m * Real.sqrt (1 / 2) * ν ^ (1 / 4 : ℝ) * Real.sqrt E_ω) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ ySupNorm D fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y)
      (pSeriesConst m * 4 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * Real.sqrt E_ω) := by
  have hsum_Eω := summable_modeOmegaEnergy_of_modeDissipation (m := m) hν hμ hreg_ω hsum_Dω
  obtain ⟨le1, le2, le3⟩ := exp_tsum_l1_stream_energy_bounds
    (μ := μ) (δ₀ := δ₀) (t := t) hm hν hreg_ω hreg_φ hlap hsum_Eω
  obtain ⟨ld1, ld2, _⟩ := exp_tsum_l1_stream_dissipation_bounds
    (μ := μ) (δ₀ := δ₀) (t := t) hm hν hreg_ω hreg_φ hlap hsum_Dω
  have hsE := Real.sqrt_le_sqrt hEω_le; have hsD := Real.sqrt_le_sqrt hDω_le
  have hp := pSeriesConst_nonneg m
  exact ⟨scale_expL1 hp hsD ld1, scale_expL1 (by positivity) hsD ld2,
    scale_expL1 (by positivity) hsE le2, scale_expL1 (by positivity) hsE le1,
    scale_expL1 (by positivity) hsE le3⟩

theorem memLp_top_of_eq_neg {D : VerticalDomain} {u₀₁ ω₀ : ℝ → ℝ}
    (hu_diff : Differentiable ℝ u₀₁) (hu_mem : MemLp u₀₁ 2 D.measure)
    (hω_mem : MemLp ω₀ 2 D.measure) (heq : ∀ y ∈ D.domainSet, dyFun u₀₁ y = -ω₀ y) :
    MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure := by
  have hdy : MemLp (dyFun fun y : ℝ ↦ (u₀₁ y : ℂ)) 2 D.measure := by
    rw [dyFun_ofReal]; refine (Complex.ofRealCLM.comp_memLp' hω_mem.neg).ae_eq ?_
    rw [VerticalDomain.measure_def]; filter_upwards [ae_restrict_mem D.measurableSet_domainSet]
      with y hy; change ((-ω₀ y : ℝ) : ℂ) = ((dyFun u₀₁ y : ℝ) : ℂ); rw [heq y hy]
  exact memLp_top_of_memLp_dy (fun y ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
    (hu_diff y).hasDerivAt).differentiableAt) (Complex.ofRealCLM.comp_memLp' hu_mem) hdy

theorem modeAdvectTerm_kk_eq {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ)) (k : ℤ) {y : ℝ}
    (hy : y ∈ D.domainSet) :
    modeAdvectTerm φk fk k k y = (u₀₁ y : ℂ) * (Complex.I * (k : ℂ) * fk k y) := by
  rw [modeAdvectTerm_apply, sub_self, hdy_φ0 y hy]; simp

theorem yInnerRe_modeAdvectTerm_kk_eq_zero {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ)) (k : ℤ) :
    yInnerRe D (fk k) (modeAdvectTerm φk fk k k) = 0 := by
  rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ modeAdvectTerm_kk_eq hdy_φ0 k hy,
    show (fun y ↦ (u₀₁ y : ℂ) * (Complex.I * (k : ℂ) * fk k y)) =
      fun y ↦ Complex.I * (((k : ℝ) * u₀₁ y : ℝ) : ℂ) * fk k y from
      funext fun y ↦ by push_cast; ring, yInnerRe_mul_I_self]

theorem modeAdvectTerm_k0_eq {f₀ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (k : ℤ) (y : ℝ) :
    modeAdvectTerm φk fk k 0 y = (Complex.I * (k : ℂ) * φk k y) * ((dyFun f₀ y : ℝ) : ℂ) := by
  rw [modeAdvectTerm_apply, hfk0, dyFun_ofReal]; simp

theorem abs_yInnerRe_modeAdvectTerm_k0_le {D : VerticalDomain} {f₀ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    {ψ : ℝ → ℂ} (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (k : ℤ) (hψ : MemLp ψ 2 D.measure)
    (hφ : MemLp (φk k) ⊤ D.measure) (hf0 : MemLp (dyFun f₀) 2 D.measure) :
    |yInnerRe D ψ (modeAdvectTerm φk fk k 0)| ≤
      |(k : ℝ)| * yNorm D ψ * ySupNorm D (φk k) * yNorm D (dyFun f₀) := by
  rw [show modeAdvectTerm φk fk k 0 = fun y ↦
      (Complex.I * (k : ℂ) * φk k y) * ((dyFun f₀ y : ℝ) : ℂ) from
    funext (modeAdvectTerm_k0_eq hfk0 k)]
  have h1 := abs_yInnerRe_mul_right_le (hφ.const_mul (Complex.I * (k : ℂ))) hψ
    (Complex.ofRealCLM.comp_memLp' hf0)
  rw [show (⇑Complex.ofRealCLM ∘ dyFun f₀) = fun y ↦ ((dyFun f₀ y : ℝ) : ℂ) from rfl,
    ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, yNorm_ofReal] at h1
  exact h1.trans_eq (by ring)

theorem modeAdvectTerm_eq_sub (φk fk : ℤ → ℝ → ℂ) (k l : ℤ) (y : ℝ) :
    modeAdvectTerm φk fk k l y = (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y -
      dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) := by rw [modeAdvectTerm_apply]; ring

theorem modeAdvectTerm_eq_dyFun_sub {φk fk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ : Differentiable ℝ (φk (k - l))) (hf : Differentiable ℝ (fk l)) (y : ℝ) :
    modeAdvectTerm φk fk k l y =
      dyFun (fun z ↦ (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) z) * fk l z) y -
        (Complex.I * (k : ℂ) * dyFun (φk (k - l)) y) * fk l y := by
  rw [modeAdvectTerm_apply, dyFun_mul_of_diff (fun z ↦ (hφ z).const_mul _) hf,
    dyFun_const_mul _ hφ]; push_cast; ring

theorem abs_yInnerRe_modeAdvectTerm_le {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ : ModeProfileRegular D (φk (k - l))) (hfl : ModeProfileRegular D (fk l))
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (fk k) (modeAdvectTerm φk fk k l)| ≤
      |((k - l : ℤ) : ℝ)| * yNorm D (dyFun (fk k)) * yNorm D (fk l) * ySupNorm D (φk (k - l)) +
        |(k : ℝ)| * yNorm D (fk k) * yNorm D (fk l) * ySupNorm D (dyFun (φk (k - l))) := by
  have hdφ := memLp_top_dy_of_reg hφ
  let c : ℂ := Complex.I * ((k - l : ℤ) : ℂ)
  have hdc : MemLp (dyFun fun z ↦ c * φk (k - l) z) ⊤ D.measure := by
    rw [dyFun_const_mul c hφ.diff_g]; exact hdφ.const_mul c
  have hT1 : MemLp (dyFun fun z ↦ (c * φk (k - l) z) * fk l z) 2 D.measure := by
    rw [dyFun_mul_of_diff (fun z ↦ (hφ.diff_g z).const_mul c) hfl.diff_g,
      dyFun_const_mul c hφ.diff_g]
    exact (memLp_mul_top_left (hdφ.const_mul c) hfl.memLp_g).add
      (memLp_mul_top_left ((memLp_top_of_reg hφ).const_mul c) hfl.memLp_dy)
  rw [show modeAdvectTerm φk fk k l = fun z ↦
      dyFun (fun w ↦ (c * φk (k - l) w) * fk l w) z -
        (Complex.I * (k : ℂ) * dyFun (φk (k - l)) z) * fk l z from
      funext (modeAdvectTerm_eq_dyFun_sub hφ.diff_g hfl.diff_g),
    yInnerRe_sub_right hfk.memLp_g hT1
      (memLp_mul_top_left (hdφ.const_mul (Complex.I * (k : ℂ))) hfl.memLp_g)]
  have hb1 := abs_yInnerRe_dyFun_mul_le (g := fun z ↦ c * φk (k - l) z) (h := fk l)
    hfk.diff_g hfk.memLp_g hfk.memLp_dy
    (Differentiable.mul (fun z ↦ (hφ.diff_g z).const_mul c) hfl.diff_g)
    ((memLp_top_of_reg hφ).const_mul c) hfl.memLp_g hT1
    fun y hy ↦ Or.inl (hfk.bdry_zero y hy)
  have hb2 := abs_yInnerRe_mul_right_le
    (hdφ.const_mul (Complex.I * (k : ℂ))) hfk.memLp_g hfl.memLp_g
  rw [ySupNorm_const_mul] at hb1 hb2
  have hnc : ‖c‖ = |((k - l : ℤ) : ℝ)| := by
    dsimp only [c]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hnk : ‖Complex.I * (k : ℂ)‖ = |(k : ℝ)| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  rw [hnc] at hb1; rw [hnk] at hb2
  exact (abs_sub _ _).trans (add_le_add (hb1.trans_eq (by ring)) (hb2.trans_eq (by ring)))

theorem abs_yInnerRe_dyFun_modeAdvectTerm_kk_le {D : VerticalDomain} {u₀₁ ω₀ : ℝ → ℝ}
    {φk fk : ℤ → ℝ → ℂ} (k : ℤ) (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hφ0_dy_diff : Differentiable ℝ (dyFun (φk 0))) (hu₀₁_diff : Differentiable ℝ u₀₁)
    (hu₀₁_top : MemLp (fun y ↦ (u₀₁ y : ℂ)) ⊤ D.measure)
    (hdy_u₀₁ : ∀ y ∈ D.domainSet, dyFun u₀₁ y = -ω₀ y)
    (hω0_top : MemLp (fun y ↦ (ω₀ y : ℂ)) ⊤ D.measure) (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (dyFun (fk k)) (dyFun (modeAdvectTerm φk fk k k))| ≤
      |(k : ℝ)| * yNorm D (dyFun (fk k)) * ySupNorm D ω₀ * yNorm D (fk k) := by
  let g₁ : ℝ → ℂ := fun y ↦ -dyFun (φk 0) y * (Complex.I * (k : ℂ) * fk k y)
  let g₂ : ℝ → ℂ := fun y ↦ (u₀₁ y : ℂ) * (Complex.I * (k : ℂ) * fk k y)
  have heq1 : modeAdvectTerm φk fk k k = g₁ := funext fun y ↦ by
    rw [modeAdvectTerm_apply, sub_self]; simp [g₁]
  have hd1 : Differentiable ℝ g₁ := hφ0_dy_diff.neg.mul (fun y ↦ (hfk.diff_g y).const_mul _)
  have hd_u : Differentiable ℝ (fun y : ℝ ↦ (u₀₁ y : ℂ)) := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hu₀₁_diff y).hasDerivAt).differentiableAt
  have hd2 : Differentiable ℝ g₂ := hd_u.mul (fun y ↦ (hfk.diff_g y).const_mul _)
  have hdom : ∀ y ∈ D.domainSet, g₁ y = g₂ y := fun y hy ↦ by
    dsimp [g₁, g₂]; rw [hdy_φ0 y hy]; simp
  have hdy_dom : ∀ y ∈ D.domainSet, dyFun (modeAdvectTerm φk fk k k) y =
      ((-Complex.I * (k : ℂ) * (ω₀ y : ℂ)) * fk k y) +
        Complex.I * (((k : ℝ) * u₀₁ y : ℝ) : ℂ) * dyFun (fk k) y := fun y hy ↦ by
    rw [heq1, dyFun_eq_of_eqOn_domainSet D hd1 hd2 hdom hy]
    dsimp [g₂]; rw [dyFun_mul_of_diff hd_u (fun z ↦ (hfk.diff_g z).const_mul _),
      dyFun_const_mul _ hfk.diff_g, dyFun_ofReal]
    dsimp only; rw [hdy_u₀₁ y hy]; push_cast; ring
  have hT2 : MemLp (fun y ↦ Complex.I * (((k : ℝ) * u₀₁ y : ℝ) : ℂ) * dyFun (fk k) y)
      2 D.measure :=
    (memLp_mul_top_left (hu₀₁_top.const_mul (Complex.I * (k : ℂ))) hfk.memLp_dy).ae_eq
      (ae_of_all _ fun y ↦ by push_cast; ring)
  rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) hdy_dom,
    yInnerRe_add_right hfk.memLp_dy (memLp_mul_top_left (hω0_top.const_mul _) hfk.memLp_g) hT2,
    yInnerRe_mul_I_self D (fun y ↦ (k : ℝ) * u₀₁ y) (dyFun (fk k)), add_zero]
  have hb := abs_yInnerRe_mul_right_le (hω0_top.const_mul (-Complex.I * (k : ℂ)))
    hfk.memLp_dy hfk.memLp_g
  rw [ySupNorm_const_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
    ySupNorm_ofReal] at hb
  exact hb.trans_eq (by ring)

theorem abs_yInnerRe_dyFun_modeAdvectTerm_k0_le {D : VerticalDomain} {f₀ : ℝ → ℝ}
    {φk fk : ℤ → ℝ → ℂ} {k : ℤ} (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ))
    (hreg_f0 : ZeroModeRegular D f₀) (hφ : ModeProfileRegular D (φk k))
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (dyFun (fk k)) (dyFun (modeAdvectTerm φk fk k 0))| ≤
      |(k : ℝ)| * yNorm D (dyyFun (fk k)) * ySupNorm D (φk k) * yNorm D (dyFun f₀) := by
  rw [show modeAdvectTerm φk fk k 0 =
      fun y ↦ (Complex.I * (k : ℂ) * φk k y) * ((dyFun f₀ y : ℝ) : ℂ) from
    funext (modeAdvectTerm_k0_eq hfk0 k)]
  have hdφ : MemLp (dyFun (φk k)) ⊤ D.measure := memLp_top_dy_of_reg hφ
  have hd_f0 : Differentiable ℝ (fun y : ℝ ↦ ((dyFun f₀ y : ℝ) : ℂ)) := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt
      y (hreg_f0.diff_dy y).hasDerivAt).differentiableAt
  have hT : MemLp (dyFun fun y ↦ (Complex.I * (k : ℂ) * φk k y) * ((dyFun f₀ y : ℝ) : ℂ))
      2 D.measure := by
    rw [dyFun_mul_of_diff (fun y ↦ (hφ.diff_g y).const_mul (Complex.I * (k : ℂ))) hd_f0,
      dyFun_const_mul _ hφ.diff_g, dyFun_ofReal, dyFun_dyFun]
    exact (memLp_mul_top_left (hdφ.const_mul _)
        (Complex.ofRealCLM.comp_memLp' hreg_f0.memLp_dy)).add
      (memLp_mul_top_left ((memLp_top_of_reg hφ).const_mul _)
        (Complex.ofRealCLM.comp_memLp' hreg_f0.memLp_dyy))
  have hb := abs_yInnerRe_dyFun_mul_le (g := fun y ↦ Complex.I * (k : ℂ) * φk k y)
    (h := fun y ↦ ((dyFun f₀ y : ℝ) : ℂ)) hfk.diff_dy hfk.memLp_dy
    (dyFun_dyFun (fk k) ▸ hfk.memLp_dyy)
    (Differentiable.mul (fun y ↦ (hφ.diff_g y).const_mul (Complex.I * (k : ℂ))) hd_f0)
    ((memLp_top_of_reg hφ).const_mul (Complex.I * (k : ℂ)))
    (Complex.ofRealCLM.comp_memLp' hreg_f0.memLp_dy) hT
    fun y hy ↦ Or.inr (by simp [hφ.bdry_zero y hy])
  rw [dyFun_dyFun, ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    yNorm_ofReal] at hb
  exact hb.trans_eq (by ring)

theorem abs_yInnerRe_dyFun_modeAdvectTerm_le {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ : ModeProfileRegular D (φk (k - l))) (hfl : ModeProfileRegular D (fk l))
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (dyFun (fk k)) (dyFun (modeAdvectTerm φk fk k l))| ≤
      |(l : ℝ)| * yNorm D (dyyFun (fk k)) * yNorm D (fk l) * ySupNorm D (dyFun (φk (k - l))) +
        |((k - l : ℤ) : ℝ)| * yNorm D (dyFun (fk k)) * yNorm D (dyFun (fk l)) *
          ySupNorm D (dyFun (φk (k - l))) +
        |((k - l : ℤ) : ℝ)| * yNorm D (dyFun (fk k)) * yNorm D (dyyFun (fk l)) *
          ySupNorm D (φk (k - l)) := by
  have hφ_top := memLp_top_of_reg hφ; have hdφ_top := memLp_top_dy_of_reg hφ
  have hfl_top := memLp_top_of_reg hfl
  let c₁ : ℂ := Complex.I * ((k - l : ℤ) : ℂ); let c₂ : ℂ := Complex.I * (l : ℂ)
  have hd1 : Differentiable ℝ (fun y ↦ (c₁ * φk (k - l) y) * dyFun (fk l) y) :=
    Differentiable.mul (fun y ↦ (hφ.diff_g y).const_mul c₁) hfl.diff_dy
  have hd2 : Differentiable ℝ (fun y ↦ dyFun (φk (k - l)) y * (c₂ * fk l y)) :=
    Differentiable.mul hφ.diff_dy (fun y ↦ (hfl.diff_g y).const_mul c₂)
  have hT1a : MemLp (fun y ↦ (c₁ * dyFun (φk (k - l)) y) * dyFun (fk l) y) 2 D.measure :=
    memLp_mul_top_left (hdφ_top.const_mul c₁) hfl.memLp_dy
  have hT1b : MemLp (fun y ↦ (c₁ * φk (k - l) y) * dyyFun (fk l) y) 2 D.measure :=
    memLp_mul_top_left (hφ_top.const_mul c₁) hfl.memLp_dyy
  have hT1 : MemLp (fun y ↦ (c₁ * dyFun (φk (k - l)) y) * dyFun (fk l) y +
      (c₁ * φk (k - l) y) * dyyFun (fk l) y) 2 D.measure := hT1a.add hT1b
  have hT2 : MemLp (dyFun fun y ↦ dyFun (φk (k - l)) y * (c₂ * fk l y)) 2 D.measure := by
    rw [dyFun_mul_of_diff hφ.diff_dy (fun y ↦ (hfl.diff_g y).const_mul c₂),
      dyFun_const_mul c₂ hfl.diff_g, dyFun_dyFun]
    exact (memLp_mul_top_right hφ.memLp_dyy (hfl_top.const_mul c₂)).add
      (memLp_mul_top_left hdφ_top (hfl.memLp_dy.const_mul c₂))
  have hrew : dyFun (modeAdvectTerm φk fk k l) = fun y ↦
      ((c₁ * dyFun (φk (k - l)) y) * dyFun (fk l) y + (c₁ * φk (k - l) y) * dyyFun (fk l) y) -
        dyFun (fun z ↦ dyFun (φk (k - l)) z * (c₂ * fk l z)) y := funext fun y ↦ by
    rw [show modeAdvectTerm φk fk k l = fun z ↦
        (c₁ * φk (k - l) z) * dyFun (fk l) z - dyFun (φk (k - l)) z * (c₂ * fk l z) from
        funext (modeAdvectTerm_eq_sub φk fk k l), dyFun_sub_of_diff hd1 hd2,
      dyFun_mul_of_diff (fun z ↦ (hφ.diff_g z).const_mul c₁) hfl.diff_dy,
      dyFun_const_mul c₁ hφ.diff_g, dyFun_dyFun]
  rw [hrew, yInnerRe_sub_right hfk.memLp_dy hT1 hT2, yInnerRe_add_right hfk.memLp_dy hT1a hT1b]
  have hb2 := abs_yInnerRe_dyFun_mul_le (g := dyFun (φk (k - l))) (h := fun y ↦ c₂ * fk l y)
    hfk.diff_dy hfk.memLp_dy (dyFun_dyFun (fk k) ▸ hfk.memLp_dyy) hd2 hdφ_top
    (hfl.memLp_g.const_mul c₂) hT2 fun y hy ↦ Or.inr (by simp [hfl.bdry_zero y hy])
  have hba := abs_yInnerRe_mul_right_le (hdφ_top.const_mul c₁) hfk.memLp_dy hfl.memLp_dy
  have hbb := abs_yInnerRe_mul_right_le (hφ_top.const_mul c₁) hfk.memLp_dy hfl.memLp_dyy
  rw [dyFun_dyFun, yNorm_I_mul_intCast] at hb2
  rw [ySupNorm_const_mul] at hba hbb
  have hc1 : ‖c₁‖ = |((k - l : ℤ) : ℝ)| := by
    dsimp only [c₁]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  rw [hc1] at hba hbb
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hba hbb))
    hb2).trans_eq (by ring))

/-! ### 4. Generic First Advective Estimate (`advect_term1_bound`) -/

/-- Explicit `m`-dependent constant in `advect_term1_bound`. -/
noncomputable def advTerm1Const (m : ℝ) : ℝ :=
  4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * pSeriesConst m + Real.sqrt 2

theorem advTerm1Const_def (m : ℝ) :
    advTerm1Const m = 4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * pSeriesConst m + Real.sqrt 2 := by rfl

theorem advTerm1Const_pos (m : ℝ) : 0 < advTerm1Const m := by
  rw [advTerm1Const_def]; have := pSeriesConst_nonneg m; positivity

/-- Generic estimate for `I₁` / `J₇`: `∑ |k|^{2m} |modeAdvectInnerTerm1|`. -/
theorem advect_term1_bound {D : VerticalDomain} {ν μ m δ₀ t α E_ω D_ω E_f D_f D_f0 : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    (hα : 0 < α) (hκα : kappaMin ν μ ≤ α)
    {u₀₁ f₀ : ℝ → ℝ} {ωk φk fk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k)) (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (hreg_f0 : ZeroModeRegular D f₀)
    (hadv : ∀ k ≠ 0, ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
      Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm φk fk k l)|) ∧
      yInnerRe D ψ (modeAdvect φk fk k) = ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm φk fk k l))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hEω_le : nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk ≤ E_ω)
    (hDω_le : nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk ≤ D_ω)
    (hEf_bounds :
      ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (fk k)) (2 * E_f) ∧
      ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (fk k)))
        ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f) ∧
      ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * fk k y)
        ((2 : ℝ) ^ 11 * α ^ (1 / 2 : ℝ) * E_f))
    (hsum_Df : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1))
    (hDf_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1) ≤ D_f)
    (hDf0_dy : yNorm D (dyFun f₀) ≤ α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f0) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm1 D (fk k.1) (modeAdvect φk fk k.1)|) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm1 D (fk k.1) (modeAdvect φk fk k.1)| ≤
      advTerm1Const m * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_ω * Real.sqrt D_f0 +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_ω * Real.sqrt D_f +
        ν ^ (1 / 8 : ℝ) * α ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_f) := by
  have hDf_nn : 0 ≤ D_f := (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (modeThetaDissipation_nonneg hα.le _ _))).trans hDf_le
  have hS2 := stream_l2_bounds hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hS1 := stream_l1_bounds hm hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hD2 := theta_diss_l2_bounds hα hκα hsum_Df hDf_le
  have hE1 := theta_energy_l1_from_bounds hm hα hEf_bounds
  have hEf_sq := expModeBound_sq_yNorm hEf_bounds.1
  have hfk_14 := expModeBound_sq_yNorm hD2.1.2.1
  have hfk_34 := expModeBound_sq_yNorm hD2.1.2.2.2.1
  have hdyf_0 := expModeBound_sq_yNorm hD2.2.1.1
  have hb_zero : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m) *
      |yInnerRe D (fk k.1) (modeAdvectTerm φk fk k.1 0)|)
      (Real.sqrt 2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_ω * Real.sqrt D_f0)) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m) (r₂ := 2 * m) (p₁ := m) (p₂ := m) (p := 2 * m)
      rfl rfl (by ring) (fun k ↦ yNorm_nonneg D (fk k))
      (fun k ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk k)))
      hEf_sq (expModeBound_mul_abs hS2.1)
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (yNorm_nonneg D (dyFun f₀)) hcs)
    · have h0 := abs_yInnerRe_modeAdvectTerm_k0_le hfk0 k.1 (hreg_f k.1 k.2).memLp_g
        (memLp_top_of_reg (hreg_φ k.1 k.2)) hreg_f0.memLp_dy
      exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring)
    · rw [Real.sqrt_mul zero_le_two]
      exact (mul_le_mul_of_nonneg_right hDf0_dy (by positivity)).trans_eq (by ring)
  have hy11 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht (by positivity : 0 ≤ (3 / 2 : ℝ) ^ m)
    (p₁ := m) (p₂ := m) rfl rfl (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk r))) hdyf_0 hEf_sq hS1.1
  have hy12 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht (by positivity : 0 ≤ (3 : ℝ) ^ m)
    (p₁ := m) (p₃ := m + 1) rfl (by ring) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ ySupNorm_nonneg _ _) hdyf_0 hE1.1 hS2.1
  have hy21 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 / 2 : ℝ) ^ (m + 3 / 4 : ℝ)) (p₁ := m + 1 / 4) (p₂ := m + 3 / 4)
    (by ring) (by ring) (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ ySupNorm_nonneg _ _) hfk_14 hfk_34 hS1.2.2.1
  have hy22 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 : ℝ) ^ (m + 3 / 4 : ℝ)) (p₁ := m + 1 / 4) (p₃ := m + 3 / 4)
    (by ring) (by ring) (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ ySupNorm_nonneg _ _) hfk_14 hE1.1 hS2.2.1
  have hy_all := expNZBound_tsum_add (expNZBound_tsum_add hy11 hy12) (expNZBound_tsum_add hy21 hy22)
  have hmain := expNZBound_of_intSeries (p := 2 * m)
    (T_abs := fun k ↦ |(k : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm1 D (fk k) (modeAdvect φk fk k)|)
    (c := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun k ↦ by rw [modeAdvectInnerTerm1_def, abs_neg, one_mul,
      (hadv k.1 k.2 (fk k.1) (hreg_f k.1 k.2).memLp_g).2])
    (fun k hk ↦ (hadv k hk (fk k) (hreg_f k hk).memLp_g).1)
    (fun k ↦ by rw [mul_one, yInnerRe_modeAdvectTerm_kk_eq_zero hdy_φ0 k.1, abs_zero, mul_zero])
    (fun k ↦ by rw [mul_one])
    (fun k l hkl ↦ by
      simp only [hkl, ite_false]
      have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hkl0 : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr hkl
      have hkl_pos : 0 < |((k.1 - l.1 : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hkl0)
      have h_abs := abs_yInnerRe_modeAdvectTerm_le
        (hreg_φ (k.1 - l.1) hkl0) (hreg_f l.1 l.2) (hreg_f k.1 k.2)
      have hnn1 : 0 ≤ yNorm D (dyFun (fk k.1)) * yNorm D (fk l.1) * ySupNorm D (φk (k.1 - l.1)) :=
        mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
      have hnn2 : 0 ≤ yNorm D (fk k.1) * yNorm D (fk l.1) * ySupNorm D (dyFun (φk (k.1 - l.1))) :=
        mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
      have hm1 : |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (dyFun (fk k.1)) *
          yNorm D (fk l.1) * ySupNorm D (φk (k.1 - l.1))) ≤
          (3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ m * yNorm D (dyFun (fk k.1)) *
            yNorm D (fk l.1) * (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
          (3 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * yNorm D (fk l.1) * |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) *
            yNorm D (dyFun (fk k.1)) * ySupNorm D (φk (k.1 - l.1))) := by
        have hsp := inFreq_rpow_split_le k.2 l.2 hkl m m (by linarith)
        have hr1 : |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) =
            |((k.1 - l.1 : ℤ) : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| := by
          rw [Real.rpow_add hkl_pos, Real.rpow_one]
        rw [show m + m = 2 * m by ring] at hsp
        calc |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (dyFun (fk k.1)) *
              yNorm D (fk l.1) * ySupNorm D (φk (k.1 - l.1)))
            = |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| *
                (yNorm D (dyFun (fk k.1)) * yNorm D (fk l.1) * ySupNorm D (φk (k.1 - l.1)))) := by
                ring
          _ ≤ ((3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ m) +
                (3 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| ^ m)) *
                (|((k.1 - l.1 : ℤ) : ℝ)| *
                  (yNorm D (dyFun (fk k.1)) * yNorm D (fk l.1) * ySupNorm D (φk (k.1 - l.1)))) :=
              mul_le_mul_of_nonneg_right hsp (mul_nonneg (abs_nonneg _) hnn1)
          _ = _ := by rw [hr1]; ring
      have hm2 : |(k.1 : ℝ)| ^ (2 * m + 1) * (yNorm D (fk k.1) * yNorm D (fk l.1) *
          ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
          (3 / 2 : ℝ) ^ (m + 3 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
            |(l.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (fk k.1) * yNorm D (fk l.1) *
            ySupNorm D (dyFun (φk (k.1 - l.1)))) +
          (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * yNorm D (fk l.1) *
            |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (fk k.1) *
            ySupNorm D (dyFun (φk (k.1 - l.1)))) := by
        have hsp := inFreq_rpow_split_le k.2 l.2 hkl (m + 1 / 4) (m + 3 / 4) (by linarith)
        rw [show m + 1 / 4 + (m + 3 / 4) = 2 * m + 1 by ring] at hsp
        exact (mul_le_mul_of_nonneg_right hsp hnn2).trans_eq (by ring)
      have habs : |(k.1 : ℝ)| ^ (2 * m) * 1 * |yInnerRe D (fk k.1) (modeAdvectTerm φk fk k.1 l.1)| ≤
          |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (dyFun (fk k.1)) *
            yNorm D (fk l.1) * ySupNorm D (φk (k.1 - l.1))) +
          |(k.1 : ℝ)| ^ (2 * m + 1) * (yNorm D (fk k.1) * yNorm D (fk l.1) *
            ySupNorm D (dyFun (φk (k.1 - l.1)))) := by
        rw [mul_one, Real.rpow_add hk_pos, Real.rpow_one]
        exact (mul_le_mul_of_nonneg_left h_abs (by positivity)).trans_eq (by ring)
      exact habs.trans (add_le_add hm1 hm2))
    (fun _ ↦ by simp) hy_all.1 (expNZBound_zero ν μ δ₀ t) hb_zero hy_all.2
  refine ⟨hmain.1, hmain.2.trans ?_⟩; rw [zero_add]
  rw [sqrt_inv_mul hα, Real.sqrt_mul zero_le_two E_f, sqrt_rpow_mul hα.le, sqrt_rpow_mul hα.le,
    sqrt_const_rpow_mul zero_le_two hν.le, advTerm1Const_def]; norm_num only
  have hα_sp : α ^ (-(1 / 4 : ℝ)) * α ^ (-(5 / 12 : ℝ)) = α ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hα]; norm_num
  have h3m := rpow_three_half_le (by linarith : 0 ≤ m) (by linarith : m ≤ m + 3 / 4)
  have h3m' : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h32 := rpow_three_half_le (by linarith : 0 ≤ m + 3 / 4) le_rfl
  have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have h2rt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  set C₁ := 4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * pSeriesConst m
  set X₁ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_ω * Real.sqrt D_f0
  set X₂ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_ω * Real.sqrt D_f
  set X₃ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f * Real.sqrt D_ω * Real.sqrt D_f
  set X₄ := ν ^ (1 / 8 : ℝ) * α ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_f
  have hC₁ : 0 ≤ C₁ := mul_nonneg (by positivity) (pSeriesConst_nonneg m)
  have hp := pSeriesConst_nonneg m
  have hc1 : ((3 / 2 : ℝ) ^ m + (3 : ℝ) ^ m) * Real.sqrt 2 ≤ 4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) :=
    (mul_le_mul (add_le_add h3m h3m') hrt2 (Real.sqrt_nonneg 2) (by positivity)).trans_eq (by ring)
  have hc2 : (3 / 2 : ℝ) ^ (m + 3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) ≤
      4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) :=
    (mul_le_mul h32 h234 (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) ≤ 4) (by positivity)).trans_eq (by ring))
  have hc3 : (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) ≤
      4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) := by
    rw [h2rt]; linarith [Real.rpow_nonneg zero_le_three (m + 3 / 4 : ℝ)]
  have h1 : (3 / 2 : ℝ) ^ m * (pSeriesConst m * Real.sqrt D_ω *
        (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) * (Real.sqrt 2 * Real.sqrt E_f)) +
      (3 : ℝ) ^ m * (pSeriesConst m * Real.sqrt 2 * Real.sqrt E_f *
        (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) * Real.sqrt D_ω) ≤ C₁ * X₂ := by
    calc _ = ((3 / 2 : ℝ) ^ m + (3 : ℝ) ^ m) * Real.sqrt 2 * (pSeriesConst m * X₂) := by
          dsimp [X₂]; ring
      _ ≤ 4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (pSeriesConst m * X₂) :=
          mul_le_mul_of_nonneg_right hc1 (mul_nonneg hp (by positivity))
      _ = C₁ * X₂ := by dsimp [C₁]; ring
  have h2 : (3 / 2 : ℝ) ^ (m + 3 / 4 : ℝ) * (pSeriesConst m * (2 : ℝ) ^ (3 / 4 : ℝ) *
      ν ^ (1 / 8 : ℝ) * Real.sqrt E_ω * (α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) *
      (α ^ (-(5 / 12 : ℝ)) * Real.sqrt D_f)) ≤ C₁ * X₄ := by
    calc _ = (3 / 2 : ℝ) ^ (m + 3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * (pSeriesConst m *
          (ν ^ (1 / 8 : ℝ) * (α ^ (-(1 / 4 : ℝ)) * α ^ (-(5 / 12 : ℝ))) * Real.sqrt E_ω *
            (Real.sqrt D_f * Real.sqrt D_f))) := by ring
      _ = (3 / 2 : ℝ) ^ (m + 3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * (pSeriesConst m * X₄) := by
          rw [hα_sp, Real.mul_self_sqrt hDf_nn]
      _ ≤ 4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (pSeriesConst m * X₄) :=
          mul_le_mul_of_nonneg_right hc2 (mul_nonneg hp (by positivity))
      _ = C₁ * X₄ := by dsimp [C₁]; ring
  have h3 : (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (pSeriesConst m * Real.sqrt 2 * Real.sqrt E_f *
      (α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) * (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω)) ≤
      C₁ * X₃ := by
    calc _ = (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) * (pSeriesConst m * X₃) := by
          dsimp [X₃]; ring
      _ ≤ 4 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (pSeriesConst m * X₃) :=
          mul_le_mul_of_nonneg_right hc3 (mul_nonneg hp (by positivity))
      _ = C₁ * X₃ := by dsimp [C₁]; ring
  calc Real.sqrt 2 * X₁ + (_ + (_ + _)) ≤ Real.sqrt 2 * X₁ + (C₁ * X₂ + (C₁ * X₄ + C₁ * X₃)) :=
        add_le_add le_rfl (add_le_add h1 (add_le_add h2 h3))
    _ ≤ (C₁ + Real.sqrt 2) * X₁ + (C₁ + Real.sqrt 2) * (X₂ + X₃) + (C₁ + Real.sqrt 2) * X₄ := by
        linarith [mul_nonneg hC₁ (by positivity : 0 ≤ X₁),
          mul_nonneg (Real.sqrt_nonneg 2) (by positivity : 0 ≤ X₂),
          mul_nonneg (Real.sqrt_nonneg 2) (by positivity : 0 ≤ X₃),
          mul_nonneg (Real.sqrt_nonneg 2) (by positivity : 0 ≤ X₄)]
    _ = _ := by dsimp [C₁, X₁, X₂, X₃, X₄]; ring

end Papers.arxiv_2610_07598
