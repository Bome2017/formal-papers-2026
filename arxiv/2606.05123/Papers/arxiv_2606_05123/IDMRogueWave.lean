module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05123.IDMCounterAlgebra
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Rational Rogue-Wave Solutions of the Coupled Defocusing IDM System

Formalization of Section 3.2* ("Rational solutions", `\label{counter_peregrine}` and Fig. 9)
of `arXiv:2606.05123v1` under standard Lean axioms: exact `k → 0` parameter asymptotics, the
algebraic quartic equivalence and strict positivity of `γ̃`, global Hirota bilinear verification
(`H₁`, `H₂`, `H₃`), global regularity and satisfaction of `IsDefocusingIDM`, spatiotemporal
background asymptotics, and concrete parameter inhabitation for Fig. 9.

## Source correspondence

* `paper.tex:1174-1191`: `idmRogueA`, `idmRogueB`,
  `idmRogueSigmaR`, `idmRogueSigmaI`, `idmRogueGamma`, asymptotic limit theorems,
  `idmRogueF`, `idmRogueG1`, `idmRogueG2`, `idmRogueSol1`, `idmRogueSol2`, and
  `isDefocusingIDM_idmRogueSol`.
* `paper.tex:1197` (Fig. 9): `idmDiscriminant_fig9_pos` and `exists_idmRogueSol_fig9`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Section 1: Rational rogue-wave parameters and exact `k → 0` asymptotics -/

/-- First-component rational rogue-wave coefficient
`ã = 2 R₀ cos k₀ / (Σ - R₀ sin k₀)`. -/
noncomputable def idmRogueA (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) : ℂ :=
  2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) /
    (sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ))

@[simp]
theorem idmRogueA_apply (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) :
    idmRogueA ρ₁ ρ₂ k₀ sig =
      2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) /
        (sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) := by rfl

/-- Second-component rational rogue-wave coefficient
`b̃ = 2 R₀ cos k₀ / (Σ + R₀ sin k₀)`. -/
noncomputable def idmRogueB (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) : ℂ :=
  2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) /
    (sig + ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ))

@[simp]
theorem idmRogueB_apply (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) :
    idmRogueB ρ₁ ρ₂ k₀ sig =
      2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) /
        (sig + ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) := by rfl

/-- Counter-propagating wavenumber symmetry `b̃(k₀) = ã(-k₀)`. -/
theorem idmRogueB_eq_idmRogueA_neg (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) :
    idmRogueB ρ₁ ρ₂ k₀ sig = idmRogueA ρ₁ ρ₂ (-k₀) sig := by
  simp only [idmRogueB_apply, idmRogueA_apply, Real.cos_neg, Real.sin_neg, mul_neg,
    ofReal_neg, sub_neg_eq_add]

/-- Real part `σ̃_r = 4 Im Σ` of the rational rogue-wave temporal rate. -/
def idmRogueSigmaR (sig : ℂ) : ℝ := 4 * sig.im

@[simp]
theorem idmRogueSigmaR_apply (sig : ℂ) : idmRogueSigmaR sig = 4 * sig.im := by rfl

/-- Imaginary part `σ̃_i = -4 Re Σ` of the rational rogue-wave temporal rate. -/
def idmRogueSigmaI (sig : ℂ) : ℝ := -4 * sig.re

@[simp]
theorem idmRogueSigmaI_apply (sig : ℂ) : idmRogueSigmaI sig = -4 * sig.re := by rfl

/-- Identity `σ̃_r + i σ̃_i = -4 i Σ` (`paper.tex:1191`). -/
theorem idmRogueSigma_eq (sig : ℂ) :
    (idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ) = -4 * I * sig := by
  apply Complex.ext <;> simp [idmRogueSigmaR_apply, idmRogueSigmaI_apply]

/-- Rational limit `γ̃ = (R₀² - ‖Σ‖²) / (Im Σ)²` of the interaction parameter. -/
noncomputable def idmRogueGamma (ρ₁ ρ₂ : ℝ) (sig : ℂ) : ℝ :=
  (idmR0 ρ₁ ρ₂ ^ 2 - ‖sig‖ ^ 2) / sig.im ^ 2

@[simp]
theorem idmRogueGamma_apply (ρ₁ ρ₂ : ℝ) (sig : ℂ) :
    idmRogueGamma ρ₁ ρ₂ sig = (idmR0 ρ₁ ρ₂ ^ 2 - ‖sig‖ ^ 2) / sig.im ^ 2 := by rfl

private lemma sub_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) : z - (r : ℂ) ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg Complex.im h)

private lemma add_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) : z + (r : ℂ) ≠ 0 := by
  simpa [sub_neg_eq_add] using sub_ofReal_ne_zero hz (-r)

private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma sin_sq_add_cos_sq_C (x : ℝ) :
    (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq x

private lemma idmR0_C (ρ₁ ρ₂ : ℝ) :
    (idmR0 ρ₁ ρ₂ : ℂ) = 1 - (ρ₁ : ℂ) ^ 2 - (ρ₂ : ℂ) ^ 2 := by
  simp only [idmR0_apply, ofReal_sub, ofReal_one, ofReal_pow]

private lemma tendsto_sin_div_self_nhdsWithin :
    Filter.Tendsto (fun k : ℝ ↦ Real.sin k / k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h
  refine h.congr (fun k ↦ ?_)
  ring

/-- Exact `k → 0` asymptotic limit `(a(k) - 1) / k → ã` (`paper.tex:1179`). -/
theorem tendsto_idmCounterA_sub_one_div (ρ₁ ρ₂ k₀ : ℝ) {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hsig : Filter.Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀))
    (him : sig₀.im ≠ 0) :
    Filter.Tendsto (fun k : ℝ ↦ (idmCounterA ρ₁ ρ₂ k₀ k (sig k) - 1) / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueA ρ₁ ρ₂ k₀ sig₀)) := by
  have hden_lim : Filter.Tendsto
      (fun k : ℝ ↦ sig k - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (sig₀ - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ))) := by
    refine hsig.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
    have harg : Filter.Tendsto (fun k : ℝ ↦ k₀ + k)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (k₀ + 0)) :=
      tendsto_const_nhds.add (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [add_zero] at harg
    exact (Real.continuous_sin.continuousAt.tendsto.comp harg).const_mul (idmR0 ρ₁ ρ₂)
  have hden_ne0 : sig₀ - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ) ≠ 0 :=
    sub_ofReal_ne_zero him _
  have hev_den : ∀ᶠ k in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      sig k - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ) ≠ 0 :=
    hden_lim.eventually_ne hden_ne0
  have hev_k : ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, k ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hk ↦ hk
  have hnum_lim : Filter.Tendsto
      (fun k : ℝ ↦ 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) *
        ((Real.sin k / k : ℝ) : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ))) := by
    have hsinC : Filter.Tendsto (fun k : ℝ ↦ ((Real.sin k / k : ℝ) : ℂ))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_sin_div_self_nhdsWithin)
    simpa only [mul_one] using tendsto_const_nhds.mul hsinC
  have hquot : Filter.Tendsto
      (fun k : ℝ ↦ 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) *
        ((Real.sin k / k : ℝ) : ℂ) /
        (sig k - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueA ρ₁ ρ₂ k₀ sig₀)) := by
    rw [idmRogueA_apply]
    exact hnum_lim.div hden_lim hden_ne0
  refine hquot.congr' ?_
  filter_upwards [hev_k, hev_den] with k hk hdk
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hsin_diff : ((Real.sin (k₀ + k) - Real.sin (k₀ - k) : ℝ) : ℂ) =
      2 * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ) := by
    exact_mod_cast (by rw [Real.sin_add, Real.sin_sub]; ring :
      Real.sin (k₀ + k) - Real.sin (k₀ - k) = 2 * Real.cos k₀ * Real.sin k)
  rw [idmCounterA_apply, div_sub_one hdk]
  simp only [ofReal_mul, ofReal_sub, ofReal_div] at hsin_diff hdk ⊢
  field_simp [hkC, hdk]
  rw [show 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ) =
      (idmR0 ρ₁ ρ₂ : ℂ) * (2 * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ)) by ring,
    ← hsin_diff]
  ring

/-- Exact `k → 0` asymptotic limit `(b(k) - 1) / k → b̃` (`paper.tex:1180`). -/
theorem tendsto_idmCounterB_sub_one_div (ρ₁ ρ₂ k₀ : ℝ) {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hsig : Filter.Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀))
    (him : sig₀.im ≠ 0) :
    Filter.Tendsto (fun k : ℝ ↦ (idmCounterB ρ₁ ρ₂ k₀ k (sig k) - 1) / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueB ρ₁ ρ₂ k₀ sig₀)) := by
  simpa only [idmCounterB_eq_idmCounterA_neg, idmRogueB_eq_idmRogueA_neg] using
    tendsto_idmCounterA_sub_one_div ρ₁ ρ₂ (-k₀) hsig him

/-- Exact `k → 0` asymptotic limit `(γ(k) - 1) / k² → γ̃` (`paper.tex:1181`). -/
theorem tendsto_idmCounterGammaS_sub_one_div_sq (ρ₁ ρ₂ : ℝ) {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hsig : Filter.Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀))
    (him : sig₀.im ≠ 0) :
    Filter.Tendsto (fun k : ℝ ↦ (idmCounterGammaS ρ₁ ρ₂ k (sig k) - 1) / k ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueGamma ρ₁ ρ₂ sig₀)) := by
  have hcos : Filter.Tendsto (fun k : ℝ ↦ Real.cos k ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa only [Real.cos_zero, one_pow] using
      ((Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).pow 2
  have hnorm : Filter.Tendsto (fun k : ℝ ↦ ‖sig k‖ ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (‖sig₀‖ ^ 2)) :=
    (hsig.norm).pow 2
  have him_t : Filter.Tendsto (fun k : ℝ ↦ (sig k).im ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (sig₀.im ^ 2)) :=
    (Complex.continuous_im.continuousAt.tendsto.comp hsig).pow 2
  have hnum : Filter.Tendsto
      (fun k : ℝ ↦ (Real.sin k / k) ^ 2 * (idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k ^ 2 - ‖sig k‖ ^ 2))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmR0 ρ₁ ρ₂ ^ 2 - ‖sig₀‖ ^ 2)) := by
    simpa only [one_pow, one_mul, mul_one] using (tendsto_sin_div_self_nhdsWithin.pow 2).mul
      ((tendsto_const_nhds.mul hcos).sub hnorm)
  have hlim : Filter.Tendsto
      (fun k : ℝ ↦ (Real.sin k / k) ^ 2 *
        (idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k ^ 2 - ‖sig k‖ ^ 2) / (sig k).im ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueGamma ρ₁ ρ₂ sig₀)) := by
    rw [idmRogueGamma_apply]
    exact hnum.div him_t (pow_ne_zero 2 him)
  refine hlim.congr (fun k ↦ ?_)
  rw [idmCounterGammaS_apply, add_sub_cancel_left, div_pow]
  ring

/-! ### Section 2: Quartic equivalence, ratio formula, and strict positivity `0 < γ̃` -/

private lemma uv_quartic_id_zero (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) :
    let R₀ : ℂ := (idmR0 ρ₁ ρ₂ : ℂ)
    let K : ℂ := ((idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ)
    let u := (sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) ^ 2
    let v := (sig + ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) ^ 2
    R₀ * u * v - (ρ₁ : ℂ) ^ 2 * K * v - (ρ₂ : ℂ) ^ 2 * K * u =
      R₀ * idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig := by
  have hid := idmCounter_quartic_factor_id ρ₁ ρ₂ k₀ 0 sig
  dsimp only at hid ⊢
  simp only [sub_zero, add_zero, Real.cos_zero, ofReal_one, one_pow, mul_one,
    ofReal_mul, ofReal_pow] at hid ⊢
  have hu : (sig - (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2 =
      sig ^ 2 - 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) * sig +
        (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * (1 - (Real.cos k₀ : ℂ) ^ 2) := by
    linear_combination (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * sin_sq_add_cos_sq_C k₀
  have hv : (sig + (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2 =
      sig ^ 2 + 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) * sig +
        (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * (1 - (Real.cos k₀ : ℂ) ^ 2) := by
    linear_combination (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * sin_sq_add_cos_sq_C k₀
  linear_combination hid +
    ((sig - (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2) *
      ((sig + (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2) * idmR0_C ρ₁ ρ₂ -
    (ρ₁ : ℂ) ^ 2 * (sig + (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2 * hu -
    (ρ₂ : ℂ) ^ 2 * (sig - (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2 * hv

/-- Equivalence between `P₄(Σ; k = 0) = 0` and the quadratic coupling
`ρ₁² ã² + ρ₂² b̃² = 4 R₀`. -/
theorem idmRogue_quartic_iff {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hsig : sig.im ≠ 0) :
    idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig = 0 ↔
      (ρ₁ : ℂ) ^ 2 * idmRogueA ρ₁ ρ₂ k₀ sig ^ 2 +
        (ρ₂ : ℂ) ^ 2 * idmRogueB ρ₁ ρ₂ k₀ sig ^ 2 = 4 * (idmR0 ρ₁ ρ₂ : ℂ) := by
  set Da := sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)
  set Db := sig + ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)
  have hDa : Da ≠ 0 := sub_ofReal_ne_zero hsig _
  have hDb : Db ≠ 0 := add_ofReal_ne_zero hsig _
  have hid := uv_quartic_id_zero ρ₁ ρ₂ k₀ sig
  dsimp only at hid
  have hrel : (ρ₁ : ℂ) ^ 2 * idmRogueA ρ₁ ρ₂ k₀ sig ^ 2 +
      (ρ₂ : ℂ) ^ 2 * idmRogueB ρ₁ ρ₂ k₀ sig ^ 2 - 4 * (idmR0 ρ₁ ρ₂ : ℂ) =
      -4 * (idmR0 ρ₁ ρ₂ : ℂ) * idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig / (Da ^ 2 * Db ^ 2) := by
    rw [idmRogueA_apply, idmRogueB_apply]
    change (ρ₁ : ℂ) ^ 2 * (2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) / Da) ^ 2 +
        (ρ₂ : ℂ) ^ 2 * (2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) / Db) ^ 2 -
        4 * (idmR0 ρ₁ ρ₂ : ℂ) =
      -4 * (idmR0 ρ₁ ρ₂ : ℂ) * idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig / (Da ^ 2 * Db ^ 2)
    simp only [Da, Db, ofReal_mul]
    have hDa' : sig - (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) ≠ 0 := by
      simpa [Da, ofReal_mul] using hDa
    have hDb' : sig + (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) ≠ 0 := by
      simpa [Db, ofReal_mul] using hDb
    field_simp [hDa', hDb']
    simp only [ofReal_mul, ofReal_pow] at hid
    linear_combination -4 * hid
  rw [← sub_eq_zero (b := 4 * (idmR0 ρ₁ ρ₂ : ℂ)), hrel, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (pow_ne_zero 2 hDa) (pow_ne_zero 2 hDb)), mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hR))]

private lemma cramer_uv_M_eq_one {ρ₁ ρ₂ R₀ s₀ c₀ : ℝ} {sig u v : ℂ}
    (hR : R₀ ≠ 0) (hsig : sig.im ≠ 0) (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hu_eq : u = sig ^ 2 - 2 * (R₀ : ℂ) * (s₀ : ℂ) * sig +
      (R₀ : ℂ) ^ 2 * (1 - (c₀ : ℂ) ^ 2))
    (hv_eq : v = sig ^ 2 + 2 * (R₀ : ℂ) * (s₀ : ℂ) * sig +
      (R₀ : ℂ) ^ 2 * (1 - (c₀ : ℂ) ^ 2))
    (heq_uv : ((R₀ ^ 2 * c₀ ^ 2 : ℝ) : ℂ) * ((ρ₁ : ℂ) ^ 2 / u + (ρ₂ : ℂ) ^ 2 / v) =
      (R₀ : ℂ)) :
    R₀ = (R₀ ^ 2 * c₀ ^ 2) * (R₀ ^ 2 - ‖sig‖ ^ 2 - R₀ ^ 2 * c₀ ^ 2) *
      (ρ₁ ^ 2 / ‖u‖ ^ 2 + ρ₂ ^ 2 / ‖v‖ ^ 2) := by
  set K := R₀ ^ 2 * c₀ ^ 2
  set M := R₀ ^ 2 - ‖sig‖ ^ 2 - K
  set uc := starRingEnd ℂ u
  set vc := starRingEnd ℂ v
  have mul_conj_normSq : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  have hum := mul_conj_normSq u
  have hvm := mul_conj_normSq v
  have hsm := mul_conj_normSq sig
  apply Complex.ofReal_inj.mp
  by_cases hs₀ : s₀ = 0
  · have hz : (s₀ : ℂ) = 0 := by exact_mod_cast hs₀
    have hvu : v = u := sub_eq_zero.mp (by
      rw [hu_eq, hv_eq]; linear_combination 4 * (R₀ : ℂ) * sig * hz)
    have hequ : (K : ℂ) * (((ρ₁ : ℂ) ^ 2 + (ρ₂ : ℂ) ^ 2) / u) = (R₀ : ℂ) := by
      rw [hvu] at heq_uv; linear_combination heq_uv
    have hur : u = ((K * (ρ₁ ^ 2 + ρ₂ ^ 2) / R₀ : ℝ) : ℂ) := by
      have h1 := hequ
      rw [mul_div_assoc', div_eq_iff hu_ne] at h1
      push_cast; rw [eq_div_iff (ofReal_ne_zero.mpr hR)]; linear_combination h1.symm
    have hre : sig.re = 0 := by
      have hi : u.im = 0 := by rw [hur, ofReal_im]
      rw [show u = sig ^ 2 + (R₀ : ℂ) ^ 2 * (1 - (c₀ : ℂ) ^ 2) from by
        rw [hu_eq]; linear_combination -2 * (R₀ : ℂ) * sig * hz] at hi
      simp only [add_im, sq, mul_im, sub_im, one_im, ofReal_re, ofReal_im, sub_self,
        mul_zero, zero_mul, add_zero] at hi
      exact (mul_eq_zero.mp (by linarith)).resolve_right hsig
    have hsq : sig ^ 2 = ((-‖sig‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ‖sig‖ ^ 2 = sig.im ^ 2 by rw [norm_sq_re_im, hre]; ring]
      apply Complex.ext <;> simp [sq, hre]
    have hMu : (M : ℂ) = u := by
      dsimp only [M, K]; rw [hu_eq, hsq]; push_cast
      linear_combination 2 * (R₀ : ℂ) * sig * hz
    have hu2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = u ^ 2 := by rw [← hum, hur, conj_ofReal]; ring
    simp only [ofReal_mul, ofReal_add, ofReal_div, ofReal_pow]
    rw [show (‖v‖ : ℂ) ^ 2 = u ^ 2 by rw [hvu, ← ofReal_pow]; exact hu2,
      show (‖u‖ : ℂ) ^ 2 = u ^ 2 by rw [← ofReal_pow]; exact hu2, hMu,
      show (K : ℂ) * u * ((ρ₁ : ℂ) ^ 2 / u ^ 2 + (ρ₂ : ℂ) ^ 2 / u ^ 2) =
        (K : ℂ) * (((ρ₁ : ℂ) ^ 2 + (ρ₂ : ℂ) ^ 2) / u) by field_simp [hu_ne], hequ]
  · have hucn : uc ≠ 0 := star_ne_zero.mpr hu_ne
    have hvcn : vc ≠ 0 := star_ne_zero.mpr hv_ne
    have huce : uc = (starRingEnd ℂ sig) ^ 2 - 2 * (R₀ : ℂ) * (s₀ : ℂ) *
        (starRingEnd ℂ sig) + (R₀ : ℂ) ^ 2 * (1 - (c₀ : ℂ) ^ 2) := by
      simp only [uc, hu_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, conj_ofReal]
    have hvce : vc = (starRingEnd ℂ sig) ^ 2 + 2 * (R₀ : ℂ) * (s₀ : ℂ) *
        (starRingEnd ℂ sig) + (R₀ : ℂ) ^ 2 * (1 - (c₀ : ℂ) ^ 2) := by
      simp only [vc, hv_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, conj_ofReal]
    have hequc : (K : ℂ) * ((ρ₁ : ℂ) ^ 2 / uc + (ρ₂ : ℂ) ^ 2 / vc) = (R₀ : ℂ) := by
      simpa only [map_mul, map_add, map_div₀, map_pow, conj_ofReal] using
        congrArg (starRingEnd ℂ) heq_uv
    have hcramer : (K : ℂ) * ((ρ₁ : ℂ) ^ 2 / (u * uc) + (ρ₂ : ℂ) ^ 2 / (v * vc)) *
        (v * uc - u * vc) = (R₀ : ℂ) * ((v - u) - (vc - uc)) := by
      have h1 := congrArg (· * u * v) heq_uv
      have h2 := congrArg (· * uc * vc) hequc
      field_simp [hu_ne, hv_ne, hucn, hvcn] at h1 h2 ⊢
      linear_combination uc * vc * (v - u) * h1 - u * v * (vc - uc) * h2
    have hde : (v - u) - (vc - uc) =
        4 * (R₀ : ℂ) * (s₀ : ℂ) * (sig - starRingEnd ℂ sig) := by
      rw [hu_eq, hv_eq, huce, hvce]; ring
    have hkey : v * uc - u * vc = ((v - u) - (vc - uc)) * (M : ℂ) := by
      rw [show (M : ℂ) = (R₀ : ℂ) ^ 2 - ((‖sig‖ ^ 2 : ℝ) : ℂ) -
        (R₀ : ℂ) ^ 2 * (c₀ : ℂ) ^ 2 by
          simp only [M, K, ofReal_sub, ofReal_mul, ofReal_pow],
        hde, hu_eq, hv_eq, huce, hvce]
      linear_combination -4 * (R₀ : ℂ) * (s₀ : ℂ) * (sig - starRingEnd ℂ sig) * hsm
    have hdne : (v - u) - (vc - uc) ≠ 0 := by
      rw [hde, show sig - starRingEnd ℂ sig = 2 * I * (sig.im : ℂ) by
        apply Complex.ext <;> simp; ring]
      simp [hR, hs₀, hsig]
    rw [hkey] at hcramer
    have hcan := mul_right_cancel₀ hdne (by linear_combination hcramer :
      (K : ℂ) * ((ρ₁ : ℂ) ^ 2 / (u * uc) + (ρ₂ : ℂ) ^ 2 / (v * vc)) * (M : ℂ) *
        ((v - u) - (vc - uc)) = (R₀ : ℂ) * ((v - u) - (vc - uc)))
    rw [hum, hvm] at hcan
    simp only [ofReal_mul, ofReal_add, ofReal_div, ofReal_pow]
    rw [← ofReal_pow ‖u‖ 2, ← ofReal_pow ‖v‖ 2]
    linear_combination -hcan

private lemma rogueA_im_sq_and_norm_pow4 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) :
    let u := (sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) ^ 2
    let K := idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2
    (idmRogueA ρ₁ ρ₂ k₀ sig).im ^ 2 = 4 * K * sig.im ^ 2 / ‖u‖ ^ 2 ∧
      ‖idmRogueA ρ₁ ρ₂ k₀ sig‖ ^ 4 = 16 * K ^ 2 / ‖u‖ ^ 2 := by
  set d := sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)
  set N := 2 * idmR0 ρ₁ ρ₂ * Real.cos k₀
  set K := idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2
  have hu_norm : ‖d ^ 2‖ = ‖d‖ ^ 2 := norm_pow d 2
  have hA_eq : idmRogueA ρ₁ ρ₂ k₀ sig = (N : ℂ) / d := by
    rw [idmRogueA_apply]; simp only [N, d, ofReal_mul, ofReal_ofNat]
  have him : (idmRogueA ρ₁ ρ₂ k₀ sig).im = -(N * sig.im) / ‖d‖ ^ 2 := by
    have hd_im : d.im = sig.im := by simp only [d, sub_im, ofReal_im, sub_zero]
    rw [hA_eq, Complex.div_im, ofReal_re, ofReal_im, Complex.normSq_eq_norm_sq, hd_im]
    ring
  have hnorm : ‖idmRogueA ρ₁ ρ₂ k₀ sig‖ = |N| / ‖d‖ := by
    rw [hA_eq, norm_div, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · rw [him, hu_norm, div_pow, neg_sq, mul_pow,
      show N ^ 2 = 4 * K by dsimp only [N, K]; ring]
  · rw [hnorm, hu_norm, div_pow, show |N| ^ 4 = (|N| ^ 2) ^ 2 by ring, sq_abs,
      show N ^ 2 = 4 * K by dsimp only [N, K]; ring]
    ring

private lemma rogueA_im_ne_zero {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hc0 : Real.cos k₀ ≠ 0) (hsig : sig.im ≠ 0) :
    (idmRogueA ρ₁ ρ₂ k₀ sig).im ≠ 0 := by
  have h := (rogueA_im_sq_and_norm_pow4 ρ₁ ρ₂ k₀ sig).1
  have hK : 0 < idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hR) (sq_pos_of_ne_zero hc0)
  have hu : 0 < ‖(sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) ^ 2‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (pow_ne_zero 2 (sub_ofReal_ne_zero hsig _)))
  have hsq : (idmRogueA ρ₁ ρ₂ k₀ sig).im ^ 2 ≠ 0 := by
    rw [h]
    exact ne_of_gt (div_pos (mul_pos (mul_pos (by norm_num) hK) (sq_pos_of_ne_zero hsig)) hu)
  exact pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp hsq

private lemma rogueGammaDen_pos {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : sig.im ≠ 0) :
    0 < 4 * (ρ₁ ^ 2 * (idmRogueA ρ₁ ρ₂ k₀ sig).im ^ 2 +
      ρ₂ ^ 2 * (idmRogueB ρ₁ ρ₂ k₀ sig).im ^ 2) := by
  have hai : (idmRogueA ρ₁ ρ₂ k₀ sig).im ≠ 0 := rogueA_im_ne_zero hR hc0 hsig
  have hbi : (idmRogueB ρ₁ ρ₂ k₀ sig).im ≠ 0 := by
    rw [idmRogueB_eq_idmRogueA_neg]
    exact rogueA_im_ne_zero hR (by simpa using hc0) hsig
  rcases ne_or_eq ρ₁ 0 with h1 | rfl
  · have hpos : 0 < ρ₁ ^ 2 * (idmRogueA ρ₁ ρ₂ k₀ sig).im ^ 2 :=
      mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero hai)
    have hnn : 0 ≤ ρ₂ ^ 2 * (idmRogueB ρ₁ ρ₂ k₀ sig).im ^ 2 := by positivity
    linarith
  · have h2 : 0 < ρ₂ ^ 2 := by linarith
    have hpos : 0 < ρ₂ ^ 2 * (idmRogueB 0 ρ₂ k₀ sig).im ^ 2 :=
      mul_pos h2 (sq_pos_of_ne_zero hbi)
    nlinarith

/-- Exact positive-denominator ratio formula for `γ̃` on every non-real quartic root
(`paper.tex:1181`, `k → 0` counterpart of `idmCounterGamma`). -/
theorem idmRogueGamma_eq_ratio {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig = 0) :
    idmRogueGamma ρ₁ ρ₂ sig =
      (ρ₁ ^ 2 * ‖idmRogueA ρ₁ ρ₂ k₀ sig‖ ^ 4 + ρ₂ ^ 2 * ‖idmRogueB ρ₁ ρ₂ k₀ sig‖ ^ 4 +
          16 * idmR0 ρ₁ ρ₂) /
        (4 * (ρ₁ ^ 2 * (idmRogueA ρ₁ ρ₂ k₀ sig).im ^ 2 +
          ρ₂ ^ 2 * (idmRogueB ρ₁ ρ₂ k₀ sig).im ^ 2)) := by
  set R₀ := idmR0 ρ₁ ρ₂
  set Da := sig - ((R₀ * Real.sin k₀ : ℝ) : ℂ)
  set Db := sig + ((R₀ * Real.sin k₀ : ℝ) : ℂ)
  set u := Da ^ 2
  set v := Db ^ 2
  have hun : u ≠ 0 := pow_ne_zero 2 (sub_ofReal_ne_zero hsig _)
  have hvn : v ≠ 0 := pow_ne_zero 2 (add_ofReal_ne_zero hsig _)
  have hu_eq : u = sig ^ 2 - 2 * (R₀ : ℂ) * (Real.sin k₀ : ℂ) * sig +
      (R₀ : ℂ) ^ 2 * (1 - (Real.cos k₀ : ℂ) ^ 2) := by
    dsimp only [u, Da]; simp only [ofReal_mul]
    linear_combination (R₀ : ℂ) ^ 2 * sin_sq_add_cos_sq_C k₀
  have hv_eq : v = sig ^ 2 + 2 * (R₀ : ℂ) * (Real.sin k₀ : ℂ) * sig +
      (R₀ : ℂ) ^ 2 * (1 - (Real.cos k₀ : ℂ) ^ 2) := by
    dsimp only [v, Db]; simp only [ofReal_mul]
    linear_combination (R₀ : ℂ) ^ 2 * sin_sq_add_cos_sq_C k₀
  have hid := uv_quartic_id_zero ρ₁ ρ₂ k₀ sig
  dsimp only at hid
  rw [hP4, mul_zero] at hid
  have heq_uv : ((R₀ ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ) *
      ((ρ₁ : ℂ) ^ 2 / u + (ρ₂ : ℂ) ^ 2 / v) = (R₀ : ℂ) := by
    have hu' : (sig - (R₀ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2 = u := by
      dsimp only [u, Da]; simp only [ofReal_mul]
    have hv' : (sig + (R₀ : ℂ) * (Real.sin k₀ : ℂ)) ^ 2 = v := by
      dsimp only [v, Db]; simp only [ofReal_mul]
    simp only [ofReal_mul, ofReal_pow] at hid
    rw [show idmR0 ρ₁ ρ₂ = R₀ from rfl, hu', hv'] at hid
    field_simp [hun, hvn]
    simp only [ofReal_mul, ofReal_pow]
    linear_combination -hid
  have hcramer := cramer_uv_M_eq_one hR hsig hun hvn hu_eq hv_eq heq_uv
  have hA := rogueA_im_sq_and_norm_pow4 ρ₁ ρ₂ k₀ sig
  have hB := rogueA_im_sq_and_norm_pow4 ρ₁ ρ₂ (-k₀) sig
  rw [← idmRogueB_eq_idmRogueA_neg, Real.cos_neg, Real.sin_neg, mul_neg, ofReal_neg,
    sub_neg_eq_add] at hB
  have hAu : (sig - ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) ^ 2 = u := rfl
  have hBv : (sig + ((idmR0 ρ₁ ρ₂ * Real.sin k₀ : ℝ) : ℂ)) ^ 2 = v := rfl
  have hK : idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 = R₀ ^ 2 * Real.cos k₀ ^ 2 := rfl
  dsimp only at hA hB
  rw [hAu, hK] at hA
  rw [hBv, hK] at hB
  have hden_pos := rogueGammaDen_pos hR hρ hc0 hsig
  have hun_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hun
  have hvn_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hvn
  have hc2 := congrArg (· * (‖u‖ ^ 2 * ‖v‖ ^ 2)) hcramer
  field_simp [hun_norm, hvn_norm] at hc2
  rw [idmRogueGamma_apply, eq_div_iff hden_pos.ne', hA.1, hA.2, hB.1, hB.2]
  change (R₀ ^ 2 - ‖sig‖ ^ 2) / sig.im ^ 2 * (4 * (ρ₁ ^ 2 * (4 * (R₀ ^ 2 * Real.cos k₀ ^ 2) *
      sig.im ^ 2 / ‖u‖ ^ 2) + ρ₂ ^ 2 * (4 * (R₀ ^ 2 * Real.cos k₀ ^ 2) * sig.im ^ 2 /
      ‖v‖ ^ 2))) = ρ₁ ^ 2 * (16 * (R₀ ^ 2 * Real.cos k₀ ^ 2) ^ 2 / ‖u‖ ^ 2) +
    ρ₂ ^ 2 * (16 * (R₀ ^ 2 * Real.cos k₀ ^ 2) ^ 2 / ‖v‖ ^ 2) + 16 * R₀
  field_simp [hsig, hun_norm, hvn_norm]
  linear_combination -16 * hc2

/-- Universal strict positivity `0 < γ̃` on any small-background non-real quartic root. -/
theorem idmRogueGamma_pos {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig = 0) :
    0 < idmRogueGamma ρ₁ ρ₂ sig := by
  rw [idmRogueGamma_eq_ratio hR.ne' hρ hc0 hsig hP4]
  have hden := rogueGammaDen_pos hR.ne' hρ hc0 hsig
  have hnum : 0 < ρ₁ ^ 2 * ‖idmRogueA ρ₁ ρ₂ k₀ sig‖ ^ 4 +
      ρ₂ ^ 2 * ‖idmRogueB ρ₁ ρ₂ k₀ sig‖ ^ 4 + 16 * idmR0 ρ₁ ρ₂ := by
    have h1 : 0 ≤ ρ₁ ^ 2 * ‖idmRogueA ρ₁ ρ₂ k₀ sig‖ ^ 4 := by positivity
    have h2 : 0 ≤ ρ₂ ^ 2 * ‖idmRogueB ρ₁ ρ₂ k₀ sig‖ ^ 4 := by positivity
    linarith
  exact div_pos hnum hden

/-- Strict spectral modulus bound `‖Σ‖² < R₀²` on any small-background non-real quartic
root at `k = 0`. -/
theorem norm_sq_lt_idmR0_sq_of_quartic_zero {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig = 0) :
    ‖sig‖ ^ 2 < idmR0 ρ₁ ρ₂ ^ 2 := by
  have hgam := idmRogueGamma_pos hR hρ hc0 hsig hP4
  rw [idmRogueGamma_apply] at hgam
  have hsub := (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hsig)).mp hgam
  linarith

/-! ### Section 3: Rational rogue-wave tau-functions, Hirota equations, and `IsDefocusingIDM` -/

/-- Rational rogue-wave denominator `f_n(t) = γ̃ + (2n + t σ̃_i)² + (t σ̃_r)²`
(`paper.tex:1187-1188`). -/
noncomputable def idmRogueF (ρ₁ ρ₂ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) : ℝ :=
  idmRogueGamma ρ₁ ρ₂ sig + (2 * (n : ℝ) + t * idmRogueSigmaI sig) ^ 2 +
    (t * idmRogueSigmaR sig) ^ 2

@[simp]
theorem idmRogueF_apply (ρ₁ ρ₂ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    idmRogueF ρ₁ ρ₂ sig n t =
      idmRogueGamma ρ₁ ρ₂ sig + (2 * (n : ℝ) + t * idmRogueSigmaI sig) ^ 2 +
        (t * idmRogueSigmaR sig) ^ 2 := by rfl

/-- First-component rational rogue-wave numerator `g_n^{(1)}(t)` (`paper.tex:1187`). -/
noncomputable def idmRogueG1 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
    (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) -
      (t : ℂ) * ((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ))) *
    (idmRogueA ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) +
      (t : ℂ) * ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ)))

@[simp]
theorem idmRogueG1_apply (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    idmRogueG1 ρ₁ ρ₂ k₀ sig n t =
      (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
        (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) -
          (t : ℂ) * ((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ))) *
        (idmRogueA ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) +
          (t : ℂ) * ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ))) := by rfl

/-- Second-component rational rogue-wave numerator `g_n^{(2)}(t)` (`paper.tex:1188`). -/
noncomputable def idmRogueG2 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
    (starRingEnd ℂ (idmRogueB ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) -
      (t : ℂ) * ((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ))) *
    (idmRogueB ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) +
      (t : ℂ) * ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ)))

@[simp]
theorem idmRogueG2_apply (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    idmRogueG2 ρ₁ ρ₂ k₀ sig n t =
      (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
        (starRingEnd ℂ (idmRogueB ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) -
          (t : ℂ) * ((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ))) *
        (idmRogueB ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) +
          (t : ℂ) * ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ))) := by rfl

/-- Counter-propagating symmetry `g_n^{(2)}(k₀) = g_n^{(1)}(-k₀)`. -/
theorem idmRogueG2_eq_idmRogueG1_neg (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    idmRogueG2 ρ₁ ρ₂ k₀ sig n t = idmRogueG1 ρ₁ ρ₂ (-k₀) sig n t := by
  simp only [idmRogueG2_apply, idmRogueG1_apply, idmRogueB_eq_idmRogueA_neg]

/-- First component `q_n^{(1)}(t)` of the rational rogue-wave solution (`paper.tex:1187`). -/
noncomputable def idmRogueSol1 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀ (idmRogueG1 ρ₁ ρ₂ k₀ sig) (idmRogueF ρ₁ ρ₂ sig) n t

@[simp]
theorem idmRogueSol1_apply (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    idmRogueSol1 ρ₁ ρ₂ k₀ sig n t =
      idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀ (idmRogueG1 ρ₁ ρ₂ k₀ sig) (idmRogueF ρ₁ ρ₂ sig) n t := by
  rfl

/-- Second component `q_n^{(2)}(t)` of the rational rogue-wave solution (`paper.tex:1188`). -/
noncomputable def idmRogueSol2 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  idmVectorAnsatz ρ₁ ρ₂ ρ₂ (-k₀) (idmRogueG2 ρ₁ ρ₂ k₀ sig) (idmRogueF ρ₁ ρ₂ sig) n t

@[simp]
theorem idmRogueSol2_apply (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    idmRogueSol2 ρ₁ ρ₂ k₀ sig n t =
      idmVectorAnsatz ρ₁ ρ₂ ρ₂ (-k₀) (idmRogueG2 ρ₁ ρ₂ k₀ sig) (idmRogueF ρ₁ ρ₂ sig) n t := by
  rfl

/-- Time derivative of the rational rogue-wave denominator `idmRogueF`. -/
theorem hasDerivAt_idmRogueF (ρ₁ ρ₂ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    HasDerivAt (idmRogueF ρ₁ ρ₂ sig n)
      (2 * (2 * (n : ℝ) + t * idmRogueSigmaI sig) * idmRogueSigmaI sig +
        2 * (t * idmRogueSigmaR sig) * idmRogueSigmaR sig) t := by
  have hfn : idmRogueF ρ₁ ρ₂ sig n = fun s : ℝ ↦
      idmRogueGamma ρ₁ ρ₂ sig + (2 * (n : ℝ) + s * idmRogueSigmaI sig) ^ 2 +
        (s * idmRogueSigmaR sig) ^ 2 := funext (idmRogueF_apply ρ₁ ρ₂ sig n)
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (n : ℝ) + s * idmRogueSigmaI sig)
      (idmRogueSigmaI sig) t := by
    simpa using ((hasDerivAt_id t).mul_const (idmRogueSigmaI sig)).const_add (2 * (n : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ s * idmRogueSigmaR sig) (idmRogueSigmaR sig) t := by
    simpa using (hasDerivAt_id t).mul_const (idmRogueSigmaR sig)
  rw [hfn]
  refine (((h1.pow 2).const_add (idmRogueGamma ρ₁ ρ₂ sig)).add (h2.pow 2)).congr_deriv ?_
  norm_num

/-- Time derivative of the first rational rogue-wave numerator `idmRogueG1`. -/
theorem hasDerivAt_idmRogueG1 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    HasDerivAt (idmRogueG1 ρ₁ ρ₂ k₀ sig n)
      (((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ)) *
          (idmRogueA ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) +
            (t : ℂ) * ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ))) -
        (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) -
          (t : ℂ) * ((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ))) *
          ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ))) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  set σp : ℂ := (idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ)
  set σm : ℂ := (idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ)
  have hL : HasDerivAt
      (fun s : ℝ ↦ starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) - (s : ℂ) * σm)
      (-σm) t := by
    simpa using ((ht.mul_const σm).const_sub
      (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ)))
  have hR : HasDerivAt
      (fun s : ℝ ↦ idmRogueA ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) + (s : ℂ) * σp) σp t := by
    simpa using ((ht.mul_const σp).const_add (idmRogueA ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ)))
  have hfun : idmRogueG1 ρ₁ ρ₂ k₀ sig n = fun s : ℝ ↦ (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
      (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) - (s : ℂ) * σm) *
        (idmRogueA ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) + (s : ℂ) * σp) :=
    funext (idmRogueG1_apply ρ₁ ρ₂ k₀ sig n)
  rw [hfun]
  refine ((hL.mul hR).const_sub (idmRogueGamma ρ₁ ρ₂ sig : ℂ)).congr_deriv ?_
  ring

/-- Time derivative of the second rational rogue-wave numerator `idmRogueG2`. -/
theorem hasDerivAt_idmRogueG2 (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    HasDerivAt (idmRogueG2 ρ₁ ρ₂ k₀ sig n)
      (((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ)) *
          (idmRogueB ρ₁ ρ₂ k₀ sig + 2 * I * (n : ℂ) +
            (t : ℂ) * ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ))) -
        (starRingEnd ℂ (idmRogueB ρ₁ ρ₂ k₀ sig) + 2 * I * (n : ℂ) -
          (t : ℂ) * ((idmRogueSigmaR sig : ℂ) - I * (idmRogueSigmaI sig : ℂ))) *
          ((idmRogueSigmaR sig : ℂ) + I * (idmRogueSigmaI sig : ℂ))) t := by
  have hfun : idmRogueG2 ρ₁ ρ₂ k₀ sig n = idmRogueG1 ρ₁ ρ₂ (-k₀) sig n :=
    funext (idmRogueG2_eq_idmRogueG1_neg ρ₁ ρ₂ k₀ sig n)
  rw [hfun]
  simpa only [← idmRogueB_eq_idmRogueA_neg] using hasDerivAt_idmRogueG1 ρ₁ ρ₂ (-k₀) sig n t

private lemma exp_I_ofReal (θ : ℝ) :
    Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
  rw [mul_comm I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma exp_neg_I_ofReal (θ : ℝ) :
    Complex.exp (-I * (θ : ℂ)) = (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) := by
  have h := exp_I_ofReal (-θ)
  simpa [ofReal_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using h

private lemma idmVectorH1_rogue_poly (R₀ c₀ s₀ x y W R D α β M γ : ℝ)
    (hD_ne : D ≠ 0) (hD : D = (x - R₀ * s₀) ^ 2 + y ^ 2)
    (hα : D * α = 2 * R₀ * c₀ * (x - R₀ * s₀)) (hβ : D * β = -(2 * R₀ * c₀ * y))
    (hM : D * M = 4 * R₀ ^ 2 * c₀ ^ 2) (hγ : y ^ 2 * γ = R₀ ^ 2 - x ^ 2 - y ^ 2)
    (htrig : c₀ ^ 2 + s₀ ^ 2 = 1) :
    I * (((((8 * y * R - 8 * x * W : ℝ) : ℂ) + I * ((8 * y * β + 8 * x * α : ℝ) : ℂ)) *
          ((γ + W ^ 2 + R ^ 2 : ℝ) : ℂ)) -
        (((8 * y * R - 8 * x * W : ℝ) : ℂ) *
          ((((γ + W ^ 2 + R ^ 2) - M : ℝ) : ℂ) + I * ((-2 * α * W + 2 * β * R : ℝ) : ℂ)))) +
      (R₀ : ℂ) *
        (((c₀ : ℂ) + I * (s₀ : ℂ)) *
            ((((γ + (W + 2) ^ 2 + R ^ 2) - M : ℝ) : ℂ) +
              I * ((-2 * α * (W + 2) + 2 * β * R : ℝ) : ℂ)) *
            ((γ + (W - 2) ^ 2 + R ^ 2 : ℝ) : ℂ) +
          ((c₀ : ℂ) - I * (s₀ : ℂ)) *
            ((((γ + (W - 2) ^ 2 + R ^ 2) - M : ℝ) : ℂ) +
              I * ((-2 * α * (W - 2) + 2 * β * R : ℝ) : ℂ)) *
            ((γ + (W + 2) ^ 2 + R ^ 2 : ℝ) : ℂ) -
          2 * (c₀ : ℂ) *
            ((((γ + W ^ 2 + R ^ 2) - M : ℝ) : ℂ) + I * ((-2 * α * W + 2 * β * R : ℝ) : ℂ)) *
            ((γ + W ^ 2 + R ^ 2 : ℝ) : ℂ)) = 0 := by
  apply Complex.ext
  · rw [zero_re]
    apply mul_left_cancel₀ hD_ne
    rw [mul_zero]
    simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, one_mul, zero_add, add_zero,
      sub_zero, zero_sub]
    linear_combination
      (-8 * (-R ^ 2 * R₀ * s₀ + R ^ 2 * x + 2 * R * W * y + R₀ * W ^ 2 * s₀ - R₀ * γ * s₀ -
        4 * R₀ * s₀ - W ^ 2 * x + γ * x)) * hα +
      (-8 * (-R ^ 2 * y - 2 * R * R₀ * W * s₀ + 2 * R * W * x + W ^ 2 * y + γ * y)) * hβ +
      (-8 * R₀ * c₀) * hM + (16 * R₀ * c₀ * (R ^ 2 - W ^ 2 + γ + 2)) * hD +
      (32 * R₀ * c₀) * hγ + (-32 * R₀ ^ 3 * c₀) * htrig
  · rw [zero_im]
    apply mul_left_cancel₀ hD_ne
    rw [mul_zero]
    simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, one_mul, zero_add, add_zero,
      sub_zero, zero_sub]
    linear_combination (16 * R₀ * W * c₀) * hα + (16 * R * R₀ * c₀) * hβ +
      (8 * (R * y + R₀ * W * s₀ - W * x)) * hM

/-- Exact vanishing of the first bilinear Hirota operator `H₁[g^{(1)}, f] = 0` for any
non-real `Σ` (holding without invoking `P₄(Σ) = 0`). -/
theorem idmVectorH1_idmRogueG1 (ρ₁ ρ₂ k₀ : ℝ) {sig : ℂ} (hsig : sig.im ≠ 0)
    (n : ℤ) (t : ℝ) :
    idmVectorH1 ρ₁ ρ₂ k₀ (idmRogueG1 ρ₁ ρ₂ k₀ sig) (idmRogueF ρ₁ ρ₂ sig) n t = 0 := by
  let x := sig.re
  let y := sig.im
  let R₀ := idmR0 ρ₁ ρ₂
  let s₀ := Real.sin k₀
  let c₀ := Real.cos k₀
  let D : ℝ := (x - R₀ * s₀) ^ 2 + y ^ 2
  let α : ℝ := 2 * R₀ * c₀ * (x - R₀ * s₀) / D
  let β : ℝ := -(2 * R₀ * c₀ * y) / D
  let M : ℝ := α ^ 2 + β ^ 2
  let γ : ℝ := (R₀ ^ 2 - (x ^ 2 + y ^ 2)) / y ^ 2
  let W : ℝ := 2 * (n : ℝ) + t * (-4 * x)
  let R : ℝ := t * (4 * y)
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hsig)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hα : D * α = 2 * R₀ * c₀ * (x - R₀ * s₀) := mul_div_cancel₀ _ hD_ne
  have hβ : D * β = -(2 * R₀ * c₀ * y) := mul_div_cancel₀ _ hD_ne
  have hM : D * M = 4 * R₀ ^ 2 * c₀ ^ 2 := by
    have hD2 : D * (D * M) = D * (4 * R₀ ^ 2 * c₀ ^ 2) := by
      rw [show D * (D * M) = (D * α) ^ 2 + (D * β) ^ 2 by dsimp only [M]; ring, hα, hβ]
      dsimp only [D]; ring
    exact mul_left_cancel₀ hD_ne hD2
  have hγ : y ^ 2 * γ = R₀ ^ 2 - x ^ 2 - y ^ 2 := by
    dsimp only [γ]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 hsig)]; ring
  have htrig : c₀ ^ 2 + s₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq k₀
  have hR0_eq : 1 - ρ₁ ^ 2 - ρ₂ ^ 2 = R₀ := by rw [← idmR0_apply]
  have hd_ne : sig - ((R₀ * s₀ : ℝ) : ℂ) ≠ 0 := sub_ofReal_ne_zero hsig _
  have ha_eq : idmRogueA ρ₁ ρ₂ k₀ sig = (α : ℂ) + I * (β : ℂ) := by
    rw [idmRogueA_apply, div_eq_iff hd_ne]
    apply Complex.ext
    · apply mul_left_cancel₀ hD_ne
      simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im,
        I_re, I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, one_mul, sub_zero, zero_add,
        add_zero]
      rw [show D * (α * (sig.re - R₀ * s₀) - β * sig.im) =
          (D * α) * (x - R₀ * s₀) - (D * β) * y by dsimp only [x, y]; ring, hα, hβ]
      dsimp only [D]; ring
    · apply mul_left_cancel₀ hD_ne
      simp only [mul_im, mul_re, sub_im, sub_re, add_im, add_re, ofReal_im, ofReal_re,
        I_im, I_re, re_ofNat, im_ofNat, mul_zero, zero_mul, zero_add, add_zero, sub_zero,
        one_mul]
      rw [show D * (α * sig.im + β * (sig.re - R₀ * s₀)) =
          (D * α) * y + (D * β) * (x - R₀ * s₀) by dsimp only [x, y]; ring, hα, hβ]
      ring
  have hac_eq : starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) = (α : ℂ) - I * (β : ℂ) := by
    rw [ha_eq, map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]; ring
  have hgam_eq : idmRogueGamma ρ₁ ρ₂ sig = γ := by rw [idmRogueGamma_apply, norm_sq_re_im]
  have hf_at : ∀ (m : ℤ) (Wm : ℝ), 2 * (m : ℝ) + t * (-4 * x) = Wm →
      idmRogueF ρ₁ ρ₂ sig m t = γ + Wm ^ 2 + R ^ 2 := fun m Wm hWm ↦ by
    rw [idmRogueF_apply, hgam_eq, idmRogueSigmaI_apply, idmRogueSigmaR_apply, hWm]
  have hg_at : ∀ (m : ℤ) (Wm : ℝ), 2 * (m : ℝ) + t * (-4 * x) = Wm →
      idmRogueG1 ρ₁ ρ₂ k₀ sig m t =
        (((γ + Wm ^ 2 + R ^ 2) - M : ℝ) : ℂ) + I * ((-2 * α * Wm + 2 * β * R : ℝ) : ℂ) :=
    fun m Wm hWm ↦ by
      rw [idmRogueG1_apply, hac_eq, ha_eq, hgam_eq, idmRogueSigmaR_apply, idmRogueSigmaI_apply]
      apply Complex.ext
      · simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re,
          I_im, re_ofNat, im_ofNat, intCast_re, intCast_im, mul_zero, zero_mul,
          one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
        dsimp only [M, R]; rw [← hWm]; dsimp only [x, y]; ring
      · simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_im, ofReal_re, I_im,
          I_re, re_ofNat, im_ofNat, intCast_im, intCast_re, mul_zero, zero_mul,
          one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
        dsimp only [R]; rw [← hWm]; dsimp only [x, y]; ring
  have hfn := hf_at n W rfl
  have hfp := hf_at (n + 1) (W + 2) (by push_cast; dsimp only [W]; ring)
  have hfm := hf_at (n - 1) (W - 2) (by push_cast; dsimp only [W]; ring)
  have hg1n := hg_at n W rfl
  have hg1p := hg_at (n + 1) (W + 2) (by push_cast; dsimp only [W]; ring)
  have hg1m := hg_at (n - 1) (W - 2) (by push_cast; dsimp only [W]; ring)
  have hdf : deriv (idmRogueF ρ₁ ρ₂ sig n) t = 8 * y * R - 8 * x * W := by
    rw [(hasDerivAt_idmRogueF ρ₁ ρ₂ sig n t).deriv, idmRogueSigmaI_apply, idmRogueSigmaR_apply]
    dsimp only [R, W, x, y]; ring
  have hdg1 : deriv (idmRogueG1 ρ₁ ρ₂ k₀ sig n) t =
      ((8 * y * R - 8 * x * W : ℝ) : ℂ) + I * ((8 * y * β + 8 * x * α : ℝ) : ℂ) := by
    rw [(hasDerivAt_idmRogueG1 ρ₁ ρ₂ k₀ sig n t).deriv, hac_eq, ha_eq,
      idmRogueSigmaR_apply, idmRogueSigmaI_apply]
    apply Complex.ext
    · simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, re_ofNat, im_ofNat, intCast_re, intCast_im, mul_zero, zero_mul,
        one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
      dsimp only [R, W, x, y]; ring
    · simp only [add_im, sub_im, mul_im, add_re, sub_re, mul_re, ofReal_im, ofReal_re, I_im,
        I_re, re_ofNat, im_ofNat, intCast_im, intCast_re, mul_zero, zero_mul,
        one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
      dsimp only [R, W, x, y]; ring
  rw [idmVectorH1_apply, hdg1, hdf, exp_I_ofReal, exp_neg_I_ofReal, hg1n, hg1p, hg1m,
    hfn, hfp, hfm, hR0_eq]
  exact idmVectorH1_rogue_poly R₀ c₀ s₀ x y W R D α β M γ hD_ne rfl hα hβ hM hγ htrig

/-- Exact vanishing of the second bilinear Hirota operator `H₁(-k₀)[g^{(2)}, f] = 0` for any
non-real `Σ`. -/
theorem idmVectorH1_idmRogueG2 (ρ₁ ρ₂ k₀ : ℝ) {sig : ℂ} (hsig : sig.im ≠ 0)
    (n : ℤ) (t : ℝ) :
    idmVectorH1 ρ₁ ρ₂ (-k₀) (idmRogueG2 ρ₁ ρ₂ k₀ sig) (idmRogueF ρ₁ ρ₂ sig) n t = 0 := by
  have hfun : idmRogueG2 ρ₁ ρ₂ k₀ sig = idmRogueG1 ρ₁ ρ₂ (-k₀) sig := by
    funext m s; exact idmRogueG2_eq_idmRogueG1_neg ρ₁ ρ₂ k₀ sig m s
  rw [hfun]
  exact idmVectorH1_idmRogueG1 ρ₁ ρ₂ (-k₀) hsig n t

private lemma rogue_norm_sq_id (γ : ℝ) (a Z : ℂ) :
    ‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ Z) * (a + Z))‖ ^ 2 =
      (γ + ‖Z‖ ^ 2) ^ 2 + ‖a‖ ^ 4 - 2 * ‖a‖ ^ 2 * γ - 2 * (a ^ 2 * starRingEnd ℂ Z ^ 2).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hZ : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := norm_sq_re_im Z
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := norm_sq_re_im a
  rw [show ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 by ring, hZ, ha]
  simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    conj_re, conj_im, sq]
  ring

private lemma rogueF_shift_diff (γ W R : ℝ) :
    (γ + W ^ 2 + R ^ 2) ^ 2 - (γ + (W - 2) ^ 2 + R ^ 2) * (γ + (W + 2) ^ 2 + R ^ 2) =
      8 * (W ^ 2 - R ^ 2) - 8 * γ - 16 := by
  ring

/-- Exact vanishing of the coupled amplitude-norm bilinear Hirota operator
`H₃[g^{(1)}, g^{(2)}, f] = 0` on any non-real quartic root `Σ` of `P₄(Σ; k = 0) = 0`. -/
theorem idmVectorH3_idmRogue {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig = 0) (n : ℤ) (t : ℝ) :
    idmVectorH3 ρ₁ ρ₂ (idmRogueG1 ρ₁ ρ₂ k₀ sig) (idmRogueG2 ρ₁ ρ₂ k₀ sig)
      (idmRogueF ρ₁ ρ₂ sig) n t = 0 := by
  set γ := idmRogueGamma ρ₁ ρ₂ sig
  set a := idmRogueA ρ₁ ρ₂ k₀ sig
  set b := idmRogueB ρ₁ ρ₂ k₀ sig
  set R₀ := idmR0 ρ₁ ρ₂
  set W : ℝ := 2 * (n : ℝ) + t * idmRogueSigmaI sig
  set R : ℝ := t * idmRogueSigmaR sig
  set Z : ℂ := (R : ℂ) + I * (W : ℂ)
  have hZ_norm : ‖Z‖ ^ 2 = R ^ 2 + W ^ 2 := by rw [norm_sq_re_im]; simp [Z]
  have hZ_star_sq : (starRingEnd ℂ Z ^ 2).re = R ^ 2 - W ^ 2 := by
    simp only [Z, map_add, map_mul, conj_I, conj_ofReal, sq, mul_re, mul_im, add_re, add_im,
      ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]; ring
  have hf_n : idmRogueF ρ₁ ρ₂ sig n t = γ + ‖Z‖ ^ 2 := by
    rw [idmRogueF_apply, hZ_norm]; ring
  have hf_m : idmRogueF ρ₁ ρ₂ sig (n - 1) t = γ + (W - 2) ^ 2 + R ^ 2 := by
    rw [idmRogueF_apply]; simp only [Int.cast_sub, Int.cast_one]; dsimp only [W, R]; ring
  have hf_p : idmRogueF ρ₁ ρ₂ sig (n + 1) t = γ + (W + 2) ^ 2 + R ^ 2 := by
    rw [idmRogueF_apply]; simp only [Int.cast_add, Int.cast_one]; dsimp only [W, R]; ring
  have hg1 : idmRogueG1 ρ₁ ρ₂ k₀ sig n t =
      (γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ Z) * (a + Z) := by
    rw [idmRogueG1_apply]
    congr 1; congr 1
    · simp only [Z, map_add, map_mul, conj_I, conj_ofReal]; dsimp only [R, W]; push_cast; ring
    · simp only [Z]; dsimp only [R, W]; push_cast; ring
  have hg2 : idmRogueG2 ρ₁ ρ₂ k₀ sig n t =
      (γ : ℂ) - (starRingEnd ℂ b - starRingEnd ℂ Z) * (b + Z) := by
    rw [idmRogueG2_apply]
    congr 1; congr 1
    · simp only [Z, map_add, map_mul, conj_I, conj_ofReal]; dsimp only [R, W]; push_cast; ring
    · simp only [Z]; dsimp only [R, W]; push_cast; ring
  have hn1 := rogue_norm_sq_id γ a Z
  have hn2 := rogue_norm_sq_id γ b Z
  rw [← hg1] at hn1
  rw [← hg2] at hn2
  have hfn_WR : idmRogueF ρ₁ ρ₂ sig n t = γ + W ^ 2 + R ^ 2 := by rw [hf_n, hZ_norm]; ring
  have hshift := rogueF_shift_diff γ W R
  have hqC : (ρ₁ : ℂ) ^ 2 * a ^ 2 + (ρ₂ : ℂ) ^ 2 * b ^ 2 - 4 * (R₀ : ℂ) = 0 :=
    sub_eq_zero.mpr ((idmRogue_quartic_iff hR hsig).mp hP4)
  have hqZ_re : (((ρ₁ : ℂ) ^ 2 * a ^ 2 + (ρ₂ : ℂ) ^ 2 * b ^ 2 - 4 * (R₀ : ℂ)) *
      starRingEnd ℂ Z ^ 2).re = 0 := by
    rw [hqC, zero_mul, zero_re]
  have hqZ_expand : (((ρ₁ : ℂ) ^ 2 * a ^ 2 + (ρ₂ : ℂ) ^ 2 * b ^ 2 - 4 * (R₀ : ℂ)) *
      starRingEnd ℂ Z ^ 2).re =
      ρ₁ ^ 2 * (a ^ 2 * starRingEnd ℂ Z ^ 2).re +
        ρ₂ ^ 2 * (b ^ 2 * starRingEnd ℂ Z ^ 2).re - 4 * R₀ * (R ^ 2 - W ^ 2) := by
    rw [← hZ_star_sq]
    simp only [sub_mul, add_mul, mul_assoc, sub_re, add_re, mul_re, ← ofReal_pow,
      ofReal_re, ofReal_im, zero_mul, sub_zero, re_ofNat, im_ofNat]
  have hre_q : ρ₁ ^ 2 * (a.re ^ 2 - a.im ^ 2) + ρ₂ ^ 2 * (b.re ^ 2 - b.im ^ 2) = 4 * R₀ := by
    have hre := congrArg Complex.re ((idmRogue_quartic_iff hR hsig).mp hP4)
    change ((ρ₁ : ℂ) ^ 2 * a ^ 2 + (ρ₂ : ℂ) ^ 2 * b ^ 2).re = (4 * (R₀ : ℂ)).re at hre
    rw [add_re, mul_re, mul_re, ← ofReal_pow, ← ofReal_pow, ofReal_re, ofReal_im,
      zero_mul, sub_zero, sq a, sq b, mul_re, mul_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, re_ofNat, im_ofNat] at hre
    simp only [ofReal_re, ofReal_im, mul_zero, sub_zero] at hre
    linear_combination hre
  have him_diff : ρ₁ ^ 2 * ‖a‖ ^ 2 + ρ₂ ^ 2 * ‖b‖ ^ 2 - 4 * R₀ =
      2 * (ρ₁ ^ 2 * a.im ^ 2 + ρ₂ ^ 2 * b.im ^ 2) := by
    rw [norm_sq_re_im a, norm_sq_re_im b]; linarith
  have hgam_eq : 4 * (ρ₁ ^ 2 * a.im ^ 2 + ρ₂ ^ 2 * b.im ^ 2) * γ =
      ρ₁ ^ 2 * ‖a‖ ^ 4 + ρ₂ ^ 2 * ‖b‖ ^ 4 + 16 * R₀ := by
    have hden := rogueGammaDen_pos hR hρ hc0 hsig
    have hr := idmRogueGamma_eq_ratio hR hρ hc0 hsig hP4
    rw [eq_div_iff hden.ne'] at hr
    linarith
  have hR0_sum : 1 - ρ₁ ^ 2 - ρ₂ ^ 2 = R₀ := by rw [← idmR0_apply]
  rw [idmVectorH3_apply, hn1, hn2, hR0_sum, hf_m, hf_p, hf_n]
  have hH3_decomp : (γ + ‖Z‖ ^ 2) ^ 2 -
      ρ₁ ^ 2 * ((γ + ‖Z‖ ^ 2) ^ 2 + ‖a‖ ^ 4 - 2 * ‖a‖ ^ 2 * γ -
        2 * (a ^ 2 * starRingEnd ℂ Z ^ 2).re) -
      ρ₂ ^ 2 * ((γ + ‖Z‖ ^ 2) ^ 2 + ‖b‖ ^ 4 - 2 * ‖b‖ ^ 2 * γ -
        2 * (b ^ 2 * starRingEnd ℂ Z ^ 2).re) -
      R₀ * (γ + (W - 2) ^ 2 + R ^ 2) * (γ + (W + 2) ^ 2 + R ^ 2) =
      2 * (ρ₁ ^ 2 * (a ^ 2 * starRingEnd ℂ Z ^ 2).re +
        ρ₂ ^ 2 * (b ^ 2 * starRingEnd ℂ Z ^ 2).re - 4 * R₀ * (R ^ 2 - W ^ 2)) +
      2 * γ * (ρ₁ ^ 2 * ‖a‖ ^ 2 + ρ₂ ^ 2 * ‖b‖ ^ 2 - 4 * R₀) -
      (ρ₁ ^ 2 * ‖a‖ ^ 4 + ρ₂ ^ 2 * ‖b‖ ^ 4 + 16 * R₀) := by
    rw [hZ_norm]
    linear_combination ((γ + W ^ 2 + R ^ 2) ^ 2) * hR0_sum + R₀ * hshift
  rw [hH3_decomp, ← hqZ_expand, hqZ_re, him_diff]
  linarith

/-- Global strict positivity `0 < f_n(t)` of the rogue-wave denominator whenever `0 < γ̃`. -/
theorem idmRogueF_pos {ρ₁ ρ₂ : ℝ} {sig : ℂ} (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig)
    (n : ℤ) (t : ℝ) : 0 < idmRogueF ρ₁ ρ₂ sig n t := by
  rw [idmRogueF_apply]
  have h1 : 0 ≤ (2 * (n : ℝ) + t * idmRogueSigmaI sig) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (t * idmRogueSigmaR sig) ^ 2 := sq_nonneg _
  linarith

/-- Global satisfaction of `IsDefocusingIDM` by the rational rogue-wave solution
`idmRogueSol1, idmRogueSol2` (`paper.tex:1187-1188`). -/
theorem isDefocusingIDM_idmRogueSol {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ 0 sig = 0) :
    IsDefocusingIDM (idmRogueSol1 ρ₁ ρ₂ k₀ sig) (idmRogueSol2 ρ₁ ρ₂ k₀ sig) := by
  have hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig := idmRogueGamma_pos hR hρ hc0 hsig hP4
  exact isDefocusingIDM_vectorAnsatz
    (fun n t ↦ (hasDerivAt_idmRogueG1 ρ₁ ρ₂ k₀ sig n t).differentiableAt)
    (fun n t ↦ (hasDerivAt_idmRogueG2 ρ₁ ρ₂ k₀ sig n t).differentiableAt)
    (fun n t ↦ (hasDerivAt_idmRogueF ρ₁ ρ₂ sig n t).differentiableAt)
    (fun n t ↦ (idmRogueF_pos hγ n t).ne')
    (fun n t ↦ idmVectorH1_idmRogueG1 ρ₁ ρ₂ k₀ hsig n t)
    (fun n t ↦ idmVectorH1_idmRogueG2 ρ₁ ρ₂ k₀ hsig n t)
    (fun n t ↦ idmVectorH3_idmRogue hR.ne' hρ hc0 hsig hP4 n t)

/-! ### Section 4: Spatiotemporal background asymptotics -/

private lemma tendsto_norm_rogue_ratio_one {α : Type*} {l : Filter α}
    {γ : ℝ} {a : ℂ} {Z : α → ℂ} (hγ : 0 < γ)
    (hZ : Filter.Tendsto (fun x ↦ ‖Z x‖) l Filter.atTop) :
    Filter.Tendsto
      (fun x ↦ ‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x))‖ /
        |(γ + ‖Z x‖ ^ 2)|) l (nhds 1) := by
  have hdiv_zero : Filter.Tendsto
      (fun x ↦ (‖a‖ ^ 2 + 2 * ‖a‖ * ‖Z x‖) / (γ + ‖Z x‖ ^ 2)) l (nhds 0) := by
    have hZsq : Filter.Tendsto (fun x ↦ ‖Z x‖ ^ 2) l Filter.atTop := by
      simpa only [sq] using hZ.atTop_mul_atTop₀ hZ
    have hnum : Filter.Tendsto (fun x ↦ ‖a‖ ^ 2 / ‖Z x‖ ^ 2 + 2 * ‖a‖ / ‖Z x‖)
        l (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop hZsq).add (tendsto_const_nhds.div_atTop hZ)
    have hden : Filter.Tendsto (fun x ↦ γ / ‖Z x‖ ^ 2 + 1) l (nhds (0 + 1)) :=
      (tendsto_const_nhds.div_atTop hZsq).add tendsto_const_nhds
    have hq : Filter.Tendsto
        (fun x ↦ (‖a‖ ^ 2 / ‖Z x‖ ^ 2 + 2 * ‖a‖ / ‖Z x‖) / (γ / ‖Z x‖ ^ 2 + 1))
        l (nhds ((0 + 0) / (0 + 1))) := hnum.div hden (by norm_num)
    rw [zero_add, zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [hZ.eventually_ne_atTop 0] with x hnz
    field_simp [hnz]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hdiv_zero)
  intro x
  have hf_pos : 0 < γ + ‖Z x‖ ^ 2 := by positivity
  rw [abs_of_pos hf_pos, Real.norm_eq_abs]
  have hdiff : ((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x)) =
      ((γ + ‖Z x‖ ^ 2 : ℝ) : ℂ) -
        ((‖a‖ ^ 2 : ℝ) : ℂ) + a * starRingEnd ℂ (Z x) - starRingEnd ℂ a * Z x := by
    have hmul : Z x * starRingEnd ℂ (Z x) = ((‖Z x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    have hmul_a : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    simp only [ofReal_add]
    linear_combination hmul - hmul_a
  have htri : |‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x))‖ -
      (γ + ‖Z x‖ ^ 2)| ≤ ‖a‖ ^ 2 + 2 * ‖a‖ * ‖Z x‖ := by
    have h1 : |‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x))‖ -
        ‖((γ + ‖Z x‖ ^ 2 : ℝ) : ℂ)‖| ≤
        ‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x)) -
          ((γ + ‖Z x‖ ^ 2 : ℝ) : ℂ)‖ :=
      abs_norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hf_pos.le] at h1
    refine h1.trans ?_
    rw [hdiff, show ((γ + ‖Z x‖ ^ 2 : ℝ) : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) +
        a * starRingEnd ℂ (Z x) - starRingEnd ℂ a * Z x - ((γ + ‖Z x‖ ^ 2 : ℝ) : ℂ) =
        -((‖a‖ ^ 2 : ℝ) : ℂ) + (a * starRingEnd ℂ (Z x) - starRingEnd ℂ a * Z x) by ring]
    calc ‖-((‖a‖ ^ 2 : ℝ) : ℂ) + (a * starRingEnd ℂ (Z x) - starRingEnd ℂ a * Z x)‖
        ≤ ‖-((‖a‖ ^ 2 : ℝ) : ℂ)‖ + ‖a * starRingEnd ℂ (Z x) - starRingEnd ℂ a * Z x‖ :=
          norm_add_le _ _
      _ ≤ ‖((‖a‖ ^ 2 : ℝ) : ℂ)‖ + (‖a * starRingEnd ℂ (Z x)‖ + ‖starRingEnd ℂ a * Z x‖) := by
          rw [norm_neg]; gcongr; exact norm_sub_le _ _
      _ = ‖a‖ ^ 2 + 2 * ‖a‖ * ‖Z x‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul,
            RCLike.norm_conj, RCLike.norm_conj]; ring
  rw [show ‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x))‖ /
      (γ + ‖Z x‖ ^ 2) - 1 =
      (‖((γ : ℂ) - (starRingEnd ℂ a - starRingEnd ℂ (Z x)) * (a + Z x))‖ -
        (γ + ‖Z x‖ ^ 2)) / (γ + ‖Z x‖ ^ 2) by field_simp [hf_pos.ne'],
    abs_div, abs_of_pos hf_pos]
  exact div_le_div_of_nonneg_right htri hf_pos.le

private lemma rogue_norm_sol1_eq (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    let R := t * idmRogueSigmaR sig
    let W := 2 * (n : ℝ) + t * idmRogueSigmaI sig
    let Z : ℂ := (R : ℂ) + I * (W : ℂ)
    ‖idmRogueSol1 ρ₁ ρ₂ k₀ sig n t‖ =
      |ρ₁| * (‖((idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
        (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) - starRingEnd ℂ Z) *
          (idmRogueA ρ₁ ρ₂ k₀ sig + Z))‖ /
        |idmRogueGamma ρ₁ ρ₂ sig + ‖Z‖ ^ 2|) := by
  intro R W Z
  rw [idmRogueSol1_apply, norm_idmVectorAnsatz]
  have hZ_norm : ‖Z‖ ^ 2 = R ^ 2 + W ^ 2 := by rw [norm_sq_re_im]; simp [Z]
  have hf : idmRogueF ρ₁ ρ₂ sig n t = idmRogueGamma ρ₁ ρ₂ sig + ‖Z‖ ^ 2 := by
    rw [idmRogueF_apply, hZ_norm]; dsimp only [R, W]; ring
  have hg : idmRogueG1 ρ₁ ρ₂ k₀ sig n t =
      (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
        (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig) - starRingEnd ℂ Z) *
          (idmRogueA ρ₁ ρ₂ k₀ sig + Z) := by
    rw [idmRogueG1_apply]
    congr 1; congr 1
    · simp only [Z, map_add, map_mul, conj_I, conj_ofReal]; dsimp only [R, W]; push_cast; ring
    · simp only [Z]; dsimp only [R, W]; push_cast; ring
  rw [hf, hg]

private lemma rogue_norm_sol2_eq (ρ₁ ρ₂ k₀ : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    let R := t * idmRogueSigmaR sig
    let W := 2 * (n : ℝ) + t * idmRogueSigmaI sig
    let Z : ℂ := (R : ℂ) + I * (W : ℂ)
    ‖idmRogueSol2 ρ₁ ρ₂ k₀ sig n t‖ =
      |ρ₂| * (‖((idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
        (starRingEnd ℂ (idmRogueB ρ₁ ρ₂ k₀ sig) - starRingEnd ℂ Z) *
          (idmRogueB ρ₁ ρ₂ k₀ sig + Z))‖ /
        |idmRogueGamma ρ₁ ρ₂ sig + ‖Z‖ ^ 2|) := by
  intro R W Z
  rw [idmRogueSol2_apply, norm_idmVectorAnsatz]
  have hZ_norm : ‖Z‖ ^ 2 = R ^ 2 + W ^ 2 := by rw [norm_sq_re_im]; simp [Z]
  have hf : idmRogueF ρ₁ ρ₂ sig n t = idmRogueGamma ρ₁ ρ₂ sig + ‖Z‖ ^ 2 := by
    rw [idmRogueF_apply, hZ_norm]; dsimp only [R, W]; ring
  have hg : idmRogueG2 ρ₁ ρ₂ k₀ sig n t =
      (idmRogueGamma ρ₁ ρ₂ sig : ℂ) -
        (starRingEnd ℂ (idmRogueB ρ₁ ρ₂ k₀ sig) - starRingEnd ℂ Z) *
          (idmRogueB ρ₁ ρ₂ k₀ sig + Z) := by
    rw [idmRogueG2_apply]
    congr 1; congr 1
    · simp only [Z, map_add, map_mul, conj_I, conj_ofReal]; dsimp only [R, W]; push_cast; ring
    · simp only [Z]; dsimp only [R, W]; push_cast; ring
  rw [hf, hg]

private lemma tendsto_norm_Z_spatial_atTop (sig : ℂ) (t : ℝ) :
    Filter.Tendsto
      (fun n : ℤ ↦ ‖((t * idmRogueSigmaR sig : ℝ) : ℂ) +
        I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ)‖)
      Filter.atTop Filter.atTop := by
  have him : Filter.Tendsto (fun n : ℤ ↦ 2 * (n : ℝ) + t * idmRogueSigmaI sig)
      Filter.atTop Filter.atTop :=
    ((tendsto_intCast_atTop_atTop : Filter.Tendsto (Int.cast : ℤ → ℝ) Filter.atTop
      Filter.atTop).const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono (fun n : ℤ ↦ ?_) him
  have h1 : 2 * (n : ℝ) + t * idmRogueSigmaI sig ≤ |2 * (n : ℝ) + t * idmRogueSigmaI sig| :=
    le_abs_self _
  have h2 := Complex.abs_im_le_norm (((t * idmRogueSigmaR sig : ℝ) : ℂ) +
    I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ))
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add] at h2
  exact h1.trans h2

private lemma tendsto_norm_Z_spatial_atBot (sig : ℂ) (t : ℝ) :
    Filter.Tendsto
      (fun n : ℤ ↦ ‖((t * idmRogueSigmaR sig : ℝ) : ℂ) +
        I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ)‖)
      Filter.atBot Filter.atTop := by
  have him : Filter.Tendsto (fun n : ℤ ↦ -(2 * (n : ℝ) + t * idmRogueSigmaI sig))
      Filter.atBot Filter.atTop := by
    have hneg : Filter.Tendsto (fun n : ℤ ↦ ((-n : ℤ) : ℝ)) Filter.atBot Filter.atTop :=
      tendsto_intCast_atTop_atTop.comp Filter.tendsto_neg_atBot_atTop
    have hmul := (hneg.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      (tendsto_const_nhds (x := -(t * idmRogueSigmaI sig)))
    exact hmul.congr (fun n ↦ by push_cast; ring)
  refine Filter.tendsto_atTop_mono (fun n : ℤ ↦ ?_) him
  have h1 : -(2 * (n : ℝ) + t * idmRogueSigmaI sig) ≤ |2 * (n : ℝ) + t * idmRogueSigmaI sig| :=
    neg_le_abs _
  have h2 := Complex.abs_im_le_norm (((t * idmRogueSigmaR sig : ℝ) : ℂ) +
    I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ))
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add] at h2
  exact h1.trans h2

private lemma tendsto_norm_Z_temporal_atTop {sig : ℂ} (hsig : sig.im ≠ 0) (n : ℤ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ‖((t * idmRogueSigmaR sig : ℝ) : ℂ) +
        I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ)‖)
      Filter.atTop Filter.atTop := by
  have hsr : idmRogueSigmaR sig ≠ 0 := by simp [idmRogueSigmaR_apply, hsig]
  have hre : Filter.Tendsto (fun t : ℝ ↦ t * |idmRogueSigmaR sig|) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const (abs_pos.mpr hsr)
  refine Filter.tendsto_atTop_mono (fun t : ℝ ↦ ?_) hre
  have h1 : t * |idmRogueSigmaR sig| ≤ |t * idmRogueSigmaR sig| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg _)
  have h2 := Complex.abs_re_le_norm (((t * idmRogueSigmaR sig : ℝ) : ℂ) +
    I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ))
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, mul_zero, sub_self,
    add_zero] at h2
  exact h1.trans h2

private lemma tendsto_norm_Z_temporal_atBot {sig : ℂ} (hsig : sig.im ≠ 0) (n : ℤ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ‖((t * idmRogueSigmaR sig : ℝ) : ℂ) +
        I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ)‖)
      Filter.atBot Filter.atTop := by
  have hsr : idmRogueSigmaR sig ≠ 0 := by simp [idmRogueSigmaR_apply, hsig]
  have hre : Filter.Tendsto (fun t : ℝ ↦ (-t) * |idmRogueSigmaR sig|) Filter.atBot Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.atTop_mul_const (abs_pos.mpr hsr)
  refine Filter.tendsto_atTop_mono (fun t : ℝ ↦ ?_) hre
  have h1 : (-t) * |idmRogueSigmaR sig| ≤ |t * idmRogueSigmaR sig| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs t) (abs_nonneg _)
  have h2 := Complex.abs_re_le_norm (((t * idmRogueSigmaR sig : ℝ) : ℂ) +
    I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig : ℝ) : ℂ))
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, mul_zero, sub_self,
    add_zero] at h2
  exact h1.trans h2

/-- Spatial localization as `n → +∞`: `‖q_n^{(1)}(t)‖ → |ρ₁|`. -/
theorem tendsto_norm_idmRogueSol1_spatial_atTop {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (t : ℝ) :
    Filter.Tendsto (fun n : ℤ ↦ ‖idmRogueSol1 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atTop (nhds |ρ₁|) := by
  simp_rw [rogue_norm_sol1_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₁|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_spatial_atTop sig t))

/-- Spatial localization as `n → -∞`: `‖q_n^{(1)}(t)‖ → |ρ₁|`. -/
theorem tendsto_norm_idmRogueSol1_spatial_atBot {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (t : ℝ) :
    Filter.Tendsto (fun n : ℤ ↦ ‖idmRogueSol1 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atBot (nhds |ρ₁|) := by
  simp_rw [rogue_norm_sol1_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₁|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_spatial_atBot sig t))

/-- Spatial localization as `n → +∞`: `‖q_n^{(2)}(t)‖ → |ρ₂|`. -/
theorem tendsto_norm_idmRogueSol2_spatial_atTop {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (t : ℝ) :
    Filter.Tendsto (fun n : ℤ ↦ ‖idmRogueSol2 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atTop (nhds |ρ₂|) := by
  simp_rw [rogue_norm_sol2_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₂|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_spatial_atTop sig t))

/-- Spatial localization as `n → -∞`: `‖q_n^{(2)}(t)‖ → |ρ₂|`. -/
theorem tendsto_norm_idmRogueSol2_spatial_atBot {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (t : ℝ) :
    Filter.Tendsto (fun n : ℤ ↦ ‖idmRogueSol2 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atBot (nhds |ρ₂|) := by
  simp_rw [rogue_norm_sol2_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₂|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_spatial_atBot sig t))

/-- Temporal localization as `t → +∞`: `‖q_n^{(1)}(t)‖ → |ρ₁|`. -/
theorem tendsto_norm_idmRogueSol1_temporal_atTop {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (hsig : sig.im ≠ 0) (n : ℤ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖idmRogueSol1 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atTop (nhds |ρ₁|) := by
  simp_rw [rogue_norm_sol1_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₁|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_temporal_atTop hsig n))

/-- Temporal localization as `t → -∞`: `‖q_n^{(1)}(t)‖ → |ρ₁|`. -/
theorem tendsto_norm_idmRogueSol1_temporal_atBot {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (hsig : sig.im ≠ 0) (n : ℤ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖idmRogueSol1 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atBot (nhds |ρ₁|) := by
  simp_rw [rogue_norm_sol1_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₁|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_temporal_atBot hsig n))

/-- Temporal localization as `t → +∞`: `‖q_n^{(2)}(t)‖ → |ρ₂|`. -/
theorem tendsto_norm_idmRogueSol2_temporal_atTop {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (hsig : sig.im ≠ 0) (n : ℤ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖idmRogueSol2 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atTop (nhds |ρ₂|) := by
  simp_rw [rogue_norm_sol2_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₂|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_temporal_atTop hsig n))

/-- Temporal localization as `t → -∞`: `‖q_n^{(2)}(t)‖ → |ρ₂|`. -/
theorem tendsto_norm_idmRogueSol2_temporal_atBot {ρ₁ ρ₂ k₀ : ℝ} {sig : ℂ}
    (hγ : 0 < idmRogueGamma ρ₁ ρ₂ sig) (hsig : sig.im ≠ 0) (n : ℤ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖idmRogueSol2 ρ₁ ρ₂ k₀ sig n t‖)
      Filter.atBot (nhds |ρ₂|) := by
  simp_rw [rogue_norm_sol2_eq]
  simpa only [mul_one] using (tendsto_const_nhds (x := |ρ₂|)).mul
    (tendsto_norm_rogue_ratio_one hγ (tendsto_norm_Z_temporal_atBot hsig n))

/-! ### Section 5: Concrete parameter inhabitation for Fig. 9 (`paper.tex:1197`) -/

private lemma cos_two_fifths_bounds :
    (92 / 100 : ℝ) < Real.cos (4 / 10) ∧ Real.cos (4 / 10) ≤ 691 / 750 := by
  have h1 : (92 / 100 : ℝ) < Real.cos (4 / 10) := by
    have hlt := Real.one_sub_sq_div_two_lt_cos (show (4 / 10 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : Real.cos (4 / 10) ≤ 691 / 750 := by
    have hbd := Real.cos_bound (show |(4 / 10 : ℝ)| ≤ 1 by norm_num)
    have habs : |(4 / 10 : ℝ)| = 4 / 10 := abs_of_nonneg (by norm_num)
    rw [habs] at hbd
    linarith [(abs_le.mp hbd).2]
  exact ⟨h1, h2⟩

/-- Strict positivity of the quartic discriminant `Δ(0.5, 0.3, 0.4, 0) > 0` for the Fig. 9
rogue-wave parameters (`paper.tex:1197`). -/
theorem idmDiscriminant_fig9_pos : 0 < idmDiscriminant (5 / 10) (3 / 10) (4 / 10) 0 := by
  obtain ⟨hc_lo, hc_hi⟩ := cos_two_fifths_bounds
  set u := Real.cos (4 / 10) ^ 2
  have hu_lo : (8464 / 10000 : ℝ) < u := by
    dsimp only [u]; nlinarith
  have hu_hi : u < 85 / 100 := by
    dsimp only [u]
    have hsq : Real.cos (4 / 10) ^ 2 ≤ (691 / 750 : ℝ) ^ 2 := by nlinarith
    linarith
  have hs_sq : Real.sin (4 / 10) ^ 2 = 1 - u := by
    dsimp only [u]; linarith [Real.sin_sq_add_cos_sq (4 / 10)]
  have hc2 : Real.cos (2 * (4 / 10 : ℝ)) = 2 * u - 1 := by
    simpa only [u] using Real.cos_two_mul (4 / 10)
  have hR0 : idmR0 (5 / 10) (3 / 10) = 33 / 50 := by norm_num [idmR0_apply]
  set s₀ := idmQuarticS0 (5 / 10) (3 / 10) (4 / 10) 0
  set s₁ := idmQuarticS1 (5 / 10) (3 / 10) (4 / 10) 0
  set s₂ := idmQuarticS2 (5 / 10) (3 / 10) (4 / 10) 0
  have hs₀_eq : s₀ = (33 / 50 : ℝ) ^ 3 * (u - 1) * (u - 33 / 50) := by
    simp only [s₀, idmQuarticS0_apply, hR0, Real.cos_zero, one_pow, mul_one, u]
  have hs₂_eq : s₂ = 1617 / 2500 * u - 1089 / 1250 := by
    simp only [s₂, idmQuarticS2_apply, hR0, Real.cos_zero, mul_zero, mul_one, hc2, hs_sq]; ring
  have hs₁_sq_eq : s₁ ^ 2 = 4 * (33 / 50 : ℝ) ^ 4 * (16 / 100) ^ 2 * u ^ 2 * (1 - u) := by
    simp only [s₁, idmQuarticS1_apply, hR0, Real.cos_zero, mul_one]
    have h1 : (Real.cos (4 / 10) ^ 2) ^ 2 = u ^ 2 := rfl
    calc (-2 * (33 / 50 : ℝ) ^ 2 * ((5 / 10 : ℝ) ^ 2 - (3 / 10 : ℝ) ^ 2) *
            Real.cos (4 / 10) ^ 2 * Real.sin (4 / 10)) ^ 2
        = 4 * (33 / 50 : ℝ) ^ 4 * ((16 / 100 : ℝ) ^ 2) *
            (Real.cos (4 / 10) ^ 2) ^ 2 * Real.sin (4 / 10) ^ 2 := by ring
      _ = 4 * (33 / 50 : ℝ) ^ 4 * (16 / 100) ^ 2 * u ^ 2 * (1 - u) := by rw [h1, hs_sq]
  have hs₀_lo : (-84 / 10000 : ℝ) ≤ s₀ := by rw [hs₀_eq]; nlinarith
  have hs₀_hi : s₀ ≤ -80 / 10000 := by rw [hs₀_eq]; nlinarith
  have hs₂_lo : (-324 / 1000 : ℝ) ≤ s₂ := by rw [hs₂_eq]; linarith
  have hs₂_hi : s₂ ≤ -321 / 1000 := by rw [hs₂_eq]; linarith
  have hs₁_hi : s₁ ^ 2 ≤ 216 / 100000 := by rw [hs₁_sq_eq]; nlinarith
  set T₁ := 72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2
  set T₂ := s₀ + s₂ ^ 2 / 12
  have hT₁_lo : (19 / 100 : ℝ) ≤ T₁ := by
    have hp1 : (72 * (80 / 10000) * (321 / 1000) : ℝ) ≤ 72 * s₀ * s₂ := by nlinarith
    have hp2 : (321 / 1000 : ℝ) ^ 3 ≤ (-s₂) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hp2' : 2 * (321 / 1000 : ℝ) ^ 3 ≤ -2 * s₂ ^ 3 := by
      linarith [show (-s₂) ^ 3 = -s₂ ^ 3 by ring]
    dsimp only [T₁]; linarith
  have hT₂_lo : (0 : ℝ) ≤ T₂ := by dsimp only [T₂]; nlinarith
  have hT₂_hi : T₂ ≤ 1 / 1000 := by dsimp only [T₂]; nlinarith
  have hT₁_sq : (19 / 100 : ℝ) ^ 2 / (4 * 216 ^ 2) ≤ T₁ ^ 2 / (4 * 216 ^ 2) := by
    have hsq := pow_le_pow_left₀ (by norm_num) hT₁_lo 2
    linarith
  have hT₂_cb : T₂ ^ 3 / 27 ≤ (1 / 1000 : ℝ) ^ 3 / 27 := by
    have hcb := pow_le_pow_left₀ hT₂_lo hT₂_hi 3
    linarith
  rw [idmDiscriminant_apply, idmDiscriminantOf_apply]
  change (0 : ℝ) < T₁ ^ 2 / (4 * 216 ^ 2) - T₂ ^ 3 / 27
  linarith

/-- Concrete existence of a global, regular rational rogue-wave solution of `IsDefocusingIDM`
at the Fig. 9 parameters `ρ₁ = 0.5, ρ₂ = 0.3, k₀ = 0.4` (`paper.tex:1197`). -/
theorem exists_idmRogueSol_fig9 :
    ∃ sig : ℂ,
      idmQuarticPoly (5 / 10) (3 / 10) (4 / 10) 0 sig = 0 ∧
      0 < sig.im ∧
      0 < idmRogueSigmaR sig ∧
      0 < idmRogueGamma (5 / 10) (3 / 10) sig ∧
      (∀ (n : ℤ) (t : ℝ), 0 < idmRogueF (5 / 10) (3 / 10) sig n t) ∧
      IsDefocusingIDM
        (idmRogueSol1 (5 / 10) (3 / 10) (4 / 10) sig)
        (idmRogueSol2 (5 / 10) (3 / 10) (4 / 10) sig) := by
  obtain ⟨sig, hP4, him⟩ := idm_exists_nonreal_root_of_disc_pos idmDiscriminant_fig9_pos
  have hR : 0 < idmR0 (5 / 10) (3 / 10) := by norm_num [idmR0_apply]
  have hρ : (0 : ℝ) < (5 / 10) ^ 2 + (3 / 10) ^ 2 := by norm_num
  have hc0 : Real.cos (4 / 10) ≠ 0 := by
    have hlt := cos_two_fifths_bounds.1
    linarith
  have hγ : 0 < idmRogueGamma (5 / 10) (3 / 10) sig :=
    idmRogueGamma_pos hR hρ hc0 him.ne' hP4
  have hsr : 0 < idmRogueSigmaR sig := by
    rw [idmRogueSigmaR_apply]; linarith
  exact ⟨sig, hP4, him, hsr, hγ, idmRogueF_pos hγ,
    isDefocusingIDM_idmRogueSol hR hρ hc0 him.ne' hP4⟩

end Papers.arxiv_2606_05123

end
