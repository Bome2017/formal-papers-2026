module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Scheuerle, "Direct Generation of a
   Somos-4 Sequence from an Algebraic Generating Function", arXiv:2609.15754,
   https://arxiv.org/abs/2609.15754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.BinomialTransform
public import Papers.arxiv_2609_15754.SomosOrbit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Two-Step Companion and Nonuniqueness of the Coefficient Sequence

This module formalizes Sections 6 and 9 of Thomas Scheuerle's preprint *"Direct Generation of a
Somos-4 Sequence from an Algebraic Generating Function"* (`arXiv:2609.15754`), proved under
standard Lean axioms.

We introduce the formal coefficient-tail power series `coeffTailSeries G` (`(G(X) - g_0) / X`),
prove that shifting coefficients advances every `s`-shifted Hankel matrix and determinant to
`s + 1`, derive the explicit fifth and sixth Hankel determinants `H_5` and `H_6` of
`selectedStieltjesGF`, identify the ordinary Hankel transform of
`coeffTailSeries (selectedStieltjesGF l m r n t)` with the two-step advanced Somos-4 orbit
`(r, n, H_5, H_6, t)`, and exhibit a rational specialization `(1, 1, 1, 1, 2)` vs `(1, 1, 3, 5, 2)`
sharing all ordinary Hankel determinants while differing as formal power series. We then establish
Stieltjes pair-factor gauge nonuniqueness (`gaugeStieltjesCoeff`), paired-Hankel uniqueness of
both `somosStieltjesCoeff` and `selectedStieltjesGF`, binomial-transform nonuniqueness, scalar and
exponential rescaling determinant factors, and affine moment-functional translations.

## Main declarations

* `Papers.arxiv_2609_15754.coeffTailSeries`,
  `Papers.arxiv_2609_15754.shiftedHankelDet_coeffTailSeries`: formal coefficient-tail series and
  shift of Hankel determinants.
* `Papers.arxiv_2609_15754.selectedStieltjesGF_fifth_and_sixth_hankel`,
  `Papers.arxiv_2609_15754.coeffTailSeries_hankel_eq_shift_two`,
  `Papers.arxiv_2609_15754.coeffTailSeries_same_hankel_ne_selectedStieltjesGF_rat`: explicit
  `H_5`, `H_6`, two-step companion Hankel identity, and rational distinctness witness.
* `Papers.arxiv_2609_15754.gaugeStieltjesCoeff`,
  `Papers.arxiv_2609_15754.shiftedHankelDet_stieltjesFraction_gaugeStieltjesCoeff_zero`,
  `Papers.arxiv_2609_15754.stieltjesFraction_gaugeStieltjesCoeff_ne`: Stieltjes pair-factor
  gauge family preserving ordinary Hankel determinants while varying the generating series.
* `Papers.arxiv_2609_15754.eq_somosStieltjesCoeff_of_paired_hankel`,
  `Papers.arxiv_2609_15754.eq_selectedStieltjesGF_of_paired_hankel`: paired-Hankel uniqueness.
* `Papers.arxiv_2609_15754.posBinomTransform_selectedStieltjesGF_hankel`,
  `Papers.arxiv_2609_15754.rescaled_selectedStieltjesGF_hankel`,
  `Papers.arxiv_2609_15754.affine_shifted_moment_hankel`: binomial transform, scalar/exponential
  rescalings, and affine moment translations on Somos-4 Hankel orbits.

## Source correspondence

* `direct_somos4_algebraic_gf.tex`:
  * Section 6 (`\eqref{eq:parameter-meaning}`--`\eqref{eq:two-step-parameter-shift}`, L537--579):
    `coeffTailSeries`, `eq_C_add_X_mul_coeffTailSeries`, `shiftedHankelDet_coeffTailSeries`,
    `selectedStieltjesGF_fifth_and_sixth_hankel`, `coeffTailSeries_hankel_eq_shift_two`,
    `coeffTailSeries_same_hankel_ne_selectedStieltjesGF_rat`.
  * Section 9 (`\label{sec:nonuniqueness}`, `\eqref{eq:binomial-transform}`, L652--693):
    `gaugeStieltjesCoeff`, `shiftedHankelDet_stieltjesFraction_gaugeStieltjesCoeff_zero`,
    `stieltjesFraction_gaugeStieltjesCoeff_ne`, `gauge_selectedStieltjesGF_same_hankel_ne`,
    `eq_somosStieltjesCoeff_of_paired_hankel`, `eq_selectedStieltjesGF_of_paired_hankel`,
    `posBinomTransform_selectedStieltjesGF_hankel`, `rescaled_selectedStieltjesGF_hankel`,
    `scalar_rescaled_selectedStieltjesGF_somos4`, `affine_shifted_moment_hankel`,
    `affine_selectedStieltjesGF_moment_hankel`, `nonuniqueness_witnesses_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15754

open scoped Polynomial PowerSeries

section TwoStepCompanion

/-- Formal coefficient-tail series `(G(X) - g_0) / X = ∑_{q ≥ 0} g_{q+1} X^q` obtained by removing
the constant term and shifting all higher coefficients one step toward the origin. -/
noncomputable def coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun q ↦ PowerSeries.coeff (q + 1) G

/-- Definitional expansion of `coeffTailSeries`. -/
theorem coeffTailSeries_def {R : Type*} [CommRing R] (G : R⟦X⟧) :
    coeffTailSeries G = PowerSeries.mk fun q ↦ PowerSeries.coeff (q + 1) G := by rfl

/-- The `q`-th coefficient of `coeffTailSeries G` is `PowerSeries.coeff (q + 1) G`. -/
@[simp, grind =]
theorem coeff_coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) (q : ℕ) :
    PowerSeries.coeff q (coeffTailSeries G) = PowerSeries.coeff (q + 1) G := by
  simp [coeffTailSeries_def]

/-- Constant term of `coeffTailSeries G` equals the linear coefficient `PowerSeries.coeff 1 G`. -/
@[simp]
theorem constantCoeff_coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) :
    PowerSeries.constantCoeff (coeffTailSeries G) = PowerSeries.coeff 1 G := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffTailSeries, zero_add]

/-- Decomposition `G = C (coeff 0 G) + X * coeffTailSeries G`. -/
theorem eq_C_add_X_mul_coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) :
    G = PowerSeries.C (PowerSeries.coeff 0 G) + PowerSeries.X * coeffTailSeries G := by
  ext q; cases q <;> simp

/-- Shifted-series relation `G - C (coeff 0 G) = X * coeffTailSeries G`. -/
theorem sub_C_coeff_zero_eq_X_mul_coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) :
    G - PowerSeries.C (PowerSeries.coeff 0 G) = PowerSeries.X * coeffTailSeries G :=
  sub_eq_of_eq_add' (eq_C_add_X_mul_coeffTailSeries G)

/-- Unique characterization of `coeffTailSeries G` as the formal quotient `(G - g_0) / X`. -/
theorem eq_coeffTailSeries_of_X_mul_eq {R : Type*} [CommRing R] {G H : R⟦X⟧}
    (h : G - PowerSeries.C (PowerSeries.coeff 0 G) = PowerSeries.X * H) :
    H = coeffTailSeries G := by
  ext q; simpa using (congrArg (PowerSeries.coeff (q + 1)) h).symm

/-- Shifting coefficients via `coeffTailSeries` advances `shiftedHankelMatrix` by one index. -/
@[simp]
theorem shiftedHankelMatrix_coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) (s q : ℕ) :
    PowerSeries.shiftedHankelMatrix (coeffTailSeries G) s q =
      PowerSeries.shiftedHankelMatrix G (s + 1) q := by
  ext i j
  simp only [PowerSeries.shiftedHankelMatrix_apply, coeff_coeffTailSeries]
  rw [show s + (i : ℕ) + (j : ℕ) + 1 = s + 1 + (i : ℕ) + (j : ℕ) by omega]

/-- Shifting coefficients via `coeffTailSeries` advances `shiftedHankelDet` by one index. -/
@[simp, grind =]
theorem shiftedHankelDet_coeffTailSeries {R : Type*} [CommRing R] (G : R⟦X⟧) (s q : ℕ) :
    PowerSeries.shiftedHankelDet (coeffTailSeries G) s q =
      PowerSeries.shiftedHankelDet G (s + 1) q := by
  rw [PowerSeries.shiftedHankelDet_def, PowerSeries.shiftedHankelDet_def,
    shiftedHankelMatrix_coeffTailSeries]

/-- Parameter meaning and explicit fifth and sixth ordinary Hankel determinants `H_5` and `H_6`
of `selectedStieltjesGF l m r n t` in the nondegenerate S-fraction chart. -/
theorem selectedStieltjesGF_fifth_and_sixth_hankel {F : Type*} [Field F] {l m r n t : F}
    (hc : ∀ k, somosStieltjesCoeff l m r n t k ≠ 0) :
    let G := selectedStieltjesGF l m r n t
    let H := PowerSeries.shiftedHankelDet G 0
    (H 1 = l ∧ H 2 = m ∧ H 3 = r ∧ H 4 = n) ∧
      IsSomos4 t H ∧
      H 5 = (m * n + t * r ^ 2) / l ∧
      H 6 = (r * H 5 + t * n ^ 2) / m ∧
      H 6 = (r * (m * n + t * r ^ 2) + t * l * n ^ 2) / (l * m) := by
  intro G H
  obtain ⟨hl, hm, _, _, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  rcases selectedStieltjesGF_hankel_somos4 hc with
    ⟨⟨_, hH1, hH2, hH3, hH4⟩, _, hrec, hseq, _, _, _⟩
  have hH5 : H 5 = (m * n + t * r ^ 2) / l := (hseq 5).trans (somos4Seq_five l m r n t)
  have hH6_closed : H 6 = (r * (m * n + t * r ^ 2) + t * l * n ^ 2) / (l * m) :=
    (hseq 6).trans (somos4Seq_six hl m r n t)
  have hH6_step : H 6 = (r * H 5 + t * n ^ 2) / m := by rw [hH6_closed, hH5]; field_simp
  exact ⟨⟨hH1, hH2, hH3, hH4⟩, hrec, hH5, hH6_step, hH6_closed⟩

/-- **Two-Step Companion Hankel Transform**: for `G = selectedStieltjesGF l m r n t` in the
nondegenerate S-fraction chart, the ordinary Hankel transform of `coeffTailSeries G` agrees at
every positive order `q ≥ 1` with the two-step advanced orbit `H (q + 2)`, satisfies `IsSomos4 t`,
and coincides at all orders `q ≥ 0` with `somos4Seq r n H_5 H_6 t`. -/
theorem coeffTailSeries_hankel_eq_shift_two {F : Type*} [Field F] {l m r n t : F}
    (hc : ∀ k, somosStieltjesCoeff l m r n t k ≠ 0) :
    let G := selectedStieltjesGF l m r n t
    let H := PowerSeries.shiftedHankelDet G 0
    let Hhat := PowerSeries.shiftedHankelDet (coeffTailSeries G) 0
    let H5 := (m * n + t * r ^ 2) / l
    let H6 := (r * (m * n + t * r ^ 2) + t * l * n ^ 2) / (l * m)
    (∀ q ≥ 1, Hhat q = H (q + 2)) ∧
      IsSomos4 t Hhat ∧
      (Hhat 1 = r ∧ Hhat 2 = n ∧ Hhat 3 = H5 ∧ Hhat 4 = H6) ∧
      ∀ q, Hhat q = somos4Seq r n H5 H6 t q := by
  intro G H Hhat H5 H6
  rcases selectedStieltjesGF_hankel_somos4 hc with
    ⟨⟨_, _, _, hH3, hH4⟩, hH_ne, hrec, _, hKH, _, _⟩
  have h56 := selectedStieltjesGF_fifth_and_sixth_hankel hc
  have hshift : ∀ q ≥ 1, Hhat q = H (q + 2) := fun q hq ↦ by
    dsimp [Hhat]; rw [shiftedHankelDet_coeffTailSeries, zero_add]; exact hKH q hq
  have hcomp : Hhat = companionHankel H := by
    funext q; cases q with
    | zero => simp [Hhat]
    | succ k => rw [companionHankel_succ]; exact hshift (k + 1) (Nat.succ_pos k)
  have hrec_hat : IsSomos4 t Hhat := hcomp ▸ isSomos4_companionHankel hrec
  have h1 : Hhat 1 = r := (hshift 1 le_rfl).trans hH3
  have h2 : Hhat 2 = n := (hshift 2 (by omega)).trans hH4
  have h3 : Hhat 3 = H5 := (hshift 3 (by omega)).trans h56.2.2.1
  have h4 : Hhat 4 = H6 := (hshift 4 (by omega)).trans h56.2.2.2.2
  have hhat_ne : ∀ q ≥ 1, Hhat q ≠ 0 := fun q hq ↦ hshift q hq ▸ hH_ne (q + 2)
  exact ⟨hshift, hrec_hat, ⟨h1, h2, h3, h4⟩,
    eq_somos4Seq_of_isSomos4 (PowerSeries.shiftedHankelDet_zero _ 0) h1 h2 h3 h4 hrec_hat hhat_ne⟩

/-- Strict positivity of `somosStieltjesCoeff l m r η τ k` over `ℚ` whenever `l, m, r, η > 0` and
`τ ≥ 0`, guaranteeing unconditional membership in the nondegenerate S-fraction chart. -/
theorem somosStieltjesCoeff_rat_pos {l m r η τ : ℚ}
    (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) (hη : 0 < η) (hτ : 0 ≤ τ) (k : ℕ) :
    0 < somosStieltjesCoeff l m r η τ k := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | _ | _ | _ | _ | _ | j
  · simpa using hl
  · change 0 < somosStieltjesCoeff l m r η τ 1; rw [somosStieltjesCoeff_one]; positivity
  · change 0 < somosStieltjesCoeff l m r η τ 2; rw [somosStieltjesCoeff_two]; positivity
  · change 0 < somosStieltjesCoeff l m r η τ 3; rw [somosStieltjesCoeff_three]; positivity
  · change 0 < somosStieltjesCoeff l m r η τ 4; rw [somosStieltjesCoeff_four]; positivity
  · change 0 < somosStieltjesCoeff l m r η τ 5; rw [somosStieltjesCoeff_five]
    have hterm1 : 0 ≤ (τ * m * r) / (l * η) := by positivity
    have hterm2 : 0 < m ^ 2 / (l * r) := by positivity
    linarith
  · rcases Nat.even_or_odd j with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show s + s + 6 = 2 * (s + 3) by omega, somosStieltjesCoeff_even (by omega)]
      have hprev1 := ih (2 * (s + 3) - 2) (by omega)
      have hprev2 := ih (2 * (s + 3) - 1) (by omega)
      positivity
    · rw [show 2 * s + 1 + 6 = 2 * (s + 3) + 1 by omega, somosStieltjesCoeff_odd (by omega)]
      have hprev1 := ih (2 * (s + 3) - 2) (by omega)
      have hprev2 := ih (2 * (s + 3) - 1) (by omega)
      have hdiv : 0 ≤ τ / somosStieltjesCoeff l m r η τ (2 * (s + 3) - 1) := by positivity
      linarith

/-- **Hankel-Transform Identity vs Coefficient-Sequence Inequality**: at `(l, m, r, n, t) =
(1, 1, 1, 1, 2)` over `ℚ`, the shifted parameter tuple `(r, n, H_5, H_6, t)` equals
`(1, 1, 3, 5, 2)`, both `somosStieltjesCoeff` sequences are everywhere nonzero, and
`coeffTailSeries (selectedStieltjesGF 1 1 1 1 2)` has the exact same ordinary Hankel transform as
`selectedStieltjesGF 1 1 3 5 2` at all orders `q`, yet their linear coefficients differ (`2 ≠ 3`),
so the two formal power series are distinct. -/
theorem coeffTailSeries_same_hankel_ne_selectedStieltjesGF_rat :
    let G₁ := coeffTailSeries (selectedStieltjesGF (1 : ℚ) 1 1 1 2)
    let G₂ := selectedStieltjesGF (1 : ℚ) 1 3 5 2
    (∀ k, somosStieltjesCoeff (1 : ℚ) 1 1 1 2 k ≠ 0) ∧
      (∀ k, somosStieltjesCoeff (1 : ℚ) 1 3 5 2 k ≠ 0) ∧
      (∀ q, PowerSeries.shiftedHankelDet G₁ 0 q = PowerSeries.shiftedHankelDet G₂ 0 q) ∧
      PowerSeries.coeff 1 G₁ = 2 ∧
      PowerSeries.coeff 1 G₂ = 3 ∧
      G₁ ≠ G₂ := by
  intro G₁ G₂
  have hc₁ : ∀ k, somosStieltjesCoeff (1 : ℚ) 1 1 1 2 k ≠ 0 := fun k ↦
    (somosStieltjesCoeff_rat_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) k).ne'
  have hc₂ : ∀ k, somosStieltjesCoeff (1 : ℚ) 1 3 5 2 k ≠ 0 := fun k ↦
    (somosStieltjesCoeff_rat_pos zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) k).ne'
  have htail := coeffTailSeries_hankel_eq_shift_two hc₁
  have hsel₂ := selectedStieltjesGF_hankel_somos4 hc₂
  have hhankel : ∀ q, PowerSeries.shiftedHankelDet G₁ 0 q =
      PowerSeries.shiftedHankelDet G₂ 0 q := fun q ↦ by
    have hq₁ := htail.2.2.2 q
    have h3 : ((1 : ℚ) * 1 + 2 * 1 ^ 2) / 1 = 3 := by norm_num
    have h5 : ((1 : ℚ) * (1 * 1 + 2 * 1 ^ 2) + 2 * 1 * 1 ^ 2) / (1 * 1) = 5 := by norm_num
    rw [h3, h5] at hq₁
    exact hq₁.trans (hsel₂.2.2.2.1 q).symm
  have hcoeff₁ : PowerSeries.coeff 1 G₁ = 2 := by
    dsimp [G₁]
    rw [coeff_coeffTailSeries, selectedStieltjesGF_def, PowerSeries.coeff_two_stieltjesFraction,
      somosStieltjesCoeff_zero, somosStieltjesCoeff_one, somosStieltjesCoeff_two]
    norm_num
  have hcoeff₂ : PowerSeries.coeff 1 G₂ = 3 := hsel₂.2.2.2.2.2.2
  have hne : G₁ ≠ G₂ := fun heq ↦ by
    have hc := congrArg (PowerSeries.coeff 1) heq
    rw [hcoeff₁, hcoeff₂] at hc; norm_num at hc
  exact ⟨hc₁, hc₂, hhankel, hcoeff₁, hcoeff₂, hne⟩

end TwoStepCompanion

section StieltjesGaugeNonuniqueness

variable {F : Type*} [Field F]

/-- Stieltjes pair-factor gauge transformation rescaling `(c_{2j-1}, c_{2j})` to
`(u_j c_{2j-1}, u_j⁻¹ c_{2j})` for `j ≥ 1` while keeping `c_0` fixed. -/
def gaugeStieltjesCoeff (u c : ℕ → F) : ℕ → F
  | 0 => c 0
  | m + 1 =>
    if m % 2 = 0 then u (m / 2 + 1) * c (m + 1)
    else (u (m / 2 + 1))⁻¹ * c (m + 1)

/-- Definitional expansion of `gaugeStieltjesCoeff`. -/
theorem gaugeStieltjesCoeff_def (u c : ℕ → F) (k : ℕ) :
    gaugeStieltjesCoeff u c k =
      match k with
      | 0 => c 0
      | m + 1 =>
        if m % 2 = 0 then u (m / 2 + 1) * c (m + 1)
        else (u (m / 2 + 1))⁻¹ * c (m + 1) := by rfl

/-- Head coefficient `gaugeStieltjesCoeff u c 0 = c 0`. -/
@[simp, grind =]
theorem gaugeStieltjesCoeff_zero (u c : ℕ → F) : gaugeStieltjesCoeff u c 0 = c 0 := by
  rw [gaugeStieltjesCoeff]

/-- Odd-index gauge formula `gaugeStieltjesCoeff u c (2 * j + 1) = u (j + 1) * c (2 * j + 1)`. -/
@[simp, grind =]
theorem gaugeStieltjesCoeff_two_mul_add_one (u c : ℕ → F) (j : ℕ) :
    gaugeStieltjesCoeff u c (2 * j + 1) = u (j + 1) * c (2 * j + 1) := by
  rw [gaugeStieltjesCoeff_def]
  simp [show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega]

/-- Even-index gauge formula
`gaugeStieltjesCoeff u c (2 * j + 2) = (u (j + 1))⁻¹ * c (2 * j + 2)`. -/
@[simp, grind =]
theorem gaugeStieltjesCoeff_two_mul_add_two (u c : ℕ → F) (j : ℕ) :
    gaugeStieltjesCoeff u c (2 * j + 2) = (u (j + 1))⁻¹ * c (2 * j + 2) := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, gaugeStieltjesCoeff_def]
  simp [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]

/-- One-based odd-index gauge formula `gaugeStieltjesCoeff u c (2 * j - 1) = u j * c (2 * j - 1)`
for `j ≥ 1`. -/
@[simp]
theorem gaugeStieltjesCoeff_two_mul_sub_one (u c : ℕ → F) {j : ℕ} (hj : 1 ≤ j) :
    gaugeStieltjesCoeff u c (2 * j - 1) = u j * c (2 * j - 1) := by
  rcases Nat.exists_eq_add_of_le hj with ⟨m, rfl⟩
  rw [show 2 * (1 + m) - 1 = 2 * m + 1 by omega, gaugeStieltjesCoeff_two_mul_add_one,
    show m + 1 = 1 + m by omega]

/-- One-based even-index gauge formula `gaugeStieltjesCoeff u c (2 * j) = (u j)⁻¹ * c (2 * j)`
for `j ≥ 1`. -/
@[simp]
theorem gaugeStieltjesCoeff_two_mul (u c : ℕ → F) {j : ℕ} (hj : 1 ≤ j) :
    gaugeStieltjesCoeff u c (2 * j) = (u j)⁻¹ * c (2 * j) := by
  rcases Nat.exists_eq_add_of_le hj with ⟨m, rfl⟩
  rw [show 2 * (1 + m) = 2 * m + 2 by omega, gaugeStieltjesCoeff_two_mul_add_two,
    show m + 1 = 1 + m by omega]

/-- Pairwise product invariance `(c'_{2j-1})(c'_{2j}) = c_{2j-1} c_{2j}` whenever `u j ≠ 0`. -/
theorem gaugeStieltjesCoeff_odd_mul_even (u c : ℕ → F) {j : ℕ} (hu : u j ≠ 0) :
    gaugeStieltjesCoeff u c (2 * j - 1) * gaugeStieltjesCoeff u c (2 * j) =
      c (2 * j - 1) * c (2 * j) := by
  cases j with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
      gaugeStieltjesCoeff_two_mul_add_one, gaugeStieltjesCoeff_two_mul_add_two]
    calc
      (u (m + 1) * c (2 * m + 1)) * ((u (m + 1))⁻¹ * c (2 * m + 2))
        = (u (m + 1) * (u (m + 1))⁻¹) * (c (2 * m + 1) * c (2 * m + 2)) := by ring
      _ = c (2 * m + 1) * c (2 * m + 2) := by rw [mul_inv_cancel₀ hu, one_mul]

/-- Every nonvanishing Stieltjes gauge transformation `gaugeStieltjesCoeff u c` (`u j ≠ 0` for
`j ≥ 1`) preserves all ordinary Hankel determinants of `PowerSeries.stieltjesFraction`. -/
theorem shiftedHankelDet_stieltjesFraction_gaugeStieltjesCoeff_zero {u c : ℕ → F}
    (hu : ∀ j ≥ 1, u j ≠ 0) (n : ℕ) :
    PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction (gaugeStieltjesCoeff u c)) 0 n =
      PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c) 0 n := by
  rw [PowerSeries.shiftedHankelDet_stieltjesFraction_zero,
    PowerSeries.shiftedHankelDet_stieltjesFraction_zero, gaugeStieltjesCoeff_zero]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [gaugeStieltjesCoeff_odd_mul_even u c (hu j (Finset.mem_Ico.mp hj).1)]

/-- Varying the first gauge factor (`u 1 ≠ 1`) yields a genuinely distinct Stieltjes power series
whenever `c 0 ≠ 0` and `c 1 ≠ 0`. -/
theorem stieltjesFraction_gaugeStieltjesCoeff_ne {u c : ℕ → F}
    (hc0 : c 0 ≠ 0) (hc1 : c 1 ≠ 0) (hu1 : u 1 ≠ 1) :
    PowerSeries.stieltjesFraction (gaugeStieltjesCoeff u c) ≠
      PowerSeries.stieltjesFraction c := by
  intro heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  rw [PowerSeries.coeff_one_stieltjesFraction, PowerSeries.coeff_one_stieltjesFraction,
    gaugeStieltjesCoeff_zero, show (1 : ℕ) = 2 * 0 + 1 by rfl,
    gaugeStieltjesCoeff_two_mul_add_one] at h1
  have hsub : (u 1 - 1) * (c 0 * c 1) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hsub).elim (fun hu0 ↦ hu1 (sub_eq_zero.mp hu0)) (mul_ne_zero hc0 hc1)

/-- **Gauge Nonuniqueness on a Somos-4 Orbit**: for any nonvanishing gauge sequence `u` (`u j ≠ 0`
for `j ≥ 1`) with `u 1 ≠ 1`, `stieltjesFraction (gaugeStieltjesCoeff u (somosStieltjesCoeff ...))`
realizes the exact same Somos-4 ordinary Hankel sequence `somos4Seq l m r η τ` while differing
from `selectedStieltjesGF l m r η τ` (breaking the companion condition at `n = 1`). -/
theorem gauge_selectedStieltjesGF_same_hankel_ne {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) {u : ℕ → F}
    (hu : ∀ j ≥ 1, u j ≠ 0) (hu1 : u 1 ≠ 1) :
    let Gu := PowerSeries.stieltjesFraction
      (gaugeStieltjesCoeff u (somosStieltjesCoeff l m r η τ))
    (∀ n, PowerSeries.shiftedHankelDet Gu 0 n = somos4Seq l m r η τ n) ∧
      IsSomos4 τ (PowerSeries.shiftedHankelDet Gu 0) ∧
      PowerSeries.shiftedHankelDet Gu 1 1 = u 1 * r ∧
      Gu ≠ selectedStieltjesGF l m r η τ := by
  intro Gu
  obtain ⟨hl, _, _, _, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hsel := selectedStieltjesGF_hankel_somos4 hc
  have hhankel : ∀ n, PowerSeries.shiftedHankelDet Gu 0 n =
      PowerSeries.shiftedHankelDet (selectedStieltjesGF l m r η τ) 0 n := fun n ↦ by
    dsimp [Gu]; rw [selectedStieltjesGF_def]
    exact shiftedHankelDet_stieltjesFraction_gaugeStieltjesCoeff_zero hu n
  have hseq : ∀ n, PowerSeries.shiftedHankelDet Gu 0 n = somos4Seq l m r η τ n := fun n ↦
    (hhankel n).trans (hsel.2.2.2.1 n)
  have hrec : IsSomos4 τ (PowerSeries.shiftedHankelDet Gu 0) :=
    (funext hhankel).symm ▸ hsel.2.2.1
  have hK1 : PowerSeries.shiftedHankelDet Gu 1 1 = u 1 * r := by
    dsimp [Gu]
    rw [PowerSeries.shiftedHankelDet_one, PowerSeries.coeff_one_stieltjesFraction,
      gaugeStieltjesCoeff_zero, show (1 : ℕ) = 2 * 0 + 1 by rfl,
      gaugeStieltjesCoeff_two_mul_add_one, somosStieltjesCoeff_zero, somosStieltjesCoeff_one]
    field_simp
  have hne : Gu ≠ selectedStieltjesGF l m r η τ := by
    dsimp [Gu]; rw [selectedStieltjesGF_def]
    exact stieltjesFraction_gaugeStieltjesCoeff_ne (hc 0) (hc 1) hu1
  exact ⟨hseq, hrec, hK1, hne⟩

end StieltjesGaugeNonuniqueness

section PairedHankelUniqueness

variable {F : Type*} [Field F]

/-- **Uniqueness of Stieltjes Coefficients under Paired-Hankel Prescription**: any Stieltjes
coefficient sequence `c'` whose continued fraction realizes a nonvanishing Somos-4 sequence `H_n`
at shift `0` and its two-step advance `H_{n+2}` (`n ≥ 1`) at shift `1` coincides term-by-term
with `somosStieltjesCoeff l m r η τ`. -/
theorem eq_somosStieltjesCoeff_of_paired_hankel {l m r η τ : F}
    (hne : ∀ n ≥ 1, somos4Seq l m r η τ n ≠ 0) {c' : ℕ → F}
    (h0 : ∀ n ≥ 1, PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c') 0 n =
      somos4Seq l m r η τ n)
    (h1 : ∀ n ≥ 1, PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c') 1 n =
      somos4Seq l m r η τ (n + 2)) (k : ℕ) :
    c' k = somosStieltjesCoeff l m r η τ k := by
  let H := somos4Seq l m r η τ
  have hH0 : H 0 = 1 := somos4Seq_zero l m r η τ
  have hHK : ∀ n ≥ 1, H n * companionHankel H n ≠ 0 := fun n hn ↦ by
    rw [companionHankel_eq_of_one_le H hn]
    exact mul_ne_zero (hne n hn) (hne (n + 2) (by omega))
  have hH_all : ∀ n, PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c') 0 n = H n :=
    fun n ↦ by cases n with | zero => simp [H] | succ m => exact h0 (m + 1) (Nat.succ_pos m)
  have hK_all : ∀ n, PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c') 1 n =
      companionHankel H n := fun n ↦ by
    cases n with
    | zero => simp
    | succ m => rw [companionHankel_succ]; exact h1 (m + 1) (Nat.succ_pos m)
  rw [PowerSeries.eq_pairedStieltjesCoeff_of_shiftedHankelDet_eq hH0 (companionHankel_zero H)
    hHK hH_all hK_all k]
  exact pairedStieltjesCoeff_eq_somosStieltjesCoeff hH0 (somos4Seq_one l m r η τ)
    (somos4Seq_two l m r η τ) (somos4Seq_three l m r η τ) (somos4Seq_four l m r η τ)
    (isSomos4_somos4Seq hne) hne k

/-- **Uniqueness of the Generating Series under Paired-Hankel Prescription**: in the nondegenerate
S-fraction chart, `selectedStieltjesGF l m r η τ` is the unique formal power series in `F⟦X⟧`
whose ordinary Hankel determinants match `(H_n)` and whose once-shifted Hankel determinants match
the two-step companion `(H_{n+2})_{n ≥ 1}`. -/
theorem eq_selectedStieltjesGF_of_paired_hankel {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) {G' : F⟦X⟧}
    (h0 : ∀ n, PowerSeries.shiftedHankelDet G' 0 n =
      PowerSeries.shiftedHankelDet (selectedStieltjesGF l m r η τ) 0 n)
    (h1 : ∀ n ≥ 1, PowerSeries.shiftedHankelDet G' 1 n =
      PowerSeries.shiftedHankelDet (selectedStieltjesGF l m r η τ) 0 (n + 2)) :
    G' = selectedStieltjesGF l m r η τ := by
  rcases selectedStieltjesGF_hankel_somos4 hc with ⟨_, hH_ne, _, _, hKH, _, _⟩
  exact PowerSeries.eq_of_shiftedHankelDet_eq (fun n _ ↦ h0 n)
    (fun n hn ↦ (h1 n hn).trans (hKH n hn).symm)
    (fun n _ ↦ (h0 n).symm ▸ hH_ne n) (fun n hn ↦ (h1 n hn).symm ▸ hH_ne (n + 2))

/-- Equivalent paired-Hankel uniqueness characterization directly against `somos4Seq l m r η τ` at
positive determinant orders `n ≥ 1`. -/
theorem eq_selectedStieltjesGF_of_somos4Seq_paired_hankel {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) {G' : F⟦X⟧}
    (h0 : ∀ n ≥ 1, PowerSeries.shiftedHankelDet G' 0 n = somos4Seq l m r η τ n)
    (h1 : ∀ n ≥ 1, PowerSeries.shiftedHankelDet G' 1 n = somos4Seq l m r η τ (n + 2)) :
    G' = selectedStieltjesGF l m r η τ := by
  have hsel := selectedStieltjesGF_hankel_somos4 hc
  refine eq_selectedStieltjesGF_of_paired_hankel hc (fun n ↦ ?_) (fun n hn ↦ ?_)
  · cases n with
    | zero => simp
    | succ m => exact (h0 (m + 1) (Nat.succ_pos m)).trans (hsel.2.2.2.1 (m + 1)).symm
  · exact (h1 n hn).trans (hsel.2.2.2.1 (n + 2)).symm

end PairedHankelUniqueness

section BinomialRescalingAndAffineNonuniqueness

/-- **Binomial-Transform Nonuniqueness**: in the nondegenerate S-fraction chart over any field `F`,
the positive binomial transform `G' = PowerSeries.posBinomTransform (selectedStieltjesGF ...)`
satisfies the Euler substitution identity `(1 - X) G'(X) = G(X / (1 - X))` and preserves the full
Somos-4 ordinary Hankel sequence `somos4Seq l m r η τ`, yet has linear coefficient `l + r ≠ r`
and is therefore strictly distinct from `selectedStieltjesGF l m r η τ`. -/
theorem posBinomTransform_selectedStieltjesGF_hankel {F : Type*} [Field F] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    let G := selectedStieltjesGF l m r η τ
    let G' := PowerSeries.posBinomTransform G
    ((1 - PowerSeries.X) * G' =
        G.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) ∧
      (G' = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
        G.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) ∧
      (∀ n, PowerSeries.shiftedHankelDet G' 0 n = somos4Seq l m r η τ n) ∧
      IsSomos4 τ (PowerSeries.shiftedHankelDet G' 0) ∧
      PowerSeries.coeff 1 G' = l + r ∧
      G' ≠ G := by
  intro G G'
  obtain ⟨hl, _, _, _, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  rcases selectedStieltjesGF_hankel_somos4 hc with ⟨_, _, hrec, hseq, _, hg0, hg1⟩
  have heuler : (1 - PowerSeries.X) * G' =
      G.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) :=
    PowerSeries.one_sub_X_mul_posBinomTransform G
  have hinv_euler : G' = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
      G.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) := by
    have h1X : (1 - PowerSeries.X : F⟦X⟧) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 = 1 :=
      PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp)
    calc
      G' = (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * (1 - PowerSeries.X)) * G' := by
            rw [mul_comm (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) (1 - PowerSeries.X),
              h1X, one_mul]
      _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * ((1 - PowerSeries.X) * G') := by ring
      _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
            G.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) := by rw [heuler]
  have hhankel : ∀ n, PowerSeries.shiftedHankelDet G' 0 n = somos4Seq l m r η τ n := fun n ↦ by
    dsimp [G']; rw [PowerSeries.shiftedHankelDet_posBinomTransform_zero]; exact hseq n
  have hrec' : IsSomos4 τ (PowerSeries.shiftedHankelDet G' 0) :=
    (funext fun n ↦ PowerSeries.shiftedHankelDet_posBinomTransform_zero G n).symm ▸ hrec
  have hcoeff1 : PowerSeries.coeff 1 G' = l + r := by
    dsimp [G', G]
    rw [PowerSeries.coeff_posBinomTransform, show Finset.range (1 + 1) = {0, 1} by rfl,
      Finset.sum_pair zero_ne_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      one_mul, one_mul, hg0, hg1]
  have hne : G' ≠ G := fun hEq ↦ by
    have hc1 := congrArg (PowerSeries.coeff 1) hEq
    rw [hcoeff1, hg1] at hc1
    exact hl (by linear_combination hc1)
  exact ⟨heuler, hinv_euler, hhankel, hrec', hcoeff1, hne⟩

/-- **Scalar and Exponential Rescaling Normalization Factors**: rescaling `G = selectedStieltjesGF
l m r η τ` to `C a * rescale b G` multiplies the `q`-th coefficient by `a b^q`, the ordinary
Hankel determinants by `a^n b^{n(n-1)}`, and the once-shifted Hankel determinants by `a^n b^{n^2}`,
transforming `IsSomos4 τ` into `H'_{n+4} H'_n = b^6 H'_{n+3} H'_{n+1} + b^8 τ (H'_{n+2})^2`. -/
theorem rescaled_selectedStieltjesGF_hankel {F : Type*} [Field F] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) (a b : F) :
    let G := selectedStieltjesGF l m r η τ
    let G' := PowerSeries.C a * PowerSeries.rescale b G
    let H' := PowerSeries.shiftedHankelDet G' 0
    (∀ q, PowerSeries.coeff q G' = a * b ^ q * PowerSeries.coeff q G) ∧
      (∀ n, H' n = a ^ n * b ^ (n * (n - 1)) * somos4Seq l m r η τ n) ∧
      (∀ n ≥ 1, PowerSeries.shiftedHankelDet G' 1 n =
        a ^ n * b ^ (n ^ 2) * somos4Seq l m r η τ (n + 2)) ∧
      (∀ n ≥ 1, H' (n + 4) * H' n =
        b ^ 6 * (H' (n + 3) * H' (n + 1)) + b ^ 8 * τ * H' (n + 2) ^ 2) := by
  intro G G' H'
  rcases selectedStieltjesGF_hankel_somos4 hc with ⟨_, _, hrec, hseq, hKH, _, _⟩
  have hcoeff : ∀ q, PowerSeries.coeff q G' = a * b ^ q * PowerSeries.coeff q G := fun q ↦ by
    dsimp [G']; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, mul_assoc]
  have h0 : ∀ n, H' n = a ^ n * b ^ (n * (n - 1)) * PowerSeries.shiftedHankelDet G 0 n := fun n ↦
    PowerSeries.shiftedHankelDet_C_mul_rescale_zero a b G n
  have h0_seq : ∀ n, H' n = a ^ n * b ^ (n * (n - 1)) * somos4Seq l m r η τ n := fun n ↦ by
    rw [h0 n, hseq n]
  have h1_seq : ∀ n ≥ 1, PowerSeries.shiftedHankelDet G' 1 n =
      a ^ n * b ^ (n ^ 2) * somos4Seq l m r η τ (n + 2) := fun n hn ↦ by
    dsimp [G']; rw [PowerSeries.shiftedHankelDet_C_mul_rescale_one, ← sq, hKH n hn, hseq (n + 2)]
  have hbilin : ∀ n ≥ 1, H' (n + 4) * H' n =
      b ^ 6 * (H' (n + 3) * H' (n + 1)) + b ^ 8 * τ * H' (n + 2) ^ 2 := fun n hn ↦ by
    rw [h0 (n + 4), h0 n, h0 (n + 3), h0 (n + 1), h0 (n + 2)]
    have hstep := (isSomos4_iff.mp hrec) n hn
    rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
    dsimp [G]
    rw [show (1 + k + 4) * (1 + k + 3) = k ^ 2 + k * 9 + 20 by ring,
      show (1 + k) * (1 + k - 1) = k ^ 2 + k by rw [show 1 + k - 1 = k by omega]; ring,
      show (1 + k + 3) * (1 + k + 2) = k ^ 2 + k * 7 + 12 by ring,
      show (1 + k + 1) * (1 + k) = k ^ 2 + k * 3 + 2 by ring,
      show (1 + k + 2) * (1 + k + 1) = k ^ 2 + k * 5 + 6 by ring]
    simp only [pow_add, pow_mul]
    linear_combination a ^ 6 * (a ^ k) ^ 2 * (b ^ (k ^ 2)) ^ 2 * (b ^ k) ^ 10 * b ^ 20 * hstep
  exact ⟨hcoeff, h0_seq, h1_seq, hbilin⟩

/-- Pure scalar rescaling `PowerSeries.C a * selectedStieltjesGF l m r η τ` multiplies `H_n` by
`a^n` and preserves the exact `IsSomos4 τ` recurrence. -/
theorem scalar_rescaled_selectedStieltjesGF_somos4 {F : Type*} [Field F] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) (a : F) :
    let G := selectedStieltjesGF l m r η τ
    (∀ n, PowerSeries.shiftedHankelDet (PowerSeries.C a * G) 0 n =
      a ^ n * somos4Seq l m r η τ n) ∧
      IsSomos4 τ (PowerSeries.shiftedHankelDet (PowerSeries.C a * G) 0) := by
  intro G
  have hres := rescaled_selectedStieltjesGF_hankel hc a 1
  have h1 : PowerSeries.rescale (1 : F) G = G := by ext q; simp
  exact ⟨fun n ↦ by simpa [h1] using hres.2.1 n,
    isSomos4_iff.mpr fun n hn ↦ by simpa [h1] using hres.2.2.2 n hn⟩

/-- Affine variable translation `P(X) ↦ P(X + x₀)` on any `s`-shifted formal moment functional
preserves all Hankel determinants `(hankelMatrix L n).det = shiftedHankelDet G s n`. -/
theorem affine_shifted_moment_hankel {R : Type*} [CommRing R] (G : R⟦X⟧) (s : ℕ) (x₀ : R)
    (n : ℕ) :
    (PaperLib.Polynomial.hankelMatrix
      ((PowerSeries.shiftedMomentFunctional G s).comp
        (Polynomial.aeval (Polynomial.X + Polynomial.C x₀ : R[X])).toLinearMap) n).det =
      PowerSeries.shiftedHankelDet G s n := by
  rw [Polynomial.det_hankelMatrix_comp_aeval_X_add_C,
    PowerSeries.det_hankelMatrix_shiftedMomentFunctional]

/-- Specializing affine moment translation to `G = selectedStieltjesGF l m r η τ`: for any nonzero
shift `x₀ ≠ 0`, composing `shiftedMomentFunctional G 0` with `X ↦ X + x₀` yields a distinct linear
moment functional on `F[X]` (sending `X` to `r + x₀ l ≠ r`) whose Hankel determinants still equal
`somos4Seq l m r η τ n` for every `n`. -/
theorem affine_selectedStieltjesGF_moment_hankel {F : Type*} [Field F] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) {x₀ : F} (hx₀ : x₀ ≠ 0) :
    let G := selectedStieltjesGF l m r η τ
    let L := PowerSeries.shiftedMomentFunctional G 0
    let Lx := L.comp (Polynomial.aeval (Polynomial.X + Polynomial.C x₀ : F[X])).toLinearMap
    (∀ n, (PaperLib.Polynomial.hankelMatrix Lx n).det = somos4Seq l m r η τ n) ∧
      Lx Polynomial.X = r + x₀ * l ∧
      Lx ≠ L := by
  intro G L Lx
  obtain ⟨hl, _, _, _, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  rcases selectedStieltjesGF_hankel_somos4 hc with ⟨_, _, _, hseq, _, hg0, hg1⟩
  have hdet : ∀ n, (PaperLib.Polynomial.hankelMatrix Lx n).det =
      somos4Seq l m r η τ n := fun n ↦ by
    dsimp [Lx, L]; rw [affine_shifted_moment_hankel, hseq n]
  have hLX : L Polynomial.X = r := by
    dsimp [L, G]
    have hpow := PowerSeries.shiftedMomentFunctional_X_pow (selectedStieltjesGF l m r η τ) 0 1
    rwa [pow_one, zero_add, hg1] at hpow
  have hLxX : Lx Polynomial.X = r + x₀ * l := by
    change L ((Polynomial.aeval (Polynomial.X + Polynomial.C x₀ : F[X])) Polynomial.X) =
      r + x₀ * l
    rw [Polynomial.aeval_X, map_add, hLX]; dsimp [L, G]
    rw [PowerSeries.shiftedMomentFunctional_C, hg0]
  have hne : Lx ≠ L := fun hEq ↦ by
    have hval := congrArg (fun f : F[X] →ₗ[F] F ↦ f Polynomial.X) hEq
    rw [hLxX, hLX] at hval
    exact mul_ne_zero hx₀ hl (by linear_combination hval)
  exact ⟨hdet, hLxX, hne⟩

/-- Unconditional rational witness at `(l, m, r, η, τ) = (1, 1, 1, 1, 2)` exhibiting all three
nonuniqueness mechanisms simultaneously on a genuine Somos-4 orbit over `ℚ`:
Stieltjes gauge variation (`u = 2`), positive binomial transform, and affine shift (`x₀ = 1`). -/
theorem nonuniqueness_witnesses_rat :
    let G := selectedStieltjesGF (1 : ℚ) 1 1 1 2
    let Gu := PowerSeries.stieltjesFraction
      (gaugeStieltjesCoeff (fun _ : ℕ ↦ (2 : ℚ)) (somosStieltjesCoeff (1 : ℚ) 1 1 1 2))
    let Gb := PowerSeries.posBinomTransform G
    let L := PowerSeries.shiftedMomentFunctional G 0
    let L₁ := L.comp (Polynomial.aeval (Polynomial.X + Polynomial.C (1 : ℚ) : ℚ[X])).toLinearMap
    (∀ n, PowerSeries.shiftedHankelDet Gu 0 n = somos4Seq (1 : ℚ) 1 1 1 2 n) ∧
      Gu ≠ G ∧
      (∀ n, PowerSeries.shiftedHankelDet Gb 0 n = somos4Seq (1 : ℚ) 1 1 1 2 n) ∧
      Gb ≠ G ∧
      (∀ n, (PaperLib.Polynomial.hankelMatrix L₁ n).det = somos4Seq (1 : ℚ) 1 1 1 2 n) ∧
      L₁ ≠ L := by
  intro G Gu Gb L L₁
  have hc : ∀ k, somosStieltjesCoeff (1 : ℚ) 1 1 1 2 k ≠ 0 := fun k ↦
    (somosStieltjesCoeff_rat_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) k).ne'
  have hgauge := gauge_selectedStieltjesGF_same_hankel_ne hc
    (u := fun _ : ℕ ↦ (2 : ℚ)) (fun _ _ ↦ two_ne_zero) (by norm_num)
  have hbinom := posBinomTransform_selectedStieltjesGF_hankel hc
  have haff := affine_selectedStieltjesGF_moment_hankel hc (x₀ := (1 : ℚ)) one_ne_zero
  exact ⟨hgauge.1, hgauge.2.2.2, hbinom.2.2.1, hbinom.2.2.2.2.2, haff.1, haff.2.2⟩

end BinomialRescalingAndAffineNonuniqueness

end Papers.arxiv_2609_15754
