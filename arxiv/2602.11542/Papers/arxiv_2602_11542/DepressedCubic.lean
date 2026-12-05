module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmine Noory, "Cusp Bifurcation in
   Conceptual Thermohaline Circulation Model", arXiv:2602.11542 (v2),
   https://arxiv.org/abs/2602.11542. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Bifurcation.Cusp
public import Papers.arxiv_2602_11542.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tschirnhaus Reduction, Depressed Cubic Dynamics, and Discriminant Analysis

This module formalizes the Tschirnhaus cubic-depression reduction, trajectory and equilibrium
conjugacy between the unshifted and shifted salinity dynamics, the cubic discriminant and its
fold-curve pleat geometry, and the complete equilibrium and potential-stability classification for
Jasmine Noory, *Cusp Bifurcation in Conceptual Thermohaline Circulation Model*
(`arXiv:2602.11542v2`).

## Main declarations

- **Tschirnhaus transformation discrepancy and repaired uniqueness**:
  - `Papers.arxiv_2602_11542.salinityField_expansion`,
    `Papers.arxiv_2602_11542.salinityField_add_shift_expansion`,
    `Papers.arxiv_2602_11542.salinityField_sub_paperShift_expansion`: polynomial expansions of
    `salinityField` and its translations.
  - `Papers.arxiv_2602_11542.tschirnhausPaperCoord_quad_coeff_ne_zero`,
    `Papers.arxiv_2602_11542.tschirnhausPaperCoord_ne_depressedSalinityField`,
    `Papers.arxiv_2602_11542.tschirnhausPaperCoord_cessi_witness`: exact disproof showing
    that the literal statement $s = \Delta S + \frac{2\theta}{3\lambda}$ ($\Delta S = s -
    \frac{2\theta}{3\lambda}$) leaves quadratic coefficient $4\beta\lambda\theta \neq 0$ and
    differs from `depressedSalinityField` (instantiated on Cessi's parameters).
  - `Papers.arxiv_2602_11542.salinityField_add_shift_quad_coeff_eq_zero_iff`,
    `Papers.arxiv_2602_11542.salinityField_add_shift_eq_depressedSalinityField_iff`,
    `Papers.arxiv_2602_11542.tschirnhausShift_salinityField`,
    `Papers.arxiv_2602_11542.unshiftedSalinity_zero_eq_tschirnhausShift`,
    `Papers.arxiv_2602_11542.tschirnhausCoord_zero_eq_neg_tschirnhausShift`,
    `Papers.arxiv_2602_11542.salinityField_add_tschirnhausShift_eq_depressedSalinityField`:
    uniqueness of the sign-corrected shift $k = \frac{2\theta}{3\lambda}$ via
    `Bifurcation.tschirnhausShift`.
- **Depressed cubic dynamics and trajectory conjugacy**:
  - `Papers.arxiv_2602_11542.depressedSalinityField_eq_scaledDepressedCubic`,
    `Papers.arxiv_2602_11542.depressedSalinityField_eq_mul_cuspNormalForm`,
    `Papers.arxiv_2602_11542.depressedSalinityField_eq_zero_iff_cuspNormalForm_eq_zero`: bridge
    to `Bifurcation.scaledDepressedCubic` and `Bifurcation.cuspNormalForm`.
  - `Papers.arxiv_2602_11542.salinity_hasDerivAt_iff_depressedSalinity`,
    `Papers.arxiv_2602_11542.depressedSalinity_hasDerivAt_iff_salinity`,
    `Papers.arxiv_2602_11542.tschirnhausEquilibriaEquiv`,
    `Papers.arxiv_2602_11542.deriv_salinityField_unshiftedSalinity`,
    `Papers.arxiv_2602_11542.deriv_depressedSalinityField_tschirnhausCoord`,
    `Papers.arxiv_2602_11542.deriv_deriv_salinityField_unshiftedSalinity`: trajectory `HasDerivAt`
    equivalence, equilibrium bijection, and derivative preservation.
- **Cubic discriminant, fold-curve pleat geometry, and equilibrium classifications**:
  - `Papers.arxiv_2602_11542.salinityDiscriminant_eq_scaledCuspDiscriminant`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_eq_cuspDiscriminant`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_eq_cubic_discr`: bridges to `Bifurcation` and
    `Cubic.discr`.
  - `Papers.arxiv_2602_11542.salinityDiscriminant_neg_of_abs_lt_cuspTheta`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_eq_foldFlux_factor`,
    `Papers.arxiv_2602_11542.lowerFoldFlux_lt_upperFoldFlux`,
    `Papers.arxiv_2602_11542.lowerFoldFlux_pos`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_eq_zero_iff_foldFlux`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_pos_iff_mem_Ioo_foldFlux`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_neg_iff_lt_or_gt_foldFlux`: pleat
    characterization in terms of `lowerFoldFlux` and `upperFoldFlux`.
  - `Papers.arxiv_2602_11542.nonempty_salinityDiscriminant_zero_locus`,
    `Papers.arxiv_2602_11542.infinite_pos_salinityDiscriminant_zero_locus`,
    `Papers.arxiv_2602_11542.deriv_P_salinityDiscriminant_lowerFoldFlux_pos`,
    `Papers.arxiv_2602_11542.deriv_P_salinityDiscriminant_upperFoldFlux_neg`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_smooth_and_changes_sign`,
    `Papers.arxiv_2602_11542.salinityDiscriminant_zero_locus_subset_closure_neg_inter_pos`,
    `Papers.arxiv_2602_11542.depressedSalinityField_smooth_and_changes_sign`: smooth sign change
    and transversality of the discriminant and depressed vector field.
  - `Papers.arxiv_2602_11542.existsUnique_depressedSalinityField_eq_zero_of_discriminant_neg`,
    `Papers.arxiv_2602_11542.depressedSalinityField_monostable_of_discriminant_neg`,
    `Papers.arxiv_2602_11542.exists_three_depressedSalinityField_eq_zero_of_discriminant_pos`,
    `Papers.arxiv_2602_11542.depressedSalinityField_fold_of_discriminant_eq_zero`,
    `Papers.arxiv_2602_11542.ncard_depressedSalinityField_eq_zero_eq_one_iff`,
    `Papers.arxiv_2602_11542.ncard_depressedSalinityField_eq_zero_eq_two_iff`,
    `Papers.arxiv_2602_11542.ncard_depressedSalinityField_eq_zero_eq_three_iff`, and their
    unshifted counterparts
    `Papers.arxiv_2602_11542.existsUnique_salinityField_eq_zero_of_discriminant_neg`,
    `Papers.arxiv_2602_11542.salinityField_monostable_of_discriminant_neg`,
    `Papers.arxiv_2602_11542.exists_monostable_salinityField_of_discriminant_neg`,
    `Papers.arxiv_2602_11542.exists_three_salinityField_eq_zero_of_discriminant_pos`,
    `Papers.arxiv_2602_11542.salinityField_fold_of_discriminant_eq_zero`,
    `Papers.arxiv_2602_11542.ncard_salinityField_eq_zero_eq_one_iff`,
    `Papers.arxiv_2602_11542.ncard_salinityField_eq_zero_eq_two_iff`, and
    `Papers.arxiv_2602_11542.ncard_salinityField_eq_zero_eq_three_iff`.

## Source correspondence

- Tschirnhaus transformation and uniqueness: `\label{lemma: tschirnhaus transformation}`
  (`ex_article.tex`, `ex_supplement.tex`).
- Depressed cubic dynamics and coordinate conjugacy: `\label{cor: shifted salinity dynamics}`,
  `\label{eqn: depressed cubic salinity dynamics}` (`ex_article.tex`, `ex_supplement.tex`).
- Cubic discriminant, pleat locus, and equilibrium multiplicity: `\label{eqn: cubic discriminant}`,
  `\label{lemma: discriminant}` (`ex_article.tex`, `ex_supplement.tex`).

## Formalization notes

- In `\label{lemma: tschirnhaus transformation}` (`ex_article.tex` and `ex_supplement.tex`), the
  lemma statement displays $s = \Delta S + \frac{2\theta}{3\lambda}$, whereas the supplementary
  proof substitutes $\Delta S = s + \frac{2\theta}{3\lambda}$ (equivalently
  $s = \Delta S - \frac{2\theta}{3\lambda}$). Substituting $\Delta S = s - \frac{2\theta}{3\lambda}$
  leaves a nonzero quadratic term $4\beta\lambda\theta s^2$ when $\beta\lambda\theta \neq 0$,
  whereas $\Delta S = s + k$ eliminates the $s^2$ term if and only if
  $k = \frac{2\theta}{3\lambda}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11542

open Filter Polynomial Set
open scoped Topology

/-! ### Tschirnhaus transformation discrepancy and repaired uniqueness -/

/-- Exact expanded cubic polynomial form of `salinityField`. -/
lemma salinityField_expansion (β lam θ P S : ℝ) :
    salinityField β lam θ P S =
      -β * lam ^ 2 * S ^ 3 + 2 * β * lam * θ * S ^ 2 - (1 + β * θ ^ 2) * S + P := by
  simp only [salinityField_apply]
  ring

/-- Expansion of the shifted vector field `salinityField β lam θ P (s + k)` in powers of `s`. -/
lemma salinityField_add_shift_expansion (β lam θ P k s : ℝ) :
    salinityField β lam θ P (s + k) =
      -β * lam ^ 2 * s ^ 3 + (-3 * β * lam ^ 2 * k + 2 * β * lam * θ) * s ^ 2 +
        (-3 * β * lam ^ 2 * k ^ 2 + 4 * β * lam * θ * k - (1 + β * θ ^ 2)) * s +
        salinityField β lam θ P k := by
  simp only [salinityField_apply]
  ring

/-- Polynomial expansion of `salinityField β lam θ P (s - 2 * θ / (3 * lam))` corresponding to
solving the literal formula $s = \Delta S + \frac{2\theta}{3\lambda}$ for $\Delta S$, showing
that for $\lambda \neq 0$ the quadratic term $4\beta\lambda\theta s^2$ does not cancel. -/
lemma salinityField_sub_paperShift_expansion {lam : ℝ} (hlam : lam ≠ 0) (β θ P s : ℝ) :
    salinityField β lam θ P (s - 2 * θ / (3 * lam)) =
      -β * lam ^ 2 * s ^ 3 + 4 * β * lam * θ * s ^ 2 - (1 + 5 * β * θ ^ 2) * s +
        (P + 2 * θ / (3 * lam) + 50 * β * θ ^ 3 / (27 * lam)) := by
  simp only [salinityField_apply]
  field_simp
  ring

/-- Under the literal inversion $\Delta S = s - \frac{2\theta}{3\lambda}$ of
`tschirnhausPaperCoord`, the `s ^ 2` polynomial coefficient equals $4\beta\lambda\theta$, which is
nonzero whenever $\beta \neq 0$, $\lambda \neq 0$, and $\theta \neq 0$. -/
theorem tschirnhausPaperCoord_quad_coeff_ne_zero {β lam θ : ℝ} (hβ : β ≠ 0)
    (hlam : lam ≠ 0) (hθ : θ ≠ 0) (P : ℝ) :
    let q : ℝ[X] :=
      C (-β * lam ^ 2) * (X - C (2 * θ / (3 * lam))) ^ 3 +
        C (2 * β * lam * θ) * (X - C (2 * θ / (3 * lam))) ^ 2 +
        C (-(1 + β * θ ^ 2)) * (X - C (2 * θ / (3 * lam))) + C P
    (∀ s : ℝ, q.eval s = salinityField β lam θ P (s - 2 * θ / (3 * lam))) ∧
      q.coeff 2 = 4 * β * lam * θ ∧ q.coeff 2 ≠ 0 := by
  intro q
  have hcoeff : q.coeff 2 = 4 * β * lam * θ := by
    dsimp only [q]
    rw [sub_eq_add_neg, ← C_neg, Bifurcation.coeff_two_cubic_comp_add]
    field_simp
    ring
  refine ⟨fun s ↦ ?_, hcoeff, ?_⟩
  · dsimp only [q]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, salinityField_apply]
    ring
  · rw [hcoeff]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) hlam) hθ

/-- Whenever $\beta > 0$, $\lambda > 0$, and $\theta > 0$, evaluating `salinityField` at
$\Delta S = s - \frac{2\theta}{3\lambda}$ differs from `depressedSalinityField` at `s = 0` (and
hence as functions of $s$). -/
theorem tschirnhausPaperCoord_ne_depressedSalinityField {β lam θ : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ : 0 < θ) (P : ℝ) :
    ∃ s : ℝ, salinityField β lam θ P (s - 2 * θ / (3 * lam)) ≠
      depressedSalinityField β lam θ P s := by
  refine ⟨0, ?_⟩
  rw [salinityField_sub_paperShift_expansion hlam.ne']
  simp only [depressedSalinityField_apply, depressedConstCoeff_apply, depressedLinearCoeff_apply]
  have hdiff :
      (-β * lam ^ 2 * (0 : ℝ) ^ 3 + 4 * β * lam * θ * 0 ^ 2 - (1 + 5 * β * θ ^ 2) * 0 +
          (P + 2 * θ / (3 * lam) + 50 * β * θ ^ 3 / (27 * lam))) -
        (P - 2 * θ / (3 * lam) - 2 * β * θ ^ 3 / (27 * lam) +
          (β * θ ^ 2 / 3 - 1) * 0 - β * lam ^ 2 * 0 ^ 3) =
        4 * θ / (3 * lam) + 52 * β * θ ^ 3 / (27 * lam) := by
    ring
  have hpos : 0 < 4 * θ / (3 * lam) + 52 * β * θ ^ 3 / (27 * lam) := by positivity
  intro heq
  rw [heq, sub_self] at hdiff
  linarith

/-- Concrete Cessi-parameter disproof ($\beta = 31/2000$, $\lambda = 9/2$, $\theta = 20$,
$P = 489/100$) showing that the literal sign in `tschirnhausPaperCoord` leaves quadratic
coefficient $4\beta\lambda\theta \neq 0$ and fails to match `depressedSalinityField`. -/
theorem tschirnhausPaperCoord_cessi_witness :
    let β : ℝ := 31 / 2000
    let lam : ℝ := 9 / 2
    let θ : ℝ := 20
    let P : ℝ := 489 / 100
    4 * β * lam * θ ≠ 0 ∧
      salinityField β lam θ P (0 - 2 * θ / (3 * lam)) ≠ depressedSalinityField β lam θ P 0 ∧
      ∃ s : ℝ, salinityField β lam θ P (s - 2 * θ / (3 * lam)) ≠
        depressedSalinityField β lam θ P s := by
  intro β lam θ P
  have hdiff :
      salinityField β lam θ P (0 - 2 * θ / (3 * lam)) ≠ depressedSalinityField β lam θ P 0 := by
    simp only [salinityField_apply, depressedSalinityField_apply, depressedConstCoeff_apply,
      depressedLinearCoeff_apply, β, lam, θ, P]
    norm_num
  refine ⟨by norm_num [β, lam, θ], hdiff, ⟨0, hdiff⟩⟩

/-- For $\beta \neq 0$ and $\lambda \neq 0$, the `Bifurcation.tschirnhausShift` of the cubic
`salinityField` equals $\frac{2\theta}{3\lambda}$. -/
lemma tschirnhausShift_salinityField {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) (θ : ℝ) :
    Bifurcation.tschirnhausShift (-β * lam ^ 2) (2 * β * lam * θ) = 2 * θ / (3 * lam) := by
  simp only [Bifurcation.tschirnhausShift_apply]
  field_simp

/-- For $\beta \neq 0$ and $\lambda \neq 0$, `unshiftedSalinity lam θ 0` equals the
`Bifurcation.tschirnhausShift` of `salinityField`. -/
lemma unshiftedSalinity_zero_eq_tschirnhausShift {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ : ℝ) :
    unshiftedSalinity lam θ 0 = Bifurcation.tschirnhausShift (-β * lam ^ 2) (2 * β * lam * θ) := by
  rw [unshiftedSalinity_apply, zero_add, tschirnhausShift_salinityField hβ hlam]

/-- For $\beta \neq 0$ and $\lambda \neq 0$, `tschirnhausCoord lam θ 0` equals the negative
`Bifurcation.tschirnhausShift` of `salinityField`. -/
lemma tschirnhausCoord_zero_eq_neg_tschirnhausShift {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ : ℝ) :
    tschirnhausCoord lam θ 0 = -Bifurcation.tschirnhausShift (-β * lam ^ 2) (2 * β * lam * θ) := by
  rw [tschirnhausCoord_apply, zero_sub, tschirnhausShift_salinityField hβ hlam]

/-- **Repaired uniqueness of the Tschirnhaus transformation:** for $\beta \neq 0$ and
$\lambda \neq 0$, a translation $\Delta S = s + k$ eliminates the $s^2$ coefficient of
`salinityField β lam θ P (s + k)` if and only if $k = \frac{2\theta}{3\lambda}$ (equivalently
$s = \mathrm{tschirnhausCoord}\;\lambda\;\theta\;\Delta S$). -/
theorem salinityField_add_shift_quad_coeff_eq_zero_iff {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ P k : ℝ) :
    (C (-β * lam ^ 2) * (X + C k) ^ 3 + C (2 * β * lam * θ) * (X + C k) ^ 2 +
        C (-(1 + β * θ ^ 2)) * (X + C k) + C P : ℝ[X]).coeff 2 = 0 ↔
      k = 2 * θ / (3 * lam) := by
  have ha : -β * lam ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hβ) (pow_ne_zero 2 hlam)
  rw [Bifurcation.coeff_two_cubic_comp_add_eq_zero_iff ha, tschirnhausShift_salinityField hβ hlam]

/-- Function-level uniqueness of the Tschirnhaus translation: for $\beta \neq 0$ and
$\lambda \neq 0$, `salinityField β lam θ P (s + k) = depressedSalinityField β lam θ P s` for all
$s \in \mathbb{R}$ if and only if $k = \frac{2\theta}{3\lambda}$. -/
theorem salinityField_add_shift_eq_depressedSalinityField_iff {β lam : ℝ} (hβ : β ≠ 0)
    (hlam : lam ≠ 0) (θ P k : ℝ) :
    (∀ s : ℝ, salinityField β lam θ P (s + k) = depressedSalinityField β lam θ P s) ↔
      k = 2 * θ / (3 * lam) := by
  constructor
  · intro h
    have h1 := h 1; have hm1 := h (-1); have h0 := h 0
    simp only [salinityField_add_shift_expansion, depressedSalinityField_apply] at h1 hm1 h0
    have hk : 3 * (β * lam ^ 2) * k = 2 * β * lam * θ := by linarith
    rw [eq_div_iff (mul_ne_zero (by norm_num) hlam)]
    exact mul_right_cancel₀ (mul_ne_zero hβ hlam)
      (by rw [show k * (3 * lam) * (β * lam) = 3 * (β * lam ^ 2) * k by ring, hk]; ring)
  · rintro rfl s
    rw [← unshiftedSalinity_apply lam θ s]; exact salinityField_unshiftedSalinity hlam β θ P s

/-- Evaluating `salinityField` at
`s + Bifurcation.tschirnhausShift (-β * lam ^ 2) (2 * β * lam * θ)` recovers
`depressedSalinityField` via `Bifurcation.cubic_add_tschirnhausShift_eq_scaledDepressedCubic`. -/
lemma salinityField_add_tschirnhausShift_eq_depressedSalinityField {β lam : ℝ} (hβ : β ≠ 0)
    (hlam : lam ≠ 0) (θ P s : ℝ) :
    salinityField β lam θ P
        (s + Bifurcation.tschirnhausShift (-β * lam ^ 2) (2 * β * lam * θ)) =
      depressedSalinityField β lam θ P s := by
  have ha : -β * lam ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hβ) (pow_ne_zero 2 hlam)
  set k : ℝ := Bifurcation.tschirnhausShift (-β * lam ^ 2) (2 * β * lam * θ)
  have hexp : salinityField β lam θ P (s + k) = (-β * lam ^ 2) * (s + k) ^ 3 +
      (2 * β * lam * θ) * (s + k) ^ 2 + (-(1 + β * θ ^ 2)) * (s + k) + P := by
    rw [salinityField_expansion]; ring
  rw [hexp, Bifurcation.cubic_add_tschirnhausShift_eq_scaledDepressedCubic ha]
  simp only [Bifurcation.scaledDepressedCubic_apply, depressedSalinityField_apply,
    depressedConstCoeff_apply, depressedLinearCoeff_apply]
  field_simp; ring

/-! ### Depressed cubic dynamics and trajectory conjugacy -/

/-- Exact bridge equating `depressedSalinityField` with `Bifurcation.scaledDepressedCubic`. -/
theorem depressedSalinityField_eq_scaledDepressedCubic (β lam θ P s : ℝ) :
    depressedSalinityField β lam θ P s =
      Bifurcation.scaledDepressedCubic (β * lam ^ 2)
        (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) s := by
  rw [depressedSalinityField_def, Bifurcation.scaledDepressedCubic_apply]

/-- Parameter-division rescaling relating `depressedSalinityField` to
`Bifurcation.cuspNormalForm` for $\beta \neq 0$ and $\lambda \neq 0$. -/
theorem depressedSalinityField_eq_mul_cuspNormalForm {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ P s : ℝ) :
    depressedSalinityField β lam θ P s =
      (β * lam ^ 2) *
        Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
          (depressedLinearCoeff β θ / (β * lam ^ 2)) s := by
  rw [depressedSalinityField_eq_scaledDepressedCubic,
    Bifurcation.scaledDepressedCubic_eq_mul_cuspNormalForm (mul_ne_zero hβ (pow_ne_zero 2 hlam))]

/-- Zero-set equivalence between `depressedSalinityField` and the normalized
`Bifurcation.cuspNormalForm` for $\beta > 0$ and $\lambda \neq 0$. -/
theorem depressedSalinityField_eq_zero_iff_cuspNormalForm_eq_zero {β lam : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (θ P s : ℝ) :
    depressedSalinityField β lam θ P s = 0 ↔
      Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
        (depressedLinearCoeff β θ / (β * lam ^ 2)) s = 0 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [depressedSalinityField_eq_scaledDepressedCubic,
    Bifurcation.scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc]

/-- **Trajectory conjugacy (`ΔS` to `s`):** for $\lambda \neq 0$, a curve $\Delta S$ solves the
unshifted ODE $\Delta S' = \mathrm{salinityField}(\beta, \lambda, \theta, P, \Delta S)$ at `t` if
and only if `t ↦ tschirnhausCoord lam θ (ΔS t)` solves the depressed cubic ODE at `t`. -/
theorem salinity_hasDerivAt_iff_depressedSalinity {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ)
    (ΔS : ℝ → ℝ) (t : ℝ) :
    HasDerivAt ΔS (salinityField β lam θ P (ΔS t)) t ↔
      HasDerivAt (fun τ ↦ tschirnhausCoord lam θ (ΔS τ))
        (depressedSalinityField β lam θ P (tschirnhausCoord lam θ (ΔS t))) t := by
  rw [depressedSalinityField_tschirnhausCoord hlam]
  constructor
  · intro h
    simpa only [tschirnhausCoord_apply] using h.sub_const (2 * θ / (3 * lam))
  · intro h
    have hadd := h.add_const (2 * θ / (3 * lam))
    convert hadd using 1
    ext τ
    simp only [tschirnhausCoord_apply, sub_add_cancel]

/-- **Dual trajectory conjugacy (`s` to `ΔS`):** for $\lambda \neq 0$, a curve `s` solves the
depressed cubic ODE at `t` if and only if `t ↦ unshiftedSalinity lam θ (s t)` solves the
unshifted salinity ODE at `t`. -/
theorem depressedSalinity_hasDerivAt_iff_salinity {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    HasDerivAt s (depressedSalinityField β lam θ P (s t)) t ↔
      HasDerivAt (fun τ ↦ unshiftedSalinity lam θ (s τ))
        (salinityField β lam θ P (unshiftedSalinity lam θ (s t))) t := by
  rw [salinityField_unshiftedSalinity hlam]
  constructor
  · intro h
    simpa only [unshiftedSalinity_apply] using h.add_const (2 * θ / (3 * lam))
  · intro h
    have hsub := h.sub_const (2 * θ / (3 * lam))
    convert hsub using 1
    ext τ
    simp only [unshiftedSalinity_apply, add_sub_cancel_right]

/-- Equilibrium correspondence from `salinityField` to `depressedSalinityField`
($\lambda \neq 0$). -/
lemma salinityField_eq_zero_iff_depressed {lam : ℝ} (hlam : lam ≠ 0) (β θ P S : ℝ) :
    salinityField β lam θ P S = 0 ↔
      depressedSalinityField β lam θ P (tschirnhausCoord lam θ S) = 0 := by
  rw [depressedSalinityField_tschirnhausCoord hlam]

/-- Equilibrium correspondence from `depressedSalinityField` to `salinityField`
($\lambda \neq 0$). -/
lemma depressedSalinityField_eq_zero_iff_salinity {lam : ℝ} (hlam : lam ≠ 0) (β θ P s : ℝ) :
    depressedSalinityField β lam θ P s = 0 ↔
      salinityField β lam θ P (unshiftedSalinity lam θ s) = 0 := by
  rw [salinityField_unshiftedSalinity hlam]

/-- Bundled equilibrium bijection induced by `tschirnhausEquiv` between the equilibria of
`salinityField` and those of `depressedSalinityField` when $\lambda \neq 0$. -/
def tschirnhausEquilibriaEquiv {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0} ≃
      {s : ℝ | depressedSalinityField β lam θ P s = 0} where
  toFun S :=
    ⟨tschirnhausEquiv lam θ S.1, by
      rw [Set.mem_ofPred_eq, tschirnhausEquiv_apply, ← tschirnhausCoord_apply]
      exact (salinityField_eq_zero_iff_depressed hlam β θ P S.1).mp S.2⟩
  invFun s :=
    ⟨(tschirnhausEquiv lam θ).symm s.1, by
      rw [Set.mem_ofPred_eq, tschirnhausEquiv_symm_apply, ← unshiftedSalinity_apply]
      exact (depressedSalinityField_eq_zero_iff_salinity hlam β θ P s.1).mp s.2⟩
  left_inv S := Subtype.ext (by simp)
  right_inv s := Subtype.ext (by simp)

@[simp, grind =]
lemma tschirnhausEquilibriaEquiv_apply {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ)
    (S : {S : ℝ | salinityField β lam θ P S = 0}) :
    (tschirnhausEquilibriaEquiv hlam β θ P S : ℝ) = tschirnhausCoord lam θ S.1 :=
  (tschirnhausEquiv_apply lam θ S.1).trans (tschirnhausCoord_apply lam θ S.1).symm

@[simp, grind =]
lemma tschirnhausEquilibriaEquiv_symm_apply {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ)
    (s : {s : ℝ | depressedSalinityField β lam θ P s = 0}) :
    ((tschirnhausEquilibriaEquiv hlam β θ P).symm s : ℝ) = unshiftedSalinity lam θ s.1 :=
  (tschirnhausEquiv_symm_apply lam θ s.1).trans (unshiftedSalinity_apply lam θ s.1).symm

/-- Image of the unshifted equilibrium set under `tschirnhausEquiv` for $\lambda \neq 0$. -/
lemma salinityField_eq_zero_image_tschirnhausEquiv {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ) :
    tschirnhausEquiv lam θ '' {S : ℝ | salinityField β lam θ P S = 0} =
      {s : ℝ | depressedSalinityField β lam θ P s = 0} := by
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq, coe_tschirnhausEquiv]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact (salinityField_eq_zero_iff_depressed hlam β θ P S).mp hS
  · intro hs
    refine ⟨unshiftedSalinity lam θ s,
      (depressedSalinityField_eq_zero_iff_salinity hlam β θ P s).mp hs,
      tschirnhausCoord_unshiftedSalinity lam θ s⟩

/-- Equality of equilibrium cardinalities between `salinityField` and `depressedSalinityField`
when $\lambda \neq 0$. -/
lemma ncard_salinityField_eq_zero_eq_ncard_depressed {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard =
      {s : ℝ | depressedSalinityField β lam θ P s = 0}.ncard := by
  rw [← salinityField_eq_zero_image_tschirnhausEquiv hlam β θ P,
    Set.ncard_image_of_injective _ (tschirnhausEquiv lam θ).injective]

/-- Preservation of first spatial derivative under `unshiftedSalinity` when $\lambda \neq 0$. -/
theorem deriv_salinityField_unshiftedSalinity {lam : ℝ} (hlam : lam ≠ 0) (β θ P s : ℝ) :
    deriv (salinityField β lam θ P) (unshiftedSalinity lam θ s) =
      deriv (depressedSalinityField β lam θ P) s := by
  rw [deriv_salinityField, deriv_depressedSalinityField, unshiftedSalinity_apply,
    depressedLinearCoeff_apply]
  field_simp
  ring

/-- Preservation of first spatial derivative under `tschirnhausCoord` when $\lambda \neq 0$. -/
theorem deriv_depressedSalinityField_tschirnhausCoord {lam : ℝ} (hlam : lam ≠ 0) (β θ P S : ℝ) :
    deriv (depressedSalinityField β lam θ P) (tschirnhausCoord lam θ S) =
      deriv (salinityField β lam θ P) S := by
  rw [← deriv_salinityField_unshiftedSalinity hlam, unshiftedSalinity_tschirnhausCoord]

/-- Preservation of second spatial derivative under `unshiftedSalinity` when $\lambda \neq 0$. -/
theorem deriv_deriv_salinityField_unshiftedSalinity {lam : ℝ} (hlam : lam ≠ 0) (β θ P s : ℝ) :
    deriv (deriv (salinityField β lam θ P)) (unshiftedSalinity lam θ s) =
      deriv (deriv (depressedSalinityField β lam θ P)) s := by
  rw [deriv_deriv_salinityField, deriv_deriv_depressedSalinityField, unshiftedSalinity_apply]
  field_simp
  ring

/-! ### Cubic discriminant bridges and fold-curve pleat geometry -/

/-- Exact bridge equating `salinityDiscriminant` with `Bifurcation.scaledCuspDiscriminant`. -/
theorem salinityDiscriminant_eq_scaledCuspDiscriminant (β lam θ P : ℝ) :
    salinityDiscriminant β lam θ P =
      Bifurcation.scaledCuspDiscriminant (β * lam ^ 2)
        (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) := by
  rw [salinityDiscriminant_def, Bifurcation.scaledCuspDiscriminant_apply]

/-- Bridge equating `salinityDiscriminant` with `Bifurcation.cuspDiscriminant` on the
normalized coefficients. -/
theorem salinityDiscriminant_eq_cuspDiscriminant (β lam θ P : ℝ) :
    salinityDiscriminant β lam θ P =
      Bifurcation.cuspDiscriminant (depressedConstCoeff β lam θ P / (β * lam ^ 2))
        (depressedLinearCoeff β θ / (β * lam ^ 2)) := by
  rw [salinityDiscriminant_eq_scaledCuspDiscriminant,
    Bifurcation.scaledCuspDiscriminant_eq_cuspDiscriminant]

/-- Bridge equating `salinityDiscriminant` with `Cubic.discr` of the monic depressed cubic
$s^3 - \frac{r(\theta)}{\beta\lambda^2} s - \frac{h(\theta, P)}{\beta\lambda^2}$. -/
theorem salinityDiscriminant_eq_cubic_discr (β lam θ P : ℝ) :
    salinityDiscriminant β lam θ P =
      Cubic.discr ⟨1, 0, -(depressedLinearCoeff β θ / (β * lam ^ 2)),
        -(depressedConstCoeff β lam θ P / (β * lam ^ 2))⟩ := by
  rw [salinityDiscriminant_eq_cuspDiscriminant, Bifurcation.cuspDiscriminant_eq_cubic_discr]

/-- Positivity of `cuspTheta β` for $\beta > 0$. -/
lemma cuspTheta_pos {β : ℝ} (hβ : 0 < β) : 0 < cuspTheta β := by
  rw [cuspTheta_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma sq_lt_three_div_iff_abs_lt_cuspTheta (β θ : ℝ) :
    θ ^ 2 < 3 / β ↔ |θ| < cuspTheta β := by
  rw [cuspTheta_def, ← Real.sqrt_sq_eq_abs θ, Real.sqrt_lt_sqrt_iff (sq_nonneg θ)]

/-- Characterization of `depressedLinearCoeff β θ < 0` via $|\theta| < \theta_{\mathrm{cusp}}$
for $\beta > 0$. -/
lemma depressedLinearCoeff_lt_zero_iff {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    depressedLinearCoeff β θ < 0 ↔ |θ| < cuspTheta β := by
  rw [depressedLinearCoeff_def, ← sq_lt_three_div_iff_abs_lt_cuspTheta]
  constructor <;> intro h
  · rw [lt_div_iff₀ hβ]
    linarith
  · rw [lt_div_iff₀ hβ] at h
    linarith

/-- Characterization of $0 \le r(\theta)$ via $\theta_{\mathrm{cusp}} \le |\theta|$ for
$\beta > 0$. -/
lemma depressedLinearCoeff_nonneg_iff {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    0 ≤ depressedLinearCoeff β θ ↔ cuspTheta β ≤ |θ| := by
  rw [← not_lt, depressedLinearCoeff_lt_zero_iff hβ, not_lt]

/-- Characterization of $0 < r(\theta)$ via $\theta_{\mathrm{cusp}} < |\theta|$ for $\beta > 0$. -/
lemma depressedLinearCoeff_pos_iff {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    0 < depressedLinearCoeff β θ ↔ cuspTheta β < |θ| := by
  rw [depressedLinearCoeff_def, cuspTheta_def, ← Real.sqrt_sq_eq_abs θ,
    Real.sqrt_lt_sqrt_iff (by positivity)]
  constructor <;> intro h
  · rw [div_lt_iff₀ hβ]
    linarith
  · rw [div_lt_iff₀ hβ] at h
    linarith

/-- Characterization of $r(\theta) = 0$ via $|\theta| = \theta_{\mathrm{cusp}}$ for $\beta > 0$. -/
lemma depressedLinearCoeff_eq_zero_iff {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    depressedLinearCoeff β θ = 0 ↔ |θ| = cuspTheta β := by
  rw [depressedLinearCoeff_def, cuspTheta_def, ← Real.sqrt_sq_eq_abs θ,
    Real.sqrt_inj (sq_nonneg θ) (by positivity)]
  constructor <;> intro h
  · rw [eq_div_iff hβ.ne']
    linarith
  · rw [eq_div_iff hβ.ne'] at h
    linarith

/-- Below the cusp temperature contrast ($|\theta| < \theta_{\mathrm{cusp}}$), the depressed
linear coefficient is negative and `salinityDiscriminant β lam θ P < 0` for all $P \in \mathbb{R}$
whenever $\beta > 0$ and $\lambda \neq 0$. -/
theorem salinityDiscriminant_neg_of_abs_lt_cuspTheta {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    {θ : ℝ} (hθ : |θ| < cuspTheta β) (P : ℝ) :
    salinityDiscriminant β lam θ P < 0 := by
  have hr : depressedLinearCoeff β θ < 0 := (depressedLinearCoeff_lt_zero_iff hβ θ).mpr hθ
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  have hrc : (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 < 0 :=
    Odd.pow_neg (by decide) (div_neg_of_neg_of_pos hr hc)
  have hsq : 0 ≤ (depressedConstCoeff β lam θ P / (β * lam ^ 2)) ^ 2 := sq_nonneg _
  rw [salinityDiscriminant_def]
  linarith

/-- Exact fold-curve factorization of `salinityDiscriminant` for $\beta > 0$, $\lambda \neq 0$,
and $0 \le r(\theta)$. -/
theorem salinityDiscriminant_eq_foldFlux_factor {β lam θ : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hr : 0 ≤ depressedLinearCoeff β θ) (P : ℝ) :
    salinityDiscriminant β lam θ P =
      27 / (β * lam ^ 2) ^ 2 * (upperFoldFlux β lam θ - P) * (P - lowerFoldFlux β lam θ) := by
  have h3β : 0 ≤ 3 * β := by positivity
  have hsr : Real.sqrt (depressedLinearCoeff β θ) ^ 2 = depressedLinearCoeff β θ := Real.sq_sqrt hr
  have hs3β : Real.sqrt (3 * β) ^ 2 = 3 * β := Real.sq_sqrt h3β
  have hs3β_ne : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [salinityDiscriminant_apply, upperFoldFlux_apply, lowerFoldFlux_apply,
    depressedConstCoeff_apply]
  have hsq_pow :
      (Real.sqrt (depressedLinearCoeff β θ) ^ 3) ^ 2 = depressedLinearCoeff β θ ^ 3 := by
    calc
      (Real.sqrt (depressedLinearCoeff β θ) ^ 3) ^ 2 =
          (Real.sqrt (depressedLinearCoeff β θ) ^ 2) ^ 3 := by ring
      _ = depressedLinearCoeff β θ ^ 3 := by rw [hsr]
  have hw2 :
      (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) ^ 2 =
        4 * depressedLinearCoeff β θ ^ 3 / (27 * β * lam ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsq_pow, hs3β]
    field_simp
    ring
  have hprod :
      (2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) +
          2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) - P) *
        (P - (2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) -
          2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)))) =
        (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) ^ 2 -
          (P - 2 * θ / (3 * lam) - 2 * β * θ ^ 3 / (27 * lam)) ^ 2 := by
    ring
  rw [mul_assoc (27 / (β * lam ^ 2) ^ 2), hprod, hw2]
  field_simp

/-- Ordering $P_-(\theta) \le P_+(\theta)$ of the fold curves for $\beta > 0$ and $\lambda > 0$. -/
lemma lowerFoldFlux_le_upperFoldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    lowerFoldFlux β lam θ ≤ upperFoldFlux β lam θ := by
  have hnn : 0 ≤ 2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by
    positivity
  rw [lowerFoldFlux_def, upperFoldFlux_def]
  linarith

/-- Strict separation $P_-(\theta) < P_+(\theta)$ of the fold curves above the cusp threshold
$\theta_{\mathrm{cusp}} < \theta$ when $\beta > 0$ and $\lambda > 0$. -/
theorem lowerFoldFlux_lt_upperFoldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hθ : cuspTheta β < θ) :
    lowerFoldFlux β lam θ < upperFoldFlux β lam θ := by
  have hθ_pos : 0 < θ := (cuspTheta_pos hβ).trans hθ
  have hr : 0 < depressedLinearCoeff β θ := by
    rw [depressedLinearCoeff_pos_iff hβ, abs_of_pos hθ_pos]
    exact hθ
  have hpos :
      0 < 2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by
    have hs : 0 < Real.sqrt (depressedLinearCoeff β θ) := Real.sqrt_pos.mpr hr
    have hs3 : 0 < Real.sqrt (3 * β) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [lowerFoldFlux_def, upperFoldFlux_def]
  linarith

/-- Positivity of the lower fold curve $0 < P_-(\theta)$ for all $\theta_{\mathrm{cusp}} \le \theta$
when $\beta > 0$ and $\lambda > 0$. -/
theorem lowerFoldFlux_pos {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hθ : cuspTheta β ≤ θ) :
    0 < lowerFoldFlux β lam θ := by
  have hθ_pos : 0 < θ := (cuspTheta_pos hβ).trans_le hθ
  have hr_nn : 0 ≤ depressedLinearCoeff β θ := by
    rw [depressedLinearCoeff_nonneg_iff hβ, abs_of_pos hθ_pos]
    exact hθ
  have hr_lt : depressedLinearCoeff β θ < β * θ ^ 2 / 3 := by
    rw [depressedLinearCoeff_def]
    linarith
  have hsq_rad :
      (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) ^ 2 <
        (2 * β * θ ^ 3 / (27 * lam)) ^ 2 := by
    have hpow : depressedLinearCoeff β θ ^ 3 < (β * θ ^ 2 / 3) ^ 3 :=
      pow_lt_pow_left₀ hr_lt hr_nn (by norm_num)
    have hsqrt_sq :
        (Real.sqrt (depressedLinearCoeff β θ) ^ 3) ^ 2 = depressedLinearCoeff β θ ^ 3 := by
      calc
        (Real.sqrt (depressedLinearCoeff β θ) ^ 3) ^ 2 =
            (Real.sqrt (depressedLinearCoeff β θ) ^ 2) ^ 3 := by ring
        _ = depressedLinearCoeff β θ ^ 3 := by rw [Real.sq_sqrt hr_nn]
    have hs3β_sq : Real.sqrt (3 * β) ^ 2 = 3 * β := Real.sq_sqrt (by positivity)
    have hs3β_ne : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsqrt_sq, hs3β_sq]
    have hlt_num :
        4 * depressedLinearCoeff β θ ^ 3 / (27 * β * lam ^ 2) <
          4 * (β * θ ^ 2 / 3) ^ 3 / (27 * β * lam ^ 2) := by
      gcongr
    have hlhs_eq :
        2 ^ 2 * depressedLinearCoeff β θ ^ 3 / (3 ^ 2 * lam ^ 2 * (3 * β)) =
          4 * depressedLinearCoeff β θ ^ 3 / (27 * β * lam ^ 2) := by
      ring
    have hrhs_eq :
        4 * (β * θ ^ 2 / 3) ^ 3 / (27 * β * lam ^ 2) = (2 * β * θ ^ 3 / (27 * lam)) ^ 2 := by
      field_simp
      ring
    linarith
  have hw_lt :
      2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) <
        2 * β * θ ^ 3 / (27 * lam) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_rad
  have h1 : 0 < 2 * θ / (3 * lam) := by positivity
  rw [lowerFoldFlux_def]
  linarith

/-- For $\beta > 0$, $\lambda \neq 0$, and $\theta_{\mathrm{cusp}} \le \theta$, the discriminant
vanishes if and only if $P$ lies on the lower or upper fold curve. -/
theorem salinityDiscriminant_eq_zero_iff_foldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hθ : cuspTheta β ≤ θ) (P : ℝ) :
    salinityDiscriminant β lam θ P = 0 ↔
      P = lowerFoldFlux β lam θ ∨ P = upperFoldFlux β lam θ := by
  have hr : 0 ≤ depressedLinearCoeff β θ :=
    (depressedLinearCoeff_nonneg_iff hβ θ).mpr ((le_abs_self θ).trans' hθ)
  have hc2 : 27 / (β * lam ^ 2) ^ 2 ≠ 0 :=
    div_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hβ.ne' (pow_ne_zero 2 hlam)))
  rw [salinityDiscriminant_eq_foldFlux_factor hβ hlam hr P, mul_eq_zero, mul_eq_zero,
    or_iff_right hc2, sub_eq_zero, sub_eq_zero, eq_comm (a := upperFoldFlux β lam θ), or_comm]

/-- For $\beta > 0$, $\lambda > 0$, and $\theta_{\mathrm{cusp}} \le \theta$, the discriminant is
strictly positive if and only if $P \in (P_-(\theta), P_+(\theta))$. -/
theorem salinityDiscriminant_pos_iff_mem_Ioo_foldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hθ : cuspTheta β ≤ θ) (P : ℝ) :
    0 < salinityDiscriminant β lam θ P ↔
      P ∈ Set.Ioo (lowerFoldFlux β lam θ) (upperFoldFlux β lam θ) := by
  have hr : 0 ≤ depressedLinearCoeff β θ :=
    (depressedLinearCoeff_nonneg_iff hβ θ).mpr ((le_abs_self θ).trans' hθ)
  have hc2 : 0 < 27 / (β * lam ^ 2) ^ 2 := by positivity
  have hle : lowerFoldFlux β lam θ ≤ upperFoldFlux β lam θ := lowerFoldFlux_le_upperFoldFlux hβ hlam
  rw [salinityDiscriminant_eq_foldFlux_factor hβ hlam.ne' hr P, mul_assoc (27 / (β * lam ^ 2) ^ 2),
    mul_pos_iff_of_pos_left hc2, mul_pos_iff, sub_pos, sub_pos, mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, h1⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, h1⟩

/-- For $\beta > 0$, $\lambda > 0$, and $\theta_{\mathrm{cusp}} \le \theta$, the discriminant is
strictly negative if and only if $P < P_-(\theta)$ or $P_+(\theta) < P$. -/
theorem salinityDiscriminant_neg_iff_lt_or_gt_foldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hθ : cuspTheta β ≤ θ) (P : ℝ) :
    salinityDiscriminant β lam θ P < 0 ↔ P < lowerFoldFlux β lam θ ∨ upperFoldFlux β lam θ < P := by
  have hr : 0 ≤ depressedLinearCoeff β θ :=
    (depressedLinearCoeff_nonneg_iff hβ θ).mpr ((le_abs_self θ).trans' hθ)
  have hc2 : 0 < 27 / (β * lam ^ 2) ^ 2 := by positivity
  have hle : lowerFoldFlux β lam θ ≤ upperFoldFlux β lam θ := lowerFoldFlux_le_upperFoldFlux hβ hlam
  rw [salinityDiscriminant_eq_foldFlux_factor hβ hlam.ne' hr P, mul_assoc (27 / (β * lam ^ 2) ^ 2),
    mul_neg_iff]
  simp only [hc2, true_and, hc2.not_gt, false_and, or_false, mul_neg_iff, sub_pos, sub_neg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h2
    · exact Or.inr h1
  · rintro (hP | hP)
    · exact Or.inl ⟨lt_of_lt_of_le hP hle, hP⟩
    · exact Or.inr ⟨hP, hle.trans_lt hP⟩

/-- The discriminant vanishes identically along `lowerFoldFlux` for
$\theta_{\mathrm{cusp}} \le \theta$. -/
lemma salinityDiscriminant_lowerFoldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hθ : cuspTheta β ≤ θ) :
    salinityDiscriminant β lam θ (lowerFoldFlux β lam θ) = 0 :=
  (salinityDiscriminant_eq_zero_iff_foldFlux hβ hlam hθ _).mpr (Or.inl rfl)

/-- The discriminant vanishes identically along `upperFoldFlux` for
$\theta_{\mathrm{cusp}} \le \theta$. -/
lemma salinityDiscriminant_upperFoldFlux {β lam θ : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hθ : cuspTheta β ≤ θ) :
    salinityDiscriminant β lam θ (upperFoldFlux β lam θ) = 0 :=
  (salinityDiscriminant_eq_zero_iff_foldFlux hβ hlam hθ _).mpr (Or.inr rfl)

/-! ### Smoothness, nonemptiness, infinitude, and transversality of the discriminant -/

/-- Nonemptiness of the positive-quadrant discriminant zero locus for $\beta > 0$ and
$\lambda > 0$. -/
theorem nonempty_salinityDiscriminant_zero_locus {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ salinityDiscriminant β lam p.1 p.2 = 0}.Nonempty := by
  refine ⟨(cuspTheta β, cuspFlux β lam), cuspTheta_pos hβ, ?_, ?_⟩
  · rw [cuspFlux_def]
    positivity
  · rw [← lowerFoldFlux_cuspTheta hβ hlam.ne']
    exact salinityDiscriminant_lowerFoldFlux hβ hlam.ne' le_rfl

/-- Infinitude of the positive-quadrant discriminant zero locus for $\beta > 0$ and
$\lambda > 0$. -/
theorem infinite_pos_salinityDiscriminant_zero_locus {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ salinityDiscriminant β lam p.1 p.2 = 0}.Infinite := by
  let φ : ℝ → ℝ × ℝ := fun θ ↦ (θ, lowerFoldFlux β lam θ)
  have hinj : Function.Injective φ := fun θ₁ θ₂ h ↦ congrArg Prod.fst h
  have himg : (φ '' Set.Ioi (cuspTheta β)).Infinite :=
    (Set.Ioi_infinite (cuspTheta β)).image hinj.injOn
  refine himg.mono ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hθ' : cuspTheta β ≤ θ := le_of_lt hθ
  exact ⟨(cuspTheta_pos hβ).trans hθ, lowerFoldFlux_pos hβ hlam hθ',
    salinityDiscriminant_lowerFoldFlux hβ hlam.ne' hθ'⟩

/-- Pointwise derivative of `salinityDiscriminant` with respect to the freshwater forcing $P$. -/
lemma hasDerivAt_P_salinityDiscriminant (β lam θ P : ℝ) :
    HasDerivAt (fun P' ↦ salinityDiscriminant β lam θ P')
      (-54 * depressedConstCoeff β lam θ P / (β * lam ^ 2) ^ 2) P := by
  have hd_h : HasDerivAt (fun P' : ℝ ↦ (P' - 2 * θ / (3 * lam) -
      2 * β * θ ^ 3 / (27 * lam)) / (β * lam ^ 2)) (1 / (β * lam ^ 2)) P := by
    have hid : HasDerivAt (fun P' : ℝ ↦ P' - 2 * θ / (3 * lam) -
        2 * β * θ ^ 3 / (27 * lam)) 1 P :=
      (((hasDerivAt_id' P).sub_const (2 * θ / (3 * lam))).sub_const
        (2 * β * θ ^ 3 / (27 * lam))).congr_deriv (by ring)
    exact hid.div_const (β * lam ^ 2)
  have hsq := (hd_h.pow 2).const_mul 27
  have hfull := (hasDerivAt_const P
    (4 * (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3)).sub hsq
  convert hfull using 1
  · ext P'
    simp only [salinityDiscriminant_apply, depressedConstCoeff_apply, Pi.sub_apply, Pi.pow_apply]
  · simp only [depressedConstCoeff_apply]
    ring

/-- Derivative of `salinityDiscriminant` with respect to $P$. -/
lemma deriv_P_salinityDiscriminant (β lam θ P : ℝ) :
    deriv (fun P' ↦ salinityDiscriminant β lam θ P') P =
      -54 * depressedConstCoeff β lam θ P / (β * lam ^ 2) ^ 2 :=
  (hasDerivAt_P_salinityDiscriminant β lam θ P).deriv

/-- Strict positivity of $\frac{\partial \Delta}{\partial P}$ along the lower fold curve
$P_-(\theta)$ for $\theta_{\mathrm{cusp}} < \theta$ ($\beta > 0$, $\lambda > 0$). -/
theorem deriv_P_salinityDiscriminant_lowerFoldFlux_pos {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hθ : cuspTheta β < θ) :
    0 < deriv (fun P' ↦ salinityDiscriminant β lam θ P') (lowerFoldFlux β lam θ) := by
  have hr : 0 < depressedLinearCoeff β θ := by
    rw [depressedLinearCoeff_pos_iff hβ, abs_of_pos ((cuspTheta_pos hβ).trans hθ)]; exact hθ
  have hsqrt : 0 < Real.sqrt (depressedLinearCoeff β θ) := Real.sqrt_pos.mpr hr
  have hs3β : 0 < Real.sqrt (3 * β) := Real.sqrt_pos.mpr (by positivity)
  rw [deriv_P_salinityDiscriminant, depressedConstCoeff_lowerFoldFlux, neg_mul_neg]; positivity

/-- Strict negativity of $\frac{\partial \Delta}{\partial P}$ along the upper fold curve
$P_+(\theta)$ for $\theta_{\mathrm{cusp}} < \theta$ ($\beta > 0$, $\lambda > 0$). -/
theorem deriv_P_salinityDiscriminant_upperFoldFlux_neg {β lam θ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hθ : cuspTheta β < θ) :
    deriv (fun P' ↦ salinityDiscriminant β lam θ P') (upperFoldFlux β lam θ) < 0 := by
  have hr : 0 < depressedLinearCoeff β θ := by
    rw [depressedLinearCoeff_pos_iff hβ, abs_of_pos ((cuspTheta_pos hβ).trans hθ)]; exact hθ
  have hsqrt : 0 < Real.sqrt (depressedLinearCoeff β θ) := Real.sqrt_pos.mpr hr
  have hs3β : 0 < Real.sqrt (3 * β) := Real.sqrt_pos.mpr (by positivity)
  rw [deriv_P_salinityDiscriminant, depressedConstCoeff_upperFoldFlux,
    show -54 * (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) /
      (β * lam ^ 2) ^ 2 = -(54 * (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 /
      (3 * lam * Real.sqrt (3 * β))) / (β * lam ^ 2) ^ 2) by ring, neg_lt_zero]
  positivity

/-- Smoothness and sign-change witness theorem for `salinityDiscriminant` in the positive quadrant
$\mathbb{R}_{>0} \times \mathbb{R}_{>0}$ when $\beta > 0$ and $\lambda > 0$. -/
theorem salinityDiscriminant_smooth_and_changes_sign {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ salinityDiscriminant β lam p.1 p.2) ∧
      (∃ p₁ ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), salinityDiscriminant β lam p₁.1 p₁.2 < 0) ∧
      (∃ p₀ ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), salinityDiscriminant β lam p₀.1 p₀.2 = 0) ∧
      (∃ p₂ ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), 0 < salinityDiscriminant β lam p₂.1 p₂.2) := by
  refine ⟨contDiff_salinityDiscriminant β lam, ?_, ?_, ?_⟩
  · have hc : 0 < cuspTheta β := cuspTheta_pos hβ
    refine ⟨(cuspTheta β / 2, 1),
      Set.mk_mem_prod (Set.mem_Ioi.mpr (div_pos hc two_pos)) (Set.mem_Ioi.mpr zero_lt_one), ?_⟩
    apply salinityDiscriminant_neg_of_abs_lt_cuspTheta hβ hlam.ne'
    rw [abs_of_pos (half_pos hc)]; linarith
  · obtain ⟨p₀, hp₀1, hp₀2, hp₀eq⟩ := nonempty_salinityDiscriminant_zero_locus hβ hlam
    exact ⟨p₀, ⟨hp₀1, hp₀2⟩, hp₀eq⟩
  · set θ₂ : ℝ := 2 * cuspTheta β
    have hθ₂ : cuspTheta β < θ₂ := by linarith [cuspTheta_pos hβ]
    have hlt := lowerFoldFlux_lt_upperFoldFlux hβ hlam hθ₂
    have hlo : 0 < lowerFoldFlux β lam θ₂ := lowerFoldFlux_pos hβ hlam hθ₂.le
    refine ⟨(θ₂, (lowerFoldFlux β lam θ₂ + upperFoldFlux β lam θ₂) / 2),
      Set.mk_mem_prod (Set.mem_Ioi.mpr ((cuspTheta_pos hβ).trans hθ₂))
        (Set.mem_Ioi.mpr (by linarith)), ?_⟩
    rw [salinityDiscriminant_pos_iff_mem_Ioo_foldFlux hβ hlam hθ₂.le]
    exact ⟨by linarith, by linarith⟩

private lemma salinityDiscriminant_neg_lam (β lam θ P : ℝ) :
    salinityDiscriminant β lam θ (-P) = salinityDiscriminant β (-lam) θ P := by
  simp only [salinityDiscriminant_apply, depressedLinearCoeff_apply, depressedConstCoeff_apply,
    mul_neg, div_neg]
  ring

private lemma mem_closure_neg_inter_pos_of_isometry {f g : ℝ × ℝ → ℝ} (φ : ℝ × ℝ → ℝ × ℝ)
    (hφ : ∀ p q, dist (φ p) (φ q) = dist p q) (hfg : ∀ p, g (φ p) = f p) {p : ℝ × ℝ}
    (hp : p ∈ closure {q | f q < 0} ∩ closure {q | 0 < f q}) :
    φ p ∈ closure {q | g q < 0} ∩ closure {q | 0 < g q} := by
  simp only [Set.mem_inter_iff, Metric.mem_closure_iff, Set.mem_ofPred_eq] at hp ⊢
  exact ⟨fun ε hε ↦ let ⟨q, hq, _⟩ := hp.1 ε hε; ⟨φ q, by rwa [hfg], by rwa [hφ]⟩,
    fun ε hε ↦ let ⟨q, hq, _⟩ := hp.2 ε hε; ⟨φ q, by rwa [hfg], by rwa [hφ]⟩⟩

/-- Every point on the discriminant zero locus $\Delta(\theta, P) = 0$ ($\beta > 0$,
$\lambda \neq 0$) lies in the closure of both the monostable region $\{\Delta < 0\}$ and the
bistable region $\{\Delta > 0\}$. -/
theorem salinityDiscriminant_zero_locus_subset_closure_neg_inter_pos {β lam : ℝ}
    (hβ : 0 < β) (hlam : lam ≠ 0) :
    {p : ℝ × ℝ | salinityDiscriminant β lam p.1 p.2 = 0} ⊆
      closure {p : ℝ × ℝ | salinityDiscriminant β lam p.1 p.2 < 0} ∩
        closure {p : ℝ × ℝ | 0 < salinityDiscriminant β lam p.1 p.2} := by
  rintro ⟨θ, P⟩ hΔ
  change salinityDiscriminant β lam θ P = 0 at hΔ
  wlog hpos : 0 < lam generalizing lam P
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
    have hΔ' : salinityDiscriminant β (-lam) θ (-P) = 0 := by
      rw [← salinityDiscriminant_neg_lam, neg_neg, hΔ]
    have hmem := this (neg_ne_zero.mpr hlam) (-P) hΔ' (neg_pos.mpr hneg)
    rw [show (θ, P) = (fun q : ℝ × ℝ ↦ (q.1, -q.2)) (θ, -P) from
      Prod.ext rfl (neg_neg P).symm]
    exact mem_closure_neg_inter_pos_of_isometry (fun q ↦ (q.1, -q.2))
      (fun p q ↦ by simp only [Prod.dist_eq, dist_neg_neg])
      (fun q ↦ salinityDiscriminant_neg_lam β lam q.1 q.2) hmem
  wlog hθ : 0 ≤ θ generalizing θ P
  · have hΔ' : salinityDiscriminant β lam (-θ) (-P) = 0 :=
      (salinityDiscriminant_neg β lam θ P).trans hΔ
    have hmem := this (-θ) (-P) hΔ' (by linarith)
    rw [show (θ, P) = (fun q : ℝ × ℝ ↦ (-q.1, -q.2)) (-θ, -P) from
      Prod.ext (neg_neg θ).symm (neg_neg P).symm]
    exact mem_closure_neg_inter_pos_of_isometry (fun q ↦ (-q.1, -q.2))
      (fun p q ↦ by simp only [Prod.dist_eq, dist_neg_neg])
      (fun q ↦ salinityDiscriminant_neg β lam q.1 q.2) hmem
  have hcusp : cuspTheta β ≤ θ := by
    rw [← abs_of_nonneg hθ, ← not_lt]
    exact fun h ↦ absurd hΔ (salinityDiscriminant_neg_of_abs_lt_cuspTheta hβ hpos.ne' h P).ne
  rw [Set.mem_inter_iff, Metric.mem_closure_iff, Metric.mem_closure_iff]
  rcases eq_or_lt_of_le hcusp with rfl | hlt
  · have hP : P = cuspFlux β lam := by
      rcases (salinityDiscriminant_eq_zero_iff_foldFlux hβ hpos.ne' le_rfl P).mp hΔ with rfl | rfl
      · exact lowerFoldFlux_cuspTheta hβ hpos.ne'
      · exact upperFoldFlux_cuspTheta hβ hpos.ne'
    subst hP
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · set δ := min (ε / 2) (cuspTheta β / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (cuspTheta_pos hβ))
      refine ⟨(cuspTheta β - δ, cuspFlux β lam),
        salinityDiscriminant_neg_of_abs_lt_cuspTheta hβ hpos.ne'
          (abs_lt.mpr ⟨by linarith [min_le_right (ε / 2) (cuspTheta β / 2)],
            sub_lt_self _ hδ⟩) _, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        show cuspTheta β - (cuspTheta β - δ) = δ by ring, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · let γ : ℝ → ℝ × ℝ := fun t ↦ (t, 2 * t / (3 * lam) + 2 * β * t ^ 3 / (27 * lam))
      have hγ : Continuous γ := by fun_prop
      obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp (hγ.continuousAt (x := cuspTheta β)) ε hε
      set t := cuspTheta β + δ / 2
      have ht : cuspTheta β < t := lt_add_of_pos_right _ (half_pos hδ)
      refine ⟨γ t, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, salinityDiscriminant_pos_iff_mem_Ioo_foldFlux hβ hpos ht.le,
          show (γ t).2 = (lowerFoldFlux β lam t + upperFoldFlux β lam t) / 2 by
            simp only [γ, lowerFoldFlux_apply, upperFoldFlux_apply]; ring]
        have hlu := lowerFoldFlux_lt_upperFoldFlux hβ hpos ht
        exact ⟨by linarith, by linarith⟩
      · rw [show (cuspTheta β, cuspFlux β lam) = γ (cuspTheta β) by
          simp only [γ, cuspFlux_eq_sum hβ hpos.ne'], dist_comm]
        exact hmap (by
          rw [Real.dist_eq, show t - cuspTheta β = δ / 2 by dsimp only [t]; ring,
            abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ)
  · set L := lowerFoldFlux β lam θ
    set U := upperFoldFlux β lam θ
    have hLU : L < U := lowerFoldFlux_lt_upperFoldFlux hβ hpos hlt
    have hdistP : ∀ P' : ℝ, dist (θ, P) (θ, P') = |P - P'| := fun P' ↦ by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · rcases (salinityDiscriminant_eq_zero_iff_foldFlux hβ hpos.ne' hlt.le P).mp hΔ with rfl | rfl
      · exact ⟨(θ, L - ε / 2), (salinityDiscriminant_neg_iff_lt_or_gt_foldFlux hβ hpos hlt.le _).mpr
          (Or.inl (sub_lt_self _ (half_pos hε))), by
            rw [hdistP, show lowerFoldFlux β lam θ - (L - ε / 2) = ε / 2 by dsimp only [L]; ring,
              abs_of_pos (half_pos hε)]
            exact half_lt_self hε⟩
      · exact ⟨(θ, U + ε / 2), (salinityDiscriminant_neg_iff_lt_or_gt_foldFlux hβ hpos hlt.le _).mpr
          (Or.inr (lt_add_of_pos_right _ (half_pos hε))), by
            rw [hdistP, show upperFoldFlux β lam θ - (U + ε / 2) = -(ε / 2) by
              dsimp only [U]; ring, abs_neg, abs_of_pos (half_pos hε)]
            exact half_lt_self hε⟩
    · set δ := min (ε / 2) ((U - L) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hLU))
      have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hδ_LU : δ < U - L := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hLU))
      rcases (salinityDiscriminant_eq_zero_iff_foldFlux hβ hpos.ne' hlt.le P).mp hΔ with rfl | rfl
      · exact ⟨(θ, L + δ), (salinityDiscriminant_pos_iff_mem_Ioo_foldFlux hβ hpos hlt.le _).mpr
          ⟨lt_add_of_pos_right _ hδ, by linarith⟩, by
            rw [hdistP, show lowerFoldFlux β lam θ - (L + δ) = -δ by dsimp only [L]; ring,
              abs_neg, abs_of_pos hδ]
            exact hδ_ε⟩
      · exact ⟨(θ, U - δ), (salinityDiscriminant_pos_iff_mem_Ioo_foldFlux hβ hpos hlt.le _).mpr
          ⟨by linarith, sub_lt_self _ hδ⟩, by
            rw [hdistP, show upperFoldFlux β lam θ - (U - δ) = δ by dsimp only [U]; ring,
              abs_of_pos hδ]
            exact hδ_ε⟩

/-- Smoothness of `s ↦ depressedSalinityField β lam θ P s` for fixed parameters. -/
lemma contDiff_depressedSalinityField_s (β lam θ P : ℝ) :
    ContDiff ℝ ⊤ (depressedSalinityField β lam θ P) := by
  rw [funext (depressedSalinityField_apply β lam θ P)]
  fun_prop

/-- Smoothness and sign change of `s ↦ depressedSalinityField β lam θ P s` for $\beta > 0$ and
$\lambda \neq 0$. -/
theorem depressedSalinityField_smooth_and_changes_sign {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    ContDiff ℝ ⊤ (depressedSalinityField β lam θ P) ∧
      (∃ s_neg : ℝ, depressedSalinityField β lam θ P s_neg < 0) ∧
      (∃ s_pos : ℝ, 0 < depressedSalinityField β lam θ P s_pos) := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  let h : ℝ := depressedConstCoeff β lam θ P / (β * lam ^ 2)
  let r : ℝ := depressedLinearCoeff β θ / (β * lam ^ 2)
  let M : ℝ := |h| + |r| + 1
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    linarith [abs_nonneg h, abs_nonneg r]
  have hM_sq : |h| + |r| * M + 1 ≤ M ^ 2 := by
    dsimp only [M]
    nlinarith [abs_nonneg h, abs_nonneg r]
  have hM_cube : M ^ 2 ≤ M ^ 3 := by nlinarith [sq_nonneg M, hM1]
  have hrM_pos : r * M ≤ |r| * M := mul_le_mul_of_nonneg_right (le_abs_self r) (by linarith)
  have hrM_neg : -(|r| * M) ≤ r * M := by
    linarith [mul_le_mul_of_nonneg_right (neg_abs_le r) (by linarith : 0 ≤ M)]
  refine ⟨contDiff_depressedSalinityField_s β lam θ P, ⟨M, ?_⟩, ⟨-M, ?_⟩⟩
  · rw [depressedSalinityField_eq_mul_cuspNormalForm hβ.ne' hlam]
    have hneg_c : Bifurcation.cuspNormalForm h r M < 0 := by
      rw [Bifurcation.cuspNormalForm_apply]
      linarith [le_abs_self h]
    exact mul_neg_of_pos_of_neg hc hneg_c
  · rw [depressedSalinityField_eq_mul_cuspNormalForm hβ.ne' hlam]
    have hpos_c : 0 < Bifurcation.cuspNormalForm h r (-M) := by
      have hrew : Bifurcation.cuspNormalForm h r (-M) = h - r * M + M ^ 3 := by
        rw [Bifurcation.cuspNormalForm_apply]
        ring
      rw [hrew]
      linarith [neg_abs_le h]
    exact mul_pos hc hpos_c

/-! ### Equilibrium multiplicity and stability classification -/

private lemma depressedSalinityField_eq_scaledDepressedCubic_fun (β lam θ P : ℝ) :
    depressedSalinityField β lam θ P =
      Bifurcation.scaledDepressedCubic (β * lam ^ 2)
        (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) :=
  funext (depressedSalinityField_eq_scaledDepressedCubic β lam θ P)

/-- Every parameter choice with $\beta > 0$ and $\lambda \neq 0$ admits at least one real
equilibrium of `depressedSalinityField`. -/
theorem exists_depressedSalinityField_eq_zero {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    ∃ s : ℝ, depressedSalinityField β lam θ P s = 0 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun]
  exact Bifurcation.exists_scaledDepressedCubic_eq_zero hc _ _

/-- Monostable uniqueness for `depressedSalinityField` when `salinityDiscriminant β lam θ P < 0`
($\beta > 0$, $\lambda \neq 0$). -/
theorem existsUnique_depressedSalinityField_eq_zero_of_discriminant_neg {β lam θ P : ℝ}
    (hβ : 0 < β) (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P < 0) :
    ∃! s₀ : ℝ, depressedSalinityField β lam θ P s₀ = 0 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [salinityDiscriminant_eq_scaledCuspDiscriminant] at hΔ
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun]
  exact Bifurcation.existsUnique_scaledDepressedCubic_eq_zero_of_neg hc hΔ

/-- Monostable linear stability, global restoring sign, and cardinality `1` for
`depressedSalinityField` when `salinityDiscriminant β lam θ P < 0`
($\beta > 0$, $\lambda \neq 0$). -/
theorem depressedSalinityField_monostable_of_discriminant_neg {β lam θ P s₀ : ℝ}
    (hβ : 0 < β) (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P < 0)
    (hs₀ : depressedSalinityField β lam θ P s₀ = 0) :
    deriv (depressedSalinityField β lam θ P) s₀ < 0 ∧
      (∀ s : ℝ, s ≠ s₀ → (s - s₀) * depressedSalinityField β lam θ P s < 0) ∧
      {s : ℝ | depressedSalinityField β lam θ P s = 0}.ncard = 1 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [salinityDiscriminant_eq_scaledCuspDiscriminant] at hΔ
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun] at hs₀ ⊢
  exact Bifurcation.scaledDepressedCubic_monostable_of_neg hc hΔ hs₀

/-- Bistable equilibrium classification for `depressedSalinityField` when
$0 < \Delta(\theta, P)$ ($\beta > 0$, $\lambda \neq 0$): three ordered equilibria $s_1 < s_2 < s_3$
with alternating linearized stabilities (`< 0`, `> 0`, `< 0`). -/
theorem exists_three_depressedSalinityField_eq_zero_of_discriminant_pos {β lam θ P : ℝ}
    (hβ : 0 < β) (hlam : lam ≠ 0) (hΔ : 0 < salinityDiscriminant β lam θ P) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
      {s : ℝ | depressedSalinityField β lam θ P s = 0} = {s₁, s₂, s₃} ∧
      deriv (depressedSalinityField β lam θ P) s₁ < 0 ∧
      0 < deriv (depressedSalinityField β lam θ P) s₂ ∧
      deriv (depressedSalinityField β lam θ P) s₃ < 0 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [salinityDiscriminant_eq_scaledCuspDiscriminant] at hΔ
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun]
  exact Bifurcation.exists_three_scaledDepressedCubic_eq_zero_of_pos hc hΔ

/-- Fold-curve classification for `depressedSalinityField` when $\Delta(\theta, P) = 0$ and
$0 < r(\theta)$ ($\beta > 0$, $\lambda \neq 0$): one nondegenerate saddle-node root
$s_{\mathrm{sn}} = -\frac{3 h(\theta, P)}{2 r(\theta)}$ and one simple stable root
$-2 s_{\mathrm{sn}}$. -/
theorem depressedSalinityField_fold_of_discriminant_eq_zero {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P = 0)
    (hr : 0 < depressedLinearCoeff β θ) :
    let s_sn : ℝ := -3 * depressedConstCoeff β lam θ P / (2 * depressedLinearCoeff β θ)
    s_sn ≠ 0 ∧ depressedSalinityField β lam θ P s_sn = 0 ∧
      deriv (depressedSalinityField β lam θ P) s_sn = 0 ∧
      deriv (deriv (depressedSalinityField β lam θ P)) s_sn ≠ 0 ∧
      depressedSalinityField β lam θ P (-2 * s_sn) = 0 ∧
      deriv (depressedSalinityField β lam θ P) (-2 * s_sn) < 0 ∧
      {s : ℝ | depressedSalinityField β lam θ P s = 0} = {s_sn, -2 * s_sn} ∧
      {s : ℝ | depressedSalinityField β lam θ P s = 0}.ncard = 2 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [salinityDiscriminant_eq_scaledCuspDiscriminant] at hΔ
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun]
  exact Bifurcation.scaledDepressedCubic_fold_of_eq_zero_of_pos hc hΔ hr

/-- Cusp-origin classification for `depressedSalinityField` when $\Delta(\theta, P) = 0$ and
$r(\theta) \le 0$ ($\beta > 0$, $\lambda \neq 0$). -/
theorem depressedSalinityField_cuspOrigin_of_discriminant_eq_zero_of_nonpos {β lam θ P : ℝ}
    (hβ : 0 < β) (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P = 0)
    (hr : depressedLinearCoeff β θ ≤ 0) :
    depressedConstCoeff β lam θ P = 0 ∧ depressedLinearCoeff β θ = 0 ∧
      {s : ℝ | depressedSalinityField β lam θ P s = 0} = {0} := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [salinityDiscriminant_eq_scaledCuspDiscriminant] at hΔ
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun]
  exact Bifurcation.scaledDepressedCubic_origin_of_eq_zero_of_nonpos hc hΔ hr

/-- Finiteness of the equilibrium set of `depressedSalinityField`
($\beta > 0$, $\lambda \neq 0$). -/
theorem finite_depressedSalinityField_eq_zero {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    {s : ℝ | depressedSalinityField β lam θ P s = 0}.Finite := by
  have hset : {s : ℝ | depressedSalinityField β lam θ P s = 0} =
      {s : ℝ | Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
        (depressedLinearCoeff β θ / (β * lam ^ 2)) s = 0} := by
    ext s
    exact depressedSalinityField_eq_zero_iff_cuspNormalForm_eq_zero hβ hlam θ P s
  rw [hset]
  exact Bifurcation.finite_cuspNormalForm_eq_zero _ _

/-- Exact characterization of cardinality `1` for `{s | depressedSalinityField β lam θ P s = 0}`
when $\beta > 0$ and $\lambda \neq 0$. -/
theorem ncard_depressedSalinityField_eq_zero_eq_one_iff {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    {s : ℝ | depressedSalinityField β lam θ P s = 0}.ncard = 1 ↔
      salinityDiscriminant β lam θ P < 0 ∨
        (depressedConstCoeff β lam θ P = 0 ∧ depressedLinearCoeff β θ = 0) := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun,
    salinityDiscriminant_eq_scaledCuspDiscriminant]
  exact Bifurcation.ncard_scaledDepressedCubic_eq_zero_eq_one_iff hc _ _

/-- Exact characterization of cardinality `2` for `{s | depressedSalinityField β lam θ P s = 0}`
when $\beta > 0$ and $\lambda \neq 0$. -/
theorem ncard_depressedSalinityField_eq_zero_eq_two_iff {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    {s : ℝ | depressedSalinityField β lam θ P s = 0}.ncard = 2 ↔
      salinityDiscriminant β lam θ P = 0 ∧ 0 < depressedLinearCoeff β θ := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun,
    salinityDiscriminant_eq_scaledCuspDiscriminant]
  exact Bifurcation.ncard_scaledDepressedCubic_eq_zero_eq_two_iff hc _ _

/-- Exact characterization of cardinality `3` for `{s | depressedSalinityField β lam θ P s = 0}`
when $\beta > 0$ and $\lambda \neq 0$. -/
theorem ncard_depressedSalinityField_eq_zero_eq_three_iff {β lam : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (θ P : ℝ) :
    {s : ℝ | depressedSalinityField β lam θ P s = 0}.ncard = 3 ↔
      0 < salinityDiscriminant β lam θ P := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  rw [depressedSalinityField_eq_scaledDepressedCubic_fun,
    salinityDiscriminant_eq_scaledCuspDiscriminant]
  exact Bifurcation.ncard_scaledDepressedCubic_eq_zero_eq_three_iff hc _ _

private lemma salinityPotential_unshifted_sub {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ P s s₀ : ℝ) :
    salinityPotential β lam θ P (unshiftedSalinity lam θ s) -
        salinityPotential β lam θ P (unshiftedSalinity lam θ s₀) =
      (β * lam ^ 2) *
        (Bifurcation.cuspPotential (depressedConstCoeff β lam θ P / (β * lam ^ 2))
            (depressedLinearCoeff β θ / (β * lam ^ 2)) s -
          Bifurcation.cuspPotential (depressedConstCoeff β lam θ P / (β * lam ^ 2))
            (depressedLinearCoeff β θ / (β * lam ^ 2)) s₀) := by
  simp only [salinityPotential_apply, unshiftedSalinity_apply, Bifurcation.cuspPotential_apply,
    depressedConstCoeff_apply, depressedLinearCoeff_apply]
  field_simp
  ring

private lemma tendsto_tschirnhausCoord_unshifted (lam θ s₀ : ℝ) :
    Tendsto (tschirnhausCoord lam θ) (𝓝 (unshiftedSalinity lam θ s₀)) (𝓝 s₀) := by
  have hcont : Continuous (tschirnhausCoord lam θ) := by
    rw [funext (tschirnhausCoord_apply lam θ)]
    fun_prop
  have hca : ContinuousAt (tschirnhausCoord lam θ) (unshiftedSalinity lam θ s₀) :=
    hcont.continuousAt
  rwa [ContinuousAt, tschirnhausCoord_unshiftedSalinity] at hca

private lemma isLocalMin_salinityPotential_transfer {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    {θ P s₀ : ℝ}
    (hmin : IsLocalMin
      (Bifurcation.cuspPotential (depressedConstCoeff β lam θ P / (β * lam ^ 2))
        (depressedLinearCoeff β θ / (β * lam ^ 2))) s₀) :
    IsLocalMin (salinityPotential β lam θ P) (unshiftedSalinity lam θ s₀) := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  filter_upwards [(tendsto_tschirnhausCoord_unshifted lam θ s₀).eventually hmin] with S hS
  have hdiff := salinityPotential_unshifted_sub hβ.ne' hlam θ P (tschirnhausCoord lam θ S) s₀
  rw [unshiftedSalinity_tschirnhausCoord] at hdiff
  have hnonneg : 0 ≤ salinityPotential β lam θ P S -
      salinityPotential β lam θ P (unshiftedSalinity lam θ s₀) := by
    rw [hdiff]
    exact mul_nonneg hc.le (sub_nonneg.mpr hS)
  linarith

private lemma isLocalMax_salinityPotential_transfer {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    {θ P s₀ : ℝ}
    (hmax : IsLocalMax
      (Bifurcation.cuspPotential (depressedConstCoeff β lam θ P / (β * lam ^ 2))
        (depressedLinearCoeff β θ / (β * lam ^ 2))) s₀) :
    IsLocalMax (salinityPotential β lam θ P) (unshiftedSalinity lam θ s₀) := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  filter_upwards [(tendsto_tschirnhausCoord_unshifted lam θ s₀).eventually hmax] with S hS
  have hdiff := salinityPotential_unshifted_sub hβ.ne' hlam θ P (tschirnhausCoord lam θ S) s₀
  rw [unshiftedSalinity_tschirnhausCoord] at hdiff
  have hnonpos : salinityPotential β lam θ P S -
      salinityPotential β lam θ P (unshiftedSalinity lam θ s₀) ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hS)
  linarith

private lemma deriv_cuspNormalForm_of_salinityField {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ P S : ℝ) :
    deriv (salinityField β lam θ P) S =
      (β * lam ^ 2) *
        deriv (Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
          (depressedLinearCoeff β θ / (β * lam ^ 2))) (tschirnhausCoord lam θ S) := by
  rw [← deriv_depressedSalinityField_tschirnhausCoord hlam, deriv_depressedSalinityField,
    Bifurcation.deriv_cuspNormalForm]
  field_simp

/-- Existence of at least one real equilibrium of `salinityField`
($\beta > 0$, $\lambda \neq 0$). -/
theorem exists_salinityField_eq_zero {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) (θ P : ℝ) :
    ∃ S : ℝ, salinityField β lam θ P S = 0 := by
  obtain ⟨s, hs⟩ := exists_depressedSalinityField_eq_zero hβ hlam θ P
  exact ⟨unshiftedSalinity lam θ s,
    (depressedSalinityField_eq_zero_iff_salinity hlam β θ P s).mp hs⟩

/-- Any linearly stable equilibrium ($\frac{\partial f}{\partial S} < 0$) of `salinityField` is
a local minimum of `salinityPotential` ($\beta > 0$, $\lambda \neq 0$). -/
theorem isLocalMin_salinityPotential_of_deriv_neg {β lam θ P S₀ : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hS₀ : salinityField β lam θ P S₀ = 0)
    (hd : deriv (salinityField β lam θ P) S₀ < 0) :
    IsLocalMin (salinityPotential β lam θ P) S₀ := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  set s₀ : ℝ := tschirnhausCoord lam θ S₀
  have hs₀ : Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
      (depressedLinearCoeff β θ / (β * lam ^ 2)) s₀ = 0 :=
    (depressedSalinityField_eq_zero_iff_cuspNormalForm_eq_zero hβ hlam θ P s₀).mp
      ((salinityField_eq_zero_iff_depressed hlam β θ P S₀).mp hS₀)
  have hd_c : deriv (Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
      (depressedLinearCoeff β θ / (β * lam ^ 2))) s₀ < 0 := by
    rw [deriv_cuspNormalForm_of_salinityField hβ.ne' hlam] at hd
    rcases mul_neg_iff.mp hd with ⟨_, hlt⟩ | ⟨hneg, _⟩
    · exact hlt
    · linarith
  simpa only [s₀, unshiftedSalinity_tschirnhausCoord] using
    isLocalMin_salinityPotential_transfer hβ hlam
      (Bifurcation.isLocalMin_cuspPotential_of_deriv_neg hs₀ hd_c)

/-- Any linearly unstable equilibrium ($0 < \frac{\partial f}{\partial S}$) of `salinityField` is
a local maximum of `salinityPotential` ($\beta > 0$, $\lambda \neq 0$). -/
theorem isLocalMax_salinityPotential_of_deriv_pos {β lam θ P S₀ : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hS₀ : salinityField β lam θ P S₀ = 0)
    (hd : 0 < deriv (salinityField β lam θ P) S₀) :
    IsLocalMax (salinityPotential β lam θ P) S₀ := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  set s₀ : ℝ := tschirnhausCoord lam θ S₀
  have hs₀ : Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
      (depressedLinearCoeff β θ / (β * lam ^ 2)) s₀ = 0 :=
    (depressedSalinityField_eq_zero_iff_cuspNormalForm_eq_zero hβ hlam θ P s₀).mp
      ((salinityField_eq_zero_iff_depressed hlam β θ P S₀).mp hS₀)
  have hd_c : 0 < deriv (Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
      (depressedLinearCoeff β θ / (β * lam ^ 2))) s₀ := by
    rw [deriv_cuspNormalForm_of_salinityField hβ.ne' hlam] at hd
    rcases mul_pos_iff.mp hd with ⟨_, hgt⟩ | ⟨hneg, _⟩
    · exact hgt
    · linarith
  simpa only [s₀, unshiftedSalinity_tschirnhausCoord] using
    isLocalMax_salinityPotential_transfer hβ hlam
      (Bifurcation.isLocalMax_cuspPotential_of_deriv_pos hs₀ hd_c)

/-- Monostable uniqueness of `salinityField` when `salinityDiscriminant β lam θ P < 0`
($\beta > 0$, $\lambda \neq 0$). -/
theorem existsUnique_salinityField_eq_zero_of_discriminant_neg {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P < 0) :
    ∃! S₀ : ℝ, salinityField β lam θ P S₀ = 0 := by
  obtain ⟨s₀, hs₀, huniq⟩ :=
    existsUnique_depressedSalinityField_eq_zero_of_discriminant_neg hβ hlam hΔ
  refine ⟨unshiftedSalinity lam θ s₀,
    (depressedSalinityField_eq_zero_iff_salinity hlam β θ P s₀).mp hs₀, fun S hS ↦ ?_⟩
  have hts : tschirnhausCoord lam θ S = s₀ :=
    huniq _ ((salinityField_eq_zero_iff_depressed hlam β θ P S).mp hS)
  rw [← hts, unshiftedSalinity_tschirnhausCoord]

/-- Monostable linear stability, global restoring sign, strict global potential minimum of
`salinityPotential`, and equilibrium cardinality `1` for `salinityField` when
$\Delta(\theta, P) < 0$ ($\beta > 0$, $\lambda \neq 0$). -/
theorem salinityField_monostable_of_discriminant_neg {β lam θ P S₀ : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P < 0)
    (hS₀ : salinityField β lam θ P S₀ = 0) :
    deriv (salinityField β lam θ P) S₀ < 0 ∧
      (∀ S : ℝ, S ≠ S₀ → (S - S₀) * salinityField β lam θ P S < 0) ∧
      (∀ S : ℝ, S ≠ S₀ → salinityPotential β lam θ P S₀ < salinityPotential β lam θ P S) ∧
      IsLocalMin (salinityPotential β lam θ P) S₀ ∧
      {S : ℝ | salinityField β lam θ P S = 0}.ncard = 1 := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  set s₀ : ℝ := tschirnhausCoord lam θ S₀
  have hs₀ : depressedSalinityField β lam θ P s₀ = 0 :=
    (salinityField_eq_zero_iff_depressed hlam β θ P S₀).mp hS₀
  obtain ⟨hd_dep, hrest_dep, hcard_dep⟩ :=
    depressedSalinityField_monostable_of_discriminant_neg hβ hlam hΔ hs₀
  have hd_S : deriv (salinityField β lam θ P) S₀ < 0 := by
    rwa [← deriv_depressedSalinityField_tschirnhausCoord hlam]
  have hΔ_c : Bifurcation.cuspDiscriminant (depressedConstCoeff β lam θ P / (β * lam ^ 2))
      (depressedLinearCoeff β θ / (β * lam ^ 2)) < 0 := by
    rwa [← salinityDiscriminant_eq_cuspDiscriminant]
  have hs₀_c : Bifurcation.cuspNormalForm (depressedConstCoeff β lam θ P / (β * lam ^ 2))
      (depressedLinearCoeff β θ / (β * lam ^ 2)) s₀ = 0 :=
    (depressedSalinityField_eq_zero_iff_cuspNormalForm_eq_zero hβ hlam θ P s₀).mp hs₀
  refine ⟨hd_S, fun S hne ↦ ?_, fun S hne ↦ ?_,
    isLocalMin_salinityPotential_of_deriv_neg hβ hlam hS₀ hd_S, ?_⟩
  · have hne_s : tschirnhausCoord lam θ S ≠ s₀ := fun h ↦ hne (by
      have := congrArg (unshiftedSalinity lam θ) h
      simpa only [s₀, unshiftedSalinity_tschirnhausCoord] using this)
    have hdiff_s : S - S₀ = tschirnhausCoord lam θ S - s₀ := by
      simp only [s₀, tschirnhausCoord_apply]
      ring
    rw [hdiff_s, ← depressedSalinityField_tschirnhausCoord hlam]
    exact hrest_dep _ hne_s
  · have hne_s : tschirnhausCoord lam θ S ≠ s₀ := fun h ↦ hne (by
      have := congrArg (unshiftedSalinity lam θ) h
      simpa only [s₀, unshiftedSalinity_tschirnhausCoord] using this)
    have hlt_c := Bifurcation.cuspPotential_lt_of_neg hΔ_c hs₀_c hne_s
    have hdiff := salinityPotential_unshifted_sub hβ.ne' hlam θ P (tschirnhausCoord lam θ S) s₀
    simp only [s₀, unshiftedSalinity_tschirnhausCoord] at hdiff
    have hpos : 0 < salinityPotential β lam θ P S - salinityPotential β lam θ P S₀ := by
      rw [hdiff]
      exact mul_pos hc (sub_pos.mpr hlt_c)
    linarith
  · rwa [ncard_salinityField_eq_zero_eq_ncard_depressed hlam]

/-- Combined monostable existence, uniqueness, linear stability, and strict global potential
minimum for `salinityField` when $\Delta(\theta, P) < 0$ ($\beta > 0$, $\lambda \neq 0$). -/
theorem exists_monostable_salinityField_of_discriminant_neg {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P < 0) :
    ∃ S₀ : ℝ, salinityField β lam θ P S₀ = 0 ∧
      (∀ S : ℝ, salinityField β lam θ P S = 0 → S = S₀) ∧
      deriv (salinityField β lam θ P) S₀ < 0 ∧
      (∀ S : ℝ, S ≠ S₀ → salinityPotential β lam θ P S₀ < salinityPotential β lam θ P S) ∧
      IsLocalMin (salinityPotential β lam θ P) S₀ := by
  obtain ⟨S₀, hS₀, huniq⟩ := existsUnique_salinityField_eq_zero_of_discriminant_neg hβ hlam hΔ
  obtain ⟨hd, -, hmin_g, hmin_l, -⟩ :=
    salinityField_monostable_of_discriminant_neg hβ hlam hΔ hS₀
  exact ⟨S₀, hS₀, huniq, hd, hmin_g, hmin_l⟩

private lemma zeroSet_salinityField_eq_image_unshifted {lam : ℝ} (hlam : lam ≠ 0) (β θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0} =
      unshiftedSalinity lam θ '' {s : ℝ | depressedSalinityField β lam θ P s = 0} := by
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hS
    exact ⟨tschirnhausCoord lam θ S, (salinityField_eq_zero_iff_depressed hlam β θ P S).mp hS,
      unshiftedSalinity_tschirnhausCoord lam θ S⟩
  · rintro ⟨s, hs, rfl⟩
    exact (depressedSalinityField_eq_zero_iff_salinity hlam β θ P s).mp hs

/-- **Bistable classification for `salinityField` ($0 < \Delta(\theta, P)$):** for $\beta > 0$ and
$\lambda \neq 0$, there exist three ordered real equilibria $S_1 < S_2 < S_3$ with alternating
linearized stabilities (`< 0`, `> 0`, `< 0`) and local potential minima of `salinityPotential` at
$S_1, S_3$ separated by a local potential maximum at $S_2$. -/
theorem exists_three_salinityField_eq_zero_of_discriminant_pos {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hΔ : 0 < salinityDiscriminant β lam θ P) :
    ∃ S₁ S₂ S₃ : ℝ, S₁ < S₂ ∧ S₂ < S₃ ∧
      {S : ℝ | salinityField β lam θ P S = 0} = {S₁, S₂, S₃} ∧
      deriv (salinityField β lam θ P) S₁ < 0 ∧
      0 < deriv (salinityField β lam θ P) S₂ ∧
      deriv (salinityField β lam θ P) S₃ < 0 ∧
      IsLocalMin (salinityPotential β lam θ P) S₁ ∧
      IsLocalMax (salinityPotential β lam θ P) S₂ ∧
      IsLocalMin (salinityPotential β lam θ P) S₃ := by
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hset, hd₁, hd₂, hd₃⟩ :=
    exists_three_depressedSalinityField_eq_zero_of_discriminant_pos hβ hlam hΔ
  let S₁ : ℝ := unshiftedSalinity lam θ s₁
  let S₂ : ℝ := unshiftedSalinity lam θ s₂
  let S₃ : ℝ := unshiftedSalinity lam θ s₃
  have hS₁₂ : S₁ < S₂ := by
    simp only [S₁, S₂, unshiftedSalinity_apply]
    linarith
  have hS₂₃ : S₂ < S₃ := by
    simp only [S₂, S₃, unshiftedSalinity_apply]
    linarith
  have hS_set : {S : ℝ | salinityField β lam θ P S = 0} = {S₁, S₂, S₃} := by
    rw [zeroSet_salinityField_eq_image_unshifted hlam, hset, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_singleton]
  have hf₁ : salinityField β lam θ P S₁ = 0 := by
    have hmem : S₁ ∈ ({S : ℝ | salinityField β lam θ P S = 0} : Set ℝ) := by rw [hS_set]; simp
    exact hmem
  have hf₂ : salinityField β lam θ P S₂ = 0 := by
    have hmem : S₂ ∈ ({S : ℝ | salinityField β lam θ P S = 0} : Set ℝ) := by rw [hS_set]; simp
    exact hmem
  have hf₃ : salinityField β lam θ P S₃ = 0 := by
    have hmem : S₃ ∈ ({S : ℝ | salinityField β lam θ P S = 0} : Set ℝ) := by rw [hS_set]; simp
    exact hmem
  have hdS₁ : deriv (salinityField β lam θ P) S₁ < 0 := by
    rwa [show S₁ = unshiftedSalinity lam θ s₁ from rfl, deriv_salinityField_unshiftedSalinity hlam]
  have hdS₂ : 0 < deriv (salinityField β lam θ P) S₂ := by
    rwa [show S₂ = unshiftedSalinity lam θ s₂ from rfl, deriv_salinityField_unshiftedSalinity hlam]
  have hdS₃ : deriv (salinityField β lam θ P) S₃ < 0 := by
    rwa [show S₃ = unshiftedSalinity lam θ s₃ from rfl, deriv_salinityField_unshiftedSalinity hlam]
  exact ⟨S₁, S₂, S₃, hS₁₂, hS₂₃, hS_set, hdS₁, hdS₂, hdS₃,
    isLocalMin_salinityPotential_of_deriv_neg hβ hlam hf₁ hdS₁,
    isLocalMax_salinityPotential_of_deriv_pos hβ hlam hf₂ hdS₂,
    isLocalMin_salinityPotential_of_deriv_neg hβ hlam hf₃ hdS₃⟩

/-- **Fold-curve classification for `salinityField` ($\Delta(\theta, P) = 0$ and $0 < r(\theta)$):**
for $\beta > 0$ and $\lambda \neq 0$, there are exactly two distinct equilibria: one nondegenerate
fold root $S_{\mathrm{sn}}$ (`deriv = 0`, `deriv (deriv _) ≠ 0`) and one simple linearly stable
root $S_{\mathrm{st}}$ (`deriv < 0`, local minimum of `salinityPotential`). -/
theorem salinityField_fold_of_discriminant_eq_zero {β lam θ P : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hΔ : salinityDiscriminant β lam θ P = 0) (hr : 0 < depressedLinearCoeff β θ) :
    let s_sn : ℝ := -3 * depressedConstCoeff β lam θ P / (2 * depressedLinearCoeff β θ)
    let S_sn : ℝ := unshiftedSalinity lam θ s_sn
    let S_st : ℝ := unshiftedSalinity lam θ (-2 * s_sn)
    S_sn ≠ S_st ∧ salinityField β lam θ P S_sn = 0 ∧
      deriv (salinityField β lam θ P) S_sn = 0 ∧
      deriv (deriv (salinityField β lam θ P)) S_sn ≠ 0 ∧
      salinityField β lam θ P S_st = 0 ∧
      deriv (salinityField β lam θ P) S_st < 0 ∧
      IsLocalMin (salinityPotential β lam θ P) S_st ∧
      {S : ℝ | salinityField β lam θ P S = 0} = {S_sn, S_st} ∧
      {S : ℝ | salinityField β lam θ P S = 0}.ncard = 2 := by
  intro s_sn S_sn S_st
  obtain ⟨hs_ne, hz1, hd1, hdd_ne, hz2, hd2, hset, hcard⟩ :=
    depressedSalinityField_fold_of_discriminant_eq_zero hβ hlam hΔ hr
  have hS_ne : S_sn ≠ S_st := by
    intro heq
    apply hs_ne
    simp only [S_sn, S_st, unshiftedSalinity_apply] at heq
    linarith
  have hzf1 : salinityField β lam θ P S_sn = 0 :=
    (depressedSalinityField_eq_zero_iff_salinity hlam β θ P s_sn).mp hz1
  have hzf2 : salinityField β lam θ P S_st = 0 :=
    (depressedSalinityField_eq_zero_iff_salinity hlam β θ P (-2 * s_sn)).mp hz2
  have hdf2 : deriv (salinityField β lam θ P) S_st < 0 := by
    rwa [show S_st = unshiftedSalinity lam θ (-2 * s_sn) from rfl,
      deriv_salinityField_unshiftedSalinity hlam]
  refine ⟨hS_ne, hzf1,
    by rw [show S_sn = unshiftedSalinity lam θ s_sn from rfl,
      deriv_salinityField_unshiftedSalinity hlam, hd1],
    by rw [show S_sn = unshiftedSalinity lam θ s_sn from rfl,
      deriv_deriv_salinityField_unshiftedSalinity hlam]; exact hdd_ne,
    hzf2, hdf2, isLocalMin_salinityPotential_of_deriv_neg hβ hlam hzf2 hdf2, ?_, ?_⟩
  · rw [zeroSet_salinityField_eq_image_unshifted hlam, hset, Set.image_insert_eq,
      Set.image_singleton]
  · rwa [ncard_salinityField_eq_zero_eq_ncard_depressed hlam]

/-- **Cusp-origin classification for `salinityField`:** when $\Delta(\theta, P) = 0$ and
$r(\theta) \le 0$ ($\beta > 0$, $\lambda \neq 0$), both depressed coefficients vanish and the unique
equilibrium is $S = \frac{2\theta}{3\lambda}$. -/
theorem salinityField_cuspOrigin_of_discriminant_eq_zero_of_nonpos {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hΔ : salinityDiscriminant β lam θ P = 0)
    (hr : depressedLinearCoeff β θ ≤ 0) :
    depressedConstCoeff β lam θ P = 0 ∧ depressedLinearCoeff β θ = 0 ∧
      {S : ℝ | salinityField β lam θ P S = 0} = {2 * θ / (3 * lam)} := by
  obtain ⟨hh0, hr0, hset⟩ :=
    depressedSalinityField_cuspOrigin_of_discriminant_eq_zero_of_nonpos hβ hlam hΔ hr
  refine ⟨hh0, hr0, ?_⟩
  rw [zeroSet_salinityField_eq_image_unshifted hlam, hset, Set.image_singleton,
    unshiftedSalinity_apply, zero_add]

/-- Finiteness of `{S | salinityField β lam θ P S = 0}` ($\beta > 0$, $\lambda \neq 0$). -/
theorem finite_salinityField_eq_zero {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) (θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.Finite := by
  rw [zeroSet_salinityField_eq_image_unshifted hlam]
  exact (finite_depressedSalinityField_eq_zero hβ hlam θ P).image _

/-- Exact characterization of cardinality `1` for `{S | salinityField β lam θ P S = 0}`
when $\beta > 0$ and $\lambda \neq 0$. -/
theorem ncard_salinityField_eq_zero_eq_one_iff {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard = 1 ↔
      salinityDiscriminant β lam θ P < 0 ∨
        (depressedConstCoeff β lam θ P = 0 ∧ depressedLinearCoeff β θ = 0) := by
  rw [ncard_salinityField_eq_zero_eq_ncard_depressed hlam]
  exact ncard_depressedSalinityField_eq_zero_eq_one_iff hβ hlam θ P

/-- Exact characterization of cardinality `2` for `{S | salinityField β lam θ P S = 0}`
when $\beta > 0$ and $\lambda \neq 0$. -/
theorem ncard_salinityField_eq_zero_eq_two_iff {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard = 2 ↔
      salinityDiscriminant β lam θ P = 0 ∧ 0 < depressedLinearCoeff β θ := by
  rw [ncard_salinityField_eq_zero_eq_ncard_depressed hlam]
  exact ncard_depressedSalinityField_eq_zero_eq_two_iff hβ hlam θ P

/-- Exact characterization of cardinality `3` for `{S | salinityField β lam θ P S = 0}`
when $\beta > 0$ and $\lambda \neq 0$. -/
theorem ncard_salinityField_eq_zero_eq_three_iff {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (θ P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard = 3 ↔
      0 < salinityDiscriminant β lam θ P := by
  rw [ncard_salinityField_eq_zero_eq_ncard_depressed hlam]
  exact ncard_depressedSalinityField_eq_zero_eq_three_iff hβ hlam θ P

/-- Above the cusp temperature threshold ($\theta_{\mathrm{cusp}} \le \theta$), `salinityField`
admits exactly three equilibria if and only if $P$ lies strictly inside the fold pleat
$(P_-(\theta), P_+(\theta))$ ($\beta > 0$, $\lambda > 0$). -/
theorem ncard_salinityField_eq_zero_eq_three_iff_mem_Ioo {β lam θ : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ : cuspTheta β ≤ θ) (P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard = 3 ↔
      P ∈ Set.Ioo (lowerFoldFlux β lam θ) (upperFoldFlux β lam θ) := by
  rw [ncard_salinityField_eq_zero_eq_three_iff hβ hlam.ne' θ P,
    salinityDiscriminant_pos_iff_mem_Ioo_foldFlux hβ hlam hθ P]

/-- Strictly above the cusp temperature threshold ($\theta_{\mathrm{cusp}} < \theta$),
`salinityField` admits exactly two equilibria if and only if $P$ equals `lowerFoldFlux` or
`upperFoldFlux` ($\beta > 0$, $\lambda > 0$). -/
theorem ncard_salinityField_eq_zero_eq_two_iff_eq_foldFlux {β lam θ : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ : cuspTheta β < θ) (P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard = 2 ↔
      P = lowerFoldFlux β lam θ ∨ P = upperFoldFlux β lam θ := by
  have hθ_pos : 0 < θ := (cuspTheta_pos hβ).trans hθ
  have hr : 0 < depressedLinearCoeff β θ := by
    rw [depressedLinearCoeff_pos_iff hβ, abs_of_pos hθ_pos]
    exact hθ
  rw [ncard_salinityField_eq_zero_eq_two_iff hβ hlam.ne' θ P,
    salinityDiscriminant_eq_zero_iff_foldFlux hβ hlam.ne' hθ.le P]
  exact and_iff_left hr

/-- Below the cusp temperature threshold ($|\theta| < \theta_{\mathrm{cusp}}$), `salinityField`
admits a unique real equilibrium (`ncard = 1`) for every $P \in \mathbb{R}$ ($\beta > 0$,
$\lambda \neq 0$). -/
theorem ncard_salinityField_eq_zero_eq_one_of_abs_lt_cuspTheta {β lam : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) {θ : ℝ} (hθ : |θ| < cuspTheta β) (P : ℝ) :
    {S : ℝ | salinityField β lam θ P S = 0}.ncard = 1 :=
  (ncard_salinityField_eq_zero_eq_one_iff hβ hlam θ P).mpr
    (Or.inl (salinityDiscriminant_neg_of_abs_lt_cuspTheta hβ hlam hθ P))

end Papers.arxiv_2602_11542

end

end
