module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Papers.arxiv_2608_24389.Preliminaries
public import Papers.arxiv_2608_24389.Constants
public import Papers.arxiv_2608_24389.GroundState
public import Papers.arxiv_2608_24389.Criticality

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign Properties, Balancing, and Improved Critical Hardy Inequalities

Formalization of Theorem 3.5 (`\label{theorem: sign}`, parts (a)–(c)), Section 3.1 definitions
($l_{k, p}$, $I_{\alpha, p, \pm}(u)$, and $\mathcal{G}_{k, p}(u)$), Proposition 3.7
(`\label{proposition: extra term}`, `\eqref{equation: corrected inequality}`), Corollary 3.8
(second `\label{c.pnH}`, `\eqref{e.iHi}`), and the $\alpha = 1$ / strict-positivity remarks from
Bogdan, Dyda, and Szczukiewicz (*Critical fractional Hardy inequalities*, `arXiv:2608.24389`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Section 3.1 functionals**: `crossMoment` ($l_{k, p}$), `weightedLpPos` ($I_{\alpha, p, +}$),
  `weightedLpNeg` ($I_{\alpha, p, -}$), and `asymmetryTerm` ($\mathcal{G}_{k, p}$), together with
  `crossMoment_eq_zero_iff_isReducibleKernel`, `crossMoment_pos_iff_isIrreducibleKernel`,
  `asymmetryTerm_nonneg`, `asymmetryTerm_eq_zero_of_even`, `asymmetryTerm_pos_iff`, and
  `asymmetryTerm_eq_zero_iff`.
- **Theorem 3.5 (`\label{theorem: sign}`)**:
  - Part (a): `critHardyWeight_one_eq_zero` and `isCriticalHardyWeight_zero_of_alpha_one`.
  - Part (b): `critHardyWeight_reducible_properties`.
  - Part (c): `coeffPlus_add_mul_coeffMinus_eq` (balancing identity),
    `existsUnique_balanced_param_of_irreducible`, and
    `exists_balanced_critHardyWeight_of_irreducible`.
- **Proposition 3.7 (`\label{proposition: extra term}`)**:
  `isLUB_integral_critHardyWeight` and `sSup_integral_critHardyWeight`.
- **Corollary 3.8 (second `\label{c.pnH}`, `\eqref{e.iHi}`)**:
  `improved_critical_hardy_inequality` and `asymmetryTerm_le_sobolevBregmanForm_of_alpha_one`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 3 (`\label{theorem: sign}`, lines 553–571) and Section 4.3 (lines 1247–1303):
    `critHardyWeight_one_eq_zero`, `isCriticalHardyWeight_zero_of_alpha_one`,
    `critHardyWeight_reducible_properties`, `coeffPlus_add_mul_coeffMinus_eq`,
    `existsUnique_balanced_param_of_irreducible`,
    `exists_balanced_critHardyWeight_of_irreducible`.
  - Section 3.1 (lines 637–686) and Section 4.3 (lines 1305–1353):
    `crossMoment`, `weightedLpPos`, `weightedLpNeg`, `asymmetryTerm`,
    `isLUB_integral_critHardyWeight`, `sSup_integral_critHardyWeight`,
    `improved_critical_hardy_inequality`, `asymmetryTerm_le_sobolevBregmanForm_of_alpha_one`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Private algebraic helpers -/

private lemma holderConjugate_of_one_lt_bal {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) :=
  Real.holderConjugate_iff.mpr ⟨hp, by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [hp0, hp1]; ring⟩

private lemma holderConjugate_div_sub_one_bal {p q : ℝ} (hpq : p.HolderConjugate q) :
    p / (p - 1) = q := by
  have hinv := hpq.inv_add_inv_eq_one
  field_simp [hpq.ne_zero, hpq.symm.ne_zero, hpq.sub_one_ne_zero] at hinv ⊢; linarith

private lemma critBeta_div_bounds {α p : ℝ} (hα₀ : 0 < α) (hp : 1 < p) :
    -1 < (α - 1) / p ∧ (α - 1) / p < α := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp := critBeta_bounds hα₀ hp
  exact ⟨(lt_div_iff₀ hp0).mpr (by linarith [hbp.1]), (div_lt_iff₀ hp0).mpr (by linarith [hbp.2])⟩

private lemma young_gap_nonneg {p q a b : ℝ} (hpq : p.HolderConjugate q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / p + b / q - a ^ (1 / p) * b ^ (1 / q) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hpq.pos.le)
    (inv_nonneg.mpr hpq.symm.pos.le) ha hb hpq.inv_add_inv_eq_one
  rw [one_div, one_div, div_eq_inv_mul, div_eq_inv_mul]; linarith

private lemma young_gap_pos_iff {p q a b : ℝ} (hpq : p.HolderConjugate q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a / p + b / q - a ^ (1 / p) * b ^ (1 / q) ↔ a ≠ b := by
  have h := Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (inv_pos.mpr hpq.pos)
    (inv_pos.mpr hpq.symm.pos) ha hb hpq.inv_add_inv_eq_one
  rw [one_div, one_div, div_eq_inv_mul, div_eq_inv_mul, sub_pos]; exact h

private lemma young_gap_self {p q a : ℝ} (hpq : p.HolderConjugate q) (ha : 0 ≤ a) :
    a / p + a / q - a ^ (1 / p) * a ^ (1 / q) = 0 := by
  by_contra hne
  exact (young_gap_pos_iff hpq ha ha).mp
    (lt_of_le_of_ne (young_gap_nonneg hpq ha ha) (Ne.symm hne)) rfl

/-! ### Section 3.1: cross-sign moments, weighted half-line norms, and asymmetry term -/

/-- The cross-sign moment `l_{k, p} := ∫ t in Ioi 0, t ^ ((α - 1) / p) * (k 1 (-t)).toReal`. -/
noncomputable def crossMoment (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / p) * (k 1 (-t)).toReal

/-- Defining formula for `crossMoment`. -/
theorem crossMoment_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) :
    crossMoment α k p = ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / p) * (k 1 (-t)).toReal := rfl

/-- Nonnegativity of `crossMoment α k p`. -/
theorem crossMoment_nonneg (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) : 0 ≤ crossMoment α k p :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg

/-- For `0 < α`, `1 < p`, and `k ∈ K_\alpha`, `crossMoment α k p = 0` if and only if `k` is
reducible. -/
theorem crossMoment_eq_zero_iff_isReducibleKernel {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hp : 1 < p) :
    crossMoment α k p = 0 ↔ IsReducibleKernel α k := by
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt_bal hp
  have hbq := critBeta_div_bounds hα₀ hpq.symm.lt
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((α - 1) / q) * (k (-1) t).toReal)
      (Ioi (0 : ℝ)) volume := integrableOn_rpow_mul_kernel_neg_one hbq.1 hbq.2
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ ((α - 1) / q) * (k (-1) t).toReal :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg
  rw [crossMoment_def, ← integral_Ioi_rpow_div_conj_kernel_neg_one_eq hpq.symm,
    integral_eq_zero_iff_of_nonneg_ae hnn hint, isReducibleKernel_iff]
  refine ⟨fun hae ↦ ?_, fun hae ↦ hae.mono fun _ ht ↦ by simp [ht]⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht hpos
  have htr : (k (-1) t).toReal = 0 :=
    (mul_eq_zero.mp ht).resolve_left (Real.rpow_pos_of_pos hpos _).ne'
  rw [← IsHomogKernel.ofReal_toReal_of_ne (α := α) (k := k) (by linarith [mem_Ioi.mp hpos]),
    htr, ENNReal.ofReal_zero]

/-- For `0 < α`, `1 < p`, and `k ∈ K_\alpha`, `0 < crossMoment α k p` if and only if `k` is
irreducible. -/
theorem crossMoment_pos_iff_isIrreducibleKernel {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hp : 1 < p) :
    0 < crossMoment α k p ↔ IsIrreducibleKernel α k := by
  rw [lt_iff_le_and_ne, and_iff_right (crossMoment_nonneg α k p), ne_comm, ne_eq,
    isIrreducibleKernel_iff, crossMoment_eq_zero_iff_isReducibleKernel hα₀ hp]

/-- The positive half-line weighted `L^p` norm
`I_{\alpha, p, +}(u) := ∫_0^∞ |u(x)|^p |x|^{-\alpha} dx`. -/
noncomputable def weightedLpPos (α p : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), |u x| ^ p * |x| ^ (-α)

/-- Defining formula for `weightedLpPos`. -/
theorem weightedLpPos_def (α p : ℝ) (u : ℝ → ℝ) :
    weightedLpPos α p u = ∫ x in Ioi (0 : ℝ), |u x| ^ p * |x| ^ (-α) := rfl

/-- Nonnegativity of `weightedLpPos α p u`. -/
theorem weightedLpPos_nonneg (α p : ℝ) (u : ℝ → ℝ) : 0 ≤ weightedLpPos α p u :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The negative half-line weighted `L^p` norm
`I_{\alpha, p, -}(u) := ∫_{-∞}^0 |u(x)|^p |x|^{-\alpha} dx`. -/
noncomputable def weightedLpNeg (α p : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in Iio (0 : ℝ), |u x| ^ p * |x| ^ (-α)

/-- Defining formula for `weightedLpNeg`. -/
theorem weightedLpNeg_def (α p : ℝ) (u : ℝ → ℝ) :
    weightedLpNeg α p u = ∫ x in Iio (0 : ℝ), |u x| ^ p * |x| ^ (-α) := rfl

/-- Nonnegativity of `weightedLpNeg α p u`. -/
theorem weightedLpNeg_nonneg (α p : ℝ) (u : ℝ → ℝ) : 0 ≤ weightedLpNeg α p u :=
  setIntegral_nonneg measurableSet_Iio fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- For an even function `u`, `weightedLpNeg α p u = weightedLpPos α p u`. -/
theorem weightedLpNeg_eq_weightedLpPos_of_even (α p : ℝ) {u : ℝ → ℝ} (hu : ∀ x, u (-x) = u x) :
    weightedLpNeg α p u = weightedLpPos α p u := by
  rw [weightedLpNeg_def, weightedLpPos_def]
  have hneg := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (Iio (0 : ℝ)).indicator (fun y ↦ |u y| ^ p * |y| ^ (-α)) x) (-1)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hneg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr (mem_Ioi.mp hx))),
      Set.indicator_of_mem hx, hu x, abs_neg]
  · rw [Set.indicator_of_notMem (fun h ↦ hx (mem_Ioi.mpr (neg_lt_zero.mp (mem_Iio.mp h)))),
      Set.indicator_of_notMem hx]

/-- The nonnegative asymmetry functional `\mathcal{G}_{k, p}(u)` measuring the gain from
optimizing the asymmetry parameter `s > 0` in `critHardyWeight α k p s`. -/
noncomputable def asymmetryTerm (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (u : ℝ → ℝ) : ℝ :=
  let q := p / (p - 1)
  let lp := crossMoment α k p
  let lq := crossMoment α k q
  let Ip := weightedLpPos α p u
  let Im := weightedLpNeg α p u
  lq * (Ip / p + Im / q - Ip ^ (1 / p) * Im ^ (1 / q)) +
    lp * (Ip / q + Im / p - Ip ^ (1 / q) * Im ^ (1 / p))

/-- Defining formula for `asymmetryTerm`. -/
theorem asymmetryTerm_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (u : ℝ → ℝ) :
    asymmetryTerm α k p u =
      crossMoment α k (p / (p - 1)) *
        (weightedLpPos α p u / p + weightedLpNeg α p u / (p / (p - 1)) -
          weightedLpPos α p u ^ (1 / p) * weightedLpNeg α p u ^ (1 / (p / (p - 1)))) +
      crossMoment α k p *
        (weightedLpPos α p u / (p / (p - 1)) + weightedLpNeg α p u / p -
          weightedLpPos α p u ^ (1 / (p / (p - 1))) * weightedLpNeg α p u ^ (1 / p)) := rfl

/-- Expression for `asymmetryTerm` in terms of an explicit conjugate exponent `q`. -/
theorem asymmetryTerm_eq {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} {p q : ℝ} (hpq : p.HolderConjugate q)
    (u : ℝ → ℝ) :
    asymmetryTerm α k p u =
      crossMoment α k q *
        (weightedLpPos α p u / p + weightedLpNeg α p u / q -
          weightedLpPos α p u ^ (1 / p) * weightedLpNeg α p u ^ (1 / q)) +
      crossMoment α k p *
        (weightedLpPos α p u / q + weightedLpNeg α p u / p -
          weightedLpPos α p u ^ (1 / q) * weightedLpNeg α p u ^ (1 / p)) := by
  rw [asymmetryTerm_def, holderConjugate_div_sub_one_bal hpq]

/-- Nonnegativity of `asymmetryTerm α k p u` for `1 < p`. -/
theorem asymmetryTerm_nonneg {α p : ℝ} (hp : 1 < p) (k : ℝ → ℝ → ℝ≥0∞) (u : ℝ → ℝ) :
    0 ≤ asymmetryTerm α k p u := by
  have hpq := holderConjugate_of_one_lt_bal hp
  rw [asymmetryTerm_eq hpq]
  exact add_nonneg
    (mul_nonneg (crossMoment_nonneg α k _)
      (young_gap_nonneg hpq (weightedLpPos_nonneg α p u) (weightedLpNeg_nonneg α p u)))
    (mul_nonneg (crossMoment_nonneg α k p)
      (young_gap_nonneg hpq.symm (weightedLpPos_nonneg α p u) (weightedLpNeg_nonneg α p u)))

/-- The asymmetry term vanishes for every even function `u`. -/
theorem asymmetryTerm_eq_zero_of_even {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} (hp : 1 < p) {u : ℝ → ℝ}
    (hu : ∀ x, u (-x) = u x) : asymmetryTerm α k p u = 0 := by
  have hpq := holderConjugate_of_one_lt_bal hp
  rw [asymmetryTerm_eq hpq, weightedLpNeg_eq_weightedLpPos_of_even α p hu,
    young_gap_self hpq (weightedLpPos_nonneg α p u),
    young_gap_self hpq.symm (weightedLpPos_nonneg α p u)]
  ring

/-- Strict positivity characterization of `asymmetryTerm`: for `0 < α`, `1 < p`, `k ∈ K_\alpha`,
and any `u : ℝ → ℝ`, `0 < asymmetryTerm α k p u` if and only if
`weightedLpPos α p u ≠ weightedLpNeg α p u` and `k` is irreducible. -/
theorem asymmetryTerm_pos_iff {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hp : 1 < p) (u : ℝ → ℝ) :
    0 < asymmetryTerm α k p u ↔
      weightedLpPos α p u ≠ weightedLpNeg α p u ∧ IsIrreducibleKernel α k := by
  have hpq := holderConjugate_of_one_lt_bal hp
  rw [asymmetryTerm_eq hpq]
  have hIp_nn := weightedLpPos_nonneg α p u
  have hIm_nn := weightedLpNeg_nonneg α p u
  have hlp_pos := crossMoment_pos_iff_isIrreducibleKernel (α := α) (k := k) hα₀ hp
  have hlq_pos := crossMoment_pos_iff_isIrreducibleKernel (α := α) (k := k) hα₀ hpq.symm.lt
  have hg1_pos := young_gap_pos_iff hpq hIp_nn hIm_nn
  have hg2_pos := young_gap_pos_iff hpq.symm hIp_nn hIm_nn
  refine ⟨fun hpos ↦ ?_, fun ⟨hne, hirr⟩ ↦
    add_pos (mul_pos (hlq_pos.mpr hirr) (hg1_pos.mpr hne))
      (mul_pos (hlp_pos.mpr hirr) (hg2_pos.mpr hne))⟩
  by_contra hnot; rw [not_and_or, not_not] at hnot
  rcases hnot with heq | hnotirr
  · rw [heq, young_gap_self hpq hIm_nn, young_gap_self hpq.symm hIm_nn] at hpos; linarith
  · have hred : IsReducibleKernel α k := not_not.mp hnotirr
    have hlp0 := (crossMoment_eq_zero_iff_isReducibleKernel (α := α) (k := k) hα₀ hp).mpr hred
    have hlq0 :=
      (crossMoment_eq_zero_iff_isReducibleKernel (α := α) (k := k) hα₀ hpq.symm.lt).mpr hred
    rw [hlp0, hlq0] at hpos; linarith

/-- Vanishing characterization of `\mathcal{G}_{k, p}(u)`: `asymmetryTerm α k p u = 0` if and only
if `weightedLpPos α p u = weightedLpNeg α p u` or `k` is reducible. -/
theorem asymmetryTerm_eq_zero_iff {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hp : 1 < p) (u : ℝ → ℝ) :
    asymmetryTerm α k p u = 0 ↔
      weightedLpPos α p u = weightedLpNeg α p u ∨ IsReducibleKernel α k := by
  have hnn := asymmetryTerm_nonneg (α := α) hp k u
  rw [show asymmetryTerm α k p u = 0 ↔ ¬ 0 < asymmetryTerm α k p u from
      ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩,
    asymmetryTerm_pos_iff hα₀ hp u, not_and_or, not_not, isIrreducibleKernel_iff, not_not]

/-! ### Private coefficient expansions for `β = α - 1` -/

private lemma coeffPlus_crit_eq {α p q : ℝ} {k : ℝ → ℝ → ℝ≥0∞} (hpq : p.HolderConjugate q)
    (s : ℝ) :
    coeffPlus α k p s (α - 1) =
      gammaPlus α k ((α - 1) / p) + (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
        p⁻¹ * s ^ (1 / q) * crossMoment α k q - q⁻¹ * s ^ (1 / p) * crossMoment α k p := by
  rw [coeffPlus_eq hpq, constPlus_def, constPlus_def, gammaPlus_div_conj hpq, ← crossMoment_def,
    ← crossMoment_def]
  linear_combination
    (gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) * hpq.inv_add_inv_eq_one

private lemma coeffMinus_crit_eq {α p q s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hpq : p.HolderConjugate q) (hs : 0 < s) :
    coeffMinus α k p s (α - 1) =
      gammaMinus α k ((α - 1) / p) + (∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) -
        p⁻¹ * s ^ (-(1 / q)) * crossMoment α k p -
          q⁻¹ * s ^ (-(1 / p)) * crossMoment α k q := by
  rw [coeffMinus_eq hpq, constMinus_def, constMinus_def, gammaMinus_div_conj hpq,
    integral_Ioi_rpow_div_conj_kernel_neg_one_eq hpq.symm,
    integral_Ioi_rpow_div_conj_kernel_neg_one_eq hpq, ← crossMoment_def, ← crossMoment_def,
    ← Real.rpow_neg hs.le, ← Real.rpow_neg hs.le]
  linear_combination
    (gammaMinus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) *
      hpq.inv_add_inv_eq_one

/-! ### Theorem 3.5 (a) and (b): the `α = 1` and reducible cases -/

/-- When `α = 1` and `s = 1`, the critical Hardy weight `critHardyWeight 1 k p 1` vanishes
identically. -/
theorem critHardyWeight_one_eq_zero (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) :
    critHardyWeight 1 k p 1 = fun _ ↦ 0 := by
  have hcp : constPlus 1 k 1 0 = 0 := by simp [constPlus_def, gammaPlus_zero_exp]
  have hcm : constMinus 1 k 1 0 = 0 := by simp [constMinus_def, gammaMinus_zero_exp]
  ext x; simp [critHardyWeight_def, hardyWeight_def, coeffPlus_def, coeffMinus_def, hcp, hcm]

/-- For `k ∈ K_1` and `1 < p`, the zero weight is a critical `(k, p)`-Hardy weight. -/
theorem isCriticalHardyWeight_zero_of_alpha_one {p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel 1 k]
    (hp : 1 < p) : IsCriticalHardyWeight k p (fun _ ↦ 0) := by
  rw [← critHardyWeight_one_eq_zero k p]
  exact isCriticalHardyWeight_critHardyWeight zero_lt_one one_lt_two hp zero_lt_one

private lemma integral_Ioi_rpow_kernel_neg_one_of_reducible {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    (hred : IsReducibleKernel α k) (ρ : ℝ) :
    ∫ t in Ioi (0 : ℝ), t ^ ρ * (k (-1) t).toReal = 0 := by
  rw [setIntegral_congr_ae measurableSet_Ioi (g := fun _ ↦ (0 : ℝ))
    ((ae_restrict_iff' measurableSet_Ioi).mp (hred.mono fun _ ht ↦ by simp [ht])), integral_zero]

private lemma integral_Ioi_rpow_kernel_one_neg_of_reducible {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hred : IsReducibleKernel α k) (ρ : ℝ) :
    ∫ t in Ioi (0 : ℝ), t ^ ρ * (k 1 (-t)).toReal = 0 := by
  have h := integral_Ioi_rpow_mul_kernel_neg_one_eq (α := α) (ρ := α - 1 - ρ) (k := k)
  rw [sub_sub_cancel] at h
  rw [← h, integral_Ioi_rpow_kernel_neg_one_of_reducible hred]

private lemma coeffPlus_crit_of_isReducibleKernel {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hp : 1 < p) (hred : IsReducibleKernel α k) (s : ℝ) :
    coeffPlus α k p s (α - 1) = gammaPlus α k ((α - 1) / p) := by
  have h0 : ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal = 0 := by
    simpa using integral_Ioi_rpow_kernel_one_neg_of_reducible (α := α) (k := k) hred 0
  rw [coeffPlus_crit_eq (holderConjugate_of_one_lt_bal hp), h0, crossMoment_def, crossMoment_def,
    integral_Ioi_rpow_kernel_one_neg_of_reducible hred,
    integral_Ioi_rpow_kernel_one_neg_of_reducible hred]; ring

private lemma coeffMinus_crit_of_isReducibleKernel {α p s : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hp : 1 < p) (hred : IsReducibleKernel α k) (hs : 0 < s) :
    coeffMinus α k p s (α - 1) = gammaMinus α k ((α - 1) / p) := by
  have h0 : ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal = 0 := by
    simpa using integral_Ioi_rpow_kernel_neg_one_of_reducible (α := α) (k := k) hred 0
  rw [coeffMinus_crit_eq (holderConjugate_of_one_lt_bal hp) hs, h0, crossMoment_def,
    crossMoment_def, integral_Ioi_rpow_kernel_one_neg_of_reducible hred,
    integral_Ioi_rpow_kernel_one_neg_of_reducible hred]; ring

private lemma ae_zero_of_pos_quadrant {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (h0 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), k 1 t = 0) :
    ∀ᵐ xy ∂(volume.prod volume), 0 < xy.1 → 0 < xy.2 → k xy.1 xy.2 = 0 := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ t < 1 ∧ k 1 t ≠ 0}
  have hS_vol : volume S = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h0; simpa [S, not_imp, and_assoc] using h0
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ k p.1 p.2 ≠ 0}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        ((IsHomogKernel.measurable (α := α) (k := k)) (measurableSet_singleton 0)).compl)
  have hA_vol : (volume.prod volume) A = 0 := by
    rw [Measure.measure_prod_null hA_meas]
    refine Eventually.of_forall fun x ↦ ?_; change volume {y : ℝ | (x, y) ∈ A} = 0
    rcases le_or_gt x 0 with hx | hx
    · rw [show {y : ℝ | (x, y) ∈ A} = ∅ by
        ext y; simp only [A, mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, _⟩
        linarith, measure_empty]
    · have hrpow : ENNReal.ofReal (x ^ (-α - 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'
      have hset : {y : ℝ | (x, y) ∈ A} = (fun y ↦ x⁻¹ * y) ⁻¹' S := by
        ext y; simp only [A, S, mem_preimage, mem_ofPred_eq]
        rw [IsHomogKernel.homog_one (α := α) (k := k) hx y, div_eq_inv_mul]
        have hpos : 0 < y ↔ 0 < x⁻¹ * y := (mul_pos_iff_of_pos_left (inv_pos.mpr hx)).symm
        have hlt : y < x ↔ x⁻¹ * y < 1 := by
          rw [← inv_mul_cancel₀ hx.ne', mul_lt_mul_iff_right₀ (inv_pos.mpr hx)]
        exact ⟨fun ⟨h1, h2, hk⟩ ↦ ⟨hpos.mp h1, hlt.mp h2, fun h ↦ hk (by rw [h, mul_zero])⟩,
          fun ⟨h1, h2, hk⟩ ↦ ⟨hpos.mpr h1, hlt.mpr h2, mul_ne_zero hrpow hk⟩⟩
      rw [hset, Real.volume_preimage_mul_left (inv_ne_zero hx.ne'), hS_vol, mul_zero]
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ k p.1 p.2 ≠ 0}
  have hB_vol : (volume.prod volume) B = 0 := by
    have hB_eq : B = Prod.swap ⁻¹' A := by
      ext p; simp only [A, B, mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq]
      rw [IsHomogKernel.symm (α := α) (k := k) p.2 p.1]
    rw [hB_eq, Measure.measurePreserving_swap.measure_preimage hA_meas.nullMeasurableSet, hA_vol]
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hD_vol : (volume.prod volume) D = 0 := by
    rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine Eventually.of_forall fun x ↦ ?_; change volume {y : ℝ | (x, y) ∈ D} = 0
    rw [show {y : ℝ | (x, y) ∈ D} = {x} by ext y; simp [D, eq_comm], Real.volume_singleton]
  have hnotA : ∀ᵐ xy ∂(volume.prod volume), xy ∉ A := by rw [ae_iff]; simpa using hA_vol
  have hnotB : ∀ᵐ xy ∂(volume.prod volume), xy ∉ B := by rw [ae_iff]; simpa using hB_vol
  have hnotD : ∀ᵐ xy ∂(volume.prod volume), xy ∉ D := by rw [ae_iff]; simpa using hD_vol
  filter_upwards [hnotA, hnotB, hnotD] with xy hnA hnB hnD hx hy
  rcases (show xy.1 ≠ xy.2 from hnD).lt_or_gt with hlt | hgt
  · by_contra hne; exact hnB ⟨hx, hlt, hne⟩
  · by_contra hne; exact hnA ⟨hy, hgt, hne⟩

private lemma ae_zero_unit_of_gammaPlus_eq_zero {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) (hp : 1 < p)
    (hgp : gammaPlus α k ((α - 1) / p) = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), k 1 t = 0 := by
  set ρ := (α - 1) / p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hρ := critBeta_div_bounds hα₀ hp
  have hmul_pos : 0 < ρ * (α - 1 - ρ) := by
    have hfac : ρ * (α - 1 - ρ) = (α - 1) ^ 2 * (p - 1) / p ^ 2 := by
      dsimp [ρ]; field_simp [hp0.ne']
    rw [hfac]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα₁)) (sub_pos.mpr hp))
      (sq_pos_of_pos hp0)
  have hfac_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) := fun t ht ↦ by
    rcases mul_pos_iff.mp hmul_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 h1))
        (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 h2))
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht.1 ht.2 h1))
        (sub_neg.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht.1 ht.2 h2))
  have hint := integrableOn_gammaPlus_integrand (k := k) hα₀ hα₂ hρ.1 hρ.2
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      mul_nonneg (hfac_pos t ht).le ENNReal.toReal_nonneg
  rw [gammaPlus_def, integral_eq_zero_iff_of_nonneg_ae hnn hint] at hgp
  filter_upwards [hgp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have htr : (k 1 t).toReal = 0 := (mul_eq_zero.mp ht).resolve_left (hfac_pos t hmem).ne'
  rw [← IsHomogKernel.ofReal_toReal_of_ne (α := α) (k := k) hmem.2.ne', htr, ENNReal.ofReal_zero]

/-- If `0 < α < 2`, `α ≠ 1`, `1 < p`, and `k ∈ K_\alpha` is reducible and not zero a.e., then
`critHardyWeight α k p s` is independent of `s > 0`, nonnegative everywhere, and strictly
positive on `(0, ∞)` or strictly positive on `(-∞, 0)`. -/
theorem critHardyWeight_reducible_properties {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) (hp : 1 < p) (hred : IsReducibleKernel α k)
    (hnz : ¬ ∀ᵐ xy ∂(volume.prod volume), k xy.1 xy.2 = 0) :
    (∀ s₁ s₂, 0 < s₁ → 0 < s₂ → critHardyWeight α k p s₁ = critHardyWeight α k p s₂) ∧
    (∀ s x, 0 < s → 0 ≤ critHardyWeight α k p s x) ∧
    ((∀ s x, 0 < s → 0 < x → 0 < critHardyWeight α k p s x) ∨
      (∀ s x, 0 < s → x < 0 → 0 < critHardyWeight α k p s x)) := by
  have hgp_nn := gammaPlus_nonneg_of_eq (α := α) hp.le k
  have hgm_nn := gammaMinus_nonneg_of_eq (α := α) hp.le k
  have hindep : ∀ s₁ s₂, 0 < s₁ → 0 < s₂ → critHardyWeight α k p s₁ = critHardyWeight α k p s₂ := by
    intro s₁ s₂ hs₁ hs₂; ext x
    simp only [critHardyWeight_def, hardyWeight_def, coeffPlus_crit_of_isReducibleKernel hp hred,
      coeffMinus_crit_of_isReducibleKernel hp hred hs₁,
      coeffMinus_crit_of_isReducibleKernel hp hred hs₂]
  have hnonneg : ∀ s x, 0 < s → 0 ≤ critHardyWeight α k p s x := by
    intro s x hs
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [critHardyWeight_of_neg _ _ _ _ hx, coeffMinus_crit_of_isReducibleKernel hp hred hs]
      exact mul_nonneg (Real.rpow_nonneg (neg_pos.mpr hx).le _) hgm_nn
    · rw [critHardyWeight_zero]
    · rw [critHardyWeight_of_pos _ _ _ _ hx, coeffPlus_crit_of_isReducibleKernel hp hred]
      exact mul_nonneg (Real.rpow_nonneg hx.le _) hgp_nn
  have hor : 0 < gammaPlus α k ((α - 1) / p) ∨ 0 < gammaMinus α k ((α - 1) / p) := by
    by_contra hnot; push Not at hnot
    have hpos_ae := ae_zero_of_pos_quadrant (α := α) (k := k)
      (ae_zero_unit_of_gammaPlus_eq_zero hα₀ hα₂ hα₁ hp (le_antisymm hnot.1 hgp_nn))
    have hneg_ae : ∀ᵐ xy ∂(volume.prod volume), xy.1 < 0 → xy.2 < 0 → k xy.1 xy.2 = 0 := by
      let k' : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ k (-x) (-y)
      have : IsHomogKernel α k' := isHomogKernel_reflect
      have hk'_ae := ae_zero_of_pos_quadrant (α := α) (k := k')
        (ae_zero_unit_of_gammaPlus_eq_zero hα₀ hα₂ hα₁ hp
          (by simpa [gammaMinus_eq_gammaPlus_reflect] using le_antisymm hnot.2 hgm_nn))
      have hmp1 : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
        ⟨measurable_neg, by
          simpa [neg_one_mul] using Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)⟩
      exact ((hmp1.prod hmp1).quasiMeasurePreserving.ae hk'_ae).mono fun xy h hx hy ↦ by
        simpa [k'] using h (neg_pos.mpr hx) (neg_pos.mpr hy)
    have hcross_ae : ∀ᵐ xy ∂(volume.prod volume), xy.1 * xy.2 < 0 → k xy.1 xy.2 = 0 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 < 0} :=
        measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
      have h := (ae_restrict_iff' hm).mp (isReducibleKernel_iff_ae_mul_neg.mp hred)
      rwa [Measure.volume_eq_prod ℝ ℝ] at h
    have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    have hne_prod : ∀ᵐ xy : ℝ × ℝ ∂(volume.prod volume), xy.1 ≠ 0 ∧ xy.2 ≠ 0 :=
      (Measure.quasiMeasurePreserving_fst.ae hne0).and (Measure.quasiMeasurePreserving_snd.ae hne0)
    refine hnz ?_
    filter_upwards [hpos_ae, hneg_ae, hcross_ae, hne_prod] with xy hpp hnn' hcr ⟨hx, hy⟩
    rcases hx.lt_or_gt with hx' | hx' <;> rcases hy.lt_or_gt with hy' | hy'
    · exact hnn' hx' hy'
    · exact hcr (mul_neg_of_neg_of_pos hx' hy')
    · exact hcr (mul_neg_of_pos_of_neg hx' hy')
    · exact hpp hx' hy'
  refine ⟨hindep, hnonneg, hor.imp (fun hpos s x hs hx ↦ ?_) (fun hpos s x hs hx ↦ ?_)⟩
  · rw [critHardyWeight_of_pos _ _ _ _ hx, coeffPlus_crit_of_isReducibleKernel hp hred]
    exact mul_pos (Real.rpow_pos_of_pos hx _) hpos
  · rw [critHardyWeight_of_neg _ _ _ _ hx, coeffMinus_crit_of_isReducibleKernel hp hred hs]
    exact mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) _) hpos

/-! ### Theorem 3.5 (c): balancing identity, unique balancing parameter, and positivity -/

private lemma balancing_integrand_pointwise {α p q s t : ℝ} (hpq : p.HolderConjugate q)
    (hs : 0 < s) (ht : 0 < t) (c : ℝ) :
    (c + s * (t ^ (α - 1) * c) - s ^ (1 / p) * (t ^ ((α - 1) / p) * c) -
      s ^ (1 / q) * (t ^ ((α - 1) / q) * c)) =
    (1 - (s * t ^ (α - 1)) ^ (1 / p)) * (1 - (s * t ^ (α - 1)) ^ (1 / q)) * c := by
  have hst : 0 < s * t ^ (α - 1) := mul_pos hs (Real.rpow_pos_of_pos ht _)
  have hp_exp : (s * t ^ (α - 1)) ^ (1 / p) = s ^ (1 / p) * t ^ ((α - 1) / p) := by
    rw [Real.mul_rpow hs.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le, mul_one_div]
  have hq_exp : (s * t ^ (α - 1)) ^ (1 / q) = s ^ (1 / q) * t ^ ((α - 1) / q) := by
    rw [Real.mul_rpow hs.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le, mul_one_div]
  have hprod : (s * t ^ (α - 1)) ^ (1 / p) * (s * t ^ (α - 1)) ^ (1 / q) = s * t ^ (α - 1) := by
    rw [← Real.rpow_add hst, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  linear_combination -c * hprod + c * hp_exp + c * hq_exp

private lemma integrableOn_balancing_terms {α p q s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hpq : p.HolderConjugate q) :
    IntegrableOn (fun t : ℝ ↦ (k 1 (-t)).toReal) (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun t : ℝ ↦ s * (t ^ (α - 1) * (k 1 (-t)).toReal)) (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun t : ℝ ↦ s ^ (1 / p) * (t ^ ((α - 1) / p) * (k 1 (-t)).toReal))
      (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun t : ℝ ↦ s ^ (1 / q) * (t ^ ((α - 1) / q) * (k 1 (-t)).toReal))
      (Ioi (0 : ℝ)) volume := by
  have hbp := critBeta_div_bounds hα₀ hpq.lt
  have hbq := critBeta_div_bounds hα₀ hpq.symm.lt
  exact ⟨integrableOn_kernel_one_neg hα₀,
    (integrableOn_rpow_mul_kernel_one_neg (α := α) (ρ := α - 1)
      (by linarith) (by linarith)).const_mul s,
    (integrableOn_rpow_mul_kernel_one_neg (α := α) hbp.1 hbp.2).const_mul _,
    (integrableOn_rpow_mul_kernel_one_neg (α := α) hbq.1 hbq.2).const_mul _⟩

/-- Balancing identity for the critical Hardy weight coefficients: for `0 < α`, conjugate
exponents `p, q`, `0 < s`, and `k ∈ K_\alpha`,
`D_+(k, p, s, α - 1) + s * D_-(k, p, s, α - 1) =`
`γ_+(k, (α - 1)/p) + s * γ_-(k, (α - 1)/p) +`
`∫ t in Ioi 0, (1 - (s * t ^ (α - 1)) ^ (1 / p)) * (1 - (s * t ^ (α - 1)) ^ (1 / q)) * k(1, -t)`.
-/
theorem coeffPlus_add_mul_coeffMinus_eq {α p q s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hpq : p.HolderConjugate q) (hs : 0 < s) :
    coeffPlus α k p s (α - 1) + s * coeffMinus α k p s (α - 1) =
      gammaPlus α k ((α - 1) / p) + s * gammaMinus α k ((α - 1) / p) +
        ∫ t in Ioi (0 : ℝ),
          (1 - (s * t ^ (α - 1)) ^ (1 / p)) * (1 - (s * t ^ (α - 1)) ^ (1 / q)) *
            (k 1 (-t)).toReal := by
  have hs_p : s * s ^ (-(1 / q)) = s ^ (1 / p) := by
    calc s * s ^ (-(1 / q)) = s ^ (1 : ℝ) * s ^ (-(1 / q)) := by rw [Real.rpow_one]
      _ = s ^ (1 + -(1 / q)) := (Real.rpow_add hs _ _).symm
      _ = s ^ (1 / p) := by
          congr 1; rw [one_div, one_div]; linarith [hpq.inv_add_inv_eq_one]
  have hs_q : s * s ^ (-(1 / p)) = s ^ (1 / q) := by
    calc s * s ^ (-(1 / p)) = s ^ (1 : ℝ) * s ^ (-(1 / p)) := by rw [Real.rpow_one]
      _ = s ^ (1 + -(1 / p)) := (Real.rpow_add hs _ _).symm
      _ = s ^ (1 / q) := by
          congr 1; rw [one_div, one_div]; linarith [hpq.inv_add_inv_eq_one]
  have h_comb : coeffPlus α k p s (α - 1) + s * coeffMinus α k p s (α - 1) =
      gammaPlus α k ((α - 1) / p) + s * gammaMinus α k ((α - 1) / p) +
        ((∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) +
          s * (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal) -
          s ^ (1 / p) * (∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / p) * (k 1 (-t)).toReal) -
          s ^ (1 / q) * (∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / q) * (k 1 (-t)).toReal)) := by
    rw [coeffPlus_crit_eq hpq, coeffMinus_crit_eq hpq hs,
      integral_Ioi_kernel_neg_one_eq (α := α) (k := k), crossMoment_def, crossMoment_def]
    linear_combination
      -(p⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / p) * (k 1 (-t)).toReal) * hs_p -
      (q⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / q) * (k 1 (-t)).toReal) * hs_q -
      (s ^ (1 / p) * ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / p) * (k 1 (-t)).toReal) *
        hpq.inv_add_inv_eq_one -
      (s ^ (1 / q) * ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / q) * (k 1 (-t)).toReal) *
        hpq.inv_add_inv_eq_one
  obtain ⟨h1, h2, h3, h4⟩ := integrableOn_balancing_terms (k := k) (s := s) hα₀ hpq
  have h12 : IntegrableOn (fun t : ℝ ↦ (k 1 (-t)).toReal + s * (t ^ (α - 1) * (k 1 (-t)).toReal))
      (Ioi (0 : ℝ)) volume := h1.add h2
  have h123 : IntegrableOn (fun t : ℝ ↦ (k 1 (-t)).toReal + s * (t ^ (α - 1) * (k 1 (-t)).toReal) -
      s ^ (1 / p) * (t ^ ((α - 1) / p) * (k 1 (-t)).toReal)) (Ioi (0 : ℝ)) volume := h12.sub h3
  rw [h_comb]; congr 1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2, ← integral_sub h12 h3, ← integral_sub h123 h4]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    balancing_integrand_pointwise hpq hs ht (k 1 (-t)).toReal

private lemma continuousOn_coeffPlus_crit {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} (hp : 1 < p) :
    ContinuousOn (fun s ↦ coeffPlus α k p s (α - 1)) (Ioi (0 : ℝ)) := by
  have hpq := holderConjugate_of_one_lt_bal hp
  have heq : (fun s ↦ coeffPlus α k p s (α - 1)) = fun s ↦
      (gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
        p⁻¹ * s ^ (1 / (p / (p - 1))) * crossMoment α k (p / (p - 1)) -
        (p / (p - 1))⁻¹ * s ^ (1 / p) * crossMoment α k p :=
    funext fun s ↦ coeffPlus_crit_eq hpq s
  rw [heq]
  exact ((continuous_const.sub ((continuous_const.mul
    (Real.continuous_rpow_const (one_div_pos.mpr hpq.symm.pos).le)).mul continuous_const)).sub
    ((continuous_const.mul
      (Real.continuous_rpow_const (one_div_pos.mpr hpq.pos).le)).mul continuous_const)).continuousOn

private lemma continuousOn_coeffMinus_crit {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hp : 1 < p) : ContinuousOn (fun s ↦ coeffMinus α k p s (α - 1)) (Ioi (0 : ℝ)) := by
  have hpq := holderConjugate_of_one_lt_bal hp
  intro s hs
  have hpow : ∀ r : ℝ, ContinuousAt (fun t : ℝ ↦ t ^ r) s := fun r ↦
    Real.continuousAt_rpow_const s r (Or.inl (mem_Ioi.mp hs).ne')
  have hev : (fun t ↦ coeffMinus α k p t (α - 1)) =ᶠ[𝓝 s] fun t ↦
      (gammaMinus α k ((α - 1) / p) + ∫ u in Ioi (0 : ℝ), (k (-1) u).toReal) -
        p⁻¹ * t ^ (-(1 / (p / (p - 1)))) * crossMoment α k p -
        (p / (p - 1))⁻¹ * t ^ (-(1 / p)) * crossMoment α k (p / (p - 1)) :=
    (isOpen_Ioi.eventually_mem hs).mono fun t ht ↦ coeffMinus_crit_eq hpq ht
  exact (((continuousAt_const.sub ((continuousAt_const.mul (hpow _)).mul continuousAt_const)).sub
    ((continuousAt_const.mul (hpow _)).mul continuousAt_const)).congr hev.symm).continuousWithinAt

/-- Existence and uniqueness of the balancing parameter `s₀ > 0` satisfying
`D_+(k, p, s₀, \alpha - 1) = D_-(k, p, s₀, \alpha - 1)` for irreducible `k ∈ K_\alpha`. -/
theorem existsUnique_balanced_param_of_irreducible {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hp : 1 < p) (hirr : IsIrreducibleKernel α k) :
    ∃! s₀ : ℝ, 0 < s₀ ∧ coeffPlus α k p s₀ (α - 1) = coeffMinus α k p s₀ (α - 1) := by
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt_bal hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hlp : 0 < crossMoment α k p := (crossMoment_pos_iff_isIrreducibleKernel hα₀ hp).mpr hirr
  have hlq : 0 < crossMoment α k q :=
    (crossMoment_pos_iff_isIrreducibleKernel hα₀ hpq.symm.lt).mpr hirr
  set A := gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal
  set B := gammaMinus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal
  let φ : ℝ → ℝ := fun s ↦ coeffPlus α k p s (α - 1) - coeffMinus α k p s (α - 1)
  have hφ_cont : ContinuousOn φ (Ioi (0 : ℝ)) :=
    (continuousOn_coeffPlus_crit hp).sub (continuousOn_coeffMinus_crit hp)
  have hφ_anti : StrictAntiOn φ (Ioi (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ h12; dsimp only [φ]
    rw [coeffPlus_crit_eq hpq s₁, coeffPlus_crit_eq hpq s₂,
      coeffMinus_crit_eq hpq hs₁, coeffMinus_crit_eq hpq hs₂]
    have h1 := Real.rpow_lt_rpow (mem_Ioi.mp hs₁).le h12 (one_div_pos.mpr hq0)
    have h2 := Real.rpow_lt_rpow (mem_Ioi.mp hs₁).le h12 (one_div_pos.mpr hp0)
    have h3 := Real.rpow_lt_rpow_of_neg (mem_Ioi.mp hs₁) h12 (neg_lt_zero.mpr (one_div_pos.mpr hq0))
    have h4 := Real.rpow_lt_rpow_of_neg (mem_Ioi.mp hs₁) h12 (neg_lt_zero.mpr (one_div_pos.mpr hp0))
    have hc1 : 0 < p⁻¹ * crossMoment α k q := by positivity
    have hc2 : 0 < q⁻¹ * crossMoment α k p := by positivity
    have hc3 : 0 < p⁻¹ * crossMoment α k p := by positivity
    have hc4 : 0 < q⁻¹ * crossMoment α k q := by positivity
    nlinarith
  let M₂ : ℝ := max 1 ((max 0 (A - B + p⁻¹ * crossMoment α k p + q⁻¹ * crossMoment α k q) + 1) /
    (p⁻¹ * crossMoment α k q))
  have hM₂_ge : 1 ≤ M₂ := le_max_left _ _
  have hs₂_ge : 1 ≤ M₂ ^ q := Real.one_le_rpow hM₂_ge hq0.le
  have hs₂_pos : 0 < M₂ ^ q := zero_lt_one.trans_le hs₂_ge
  have hφ_hi : φ (M₂ ^ q) < 0 := by
    dsimp only [φ]; rw [coeffPlus_crit_eq hpq, coeffMinus_crit_eq hpq hs₂_pos]
    have hq_pow : (M₂ ^ q) ^ (1 / q) = M₂ := by
      rw [← Real.rpow_mul (zero_le_one.trans hM₂_ge), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have h1 : (M₂ ^ q) ^ (-(1 / q)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs₂_ge (neg_nonpos.mpr (one_div_pos.mpr hq0).le)
    have h2 : (M₂ ^ q) ^ (-(1 / p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs₂_ge (neg_nonpos.mpr (one_div_pos.mpr hp0).le)
    have h3 : 0 ≤ (M₂ ^ q) ^ (1 / p) := Real.rpow_nonneg hs₂_pos.le _
    have hM₂_bd : max 0 (A - B + p⁻¹ * crossMoment α k p + q⁻¹ * crossMoment α k q) + 1 ≤
        p⁻¹ * crossMoment α k q * M₂ := by
      have hdiv : (max 0 (A - B + p⁻¹ * crossMoment α k p + q⁻¹ * crossMoment α k q) + 1) /
          (p⁻¹ * crossMoment α k q) ≤ M₂ := le_max_right _ _
      linarith [(div_le_iff₀ (by positivity : 0 < p⁻¹ * crossMoment α k q)).mp hdiv]
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p⁻¹ * crossMoment α k p)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q⁻¹ * crossMoment α k q)
    have hm3 : 0 ≤ q⁻¹ * (M₂ ^ q) ^ (1 / p) * crossMoment α k p := by positivity
    rw [hq_pow]
    linarith [le_max_right 0 (A - B + p⁻¹ * crossMoment α k p + q⁻¹ * crossMoment α k q)]
  let M₁ : ℝ := max 1 ((max 0 (B - A + p⁻¹ * crossMoment α k q + q⁻¹ * crossMoment α k p) + 1) /
    (p⁻¹ * crossMoment α k p))
  have hM₁_ge : 1 ≤ M₁ := le_max_left _ _
  have ht₁_ge : 1 ≤ M₁ ^ q := Real.one_le_rpow hM₁_ge hq0.le
  have ht₁_pos : 0 < M₁ ^ q := zero_lt_one.trans_le ht₁_ge
  let s₁ : ℝ := (M₁ ^ q)⁻¹
  have hs₁_pos : 0 < s₁ := inv_pos.mpr ht₁_pos
  have hs₁_le : s₁ ≤ 1 := inv_le_one_of_one_le₀ ht₁_ge
  have hφ_lo : 0 < φ s₁ := by
    dsimp only [φ]; rw [coeffPlus_crit_eq hpq, coeffMinus_crit_eq hpq hs₁_pos]
    have hq_pow : s₁ ^ (-(1 / q)) = M₁ := by
      dsimp [s₁]; rw [Real.rpow_neg (inv_nonneg.mpr ht₁_pos.le),
        Real.inv_rpow ht₁_pos.le, inv_inv, ← Real.rpow_mul (zero_le_one.trans hM₁_ge),
        mul_one_div_cancel hq0.ne', Real.rpow_one]
    have h1 : s₁ ^ (1 / q) ≤ 1 := Real.rpow_le_one hs₁_pos.le hs₁_le (one_div_pos.mpr hq0).le
    have h2 : s₁ ^ (1 / p) ≤ 1 := Real.rpow_le_one hs₁_pos.le hs₁_le (one_div_pos.mpr hp0).le
    have h3 : 0 ≤ s₁ ^ (-(1 / p)) := Real.rpow_nonneg hs₁_pos.le _
    have hM₁_bd : max 0 (B - A + p⁻¹ * crossMoment α k q + q⁻¹ * crossMoment α k p) + 1 ≤
        p⁻¹ * crossMoment α k p * M₁ := by
      have hdiv : (max 0 (B - A + p⁻¹ * crossMoment α k q + q⁻¹ * crossMoment α k p) + 1) /
          (p⁻¹ * crossMoment α k p) ≤ M₁ := le_max_right _ _
      linarith [(div_le_iff₀ (by positivity : 0 < p⁻¹ * crossMoment α k p)).mp hdiv]
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p⁻¹ * crossMoment α k q)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q⁻¹ * crossMoment α k p)
    have hm3 : 0 ≤ q⁻¹ * s₁ ^ (-(1 / p)) * crossMoment α k q := by positivity
    rw [hq_pow]
    linarith [le_max_right 0 (B - A + p⁻¹ * crossMoment α k q + q⁻¹ * crossMoment α k p)]
  have hs₁₂ : s₁ ≤ M₂ ^ q := le_trans hs₁_le hs₂_ge
  have hsub : Icc s₁ (M₂ ^ q) ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le hs₁_pos hs.1
  obtain ⟨s₀, hs₀_mem, hφ₀⟩ :=
    intermediate_value_Icc' hs₁₂ (hφ_cont.mono hsub) ⟨hφ_hi.le, hφ_lo.le⟩
  refine ⟨s₀, ⟨hsub hs₀_mem, sub_eq_zero.mp hφ₀⟩, fun s ⟨hs, hEq⟩ ↦ ?_⟩
  exact hφ_anti.injOn hs (hsub hs₀_mem) ((sub_eq_zero.mpr hEq).trans hφ₀.symm)

private lemma isHardyWeight_zero (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) :
    IsHardyWeight k p (fun _ ↦ 0) :=
  ⟨measurable_const, locallyIntegrableOn_const _, fun _ _ ↦ by
    simpa using EReal.coe_ennreal_nonneg (sobolevBregmanForm k p _)⟩

private lemma one_sub_rpow_pair_nonneg {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) :
    0 ≤ (1 - u ^ (1 / p)) * (1 - u ^ (1 / q)) := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one hu.le hlt.le (one_div_pos.mpr hp).le))
      (sub_nonneg.mpr (Real.rpow_le_one hu.le hlt.le (one_div_pos.mpr hq).le))
  · simp
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.one_le_rpow hgt.le (one_div_pos.mpr hp).le))
      (sub_nonpos.mpr (Real.one_le_rpow hgt.le (one_div_pos.mpr hq).le))

private lemma one_sub_rpow_pair_pos {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hu1 : u ≠ 1) : 0 < (1 - u ^ (1 / p)) * (1 - u ^ (1 / q)) := by
  rcases hu1.lt_or_gt with hlt | hgt
  · exact mul_pos (sub_pos.mpr (Real.rpow_lt_one hu.le hlt (one_div_pos.mpr hp)))
      (sub_pos.mpr (Real.rpow_lt_one hu.le hlt (one_div_pos.mpr hq)))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_rpow hgt (one_div_pos.mpr hp)))
      (sub_neg.mpr (Real.one_lt_rpow hgt (one_div_pos.mpr hq)))

private lemma balancing_integral_pos_of_irreducible {α p q s : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hpq : p.HolderConjugate q) (hs : 0 < s)
    (hirr : IsIrreducibleKernel α k) :
    0 < ∫ t in Ioi (0 : ℝ),
      (1 - (s * t ^ (α - 1)) ^ (1 / p)) * (1 - (s * t ^ (α - 1)) ^ (1 / q)) *
        (k 1 (-t)).toReal := by
  have hnn : ∀ t ∈ Ioi (0 : ℝ),
      0 ≤ (1 - (s * t ^ (α - 1)) ^ (1 / p)) * (1 - (s * t ^ (α - 1)) ^ (1 / q)) *
        (k 1 (-t)).toReal := fun t ht ↦
    mul_nonneg (one_sub_rpow_pair_nonneg hpq.pos hpq.symm.pos
      (mul_pos hs (Real.rpow_pos_of_pos ht _))) ENNReal.toReal_nonneg
  obtain ⟨h1, h2, h3, h4⟩ := integrableOn_balancing_terms (k := k) (s := s) hα₀ hpq
  have hint : IntegrableOn (fun t : ℝ ↦
      (1 - (s * t ^ (α - 1)) ^ (1 / p)) * (1 - (s * t ^ (α - 1)) ^ (1 / q)) *
        (k 1 (-t)).toReal) (Ioi (0 : ℝ)) volume :=
    (((h1.add h2).sub h3).sub h4).congr_fun
      (fun t ht ↦ balancing_integrand_pointwise hpq hs ht (k 1 (-t)).toReal) measurableSet_Ioi
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi hnn) fun hzero ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono hnn) hint).mp hzero.symm
  let t₀ : ℝ := s ^ (-(α - 1)⁻¹)
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ t₀ := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    refine measure_mono_null (t := {t₀}) (fun t ht ↦ ?_) Real.volume_singleton
    simp only [mem_ofPred_eq, not_imp, not_not] at ht; exact ht.2
  have hae_k0 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (k 1 (-t)).toReal = 0 := by
    filter_upwards [hae0, hae_ne, ae_restrict_mem measurableSet_Ioi] with t ht hnt hpos
    have hne1 : s * t ^ (α - 1) ≠ 1 := fun h1 ↦ hnt <| by
      have ht_pow : t ^ (α - 1) = s⁻¹ := eq_inv_of_mul_eq_one_right h1
      calc t = (t ^ (α - 1)) ^ (α - 1)⁻¹ := by
            rw [← Real.rpow_mul hpos.le, mul_inv_cancel₀ (sub_ne_zero.mpr hα₁), Real.rpow_one]
        _ = (s⁻¹) ^ (α - 1)⁻¹ := by rw [ht_pow]
        _ = t₀ := by dsimp [t₀]; rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    exact (mul_eq_zero.mp ht).resolve_left (one_sub_rpow_pair_pos hpq.pos hpq.symm.pos
      (mul_pos hs (Real.rpow_pos_of_pos hpos _)) hne1).ne'
  have hcm0 : crossMoment α k p = 0 := by
    rw [crossMoment_def, setIntegral_congr_ae measurableSet_Ioi (g := fun _ ↦ (0 : ℝ))
      ((ae_restrict_iff' measurableSet_Ioi).mp (hae_k0.mono fun _ ht ↦ by simp [ht])),
      integral_zero]
  exact ((crossMoment_pos_iff_isIrreducibleKernel hα₀ hpq.lt).mpr hirr).ne' hcm0

/-- If `0 < α < 2`, `α ≠ 1`, `1 < p`, and `k ∈ K_\alpha` is irreducible, then there exists a
nonempty open interval `(a, b) ⊆ (0, ∞)` on which `W_{k, p, s}(x) > 0` for all `x ≠ 0`, and
there exist `s₀ > 0` and `D > 0` such that `W_{k, p, s₀}(x) = D |x|^{-α}` for all `x : ℝ`. -/
theorem exists_balanced_critHardyWeight_of_irreducible {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) (hp : 1 < p)
    (hirr : IsIrreducibleKernel α k) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ s ∈ Ioo a b, ∀ x ≠ 0, 0 < critHardyWeight α k p s x) ∧
    (∃ s₀ D : ℝ, 0 < s₀ ∧ 0 < D ∧ ∀ x : ℝ, critHardyWeight α k p s₀ x = D * |x| ^ (-α)) := by
  have hpq := holderConjugate_of_one_lt_bal hp
  obtain ⟨s₀, ⟨hs₀, hbal⟩, _⟩ := existsUnique_balanced_param_of_irreducible hα₀ hp hirr
  set D := coeffPlus α k p s₀ (α - 1)
  have hW_eq : ∀ x : ℝ, critHardyWeight α k p s₀ x = D * |x| ^ (-α) := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [critHardyWeight_of_neg _ _ _ _ hx, ← hbal, abs_of_neg hx, mul_comm]
    · rw [critHardyWeight_zero, abs_zero, Real.zero_rpow (neg_ne_zero.mpr hα₀.ne'), mul_zero]
    · rw [critHardyWeight_of_pos _ _ _ _ hx, abs_of_pos hx, mul_comm]
  have hD_nonneg : 0 ≤ D := by
    by_contra hlt; push Not at hlt
    have hcrit := isCriticalHardyWeight_critHardyWeight (k := k) hα₀ hα₂ hp hs₀
    have hae_eq := hcrit.2 (fun _ ↦ 0) (isHardyWeight_zero k p) (Eventually.of_forall fun x ↦ by
      rw [hW_eq x]; exact mul_nonpos_of_nonpos_of_nonneg hlt.le (Real.rpow_nonneg (abs_nonneg _) _))
    have hex : ∃ x ∈ Ioi (0 : ℝ), (0 : ℝ) = critHardyWeight α k p s₀ x := by
      by_contra hnone; push Not at hnone
      have hvol : volume (Ioi (0 : ℝ)) = 0 :=
        measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hae_eq)
      simp [Real.volume_Ioi] at hvol
    obtain ⟨x, hx, hx0⟩ := hex
    rw [hW_eq x, abs_of_pos hx] at hx0
    linarith [mul_neg_of_neg_of_pos hlt (Real.rpow_pos_of_pos hx (-α))]
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hsum : coeffPlus α k p s₀ (α - 1) + s₀ * coeffMinus α k p s₀ (α - 1) = 0 := by
      change D + s₀ * coeffMinus α k p s₀ (α - 1) = 0; rw [← hbal, hD0]; ring
    rw [coeffPlus_add_mul_coeffMinus_eq hα₀ hpq hs₀] at hsum
    have h1 := gammaPlus_nonneg_of_eq (α := α) hp.le k
    have h2 := mul_nonneg hs₀.le (gammaMinus_nonneg_of_eq (α := α) hp.le k)
    have h3 := balancing_integral_pos_of_irreducible (k := k) hα₀ hα₁ hpq hs₀ hirr
    linarith
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg hD_ne.symm
  have hDp_cont : ContinuousAt (fun s ↦ coeffPlus α k p s (α - 1)) s₀ :=
    (continuousOn_coeffPlus_crit hp).continuousAt (isOpen_Ioi.mem_nhds hs₀)
  have hDm_cont : ContinuousAt (fun s ↦ coeffMinus α k p s (α - 1)) s₀ :=
    (continuousOn_coeffMinus_crit hp).continuousAt (isOpen_Ioi.mem_nhds hs₀)
  have hDm_pos : 0 < coeffMinus α k p s₀ (α - 1) := by rwa [← hbal]
  have hnhds : {s : ℝ | 0 < coeffPlus α k p s (α - 1) ∧ 0 < coeffMinus α k p s (α - 1)} ∈ 𝓝 s₀ :=
    Filter.inter_mem (hDp_cont.eventually (Ioi_mem_nhds hD_pos))
      (hDm_cont.eventually (Ioi_mem_nhds hDm_pos))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ε : ℝ := min (s₀ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hs₀) (half_pos hδ_pos)
  refine ⟨⟨s₀ - ε, s₀ + ε, by linarith [min_le_left (s₀ / 2) (δ / 2)], by linarith,
    fun s hs x hx ↦ ?_⟩, ⟨s₀, D, hs₀, hD_pos, hW_eq⟩⟩
  have hmem : s ∈ Metric.ball s₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : ε ≤ δ / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hDp_s, hDm_s⟩ := hball hmem
  rcases hx.lt_or_gt with hx' | hx'
  · rw [critHardyWeight_of_neg _ _ _ _ hx']
    exact mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx') _) hDm_s
  · rw [critHardyWeight_of_pos _ _ _ _ hx']
    exact mul_pos (Real.rpow_pos_of_pos hx' _) hDp_s

/-! ### Proposition 3.7 and Corollary 3.8: improved critical Hardy inequality -/

private lemma rpow_mul_rpow_le_weighted_sum {p q s a b : ℝ} (hpq : p.HolderConjugate q)
    (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 / p) * b ^ (1 / q) ≤ p⁻¹ * (s ^ (1 / q) * a) + q⁻¹ * (s ^ (-(1 / p)) * b) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hpq.pos.le)
    (inv_nonneg.mpr hpq.symm.pos.le)
    (mul_nonneg (Real.rpow_nonneg hs.le (1 / q)) ha)
    (mul_nonneg (Real.rpow_nonneg hs.le (-(1 / p))) hb) hpq.inv_add_inv_eq_one
  refine le_trans (le_of_eq ?_) h
  rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) ha, Real.mul_rpow (Real.rpow_nonneg hs.le _) hb,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, one_div, one_div]
  have hs0 : s ^ (q⁻¹ * p⁻¹) * s ^ (-p⁻¹ * q⁻¹) = 1 := by
    rw [← Real.rpow_add hs, show q⁻¹ * p⁻¹ + -p⁻¹ * q⁻¹ = 0 by ring, Real.rpow_zero]
  linear_combination -(a ^ p⁻¹ * b ^ q⁻¹) * hs0

private lemma rpow_div_mul_eq {p q a b : ℝ} (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) :
    (b / a) ^ (1 / q) * a = a ^ (1 / p) * b ^ (1 / q) ∧
      (b / a) ^ (-(1 / p)) * b = a ^ (1 / p) * b ^ (1 / q) := by
  have h1 : -(1 / q) + 1 = 1 / p := by rw [one_div, one_div]; linarith [hpq.inv_add_inv_eq_one]
  have h2 : -(1 / p) + 1 = 1 / q := by rw [one_div, one_div]; linarith [hpq.inv_add_inv_eq_one]
  constructor
  · calc (b / a) ^ (1 / q) * a = b ^ (1 / q) * (a ^ (-(1 / q)) * a ^ (1 : ℝ)) := by
          rw [Real.div_rpow hb.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, Real.rpow_one]
          ring
      _ = b ^ (1 / q) * a ^ (1 / p) := by rw [← Real.rpow_add ha, h1]
      _ = a ^ (1 / p) * b ^ (1 / q) := mul_comm _ _
  · calc (b / a) ^ (-(1 / p)) * b = a ^ (1 / p) * (b ^ (-(1 / p)) * b ^ (1 : ℝ)) := by
          rw [Real.rpow_neg (div_nonneg hb.le ha.le), ← Real.inv_rpow (div_nonneg hb.le ha.le),
            inv_div, Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le,
            Real.rpow_one]; ring
      _ = a ^ (1 / p) * b ^ (1 / q) := by rw [← Real.rpow_add hb, h2]

private lemma integral_critHardyWeight_eq {α p q s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hpq : p.HolderConjugate q) (hs : 0 < s) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    ∫ x, |u x| ^ p * critHardyWeight α k p s x =
      (gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) *
          weightedLpPos α p u +
        (gammaMinus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) *
          weightedLpNeg α p u -
        crossMoment α k q *
          (p⁻¹ * (s ^ (1 / q) * weightedLpPos α p u) +
            q⁻¹ * (s ^ (-(1 / p)) * weightedLpNeg α p u)) -
        crossMoment α k p *
          (q⁻¹ * (s ^ (1 / p) * weightedLpPos α p u) +
            p⁻¹ * (s ^ (-(1 / q)) * weightedLpNeg α p u)) := by
  rw [show (fun x ↦ |u x| ^ p * critHardyWeight α k p s x) =
      fun x ↦ |u x| ^ p * hardyWeight α k p s (α - 1) x from rfl,
    integral_abs_rpow_mul_hardyWeight hpq.pos hu_meas hu, ← weightedLpPos_def, ← weightedLpNeg_def,
    coeffPlus_crit_eq hpq s, coeffMinus_crit_eq hpq hs]; ring

private lemma integral_critHardyWeight_one_add_asymmetryTerm {α p q : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hpq : p.HolderConjugate q) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    (∫ x, |u x| ^ p * critHardyWeight α k p 1 x) + asymmetryTerm α k p u =
      (gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) *
          weightedLpPos α p u +
        (gammaMinus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) *
          weightedLpNeg α p u -
        crossMoment α k q * (weightedLpPos α p u ^ (1 / p) * weightedLpNeg α p u ^ (1 / q)) -
        crossMoment α k p * (weightedLpPos α p u ^ (1 / q) * weightedLpNeg α p u ^ (1 / p)) := by
  rw [integral_critHardyWeight_eq hpq zero_lt_one hu_meas hu, asymmetryTerm_eq hpq]
  simp only [Real.one_rpow, one_mul, div_eq_inv_mul]; ring

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : ℝ ↦ s ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    ((Real.continuous_rpow_const hr.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Least-upper-bound evaluation over the asymmetry parameter: for `1 < p`, `k ∈ K_\alpha`, and
measurable `u ∈ L^p(weightMeasure α)`, the least upper bound of
`∫ |u x| ^ p * critHardyWeight α k p s x` over `s > 0` equals
`∫ |u x| ^ p * critHardyWeight α k p 1 x + asymmetryTerm α k p u`. -/
theorem isLUB_integral_critHardyWeight {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hp : 1 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    IsLUB ((fun s ↦ ∫ x, |u x| ^ p * critHardyWeight α k p s x) '' Ioi (0 : ℝ))
      ((∫ x, |u x| ^ p * critHardyWeight α k p 1 x) + asymmetryTerm α k p u) := by
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt_bal hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hIp_nn := weightedLpPos_nonneg α p u
  have hIm_nn := weightedLpNeg_nonneg α p u
  have htarget := integral_critHardyWeight_one_add_asymmetryTerm (k := k) hpq hu_meas hu
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    dsimp only; rw [integral_critHardyWeight_eq hpq hs hu_meas hu, htarget]
    have hm1 := mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_weighted_sum hpq hs hIp_nn hIm_nn)
      (crossMoment_nonneg α k q)
    have hm2 := mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_weighted_sum hpq.symm hs hIp_nn hIm_nn)
      (crossMoment_nonneg α k p)
    linarith
  · intro M hM
    rcases hIp_nn.eq_or_lt with hIp0 | hIp_pos
    · have hIp0' : weightedLpPos α p u = 0 := hIp0.symm
      rw [htarget, hIp0', Real.zero_rpow (one_div_pos.mpr hp0).ne',
        Real.zero_rpow (one_div_pos.mpr hq0).ne']
      simp only [mul_zero, zero_mul, zero_add, sub_zero]
      have hlim : Tendsto (fun s : ℝ ↦ ∫ x, |u x| ^ p * critHardyWeight α k p s x) atTop
          (𝓝 ((gammaMinus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) *
            weightedLpNeg α p u)) := by
        have h1 := (tendsto_const_nhds (x :=
            (gammaMinus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) *
              weightedLpNeg α p u)).sub
          ((((tendsto_rpow_neg_atTop (one_div_pos.mpr hp0)).mul_const
            (weightedLpNeg α p u)).const_mul q⁻¹).const_mul (crossMoment α k q)) |>.sub
          ((((tendsto_rpow_neg_atTop (one_div_pos.mpr hq0)).mul_const
            (weightedLpNeg α p u)).const_mul p⁻¹).const_mul (crossMoment α k p))
        simp only [zero_mul, mul_zero, sub_zero] at h1
        refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
        dsimp only; rw [integral_critHardyWeight_eq hpq hs hu_meas hu, hIp0']; ring
      exact le_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ hM ⟨s, hs, rfl⟩)
    · rcases hIm_nn.eq_or_lt with hIm0 | hIm_pos
      · have hIm0' : weightedLpNeg α p u = 0 := hIm0.symm
        rw [htarget, hIm0', Real.zero_rpow (one_div_pos.mpr hp0).ne',
          Real.zero_rpow (one_div_pos.mpr hq0).ne']
        simp only [mul_zero, add_zero, sub_zero]
        have hlim : Tendsto (fun s : ℝ ↦ ∫ x, |u x| ^ p * critHardyWeight α k p s x)
            (𝓝[>] (0 : ℝ))
            (𝓝 ((gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) *
              weightedLpPos α p u)) := by
          have h1 := (tendsto_const_nhds (x :=
              (gammaPlus α k ((α - 1) / p) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) *
                weightedLpPos α p u)).sub
            ((((tendsto_rpow_nhdsGT_zero (one_div_pos.mpr hq0)).mul_const
              (weightedLpPos α p u)).const_mul p⁻¹).const_mul (crossMoment α k q)) |>.sub
            ((((tendsto_rpow_nhdsGT_zero (one_div_pos.mpr hp0)).mul_const
              (weightedLpPos α p u)).const_mul q⁻¹).const_mul (crossMoment α k p))
          simp only [zero_mul, mul_zero, sub_zero] at h1
          refine h1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
          dsimp only; rw [integral_critHardyWeight_eq hpq hs hu_meas hu, hIm0']; ring
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ hM ⟨s, hs, rfl⟩)
      · have hs : 0 < weightedLpNeg α p u / weightedLpPos α p u := div_pos hIm_pos hIp_pos
        have heval : ∫ x, |u x| ^ p *
            critHardyWeight α k p (weightedLpNeg α p u / weightedLpPos α p u) x =
            (∫ x, |u x| ^ p * critHardyWeight α k p 1 x) + asymmetryTerm α k p u := by
          rw [integral_critHardyWeight_eq hpq hs hu_meas hu, htarget]
          obtain ⟨h1a, h1b⟩ := rpow_div_mul_eq hpq hIp_pos hIm_pos
          obtain ⟨h2a, h2b⟩ := rpow_div_mul_eq hpq.symm hIp_pos hIm_pos
          rw [h1a, h1b, h2a, h2b]
          linear_combination
            -(crossMoment α k q * (weightedLpPos α p u ^ (1 / p) * weightedLpNeg α p u ^ (1 / q))) *
              hpq.inv_add_inv_eq_one -
            (crossMoment α k p * (weightedLpPos α p u ^ (1 / q) * weightedLpNeg α p u ^ (1 / p))) *
              hpq.inv_add_inv_eq_one
        rw [← heval]; exact hM ⟨_, hs, rfl⟩

/-- For `1 < p`, `k ∈ K_\alpha`, and measurable `u ∈ L^p(weightMeasure α)`, the supremum over
`s > 0` of `∫ |u x| ^ p * critHardyWeight α k p s x` equals
`∫ |u x| ^ p * critHardyWeight α k p 1 x + asymmetryTerm α k p u`. -/
theorem sSup_integral_critHardyWeight {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hp : 1 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    sSup ((fun s ↦ ∫ x, |u x| ^ p * critHardyWeight α k p s x) '' Ioi (0 : ℝ)) =
      (∫ x, |u x| ^ p * critHardyWeight α k p 1 x) + asymmetryTerm α k p u :=
  (isLUB_integral_critHardyWeight hp hu_meas hu).csSup_eq (Set.Nonempty.image _ ⟨1, zero_lt_one⟩)

/-- Improved critical Hardy inequality: for `0 < α < 2`, `1 < p`, `k ∈ K_\alpha`, and measurable
`u ∈ L^p(weightMeasure α)`,
`∫ |u x| ^ p * critHardyWeight α k p 1 x + asymmetryTerm α k p u ≤ sobolevBregmanForm k p u`
in `EReal`. -/
theorem improved_critical_hardy_inequality {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    (((∫ x, |u x| ^ p * critHardyWeight α k p 1 x) + asymmetryTerm α k p u : ℝ) : EReal) ≤
      (sobolevBregmanForm k p u : EReal) := by
  by_cases htop : sobolevBregmanForm k p u = ⊤
  · rw [htop, EReal.coe_ennreal_top]; exact le_top
  · rw [← EReal.coe_ennreal_toReal htop, EReal.coe_le_coe_iff]
    refine (isLUB_integral_critHardyWeight hp hu_meas hu).2 ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle := crit_hardy_inequality_of_memLp (k := k) hα₀ hα₂ hp hs hu_meas hu
    rwa [← EReal.coe_ennreal_toReal htop, EReal.coe_le_coe_iff] at hle

/-- Improved critical Hardy inequality at `α = 1`: for `1 < p`, `k ∈ K_1`, and measurable
`u ∈ L^p(weightMeasure 1)`, `asymmetryTerm 1 k p u ≤ sobolevBregmanForm k p u` in `EReal`. -/
theorem asymmetryTerm_le_sobolevBregmanForm_of_alpha_one {p : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel 1 k] (hp : 1 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure 1)) :
    ((asymmetryTerm 1 k p u : ℝ) : EReal) ≤ (sobolevBregmanForm k p u : EReal) := by
  have h := improved_critical_hardy_inequality (k := k) zero_lt_one one_lt_two hp hu_meas hu
  simpa [critHardyWeight_one_eq_zero] using h

end Papers.arxiv_2608_24389
