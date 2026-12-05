module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2609_24412.CongruenceCriteria
public import Papers.arxiv_2609_24412.CyclicDilation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Data.ZMod.Count

/-!
# Expressions for the Liminf and Limsup, Monotonicity, and Summation by Parts

This module connects `pierceResidueUnion` and `engelResidueUnion` to `dilationUnion`, defines
the extremal local densities $\alpha_\sigma(j, t) = D_{j,t}^{(\sigma)}(0)$ and
$\beta_\sigma(j, t) = D_{j,t}^{(\sigma)}(1)$ and CRT compatibility indicators
$1_{\mathrm{CRT}}(B; \sigma)$, proves the exact series expressions and factorial subsequence
attainments for $\liminf$ and $\limsup$ of $s_j(n)/n$ and $t_j(n)/n$, establishes monotonicity
of $\alpha_\sigma(j, t)$ in $t$, and derives the summation-by-parts identities for the $\liminf$
series.

## Main declarations

- **Extremal densities and CRT indicators**: `pierceResidueUnion_eq_dilationUnion`,
  `engelResidueUnion_eq_dilationUnion`, `pierceAlpha`, `pierceBeta`, `engelAlpha`, `engelBeta`,
  `pierceCRTCompat`, `engelCRTCompat`, `pierceCRTIndicator`, `engelCRTIndicator`, and the four
  inclusion-exclusion formulas `*_eq_inclusion_exclusion`.
- **Partial moduli, partial sums, series, and gaps**: `piercePartialModulus`,
  `engelPartialModulus`, `piercePartialSum`, `engelPartialSum`, `pierceLiminfSeries`,
  `pierceLimsupSeries`, `engelLiminfSeries`, `engelLimsupSeries`, `pierceDelta`, `engelDelta`.
- **Liminf/limsup expressions and subsequence attainment**: `liminf_pierceCard_div_eq`,
  `tendsto_pierceCard_factorial_div`, `limsup_pierceCard_div_eq`,
  `tendsto_pierceCard_factorial_add_one_div`, `liminf_engelCard_div_eq`,
  `tendsto_engelCard_factorial_div`, `limsup_engelCard_div_eq`,
  `tendsto_engelCard_factorial_add_one_div`, `pierceDelta_eq_tsum`, `engelDelta_eq_tsum`,
  `not_exists_tendsto_of_liminf_lt_limsup`.
- **Monotonicity and summation by parts**: `pierceAlpha_mono`, `engelAlpha_mono`,
  `pierceLiminfSeries_eq_summation_by_parts`, `engelLiminfSeries_eq_summation_by_parts`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 2: $1_{\mathrm{CRT}}(B; \sigma)$
  and Propositions 2.1–2.4.
- Section 4 ($L_\sigma(j, T)$, $F_{j,T}^{(\sigma)}(a)$, Subsections 4.1–4.2).
- Section 5 (`\label{lem:monotonicity of alpha}` and summation-by-parts identities).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24412

open Finset Filter

/-! ### 1. Local densities, CRT indicators, and cyclic dilation bounds -/

/-- The Pierce residue union coincides with `dilationUnion`. -/
theorem pierceResidueUnion_eq_dilationUnion (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    pierceResidueUnion j t a =
      dilationUnion (pierceModulus j t) (pierceData j t) tupleMod pierceCoeff a := by
  ext x; rw [mem_pierceResidueUnion_iff, mem_dilationUnion_iff (pierceModulus_pos j t)]

/-- The Engel residue union coincides with `dilationUnion`. -/
theorem engelResidueUnion_eq_dilationUnion (j t : ℕ) (a : ZMod (engelModulus j t)) :
    engelResidueUnion j t a =
      dilationUnion (engelModulus j t) (engelData j t) tupleMod engelCoeff a := by
  ext x; rw [mem_engelResidueUnion_iff, mem_dilationUnion_iff (engelModulus_pos j t)]

/-- The minimal Pierce local density $\alpha_P(j, t) = D_{j,t}^{(P)}(0)$. -/
noncomputable def pierceAlpha (j t : ℕ) : ℝ := pierceLocalDensity j t 0

/-- Definitional unfolding of `pierceAlpha`. -/
theorem pierceAlpha_def (j t : ℕ) : pierceAlpha j t = pierceLocalDensity j t 0 := by
  rw [pierceAlpha]

/-- The maximal Pierce local density $\beta_P(j, t) = D_{j,t}^{(P)}(1)$. -/
noncomputable def pierceBeta (j t : ℕ) : ℝ := pierceLocalDensity j t 1

/-- Definitional unfolding of `pierceBeta`. -/
theorem pierceBeta_def (j t : ℕ) : pierceBeta j t = pierceLocalDensity j t 1 := by
  rw [pierceBeta]

/-- The minimal Engel local density $\alpha_E(j, t) = D_{j,t}^{(E)}(0)$. -/
noncomputable def engelAlpha (j t : ℕ) : ℝ := engelLocalDensity j t 0

/-- Definitional unfolding of `engelAlpha`. -/
theorem engelAlpha_def (j t : ℕ) : engelAlpha j t = engelLocalDensity j t 0 := by
  rw [engelAlpha]

/-- The maximal Engel local density $\beta_E(j, t) = D_{j,t}^{(E)}(1)$. -/
noncomputable def engelBeta (j t : ℕ) : ℝ := engelLocalDensity j t 1

/-- Definitional unfolding of `engelBeta`. -/
theorem engelBeta_def (j t : ℕ) : engelBeta j t = engelLocalDensity j t 1 := by
  rw [engelBeta]

/-- Pairwise Chinese remainder compatibility for a finite set of Pierce tuples `B`. -/
def pierceCRTCompat (B : Finset (ℕ × List ℕ)) : Prop :=
  ∀ d ∈ B, ∀ e ∈ B, pierceCoeff d ≡ pierceCoeff e [ZMOD Nat.gcd (tupleMod d) (tupleMod e)]

/-- Definitional unfolding of `pierceCRTCompat`. -/
theorem pierceCRTCompat_def (B : Finset (ℕ × List ℕ)) :
    pierceCRTCompat B ↔
      ∀ d ∈ B, ∀ e ∈ B,
        pierceCoeff d ≡ pierceCoeff e [ZMOD Nat.gcd (tupleMod d) (tupleMod e)] := Iff.rfl

instance instDecidablePredPierceCRTCompat : DecidablePred pierceCRTCompat :=
  fun B ↦ decidable_of_iff' _ (pierceCRTCompat_def B)

/-- Pairwise Chinese remainder compatibility for a finite set of Engel tuples `B`. -/
def engelCRTCompat (B : Finset (ℕ × List ℕ)) : Prop :=
  ∀ d ∈ B, ∀ e ∈ B, engelCoeff d ≡ engelCoeff e [ZMOD Nat.gcd (tupleMod d) (tupleMod e)]

/-- Definitional unfolding of `engelCRTCompat`. -/
theorem engelCRTCompat_def (B : Finset (ℕ × List ℕ)) :
    engelCRTCompat B ↔
      ∀ d ∈ B, ∀ e ∈ B,
        engelCoeff d ≡ engelCoeff e [ZMOD Nat.gcd (tupleMod d) (tupleMod e)] := Iff.rfl

instance instDecidablePredEngelCRTCompat : DecidablePred engelCRTCompat :=
  fun B ↦ decidable_of_iff' _ (engelCRTCompat_def B)

/-- The Pierce Chinese remainder indicator $1_{\mathrm{CRT}}(B; P) \in \{0, 1\}$. -/
def pierceCRTIndicator (B : Finset (ℕ × List ℕ)) : ℝ :=
  if pierceCRTCompat B then 1 else 0

/-- Definitional unfolding of `pierceCRTIndicator`. -/
theorem pierceCRTIndicator_def (B : Finset (ℕ × List ℕ)) :
    pierceCRTIndicator B = if pierceCRTCompat B then 1 else 0 := by rw [pierceCRTIndicator]

/-- `pierceCRTIndicator B = 1` if and only if `pierceCRTCompat B` holds. -/
@[simp]
theorem pierceCRTIndicator_eq_one_iff (B : Finset (ℕ × List ℕ)) :
    pierceCRTIndicator B = 1 ↔ pierceCRTCompat B := by
  rw [pierceCRTIndicator_def]; split_ifs with h <;> simp [h]

/-- `pierceCRTIndicator B = 0` if and only if `pierceCRTCompat B` fails. -/
@[simp]
theorem pierceCRTIndicator_eq_zero_iff (B : Finset (ℕ × List ℕ)) :
    pierceCRTIndicator B = 0 ↔ ¬ pierceCRTCompat B := by
  rw [pierceCRTIndicator_def]; split_ifs with h <;> simp [h]

/-- The Engel Chinese remainder indicator $1_{\mathrm{CRT}}(B; E) \in \{0, 1\}$. -/
def engelCRTIndicator (B : Finset (ℕ × List ℕ)) : ℝ :=
  if engelCRTCompat B then 1 else 0

/-- Definitional unfolding of `engelCRTIndicator`. -/
theorem engelCRTIndicator_def (B : Finset (ℕ × List ℕ)) :
    engelCRTIndicator B = if engelCRTCompat B then 1 else 0 := by rw [engelCRTIndicator]

/-- `engelCRTIndicator B = 1` if and only if `engelCRTCompat B` holds. -/
@[simp]
theorem engelCRTIndicator_eq_one_iff (B : Finset (ℕ × List ℕ)) :
    engelCRTIndicator B = 1 ↔ engelCRTCompat B := by
  rw [engelCRTIndicator_def]; split_ifs with h <;> simp [h]

/-- `engelCRTIndicator B = 0` if and only if `engelCRTCompat B` fails. -/
@[simp]
theorem engelCRTIndicator_eq_zero_iff (B : Finset (ℕ × List ℕ)) :
    engelCRTIndicator B = 0 ↔ ¬ engelCRTCompat B := by
  rw [engelCRTIndicator_def]; split_ifs with h <;> simp [h]

/-- Inclusion-exclusion formula for $\alpha_P(j, t)$. -/
theorem pierceAlpha_eq_inclusion_exclusion (j t : ℕ) :
    pierceAlpha j t =
      ∑ B ∈ (pierceData j t).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (B.card + 1) / ((B.lcm tupleMod : ℕ) : ℝ) := by
  rw [pierceAlpha_def, pierceLocalDensity_def, pierceResidueUnion_eq_dilationUnion]
  exact card_dilationUnion_zero_eq_inclusion_exclusion (pierceModulus_pos j t) (pierceData j t)
    tupleMod (fun _ hd ↦ tupleMod_dvd_pierceModulus hd) pierceCoeff

/-- Inclusion-exclusion formula for $\beta_P(j, t)$. -/
theorem pierceBeta_eq_inclusion_exclusion (j t : ℕ) :
    pierceBeta j t =
      ∑ B ∈ (pierceData j t).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (B.card + 1) * (pierceCRTIndicator B / ((B.lcm tupleMod : ℕ) : ℝ)) := by
  rw [pierceBeta_def, pierceLocalDensity_def, pierceResidueUnion_eq_dilationUnion,
    card_dilationUnion_one_eq_inclusion_exclusion (pierceModulus_pos j t) (pierceData j t)
      tupleMod (fun _ hd ↦ tupleMod_dvd_pierceModulus hd) pierceCoeff]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [pierceCRTIndicator_def]
  by_cases h : pierceCRTCompat B
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((pierceCRTCompat_def B).mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h0 ↦ h ((pierceCRTCompat_def B).mpr h0)),
      zero_div, mul_zero]

/-- Inclusion-exclusion formula for $\alpha_E(j, t)$. -/
theorem engelAlpha_eq_inclusion_exclusion (j t : ℕ) :
    engelAlpha j t =
      ∑ B ∈ (engelData j t).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (B.card + 1) / ((B.lcm tupleMod : ℕ) : ℝ) := by
  rw [engelAlpha_def, engelLocalDensity_def, engelResidueUnion_eq_dilationUnion]
  exact card_dilationUnion_zero_eq_inclusion_exclusion (engelModulus_pos j t) (engelData j t)
    tupleMod (fun _ hd ↦ tupleMod_dvd_engelModulus hd) engelCoeff

/-- Inclusion-exclusion formula for $\beta_E(j, t)$. -/
theorem engelBeta_eq_inclusion_exclusion (j t : ℕ) :
    engelBeta j t =
      ∑ B ∈ (engelData j t).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (B.card + 1) * (engelCRTIndicator B / ((B.lcm tupleMod : ℕ) : ℝ)) := by
  rw [engelBeta_def, engelLocalDensity_def, engelResidueUnion_eq_dilationUnion,
    card_dilationUnion_one_eq_inclusion_exclusion (engelModulus_pos j t) (engelData j t)
      tupleMod (fun _ hd ↦ tupleMod_dvd_engelModulus hd) engelCoeff]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [engelCRTIndicator_def]
  by_cases h : engelCRTCompat B
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((engelCRTCompat_def B).mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h0 ↦ h ((engelCRTCompat_def B).mpr h0)),
      zero_div, mul_zero]

/-- Lower bound $\alpha_P(j, t) \le D_{j,t}^{(P)}(a)$ from the Cyclic Dilation Lemma. -/
theorem pierceAlpha_le_pierceLocalDensity (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    pierceAlpha j t ≤ pierceLocalDensity j t a := by
  rw [pierceAlpha_def, pierceLocalDensity_def, pierceLocalDensity_def,
    pierceResidueUnion_eq_dilationUnion, pierceResidueUnion_eq_dilationUnion]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cyclic_dilation_one (pierceModulus j t)
    (pierceModulus_pos j t) (pierceData j t) tupleMod
    (fun _ hd ↦ tupleMod_dvd_pierceModulus hd) pierceCoeff a).1) (Nat.cast_nonneg _)

/-- Upper bound $D_{j,t}^{(P)}(a) \le \beta_P(j, t)$ from the Cyclic Dilation Lemma. -/
theorem pierceLocalDensity_le_pierceBeta (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    pierceLocalDensity j t a ≤ pierceBeta j t := by
  rw [pierceBeta_def, pierceLocalDensity_def, pierceLocalDensity_def,
    pierceResidueUnion_eq_dilationUnion, pierceResidueUnion_eq_dilationUnion]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cyclic_dilation_one (pierceModulus j t)
    (pierceModulus_pos j t) (pierceData j t) tupleMod
    (fun _ hd ↦ tupleMod_dvd_pierceModulus hd) pierceCoeff a).2) (Nat.cast_nonneg _)

/-- Inequality $\alpha_P(j, t) \le \beta_P(j, t)$. -/
theorem pierceAlpha_le_pierceBeta (j t : ℕ) : pierceAlpha j t ≤ pierceBeta j t :=
  pierceLocalDensity_le_pierceBeta j t 0

/-- Nonnegativity of $\alpha_P(j, t)$. -/
theorem pierceAlpha_nonneg (j t : ℕ) : 0 ≤ pierceAlpha j t := pierceLocalDensity_nonneg j t 0

/-- Upper bound $\alpha_P(j, t) \le 1$. -/
theorem pierceAlpha_le_one (j t : ℕ) : pierceAlpha j t ≤ 1 := pierceLocalDensity_le_one j t 0

/-- Nonnegativity of $\beta_P(j, t)$. -/
theorem pierceBeta_nonneg (j t : ℕ) : 0 ≤ pierceBeta j t := pierceLocalDensity_nonneg j t 1

/-- Upper bound $\beta_P(j, t) \le 1$. -/
theorem pierceBeta_le_one (j t : ℕ) : pierceBeta j t ≤ 1 := pierceLocalDensity_le_one j t 1

/-- Lower bound $\alpha_E(j, t) \le D_{j,t}^{(E)}(a)$ from the Cyclic Dilation Lemma. -/
theorem engelAlpha_le_engelLocalDensity (j t : ℕ) (a : ZMod (engelModulus j t)) :
    engelAlpha j t ≤ engelLocalDensity j t a := by
  rw [engelAlpha_def, engelLocalDensity_def, engelLocalDensity_def,
    engelResidueUnion_eq_dilationUnion, engelResidueUnion_eq_dilationUnion]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cyclic_dilation_one (engelModulus j t)
    (engelModulus_pos j t) (engelData j t) tupleMod
    (fun _ hd ↦ tupleMod_dvd_engelModulus hd) engelCoeff a).1) (Nat.cast_nonneg _)

/-- Upper bound $D_{j,t}^{(E)}(a) \le \beta_E(j, t)$ from the Cyclic Dilation Lemma. -/
theorem engelLocalDensity_le_engelBeta (j t : ℕ) (a : ZMod (engelModulus j t)) :
    engelLocalDensity j t a ≤ engelBeta j t := by
  rw [engelBeta_def, engelLocalDensity_def, engelLocalDensity_def,
    engelResidueUnion_eq_dilationUnion, engelResidueUnion_eq_dilationUnion]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cyclic_dilation_one (engelModulus j t)
    (engelModulus_pos j t) (engelData j t) tupleMod
    (fun _ hd ↦ tupleMod_dvd_engelModulus hd) engelCoeff a).2) (Nat.cast_nonneg _)

/-- Inequality $\alpha_E(j, t) \le \beta_E(j, t)$. -/
theorem engelAlpha_le_engelBeta (j t : ℕ) : engelAlpha j t ≤ engelBeta j t :=
  engelLocalDensity_le_engelBeta j t 0

/-- Nonnegativity of $\alpha_E(j, t)$. -/
theorem engelAlpha_nonneg (j t : ℕ) : 0 ≤ engelAlpha j t := engelLocalDensity_nonneg j t 0

/-- Upper bound $\alpha_E(j, t) \le 1$. -/
theorem engelAlpha_le_one (j t : ℕ) : engelAlpha j t ≤ 1 := engelLocalDensity_le_one j t 0

/-- Nonnegativity of $\beta_E(j, t)$. -/
theorem engelBeta_nonneg (j t : ℕ) : 0 ≤ engelBeta j t := engelLocalDensity_nonneg j t 1

/-- Upper bound $\beta_E(j, t) \le 1$. -/
theorem engelBeta_le_one (j t : ℕ) : engelBeta j t ≤ 1 := engelLocalDensity_le_one j t 1

/-! ### 2. Partial moduli, partial sums, summability, and limiting series -/

/-- The partial Pierce modulus $L_P(j, T) = \mathrm{lcm}_{j + 1 \le t \le T} M_P(j, t)$. -/
def piercePartialModulus (j T : ℕ) : ℕ := (Finset.Icc (j + 1) T).lcm (pierceModulus j)

/-- Definitional unfolding of `piercePartialModulus`. -/
theorem piercePartialModulus_def (j T : ℕ) :
    piercePartialModulus j T = (Finset.Icc (j + 1) T).lcm (pierceModulus j) := by
  rw [piercePartialModulus]

/-- Positivity of `piercePartialModulus j T`. -/
theorem piercePartialModulus_pos (j T : ℕ) : 0 < piercePartialModulus j T :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun t _ ↦ (pierceModulus_pos j t).ne')

instance instNeZeroPiercePartialModulus (j T : ℕ) : NeZero (piercePartialModulus j T) :=
  ⟨(piercePartialModulus_pos j T).ne'⟩

/-- Divisibility $M_P(j, t) \mid L_P(j, T)$ for $j + 1 \le t \le T$. -/
theorem pierceModulus_dvd_piercePartialModulus {j t T : ℕ} (ht1 : j + 1 ≤ t) (ht2 : t ≤ T) :
    pierceModulus j t ∣ piercePartialModulus j T :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)

/-- The partial Engel modulus $L_E(j, T) = \mathrm{lcm}_{2 \le t \le T} M_E(j, t)$. -/
def engelPartialModulus (j T : ℕ) : ℕ := (Finset.Icc 2 T).lcm (engelModulus j)

/-- Definitional unfolding of `engelPartialModulus`. -/
theorem engelPartialModulus_def (j T : ℕ) :
    engelPartialModulus j T = (Finset.Icc 2 T).lcm (engelModulus j) := by
  rw [engelPartialModulus]

/-- Positivity of `engelPartialModulus j T`. -/
theorem engelPartialModulus_pos (j T : ℕ) : 0 < engelPartialModulus j T :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun t _ ↦ (engelModulus_pos j t).ne')

instance instNeZeroEngelPartialModulus (j T : ℕ) : NeZero (engelPartialModulus j T) :=
  ⟨(engelPartialModulus_pos j T).ne'⟩

/-- Divisibility $M_E(j, t) \mid L_E(j, T)$ for $2 \le t \le T$. -/
theorem engelModulus_dvd_engelPartialModulus {j t T : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ T) :
    engelModulus j t ∣ engelPartialModulus j T :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)

/-- The truncated Pierce density sum
$F_{j,T}^{(P)}(a) = \sum_{t = j + 1}^T D_{j,t}^{(P)}(a \bmod M_P(j, t)) / ((t + 1)(t + 2))$. -/
noncomputable def piercePartialSum (j T : ℕ) (a : ZMod (piercePartialModulus j T)) : ℝ :=
  ∑ t ∈ Finset.Icc (j + 1) T,
    pierceLocalDensity j t (ZMod.cast a) / (((t : ℝ) + 1) * ((t : ℝ) + 2))

/-- Definitional unfolding of `piercePartialSum`. -/
theorem piercePartialSum_def (j T : ℕ) (a : ZMod (piercePartialModulus j T)) :
    piercePartialSum j T a =
      ∑ t ∈ Finset.Icc (j + 1) T,
        pierceLocalDensity j t (ZMod.cast a) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  rw [piercePartialSum]

/-- Evaluation of `piercePartialSum` at `0`. -/
theorem piercePartialSum_zero (j T : ℕ) :
    piercePartialSum j T 0 =
      ∑ t ∈ Finset.Icc (j + 1) T, pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  rw [piercePartialSum_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [ZMod.cast_zero, pierceAlpha_def]

/-- Evaluation of `piercePartialSum` at `1`. -/
theorem piercePartialSum_one (j T : ℕ) :
    piercePartialSum j T 1 =
      ∑ t ∈ Finset.Icc (j + 1) T, pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  rw [piercePartialSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  rw [ZMod.cast_one (pierceModulus_dvd_piercePartialModulus ht1 ht2), pierceBeta_def]

/-- Evaluation of `piercePartialSum` at a natural-number residue. -/
theorem piercePartialSum_natCast (j T n : ℕ) :
    piercePartialSum j T (n : ZMod (piercePartialModulus j T)) =
      ∑ t ∈ Finset.Icc (j + 1) T,
        pierceLocalDensity j t (n : ZMod (pierceModulus j t)) /
          (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  rw [piercePartialSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  rw [ZMod.cast_natCast (pierceModulus_dvd_piercePartialModulus ht1 ht2)]

/-- `piercePartialSum j T a` is minimized at `a = 0`. -/
theorem piercePartialSum_zero_le (j T : ℕ) (a : ZMod (piercePartialModulus j T)) :
    piercePartialSum j T 0 ≤ piercePartialSum j T a := by
  rw [piercePartialSum_zero, piercePartialSum_def]
  exact Finset.sum_le_sum fun t _ ↦
    div_le_div_of_nonneg_right (pierceAlpha_le_pierceLocalDensity j t _) (by positivity)

/-- `piercePartialSum j T a` is maximized at `a = 1`. -/
theorem piercePartialSum_le_one (j T : ℕ) (a : ZMod (piercePartialModulus j T)) :
    piercePartialSum j T a ≤ piercePartialSum j T 1 := by
  rw [piercePartialSum_one, piercePartialSum_def]
  exact Finset.sum_le_sum fun t _ ↦
    div_le_div_of_nonneg_right (pierceLocalDensity_le_pierceBeta j t _) (by positivity)

/-- The truncated Engel density sum
$F_{j,T}^{(E)}(a) = \sum_{t = 2}^T D_{j,t}^{(E)}(a \bmod M_E(j, t)) / (t(t - 1))$. -/
noncomputable def engelPartialSum (j T : ℕ) (a : ZMod (engelPartialModulus j T)) : ℝ :=
  ∑ t ∈ Finset.Icc 2 T,
    engelLocalDensity j t (ZMod.cast a) / ((t : ℝ) * ((t : ℝ) - 1))

/-- Definitional unfolding of `engelPartialSum`. -/
theorem engelPartialSum_def (j T : ℕ) (a : ZMod (engelPartialModulus j T)) :
    engelPartialSum j T a =
      ∑ t ∈ Finset.Icc 2 T,
        engelLocalDensity j t (ZMod.cast a) / ((t : ℝ) * ((t : ℝ) - 1)) := by
  rw [engelPartialSum]

/-- Evaluation of `engelPartialSum` at `0`. -/
theorem engelPartialSum_zero (j T : ℕ) :
    engelPartialSum j T 0 =
      ∑ t ∈ Finset.Icc 2 T, engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) := by
  rw [engelPartialSum_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [ZMod.cast_zero, engelAlpha_def]

/-- Evaluation of `engelPartialSum` at `1`. -/
theorem engelPartialSum_one (j T : ℕ) :
    engelPartialSum j T 1 =
      ∑ t ∈ Finset.Icc 2 T, engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) := by
  rw [engelPartialSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  rw [ZMod.cast_one (engelModulus_dvd_engelPartialModulus ht1 ht2), engelBeta_def]

/-- Evaluation of `engelPartialSum` at a natural-number residue. -/
theorem engelPartialSum_natCast (j T n : ℕ) :
    engelPartialSum j T (n : ZMod (engelPartialModulus j T)) =
      ∑ t ∈ Finset.Icc 2 T,
        engelLocalDensity j t (n : ZMod (engelModulus j t)) / ((t : ℝ) * ((t : ℝ) - 1)) := by
  rw [engelPartialSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  rw [ZMod.cast_natCast (engelModulus_dvd_engelPartialModulus ht1 ht2)]

/-- `engelPartialSum j T a` is minimized at `a = 0`. -/
theorem engelPartialSum_zero_le (j T : ℕ) (a : ZMod (engelPartialModulus j T)) :
    engelPartialSum j T 0 ≤ engelPartialSum j T a := by
  rw [engelPartialSum_zero, engelPartialSum_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).1
  exact div_le_div_of_nonneg_right (engelAlpha_le_engelLocalDensity j t _) (by nlinarith)

/-- `engelPartialSum j T a` is maximized at `a = 1`. -/
theorem engelPartialSum_le_one (j T : ℕ) (a : ZMod (engelPartialModulus j T)) :
    engelPartialSum j T a ≤ engelPartialSum j T 1 := by
  rw [engelPartialSum_one, engelPartialSum_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).1
  exact div_le_div_of_nonneg_right (engelLocalDensity_le_engelBeta j t _) (by nlinarith)

private lemma summable_pierce_weight :
    Summable (fun t : ℕ ↦ (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) := by
  have hsum : HasSum (fun t : ℕ ↦ (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ by positivity)]
    have htele : ∀ N : ℕ,
        ∑ t ∈ Finset.range N, (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; push_cast
        have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
    simp_rw [htele]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact hsum.summable

private lemma summable_engel_weight :
    Summable (fun t : ℕ ↦ if 2 ≤ t then (1 : ℝ) / ((t : ℝ) * ((t : ℝ) - 1)) else 0) := by
  rw [← summable_nat_add_iff 2]
  refine summable_pierce_weight.congr fun k ↦ ?_
  have hle : 2 ≤ k + 2 := by omega
  simp only [hle, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
  ring_nf

private lemma summable_pierce_weighted {k : ℕ} {c : ℕ → ℝ}
    (h0 : ∀ t, 0 ≤ c t) (h1 : ∀ t, c t ≤ 1) :
    Summable (fun t : ℕ ↦ if k ≤ t then c t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0) :=
  summable_pierce_weight.of_nonneg_of_le
    (fun t ↦ by
      split_ifs
      · exact div_nonneg (h0 t) (by positivity)
      · exact le_rfl)
    (fun t ↦ by
      split_ifs
      · exact div_le_div_of_nonneg_right (h1 t) (by positivity)
      · positivity)

private lemma summable_engel_weighted {c : ℕ → ℝ}
    (h0 : ∀ t, 0 ≤ c t) (h1 : ∀ t, c t ≤ 1) :
    Summable (fun t : ℕ ↦ if 2 ≤ t then c t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) :=
  summable_engel_weight.of_nonneg_of_le
    (fun t ↦ by
      split_ifs with ht
      · have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr ht
        exact div_nonneg (h0 t) (by nlinarith)
      · exact le_rfl)
    (fun t ↦ by
      split_ifs with ht
      · have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr ht
        exact div_le_div_of_nonneg_right (h1 t) (by nlinarith)
      · exact le_rfl)

/-- Summability of the Pierce $\liminf$ series terms. -/
theorem summable_pierceAlpha_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if j + 1 ≤ t then pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0) :=
  summable_pierce_weighted (pierceAlpha_nonneg j) (pierceAlpha_le_one j)

/-- Summability of the Pierce $\limsup$ series terms. -/
theorem summable_pierceBeta_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if j + 1 ≤ t then pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0) :=
  summable_pierce_weighted (pierceBeta_nonneg j) (pierceBeta_le_one j)

/-- Summability of the Engel $\liminf$ series terms. -/
theorem summable_engelAlpha_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if 2 ≤ t then engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) :=
  summable_engel_weighted (engelAlpha_nonneg j) (engelAlpha_le_one j)

/-- Summability of the Engel $\limsup$ series terms. -/
theorem summable_engelBeta_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) :=
  summable_engel_weighted (engelBeta_nonneg j) (engelBeta_le_one j)

/-- The Pierce $\liminf$ series $\sum_{t = j + 1}^\infty \alpha_P(j, t) / ((t + 1)(t + 2))$. -/
noncomputable def pierceLiminfSeries (j : ℕ) : ℝ :=
  ∑' t : ℕ, if j + 1 ≤ t then pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0

/-- Definitional unfolding of `pierceLiminfSeries`. -/
theorem pierceLiminfSeries_def (j : ℕ) :
    pierceLiminfSeries j =
      ∑' t : ℕ, if j + 1 ≤ t then pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0 := by
  rw [pierceLiminfSeries]

/-- The Pierce $\limsup$ series $\sum_{t = j + 1}^\infty \beta_P(j, t) / ((t + 1)(t + 2))$. -/
noncomputable def pierceLimsupSeries (j : ℕ) : ℝ :=
  ∑' t : ℕ, if j + 1 ≤ t then pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0

/-- Definitional unfolding of `pierceLimsupSeries`. -/
theorem pierceLimsupSeries_def (j : ℕ) :
    pierceLimsupSeries j =
      ∑' t : ℕ, if j + 1 ≤ t then pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0 := by
  rw [pierceLimsupSeries]

/-- The Engel $\liminf$ series $\sum_{t = 2}^\infty \alpha_E(j, t) / (t(t - 1))$. -/
noncomputable def engelLiminfSeries (j : ℕ) : ℝ :=
  ∑' t : ℕ, if 2 ≤ t then engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0

/-- Definitional unfolding of `engelLiminfSeries`. -/
theorem engelLiminfSeries_def (j : ℕ) :
    engelLiminfSeries j =
      ∑' t : ℕ, if 2 ≤ t then engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := by
  rw [engelLiminfSeries]

/-- The Engel $\limsup$ series $\sum_{t = 2}^\infty \beta_E(j, t) / (t(t - 1))$. -/
noncomputable def engelLimsupSeries (j : ℕ) : ℝ :=
  ∑' t : ℕ, if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0

/-- Definitional unfolding of `engelLimsupSeries`. -/
theorem engelLimsupSeries_def (j : ℕ) :
    engelLimsupSeries j =
      ∑' t : ℕ, if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := by
  rw [engelLimsupSeries]

/-- The Pierce oscillation $\Delta_P(j) = \limsup s_j(n)/n - \liminf s_j(n)/n$. -/
noncomputable def pierceDelta (j : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop -
    Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop

/-- Definitional unfolding of `pierceDelta`. -/
theorem pierceDelta_def (j : ℕ) :
    pierceDelta j =
      Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop -
        Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop := by
  rw [pierceDelta]

/-- The Engel oscillation $\Delta_E(j) = \limsup t_j(n)/n - \liminf t_j(n)/n$. -/
noncomputable def engelDelta (j : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop -
    Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop

/-- Definitional unfolding of `engelDelta`. -/
theorem engelDelta_def (j : ℕ) :
    engelDelta j =
      Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop -
        Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop := by
  rw [engelDelta]

private lemma sum_range_succ_ite_ge (k T : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range (T + 1), (if k ≤ t then g t else 0) = ∑ t ∈ Finset.Icc k T, g t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- The partial Pierce sums at `0` converge to `pierceLiminfSeries j`. -/
theorem tendsto_piercePartialSum_zero (j : ℕ) :
    Tendsto (fun T ↦ piercePartialSum j T 0) atTop (nhds (pierceLiminfSeries j)) := by
  rw [pierceLiminfSeries_def]
  exact ((summable_pierceAlpha_term j).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun T ↦
      (sum_range_succ_ite_ge (j + 1) T _).trans (piercePartialSum_zero j T).symm

/-- The partial Pierce sums at `1` converge to `pierceLimsupSeries j`. -/
theorem tendsto_piercePartialSum_one (j : ℕ) :
    Tendsto (fun T ↦ piercePartialSum j T 1) atTop (nhds (pierceLimsupSeries j)) := by
  rw [pierceLimsupSeries_def]
  exact ((summable_pierceBeta_term j).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun T ↦
      (sum_range_succ_ite_ge (j + 1) T _).trans (piercePartialSum_one j T).symm

/-- The partial Engel sums at `0` converge to `engelLiminfSeries j`. -/
theorem tendsto_engelPartialSum_zero (j : ℕ) :
    Tendsto (fun T ↦ engelPartialSum j T 0) atTop (nhds (engelLiminfSeries j)) := by
  rw [engelLiminfSeries_def]
  exact ((summable_engelAlpha_term j).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun T ↦
      (sum_range_succ_ite_ge 2 T _).trans (engelPartialSum_zero j T).symm

/-- The partial Engel sums at `1` converge to `engelLimsupSeries j`. -/
theorem tendsto_engelPartialSum_one (j : ℕ) :
    Tendsto (fun T ↦ engelPartialSum j T 1) atTop (nhds (engelLimsupSeries j)) := by
  rw [engelLimsupSeries_def]
  exact ((summable_engelBeta_term j).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun T ↦
      (sum_range_succ_ite_ge 2 T _).trans (engelPartialSum_one j T).symm

/-! ### 3. Propositions 2.1–2.4: Liminf and limsup expressions and subsequence attainment -/

private lemma isBoundedUnder_le_of_le_one {f : ℕ → ℝ} (h1 : ∀ n, f n ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop f :=
  ⟨1, Filter.eventually_map.mpr (Eventually.of_forall h1)⟩

private lemma isBoundedUnder_ge_of_nonneg {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) :
    IsBoundedUnder (· ≥ ·) atTop f :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall h0)⟩

private lemma tendsto_factorial_atTop : Tendsto Nat.factorial atTop atTop :=
  tendsto_atTop_mono Nat.self_le_factorial tendsto_id

private lemma tendsto_factorial_add_one_atTop :
    Tendsto (fun m : ℕ ↦ m.factorial + 1) atTop atTop :=
  tendsto_atTop_mono (fun m ↦ Nat.le_succ_of_le (Nat.self_le_factorial m)) tendsto_id

private lemma liminf_eq_of_lower_and_subseq {f : ℕ → ℝ} {L : ℝ} {φ : ℕ → ℕ}
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (hφ : Tendsto φ atTop atTop)
    (hlower : ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ f n)
    (hsub : Tendsto (f ∘ φ) atTop (nhds L)) : liminf f atTop = L := by
  have hbd_le := isBoundedUnder_le_of_le_one h1
  have hbd_ge := isBoundedUnder_ge_of_nonneg h0
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ Filter.liminf_le_of_frequently_le ?_ hbd_ge
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨m, hm1, hm2⟩ := ((hφ.eventually (eventually_ge_atTop N)).and
      (hsub.eventually (Iio_mem_nhds (by linarith : L < L + ε)))).exists
    exact ⟨φ m, hm1, hm2.le⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [Filter.le_liminf_of_le hbd_le.isCoboundedUnder_ge (hlower ε hε)]

private lemma limsup_eq_of_upper_and_subseq {f : ℕ → ℝ} {U : ℝ} {φ : ℕ → ℕ}
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (hφ : Tendsto φ atTop atTop)
    (hupper : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ U + ε)
    (hsub : Tendsto (f ∘ φ) atTop (nhds U)) : limsup f atTop = U := by
  have hbd_le := isBoundedUnder_le_of_le_one h1
  have hbd_ge := isBoundedUnder_ge_of_nonneg h0
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε hε ↦
      Filter.limsup_le_of_le hbd_ge.isCoboundedUnder_le (hupper ε hε)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq : ∃ᶠ n in atTop, U - ε ≤ f n := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨m, hm1, hm2⟩ := ((hφ.eventually (eventually_ge_atTop N)).and
        (hsub.eventually (Ioi_mem_nhds (by linarith : U - ε < U)))).exists
      exact ⟨φ m, hm1, hm2.le⟩
    linarith [Filter.le_limsup_of_frequently_le hfreq hbd_le]

private lemma tendsto_subseq_of_sandwich {f : ℕ → ℝ} {Lmod : ℕ → ℕ}
    {F : (T : ℕ) → ZMod (Lmod T) → ℝ} {C tail : ℕ → ℝ} {N₀ : ℕ → ℕ} {T₀ : ℕ}
    {φ : ℕ → ℕ} {c : (T : ℕ) → ZMod (Lmod T)} {Lval : ℝ}
    (htail : Tendsto tail atTop (nhds 0)) (hφ : Tendsto φ atTop atTop)
    (hφ_cast : ∀ T m, Lmod T ≤ m → (φ m : ZMod (Lmod T)) = c T)
    (hlim : Tendsto (fun T ↦ F T (c T)) atTop (nhds Lval))
    (hle : ∀ T, F T (c T) ≤ Lval)
    (hsandwich : ∀ T, T₀ ≤ T → ∀ n, N₀ T ≤ n →
      F T (n : ZMod (Lmod T)) - C T / (n : ℝ) ≤ f n ∧
        f n ≤ F T (n : ZMod (Lmod T)) + tail T + (C T + 2) / (n : ℝ)) :
    Tendsto (fun m : ℕ ↦ f (φ m)) atTop (nhds Lval) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, ⟨hT0, hT_low⟩, hT_tail⟩ := (((eventually_ge_atTop T₀).and
    (hlim.eventually (Ioi_mem_nhds (by linarith : Lval - ε / 2 < Lval)))).and
    (htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))).exists
  have hCdiv : Tendsto (fun m : ℕ ↦ (C T + 2) / (φ m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop (Lmod T)).and (hφ.eventually (eventually_ge_atTop (N₀ T)))).and
      (hCdiv.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))))
  refine ⟨M, fun (m : ℕ) hm ↦ ?_⟩
  obtain ⟨⟨hmL, hmN⟩, hmC⟩ := hM m hm
  have hs := hsandwich T hT0 (φ m) hmN
  rw [hφ_cast T m hmL] at hs
  have hC_le : C T / (φ m : ℝ) ≤ (C T + 2) / (φ m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2, hle T]

private lemma tendsto_liminf_limsup_of_sandwich {f : ℕ → ℝ} {Lmod : ℕ → ℕ}
    {F : (T : ℕ) → ZMod (Lmod T) → ℝ} {C tail : ℕ → ℝ} {N₀ : ℕ → ℕ} {T₀ : ℕ}
    {L_inf L_sup : ℝ}
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1)
    (hLpos : ∀ T, 0 < Lmod T) (htail : Tendsto tail atTop (nhds 0))
    (hFmin : ∀ T a, F T 0 ≤ F T a) (hFmax : ∀ T a, F T a ≤ F T 1)
    (hlim0 : Tendsto (fun T ↦ F T 0) atTop (nhds L_inf)) (hle0 : ∀ T, F T 0 ≤ L_inf)
    (hlim1 : Tendsto (fun T ↦ F T 1) atTop (nhds L_sup)) (hle1 : ∀ T, F T 1 ≤ L_sup)
    (hsandwich : ∀ T, T₀ ≤ T → ∀ n, N₀ T ≤ n →
      F T (n : ZMod (Lmod T)) - C T / (n : ℝ) ≤ f n ∧
        f n ≤ F T (n : ZMod (Lmod T)) + tail T + (C T + 2) / (n : ℝ)) :
    (Tendsto (fun m : ℕ ↦ f m.factorial) atTop (nhds L_inf) ∧ liminf f atTop = L_inf) ∧
      (Tendsto (fun m : ℕ ↦ f (m.factorial + 1)) atTop (nhds L_sup) ∧ limsup f atTop = L_sup) := by
  have hfac0 : ∀ T m, Lmod T ≤ m → (m.factorial : ZMod (Lmod T)) = 0 := fun T m hm ↦
    (ZMod.natCast_eq_zero_iff m.factorial (Lmod T)).mpr (Nat.dvd_factorial (hLpos T) hm)
  have hfac1 : ∀ T m, Lmod T ≤ m → ((m.factorial + 1 : ℕ) : ZMod (Lmod T)) = 1 := fun T m hm ↦ by
    rw [Nat.cast_add, Nat.cast_one, hfac0 T m hm, zero_add]
  have hsub0 := tendsto_subseq_of_sandwich htail tendsto_factorial_atTop
    hfac0 hlim0 hle0 hsandwich
  have hsub1 := tendsto_subseq_of_sandwich htail tendsto_factorial_add_one_atTop
    hfac1 hlim1 hle1 hsandwich
  have hlower : ∀ ε > 0, ∀ᶠ n in atTop, L_inf - ε ≤ f n := by
    intro ε hε
    obtain ⟨T, hT0, hT_low⟩ := ((eventually_ge_atTop T₀).and
      (hlim0.eventually (Ioi_mem_nhds (by linarith : L_inf - ε / 2 < L_inf)))).exists
    have hCdiv : Tendsto (fun n : ℕ ↦ C T / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (N₀ T),
      hCdiv.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with n hn hCn
    linarith [(hsandwich T hT0 n hn).1, hFmin T (n : ZMod (Lmod T))]
  have hupper : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ L_sup + ε := by
    intro ε hε
    obtain ⟨T, hT0, hT_tail⟩ := ((eventually_ge_atTop T₀).and
      (htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))).exists
    have hCdiv : Tendsto (fun n : ℕ ↦ (C T + 2) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (N₀ T),
      hCdiv.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with n hn hCn
    linarith [(hsandwich T hT0 n hn).2, hFmax T (n : ZMod (Lmod T)), hle1 T]
  exact ⟨⟨hsub0, liminf_eq_of_lower_and_subseq h0 h1 tendsto_factorial_atTop hlower hsub0⟩,
    ⟨hsub1, limsup_eq_of_upper_and_subseq h0 h1 tendsto_factorial_add_one_atTop hupper hsub1⟩⟩

private lemma pierceCard_div_nonneg (j n : ℕ) : 0 ≤ (pierceCard n j : ℝ) / (n : ℝ) := by positivity

private lemma pierceCard_div_le_one (j n : ℕ) : (pierceCard n j : ℝ) / (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact Nat.cast_le.mpr (pierceCard_le_n n j)

private lemma engelCard_div_nonneg (j n : ℕ) : 0 ≤ (engelCard n j : ℝ) / (n : ℝ) := by positivity

private lemma engelCard_div_le_one (j n : ℕ) : (engelCard n j : ℝ) / (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact Nat.cast_le.mpr (engelCard_le_n n j)

private lemma sum_Icc_eq_sum_Icc_add_sum_Ioc {a T b : ℕ} (haT : a ≤ T) (hTb : T ≤ b)
    (g : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc a b, g t = (∑ t ∈ Finset.Icc a T, g t) + ∑ t ∈ Finset.Ioc T b, g t := by
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  · rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1; rw [Finset.mem_Ioc] at ht2; omega

private lemma pierce_sandwich {j T n : ℕ} (hj : 1 ≤ j) (hT : j + 1 ≤ T)
    (hn : max T (T * (T + 2)) ≤ n) :
    piercePartialSum j T (n : ZMod (piercePartialModulus j T)) -
        (∑ t ∈ Finset.Icc (j + 1) T, (2 * (pierceModulus j t : ℝ) + 1)) / (n : ℝ) ≤
      (pierceCard n j : ℝ) / (n : ℝ) ∧
    (pierceCard n j : ℝ) / (n : ℝ) ≤
      piercePartialSum j T (n : ZMod (piercePartialModulus j T)) + 1 / ((T : ℝ) + 2) +
        ((∑ t ∈ Finset.Icc (j + 1) T, (2 * (pierceModulus j t : ℝ) + 1)) + 2) / (n : ℝ) := by
  have hTn : T ≤ n := (le_max_left _ _).trans hn
  have hT2n : T * (T + 2) ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let bnd : ℕ → ℝ := fun t ↦ ((pierceRemainderSet n j ∩ pierceBand n t).card : ℝ)
  let C : ℝ := ∑ t ∈ Finset.Icc (j + 1) T, (2 * (pierceModulus j t : ℝ) + 1)
  have herr : |(∑ t ∈ Finset.Icc (j + 1) T, bnd t / (n : ℝ)) -
      piercePartialSum j T (n : ZMod (piercePartialModulus j T))| ≤ C / (n : ℝ) := by
    rw [piercePartialSum_natCast, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    exact abs_pierceBand_card_div_sub_le hj ht1 (by nlinarith)
  have hsplit := sum_Icc_eq_sum_Icc_add_sum_Ioc hT hTn bnd
  have hle_card : (∑ t ∈ Finset.Icc (j + 1) n, bnd t) ≤ (pierceCard n j : ℝ) := by
    simpa [bnd] using (Nat.cast_le (α := ℝ)).mpr (sum_pierceBand_le_pierceCard (n := n) hj)
  have hcard_le : (pierceCard n j : ℝ) ≤ (∑ t ∈ Finset.Icc (j + 1) n, bnd t) + 1 := by
    simpa [bnd] using (Nat.cast_le (α := ℝ)).mpr (pierceCard_le_sum_pierceBand_add_one (n := n) hj)
  have hlow_sum : (∑ t ∈ Finset.Icc (j + 1) T, bnd t / (n : ℝ)) ≤ (pierceCard n j : ℝ) / n := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hnn : 0 ≤ ∑ t ∈ Finset.Ioc T n, bnd t := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hup_sum : (pierceCard n j : ℝ) / (n : ℝ) ≤
      (∑ t ∈ Finset.Icc (j + 1) T, bnd t / (n : ℝ)) + 1 / ((T : ℝ) + 2) + 2 / (n : ℝ) := by
    have htot : (pierceCard n j : ℝ) ≤
        (∑ t ∈ Finset.Icc (j + 1) T, bnd t) + (n : ℝ) / ((T : ℝ) + 2) + 2 := by
      linarith [sum_pierceBand_gt_le_real n j T]
    have hdiv := div_le_div_of_nonneg_right htot hn_pos.le
    rw [add_div, add_div, Finset.sum_div, div_div, mul_comm ((T : ℝ) + 2),
      ← div_div, div_self hn_pos.ne'] at hdiv
    exact hdiv
  rw [abs_le] at herr
  have hC2 : (C + 2) / (n : ℝ) = C / (n : ℝ) + 2 / (n : ℝ) := add_div C 2 (n : ℝ)
  constructor <;> linarith [herr.1, herr.2]

private lemma engel_sandwich {j T n : ℕ} (hj : 1 ≤ j) (hT : 2 ≤ T) (hn : T ≤ n) :
    engelPartialSum j T (n : ZMod (engelPartialModulus j T)) -
        (∑ t ∈ Finset.Icc 2 T, (2 * (engelModulus j t : ℝ) + 1)) / (n : ℝ) ≤
      (engelCard n j : ℝ) / (n : ℝ) ∧
    (engelCard n j : ℝ) / (n : ℝ) ≤
      engelPartialSum j T (n : ZMod (engelPartialModulus j T)) + 1 / (T : ℝ) +
        ((∑ t ∈ Finset.Icc 2 T, (2 * (engelModulus j t : ℝ) + 1)) + 2) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let bnd : ℕ → ℝ := fun t ↦ ((engelRemainderSet n j ∩ engelBand n t).card : ℝ)
  let C : ℝ := ∑ t ∈ Finset.Icc 2 T, (2 * (engelModulus j t : ℝ) + 1)
  have herr : |(∑ t ∈ Finset.Icc 2 T, bnd t / (n : ℝ)) -
      engelPartialSum j T (n : ZMod (engelPartialModulus j T))| ≤ C / (n : ℝ) := by
    rw [engelPartialSum_natCast, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    exact abs_engelBand_card_div_sub_le hj (Finset.mem_Icc.mp ht).1 hn1
  have hsplit := sum_Icc_eq_sum_Icc_add_sum_Ioc hT (by omega : T ≤ n + 1) bnd
  have hle_card : (∑ t ∈ Finset.Icc 2 (n + 1), bnd t) ≤ (engelCard n j : ℝ) := by
    simpa [bnd] using (Nat.cast_le (α := ℝ)).mpr (sum_engelBand_le_engelCard (n := n) (j := j) hn1)
  have hcard_le : (engelCard n j : ℝ) ≤ (∑ t ∈ Finset.Icc 2 (n + 1), bnd t) + 1 := by
    simpa [bnd] using
      (Nat.cast_le (α := ℝ)).mpr (engelCard_le_sum_engelBand_add_one (n := n) (j := j) hn1)
  have hlow_sum : (∑ t ∈ Finset.Icc 2 T, bnd t / (n : ℝ)) ≤ (engelCard n j : ℝ) / n := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hnn : 0 ≤ ∑ t ∈ Finset.Ioc T (n + 1), bnd t :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hup_sum : (engelCard n j : ℝ) / (n : ℝ) ≤
      (∑ t ∈ Finset.Icc 2 T, bnd t / (n : ℝ)) + 1 / (T : ℝ) + 2 / (n : ℝ) := by
    have htot : (engelCard n j : ℝ) ≤
        (∑ t ∈ Finset.Icc 2 T, bnd t) + (n : ℝ) / (T : ℝ) + 2 := by
      linarith [sum_engelBand_gt_le_real (n := n) (j := j) (by omega : 1 ≤ T)]
    have hdiv := div_le_div_of_nonneg_right htot hn_pos.le
    rw [add_div, add_div, Finset.sum_div, div_div, mul_comm (T : ℝ),
      ← div_div, div_self hn_pos.ne'] at hdiv
    exact hdiv
  rw [abs_le] at herr
  have hC2 : (C + 2) / (n : ℝ) = C / (n : ℝ) + 2 / (n : ℝ) := add_div C 2 (n : ℝ)
  constructor <;> linarith [herr.1, herr.2]

private lemma pierce_liminf_limsup_bundle {j : ℕ} (hj : 1 ≤ j) :
    (Tendsto (fun m : ℕ ↦ (pierceCard m.factorial j : ℝ) / (m.factorial : ℝ)) atTop
        (nhds (pierceLiminfSeries j)) ∧
      liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / (n : ℝ)) atTop = pierceLiminfSeries j) ∧
    (Tendsto (fun m : ℕ ↦ (pierceCard (m.factorial + 1) j : ℝ) / ((m.factorial + 1 : ℕ) : ℝ))
        atTop (nhds (pierceLimsupSeries j)) ∧
      limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / (n : ℝ)) atTop = pierceLimsupSeries j) := by
  refine tendsto_liminf_limsup_of_sandwich
    (Lmod := piercePartialModulus j) (F := piercePartialSum j)
    (C := fun T ↦ ∑ t ∈ Finset.Icc (j + 1) T, (2 * (pierceModulus j t : ℝ) + 1))
    (tail := fun T ↦ (1 : ℝ) / ((T : ℝ) + 2)) (N₀ := fun T ↦ max T (T * (T + 2))) (T₀ := j + 1)
    (pierceCard_div_nonneg j) (pierceCard_div_le_one j) (piercePartialModulus_pos j)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (piercePartialSum_zero_le j) (piercePartialSum_le_one j)
    (tendsto_piercePartialSum_zero j)
    (fun T ↦ by
      rw [piercePartialSum_zero, ← sum_range_succ_ite_ge (j + 1) T, pierceLiminfSeries_def]
      exact (summable_pierceAlpha_term j).sum_le_tsum _ fun t _ ↦ by
        split_ifs
        · exact div_nonneg (pierceAlpha_nonneg j t) (by positivity)
        · exact le_rfl)
    (tendsto_piercePartialSum_one j)
    (fun T ↦ by
      rw [piercePartialSum_one, ← sum_range_succ_ite_ge (j + 1) T, pierceLimsupSeries_def]
      exact (summable_pierceBeta_term j).sum_le_tsum _ fun t _ ↦ by
        split_ifs
        · exact div_nonneg (pierceBeta_nonneg j t) (by positivity)
        · exact le_rfl)
    (fun _ hT _ hn ↦ pierce_sandwich hj hT hn)

private lemma engel_liminf_limsup_bundle {j : ℕ} (hj : 1 ≤ j) :
    (Tendsto (fun m : ℕ ↦ (engelCard m.factorial j : ℝ) / (m.factorial : ℝ)) atTop
        (nhds (engelLiminfSeries j)) ∧
      liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / (n : ℝ)) atTop = engelLiminfSeries j) ∧
    (Tendsto (fun m : ℕ ↦ (engelCard (m.factorial + 1) j : ℝ) / ((m.factorial + 1 : ℕ) : ℝ))
        atTop (nhds (engelLimsupSeries j)) ∧
      limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / (n : ℝ)) atTop = engelLimsupSeries j) := by
  refine tendsto_liminf_limsup_of_sandwich
    (Lmod := engelPartialModulus j) (F := engelPartialSum j)
    (C := fun T ↦ ∑ t ∈ Finset.Icc 2 T, (2 * (engelModulus j t : ℝ) + 1))
    (tail := fun T ↦ (1 : ℝ) / (T : ℝ)) (N₀ := id) (T₀ := 2)
    (engelCard_div_nonneg j) (engelCard_div_le_one j) (engelPartialModulus_pos j)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (engelPartialSum_zero_le j) (engelPartialSum_le_one j)
    (tendsto_engelPartialSum_zero j)
    (fun T ↦ by
      rw [engelPartialSum_zero, ← sum_range_succ_ite_ge 2 T, engelLiminfSeries_def]
      exact (summable_engelAlpha_term j).sum_le_tsum _ fun t _ ↦ by
        split_ifs with ht
        · have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr ht
          exact div_nonneg (engelAlpha_nonneg j t) (by nlinarith)
        · exact le_rfl)
    (tendsto_engelPartialSum_one j)
    (fun T ↦ by
      rw [engelPartialSum_one, ← sum_range_succ_ite_ge 2 T, engelLimsupSeries_def]
      exact (summable_engelBeta_term j).sum_le_tsum _ fun t _ ↦ by
        split_ifs with ht
        · have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr ht
          exact div_nonneg (engelBeta_nonneg j t) (by nlinarith)
        · exact le_rfl)
    (fun _ hT _ hn ↦ engel_sandwich hj hT hn)

/-- Exact series expression for $\liminf_{n \to \infty} s_j(n)/n$ for $j \ge 1$. -/
theorem liminf_pierceCard_div_eq {j : ℕ} (hj : 1 ≤ j) :
    Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop =
      ∑' t : ℕ, if j + 1 ≤ t then pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0 := by
  rw [← pierceLiminfSeries_def]; exact (pierce_liminf_limsup_bundle hj).1.2

/-- Attainment of $\liminf_{n \to \infty} s_j(n)/n$ along the factorial subsequence $(m!)$. -/
theorem tendsto_pierceCard_factorial_div {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto (fun m : ℕ ↦ (pierceCard m.factorial j : ℝ) / (m.factorial : ℝ)) Filter.atTop
      (nhds (∑' t : ℕ,
        if j + 1 ≤ t then pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0)) := by
  rw [← pierceLiminfSeries_def]; exact (pierce_liminf_limsup_bundle hj).1.1

/-- Exact series expression for $\limsup_{n \to \infty} s_j(n)/n$ for $j \ge 1$. -/
theorem limsup_pierceCard_div_eq {j : ℕ} (hj : 1 ≤ j) :
    Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop =
      ∑' t : ℕ, if j + 1 ≤ t then pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0 := by
  rw [← pierceLimsupSeries_def]; exact (pierce_liminf_limsup_bundle hj).2.2

/-- Attainment of $\limsup_{n \to \infty} s_j(n)/n$ along the subsequence $(m! + 1)$. -/
theorem tendsto_pierceCard_factorial_add_one_div {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun m : ℕ ↦ (pierceCard (m.factorial + 1) j : ℝ) / ((m.factorial + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds (∑' t : ℕ,
        if j + 1 ≤ t then pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0)) := by
  rw [← pierceLimsupSeries_def]; exact (pierce_liminf_limsup_bundle hj).2.1

/-- Exact series expression for $\liminf_{n \to \infty} t_j(n)/n$ for $j \ge 1$. -/
theorem liminf_engelCard_div_eq {j : ℕ} (hj : 1 ≤ j) :
    Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop =
      ∑' t : ℕ, if 2 ≤ t then engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := by
  rw [← engelLiminfSeries_def]; exact (engel_liminf_limsup_bundle hj).1.2

/-- Attainment of $\liminf_{n \to \infty} t_j(n)/n$ along the factorial subsequence $(m!)$. -/
theorem tendsto_engelCard_factorial_div {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto (fun m : ℕ ↦ (engelCard m.factorial j : ℝ) / (m.factorial : ℝ)) Filter.atTop
      (nhds (∑' t : ℕ, if 2 ≤ t then engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0)) := by
  rw [← engelLiminfSeries_def]; exact (engel_liminf_limsup_bundle hj).1.1

/-- Exact series expression for $\limsup_{n \to \infty} t_j(n)/n$ for $j \ge 1$. -/
theorem limsup_engelCard_div_eq {j : ℕ} (hj : 1 ≤ j) :
    Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop =
      ∑' t : ℕ, if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := by
  rw [← engelLimsupSeries_def]; exact (engel_liminf_limsup_bundle hj).2.2

/-- Attainment of $\limsup_{n \to \infty} t_j(n)/n$ along the subsequence $(m! + 1)$. -/
theorem tendsto_engelCard_factorial_add_one_div {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun m : ℕ ↦ (engelCard (m.factorial + 1) j : ℝ) / ((m.factorial + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds (∑' t : ℕ, if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0)) := by
  rw [← engelLimsupSeries_def]; exact (engel_liminf_limsup_bundle hj).2.1

/-- For every `j`, $\liminf s_j(n)/n \le \limsup s_j(n)/n$. -/
theorem liminf_pierceCard_div_le_limsup (j : ℕ) :
    Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop :=
  Filter.liminf_le_limsup (isBoundedUnder_le_of_le_one (pierceCard_div_le_one j))
    (isBoundedUnder_ge_of_nonneg (pierceCard_div_nonneg j))

/-- For every `j`, $\liminf t_j(n)/n \le \limsup t_j(n)/n$. -/
theorem liminf_engelCard_div_le_limsup (j : ℕ) :
    Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop :=
  Filter.liminf_le_limsup (isBoundedUnder_le_of_le_one (engelCard_div_le_one j))
    (isBoundedUnder_ge_of_nonneg (engelCard_div_nonneg j))

/-- Summability of the Pierce oscillation difference series. -/
theorem summable_pierceDelta_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if j + 1 ≤ t then (pierceBeta j t - pierceAlpha j t) / (((t : ℝ) + 1) * ((t : ℝ) + 2))
      else 0) :=
  ((summable_pierceBeta_term j).sub (summable_pierceAlpha_term j)).congr fun t ↦ by
    split_ifs <;> simp [sub_div]

/-- Expression for `pierceDelta j` as `pierceLimsupSeries j - pierceLiminfSeries j`. -/
theorem pierceDelta_eq_sub {j : ℕ} (hj : 1 ≤ j) :
    pierceDelta j = pierceLimsupSeries j - pierceLiminfSeries j := by
  rw [pierceDelta_def, limsup_pierceCard_div_eq hj, liminf_pierceCard_div_eq hj,
    pierceLimsupSeries_def, pierceLiminfSeries_def]

/-- Exact series expression for $\Delta_P(j)$. -/
theorem pierceDelta_eq_tsum {j : ℕ} (hj : 1 ≤ j) :
    pierceDelta j =
      ∑' t : ℕ,
        if j + 1 ≤ t then (pierceBeta j t - pierceAlpha j t) / (((t : ℝ) + 1) * ((t : ℝ) + 2))
        else 0 := by
  rw [pierceDelta_eq_sub hj, pierceLimsupSeries_def, pierceLiminfSeries_def,
    ← (summable_pierceBeta_term j).tsum_sub (summable_pierceAlpha_term j)]
  exact tsum_congr fun t ↦ by split_ifs <;> simp [sub_div]

/-- Summability of the Engel oscillation difference series. -/
theorem summable_engelDelta_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if 2 ≤ t then (engelBeta j t - engelAlpha j t) / ((t : ℝ) * ((t : ℝ) - 1)) else 0) :=
  ((summable_engelBeta_term j).sub (summable_engelAlpha_term j)).congr fun t ↦ by
    split_ifs <;> simp [sub_div]

/-- Expression for `engelDelta j` as `engelLimsupSeries j - engelLiminfSeries j`. -/
theorem engelDelta_eq_sub {j : ℕ} (hj : 1 ≤ j) :
    engelDelta j = engelLimsupSeries j - engelLiminfSeries j := by
  rw [engelDelta_def, limsup_engelCard_div_eq hj, liminf_engelCard_div_eq hj,
    engelLimsupSeries_def, engelLiminfSeries_def]

/-- Exact series expression for $\Delta_E(j)$. -/
theorem engelDelta_eq_tsum {j : ℕ} (hj : 1 ≤ j) :
    engelDelta j =
      ∑' t : ℕ,
        if 2 ≤ t then (engelBeta j t - engelAlpha j t) / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := by
  rw [engelDelta_eq_sub hj, engelLimsupSeries_def, engelLiminfSeries_def,
    ← (summable_engelBeta_term j).tsum_sub (summable_engelAlpha_term j)]
  exact tsum_congr fun t ↦ by split_ifs <;> simp [sub_div]

/-- If `liminf f atTop < limsup f atTop`, then `f` has no real limit. -/
theorem not_exists_tendsto_of_liminf_lt_limsup {f : ℕ → ℝ}
    (h : Filter.liminf f Filter.atTop < Filter.limsup f Filter.atTop) :
    ¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩; rw [hL.liminf_eq, hL.limsup_eq] at h; exact lt_irrefl L h

/-- Strict positivity of `pierceDelta j` implies that `s_j(n) / n` has no real limit. -/
theorem not_exists_tendsto_pierceCard_div_of_pos_delta {j : ℕ} (h : 0 < pierceDelta j) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop (nhds L) :=
  not_exists_tendsto_of_liminf_lt_limsup (sub_pos.mp (pierceDelta_def j ▸ h))

/-- Strict positivity of `engelDelta j` implies that `t_j(n) / n` has no real limit. -/
theorem not_exists_tendsto_engelCard_div_of_pos_delta {j : ℕ} (h : 0 < engelDelta j) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop (nhds L) :=
  not_exists_tendsto_of_liminf_lt_limsup (sub_pos.mp (engelDelta_def j ▸ h))

/-! ### 4. Monotonicity of $\alpha_\sigma(j, t)$ and summation by parts -/

/-- Divisibility monotonicity $M_P(j, t_1) \mid M_P(j, t_2)$ for $t_1 \le t_2$. -/
theorem pierceModulus_dvd_of_le {j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    pierceModulus j t₁ ∣ pierceModulus j t₂ :=
  Finset.lcm_dvd fun _ hd ↦ tupleMod_dvd_pierceModulus (pierceData_mono ht hd)

/-- Divisibility monotonicity $M_E(j, t_1) \mid M_E(j, t_2)$ for $t_1 \le t_2$. -/
theorem engelModulus_dvd_of_le {j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    engelModulus j t₁ ∣ engelModulus j t₂ :=
  Finset.lcm_dvd fun _ hd ↦ tupleMod_dvd_engelModulus (engelData_mono ht hd)

private lemma dilationUnion_zero_density_mono {ι : Type*} {M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM : M₁ ∣ M₂)
    {I₁ I₂ : Finset ι} (hI : I₁ ⊆ I₂) {m : ι → ℕ}
    (hm₁ : ∀ i ∈ I₁, m i ∣ M₁) (b : ι → ℤ) :
    ((dilationUnion M₁ I₁ m b 0).card : ℝ) / (M₁ : ℝ) ≤
      ((dilationUnion M₂ I₂ m b 0).card : ℝ) / (M₂ : ℝ) := by
  have : NeZero M₁ := ⟨hM₁.ne'⟩
  have : NeZero M₂ := ⟨hM₂.ne'⟩
  let lifted : Finset (ZMod M₂) :=
    Finset.univ.filter fun x : ZMod M₂ ↦ (x.val : ZMod M₁) ∈ dilationUnion M₁ I₁ m b 0
  have hlift_card : M₁ * lifted.card = M₂ * (dilationUnion M₁ I₁ m b 0).card := by
    simpa [lifted, Finset.filter_mem_eq_inter] using
      ZMod.mul_card_filter_natCast_val hM (fun y : ZMod M₁ ↦ y ∈ dilationUnion M₁ I₁ m b 0)
  have hsub : lifted ⊆ dilationUnion M₂ I₂ m b 0 := by
    intro x hx
    rw [Finset.mem_filter, mem_dilationUnion_zero hM₁] at hx
    rw [mem_dilationUnion_zero hM₂]
    obtain ⟨_, i, hi, hmod⟩ := hx
    refine ⟨i, hI hi, ?_⟩
    have hval_mod : ((x.val : ZMod M₁).val : ℤ) ≡ (x.val : ℤ) [ZMOD m i] := by
      rw [ZMod.val_natCast]
      exact Int.natCast_modEq_iff.mpr ((Nat.mod_modEq x.val M₁).of_dvd (hm₁ i hi))
    exact hval_mod.symm.trans hmod
  have hnat_le : (dilationUnion M₁ I₁ m b 0).card * M₂ ≤
      (dilationUnion M₂ I₂ m b 0).card * M₁ := by
    calc (dilationUnion M₁ I₁ m b 0).card * M₂
        = M₁ * lifted.card := by rw [mul_comm, ← hlift_card]
      _ ≤ M₁ * (dilationUnion M₂ I₂ m b 0).card := Nat.mul_le_mul_left M₁ (Finset.card_le_card hsub)
      _ = (dilationUnion M₂ I₂ m b 0).card * M₁ := mul_comm _ _
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM₁) (Nat.cast_pos.mpr hM₂)]
  exact_mod_cast hnat_le

/-- Monotonicity $\alpha_P(j, t_1) \le \alpha_P(j, t_2)$ for $t_1 \le t_2$. -/
theorem pierceAlpha_mono {j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    pierceAlpha j t₁ ≤ pierceAlpha j t₂ := by
  rw [pierceAlpha_def, pierceAlpha_def, pierceLocalDensity_def, pierceLocalDensity_def,
    pierceResidueUnion_eq_dilationUnion, pierceResidueUnion_eq_dilationUnion]
  exact dilationUnion_zero_density_mono (pierceModulus_pos j t₁) (pierceModulus_pos j t₂)
    (pierceModulus_dvd_of_le ht) (pierceData_mono ht)
    (fun _ hd ↦ tupleMod_dvd_pierceModulus hd) pierceCoeff

/-- Monotonicity $\alpha_E(j, t_1) \le \alpha_E(j, t_2)$ for $t_1 \le t_2$. -/
theorem engelAlpha_mono {j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    engelAlpha j t₁ ≤ engelAlpha j t₂ := by
  rw [engelAlpha_def, engelAlpha_def, engelLocalDensity_def, engelLocalDensity_def,
    engelResidueUnion_eq_dilationUnion, engelResidueUnion_eq_dilationUnion]
  exact dilationUnion_zero_density_mono (engelModulus_pos j t₁) (engelModulus_pos j t₂)
    (engelModulus_dvd_of_le ht) (engelData_mono ht)
    (fun _ hd ↦ tupleMod_dvd_engelModulus hd) engelCoeff

private lemma finite_summation_by_parts_pierce (a : ℕ → ℝ) (k n : ℕ) :
    (∑ t ∈ Finset.Icc k (k + n), a t / (((t : ℝ) + 1) * ((t : ℝ) + 2))) =
      a k / ((k : ℝ) + 1) +
        (∑ t ∈ Finset.Icc (k + 1) (k + n), (a t - a (t - 1)) / ((t : ℝ) + 1)) -
        a (k + n) / (((k + n : ℕ) : ℝ) + 2) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty (by omega : ¬ k + 1 ≤ k), Finset.sum_empty, add_zero]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  | succ n ih =>
    have hIcc1 : Finset.Icc k (k + (n + 1)) = insert (k + n + 1) (Finset.Icc k (k + n)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc (k + 1) (k + (n + 1)) =
        insert (k + n + 1) (Finset.Icc (k + 1) (k + n)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), ih, hIcc2, Finset.sum_insert (by simp)]
    have hsub : k + n + 1 - 1 = k + n := by omega
    have heq : k + (n + 1) = k + n + 1 := by omega
    rw [hsub, heq]
    have h1 : ((k + n : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have h2 : ((k + n : ℕ) : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma summation_by_parts_pierce_general {a : ℕ → ℝ} (k : ℕ)
    (hmono : Monotone a) (h0 : ∀ t, 0 ≤ a t) (h1 : ∀ t, a t ≤ 1) :
    HasSum
      (fun t : ℕ ↦ if k + 1 ≤ t then (a t - a (t - 1)) / ((t : ℝ) + 1) else 0)
      ((∑' t : ℕ, if k ≤ t then a t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0) -
        a k / ((k : ℝ) + 1)) := by
  have hnonneg : ∀ t : ℕ, 0 ≤ if k + 1 ≤ t then (a t - a (t - 1)) / ((t : ℝ) + 1) else 0 :=
    fun t ↦ by
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr (hmono (Nat.sub_le t 1))) (by positivity)
      · exact le_rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∑ t ∈ Finset.Icc k (k + n), a t / (((t : ℝ) + 1) * ((t : ℝ) + 2)))
      atTop (nhds (∑' t : ℕ, if k ≤ t then a t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0)) := by
    refine ((summable_pierce_weighted h0 h1).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat (k + 1))).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show n + (k + 1) = (k + n) + 1 by omega, sum_range_succ_ite_ge]
  have hlim_rem : Tendsto (fun n : ℕ ↦ a (k + n) / (((k + n : ℕ) : ℝ) + 2)) atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (h0 _) (by positivity))
      (fun n ↦ div_le_div_of_nonneg_right (h1 _) (by positivity)) ?_
    have hden : Tendsto (fun n : ℕ ↦ (((k + n : ℕ) : ℝ) + 2)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).congr
        fun n ↦ by simp [add_comm]).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  have hlim_shifted : Tendsto
      (fun n : ℕ ↦ ∑ t ∈ Finset.Icc (k + 1) (k + n), (a t - a (t - 1)) / ((t : ℝ) + 1))
      atTop (nhds ((∑' t : ℕ, if k ≤ t then a t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0) -
        a k / ((k : ℝ) + 1))) := by
    have hcomb := (hlim_lhs.sub (tendsto_const_nhds (x := a k / ((k : ℝ) + 1)))).add hlim_rem
    rw [add_zero] at hcomb
    exact hcomb.congr fun n ↦ by linarith [finite_summation_by_parts_pierce a k n]
  rw [← tendsto_add_atTop_iff_nat (k + 1)]
  refine hlim_shifted.congr fun n ↦ ?_
  rw [show n + (k + 1) = (k + n) + 1 by omega, sum_range_succ_ite_ge]

private lemma summation_by_parts_engel_general {a : ℕ → ℝ}
    (hmono : Monotone a) (h0 : ∀ t, 0 ≤ a t) (h1 : ∀ t, a t ≤ 1) :
    HasSum
      (fun t : ℕ ↦ if 2 ≤ t then (a (t + 1) - a t) / (t : ℝ) else 0)
      ((∑' t : ℕ, if 2 ≤ t then a t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) - a 2) := by
  have hb := summation_by_parts_pierce_general (a := fun m ↦ a (m + 2)) 0
    (fun _ _ h ↦ hmono (Nat.add_le_add_right h 2)) (fun m ↦ h0 (m + 2)) (fun m ↦ h1 (m + 2))
  have htsum : (∑' t : ℕ, if 2 ≤ t then a t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
      ∑' m : ℕ, if 0 ≤ m then a (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) else 0 := by
    have hsum := summable_engel_weighted h0 h1
    have hsum1 : Summable (fun b : ℕ ↦
        if 2 ≤ b + 1 then a (b + 1) / (((b + 1 : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) - 1)) else 0) :=
      (summable_nat_add_iff 1).mpr hsum
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp only [Nat.not_le_of_lt (by omega : 0 < 2), Nat.not_le_of_lt (by omega : 1 < 2),
      ↓reduceIte, zero_add]
    refine tsum_congr fun m ↦ ?_
    have h2 : 2 ≤ m + 1 + 1 := by omega
    simp only [h2, Nat.zero_le, ↓reduceIte, show m + 1 + 1 = m + 2 by omega]
    push_cast; ring_nf
  rw [htsum, ← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.not_le_of_lt (by omega : 0 < 2), ↓reduceIte, sub_zero]
  have hval : (a (0 + 2) / (((0 : ℕ) : ℝ) + 1)) = a 2 := by simp
  rw [hval] at hb
  refine hb.congr_fun fun m ↦ ?_
  have hcond : 1 ≤ m ↔ 2 ≤ m + 1 := by omega
  by_cases hm : 1 ≤ m
  · have hm2 : 2 ≤ m + 1 := hcond.mp hm
    simp only [hm, hm2, ↓reduceIte, show m - 1 + 2 = m + 1 by omega, Nat.cast_add, Nat.cast_one]
  · have hm2 : ¬ 2 ≤ m + 1 := fun h ↦ hm (hcond.mpr h)
    simp only [hm, hm2, ↓reduceIte]

/-- Summability of the summation-by-parts difference series for $\alpha_P(j, t)$. -/
theorem summable_pierceAlpha_diff_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if j + 2 ≤ t then (pierceAlpha j t - pierceAlpha j (t - 1)) / ((t : ℝ) + 1) else 0) :=
  (summation_by_parts_pierce_general (j + 1) (fun _ _ ht ↦ pierceAlpha_mono ht)
    (pierceAlpha_nonneg j) (pierceAlpha_le_one j)).summable

/-- Summation-by-parts identity for the Pierce $\liminf$ series. -/
theorem pierceLiminfSeries_eq_summation_by_parts (j : ℕ) :
    (∑' t : ℕ, if j + 1 ≤ t then pierceAlpha j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0) =
      pierceAlpha j (j + 1) / ((j : ℝ) + 2) +
        ∑' t : ℕ,
          if j + 2 ≤ t then (pierceAlpha j t - pierceAlpha j (t - 1)) / ((t : ℝ) + 1) else 0 := by
  have h := (summation_by_parts_pierce_general (j + 1) (fun _ _ ht ↦ pierceAlpha_mono ht)
    (pierceAlpha_nonneg j) (pierceAlpha_le_one j)).tsum_eq
  push_cast at h
  have h2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
  rw [h2] at h
  linarith

/-- Summability of the summation-by-parts difference series for $\alpha_E(j, t)$. -/
theorem summable_engelAlpha_diff_term (j : ℕ) :
    Summable (fun t : ℕ ↦
      if 2 ≤ t then (engelAlpha j (t + 1) - engelAlpha j t) / (t : ℝ) else 0) :=
  (summation_by_parts_engel_general (fun _ _ ht ↦ engelAlpha_mono ht)
    (engelAlpha_nonneg j) (engelAlpha_le_one j)).summable

/-- Summation-by-parts identity for the Engel $\liminf$ series. -/
theorem engelLiminfSeries_eq_summation_by_parts (j : ℕ) :
    (∑' t : ℕ, if 2 ≤ t then engelAlpha j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
      engelAlpha j 2 +
        ∑' t : ℕ,
          if 2 ≤ t then (engelAlpha j (t + 1) - engelAlpha j t) / (t : ℝ) else 0 := by
  have h := (summation_by_parts_engel_general (fun _ _ ht ↦ engelAlpha_mono ht)
    (engelAlpha_nonneg j) (engelAlpha_le_one j)).tsum_eq
  linarith

end Papers.arxiv_2609_24412
