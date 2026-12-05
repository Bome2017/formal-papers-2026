module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason LaRuez, Brendan Rooney, "Preferential
   Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs", arXiv:2608.09788,
   https://arxiv.org/abs/2608.09788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp

/-!
# Stationary Hyperdegree Distribution of Generalized Preferential Attachment

This module formalizes the analytical stationary hyperdegree distribution, complementary cumulative
distribution function (CCDF), recursive characterization, power-law tail asymptotics, probability
normalization, and finite mean hyperdegree for the generalized preferential attachment hypergraph
model of LaRuez and Rooney (`arXiv:2608.09788`), under standard Lean axioms.

Given limiting new-node-to-edge-size ratio `p < 1` (with `0 < p < 1` in the interior regime
`p = \overline{X} / \overline{Y}`), the stationary hyperdegree distribution is
$$P(d) = \frac{\Gamma(d)\,\Gamma\left(\frac{1}{1-p}+1\right)}
              {(1-p)\,\Gamma\left(\frac{1}{1-p}+d+1\right)}, \qquad d \ge 1,$$
with `P 0 = 0`, matching both the product form solving the stationary master-equation recursion and
the `\xi`-parametrization with `\xi = 1 / (1 - p) = \overline{Y} / (\overline{Y} - \overline{X})`.

## Main declarations

* `powerLawExponent`, `stationaryDist`, `stationaryDistProduct`, `stationaryDistXi`,
  `stationaryCCDF`, `SatisfiesStationaryRecursion`: closed-form, product, `\xi`-parameterized,
  CCDF, and recursive descriptions of the stationary hyperdegree law, with `_def` lemmas.
* `stationaryDistProduct_satisfiesRecursion`, `existsUnique_satisfiesStationaryRecursion`,
  `Gamma_inv_one_sub_add_nat_add_one`, `stationaryDist_eq_stationaryDistProduct`,
  `stationaryDist_satisfiesRecursion`, `stationaryDist_eq_stationaryDistXi`,
  `stationaryDist_eq_stationaryDistXi_of_means`: equivalence of the recursive, product, Gamma, and
  `\xi`-parameterized forms.
* `stationaryCCDF_zero`, `stationaryCCDF_pos`, `stationaryCCDF_succ`,
  `stationaryCCDF_eq_one_sub_sum`, `stationaryCCDF_eq_sum_add`, `stationaryCCDF_eq_tsum_tail`:
  closed-form CCDF identities and telescoping tail sums.
* `tendsto_real_Gamma_nat_div_Gamma_add_mul_rpow`, `tendsto_stationaryDist_div_rpow`,
  `tendsto_stationaryCCDF_div_rpow`, `tendsto_stationaryCCDF_atTop_zero`: rigorous asymptotic
  equivalences derived from `PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp`.
* `hasSum_stationaryDist_one`, `stationaryPMF`, `hasSum_mul_stationaryDist`: probability
  normalization (`\sum_{d=0}^\infty P(d) = 1`), construction of the `PMF \mathbb{N}` value, and
  finite mean hyperdegree `\sum_{d=0}^\infty d\,P(d) = 1 / p` for `0 < p < 1`.

## Source correspondence

* `Simpliciality_Hypergraphs.tex`:
  Theorem 1, Corollary 1, Section 3.3, Appendix A (`\label{a:derivation}`: `\eqref{eq:recursion}`,
  `\eqref{eq:inductform}`, `\eqref{eq:gammadist}`, and power-law tail), and Appendix B.

## Formalization Notes

None in the closed-form, recursive, CCDF, normalization, or power-law tail statements formalized
here.
-/

public section

noncomputable section

open Real Filter Set Topology Finset
open scoped NNReal ENNReal

namespace Papers.arxiv_2608_09788

/-! ### Definitions -/

/-- Power-law exponent `\gamma(p) = 1 / (1 - p) + 1` of the stationary hyperdegree
distribution. -/
@[expose] def powerLawExponent (p : ℝ) : ℝ :=
  1 / (1 - p) + 1

/-- Definitional unfolding of `powerLawExponent`. -/
theorem powerLawExponent_def (p : ℝ) :
    powerLawExponent p = 1 / (1 - p) + 1 := rfl

/-- Closed-form Gamma representation of the stationary hyperdegree distribution `P(d)` for
parameter `p` (supported on `d \ge 1`, with value `0` at `d = 0`). -/
@[expose] def stationaryDist (p : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else
    Real.Gamma (d : ℝ) * Real.Gamma (1 / (1 - p) + 1) /
      ((1 - p) * Real.Gamma (1 / (1 - p) + (d : ℝ) + 1))

/-- Definitional unfolding of `stationaryDist`. -/
theorem stationaryDist_def (p : ℝ) (d : ℕ) :
    stationaryDist p d =
      if d = 0 then 0
      else
        Real.Gamma (d : ℝ) * Real.Gamma (1 / (1 - p) + 1) /
          ((1 - p) * Real.Gamma (1 / (1 - p) + (d : ℝ) + 1)) := rfl

/-- Value of `stationaryDist` at hyperdegree `0`. -/
@[simp]
theorem stationaryDist_zero (p : ℝ) : stationaryDist p 0 = 0 := by
  simp [stationaryDist_def]

/-- Closed-form evaluation of `stationaryDist` for nonzero hyperdegree `d`. -/
theorem stationaryDist_of_ne_zero (p : ℝ) {d : ℕ} (hd : d ≠ 0) :
    stationaryDist p d =
      Real.Gamma (d : ℝ) * Real.Gamma (1 / (1 - p) + 1) /
        ((1 - p) * Real.Gamma (1 / (1 - p) + (d : ℝ) + 1)) := by
  simp [stationaryDist_def, hd]

/-- Closed-form evaluation of `stationaryDist` at successor hyperdegree `d + 1`. -/
theorem stationaryDist_succ (p : ℝ) (d : ℕ) :
    stationaryDist p (d + 1) =
      Real.Gamma ((d : ℝ) + 1) * Real.Gamma (1 / (1 - p) + 1) /
        ((1 - p) * Real.Gamma (1 / (1 - p) + ((d : ℝ) + 1) + 1)) := by
  simpa [Nat.cast_add, Nat.cast_one] using stationaryDist_of_ne_zero p (Nat.succ_ne_zero d)

/-- Inductive product form of the stationary hyperdegree distribution solving the mean-field
stationary recursion. -/
@[expose] def stationaryDistProduct (p : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else
    ((d - 1).factorial : ℝ) * (1 - p) ^ (d - 1) /
      ∏ k ∈ Finset.Icc 1 d, (1 + (k : ℝ) * (1 - p))

/-- Definitional unfolding of `stationaryDistProduct`. -/
theorem stationaryDistProduct_def (p : ℝ) (d : ℕ) :
    stationaryDistProduct p d =
      if d = 0 then 0
      else
        ((d - 1).factorial : ℝ) * (1 - p) ^ (d - 1) /
          ∏ k ∈ Finset.Icc 1 d, (1 + (k : ℝ) * (1 - p)) := rfl

/-- Value of `stationaryDistProduct` at hyperdegree `0`. -/
@[simp]
theorem stationaryDistProduct_zero (p : ℝ) : stationaryDistProduct p 0 = 0 := by
  simp [stationaryDistProduct_def]

/-- Product evaluation of `stationaryDistProduct` for nonzero hyperdegree `d`. -/
theorem stationaryDistProduct_of_ne_zero (p : ℝ) {d : ℕ} (hd : d ≠ 0) :
    stationaryDistProduct p d =
      ((d - 1).factorial : ℝ) * (1 - p) ^ (d - 1) /
        ∏ k ∈ Finset.Icc 1 d, (1 + (k : ℝ) * (1 - p)) := by
  simp [stationaryDistProduct_def, hd]

/-- Alternative `\xi`-parametrization of the stationary hyperdegree distribution, where
`\xi = 1 / (1 - p)`. -/
@[expose] def stationaryDistXi (ξ : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else
    (ξ / (ξ + 1)) * ∏ k ∈ Finset.Icc 1 (d - 1), ((k : ℝ) / (ξ + 1 + (k : ℝ)))

/-- Definitional unfolding of `stationaryDistXi`. -/
theorem stationaryDistXi_def (ξ : ℝ) (d : ℕ) :
    stationaryDistXi ξ d =
      if d = 0 then 0
      else
        (ξ / (ξ + 1)) * ∏ k ∈ Finset.Icc 1 (d - 1), ((k : ℝ) / (ξ + 1 + (k : ℝ))) := rfl

/-- Value of `stationaryDistXi` at hyperdegree `0`. -/
@[simp]
theorem stationaryDistXi_zero (ξ : ℝ) : stationaryDistXi ξ 0 = 0 := by
  simp [stationaryDistXi_def]

/-- Evaluation of `stationaryDistXi` for nonzero hyperdegree `d`. -/
theorem stationaryDistXi_of_ne_zero (ξ : ℝ) {d : ℕ} (hd : d ≠ 0) :
    stationaryDistXi ξ d =
      (ξ / (ξ + 1)) * ∏ k ∈ Finset.Icc 1 (d - 1), ((k : ℝ) / (ξ + 1 + (k : ℝ))) := by
  simp [stationaryDistXi_def, hd]

/-- Closed-form Gamma representation of the stationary complementary cumulative distribution
function `\mathrm{CCDF}(d) = \sum_{k > d} P(k)`. -/
@[expose] def stationaryCCDF (p : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (1 / (1 - p) + 1) * Real.Gamma ((d : ℝ) + 1) /
    Real.Gamma (1 / (1 - p) + (d : ℝ) + 1)

/-- Definitional unfolding of `stationaryCCDF`. -/
theorem stationaryCCDF_def (p : ℝ) (d : ℕ) :
    stationaryCCDF p d =
      Real.Gamma (1 / (1 - p) + 1) * Real.Gamma ((d : ℝ) + 1) /
        Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) := rfl

/-- Stationary mean-field master-equation recursion satisfied by `P : \mathbb{N} \to \mathbb{R}`
at parameter `p`: `P 0 = 0` and for `1 \le d`,
`P d = ((d - 1) * (1 - p) * P (d - 1) + 1_{d = 1}) / (1 + d * (1 - p))`. -/
@[expose] def SatisfiesStationaryRecursion (p : ℝ) (P : ℕ → ℝ) : Prop :=
  P 0 = 0 ∧
    ∀ d : ℕ, 1 ≤ d →
      P d = ((d - 1 : ℝ) * (1 - p) * P (d - 1) + (if d = 1 then 1 else 0)) /
        (1 + (d : ℝ) * (1 - p))

/-- Definitional unfolding of `SatisfiesStationaryRecursion`. -/
theorem satisfiesStationaryRecursion_def (p : ℝ) (P : ℕ → ℝ) :
    SatisfiesStationaryRecursion p P =
      (P 0 = 0 ∧
        ∀ d : ℕ, 1 ≤ d →
          P d = ((d - 1 : ℝ) * (1 - p) * P (d - 1) + (if d = 1 then 1 else 0)) /
            (1 + (d : ℝ) * (1 - p))) := rfl

/-- Characterization of `SatisfiesStationaryRecursion` as a conjunction. -/
theorem satisfiesStationaryRecursion_iff (p : ℝ) (P : ℕ → ℝ) :
    SatisfiesStationaryRecursion p P ↔
      P 0 = 0 ∧
        ∀ d : ℕ, 1 ≤ d →
          P d = ((d - 1 : ℝ) * (1 - p) * P (d - 1) + (if d = 1 then 1 else 0)) /
            (1 + (d : ℝ) * (1 - p)) := Iff.rfl

/-! ### Algebraic identities, recursion, and uniqueness -/

private theorem one_sub_pos_of_lt_one {p : ℝ} (hp : p < 1) : 0 < 1 - p :=
  sub_pos.mpr hp

private theorem one_add_mul_one_sub_pos {p : ℝ} (hp : p < 1) (k : ℕ) :
    0 < 1 + (k : ℝ) * (1 - p) := by
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
  positivity

private theorem prod_Icc_one_add_mul_pos {p : ℝ} (hp : p < 1) (d : ℕ) :
    0 < ∏ k ∈ Finset.Icc 1 d, (1 + (k : ℝ) * (1 - p)) :=
  Finset.prod_pos fun k _ ↦ one_add_mul_one_sub_pos hp k

private theorem gamma_inv_one_sub_add_one_pos {p : ℝ} (hp : p < 1) :
    0 < Real.Gamma (1 / (1 - p) + 1) := by
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
  exact Real.Gamma_pos_of_pos (by positivity)

private theorem gamma_inv_one_sub_add_nat_add_one_pos {p : ℝ} (hp : p < 1) (d : ℕ) :
    0 < Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) := by
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
  exact Real.Gamma_pos_of_pos (by positivity)

/-- Base-case evaluation `stationaryDistProduct p 1 = 1 / (2 - p)`. -/
theorem stationaryDistProduct_at_one (p : ℝ) :
    stationaryDistProduct p 1 = 1 / (2 - p) := by
  rw [stationaryDistProduct_of_ne_zero p one_ne_zero]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
    Finset.Icc_self, Finset.prod_singleton, one_mul]
  ring

/-- For every `p < 1`, the product form `stationaryDistProduct p` satisfies the stationary
master-equation recursion `SatisfiesStationaryRecursion p`. -/
theorem stationaryDistProduct_satisfiesRecursion {p : ℝ} (hp : p < 1) :
    SatisfiesStationaryRecursion p (stationaryDistProduct p) := by
  refine ⟨stationaryDistProduct_zero p, ?_⟩
  intro d hd
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [stationaryDistProduct_at_one]
    simp only [Nat.cast_one, sub_self, zero_mul, ↓reduceIte, zero_add]
    ring
  · have hd_ne : d ≠ 0 := by omega
    have hd_sub_ne : d - 1 ≠ 0 := by omega
    have hnot1 : d ≠ 1 := by omega
    have hprod_split :
        ∏ k ∈ Finset.Icc 1 d, (1 + (k : ℝ) * (1 - p)) =
          (∏ k ∈ Finset.Icc 1 (d - 1), (1 + (k : ℝ) * (1 - p))) *
            (1 + (d : ℝ) * (1 - p)) := by
      have hsucc : d - 1 + 1 = d := Nat.sub_add_cancel hd
      conv_lhs => rw [← hsucc]
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d - 1 + 1), hsucc]
    have hfac_split : ((d - 1).factorial : ℝ) = ((d - 1 : ℝ)) * ((d - 2).factorial : ℝ) := by
      have hsub1 : d - 1 = (d - 2) + 1 := by omega
      have hcast : ((d - 2 + 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [← hsub1, Nat.cast_sub hd, Nat.cast_one]
      conv_lhs => rw [hsub1, Nat.factorial_succ, Nat.cast_mul, hcast]
    have hpow_split : (1 - p) ^ (d - 1) = (1 - p) * (1 - p) ^ (d - 2) := by
      have hsub1 : d - 1 = (d - 2) + 1 := by omega
      conv_lhs => rw [hsub1, pow_succ']
    have hprod_ne : ∏ k ∈ Finset.Icc 1 (d - 1), (1 + (k : ℝ) * (1 - p)) ≠ 0 :=
      (prod_Icc_one_add_mul_pos hp (d - 1)).ne'
    have hden_ne : 1 + (d : ℝ) * (1 - p) ≠ 0 :=
      (one_add_mul_one_sub_pos hp d).ne'
    rw [stationaryDistProduct_of_ne_zero p hd_ne,
      stationaryDistProduct_of_ne_zero p hd_sub_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, add_zero, hprod_split, hfac_split, hpow_split]
    have hsub2 : d - 1 - 1 = d - 2 := rfl
    rw [hsub2]
    field_simp [hprod_ne, hden_ne]

/-- Any two sequences satisfying `SatisfiesStationaryRecursion p` are equal. -/
theorem eq_of_satisfiesStationaryRecursion {p : ℝ} {P Q : ℕ → ℝ}
    (hP : SatisfiesStationaryRecursion p P) (hQ : SatisfiesStationaryRecursion p Q) :
    P = Q := by
  funext d
  induction d with
  | zero => exact hP.1.trans hQ.1.symm
  | succ d ih =>
    have hd : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [hP.2 (d + 1) hd, hQ.2 (d + 1) hd, hsub, ih]

/-- For every `p < 1`, there is a unique sequence `P : \mathbb{N} \to \mathbb{R}` satisfying
`SatisfiesStationaryRecursion p P`. -/
theorem existsUnique_satisfiesStationaryRecursion {p : ℝ} (hp : p < 1) :
    ∃! P : ℕ → ℝ, SatisfiesStationaryRecursion p P :=
  ⟨stationaryDistProduct p, stationaryDistProduct_satisfiesRecursion hp,
    fun _ hP ↦ eq_of_satisfiesStationaryRecursion hP (stationaryDistProduct_satisfiesRecursion hp)⟩

/-- Repeated application of `\Gamma(z + 1) = z \Gamma(z)` for `z = 1 / (1 - p) + 1` and
integer shifts `d : \mathbb{N}`. -/
theorem Gamma_inv_one_sub_add_nat_add_one {p : ℝ} (hp : p < 1) (d : ℕ) :
    Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) =
      (Real.Gamma (1 / (1 - p) + 1) / (1 - p) ^ d) *
        ∏ k ∈ Finset.Icc 1 d, (1 + (k : ℝ) * (1 - p)) := by
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hs_pos : 0 < 1 / (1 - p) + (d : ℝ) + 1 := by positivity
    have heq : 1 / (1 - p) + ((d + 1 : ℕ) : ℝ) + 1 = (1 / (1 - p) + (d : ℝ) + 1) + 1 := by
      push_cast
      ring
    rw [heq, Real.Gamma_add_one hs_pos.ne', ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1)]
    have hcoeff : 1 / (1 - p) + (d : ℝ) + 1 = (1 + ((d + 1 : ℕ) : ℝ) * (1 - p)) / (1 - p) := by
      push_cast
      field_simp [h1p.ne']
      ring
    rw [hcoeff, pow_succ]
    field_simp [h1p.ne']

/-- Closed-form Gamma distribution equals the inductive product solution for every `p < 1`
and `d : \mathbb{N}`. -/
theorem stationaryDist_eq_stationaryDistProduct {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryDist p d = stationaryDistProduct p d := by
  cases d with
  | zero =>
    rw [stationaryDist_zero, stationaryDistProduct_zero]
  | succ d =>
    rw [stationaryDist_succ, stationaryDistProduct_of_ne_zero p (Nat.succ_ne_zero d)]
    have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
    have hG_pos : 0 < Real.Gamma (1 / (1 - p) + 1) := gamma_inv_one_sub_add_one_pos hp
    have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (d + 1), (1 + (k : ℝ) * (1 - p)) :=
      prod_Icc_one_add_mul_pos hp (d + 1)
    have hG_d : Real.Gamma ((d : ℝ) + 1) = (d.factorial : ℝ) := Real.Gamma_nat_eq_factorial d
    have hG_den : Real.Gamma (1 / (1 - p) + ((d : ℝ) + 1) + 1) =
        (Real.Gamma (1 / (1 - p) + 1) / (1 - p) ^ (d + 1)) *
          ∏ k ∈ Finset.Icc 1 (d + 1), (1 + (k : ℝ) * (1 - p)) := by
      simpa [Nat.cast_add, Nat.cast_one] using Gamma_inv_one_sub_add_nat_add_one hp (d + 1)
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [hG_d, hG_den, hsub, pow_succ]
    field_simp [h1p.ne', hG_pos.ne', hprod_pos.ne']

/-- For every `p < 1`, `stationaryDist p` satisfies `SatisfiesStationaryRecursion p`. -/
theorem stationaryDist_satisfiesRecursion {p : ℝ} (hp : p < 1) :
    SatisfiesStationaryRecursion p (stationaryDist p) := by
  have heq : stationaryDist p = stationaryDistProduct p :=
    funext (stationaryDist_eq_stationaryDistProduct hp)
  rw [heq]
  exact stationaryDistProduct_satisfiesRecursion hp

/-- Any solution to `SatisfiesStationaryRecursion p` for `p < 1` equals `stationaryDist p`. -/
theorem eq_stationaryDist_of_satisfiesStationaryRecursion {p : ℝ} (hp : p < 1) {P : ℕ → ℝ}
    (hP : SatisfiesStationaryRecursion p P) : P = stationaryDist p :=
  eq_of_satisfiesStationaryRecursion hP (stationaryDist_satisfiesRecursion hp)

private theorem stationaryDistProduct_eq_stationaryDistXi {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryDistProduct p d = stationaryDistXi (1 / (1 - p)) d := by
  cases d with
  | zero =>
    rw [stationaryDistProduct_zero, stationaryDistXi_zero]
  | succ m =>
    induction m with
    | zero =>
      rw [Nat.zero_add, stationaryDistProduct_at_one, stationaryDistXi_of_ne_zero _ one_ne_zero]
      have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
      have h2p : 2 - p ≠ 0 := by linarith
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.prod_empty, mul_one]
      field_simp [h1p.ne', h2p]
      ring
    | succ m ih =>
      have hrec := (stationaryDistProduct_satisfiesRecursion hp).2 (m + 2) (by omega)
      have hnot1 : m + 2 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, add_zero] at hrec
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1] at hrec
      have hih_eq : stationaryDistProduct p (m + 1) = stationaryDistXi (1 / (1 - p)) (m + 1) := ih
      rw [hrec, hih_eq, stationaryDistXi_of_ne_zero _ (Nat.succ_ne_zero (m + 1)),
        stationaryDistXi_of_ne_zero _ (Nat.succ_ne_zero m)]
      have hsub_succ : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
      have hIcc_split :
          ∏ k ∈ Finset.Icc 1 (m + 2 - 1), ((k : ℝ) / (1 / (1 - p) + 1 + (k : ℝ))) =
            (∏ k ∈ Finset.Icc 1 (m + 1 - 1), ((k : ℝ) / (1 / (1 - p) + 1 + (k : ℝ)))) *
              (((m + 1 : ℕ) : ℝ) / (1 / (1 - p) + 1 + ((m + 1 : ℕ) : ℝ))) := by
        rw [hsub_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1 - 1 + 1)]
        simp
      rw [hIcc_split]
      have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
      have hden1 : 1 + ((m + 2 : ℕ) : ℝ) * (1 - p) ≠ 0 :=
        (one_add_mul_one_sub_pos hp (m + 2)).ne'
      have hden2 : 1 / (1 - p) + 1 + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h1p.ne', hden1, hden2]
      ring

/-- Equivalence between the Gamma distribution `stationaryDist p` and the `\xi`-parameterized
product `stationaryDistXi (1 / (1 - p))` for `p < 1`. -/
theorem stationaryDist_eq_stationaryDistXi {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryDist p d = stationaryDistXi (1 / (1 - p)) d :=
  (stationaryDist_eq_stationaryDistProduct hp d).trans
    (stationaryDistProduct_eq_stationaryDistXi hp d)

/-- Mean-ratio `\xi`-parametrization: when `p = Xbar / Ybar` with `0 < Xbar < Ybar`, the
stationary distribution depends only on `\xi = Ybar / (Ybar - Xbar)`. -/
theorem stationaryDist_eq_stationaryDistXi_of_means {Xbar Ybar : ℝ}
    (hX : 0 < Xbar) (hXY : Xbar < Ybar) (d : ℕ) :
    stationaryDist (Xbar / Ybar) d = stationaryDistXi (Ybar / (Ybar - Xbar)) d := by
  have hY : 0 < Ybar := hX.trans hXY
  have hp : Xbar / Ybar < 1 := (div_lt_one hY).mpr hXY
  have hxi : 1 / (1 - Xbar / Ybar) = Ybar / (Ybar - Xbar) := by
    have hdiff : Ybar - Xbar ≠ 0 := sub_ne_zero.mpr hXY.ne'
    field_simp [hY.ne', hdiff]
  rw [stationaryDist_eq_stationaryDistXi hp d, hxi]

/-- Strict positivity of `stationaryDist p d` for `p < 1` and `1 \le d`. -/
theorem stationaryDist_pos {p : ℝ} (hp : p < 1) {d : ℕ} (hd : 1 ≤ d) :
    0 < stationaryDist p d := by
  rw [stationaryDist_of_ne_zero p (by omega)]
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGd : 0 < Real.Gamma (d : ℝ) := Real.Gamma_pos_of_pos hd_pos
  have hGp : 0 < Real.Gamma (1 / (1 - p) + 1) := gamma_inv_one_sub_add_one_pos hp
  have hGpd : 0 < Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) :=
    gamma_inv_one_sub_add_nat_add_one_pos hp d
  positivity

/-- Nonnegativity of `stationaryDist p d` for all `p < 1` and `d : \mathbb{N}`. -/
theorem stationaryDist_nonneg {p : ℝ} (hp : p < 1) (d : ℕ) :
    0 ≤ stationaryDist p d := by
  cases d with
  | zero => simp
  | succ d => exact (stationaryDist_pos hp (Nat.succ_le_succ (Nat.zero_le d))).le

/-- For `0 < p < 1`, the power-law exponent satisfies `2 < powerLawExponent p`, ensuring a
finite mean hyperdegree. -/
theorem powerLawExponent_gt_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 < powerLawExponent p := by
  rw [powerLawExponent_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp0
  have hone_lt : 1 < 1 / (1 - p) := (one_lt_div h1p).mpr h1p_lt
  linarith

/-- For `0 \le p < 1`, the power-law exponent satisfies `2 \le powerLawExponent p`. -/
theorem powerLawExponent_ge_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    2 ≤ powerLawExponent p := by
  rw [powerLawExponent_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_le : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hone_le : 1 ≤ 1 / (1 - p) := (one_le_div h1p).mpr h1p_le
  linarith

/-! ### Complementary cumulative distribution function -/

/-- Base-case evaluation `stationaryCCDF p 0 = 1` for `p < 1`. -/
@[simp]
theorem stationaryCCDF_zero {p : ℝ} (hp : p < 1) :
    stationaryCCDF p 0 = 1 := by
  rw [stationaryCCDF_def, Nat.cast_zero, zero_add, add_zero, Real.Gamma_one, mul_one]
  have hG_ne : Real.Gamma (1 / (1 - p) + 1) ≠ 0 :=
    (gamma_inv_one_sub_add_one_pos hp).ne'
  exact div_self hG_ne

/-- Strict positivity of `stationaryCCDF p d` for `p < 1` and all `d : \mathbb{N}`. -/
theorem stationaryCCDF_pos {p : ℝ} (hp : p < 1) (d : ℕ) :
    0 < stationaryCCDF p d := by
  rw [stationaryCCDF_def]
  have hGp : 0 < Real.Gamma (1 / (1 - p) + 1) := gamma_inv_one_sub_add_one_pos hp
  have hGd : 0 < Real.Gamma ((d : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGpd : 0 < Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) :=
    gamma_inv_one_sub_add_nat_add_one_pos hp d
  positivity

/-- Nonnegativity of `stationaryCCDF p d` for `p < 1`. -/
theorem stationaryCCDF_nonneg {p : ℝ} (hp : p < 1) (d : ℕ) :
    0 ≤ stationaryCCDF p d :=
  (stationaryCCDF_pos hp d).le

/-- One-step CCDF recurrence: `stationaryCCDF p (d + 1) = stationaryCCDF p d -
stationaryDist p (d + 1)` for `p < 1`. -/
theorem stationaryCCDF_succ {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryCCDF p (d + 1) = stationaryCCDF p d - stationaryDist p (d + 1) := by
  rw [stationaryCCDF_def, stationaryCCDF_def, stationaryDist_succ]
  push_cast
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
  have hs1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hs2 : 1 / (1 - p) + (d : ℝ) + 1 ≠ 0 := by positivity
  have hG_num : Real.Gamma (((d : ℝ) + 1) + 1) = ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) :=
    Real.Gamma_add_one hs1
  have hG_den : Real.Gamma (1 / (1 - p) + ((d : ℝ) + 1) + 1) =
      (1 / (1 - p) + (d : ℝ) + 1) * Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) := by
    have hshift : 1 / (1 - p) + ((d : ℝ) + 1) + 1 = (1 / (1 - p) + (d : ℝ) + 1) + 1 := by ring
    rw [hshift, Real.Gamma_add_one hs2]
  have hGpd_ne : Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) ≠ 0 :=
    (gamma_inv_one_sub_add_nat_add_one_pos hp d).ne'
  rw [hG_num, hG_den]
  field_simp [h1p.ne', hs2, hGpd_ne]
  ring

/-- Partial-sum expression for the CCDF: `stationaryCCDF p d = 1 - \sum_{k=1}^d P(k)` for
`p < 1`. -/
theorem stationaryCCDF_eq_one_sub_sum {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryCCDF p d = 1 - ∑ k ∈ Finset.Icc 1 d, stationaryDist p k := by
  induction d with
  | zero =>
    simp [stationaryCCDF_zero hp]
  | succ d ih =>
    rw [stationaryCCDF_succ hp d, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1)]
    ring

/-- Partition of unity up to hyperdegree `d`: `\sum_{k=1}^d P(k) + stationaryCCDF p d = 1`. -/
theorem stationaryCCDF_eq_sum_add {p : ℝ} (hp : p < 1) (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, stationaryDist p k + stationaryCCDF p d = 1 := by
  linarith [stationaryCCDF_eq_one_sub_sum hp d]

/-- Range-indexed partition of unity: `\sum_{k=0}^d P(k) + stationaryCCDF p d = 1`. -/
theorem sum_range_stationaryDist_add_stationaryCCDF {p : ℝ} (hp : p < 1) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), stationaryDist p k + stationaryCCDF p d = 1 := by
  have hsum :
      ∑ k ∈ Finset.range (d + 1), stationaryDist p k =
        ∑ k ∈ Finset.Icc 1 d, stationaryDist p k := by
    induction d with
    | zero =>
      simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), ih]
  rw [hsum]
  exact stationaryCCDF_eq_sum_add hp d

/-- Upper bound `stationaryCCDF p d \le 1` for `p < 1`. -/
theorem stationaryCCDF_le_one {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryCCDF p d ≤ 1 := by
  rw [stationaryCCDF_eq_one_sub_sum hp d]
  have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 d, stationaryDist p k :=
    Finset.sum_nonneg fun k _ ↦ stationaryDist_nonneg hp k
  linarith

/-- `stationaryCCDF p` is strictly decreasing on `\mathbb{N}` for `p < 1`. -/
theorem stationaryCCDF_strictAnti {p : ℝ} (hp : p < 1) :
    StrictAnti (stationaryCCDF p) :=
  strictAnti_nat_of_succ_lt fun d ↦ by
    have hpos : 0 < stationaryDist p (d + 1) :=
      stationaryDist_pos hp (Nat.succ_le_succ (Nat.zero_le d))
    linarith [stationaryCCDF_succ hp d]

/-! ### Power-law tail asymptotics -/

/-- Real Gamma ratio asymptotic derived from `Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le`:
for any `a b : \mathbb{R}`, `\Gamma(d + a) / \Gamma(d + b) / d^{a - b} \to 1` as `d \to \infty`. -/
theorem tendsto_real_Gamma_nat_div_Gamma_add_mul_rpow (a b : ℝ) :
    Tendsto
      (fun d : ℕ ↦ Real.Gamma ((d : ℝ) + a) / Real.Gamma ((d : ℝ) + b) / (d : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  set α : ℝ := max |a| |b|
  have hα : 0 ≤ α := le_max_of_le_left (abs_nonneg a)
  obtain ⟨N₀, C, _, hbound⟩ :=
    PaperLib.Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le hα le_rfl
  have hnorm :
      ∀ᶠ d : ℕ in atTop,
        ‖Real.Gamma ((d : ℝ) + a) / Real.Gamma ((d : ℝ) + b) / (d : ℝ) ^ (a - b) - 1‖ ≤
          C / (d : ℝ) := by
    refine eventually_atTop.mpr ⟨N₀, fun d hd ↦ ?_⟩
    have ha_re : |(a : ℂ).re| ≤ α := by
      rw [Complex.ofReal_re]
      exact le_max_left |a| |b|
    have hb_re : |(b : ℂ).re| ≤ α := by
      rw [Complex.ofReal_re]
      exact le_max_right |a| |b|
    have ha_im : |(a : ℂ).im| ≤ (0 : ℝ) := by simp
    have hb_im : |(b : ℂ).im| ≤ (0 : ℝ) := by simp
    have hC_bound := hbound d hd (a : ℂ) (b : ℂ) ha_re hb_re ha_im hb_im
    have hGa : Complex.Gamma ((d : ℂ) + (a : ℂ)) = (Real.Gamma ((d : ℝ) + a) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    have hGb : Complex.Gamma ((d : ℂ) + (b : ℂ)) = (Real.Gamma ((d : ℝ) + b) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    have hpow : ((d : ℂ) ^ ((a : ℂ) - (b : ℂ))) = (((d : ℝ) ^ (a - b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (Nat.cast_nonneg d)]
    have hreal :
        Complex.Gamma ((d : ℂ) + (a : ℂ)) / Complex.Gamma ((d : ℂ) + (b : ℂ)) /
            ((d : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1 =
          (((Real.Gamma ((d : ℝ) + a) / Real.Gamma ((d : ℝ) + b) /
              (d : ℝ) ^ (a - b) - 1 : ℝ)) : ℂ) := by
      rw [hGa, hGb, hpow]
      push_cast
      rfl
    rw [hreal, Complex.norm_real] at hC_bound
    exact hC_bound
  have hlim : Tendsto (fun d : ℕ ↦ C / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm hlim)

/-- Asymptotic power-law tail of the stationary hyperdegree distribution for `p < 1`:
`stationaryDist p d / d^{-\gamma(p)} \to \Gamma(1/(1-p)+1) / (1-p)` as `d \to \infty`. -/
theorem tendsto_stationaryDist_div_rpow {p : ℝ} (hp : p < 1) :
    Tendsto (fun d : ℕ ↦ stationaryDist p d / (d : ℝ) ^ (-powerLawExponent p)) atTop
      (𝓝 (Real.Gamma (1 / (1 - p) + 1) / (1 - p))) := by
  have hgam := tendsto_real_Gamma_nat_div_Gamma_add_mul_rpow 0 (1 / (1 - p) + 1)
  have hmul :
      Tendsto
        (fun d : ℕ ↦
          (Real.Gamma (1 / (1 - p) + 1) / (1 - p)) *
            (Real.Gamma ((d : ℝ) + 0) / Real.Gamma ((d : ℝ) + (1 / (1 - p) + 1)) /
              (d : ℝ) ^ (0 - (1 / (1 - p) + 1))))
        atTop (𝓝 ((Real.Gamma (1 / (1 - p) + 1) / (1 - p)) * 1)) :=
    tendsto_const_nhds.mul hgam
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h1p : 1 - p ≠ 0 := (one_sub_pos_of_lt_one hp).ne'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGda_ne : Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) ≠ 0 :=
    (gamma_inv_one_sub_add_nat_add_one_pos hp d).ne'
  have hpow_ne : (d : ℝ) ^ (-(1 / (1 - p) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  rw [stationaryDist_of_ne_zero p (by omega), powerLawExponent_def]
  have hadd1 : (d : ℝ) + 0 = (d : ℝ) := add_zero _
  have hadd2 : (d : ℝ) + (1 / (1 - p) + 1) = 1 / (1 - p) + (d : ℝ) + 1 := by ring
  have hexp : (0 : ℝ) - (1 / (1 - p) + 1) = -(1 / (1 - p) + 1) := zero_sub _
  rw [hadd1, hadd2, hexp]
  field_simp [h1p, hGda_ne, hpow_ne]

/-- Asymptotic power-law tail of the stationary CCDF for `p < 1`:
`stationaryCCDF p d / d^{-1/(1-p)} \to \Gamma(1/(1-p)+1)` as `d \to \infty`. -/
theorem tendsto_stationaryCCDF_div_rpow {p : ℝ} (hp : p < 1) :
    Tendsto (fun d : ℕ ↦ stationaryCCDF p d / (d : ℝ) ^ (-(1 / (1 - p)))) atTop
      (𝓝 (Real.Gamma (1 / (1 - p) + 1))) := by
  have hgam := tendsto_real_Gamma_nat_div_Gamma_add_mul_rpow 1 (1 / (1 - p) + 1)
  have hmul :
      Tendsto
        (fun d : ℕ ↦
          Real.Gamma (1 / (1 - p) + 1) *
            (Real.Gamma ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + (1 / (1 - p) + 1)) /
              (d : ℝ) ^ (1 - (1 / (1 - p) + 1))))
        atTop (𝓝 (Real.Gamma (1 / (1 - p) + 1) * 1)) :=
    tendsto_const_nhds.mul hgam
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGda_ne : Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) ≠ 0 :=
    (gamma_inv_one_sub_add_nat_add_one_pos hp d).ne'
  have hpow_ne : (d : ℝ) ^ (-(1 / (1 - p))) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  rw [stationaryCCDF_def]
  have hadd : (d : ℝ) + (1 / (1 - p) + 1) = 1 / (1 - p) + (d : ℝ) + 1 := by ring
  have hexp : (1 : ℝ) - (1 / (1 - p) + 1) = -(1 / (1 - p)) := by ring
  rw [hadd, hexp]
  field_simp [hGda_ne, hpow_ne]

/-- For `p < 1`, the stationary CCDF vanishes at infinity: `stationaryCCDF p d \to 0` as
`d \to \infty`. -/
theorem tendsto_stationaryCCDF_atTop_zero {p : ℝ} (hp : p < 1) :
    Tendsto (stationaryCCDF p) atTop (𝓝 0) := by
  have h1p : 0 < 1 / (1 - p) := div_pos one_pos (one_sub_pos_of_lt_one hp)
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 / (1 - p)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop h1p).comp tendsto_natCast_atTop_atTop
  have hmul := (tendsto_stationaryCCDF_div_rpow hp).mul hpow
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_ne : (d : ℝ) ^ (-(1 / (1 - p))) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  exact div_mul_cancel₀ _ hpow_ne

/-! ### Probability normalization, tail sum, and finite mean -/

private theorem hasSum_of_nonneg_of_tendsto_sum_range {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, f i) atTop (𝓝 c)) :
    HasSum f c := by
  have hnot : ¬ Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, f i) atTop atTop :=
    fun htop ↦ not_tendsto_atTop_of_tendsto_nhds htend htop
  exact ((summable_iff_not_tendsto_nat_atTop_of_nonneg hf).mpr hnot).hasSum_iff_tendsto_nat.mpr
    htend

/-- Total probability normalization: `\sum_{d=0}^\infty stationaryDist p d = 1` for `p < 1`. -/
theorem hasSum_stationaryDist_one {p : ℝ} (hp : p < 1) :
    HasSum (stationaryDist p) 1 := by
  have hsum_succ :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), stationaryDist p k) atTop (𝓝 1) := by
    have hccdf : Tendsto (fun n : ℕ ↦ 1 - stationaryCCDF p n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_stationaryCCDF_atTop_zero hp)
    rw [sub_zero] at hccdf
    refine hccdf.congr fun n ↦ ?_
    linarith [sum_range_stationaryDist_add_stationaryCCDF hp n]
  have htend :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, stationaryDist p k) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mp hsum_succ
  exact hasSum_of_nonneg_of_tendsto_sum_range (stationaryDist_nonneg hp) htend

/-- Summability of `stationaryDist p` for `p < 1`. -/
theorem summable_stationaryDist {p : ℝ} (hp : p < 1) :
    Summable (stationaryDist p) :=
  (hasSum_stationaryDist_one hp).summable

/-- Sum of `stationaryDist p` over `\mathbb{N}` equals `1` for `p < 1`. -/
theorem tsum_stationaryDist {p : ℝ} (hp : p < 1) :
    ∑' d : ℕ, stationaryDist p d = 1 :=
  (hasSum_stationaryDist_one hp).tsum_eq

private theorem hasSum_ofReal_stationaryDist {p : ℝ} (hp : p < 1) :
    HasSum (fun d : ℕ ↦ ENNReal.ofReal (stationaryDist p d)) 1 := by
  let g : ℕ → ℝ≥0 := fun d ↦ ⟨stationaryDist p d, stationaryDist_nonneg hp d⟩
  have hg_sum : HasSum g 1 := by
    rw [← NNReal.hasSum_coe]
    exact hasSum_stationaryDist_one hp
  have hcoe_sum : HasSum (fun d ↦ ((g d : ℝ≥0) : ℝ≥0∞)) 1 := by
    simpa only [ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hg_sum
  refine hcoe_sum.congr_fun fun d ↦ ?_
  exact ENNReal.ofReal_eq_coe_nnreal (stationaryDist_nonneg hp d)

/-- Probability mass function `PMF \mathbb{N}` associated with the stationary hyperdegree
distribution for `p < 1`. -/
@[expose] def stationaryPMF (p : ℝ) (hp : p < 1) : PMF ℕ :=
  ⟨fun d ↦ ENNReal.ofReal (stationaryDist p d), by exact hasSum_ofReal_stationaryDist hp⟩

/-- Pointwise evaluation of `stationaryPMF`. -/
@[simp, grind =]
theorem stationaryPMF_apply (p : ℝ) (hp : p < 1) (d : ℕ) :
    stationaryPMF p hp d = ENNReal.ofReal (stationaryDist p d) := rfl

/-- Value of `stationaryPMF` at hyperdegree `0`. -/
theorem stationaryPMF_zero (p : ℝ) (hp : p < 1) :
    stationaryPMF p hp 0 = 0 := by
  simp

/-- The support of `stationaryPMF` is `{d : \mathbb{N} \mid d \ne 0}`. -/
theorem stationaryPMF_support (p : ℝ) (hp : p < 1) :
    (stationaryPMF p hp).support = {d : ℕ | d ≠ 0} := by
  ext d
  simp only [PMF.mem_support_iff, stationaryPMF_apply, ne_eq, ENNReal.ofReal_eq_zero,
    Set.mem_ofPred_eq]
  cases d with
  | zero => simp
  | succ d =>
    have hpos : 0 < stationaryDist p (d + 1) :=
      stationaryDist_pos hp (Nat.succ_le_succ (Nat.zero_le d))
    exact ⟨fun _ ↦ Nat.succ_ne_zero d, fun _ ↦ not_le_of_gt hpos⟩

/-- Tail-sum identity for the CCDF: `stationaryCCDF p d = \sum_{k=0}^\infty P(d + 1 + k)`
for `p < 1`. -/
theorem stationaryCCDF_eq_tsum_tail {p : ℝ} (hp : p < 1) (d : ℕ) :
    stationaryCCDF p d = ∑' k : ℕ, stationaryDist p (d + 1 + k) := by
  have hsplit := (summable_stationaryDist hp).sum_add_tsum_nat_add (d + 1)
  rw [tsum_stationaryDist hp] at hsplit
  have hcomm :
      (∑' k : ℕ, stationaryDist p (k + (d + 1))) =
        ∑' k : ℕ, stationaryDist p (d + 1 + k) := by
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_comm]
  rw [hcomm] at hsplit
  linarith [sum_range_stationaryDist_add_stationaryCCDF hp d]

private theorem mul_stationaryCCDF_sub_succ {p : ℝ} (hp : p < 1) (k : ℕ) :
    ((k : ℝ) + 1) * stationaryCCDF p k - (((k + 1 : ℕ) : ℝ) + 1) * stationaryCCDF p (k + 1) =
      p * (((k + 1 : ℕ) : ℝ) * stationaryDist p (k + 1)) := by
  have hsucc : stationaryCCDF p (k + 1) = stationaryCCDF p k - stationaryDist p (k + 1) :=
    stationaryCCDF_succ hp k
  have hccdf_rel :
      stationaryCCDF p k = (1 + ((k : ℝ) + 1) * (1 - p)) * stationaryDist p (k + 1) := by
    rw [stationaryCCDF_def, stationaryDist_succ]
    have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp
    have hG_den :
        Real.Gamma (1 / (1 - p) + ((k : ℝ) + 1) + 1) =
          (1 / (1 - p) + (k : ℝ) + 1) * Real.Gamma (1 / (1 - p) + (k : ℝ) + 1) := by
      have hs : 1 / (1 - p) + (k : ℝ) + 1 ≠ 0 := by positivity
      have hshift : 1 / (1 - p) + ((k : ℝ) + 1) + 1 =
          (1 / (1 - p) + (k : ℝ) + 1) + 1 := by ring
      rw [hshift, Real.Gamma_add_one hs]
    have hGpd_ne : Real.Gamma (1 / (1 - p) + (k : ℝ) + 1) ≠ 0 :=
      (gamma_inv_one_sub_add_nat_add_one_pos hp k).ne'
    have hs_ne : 1 / (1 - p) + (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hG_den]
    field_simp [h1p.ne', hs_ne, hGpd_ne]
    ring
  rw [hsucc, hccdf_rel]
  push_cast
  ring

private theorem tendsto_nat_add_one_mul_stationaryCCDF_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * stationaryCCDF p n) atTop (𝓝 0) := by
  have h1p : 0 < 1 - p := one_sub_pos_of_lt_one hp1
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp0
  have hexp_pos : 0 < 1 / (1 - p) - 1 := by
    have hone_lt : 1 < 1 / (1 - p) := (one_lt_div h1p).mpr h1p_lt
    linarith
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (1 - p) - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hprod := ((tendsto_stationaryCCDF_div_rpow hp1).mul hratio).mul hrpow_zero
  rw [mul_one, mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneg_add : -(1 / (1 - p) - 1) = -(1 / (1 - p)) + 1 := by ring
  have hrpow_mul :
      (n : ℝ) ^ (-(1 / (1 - p) - 1)) = (n : ℝ) ^ (-(1 / (1 - p))) * (n : ℝ) := by
    rw [hneg_add, Real.rpow_add hn_pos, Real.rpow_one]
  have hpow_ne : (n : ℝ) ^ (-(1 / (1 - p))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [hrpow_mul]
  field_simp [hn_pos.ne', hpow_ne]

/-- Finite mean hyperdegree: for `0 < p < 1`, `\sum_{d=0}^\infty d \, P(d) = 1 / p`. -/
theorem hasSum_mul_stationaryDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun d : ℕ ↦ (d : ℝ) * stationaryDist p d) (1 / p) := by
  let T : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * stationaryCCDF p k
  have hT0 : T 0 = 1 := by
    simp [T, stationaryCCDF_zero hp1]
  have htele : ∀ n : ℕ,
      p * ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) * stationaryDist p (k + 1)) =
        1 - T n := by
    intro n
    rw [Finset.mul_sum]
    have hcongr :
        ∑ k ∈ Finset.range n, p * (((k + 1 : ℕ) : ℝ) * stationaryDist p (k + 1)) =
          ∑ k ∈ Finset.range n, (T k - T (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (mul_stationaryCCDF_sub_succ hp1 k).symm
    rw [hcongr, Finset.sum_range_sub' T n, hT0]
  have hsum_succ :
      Tendsto (fun n : ℕ ↦ ∑ d ∈ Finset.range (n + 1), (d : ℝ) * stationaryDist p d)
        atTop (𝓝 (1 / p)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - T n) / p) atTop (𝓝 ((1 - 0) / p)) :=
      (tendsto_const_nhds.sub (tendsto_nat_add_one_mul_stationaryCCDF_zero hp0 hp1)).div_const p
    rw [sub_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, ← htele n,
      mul_div_cancel_left₀ _ hp0.ne']
  have htend :
      Tendsto (fun n : ℕ ↦ ∑ d ∈ Finset.range n, (d : ℝ) * stationaryDist p d)
        atTop (𝓝 (1 / p)) :=
    (tendsto_add_atTop_iff_nat 1).mp hsum_succ
  have hnn : ∀ d : ℕ, 0 ≤ (d : ℝ) * stationaryDist p d :=
    fun d ↦ mul_nonneg (Nat.cast_nonneg d) (stationaryDist_nonneg hp1 d)
  exact hasSum_of_nonneg_of_tendsto_sum_range hnn htend

/-- Summability of `d \mapsto d * stationaryDist p d` for `0 < p < 1`. -/
theorem summable_mul_stationaryDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun d : ℕ ↦ (d : ℝ) * stationaryDist p d) :=
  (hasSum_mul_stationaryDist hp0 hp1).summable

/-- Mean hyperdegree `\sum_{d=0}^\infty d \, P(d) = 1 / p` for `0 < p < 1`. -/
theorem tsum_mul_stationaryDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' d : ℕ, (d : ℝ) * stationaryDist p d = 1 / p :=
  (hasSum_mul_stationaryDist hp0 hp1).tsum_eq

/-! ### Benchmark evaluations -/

/-- Exact value of `stationaryDist p 1` for `p < 1`. -/
theorem stationaryDist_one {p : ℝ} (hp : p < 1) :
    stationaryDist p 1 = 1 / (2 - p) := by
  rw [stationaryDist_eq_stationaryDistProduct hp 1, stationaryDistProduct_at_one]

/-- Exact value of `stationaryDist p 2` for `p < 1`. -/
theorem stationaryDist_two {p : ℝ} (hp : p < 1) :
    stationaryDist p 2 = (1 - p) / ((2 - p) * (3 - 2 * p)) := by
  have hrec := (stationaryDist_satisfiesRecursion hp).2 2 (by norm_num)
  have hnot1 : (2 : ℕ) ≠ 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, add_zero] at hrec
  norm_num at hrec
  rw [hrec, stationaryDist_one hp]
  have h12 : (1 : ℝ) + 2 * (1 - p) = 3 - 2 * p := by ring
  have h2p : 2 - p ≠ 0 := by linarith
  have h3p : 3 - 2 * p ≠ 0 := by linarith
  rw [h12]
  field_simp [h2p, h3p]

/-- Exact value of `stationaryCCDF p 1` for `p < 1`. -/
theorem stationaryCCDF_one {p : ℝ} (hp : p < 1) :
    stationaryCCDF p 1 = (1 - p) / (2 - p) := by
  rw [stationaryCCDF_succ hp 0, stationaryCCDF_zero hp, stationaryDist_one hp]
  have h2p : 2 - p ≠ 0 := by linarith
  field_simp [h2p]
  ring

/-- At `p = 1 / 2`, the power-law exponent takes the Barab\'asi--Albert value `3`. -/
theorem powerLawExponent_half :
    powerLawExponent (1 / 2) = 3 := by
  rw [powerLawExponent_def]
  norm_num

/-- At `p = 1 / 2`, `stationaryDist (1 / 2) d = 4 / (d * (d + 1) * (d + 2))` for `1 \le d`. -/
theorem stationaryDist_half {d : ℕ} (hd : 1 ≤ d) :
    stationaryDist (1 / 2) d = 4 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  rw [stationaryDist_of_ne_zero (1 / 2) (by omega)]
  have hxi : (1 : ℝ) / (1 - 1 / 2) + 1 = 3 := by norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    have h3 : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  have hshift : 1 / (1 - (1 / 2 : ℝ)) + (d : ℝ) + 1 = (d : ℝ) + 3 := by ring
  rw [hshift, hxi, hG3]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3d : (d : ℝ) + 3 = ((d : ℝ) + 2) + 1 := by ring
  have h2d : (d : ℝ) + 2 = ((d : ℝ) + 1) + 1 := by ring
  have hG_step1 : Real.Gamma ((d : ℝ) + 3) = ((d : ℝ) + 2) * Real.Gamma ((d : ℝ) + 2) := by
    rw [h3d]
    exact Real.Gamma_add_one (by positivity)
  have hG_step2 : Real.Gamma ((d : ℝ) + 2) = ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) := by
    rw [h2d]
    exact Real.Gamma_add_one (by positivity)
  have hG_step3 : Real.Gamma ((d : ℝ) + 1) = (d : ℝ) * Real.Gamma (d : ℝ) :=
    Real.Gamma_add_one hd_pos.ne'
  have hGd_ne : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [hG_step1, hG_step2, hG_step3]
  field_simp [hd_pos.ne', hGd_ne]
  ring

/-- At `p = 1 / 2`, `stationaryCCDF (1 / 2) d = 2 / ((d + 1) * (d + 2))`. -/
theorem stationaryCCDF_half (d : ℕ) :
    stationaryCCDF (1 / 2) d = 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  rw [stationaryCCDF_def]
  have hxi : (1 : ℝ) / (1 - 1 / 2) + 1 = 3 := by norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    have h3 : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  have hshift : 1 / (1 - (1 / 2 : ℝ)) + (d : ℝ) + 1 = (d : ℝ) + 3 := by ring
  rw [hshift, hxi, hG3]
  have h3d : (d : ℝ) + 3 = ((d : ℝ) + 2) + 1 := by ring
  have h2d : (d : ℝ) + 2 = ((d : ℝ) + 1) + 1 := by ring
  have hG_step1 : Real.Gamma ((d : ℝ) + 3) = ((d : ℝ) + 2) * Real.Gamma ((d : ℝ) + 2) := by
    rw [h3d]
    exact Real.Gamma_add_one (by positivity)
  have hG_step2 : Real.Gamma ((d : ℝ) + 2) = ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) := by
    rw [h2d]
    exact Real.Gamma_add_one (by positivity)
  have hGd1_ne : Real.Gamma ((d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG_step1, hG_step2]
  field_simp [hGd1_ne]

/-- At `p = 1 / 2`, the mean hyperdegree equals `2`. -/
theorem tsum_mul_stationaryDist_half :
    ∑' d : ℕ, (d : ℝ) * stationaryDist (1 / 2) d = 2 := by
  rw [tsum_mul_stationaryDist (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2608_09788
