module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2604_15042.CRTExpansion

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Local Euler Factors, Admissible Product, and Riemann Zeta Bridge

This module defines the local sieve Euler factors $E_{k_\ast, d_\ast, p}$, local zeta
multipliers $Z_p$, and normalized local factors $\widetilde{E}_{k_\ast, d_\ast, p}$ ($p > w$)
arising from the Maynard-type sieve weights in Subsection 6.2 of
`main__1_.tex` (v3), proves the multivariate Euler product identity
for the infinite admissible $\ast$-sum over `Papers.arxiv_2604_15042.IsAdmissibleTuple`, and
establishes the Riemann zeta Euler-product bridge.

## Main declarations

- `Papers.arxiv_2604_15042.matchFin`, `Papers.arxiv_2604_15042.matchFin_def`,
  `Papers.arxiv_2604_15042.matchFin_eq_none_iff`,
  `Papers.arxiv_2604_15042.matchFin_eq_some_iff`,
  `Papers.arxiv_2604_15042.matchFin_witnesses`: unique matching shift index in `Fin K`.
- `Papers.arxiv_2604_15042.eulerLocalFactor`, `Papers.arxiv_2604_15042.eulerLocalFactor_def`,
  `Papers.arxiv_2604_15042.eulerLocalFactor_of_not_dvd`,
  `Papers.arxiv_2604_15042.eulerLocalFactor_of_dvd_of_some`,
  `Papers.arxiv_2604_15042.eulerLocalFactor_of_dvd_of_none`,
  `Papers.arxiv_2604_15042.zetaLocalMultiplier`,
  `Papers.arxiv_2604_15042.zetaLocalMultiplier_def`,
  `Papers.arxiv_2604_15042.normEulerLocalFactor`,
  `Papers.arxiv_2604_15042.normEulerLocalFactor_def`: local Euler factors $E_{k_\ast, d_\ast, p}$,
  zeta local multipliers, and normalized local factors $\widetilde{E}_{k_\ast, d_\ast, p}$, with
  norm bounds `Papers.arxiv_2604_15042.norm_eulerLocalFactor_of_not_dvd` and
  `Papers.arxiv_2604_15042.norm_eulerLocalFactor_of_dvd`.
- `Papers.arxiv_2604_15042.isAdmissibleTuple_one_one`,
  `Papers.arxiv_2604_15042.admissibleSummand`,
  `Papers.arxiv_2604_15042.admissibleSummand_def`,
  `Papers.arxiv_2604_15042.admissibleSummand_of_not_admissible`,
  `Papers.arxiv_2604_15042.summable_norm_admissibleSummand`,
  `Papers.arxiv_2604_15042.summable_admissibleSummand`,
  `Papers.arxiv_2604_15042.tsum_admissibleSummand_eq_tprod_eulerLocalFactor`:
  the infinite admissible $\ast$-sum $F(\vec{w}, \vec{w}')$ and its Euler product factorization
  over primes $p > w$.
- `Papers.arxiv_2604_15042.tprod_zetaLocalMultiplier_inv_eq`,
  `Papers.arxiv_2604_15042.tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor`:
  Riemann zeta Euler product bridge relating $\prod_{p > w} E_{k_\ast, d_\ast, p}$ to
  $\prod_i \frac{\zeta(1 + w_i + w'_i)}{\zeta(1 + w_i) \zeta(1 + w'_i)}$ and
  $\prod_{p > w} \widetilde{E}_{k_\ast, d_\ast, p}$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2
  (Lemma `\label{lem:sieve-integral}`):
  `Papers.arxiv_2604_15042.matchFin`, `Papers.arxiv_2604_15042.eulerLocalFactor`,
  `Papers.arxiv_2604_15042.zetaLocalMultiplier`, `Papers.arxiv_2604_15042.normEulerLocalFactor`,
  `Papers.arxiv_2604_15042.admissibleSummand`,
  `Papers.arxiv_2604_15042.tsum_admissibleSummand_eq_tprod_eulerLocalFactor`,
  `Papers.arxiv_2604_15042.tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

/-! ### 1. Local Euler Factors and Basic Norm Bounds -/

section LocalFactors

/-- Extracts the smallest index `i : Fin K` satisfying `p ∣ |kStar - (i + 1)|`, or `none` if no
such index exists. When `K < p`, any matching index is unique and equals this value. -/
def matchFin (K kStar p : ℕ) : Option (Fin K) :=
  let s := (Finset.univ : Finset (Fin K)).filter
    (fun i : Fin K ↦ p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)))
  if h : s.Nonempty then some (s.min' h) else none

/-- Defining equation for `matchFin`. -/
lemma matchFin_def (K kStar p : ℕ) :
    matchFin K kStar p =
      let s := (Finset.univ : Finset (Fin K)).filter
        (fun i : Fin K ↦ p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)))
      if h : s.Nonempty then some (s.min' h) else none := rfl

@[simp, grind =]
theorem matchFin_eq_none_iff (K kStar p : ℕ) :
    matchFin K kStar p = none ↔
      ∀ i : Fin K, ¬ p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) := by
  rw [matchFin_def]; dsimp only
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    rcases h with ⟨i, hi⟩; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · exact ⟨fun _ i hi ↦ h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, fun _ ↦ rfl⟩

@[simp, grind =]
theorem matchFin_eq_some_iff {K kStar p : ℕ} (hKp : K < p) (i : Fin K) :
    matchFin K kStar p = some i ↔
      p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) := by
  rw [matchFin_def]; dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun h' ↦ h' ▸ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2, fun hi ↦ ?_⟩
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    have heq := eq_of_dvd_natAbs_sub_of_lt hKp
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (Finset.min' _ h).isLt⟩)
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
      (by simpa [Nat.cast_add, Nat.cast_one] using hm)
      (by simpa [Nat.cast_add, Nat.cast_one] using hi)
    exact Fin.ext (by omega)
  · simp only [false_iff]
    exact fun hi ↦ h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Concrete non-vacuity witnesses for `matchFin`: both `some` and `none` branches occur for
nontrivial parameters with `K < p`. -/
theorem matchFin_witnesses :
    matchFin 5 10 7 = some ⟨2, by omega⟩ ∧ matchFin 5 10 11 = none :=
  ⟨(matchFin_eq_some_iff (by omega) _).mpr (by decide), (matchFin_eq_none_iff ..).mpr (by decide)⟩

/-- Local Euler factor `E_{kStar, dStar, p}(w, w')` at a prime `p > w`. -/
noncomputable def eulerLocalFactor (K kStar dStar p : ℕ) (w w' : Fin K → ℂ) : ℂ :=
  if ¬ p ∣ dStar then
    1 - ∑ i : Fin K,
      ((p : ℂ) ^ (-(1 + w i)) + (p : ℂ) ^ (-(1 + w' i)) - (p : ℂ) ^ (-(1 + w i + w' i)))
  else
    match matchFin K kStar p with
    | some i => (p : ℂ)⁻¹ * (1 - (p : ℂ) ^ (-w i)) * (1 - (p : ℂ) ^ (-w' i))
    | none => (p : ℂ)⁻¹

/-- Defining equation for `eulerLocalFactor`. -/
lemma eulerLocalFactor_def (K kStar dStar p : ℕ) (w w' : Fin K → ℂ) :
    eulerLocalFactor K kStar dStar p w w' =
      if ¬ p ∣ dStar then
        1 - ∑ i : Fin K,
          ((p : ℂ) ^ (-(1 + w i)) + (p : ℂ) ^ (-(1 + w' i)) - (p : ℂ) ^ (-(1 + w i + w' i)))
      else
        match matchFin K kStar p with
        | some i => (p : ℂ)⁻¹ * (1 - (p : ℂ) ^ (-w i)) * (1 - (p : ℂ) ^ (-w' i))
        | none => (p : ℂ)⁻¹ := rfl

@[simp, grind =]
lemma eulerLocalFactor_of_not_dvd {K kStar dStar p : ℕ} (hnd : ¬ p ∣ dStar)
    (w w' : Fin K → ℂ) :
    eulerLocalFactor K kStar dStar p w w' =
      1 - ∑ i : Fin K,
        ((p : ℂ) ^ (-(1 + w i)) + (p : ℂ) ^ (-(1 + w' i)) - (p : ℂ) ^ (-(1 + w i + w' i))) :=
  ite_eq_left hnd

@[simp]
lemma eulerLocalFactor_of_dvd_of_some {K kStar dStar p : ℕ} (hd : p ∣ dStar) {i : Fin K}
    (hm : matchFin K kStar p = some i) (w w' : Fin K → ℂ) :
    eulerLocalFactor K kStar dStar p w w' =
      (p : ℂ)⁻¹ * (1 - (p : ℂ) ^ (-w i)) * (1 - (p : ℂ) ^ (-w' i)) := by
  rw [eulerLocalFactor_def, ite_eq_right (not_not.mpr hd), hm]

@[simp]
lemma eulerLocalFactor_of_dvd_of_none {K kStar dStar p : ℕ} (hd : p ∣ dStar)
    (hm : matchFin K kStar p = none) (w w' : Fin K → ℂ) :
    eulerLocalFactor K kStar dStar p w w' = (p : ℂ)⁻¹ := by
  rw [eulerLocalFactor_def, ite_eq_right (not_not.mpr hd), hm]

/-- Local zeta normalization multiplier at prime `p`:
`∏ i : Fin K, (1 - p^{-(1 + w i + w' i)}) / ((1 - p^{-(1 + w i)}) * (1 - p^{-(1 + w' i)}))`. -/
noncomputable def zetaLocalMultiplier (p : ℕ) {K : ℕ} (w w' : Fin K → ℂ) : ℂ :=
  ∏ i : Fin K,
    ((1 - (p : ℂ) ^ (-(1 + w i + w' i))) /
      ((1 - (p : ℂ) ^ (-(1 + w i))) * (1 - (p : ℂ) ^ (-(1 + w' i)))))

/-- Defining equation for `zetaLocalMultiplier`. -/
lemma zetaLocalMultiplier_def (p : ℕ) {K : ℕ} (w w' : Fin K → ℂ) :
    zetaLocalMultiplier p w w' =
      ∏ i : Fin K,
        ((1 - (p : ℂ) ^ (-(1 + w i + w' i))) /
          ((1 - (p : ℂ) ^ (-(1 + w i))) * (1 - (p : ℂ) ^ (-(1 + w' i))))) := rfl

/-- Normalized local Euler factor `Ẽ_{kStar, dStar, p} = E_{kStar, dStar, p} * Z_p`. -/
noncomputable def normEulerLocalFactor (K kStar dStar p : ℕ) (w w' : Fin K → ℂ) : ℂ :=
  eulerLocalFactor K kStar dStar p w w' * zetaLocalMultiplier p w w'

/-- Defining equation for `normEulerLocalFactor`. -/
lemma normEulerLocalFactor_def (K kStar dStar p : ℕ) (w w' : Fin K → ℂ) :
    normEulerLocalFactor K kStar dStar p w w' =
      eulerLocalFactor K kStar dStar p w w' * zetaLocalMultiplier p w w' := rfl

private lemma norm_nat_cpow_neg {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖(n : ℂ) ^ (-z)‖ = (n : ℝ) ^ (-z.re) := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn), Complex.neg_re]

private lemma norm_nat_cpow_neg_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} {s : ℝ} (hs : s ≤ z.re) :
    ‖(n : ℂ) ^ (-z)‖ ≤ (n : ℝ) ^ (-s) := by
  rw [norm_nat_cpow_neg (Nat.pos_of_ne_zero (by omega))]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg hs)

private lemma norm_nat_cpow_neg_le_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(n : ℂ) ^ (-z)‖ ≤ 1 := by
  simpa using norm_nat_cpow_neg_le hn hz

/-- Norm bound for `eulerLocalFactor` when `p ∤ dStar` in terms of any uniform lower bound `sMin`
on the real parts of `w` and `w'`. -/
theorem norm_eulerLocalFactor_of_not_dvd {K kStar dStar p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ dStar) {w w' : Fin K → ℂ} {sMin : ℝ} (hs0 : 0 ≤ sMin)
    (hw : ∀ i, sMin ≤ (w i).re) (hw' : ∀ i, sMin ≤ (w' i).re) :
    ‖eulerLocalFactor K kStar dStar p w w'‖ ≤ 1 + 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin)) := by
  rw [eulerLocalFactor_of_not_dvd hnd]
  have hp1 : 1 ≤ p := hp.one_lt.le
  calc ‖1 - ∑ i : Fin K,
          ((p : ℂ) ^ (-(1 + w i)) + (p : ℂ) ^ (-(1 + w' i)) - (p : ℂ) ^ (-(1 + w i + w' i)))‖
      ≤ 1 + ∑ i : Fin K,
          ‖(p : ℂ) ^ (-(1 + w i)) + (p : ℂ) ^ (-(1 + w' i)) - (p : ℂ) ^ (-(1 + w i + w' i))‖ :=
        (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact norm_sum_le _ _)
    _ ≤ 1 + ∑ _i : Fin K, (3 * (p : ℝ) ^ (-(1 + sMin))) := by
        gcongr with i _
        have h1 := norm_nat_cpow_neg_le hp1 (z := 1 + w i) (s := 1 + sMin)
          (by simp only [Complex.add_re, Complex.one_re]; linarith [hw i])
        have h2 := norm_nat_cpow_neg_le hp1 (z := 1 + w' i) (s := 1 + sMin)
          (by simp only [Complex.add_re, Complex.one_re]; linarith [hw' i])
        have h3 := norm_nat_cpow_neg_le hp1 (z := 1 + w i + w' i) (s := 1 + sMin)
          (by simp only [Complex.add_re, Complex.one_re]; linarith [hw i, hw' i])
        have htri1 := norm_sub_le ((p : ℂ) ^ (-(1 + w i)) + (p : ℂ) ^ (-(1 + w' i)))
          ((p : ℂ) ^ (-(1 + w i + w' i)))
        have htri2 := norm_add_le ((p : ℂ) ^ (-(1 + w i))) ((p : ℂ) ^ (-(1 + w' i)))
        linarith
    _ = 1 + 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Norm bound `‖eulerLocalFactor K kStar dStar p w w'‖ ≤ 4 / p` when `p ∣ dStar` and
`0 ≤ (w i).re, 0 ≤ (w' i).re`. -/
theorem norm_eulerLocalFactor_of_dvd {K kStar dStar p : ℕ} (hp : p.Prime)
    (hd : p ∣ dStar) {w w' : Fin K → ℂ} (hw : ∀ i, 0 ≤ (w i).re) (hw' : ∀ i, 0 ≤ (w' i).re) :
    ‖eulerLocalFactor K kStar dStar p w w'‖ ≤ 4 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [eulerLocalFactor_def, ite_eq_right (not_not.mpr hd)]
  cases hm : matchFin K kStar p with
  | none =>
    rw [norm_inv, Complex.norm_natCast, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp0.le
  | some i =>
    have h1 : ‖1 - (p : ℂ) ^ (-w i)‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-w i))
      have := norm_nat_cpow_neg_le_one hp.one_lt.le (hw i)
      rw [norm_one] at *; linarith
    have h2 : ‖1 - (p : ℂ) ^ (-w' i)‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-w' i))
      have := norm_nat_cpow_neg_le_one hp.one_lt.le (hw' i)
      rw [norm_one] at *; linarith
    calc ‖(p : ℂ)⁻¹ * (1 - (p : ℂ) ^ (-w i)) * (1 - (p : ℂ) ^ (-w' i))‖
        = (p : ℝ)⁻¹ * ‖1 - (p : ℂ) ^ (-w i)‖ * ‖1 - (p : ℂ) ^ (-w' i)‖ := by simp
      _ ≤ (p : ℝ)⁻¹ * 2 * 2 := by gcongr
      _ = 4 / (p : ℝ) := by ring

end LocalFactors

/-! ### 2. Infinite Admissible Sum and Multivariate Euler Product -/

section AdmissibleEulerProduct

/-- Non-vacuity witness: the constant-`1` pair `(fun _ ↦ 1, fun _ ↦ 1)` is always admissible. -/
@[simp]
theorem isAdmissibleTuple_one_one (K P_w kStar dStar : ℕ) :
    IsAdmissibleTuple K P_w kStar dStar (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [isAdmissibleTuple_def]
  refine ⟨fun _ ↦ ⟨le_rfl, le_rfl, squarefree_one, squarefree_one, Nat.coprime_one_left _,
    Nat.coprime_one_left _⟩, fun _ _ _ ↦ by simp, fun p hp _ _ h1 ↦ ?_⟩
  simp only [Nat.lcm_one_left] at h1
  exact absurd h1 hp.not_dvd_one

/-- Summand of the infinite admissible `*`-sum `F(w, w')`. -/
noncomputable def admissibleSummand (K P_w kStar dStar : ℕ) (w w' : Fin K → ℂ)
    (dd' : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  if IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2 then
    (∏ i : Fin K,
      (ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
      (ArithmeticFunction.moebius (dd'.2 i) : ℂ) *
      (dd'.1 i : ℂ) ^ (-w i) * (dd'.2 i : ℂ) ^ (-w' i)) /
      (tupleLcm dStar dd'.1 dd'.2 : ℂ)
  else 0

/-- Defining equation for `admissibleSummand`. -/
lemma admissibleSummand_def (K P_w kStar dStar : ℕ) (w w' : Fin K → ℂ)
    (dd' : (Fin K → ℕ) × (Fin K → ℕ)) :
    admissibleSummand K P_w kStar dStar w w' dd' =
      if IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2 then
        (∏ i : Fin K,
          (ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
          (ArithmeticFunction.moebius (dd'.2 i) : ℂ) *
          (dd'.1 i : ℂ) ^ (-w i) * (dd'.2 i : ℂ) ^ (-w' i)) /
          (tupleLcm dStar dd'.1 dd'.2 : ℂ)
      else 0 := rfl

@[simp, grind =]
lemma admissibleSummand_of_not_admissible {K P_w kStar dStar : ℕ} (w w' : Fin K → ℂ)
    {dd' : (Fin K → ℕ) × (Fin K → ℕ)}
    (h : ¬ IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2) :
    admissibleSummand K P_w kStar dStar w w' dd' = 0 := by
  rw [admissibleSummand_def, ite_eq_right h]

private abbrev LocalChoice (K : ℕ) := Unit ⊕ Fin K ⊕ Fin K ⊕ Fin K

private noncomputable def localChoiceWeight {K : ℕ} (kStar dStar p : ℕ) (w w' : Fin K → ℂ)
    (c : LocalChoice K) : ℂ :=
  if ¬ p ∣ dStar then
    match c with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl i) => -(p : ℂ) ^ (-(1 + w i))
    | Sum.inr (Sum.inr (Sum.inl i)) => -(p : ℂ) ^ (-(1 + w' i))
    | Sum.inr (Sum.inr (Sum.inr i)) => (p : ℂ) ^ (-(1 + w i + w' i))
  else
    match c with
    | Sum.inl () => (p : ℂ)⁻¹
    | Sum.inr (Sum.inl i) =>
        if p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) then -(p : ℂ) ^ (-(1 + w i)) else 0
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        if p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) then -(p : ℂ) ^ (-(1 + w' i)) else 0
    | Sum.inr (Sum.inr (Sum.inr i)) =>
        if p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) then (p : ℂ) ^ (-(1 + w i + w' i))
        else 0

private lemma sum_localChoice_split {K : ℕ} {α : Type*} [AddCommMonoid α]
    (f : LocalChoice K → α) :
    ∑ c : LocalChoice K, f c =
      f (Sum.inl ()) + (∑ i : Fin K, f (Sum.inr (Sum.inl i))) +
        (∑ i : Fin K, f (Sum.inr (Sum.inr (Sum.inl i)))) +
        ∑ i : Fin K, f (Sum.inr (Sum.inr (Sum.inr i))) := by
  simp [LocalChoice, Fintype.sum_sum_type, add_assoc]

private lemma sum_localChoiceWeight_eq_eulerLocalFactor {K kStar dStar p : ℕ}
    (hp : p.Prime) (hKp : K < p) (w w' : Fin K → ℂ) :
    ∑ c : LocalChoice K, localChoiceWeight kStar dStar p w w' c =
      eulerLocalFactor K kStar dStar p w w' := by
  rw [sum_localChoice_split]
  by_cases hd : p ∣ dStar
  · have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hcpow_one (z : ℂ) : (p : ℂ) ^ (-(1 + z)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
      rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
    have hcpow_two (z₁ z₂ : ℂ) :
        (p : ℂ) ^ (-(1 + z₁ + z₂)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z₁) * (p : ℂ) ^ (-z₂) := by
      rw [show -(1 + z₁ + z₂) = -1 + (-z₁ + -z₂) by ring, Complex.cpow_add _ _ hp0,
        Complex.cpow_add _ _ hp0, Complex.cpow_neg_one, mul_assoc]
    cases hm : matchFin K kStar p with
    | none =>
      rw [eulerLocalFactor_of_dvd_of_none hd hm]
      simp [localChoiceWeight, hd, (matchFin_eq_none_iff K kStar p).mp hm]
    | some j =>
      rw [eulerLocalFactor_of_dvd_of_some hd hm]
      have hj := (matchFin_eq_some_iff hKp j).mp hm
      have huniq : ∀ i : Fin K,
          (p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ))) ↔ i = j := fun i ↦
        ⟨fun hi ↦ Option.some.inj (((matchFin_eq_some_iff hKp i).mpr hi).symm.trans hm),
          fun h ↦ h ▸ hj⟩
      simp only [localChoiceWeight, ite_eq_right (not_not.mpr hd), huniq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [hcpow_one (w j), hcpow_one (w' j), hcpow_two (w j) (w' j)]; ring
  · rw [eulerLocalFactor_of_not_dvd hd]
    simp only [localChoiceWeight, ite_eq_left hd, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

private def choiceHas1 {K : ℕ} (c : LocalChoice K) (i : Fin K) : Prop :=
  c = Sum.inr (Sum.inl i) ∨ c = Sum.inr (Sum.inr (Sum.inr i))

private def choiceHas2 {K : ℕ} (c : LocalChoice K) (i : Fin K) : Prop :=
  c = Sum.inr (Sum.inr (Sum.inl i)) ∨ c = Sum.inr (Sum.inr (Sum.inr i))

private def choiceD1 {K : ℕ} (p : ℕ) (c : LocalChoice K) (i : Fin K) : ℕ :=
  if c = Sum.inr (Sum.inl i) ∨ c = Sum.inr (Sum.inr (Sum.inr i)) then p else 1

private def choiceD2 {K : ℕ} (p : ℕ) (c : LocalChoice K) (i : Fin K) : ℕ :=
  if c = Sum.inr (Sum.inr (Sum.inl i)) ∨ c = Sum.inr (Sum.inr (Sum.inr i)) then p else 1

private def tupleOfChoices {K : ℕ} (S : Finset ℕ) (f : S → LocalChoice K) :
    (Fin K → ℕ) × (Fin K → ℕ) :=
  (fun i ↦ ∏ p : S, choiceD1 p.1 (f p) i, fun i ↦ ∏ p : S, choiceD2 p.1 (f p) i)

private lemma factorization_prod_ite_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (P : S → Prop) [DecidablePred P] (q : ℕ) :
    (∏ p : S, if P p then p.1 else 1).factorization q =
      if ∃ hqS : q ∈ S, P ⟨q, hqS⟩ then 1 else 0 := by
  have hpos : ∀ p : S, (if P p then p.1 else 1) ≠ 0 := fun p ↦ by
    split_ifs; exacts [(hS p.1 p.2).ne_zero, one_ne_zero]
  rw [Nat.factorization_prod_apply fun p _ ↦ hpos p]
  have hterm (p : S) : (if P p then p.1 else 1).factorization q =
      if p.1 = q ∧ P p then 1 else 0 := by
    by_cases hP : P p
    · rw [ite_eq_left hP, (hS p.1 p.2).factorization, Finsupp.single_apply]
      by_cases hpq : p.1 = q <;> simp [hP, hpq]
    · simp [hP]
  simp_rw [hterm]
  by_cases hqS : q ∈ S
  · have : (∑ p : S, if p.1 = q ∧ P p then 1 else 0) =
        ∑ p : S, if p = (⟨q, hqS⟩ : S) then (if P ⟨q, hqS⟩ then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        by_cases heq : p = ⟨q, hqS⟩
        · subst heq; simp
        · have hne : p.1 ≠ q := fun h ↦ heq (Subtype.ext h)
          simp [heq, hne]
    rw [this, Finset.sum_ite_eq']
    by_cases hP : P ⟨q, hqS⟩ <;> simp [hqS, hP]
  · have hne : ∀ p : S, p.1 ≠ q := fun p h ↦ hqS (h ▸ p.2)
    simp [hqS, hne]

private lemma prime_dvd_prod_ite_prime_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (P : S → Prop) [DecidablePred P] {q : ℕ} (hq : q.Prime) :
    q ∣ (∏ p : S, if P p then p.1 else 1) ↔ ∃ hqS : q ∈ S, P ⟨q, hqS⟩ := by
  have hpos : 0 < ∏ p : S, if P p then p.1 else 1 :=
    Finset.prod_pos fun p _ ↦ by split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
  rw [hq.dvd_iff_one_le_factorization hpos.ne', factorization_prod_ite_prime hS P q]
  split_ifs with h <;> simp [h]

private lemma squarefree_prod_ite_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (P : S → Prop) [DecidablePred P] :
    Squarefree (∏ p : S, if P p then p.1 else 1) := by
  have hpos : 0 < ∏ p : S, if P p then p.1 else 1 :=
    Finset.prod_pos fun p _ ↦ by split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqq
  have hq2 : q ^ 2 ∣ ∏ p : S, if P p then p.1 else 1 := by simpa [sq] using hqq
  have hge := (hq.pow_dvd_iff_le_factorization hpos.ne').mp hq2
  rw [factorization_prod_ite_prime hS P q] at hge
  split_ifs at hge <;> omega

private lemma tupleOfChoices_injective {K : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Function.Injective (tupleOfChoices (K := K) S) := by
  intro f g hfg
  funext ⟨p, hpS⟩
  have hp := hS p hpS
  have h1 (i : Fin K) :
      choiceHas1 (f ⟨p, hpS⟩) i ↔ choiceHas1 (g ⟨p, hpS⟩) i := by
    have := congrArg (fun x ↦ p ∣ x.1 i) hfg
    simp only [tupleOfChoices, choiceD1, prime_dvd_prod_ite_prime_iff hS _ hp] at this
    exact ⟨fun h ↦ (this.mp ⟨hpS, h⟩).2, fun h ↦ (this.mpr ⟨hpS, h⟩).2⟩
  have h2 (i : Fin K) :
      choiceHas2 (f ⟨p, hpS⟩) i ↔ choiceHas2 (g ⟨p, hpS⟩) i := by
    have := congrArg (fun x ↦ p ∣ x.2 i) hfg
    simp only [tupleOfChoices, choiceD2, prime_dvd_prod_ite_prime_iff hS _ hp] at this
    exact ⟨fun h ↦ (this.mp ⟨hpS, h⟩).2, fun h ↦ (this.mpr ⟨hpS, h⟩).2⟩
  cases hfp : f ⟨p, hpS⟩ with
  | inl u =>
    cases hgp : g ⟨p, hpS⟩ with
    | inl v => rfl
    | inr x =>
      rcases x with j | j | j
      · have := (h1 j).mpr (Or.inl hgp); simp [choiceHas1, hfp] at this
      · have := (h2 j).mpr (Or.inl hgp); simp [choiceHas2, hfp] at this
      · have := (h1 j).mpr (Or.inr hgp); simp [choiceHas1, hfp] at this
  | inr x =>
    rcases x with i | i | i
    · rcases (h1 i).mp (Or.inl hfp) with hgp | hgp
      · exact hgp.symm
      · have := (h2 i).mpr (Or.inr hgp); simp [choiceHas2, hfp] at this
    · rcases (h2 i).mp (Or.inl hfp) with hgp | hgp
      · exact hgp.symm
      · have := (h1 i).mpr (Or.inr hgp); simp [choiceHas1, hfp] at this
    · rcases (h1 i).mp (Or.inr hfp) with hgp | hgp <;>
        rcases (h2 i).mp (Or.inr hfp) with hgp' | hgp'
      · rw [hgp] at hgp'; cases hgp'
      · exact hgp'.symm
      · exact hgp.symm
      · exact hgp.symm

private lemma lcm_prod_tupleOfChoices_eq {K : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {dStar : ℕ} (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar) (hdS : dStar.primeFactors ⊆ S)
    (f : S → LocalChoice K) :
    tupleLcm dStar (tupleOfChoices S f).1 (tupleOfChoices S f).2 =
      ∏ p : S, if p.1 ∣ dStar ∨ f p ≠ Sum.inl () then p.1 else 1 := by
  rw [tupleLcm_def]
  have h1pos (i : Fin K) : 0 < (tupleOfChoices S f).1 i :=
    Finset.prod_pos fun p _ ↦ by
      simp only [choiceD1]; split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
  have h2pos (i : Fin K) : 0 < (tupleOfChoices S f).2 i :=
    Finset.prod_pos fun p _ ↦ by
      simp only [choiceD2]; split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
  have hprod_pos :
      0 < ∏ i : Fin K, Nat.lcm ((tupleOfChoices S f).1 i) ((tupleOfChoices S f).2 i) :=
    Finset.prod_pos fun i _ ↦ Nat.lcm_pos (h1pos i) (h2pos i)
  have hposL : 0 < Nat.lcm dStar
      (∏ i : Fin K, Nat.lcm ((tupleOfChoices S f).1 i) ((tupleOfChoices S f).2 i)) :=
    Nat.lcm_pos (by omega) hprod_pos
  have hposR : 0 < ∏ p : S, if p.1 ∣ dStar ∨ f p ≠ Sum.inl () then p.1 else 1 :=
    Finset.prod_pos fun p _ ↦ by split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
  classical
  apply Nat.factorization_inj hposL.ne' hposR.ne'
  ext q
  rw [Nat.factorization_lcm (by omega) hprod_pos.ne', Finsupp.sup_apply,
    Nat.factorization_prod_apply fun i _ ↦ (Nat.lcm_pos (h1pos i) (h2pos i)).ne',
    factorization_prod_ite_prime hS]
  have h_lcm_i (i : Fin K) :
      (Nat.lcm ((tupleOfChoices S f).1 i) ((tupleOfChoices S f).2 i)).factorization q =
        if ∃ hqS : q ∈ S, choiceHas1 (f ⟨q, hqS⟩) i ∨ choiceHas2 (f ⟨q, hqS⟩) i then 1 else 0 := by
    rw [Nat.factorization_lcm (h1pos i).ne' (h2pos i).ne', Finsupp.sup_apply]
    simp only [tupleOfChoices, choiceD1, choiceD2, factorization_prod_ite_prime hS]
    by_cases hqS : q ∈ S
    · by_cases h1 : choiceHas1 (f ⟨q, hqS⟩) i <;> by_cases h2 : choiceHas2 (f ⟨q, hqS⟩) i <;>
        simp [choiceHas1, choiceHas2] at h1 h2 ⊢ <;> simp [hqS, h1, h2]
    · simp [hqS]
  simp_rw [h_lcm_i]
  have hsum_eq : (∑ i : Fin K,
      if ∃ hqS : q ∈ S, choiceHas1 (f ⟨q, hqS⟩) i ∨ choiceHas2 (f ⟨q, hqS⟩) i then 1 else 0) =
      if ∃ hqS : q ∈ S, f ⟨q, hqS⟩ ≠ Sum.inl () then 1 else 0 := by
    by_cases hqS : q ∈ S
    · cases hfq : f ⟨q, hqS⟩ with
      | inl u => simp [hqS, hfq, choiceHas1, choiceHas2]
      | inr x =>
        rcases x with i₀ | i₀ | i₀
        · have hiff : ∀ i : Fin K, (choiceHas1 (Sum.inr (Sum.inl i₀)) i ∨
              choiceHas2 (Sum.inr (Sum.inl i₀)) i) ↔ i = i₀ :=
            fun i ↦ by simp [choiceHas1, choiceHas2, eq_comm]
          simp [hqS, hfq, hiff]
        · have hiff : ∀ i : Fin K, (choiceHas1 (Sum.inr (Sum.inr (Sum.inl i₀))) i ∨
              choiceHas2 (Sum.inr (Sum.inr (Sum.inl i₀))) i) ↔ i = i₀ :=
            fun i ↦ by simp [choiceHas1, choiceHas2, eq_comm]
          simp [hqS, hfq, hiff]
        · have hiff : ∀ i : Fin K, (choiceHas1 (Sum.inr (Sum.inr (Sum.inr i₀))) i ∨
              choiceHas2 (Sum.inr (Sum.inr (Sum.inr i₀))) i) ↔ i = i₀ :=
            fun i ↦ by simp [choiceHas1, choiceHas2, eq_comm]
          simp [hqS, hfq, hiff]
    · simp [hqS]
  rw [hsum_eq]
  have hd_fac : dStar.factorization q = if ∃ _ : q ∈ S, q ∣ dStar then 1 else 0 := by
    by_cases hq : q.Prime ∧ q ∣ dStar
    · have hqS : q ∈ S := hdS (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, by omega⟩)
      have hge1 : 1 ≤ dStar.factorization q :=
        (hq.1.dvd_iff_one_le_factorization (by omega)).mp hq.2
      have hle1 : dStar.factorization q ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact Nat.squarefree_iff_prime_squarefree.mp hdsq q hq.1
          (by simpa [sq] using (hq.1.pow_dvd_iff_le_factorization (by omega)).mpr hgt)
      simp [hqS, hq.2]; omega
    · by_cases hqp : q.Prime
      · have hnd : ¬ q ∣ dStar := fun h ↦ hq ⟨hqp, h⟩
        simp [Nat.factorization_eq_zero_of_not_dvd hnd, hnd]
      · have hnotS : q ∉ S := fun h ↦ hqp (hS q h)
        simp [Nat.factorization_eq_zero_of_not_prime dStar hqp, hnotS]
  rw [hd_fac]
  by_cases hqS : q ∈ S
  · by_cases hqd : q ∣ dStar <;> by_cases hfn : f ⟨q, hqS⟩ ≠ Sum.inl () <;>
      simp [hqS, hqd, hfn]
  · simp [hqS]

private lemma moebius_prod_ite_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (P : S → Prop) [DecidablePred P] :
    (ArithmeticFunction.moebius (∏ p : S, if P p then p.1 else 1) : ℂ) =
      ∏ p : S, (ArithmeticFunction.moebius (if P p then p.1 else 1) : ℂ) := by
  have hcop : Set.Pairwise (Finset.univ : Finset S)
      (fun p q ↦ Nat.Coprime (if P p then p.1 else 1) (if P q then q.1 else 1)) := by
    intro p _ q _ hpq
    split_ifs
    · exact (Nat.coprime_primes (hS p.1 p.2) (hS q.1 q.2)).mpr (fun h ↦ hpq (Subtype.ext h))
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
  rw [ArithmeticFunction.isMultiplicative_moebius.map_prod _ Finset.univ hcop, Int.cast_prod]

private lemma nat_prod_cpow_eq_prod_cpow {ι : Type*} (s : Finset ι) (a : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, a i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Nat.cast_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_natCast, ih]

private lemma admissibleSummand_tupleOfChoices {K P_w kStar dStar : ℕ} {w_cut : ℝ}
    (hPw : ∀ p, p.Prime → (p ∣ P_w ↔ (p : ℝ) ≤ w_cut))
    (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ)) (hdS : dStar.primeFactors ⊆ S)
    (w w' : Fin K → ℂ) (f : S → LocalChoice K) :
    admissibleSummand K P_w kStar dStar w w' (tupleOfChoices S f) =
      ∏ p : S, localChoiceWeight kStar dStar p.1 w w' (f p) := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  have h1 : ∀ i, 1 ≤ (tupleOfChoices S f).1 i ∧ 1 ≤ (tupleOfChoices S f).2 i ∧
      Squarefree ((tupleOfChoices S f).1 i) ∧ Squarefree ((tupleOfChoices S f).2 i) ∧
      Nat.Coprime ((tupleOfChoices S f).1 i) P_w ∧ Nat.Coprime ((tupleOfChoices S f).2 i) P_w := by
    intro i
    have hp1 : 0 < (tupleOfChoices S f).1 i :=
      Finset.prod_pos fun p _ ↦ by
        simp only [choiceD1]; split_ifs; exacts [(hSp p.1 p.2).pos, Nat.one_pos]
    have hp2 : 0 < (tupleOfChoices S f).2 i :=
      Finset.prod_pos fun p _ ↦ by
        simp only [choiceD2]; split_ifs; exacts [(hSp p.1 p.2).pos, Nat.one_pos]
    refine ⟨hp1, hp2, squarefree_prod_ite_prime hSp _, squarefree_prod_ite_prime hSp _, ?_, ?_⟩
    · refine Nat.coprime_of_dvd fun q hq hqd hqP ↦ ?_
      obtain ⟨hqS, _⟩ := (prime_dvd_prod_ite_prime_iff hSp _ hq).mp hqd
      linarith [(hPw q hq).mp hqP, (hS q hqS).2]
    · refine Nat.coprime_of_dvd fun q hq hqd hqP ↦ ?_
      obtain ⟨hqS, _⟩ := (prime_dvd_prod_ite_prime_iff hSp _ hq).mp hqd
      linarith [(hPw q hq).mp hqP, (hS q hqS).2]
  have h2 : Pairwise (fun i j ↦ Nat.Coprime
      (Nat.lcm ((tupleOfChoices S f).1 i) ((tupleOfChoices S f).2 i))
      (Nat.lcm ((tupleOfChoices S f).1 j) ((tupleOfChoices S f).2 j))) := by
    intro i j hij
    refine Nat.coprime_of_dvd fun q hq hqi hqj ↦ ?_
    rw [hq.dvd_lcm] at hqi hqj
    have hmem (k : Fin K) (hk : q ∣ (tupleOfChoices S f).1 k ∨ q ∣ (tupleOfChoices S f).2 k) :
        ∃ hqS : q ∈ S, choiceHas1 (f ⟨q, hqS⟩) k ∨ choiceHas2 (f ⟨q, hqS⟩) k := by
      rcases hk with h | h
      · obtain ⟨hqS, hc⟩ := (prime_dvd_prod_ite_prime_iff hSp _ hq).mp h; exact ⟨hqS, Or.inl hc⟩
      · obtain ⟨hqS, hc⟩ := (prime_dvd_prod_ite_prime_iff hSp _ hq).mp h; exact ⟨hqS, Or.inr hc⟩
    obtain ⟨hqS, hfi⟩ := hmem i hqi
    obtain ⟨_, hfj⟩ := hmem j hqj
    rcases hfi with (h | h) | (h | h) <;> rcases hfj with (h' | h') | (h' | h') <;>
      rw [h] at h' <;> cases h' <;> exact hij rfl
  by_cases h3 : ∀ p, p.Prime → p ∣ dStar → ∀ i,
      p ∣ Nat.lcm ((tupleOfChoices S f).1 i) ((tupleOfChoices S f).2 i) →
        p ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ))
  · have hadm : IsAdmissibleTuple K P_w kStar dStar
        (tupleOfChoices S f).1 (tupleOfChoices S f).2 :=
      (isAdmissibleTuple_def K P_w kStar dStar _ _).mpr ⟨h1, h2, h3⟩
    rw [admissibleSummand_def, ite_eq_left hadm,
      lcm_prod_tupleOfChoices_eq hSp hd1 hdsq hdS f]
    have hmob1 (i : Fin K) : (ArithmeticFunction.moebius ((tupleOfChoices S f).1 i) : ℂ) =
        ∏ p : S, (ArithmeticFunction.moebius (choiceD1 p.1 (f p) i) : ℂ) :=
      moebius_prod_ite_prime hSp _
    have hmob2 (i : Fin K) : (ArithmeticFunction.moebius ((tupleOfChoices S f).2 i) : ℂ) =
        ∏ p : S, (ArithmeticFunction.moebius (choiceD2 p.1 (f p) i) : ℂ) :=
      moebius_prod_ite_prime hSp _
    have hpow1 (i : Fin K) : ((tupleOfChoices S f).1 i : ℂ) ^ (-w i) =
        ∏ p : S, (choiceD1 p.1 (f p) i : ℂ) ^ (-w i) := nat_prod_cpow_eq_prod_cpow _ _ _
    have hpow2 (i : Fin K) : ((tupleOfChoices S f).2 i : ℂ) ^ (-w' i) =
        ∏ p : S, (choiceD2 p.1 (f p) i : ℂ) ^ (-w' i) := nat_prod_cpow_eq_prod_cpow _ _ _
    simp_rw [hmob1, hmob2, hpow1, hpow2, ← Finset.prod_mul_distrib]
    rw [Finset.prod_comm, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp : p.1.Prime := hSp p.1 p.2
    have hp0 : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hcpow1 (z : ℂ) : (p.1 : ℂ) ^ (-z) / (p.1 : ℂ) = (p.1 : ℂ) ^ (-(1 + z)) := by
      rw [div_eq_mul_inv, neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one, mul_comm]
    have hcpow2 (z₁ z₂ : ℂ) :
        (p.1 : ℂ) ^ (-z₁) * (p.1 : ℂ) ^ (-z₂) / (p.1 : ℂ) = (p.1 : ℂ) ^ (-(1 + z₁ + z₂)) := by
      rw [div_eq_mul_inv, show -(1 + z₁ + z₂) = -1 + (-z₁ + -z₂) by ring,
        Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]; ring
    cases hfp : f p with
    | inl u =>
      by_cases hpd : p.1 ∣ dStar <;>
        simp [choiceD1, choiceD2, localChoiceWeight, hpd, div_eq_mul_inv]
    | inr x =>
      rcases x with j | j | j
      · have hprod_j : ∏ i : Fin K,
            (ArithmeticFunction.moebius (choiceD1 p.1 (Sum.inr (Sum.inl j)) i) : ℂ) *
            (ArithmeticFunction.moebius (choiceD2 p.1 (Sum.inr (Sum.inl j)) i) : ℂ) *
            (choiceD1 p.1 (Sum.inr (Sum.inl j)) i : ℂ) ^ (-w i) *
            (choiceD2 p.1 (Sum.inr (Sum.inl j)) i : ℂ) ^ (-w' i) = -(p.1 : ℂ) ^ (-w j) := by
          rw [Finset.prod_eq_single j]
          · simp [choiceD1, choiceD2, ArithmeticFunction.moebius_apply_prime hp]
          · intro i _ hij; simp [choiceD1, choiceD2, hij.symm]
          · exact fun h ↦ absurd (Finset.mem_univ j) h
        rw [hprod_j]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, or_true, ↓reduceIte, neg_div, hcpow1]
        by_cases hpd : p.1 ∣ dStar
        · have hmatch := h3 p.1 hp hpd j (hp.dvd_lcm.mpr (Or.inl
            ((prime_dvd_prod_ite_prime_iff hSp _ hp).mpr ⟨p.2, Or.inl hfp⟩)))
          simp [localChoiceWeight, hpd, hmatch]
        · simp [localChoiceWeight, hpd]
      · have hprod_j : ∏ i : Fin K,
            (ArithmeticFunction.moebius (choiceD1 p.1 (Sum.inr (Sum.inr (Sum.inl j))) i) : ℂ) *
            (ArithmeticFunction.moebius (choiceD2 p.1 (Sum.inr (Sum.inr (Sum.inl j))) i) : ℂ) *
            (choiceD1 p.1 (Sum.inr (Sum.inr (Sum.inl j))) i : ℂ) ^ (-w i) *
            (choiceD2 p.1 (Sum.inr (Sum.inr (Sum.inl j))) i : ℂ) ^ (-w' i) =
              -(p.1 : ℂ) ^ (-w' j) := by
          rw [Finset.prod_eq_single j]
          · simp [choiceD1, choiceD2, ArithmeticFunction.moebius_apply_prime hp]
          · intro i _ hij; simp [choiceD1, choiceD2, hij.symm]
          · exact fun h ↦ absurd (Finset.mem_univ j) h
        rw [hprod_j]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, or_true, ↓reduceIte, neg_div, hcpow1]
        by_cases hpd : p.1 ∣ dStar
        · have hmatch := h3 p.1 hp hpd j (hp.dvd_lcm.mpr (Or.inr
            ((prime_dvd_prod_ite_prime_iff hSp _ hp).mpr ⟨p.2, Or.inl hfp⟩)))
          simp [localChoiceWeight, hpd, hmatch]
        · simp [localChoiceWeight, hpd]
      · have hprod_j : ∏ i : Fin K,
            (ArithmeticFunction.moebius (choiceD1 p.1 (Sum.inr (Sum.inr (Sum.inr j))) i) : ℂ) *
            (ArithmeticFunction.moebius (choiceD2 p.1 (Sum.inr (Sum.inr (Sum.inr j))) i) : ℂ) *
            (choiceD1 p.1 (Sum.inr (Sum.inr (Sum.inr j))) i : ℂ) ^ (-w i) *
            (choiceD2 p.1 (Sum.inr (Sum.inr (Sum.inr j))) i : ℂ) ^ (-w' i) =
              (p.1 : ℂ) ^ (-w j) * (p.1 : ℂ) ^ (-w' j) := by
          rw [Finset.prod_eq_single j]
          · simp [choiceD1, choiceD2, ArithmeticFunction.moebius_apply_prime hp]
          · intro i _ hij; simp [choiceD1, choiceD2, hij.symm]
          · exact fun h ↦ absurd (Finset.mem_univ j) h
        rw [hprod_j]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, or_true, ↓reduceIte, hcpow2]
        by_cases hpd : p.1 ∣ dStar
        · have hmatch := h3 p.1 hp hpd j (hp.dvd_lcm.mpr (Or.inl
            ((prime_dvd_prod_ite_prime_iff hSp _ hp).mpr ⟨p.2, Or.inr hfp⟩)))
          simp [localChoiceWeight, hpd, hmatch]
        · simp [localChoiceWeight, hpd]
  · rw [admissibleSummand_def, ite_eq_right fun h ↦ h3 ((isAdmissibleTuple_def ..).mp h).2.2]
    push Not at h3
    rcases h3 with ⟨q, hq, hqd, i, hqlcm, hqnd⟩
    have hqS : q ∈ S := hdS (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨q, hqS⟩ : S)) ?_
    rw [hq.dvd_lcm] at hqlcm
    rcases hqlcm with h1q | h2q
    · obtain ⟨_, hfq⟩ := (prime_dvd_prod_ite_prime_iff hSp _ hq).mp h1q
      rcases hfq with hfq | hfq <;> simp [localChoiceWeight, hqd, hfq, hqnd]
    · obtain ⟨_, hfq⟩ := (prime_dvd_prod_ite_prime_iff hSp _ hq).mp h2q
      rcases hfq with hfq | hfq <;> simp [localChoiceWeight, hqd, hfq, hqnd]

private lemma exists_choices_of_admissible {K P_w kStar dStar : ℕ}
    {dd' : (Fin K → ℕ) × (Fin K → ℕ)}
    (hadm : IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i, (dd'.1 i).primeFactors ⊆ S ∧ (dd'.2 i).primeFactors ⊆ S) :
    ∃ f : S → LocalChoice K, tupleOfChoices S f = dd' := by
  classical
  rcases (isAdmissibleTuple_def K P_w kStar dStar dd'.1 dd'.2).mp hadm with
    ⟨hadm1, hadm2, -⟩
  have hchoice : ∀ p : S, ∃ c : LocalChoice K,
      (∀ i, p.1 ∣ dd'.1 i ↔ choiceHas1 c i) ∧ (∀ i, p.1 ∣ dd'.2 i ↔ choiceHas2 c i) := by
    intro p; have hp := hS p.1 p.2
    by_cases hex : ∃ i : Fin K, p.1 ∣ Nat.lcm (dd'.1 i) (dd'.2 i)
    · rcases hex with ⟨i, hi⟩
      have huniq : ∀ j : Fin K, p.1 ∣ Nat.lcm (dd'.1 j) (dd'.2 j) → j = i := fun j hj ↦ by
        by_contra hji
        exact hp.not_dvd_one (Nat.dvd_gcd hj hi |>.trans (by rw [hadm2 hji]))
      by_cases h1 : p.1 ∣ dd'.1 i
      · by_cases h2 : p.1 ∣ dd'.2 i
        · refine ⟨Sum.inr (Sum.inr (Sum.inr i)), fun j ↦ ?_, fun j ↦ ?_⟩
          · exact ⟨fun hj ↦ Or.inr (by rw [huniq j (hp.dvd_lcm.mpr (Or.inl hj))]),
              fun h ↦ by rcases h with h | h <;> cases h; exact h1⟩
          · exact ⟨fun hj ↦ Or.inr (by rw [huniq j (hp.dvd_lcm.mpr (Or.inr hj))]),
              fun h ↦ by rcases h with h | h <;> cases h; exact h2⟩
        · refine ⟨Sum.inr (Sum.inl i), fun j ↦ ?_, fun j ↦ ?_⟩
          · exact ⟨fun hj ↦ Or.inl (by rw [huniq j (hp.dvd_lcm.mpr (Or.inl hj))]),
              fun h ↦ by rcases h with h | h <;> cases h; exact h1⟩
          · exact ⟨fun hj ↦ absurd (huniq j (hp.dvd_lcm.mpr (Or.inr hj)) ▸ hj) h2,
              fun h ↦ by rcases h with h | h <;> cases h⟩
      · have h2 : p.1 ∣ dd'.2 i := (hp.dvd_lcm.mp hi).resolve_left h1
        refine ⟨Sum.inr (Sum.inr (Sum.inl i)), fun j ↦ ?_, fun j ↦ ?_⟩
        · exact ⟨fun hj ↦ absurd (huniq j (hp.dvd_lcm.mpr (Or.inl hj)) ▸ hj) h1,
            fun h ↦ by rcases h with h | h <;> cases h⟩
        · exact ⟨fun hj ↦ Or.inl (by rw [huniq j (hp.dvd_lcm.mpr (Or.inr hj))]),
            fun h ↦ by rcases h with h | h <;> cases h; exact h2⟩
    · push Not at hex
      exact ⟨Sum.inl (),
        fun j ↦ ⟨fun h ↦ absurd (hp.dvd_lcm.mpr (Or.inl h)) (hex j),
          fun h ↦ by rcases h with h | h <;> cases h⟩,
        fun j ↦ ⟨fun h ↦ absurd (hp.dvd_lcm.mpr (Or.inr h)) (hex j),
          fun h ↦ by rcases h with h | h <;> cases h⟩⟩
  choose f hf1 hf2 using hchoice
  refine ⟨f, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
  · have hpos1 : 0 < (tupleOfChoices S f).1 i := Finset.prod_pos fun p _ ↦ by
      simp only [choiceD1]; split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
    have hpos2 : 0 < dd'.1 i := by have := (hadm1 i).1; omega
    have hsq1 : Squarefree ((tupleOfChoices S f).1 i) := squarefree_prod_ite_prime hS _
    rw [← Nat.prod_primeFactors_of_squarefree hsq1,
      ← Nat.prod_primeFactors_of_squarefree (hadm1 i).2.2.1]
    congr 1; ext q
    simp only [Nat.mem_primeFactors, ne_eq, hpos1.ne', hpos2.ne', not_false_eq_true, and_true]
    refine ⟨fun ⟨hq, hqd⟩ ↦ ?_, fun ⟨hq, hqd⟩ ↦ ?_⟩
    · obtain ⟨hqS, hc⟩ := (prime_dvd_prod_ite_prime_iff hS _ hq).mp hqd
      exact ⟨hq, (hf1 ⟨q, hqS⟩ i).mpr hc⟩
    · have hqS : q ∈ S := (hsupp i).1 (Nat.mem_primeFactors.mpr ⟨hq, hqd, hpos2.ne'⟩)
      exact ⟨hq, (prime_dvd_prod_ite_prime_iff hS _ hq).mpr ⟨hqS, (hf1 ⟨q, hqS⟩ i).mp hqd⟩⟩
  · have hpos1 : 0 < (tupleOfChoices S f).2 i := Finset.prod_pos fun p _ ↦ by
      simp only [choiceD2]; split_ifs; exacts [(hS p.1 p.2).pos, Nat.one_pos]
    have hpos2 : 0 < dd'.2 i := by have := (hadm1 i).2.1; omega
    have hsq2 : Squarefree ((tupleOfChoices S f).2 i) := squarefree_prod_ite_prime hS _
    rw [← Nat.prod_primeFactors_of_squarefree hsq2,
      ← Nat.prod_primeFactors_of_squarefree (hadm1 i).2.2.2.1]
    congr 1; ext q
    simp only [Nat.mem_primeFactors, ne_eq, hpos1.ne', hpos2.ne', not_false_eq_true, and_true]
    refine ⟨fun ⟨hq, hqd⟩ ↦ ?_, fun ⟨hq, hqd⟩ ↦ ?_⟩
    · obtain ⟨hqS, hc⟩ := (prime_dvd_prod_ite_prime_iff hS _ hq).mp hqd
      exact ⟨hq, (hf2 ⟨q, hqS⟩ i).mpr hc⟩
    · have hqS : q ∈ S := (hsupp i).2 (Nat.mem_primeFactors.mpr ⟨hq, hqd, hpos2.ne'⟩)
      exact ⟨hq, (prime_dvd_prod_ite_prime_iff hS _ hq).mpr ⟨hqS, (hf2 ⟨q, hqS⟩ i).mp hqd⟩⟩

private noncomputable def primeSupportFinset {K : ℕ} (dStar : ℕ) (w_cut : ℝ)
    (T : Finset ((Fin K → ℕ) × (Fin K → ℕ))) : Finset ℕ :=
  dStar.primeFactors ∪ T.biUnion fun dd' ↦ (Finset.univ : Finset (Fin K)).biUnion fun i ↦
    ((dd'.1 i).primeFactors ∪ (dd'.2 i).primeFactors).filter (fun p ↦ w_cut < (p : ℝ))

private lemma primeSupportFinset_spec {K P_w dStar : ℕ} {w_cut : ℝ}
    (hPw : ∀ p, p.Prime → (p ∣ P_w ↔ (p : ℝ) ≤ w_cut)) (hdP : Nat.Coprime dStar P_w)
    (T : Finset ((Fin K → ℕ) × (Fin K → ℕ))) :
    ∀ p ∈ primeSupportFinset dStar w_cut T, p.Prime ∧ w_cut < (p : ℝ) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hpd | hpT
  · have hpprime := (Nat.mem_primeFactors.mp hpd).1
    refine ⟨hpprime, ?_⟩
    by_contra hle; push Not at hle
    exact hpprime.not_dvd_one
      (Nat.dvd_gcd (Nat.mem_primeFactors.mp hpd).2.1 ((hPw p hpprime).mpr hle) |>.trans
        (by rw [hdP]))
  · rcases Finset.mem_biUnion.mp hpT with ⟨dd', -, hpT'⟩
    rcases Finset.mem_biUnion.mp hpT' with ⟨i, -, hpfi⟩
    rcases Finset.mem_filter.mp hpfi with ⟨hpmem, hpw⟩
    rcases Finset.mem_union.mp hpmem with h1 | h2
    · exact ⟨(Nat.mem_primeFactors.mp h1).1, hpw⟩
    · exact ⟨(Nat.mem_primeFactors.mp h2).1, hpw⟩

private lemma admissible_primeFactors_subset {K P_w kStar dStar : ℕ} {w_cut : ℝ}
    (hPw : ∀ p, p.Prime → (p ∣ P_w ↔ (p : ℝ) ≤ w_cut))
    {T : Finset ((Fin K → ℕ) × (Fin K → ℕ))} {dd' : (Fin K → ℕ) × (Fin K → ℕ)}
    (hdd'T : dd' ∈ T) (hadm : IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2) (i : Fin K) :
    (dd'.1 i).primeFactors ⊆ primeSupportFinset dStar w_cut T ∧
      (dd'.2 i).primeFactors ⊆ primeSupportFinset dStar w_cut T := by
  rcases (isAdmissibleTuple_def K P_w kStar dStar dd'.1 dd'.2).mp hadm with ⟨hadm1, -, -⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpw : w_cut < (p : ℝ) := by
      by_contra hle; push Not at hle
      exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one
        (Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1
          ((hPw p (Nat.mem_primeFactors.mp hp).1).mpr hle) |>.trans (by rw [(hadm1 i).2.2.2.2.1]))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨dd', hdd'T,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hpw⟩⟩⟩)
  · have hpw : w_cut < (p : ℝ) := by
      by_contra hle; push Not at hle
      exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one
        (Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1
          ((hPw p (Nat.mem_primeFactors.mp hp).1).mpr hle) |>.trans (by rw [(hadm1 i).2.2.2.2.2]))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨dd', hdd'T,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp, hpw⟩⟩⟩)

/-- Summability of the norms of `admissibleSummand`, with a uniform upper bound depending only on
a positive lower bound `sMin` on the real parts of `w` and `w'`. -/
theorem summable_norm_admissibleSummand {K P_w kStar dStar : ℕ} {w_cut : ℝ}
    (hPw : ∀ p, p.Prime → (p ∣ P_w ↔ (p : ℝ) ≤ w_cut))
    (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar) (hdP : Nat.Coprime dStar P_w)
    {w w' : Fin K → ℂ} {sMin : ℝ} (hs : 0 < sMin)
    (hw : ∀ i, sMin ≤ (w i).re) (hw' : ∀ i, sMin ≤ (w' i).re) :
    Summable (fun dd' ↦ ‖admissibleSummand K P_w kStar dStar w w' dd'‖) := by
  classical
  have hsum_prime : Summable (fun p : ℕ ↦ 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin))) := by
    have h1 : Summable (fun p : ℕ ↦ ((p : ℝ) ^ (1 + sMin))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    exact (h1.mul_left (3 * (K : ℝ))).congr fun p ↦ by rw [Real.rpow_neg (Nat.cast_nonneg p)]
  let C : ℝ :=
    (∏ p ∈ dStar.primeFactors, ((1 + 3 * (K : ℝ)) / (p : ℝ))) *
      Real.exp (∑' p : ℕ, 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin)))
  refine summable_of_sum_le (c := C) (fun _ ↦ norm_nonneg _) fun T ↦ ?_
  let S := primeSupportFinset dStar w_cut T
  have hS := primeSupportFinset_spec hPw hdP T
  have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  have hdS : dStar.primeFactors ⊆ S := Finset.subset_union_left
  let U := (Finset.univ : Finset (S → LocalChoice K)).image (tupleOfChoices S)
  have hsub : T.filter (fun dd' ↦ IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2) ⊆ U := by
    intro dd' hdd'
    rcases Finset.mem_filter.mp hdd' with ⟨hdd'T, hadm⟩
    obtain ⟨f, rfl⟩ := exists_choices_of_admissible hadm hSp
      (admissible_primeFactors_subset hPw hdd'T hadm)
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
  have hsum_T : ∑ dd' ∈ T, ‖admissibleSummand K P_w kStar dStar w w' dd'‖ ≤
      ∑ dd' ∈ U, ‖admissibleSummand K P_w kStar dStar w w' dd'‖ := by
    have heq : ∑ dd' ∈ T, ‖admissibleSummand K P_w kStar dStar w w' dd'‖ =
        ∑ dd' ∈ T.filter (fun dd' ↦ IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2),
          ‖admissibleSummand K P_w kStar dStar w w' dd'‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun dd' _ ↦ ?_
      by_cases h : IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, admissibleSummand_def, ite_eq_right h, norm_zero]
    rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  refine hsum_T.trans ?_
  rw [Finset.sum_image fun f _ g _ h ↦ tupleOfChoices_injective hSp h]
  have hrew : ∑ x : S → LocalChoice K,
      ‖admissibleSummand K P_w kStar dStar w w' (tupleOfChoices S x)‖ =
      ∑ x : S → LocalChoice K, ∏ p : S, ‖localChoiceWeight kStar dStar p.1 w w' (x p)‖ :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [admissibleSummand_tupleOfChoices hPw hd1 hdsq hS hdS w w' x, norm_prod]
  rw [hrew, ← Fintype.prod_sum (fun (p : S) (c : LocalChoice K) ↦
    ‖localChoiceWeight kStar dStar p.1 w w' c‖)]
  have hsum_norm_le : ∀ p : S, ∑ c : LocalChoice K, ‖localChoiceWeight kStar dStar p.1 w w' c‖ ≤
      if p.1 ∣ dStar then (1 + 3 * (K : ℝ)) / (p.1 : ℝ)
      else 1 + 3 * (K : ℝ) * (p.1 : ℝ) ^ (-(1 + sMin)) := by
    intro p; have hp := hSp p.1 p.2; rw [sum_localChoice_split]
    have hbd (t : ℝ) (ht : ∀ i, t ≤ (w i).re ∧ t ≤ (w' i).re) :
        ∀ i, ‖(p.1 : ℂ) ^ (-(1 + w i))‖ ≤ (p.1 : ℝ) ^ (-(1 + t)) ∧
          ‖(p.1 : ℂ) ^ (-(1 + w' i))‖ ≤ (p.1 : ℝ) ^ (-(1 + t)) ∧
          ‖(p.1 : ℂ) ^ (-(1 + w i + w' i))‖ ≤ (p.1 : ℝ) ^ (-(1 + t)) := fun i ↦
      ⟨norm_nat_cpow_neg_le hp.one_lt.le
        (by simp only [Complex.add_re, Complex.one_re]; linarith [(ht i).1]),
       norm_nat_cpow_neg_le hp.one_lt.le
        (by simp only [Complex.add_re, Complex.one_re]; linarith [(ht i).2]),
       norm_nat_cpow_neg_le hp.one_lt.le
        (by simp only [Complex.add_re, Complex.one_re]; linarith [(ht i).1, (ht i).2, hs, hw i])⟩
    by_cases hpd : p.1 ∣ dStar
    · rw [ite_eq_left hpd]
      have hb := hbd 0 fun i ↦ ⟨by linarith [hw i], by linarith [hw' i]⟩
      simp only [add_zero, Real.rpow_neg_one] at hb
      simp only [localChoiceWeight, ite_eq_right (not_not.mpr hpd), norm_inv, Complex.norm_natCast]
      calc (p.1 : ℝ)⁻¹ +
            (∑ i : Fin K, ‖if p.1 ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) then
              -(p.1 : ℂ) ^ (-(1 + w i)) else 0‖) +
            (∑ i : Fin K, ‖if p.1 ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) then
              -(p.1 : ℂ) ^ (-(1 + w' i)) else 0‖) +
            (∑ i : Fin K, ‖if p.1 ∣ Int.natAbs ((kStar : ℤ) - ((i : ℕ) + 1 : ℤ)) then
              (p.1 : ℂ) ^ (-(1 + w i + w' i)) else 0‖)
          ≤ (p.1 : ℝ)⁻¹ + (∑ _i : Fin K, (p.1 : ℝ)⁻¹) + (∑ _i : Fin K, (p.1 : ℝ)⁻¹) +
              (∑ _i : Fin K, (p.1 : ℝ)⁻¹) := by
            gcongr with i _ i _ i _
            · split_ifs; · simpa only [norm_neg] using (hb i).1
              · simp
            · split_ifs; · simpa only [norm_neg] using (hb i).2.1
              · simp
            · split_ifs; · exact (hb i).2.2
              · simp
        _ = (1 + 3 * (K : ℝ)) / (p.1 : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    · rw [ite_eq_right hpd]
      have hb := hbd sMin fun i ↦ ⟨hw i, hw' i⟩
      simp only [localChoiceWeight, ite_eq_left hpd, norm_one, norm_neg]
      calc 1 + ∑ i : Fin K, ‖(p.1 : ℂ) ^ (-(1 + w i))‖ +
            ∑ i : Fin K, ‖(p.1 : ℂ) ^ (-(1 + w' i))‖ +
            ∑ i : Fin K, ‖(p.1 : ℂ) ^ (-(1 + w i + w' i))‖
          ≤ 1 + ∑ _i : Fin K, (p.1 : ℝ) ^ (-(1 + sMin)) +
            ∑ _i : Fin K, (p.1 : ℝ) ^ (-(1 + sMin)) +
            ∑ _i : Fin K, (p.1 : ℝ) ^ (-(1 + sMin)) := by
            gcongr with i _ i _ i _
            · exact (hb i).1
            · exact (hb i).2.1
            · exact (hb i).2.2
        _ = 1 + 3 * (K : ℝ) * (p.1 : ℝ) ^ (-(1 + sMin)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hfilt_eq : S.filter (fun p ↦ p ∣ dStar) = dStar.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, show dStar ≠ 0 by omega,
      not_false_eq_true, and_true]
    exact ⟨fun ⟨hpS, hpd⟩ ↦ ⟨hSp p hpS, hpd⟩,
      fun ⟨hpp, hpd⟩ ↦ ⟨hdS (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩), hpd⟩⟩
  have hnonneg_d : 0 ≤ ∏ p ∈ dStar.primeFactors, ((1 + 3 * (K : ℝ)) / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  calc ∏ p : S, ∑ c : LocalChoice K, ‖localChoiceWeight kStar dStar p.1 w w' c‖
      ≤ ∏ p ∈ S, (if p ∣ dStar then (1 + 3 * (K : ℝ)) / (p : ℝ)
          else 1 + 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin))) :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          fun p _ ↦ hsum_norm_le p).trans_eq (Finset.prod_coe_sort S fun p ↦
            if p ∣ dStar then (1 + 3 * (K : ℝ)) / (p : ℝ)
            else 1 + 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin)))
    _ = (∏ p ∈ dStar.primeFactors, ((1 + 3 * (K : ℝ)) / (p : ℝ))) *
          ∏ p ∈ S.filter (fun p ↦ ¬ p ∣ dStar), (1 + 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin))) := by
        rw [Finset.prod_ite, hfilt_eq]
    _ ≤ (∏ p ∈ dStar.primeFactors, ((1 + 3 * (K : ℝ)) / (p : ℝ))) *
          Real.exp (∑ p ∈ S.filter (fun p ↦ ¬ p ∣ dStar), 3 * (K : ℝ) * (p : ℝ) ^ (-(1 + sMin))) :=
        mul_le_mul_of_nonneg_left
          (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity) hnonneg_d
    _ ≤ C := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hsum_prime.sum_le_tsum _ fun _ _ ↦ by positivity)) hnonneg_d

/-- Summability of `admissibleSummand` whenever every `w i` and `w' i` has strictly positive real
part. -/
theorem summable_admissibleSummand {K P_w kStar dStar : ℕ} {w_cut : ℝ}
    (hPw : ∀ p, p.Prime → (p ∣ P_w ↔ (p : ℝ) ≤ w_cut))
    (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar) (hdP : Nat.Coprime dStar P_w)
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    Summable (admissibleSummand K P_w kStar dStar w w') := by
  by_cases hK : K = 0
  · subst hK
    exact (summable_norm_admissibleSummand hPw hd1 hdsq hdP one_pos
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).of_norm
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hK⟩, Finset.mem_univ _⟩
    let sMin : ℝ := (Finset.univ : Finset (Fin K)).inf' hne (fun i ↦ min (w i).re (w' i).re)
    have hs : 0 < sMin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ lt_min (hw i).1 (hw i).2
    exact (summable_norm_admissibleSummand hPw hd1 hdsq hdP hs
      (fun i ↦ (Finset.inf'_le (f := fun i ↦ min (w i).re (w' i).re) (Finset.mem_univ i)).trans
        (min_le_left _ _))
      (fun i ↦ (Finset.inf'_le (f := fun i ↦ min (w i).re (w' i).re) (Finset.mem_univ i)).trans
        (min_le_right _ _))).of_norm

/-- Multivariate Euler product identity for the infinite admissible `*`-sum:
`∑' dd', admissibleSummand K P_w kStar dStar w w' dd' =
  ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, eulerLocalFactor K kStar dStar p.1 w w'`. -/
theorem tsum_admissibleSummand_eq_tprod_eulerLocalFactor {K P_w kStar dStar : ℕ} {w_cut : ℝ}
    (hKw : (K : ℝ) < w_cut)
    (hPw : ∀ p, p.Prime → (p ∣ P_w ↔ (p : ℝ) ≤ w_cut))
    (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar) (hdP : Nat.Coprime dStar P_w)
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    ∑' dd', admissibleSummand K P_w kStar dStar w w' dd' =
      ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)},
        eulerLocalFactor K kStar dStar p.1 w w' := by
  classical
  have hsum := summable_admissibleSummand (kStar := kStar) hPw hd1 hdsq hdP hw
  have hhasProd :
      HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          eulerLocalFactor K kStar dStar p.1 w w')
        (∑' dd', admissibleSummand K P_w kStar dStar w w' dd') := by
    rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
    let S₀ := primeSupportFinset dStar w_cut T₀
    have hS₀ := primeSupportFinset_spec hPw hdP T₀
    let s₀ : Finset {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} :=
      S₀.attach.map ⟨fun p ↦ ⟨p.1, hS₀ p.1 p.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)⟩
    refine ⟨s₀, fun s hs ↦ ?_⟩
    let S : Finset ℕ := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ) := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨⟨q, hq⟩, -, rfl⟩; exact hq
    have hS₀_sub : S₀ ⊆ S := fun p hp ↦
      Finset.mem_map.mpr ⟨⟨p, hS₀ p hp⟩,
        hs (Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
    have hdS : dStar.primeFactors ⊆ S := Finset.subset_union_left.trans hS₀_sub
    have hprod_eq : ∏ p ∈ s, eulerLocalFactor K kStar dStar p.1 w w' =
        ∏ p ∈ S, eulerLocalFactor K kStar dStar p w w' := by rw [Finset.prod_map]; rfl
    let U := (Finset.univ : Finset (S → LocalChoice K)).image (tupleOfChoices S)
    have hfin : ∑ dd' ∈ U, admissibleSummand K P_w kStar dStar w w' dd' =
        ∏ p ∈ S, eulerLocalFactor K kStar dStar p w w' := by
      rw [Finset.sum_image fun f _ g _ h ↦ tupleOfChoices_injective (fun p hp ↦ (hS p hp).1) h]
      simp_rw [admissibleSummand_tupleOfChoices hPw hd1 hdsq hS hdS w w']
      rw [← Fintype.prod_sum (fun (p : S) (c : LocalChoice K) ↦
        localChoiceWeight kStar dStar p.1 w w' c), ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun p _ ↦
        sum_localChoiceWeight_eq_eulerLocalFactor (hS p.1 p.2).1
          (by exact_mod_cast hKw.trans (hS p.1 p.2).2) w w'
    rw [hprod_eq, ← hfin]
    have hU_eq : ∑ dd' ∈ U, admissibleSummand K P_w kStar dStar w w' dd' =
        ∑ dd' ∈ U ∪ T₀, admissibleSummand K P_w kStar dStar w w' dd' := by
      refine Finset.sum_subset Finset.subset_union_left fun dd' hdd' hnotU ↦ ?_
      have hdd'T₀ : dd' ∈ T₀ := (Finset.mem_union.mp hdd').resolve_left hnotU
      by_cases hadm : IsAdmissibleTuple K P_w kStar dStar dd'.1 dd'.2
      · exfalso
        obtain ⟨f, rfl⟩ := exists_choices_of_admissible hadm (fun p hp ↦ (hS p hp).1) fun i ↦
          ⟨(admissible_primeFactors_subset hPw hdd'T₀ hadm i).1.trans hS₀_sub,
           (admissible_primeFactors_subset hPw hdd'T₀ hadm i).2.trans hS₀_sub⟩
        exact hnotU (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)
      · rw [admissibleSummand_def, ite_eq_right hadm]
    rw [hU_eq]
    exact hT₀ (U ∪ T₀) Finset.subset_union_right
  exact hhasProd.tprod_eq.symm

end AdmissibleEulerProduct

/-! ### 3. Riemann Zeta Euler-Product Bridge -/

section ZetaBridge

private lemma one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_nat_cpow_neg hp.pos] at hnorm
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  linarith

private lemma zetaLocalMultiplier_ne_zero {p : ℕ} (hp : p.Prime) {K : ℕ} {w w' : Fin K → ℂ}
    (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    zetaLocalMultiplier p w w' ≠ 0 := by
  rw [zetaLocalMultiplier_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hre1 : 1 < (1 + w i).re := by simp only [Complex.add_re, Complex.one_re]; linarith [hw i]
  have hre2 : 1 < (1 + w' i).re := by simp only [Complex.add_re, Complex.one_re]; linarith [hw i]
  have hre3 : 1 < (1 + w i + w' i).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith [hw i]
  exact div_ne_zero (one_sub_prime_cpow_ne_zero hp hre3)
    (mul_ne_zero (one_sub_prime_cpow_ne_zero hp hre1) (one_sub_prime_cpow_ne_zero hp hre2))

private lemma hasProd_prime_gt_zeta_inv {s : ℂ} (hs : 1 < s.re) (w_cut : ℝ) (hw0 : 0 ≤ w_cut) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ (1 - (p.1 : ℂ) ^ (-s))⁻¹)
      ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) *
        riemannZeta s) := by
  classical
  have hz := riemannZeta_eulerProduct_hasProd hs
  let P_le : Finset Nat.Primes :=
    ((Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime).attach.map
      ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)⟩
  have hmem_P_le (p : Nat.Primes) : p ∈ P_le ↔ (p.1 : ℝ) ≤ w_cut := by
    simp only [P_le, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_Icc]
    refine ⟨fun ⟨q, ⟨⟨_, hqfl⟩, _⟩, hqp⟩ ↦ ?_, fun hpw ↦
      ⟨p.1, ⟨⟨p.2.one_lt.le, Nat.le_floor hpw⟩, p.2⟩, rfl⟩⟩
    have : q = p.1 := congrArg Subtype.val hqp; subst this; exact (Nat.le_floor_iff hw0).mp hqfl
  let f : Nat.Primes → ℂ := fun p ↦ (1 - (p.1 : ℂ) ^ (-s))⁻¹
  let g : Nat.Primes → ℂ := fun p ↦ if p ∈ P_le then 1 else f p
  have hprod_le : ∏ p ∈ P_le, f p =
      (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-s)))⁻¹ := by
    rw [Finset.prod_map, ← Finset.prod_inv_distrib]
    exact Finset.prod_attach ((Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime)
      (fun p ↦ (1 - (p : ℂ) ^ (-s))⁻¹)
  have hne_le : (∏ p ∈ P_le, f p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ inv_ne_zero (one_sub_prime_cpow_ne_zero p.2 hs)
  have hg_hasProd :
      HasProd g ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) *
        riemannZeta s) := by
    rw [HasProd, SummationFilter.unconditional,
      ← inv_inv (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))), ← hprod_le]
    refine (hz.const_mul _).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop P_le] with t ht
    rw [← Finset.prod_sdiff ht]
    have hts : ∏ p ∈ t, g p = ∏ p ∈ t \ P_le, f p := by
      rw [← Finset.prod_sdiff ht]
      have h1 : ∏ p ∈ P_le, g p = 1 := Finset.prod_eq_one fun p hp ↦ by simp [g, hp]
      have h2 : ∏ p ∈ t \ P_le, g p = ∏ p ∈ t \ P_le, f p :=
        Finset.prod_congr rfl fun p hp ↦ by simp [g, (Finset.mem_sdiff.mp hp).2]
      rw [h1, h2, mul_one]
    rw [hts, mul_comm (∏ p ∈ t \ P_le, f p), inv_mul_cancel_left₀ hne_le]
  have hsub : HasProd (g ∘ Subtype.val : {p : Nat.Primes // p ∉ P_le} → ℂ)
      ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) *
        riemannZeta s) :=
    (hasProd_subtype_iff_of_mulSupport_subset (s := {p : Nat.Primes | p ∉ P_le})
      fun p hp hmem ↦ hp (by simp [g, hmem])).mpr hg_hasProd
  let e : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ≃ {p : Nat.Primes // p ∉ P_le} :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, mt (hmem_P_le ⟨p.1, p.2.1⟩).mp (not_le.mpr p.2.2)⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, not_le.mp (mt (hmem_P_le p.1).mpr p.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ((e.hasProd_iff).mpr hsub).congr_fun fun p ↦ ?_
  change (1 - (p.1 : ℂ) ^ (-s))⁻¹ = if (e p).1 ∈ P_le then 1 else f (e p).1
  rw [ite_eq_right (e p).2]; rfl

private lemma hasProd_zetaLocalMultiplier_inv {K : ℕ} {w_cut : ℝ} (hw0 : 0 ≤ w_cut)
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ (zetaLocalMultiplier p.1 w w')⁻¹)
      ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, zetaLocalMultiplier p w w') *
        ∏ i : Fin K, riemannZeta (1 + w i + w' i) /
          (riemannZeta (1 + w i) * riemannZeta (1 + w' i))) := by
  have hcoord (i : Fin K) :
      HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          ((1 - (p.1 : ℂ) ^ (-(1 + w i + w' i))) /
            ((1 - (p.1 : ℂ) ^ (-(1 + w i))) * (1 - (p.1 : ℂ) ^ (-(1 + w' i)))))⁻¹)
        ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime,
            ((1 - (p : ℂ) ^ (-(1 + w i + w' i))) /
              ((1 - (p : ℂ) ^ (-(1 + w i))) * (1 - (p : ℂ) ^ (-(1 + w' i)))))) *
          (riemannZeta (1 + w i + w' i) / (riemannZeta (1 + w i) * riemannZeta (1 + w' i)))) := by
    have hre1 : 1 < (1 + w i).re := by simp only [Complex.add_re, Complex.one_re]; linarith [hw i]
    have hre2 : 1 < (1 + w' i).re := by simp only [Complex.add_re, Complex.one_re]; linarith [hw i]
    have hre3 : 1 < (1 + w i + w' i).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith [hw i]
    have hne1 : (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-(1 + w i)))) *
        riemannZeta (1 + w i) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦
        one_sub_prime_cpow_ne_zero (Finset.mem_filter.mp hp).2 hre1)
        (riemannZeta_ne_zero_of_one_lt_re hre1)
    have hne2 : (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-(1 + w' i)))) *
        riemannZeta (1 + w' i) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦
        one_sub_prime_cpow_ne_zero (Finset.mem_filter.mp hp).2 hre2)
        (riemannZeta_ne_zero_of_one_lt_re hre2)
    have hprod := ((hasProd_prime_gt_zeta_inv hre3 w_cut hw0).mul
      ((hasProd_prime_gt_zeta_inv hre1 w_cut hw0).inv₀ hne1)).mul
      ((hasProd_prime_gt_zeta_inv hre2 w_cut hw0).inv₀ hne2)
    have hlim :
        ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-(1 + w i + w' i)))) *
          riemannZeta (1 + w i + w' i)) *
        ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-(1 + w i)))) *
          riemannZeta (1 + w i))⁻¹ *
        ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-(1 + w' i)))) *
          riemannZeta (1 + w' i))⁻¹ =
        (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime,
          ((1 - (p : ℂ) ^ (-(1 + w i + w' i))) /
            ((1 - (p : ℂ) ^ (-(1 + w i))) * (1 - (p : ℂ) ^ (-(1 + w' i)))))) *
        (riemannZeta (1 + w i + w' i) / (riemannZeta (1 + w i) * riemannZeta (1 + w' i))) := by
      simp only [Finset.prod_mul_distrib, mul_inv, div_eq_mul_inv, Finset.prod_inv_distrib]; ring
    rw [hlim] at hprod
    exact hprod.congr_fun fun p ↦ by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hfin : ∀ (s : Finset (Fin K)),
      HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          ∏ i ∈ s, ((1 - (p.1 : ℂ) ^ (-(1 + w i + w' i))) /
            ((1 - (p.1 : ℂ) ^ (-(1 + w i))) * (1 - (p.1 : ℂ) ^ (-(1 + w' i)))))⁻¹)
        (∏ i ∈ s,
          ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime,
              ((1 - (p : ℂ) ^ (-(1 + w i + w' i))) /
                ((1 - (p : ℂ) ^ (-(1 + w i))) * (1 - (p : ℂ) ^ (-(1 + w' i)))))) *
            (riemannZeta (1 + w i + w' i) /
              (riemannZeta (1 + w i) * riemannZeta (1 + w' i))))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [hasProd_one]
    | insert a t ha ih => simpa only [Finset.prod_insert ha] using (hcoord a).mul ih
  have hall := hfin Finset.univ
  have hrhs_eq :
      (∏ i : Fin K,
        ((∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime,
            ((1 - (p : ℂ) ^ (-(1 + w i + w' i))) /
              ((1 - (p : ℂ) ^ (-(1 + w i))) * (1 - (p : ℂ) ^ (-(1 + w' i)))))) *
          (riemannZeta (1 + w i + w' i) /
            (riemannZeta (1 + w i) * riemannZeta (1 + w' i))))) =
      (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, zetaLocalMultiplier p w w') *
        ∏ i : Fin K, riemannZeta (1 + w i + w' i) /
          (riemannZeta (1 + w i) * riemannZeta (1 + w' i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_comm]; rfl
  rw [hrhs_eq] at hall
  exact hall.congr_fun fun p ↦ by rw [zetaLocalMultiplier_def, Finset.prod_inv_distrib]

/-- Zeta Euler-product identity for the tail product of `(zetaLocalMultiplier p w w')⁻¹` over
primes `p > w_cut`. -/
theorem tprod_zetaLocalMultiplier_inv_eq {K : ℕ} {w_cut : ℝ} (hw0 : 0 ≤ w_cut)
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, (zetaLocalMultiplier p.1 w w')⁻¹ =
      (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, zetaLocalMultiplier p w w') *
        ∏ i : Fin K, riemannZeta (1 + w i + w' i) /
          (riemannZeta (1 + w i) * riemannZeta (1 + w' i)) :=
  (hasProd_zetaLocalMultiplier_inv hw0 hw).tprod_eq

/-- Exact Euler product factorization relating `∏_{p > w} E_p` to the Riemann zeta ratio, the
finite small-prime multiplier `∏_{p ≤ w} Z_p`, and the normalized tail product `∏_{p > w} Ẽ_p`. -/
theorem tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor
    {K kStar dStar : ℕ} {w_cut : ℝ} (hw0 : 0 ≤ w_cut)
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re)
    (hnorm_mult : Multipliable (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
      normEulerLocalFactor K kStar dStar p.1 w w')) :
    (∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, eulerLocalFactor K kStar dStar p.1 w w') =
      (∏ i : Fin K, riemannZeta (1 + w i + w' i) /
          (riemannZeta (1 + w i) * riemannZeta (1 + w' i))) *
        (∏ p ∈ (Finset.Icc 1 ⌊w_cut⌋₊).filter Nat.Prime, zetaLocalMultiplier p w w') *
        (∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)},
          normEulerLocalFactor K kStar dStar p.1 w w') := by
  have hprod := (hasProd_zetaLocalMultiplier_inv hw0 hw).multipliable.tprod_mul hnorm_mult
  have hcongr :
      (∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, eulerLocalFactor K kStar dStar p.1 w w') =
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)},
          (zetaLocalMultiplier p.1 w w')⁻¹ * normEulerLocalFactor K kStar dStar p.1 w w' :=
    tprod_congr fun p ↦ by
      rw [normEulerLocalFactor_def, mul_comm (eulerLocalFactor ..),
        inv_mul_cancel_left₀ (zetaLocalMultiplier_ne_zero p.2.1 hw)]
  rw [hcongr, hprod, tprod_zetaLocalMultiplier_inv_eq hw0 hw]; ring

end ZetaBridge

end Papers.arxiv_2604_15042
