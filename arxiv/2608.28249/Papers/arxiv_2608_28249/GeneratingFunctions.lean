module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2608_28249.Defs

import PaperLib.Combinatorics.Analytic.Hayman
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Generating Functions, Cauchy Integrals, and Small-Scale Combinatorial Bounds

Formal power-series and analytic generating identities for the $\ell^q$ sphere and ball lattice
point counts $|n^{1/q} S^q|$ and $|n^{1/q} B^q|$, Cauchy contour and polar integral
representations, a counterexample to the literal $\sqrt{k} S$ display typo in `main.tex:213`,
and elementary small-scale combinatorial bounds comparing $|n^{1/q} S^q|$ and $|n^{1/q} B^q|$
against $2^n \binom{d}{n}$ and Delannoy numbers $D(d, n)$.

## Main declarations

* Generating series & analytic identities:
  `Papers.arxiv_2608_28249.cast_lqSphereCount_one`,
  `Papers.arxiv_2608_28249.coeff_pow_hqSeries`,
  `Papers.arxiv_2608_28249.coeff_pow_hqSeries_mul_mk_one`,
  `Papers.arxiv_2608_28249.hasSum_lqSphereCount_mul_pow`,
  `Papers.arxiv_2608_28249.hasSum_lqBallCount_mul_pow`.
* Erratum counterexample:
  `Papers.arxiv_2608_28249.sum_l2SphereCount_ne_lqBallCount_counterexample`.
* Cauchy & polar integral representations:
  `Papers.arxiv_2608_28249.lqSphereCount_eq_polarIntegral`,
  `Papers.arxiv_2608_28249.lqBallCount_eq_polarIntegral`,
  `Papers.arxiv_2608_28249.lqSphereCount_eq_circleIntegral`,
  `Papers.arxiv_2608_28249.lqBallCount_eq_circleIntegral`.
* Small-scale combinatorial bounds & Delannoy reduction:
  `Papers.arxiv_2608_28249.two_pow_mul_choose_le_lqSphereCount`,
  `Papers.arxiv_2608_28249.two_pow_mul_choose_le_lqBallCount`,
  `Papers.arxiv_2608_28249.lqBallLattice_subset_l1`,
  `Papers.arxiv_2608_28249.lqBallCount_le_lqBallCount_one`,
  `Papers.arxiv_2608_28249.lqBallCount_one_eq_delannoyNumber`,
  `Papers.arxiv_2608_28249.lqBallCount_le_delannoyNumber`,
  `Papers.arxiv_2608_28249.delannoyNumber_le_two_mul_add_one_pow`,
  `Papers.arxiv_2608_28249.lqBallCount_le_two_mul_add_one_pow`,
  `Papers.arxiv_2608_28249.delannoyNumber_le_three_pow_mul_pow`,
  `Papers.arxiv_2608_28249.lqBallCount_le_three_pow_mul_pow`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`):
* Section 2 (lines 207–214): `cast_lqSphereCount_one`, `coeff_pow_hqSeries`,
  `coeff_pow_hqSeries_mul_mk_one`, `hasSum_lqSphereCount_mul_pow`,
  `hasSum_lqBallCount_mul_pow`.
* Section 2 (`\label{eq:Cauchyball}`, lines 215–221): `lqSphereCount_eq_circleIntegral`,
  `lqBallCount_eq_circleIntegral`, `lqSphereCount_eq_polarIntegral`,
  `lqBallCount_eq_polarIntegral`.
* Section 3 (lines 393–401): `two_pow_mul_choose_le_lqSphereCount`,
  `two_pow_mul_choose_le_lqBallCount`, `lqBallLattice_subset_l1`,
  `lqBallCount_le_lqBallCount_one`, `lqBallCount_one_eq_delannoyNumber`,
  `lqBallCount_le_delannoyNumber`, `delannoyNumber_le_two_mul_add_one_pow`,
  `lqBallCount_le_two_mul_add_one_pow`, `delannoyNumber_le_three_pow_mul_pow`,
  `lqBallCount_le_three_pow_mul_pow`.

## Formalization Notes

In `main.tex:213`, the intermediate display sum writes
`∑_{k=0}^n |\sqrt{k} S|` instead of `∑_{k=0}^n |k^{1/q} S^q|` (using both the `q = 2`
radius `\sqrt{k}` and dropping the exponent `q` on `S`). Theorem
`sum_l2SphereCount_ne_lqBallCount_counterexample` refutes the literal `q = 2` sum at
`d = 1`, `q = 3`, `n = 4` (`5 ≠ 3`); the repaired identities are
`lqBallCount_eq_sum_lqSphereCount` (in `Defs.lean`) and `hasSum_lqBallCount_mul_pow`.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators PowerSeries

namespace Papers.arxiv_2608_28249

/-! ### 1. Formal and Analytic Generating Series Identities -/

section GeneratingIdentities

private lemma lqSphereCount_zero_dim (q n : ℕ) (hq1 : 1 ≤ q) :
    lqSphereCount 0 q n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [lqSphereCount_zero hq1]
  · simp only [hn0, ↓reduceIte]
    rw [lqSphereCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_lqSphereLattice_iff hq1] at hz
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact hn0 hz.symm

/-- For `1 ≤ q`, the one-dimensional sphere count `(lqSphereCount 1 q n : ℝ)` equals
`hqCoeff q n`. -/
theorem cast_lqSphereCount_one {q n : ℕ} (hq1 : 1 ≤ q) :
    (lqSphereCount 1 q n : ℝ) = hqCoeff q n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [lqSphereCount_zero hq1, hqCoeff_zero, Nat.cast_one]
  · by_cases hpow : ∃ k : ℕ, k ^ q = n
    · obtain ⟨k, rfl⟩ := hpow
      have hk0 : k ≠ 0 := fun h ↦ by
        simp [h, Nat.zero_pow (by omega : 0 < q)] at hn0
      let z₁ : Fin 1 → ℤ := fun _ ↦ (k : ℤ)
      let z₂ : Fin 1 → ℤ := fun _ ↦ -(k : ℤ)
      have hzne : z₁ ≠ z₂ := by
        intro h
        have h0 : z₁ 0 = z₂ 0 := congrFun h 0
        dsimp [z₁, z₂] at h0
        omega
      have heq : lqSphereLattice 1 q (k ^ q) = {z₁, z₂} := by
        ext z
        rw [mem_lqSphereLattice_iff hq1, Fin.sum_univ_one, Finset.mem_insert,
          Finset.mem_singleton]
        have hinj : (z 0).natAbs ^ q = k ^ q ↔ (z 0).natAbs = k :=
          (Nat.pow_left_injective (by omega : q ≠ 0)).eq_iff
        rw [hinj, Int.natAbs_eq_iff]
        constructor
        · rintro (hz0 | hz0)
          · left; ext i; rw [Fin.eq_zero i]; exact hz0
          · right; ext i; rw [Fin.eq_zero i]; exact hz0
        · rintro (rfl | rfl)
          · left; rfl
          · right; rfl
      rw [lqSphereCount_def, heq, Finset.card_pair hzne, hqCoeff_pow q k hq1]
      simp only [hk0, ↓reduceIte]
      norm_num
    · have h0 : lqSphereCount 1 q n = 0 := by
        rw [lqSphereCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_lqSphereLattice_iff hq1, Fin.sum_univ_one] at hz
        exact hpow ⟨(z 0).natAbs, hz⟩
      rw [h0, hqCoeff_eq_zero_of_not_pow hq1 hpow, Nat.cast_zero]

private lemma lqSphereCount_succ_eq_sum_antidiagonal (d q n : ℕ) (hq1 : 1 ≤ q) :
    lqSphereCount (d + 1) q n =
      ∑ p ∈ Finset.antidiagonal n, lqSphereCount d q p.1 * lqSphereCount 1 q p.2 := by
  let U : Finset ((Fin d → ℤ) × (Fin 1 → ℤ)) :=
    (Finset.antidiagonal n).biUnion fun p ↦ lqSphereLattice d q p.1 ×ˢ lqSphereLattice 1 q p.2
  have hU_card :
      U.card = ∑ p ∈ Finset.antidiagonal n, lqSphereCount d q p.1 * lqSphereCount 1 q p.2 := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.card_product, lqSphereCount_def, lqSphereCount_def]
    · intro p₁ _ p₂ _ hp
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      rw [Finset.mem_product, mem_lqSphereLattice_iff hq1,
        mem_lqSphereLattice_iff hq1, Fin.sum_univ_one] at h1 h2
      exact hp (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  rw [← hU_card, lqSphereCount_def]
  refine Finset.card_bij (fun z _ ↦ (fun i : Fin d ↦ z i.castSucc, fun _ ↦ z (Fin.last d)))
    ?_ ?_ ?_
  · intro z hz
    rw [mem_lqSphereLattice_iff hq1, Fin.sum_univ_castSucc] at hz
    refine Finset.mem_biUnion.mpr ⟨(∑ i : Fin d, (z i.castSucc).natAbs ^ q,
        (z (Fin.last d)).natAbs ^ q), Finset.mem_antidiagonal.mpr hz, ?_⟩
    exact Finset.mem_product.mpr ⟨(mem_lqSphereLattice_iff hq1).mpr rfl,
      (mem_lqSphereLattice_iff hq1).mpr (by rw [Fin.sum_univ_one])⟩
  · intro z₁ _ z₂ _ h
    ext k
    refine Fin.lastCases ?_ ?_ k
    · exact congrFun (Prod.ext_iff.mp h).2 0
    · intro i; exact congrFun (Prod.ext_iff.mp h).1 i
  · rintro ⟨u, v⟩ huv
    rcases Finset.mem_biUnion.mp huv with ⟨p, hp, huvp⟩
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_product, mem_lqSphereLattice_iff hq1,
      mem_lqSphereLattice_iff hq1, Fin.sum_univ_one] at huvp
    dsimp only at huvp
    refine ⟨Fin.snoc u (v 0), ?_, ?_⟩
    · rw [mem_lqSphereLattice_iff hq1, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · ext
      · simp
      · rename_i j; rw [Fin.eq_zero j]; simp

/-- Coefficient extraction for `hqSeries q ^ d`: for `1 ≤ q`, the `n`-th coefficient of
`(hqSeries q) ^ d` is `(lqSphereCount d q n : ℝ)`. -/
theorem coeff_pow_hqSeries {d q n : ℕ} (hq1 : 1 ≤ q) :
    PowerSeries.coeff n (hqSeries q ^ d) = (lqSphereCount d q n : ℝ) := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, lqSphereCount_zero_dim q n hq1]
    split_ifs <;> simp
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul, lqSphereCount_succ_eq_sum_antidiagonal d q n hq1,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih, coeff_hqSeries, ← cast_lqSphereCount_one hq1, Nat.cast_mul]

/-- Coefficient extraction for `hqSeries q ^ d * PowerSeries.mk 1`: for `1 ≤ q`, the `n`-th
coefficient of `(hqSeries q) ^ d / (1 - X)` is `(lqBallCount d q n : ℝ)`. -/
theorem coeff_pow_hqSeries_mul_mk_one {d q n : ℕ} (hq1 : 1 ≤ q) :
    PowerSeries.coeff n (hqSeries q ^ d * PowerSeries.mk 1) = (lqBallCount d q n : ℝ) := by
  rw [PowerSeries.coeff_mul, lqBallCount_eq_sum_lqSphereCount hq1, Nat.cast_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (hqSeries q ^ d) * PowerSeries.coeff b (PowerSeries.mk 1)) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_pow_hqSeries hq1, PowerSeries.coeff_mk, Pi.one_apply, mul_one]

private lemma evalAt_pow_hqSeries (d q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (hqSeries q ^ d).evalAt z = hq q z ^ d := by
  induction d with
  | zero => simp [PowerSeries.evalAt_one]
  | succ d ih =>
    rw [pow_succ, ((hqSeries_onOpenDisc q).pow d).evalAt_mul (hqSeries_onOpenDisc q) hz,
      ih, ← hq_def, pow_succ]

private lemma evalAt_mk_one_complex {z : ℂ} (hz : ‖z‖ < 1) :
    (PowerSeries.mk 1 : ℝ⟦X⟧).evalAt z = (1 - z)⁻¹ := by
  have h1 : HasSum (fun n : ℕ ↦ z ^ n) ((PowerSeries.mk 1 : ℝ⟦X⟧).evalAt z) := by
    refine (PowerSeries.onOpenDisc_mk_one (R := ℝ) |>.hasSum_evalAt (b := z) hz).congr_fun
      fun n ↦ ?_
    rw [PowerSeries.coeff_mk, Pi.one_apply, one_smul]
  exact h1.unique (hasSum_geometric_of_norm_lt_one hz)

/-- Sphere generating function identity on the open unit disc: for `1 ≤ q` and `‖z‖ < 1`,
`∑' n, |n^{1/q} S^q| z^n = h_q(z)^d`. -/
theorem hasSum_lqSphereCount_mul_pow {d q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (lqSphereCount d q n : ℂ) * z ^ n) (hq q z ^ d) := by
  have hs := ((hqSeries_onOpenDisc q).pow d).hasSum_evalAt (b := z) hz
  rw [evalAt_pow_hqSeries d q hz] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [coeff_pow_hqSeries hq1, Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_natCast]

/-- Ball generating function identity on the open unit disc: for `1 ≤ q` and `‖z‖ < 1`,
`∑' n, |n^{1/q} B^q| z^n = h_q(z)^d / (1 - z)`. -/
theorem hasSum_lqBallCount_mul_pow {d q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (lqBallCount d q n : ℂ) * z ^ n) (hq q z ^ d / (1 - z)) := by
  have hdisc := ((hqSeries_onOpenDisc q).pow d).mul PowerSeries.onOpenDisc_mk_one
  have hs := hdisc.hasSum_evalAt (b := z) hz
  rw [((hqSeries_onOpenDisc q).pow d).evalAt_mul PowerSeries.onOpenDisc_mk_one hz,
    evalAt_pow_hqSeries d q hz, evalAt_mk_one_complex hz, ← div_eq_mul_inv] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [coeff_pow_hqSeries_mul_mk_one hq1, Algebra.smul_def, Complex.coe_algebraMap,
    Complex.ofReal_natCast]

end GeneratingIdentities

/-! ### 2. Counterexample to the `main.tex:213` `\sqrt{k} S` Typo -/

section ErratumCounterexample

private lemma lqSphereCount_one_pow {q k : ℕ} (hq1 : 1 ≤ q) :
    lqSphereCount 1 q (k ^ q) = if k = 0 then 1 else 2 := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_lqSphereCount_one hq1, hqCoeff_pow q k hq1]
  split_ifs <;> norm_num

private lemma lqSphereCount_one_of_not_pow {q n : ℕ} (hq1 : 1 ≤ q) (h : ¬∃ k : ℕ, k ^ q = n) :
    lqSphereCount 1 q n = 0 := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_lqSphereCount_one hq1, hqCoeff_eq_zero_of_not_pow hq1 h, Nat.cast_zero]

/-- Counterexample refuting the literal `\sum_{k=0}^n |\sqrt{k} S|` display typo in
`main.tex:213`: at `d = 1`, `q = 3`, `n = 4`, the `q = 2` sphere sum equals `5` whereas
`lqBallCount 1 3 4 = 3`. The repaired identity is `lqBallCount_eq_sum_lqSphereCount`. -/
theorem sum_l2SphereCount_ne_lqBallCount_counterexample :
    ∑ k ∈ Finset.range 5, lqSphereCount 1 2 k ≠ lqBallCount 1 3 4 := by
  have hzero : ∀ q n, 2 ≤ q → 1 < n → n < 2 ^ q → lqSphereCount 1 q n = 0 := by
    intro q n hq hn1 hn2
    refine lqSphereCount_one_of_not_pow (by omega) fun ⟨m, hm⟩ ↦ ?_
    rcases lt_or_ge m 2 with hm2 | hm2
    · interval_cases m <;> simp [Nat.zero_pow (by omega : 0 < q)] at hm <;> omega
    · have := Nat.pow_le_pow_left hm2 q
      omega
  have h2_1 : lqSphereCount 1 2 1 = 2 := by
    simpa using lqSphereCount_one_pow (q := 2) (k := 1) (by omega)
  have h2_4 : lqSphereCount 1 2 4 = 2 := by
    simpa using lqSphereCount_one_pow (q := 2) (k := 2) (by omega)
  have h3_1 : lqSphereCount 1 3 1 = 2 := by
    simpa using lqSphereCount_one_pow (q := 3) (k := 1) (by omega)
  rw [lqBallCount_eq_sum_lqSphereCount (by omega), show (5 : ℕ) = 4 + 1 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [lqSphereCount_zero (by omega), h2_1, hzero 2 2 (by omega) (by omega) (by norm_num),
    hzero 2 3 (by omega) (by omega) (by norm_num), h2_4,
    lqSphereCount_zero (by omega), h3_1, hzero 3 2 (by omega) (by omega) (by norm_num),
    hzero 3 3 (by omega) (by omega) (by norm_num), hzero 3 4 (by omega) (by omega) (by norm_num)]
  decide

end ErratumCounterexample

/-! ### 3. Cauchy Circle and Polar Integral Formulas -/

section CauchyIntegrals

private lemma norm_mul_cexp_I_mul_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    Complex.norm_exp_I_mul_ofReal, mul_one]
  exact hr1

/-- Polar Cauchy integral representation for `lqSphereCount d q n` on `(-π)..π`. -/
theorem lqSphereCount_eq_polarIntegral {d q n : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (lqSphereCount d q n : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi, hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
        Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  have h := PowerSeries.coeff_eq_polar_integral_complex ((hqSeries_onOpenDisc q).pow d) hr0 hr1 n
  rw [coeff_pow_hqSeries hq1, Complex.ofReal_natCast] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [evalAt_pow_hqSeries d q (norm_mul_cexp_I_mul_lt_one hr0 hr1 θ)]

/-- Polar Cauchy integral representation for `lqBallCount d q n` on `(-π)..π`. -/
theorem lqBallCount_eq_polarIntegral {d q n : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (lqBallCount d q n : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
          (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  have hdisc := ((hqSeries_onOpenDisc q).pow d).mul PowerSeries.onOpenDisc_mk_one
  have h := PowerSeries.coeff_eq_polar_integral_complex hdisc hr0 hr1 n
  rw [coeff_pow_hqSeries_mul_mk_one hq1, Complex.ofReal_natCast] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hz := norm_mul_cexp_I_mul_lt_one hr0 hr1 θ
  rw [((hqSeries_onOpenDisc q).pow d).evalAt_mul PowerSeries.onOpenDisc_mk_one hz,
    evalAt_pow_hqSeries d q hz, evalAt_mk_one_complex hz, ← div_eq_mul_inv]

private lemma circleIntegral_div_pow_eq_polarIntegral (F : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r)
    (n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), F z / z ^ (n + 1)) =
      ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi,
          F ((r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  rw [circleIntegral]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ deriv (circleMap 0 r) θ • (F (circleMap 0 r θ) / (circleMap 0 r θ) ^ (n + 1)))
      (2 * Real.pi) := by
    intro θ
    simp only [deriv_circleMap, smul_eq_mul, periodic_circleMap 0 r θ]
  have hint := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint
  rw [hint]
  have hcong :
      (∫ θ in (-Real.pi)..Real.pi,
        deriv (circleMap 0 r) θ • (F (circleMap 0 r θ) / (circleMap 0 r θ) ^ (n + 1))) =
      ∫ θ in (-Real.pi)..Real.pi, (Complex.I * ((r : ℂ) ^ n)⁻¹) *
        (F ((r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp (Complex.I * θ) := by
      simp [circleMap, mul_comm]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hz0 : (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
      mul_ne_zero hrC (Complex.exp_ne_zero _)
    have hexp_inv : (Complex.exp (Complex.I * θ) ^ n)⁻¹ =
        Complex.exp (-(n : ℂ) * Complex.I * θ) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      ring
    rw [deriv_circleMap, hcm, smul_eq_mul, pow_succ, mul_pow, ← hexp_inv]
    field_simp [hz0, hrC]
  rw [hcong, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

/-- Cauchy circle integral formula (`eq:Cauchyball`) for `lqSphereCount d q n`. -/
theorem lqSphereCount_eq_circleIntegral {d q n : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (lqSphereCount d q n : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), hq q z ^ d / z ^ (n + 1) := by
  rw [circleIntegral_div_pow_eq_polarIntegral (fun z ↦ hq q z ^ d) hr0 n,
    lqSphereCount_eq_polarIntegral hq1 hr0 hr1]

/-- Cauchy circle integral formula (`eq:Cauchyball`) for `lqBallCount d q n`. -/
theorem lqBallCount_eq_circleIntegral {d q n : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (lqBallCount d q n : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), hq q z ^ d / z ^ (n + 1) * (1 - z)⁻¹ := by
  have heq : (fun z : ℂ ↦ hq q z ^ d / z ^ (n + 1) * (1 - z)⁻¹) =
      fun z : ℂ ↦ (hq q z ^ d / (1 - z)) / z ^ (n + 1) := by
    ext z
    ring
  rw [heq, circleIntegral_div_pow_eq_polarIntegral (fun z ↦ hq q z ^ d / (1 - z)) hr0 n,
    lqBallCount_eq_polarIntegral hq1 hr0 hr1]

end CauchyIntegrals

/-! ### 4. Small-`n` Combinatorial Bounds and Delannoy Numbers -/

section SmallScaleBounds

/-- Lower bound from signed `{-1, 0, 1}` lattice vectors: `2 ^ n * d.choose n ≤ lqSphereCount d q n`
for every `1 ≤ q`. -/
theorem two_pow_mul_choose_le_lqSphereCount (d q n : ℕ) (hq1 : 1 ≤ q) :
    2 ^ n * d.choose n ≤ lqSphereCount d q n := by
  let P : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard n
  let emb : Finset (Fin d) → Finset (Fin d) ↪ Finset (Fin d) × Finset (Fin d) :=
    fun s ↦ ⟨fun t ↦ (s, t), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let S : Finset (Finset (Fin d) × Finset (Fin d)) :=
    P.biUnion fun s ↦ s.powerset.map (emb s)
  have hS_card : S.card = 2 ^ n * d.choose n := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ s ∈ P, (s.powerset.map (emb s)).card = 2 ^ n := by
        intro s hs
        rw [Finset.card_map, Finset.card_powerset, (Finset.mem_powersetCard.mp hs).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, mul_comm]
    · intro s₁ _ s₂ _ hs
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨t₁, _, rfl⟩
      rcases hp2 with ⟨t₂, _, h2⟩
      exact hs (Prod.ext_iff.mp h2).1.symm
  have hmem_S : ∀ st : Finset (Fin d) × Finset (Fin d),
      st ∈ S → st.1 ∈ P ∧ st.2 ⊆ st.1 := by
    rintro ⟨s, t⟩ hst
    rcases Finset.mem_biUnion.mp hst with ⟨s', hs', hst'⟩
    rcases Finset.mem_map.mp hst' with ⟨t', ht', hst_eq⟩
    obtain ⟨hs_eq, ht_eq⟩ := Prod.ext_iff.mp hst_eq
    dsimp only [emb] at hs_eq ht_eq
    rw [← hs_eq, ← ht_eq]
    exact ⟨hs', Finset.mem_powerset.mp ht'⟩
  let Φ : Finset (Fin d) × Finset (Fin d) → (Fin d → ℤ) :=
    fun st k ↦ if k ∈ st.1 then (if k ∈ st.2 then -1 else 1) else 0
  rw [← hS_card, lqSphereCount_def]
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro st hst
    obtain ⟨hs, _⟩ := hmem_S st hst
    rw [Finset.mem_coe, mem_lqSphereLattice_iff hq1]
    have hsum : ∀ k : Fin d, (Φ st k).natAbs ^ q = if k ∈ st.1 then 1 else 0 := by
      intro k
      dsimp only [Φ]
      by_cases hks : k ∈ st.1
      · simp only [hks, ↓reduceIte]
        by_cases hkt : k ∈ st.2 <;> simp [hkt]
      · simp only [hks, ↓reduceIte, Int.natAbs_zero, Nat.zero_pow (by omega : 0 < q)]
    simp only [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.mem_powersetCard.mp hs).2
  · rintro ⟨s₁, t₁⟩ h1 ⟨s₂, t₂⟩ h2 heq
    have ht₁ : t₁ ⊆ s₁ := (hmem_S (s₁, t₁) h1).2
    have ht₂ : t₂ ⊆ s₂ := (hmem_S (s₂, t₂) h2).2
    have hs : s₁ = s₂ := by
      ext k
      have hk := congrFun heq k
      dsimp only [Φ] at hk
      by_cases hk1 : k ∈ s₁ <;> by_cases hk2 : k ∈ s₂
      · exact iff_of_true hk1 hk2
      · simp only [hk1, hk2, ↓reduceIte] at hk
        split_ifs at hk; omega
      · simp only [hk1, hk2, ↓reduceIte] at hk
        split_ifs at hk; omega
      · exact iff_of_false hk1 hk2
    subst hs
    refine Prod.ext rfl ?_
    ext k
    have hk := congrFun heq k
    dsimp only [Φ] at hk
    by_cases hks : k ∈ s₁
    · simp only [hks, ↓reduceIte] at hk
      by_cases hk1 : k ∈ t₁ <;> by_cases hk2 : k ∈ t₂
      · exact iff_of_true hk1 hk2
      · simp only [hk1, hk2, ↓reduceIte] at hk; omega
      · simp only [hk1, hk2, ↓reduceIte] at hk; omega
      · exact iff_of_false hk1 hk2
    · exact iff_of_false (fun hm ↦ hks (ht₁ hm)) (fun hm ↦ hks (ht₂ hm))

/-- Lower bound from signed `{-1, 0, 1}` lattice vectors: `2 ^ n * d.choose n ≤ lqBallCount d q n`
for every `1 ≤ q`. -/
theorem two_pow_mul_choose_le_lqBallCount (d q n : ℕ) (hq1 : 1 ≤ q) :
    2 ^ n * d.choose n ≤ lqBallCount d q n :=
  (two_pow_mul_choose_le_lqSphereCount d q n hq1).trans (lqSphereCount_le_lqBallCount hq1)

/-- Lattice inclusion `n^{1/q} B^q ∩ ℤ^d ⊆ n B^1 ∩ ℤ^d` for `1 ≤ q`. -/
theorem lqBallLattice_subset_l1 (d q n : ℕ) (hq1 : 1 ≤ q) :
    lqBallLattice d q n ⊆ lqBallLattice d 1 n := by
  intro z hz
  rw [mem_lqBallLattice_iff le_rfl]
  rw [mem_lqBallLattice_iff hq1] at hz
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hz
  simpa only [pow_one] using Nat.le_self_pow (by omega : q ≠ 0) (z k).natAbs

/-- Lattice count monotonicity in the $\ell^1$ direction: `lqBallCount d q n ≤ lqBallCount d 1 n`
for `1 ≤ q`. -/
theorem lqBallCount_le_lqBallCount_one (d q n : ℕ) (hq1 : 1 ≤ q) :
    lqBallCount d q n ≤ lqBallCount d 1 n := by
  rw [lqBallCount_def, lqBallCount_def]
  exact Finset.card_le_card (lqBallLattice_subset_l1 d q n hq1)

private lemma lqBallCount_zero_dim (n : ℕ) : lqBallCount 0 1 n = 1 := by
  have heq : lqBallLattice 0 1 n = {0} := by
    ext z
    simp only [mem_lqBallLattice_iff le_rfl, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.zero_le, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim z 0
  rw [lqBallCount_def, heq, Finset.card_singleton]

private lemma lqBallLattice_filter_last_zero (d m : ℕ) :
    ((lqBallLattice (d + 1) 1 m).filter fun z ↦ z (Fin.last d) = 0).card = lqBallCount d 1 m := by
  rw [lqBallCount_def]
  refine Finset.card_bij (fun z _ ↦ fun i : Fin d ↦ z i.castSucc) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, mem_lqBallLattice_iff le_rfl] at hz
    rw [mem_lqBallLattice_iff le_rfl]
    have hle := hz.1
    rw [Fin.sum_univ_castSucc, hz.2] at hle
    simpa using hle
  · intro z₁ hz₁ z₂ hz₂ h
    rw [Finset.mem_filter] at hz₁ hz₂
    ext k
    refine Fin.lastCases ?_ ?_ k
    · exact hz₁.2.trans hz₂.2.symm
    · intro i; exact congrFun h i
  · intro u hu
    rw [mem_lqBallLattice_iff le_rfl] at hu
    refine ⟨Fin.snoc u 0, Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [mem_lqBallLattice_iff le_rfl, Fin.sum_univ_castSucc]
      simpa using hu
    · ext i; simp

private lemma lqBallLattice_filter_neg_last (d m : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ((lqBallLattice (d + 1) 1 m).filter fun z ↦ P (-z (Fin.last d))).card =
      ((lqBallLattice (d + 1) 1 m).filter fun z ↦ P (z (Fin.last d))).card := by
  refine Finset.card_bij (fun z _ ↦ Function.update z (Fin.last d) (-z (Fin.last d)))
    ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, mem_lqBallLattice_iff le_rfl] at hz ⊢
    refine ⟨?_, by simpa using hz.2⟩
    have hz1 := hz.1
    rw [Fin.sum_univ_castSucc] at hz1 ⊢
    simpa [Function.update_of_ne (Fin.castSucc_lt_last _).ne] using hz1
  · intro z₁ _ z₂ _ h
    ext k
    refine Fin.lastCases ?_ ?_ k
    · have hlast := congrFun h (Fin.last d)
      simp only [Function.update_self] at hlast
      omega
    · intro i
      have hi := congrFun h i.castSucc
      rwa [Function.update_of_ne (Fin.castSucc_lt_last i).ne,
        Function.update_of_ne (Fin.castSucc_lt_last i).ne] at hi
  · intro w hw
    rw [Finset.mem_filter, mem_lqBallLattice_iff le_rfl] at hw
    refine ⟨Function.update w (Fin.last d) (-w (Fin.last d)),
      Finset.mem_filter.mpr ⟨(mem_lqBallLattice_iff le_rfl).mpr ?_, by simpa using hw.2⟩, ?_⟩
    · have hw1 := hw.1
      rw [Fin.sum_univ_castSucc] at hw1 ⊢
      simpa [Function.update_of_ne (Fin.castSucc_lt_last _).ne] using hw1
    · ext k
      refine Fin.lastCases ?_ ?_ k <;> simp

private lemma lqBallCount_succ_one_succ (d n : ℕ) :
    lqBallCount (d + 1) 1 (n + 1) =
      lqBallCount (d + 1) 1 n + lqBallCount d 1 (n + 1) + lqBallCount d 1 n := by
  let L := lqBallLattice (d + 1) 1 (n + 1)
  let L₀ := lqBallLattice (d + 1) 1 n
  let L_zero := L.filter fun z ↦ z (Fin.last d) = 0
  let L_pos := L.filter fun z ↦ 0 < z (Fin.last d)
  let L_neg := L.filter fun z ↦ z (Fin.last d) < 0
  have hpart : L = L_zero ∪ (L_pos ∪ L_neg) := by
    ext z
    simp only [L_zero, L_pos, L_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      rcases lt_trichotomy (z (Fin.last d)) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hz, hlt⟩)
      · exact Or.inl ⟨hz, heq⟩
      · exact Or.inr (Or.inl ⟨hz, hgt⟩)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj1 : Disjoint L_zero (L_pos ∪ L_neg) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [L_zero, L_pos, L_neg, Finset.mem_union, Finset.mem_filter] at hz1 hz2
    rcases hz2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint L_pos L_neg := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [L_pos, L_neg, Finset.mem_filter] at hz1 hz2
    omega
  have hL_card : L.card = L_zero.card + L_pos.card + L_neg.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    ring
  have hL_zero : L_zero.card = lqBallCount d 1 (n + 1) :=
    lqBallLattice_filter_last_zero d (n + 1)
  let A := L₀.filter fun w ↦ 0 ≤ w (Fin.last d)
  let B := L₀.filter fun w ↦ w (Fin.last d) ≤ 0
  have hsum_upd : ∀ (z : Fin (d + 1) → ℤ) (a : ℤ),
      (∑ k : Fin (d + 1), (Function.update z (Fin.last d) a k).natAbs ^ 1) =
        (∑ i : Fin d, (z i.castSucc).natAbs ^ 1) + a.natAbs := by
    intro z a
    rw [Fin.sum_univ_castSucc]
    simp only [pow_one, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
  have hL_pos : L_pos.card = A.card := by
    refine Finset.card_bij
      (fun z _ ↦ Function.update z (Fin.last d) (z (Fin.last d) - 1)) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter, mem_lqBallLattice_iff le_rfl] at hz
      have hpos : 0 < z (Fin.last d) := hz.2
      have habs : (z (Fin.last d) - 1).natAbs + 1 = (z (Fin.last d)).natAbs := by
        zify
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
      have hsum : ∑ k : Fin (d + 1), (z k).natAbs ^ 1 =
          (∑ k : Fin (d + 1),
            (Function.update z (Fin.last d) (z (Fin.last d) - 1) k).natAbs ^ 1) + 1 := by
        rw [hsum_upd, Fin.sum_univ_castSucc]
        simp only [pow_one]
        omega
      refine Finset.mem_filter.mpr ⟨(mem_lqBallLattice_iff le_rfl).mpr ?_, ?_⟩
      · have hz1 := hz.1
        omega
      · simp only [Function.update_self]; omega
    · intro z₁ _ z₂ _ h
      ext k
      refine Fin.lastCases ?_ ?_ k
      · have hlast := congrFun h (Fin.last d)
        simp only [Function.update_self] at hlast
        omega
      · intro i
        have hi := congrFun h i.castSucc
        rwa [Function.update_of_ne (Fin.castSucc_lt_last i).ne,
          Function.update_of_ne (Fin.castSucc_lt_last i).ne] at hi
    · intro w hw
      rw [Finset.mem_filter, mem_lqBallLattice_iff le_rfl] at hw
      have hnn : 0 ≤ w (Fin.last d) := hw.2
      have habs : (w (Fin.last d) + 1).natAbs = (w (Fin.last d)).natAbs + 1 := by
        zify
        rw [abs_of_nonneg (by omega), abs_of_nonneg hnn]
      refine ⟨Function.update w (Fin.last d) (w (Fin.last d) + 1),
        Finset.mem_filter.mpr ⟨(mem_lqBallLattice_iff le_rfl).mpr ?_,
          by simp only [Function.update_self]; omega⟩, ?_⟩
      · rw [hsum_upd, habs]
        have hw1 := hw.1
        rw [Fin.sum_univ_castSucc] at hw1
        simp only [pow_one] at hw1 ⊢
        omega
      · ext k
        refine Fin.lastCases ?_ ?_ k <;> simp
  have hL_neg : L_neg.card = L_pos.card := by
    simpa [L_neg, L_pos, neg_pos] using
      lqBallLattice_filter_neg_last d (n + 1) (fun x ↦ 0 < x)
  have hB_card : B.card = A.card := by
    simpa [B, A, neg_nonneg] using lqBallLattice_filter_neg_last d n (fun x ↦ 0 ≤ x)
  have hAB_union : A ∪ B = L₀ := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases le_total 0 (w (Fin.last d)) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hAB_inter : A ∩ B = L₀.filter fun w ↦ w (Fin.last d) = 0 := by
    ext w
    simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hw, le_antisymm h2 h1⟩
    · rintro ⟨hw, h⟩
      exact ⟨⟨hw, h.ge⟩, ⟨hw, h.le⟩⟩
  have hAB_card : A.card + B.card = L₀.card + lqBallCount d 1 n := by
    rw [← Finset.card_union_add_card_inter A B, hAB_union, hAB_inter,
      lqBallLattice_filter_last_zero d n]
  have hgoal : L.card = L₀.card + lqBallCount d 1 (n + 1) + lqBallCount d 1 n := by omega
  simpa only [lqBallCount_def] using hgoal

open PaperLib

/-- Exact Delannoy-number evaluation for the $\ell^1$ ball count:
`lqBallCount d 1 n = Nat.delannoyNumber d n`. -/
theorem lqBallCount_one_eq_delannoyNumber (d n : ℕ) :
    lqBallCount d 1 n = Nat.delannoyNumber d n := by
  induction d generalizing n with
  | zero => rw [lqBallCount_zero_dim, Nat.delannoyNumber_zero_left]
  | succ d ihd =>
    induction n with
    | zero => rw [lqBallCount_zero le_rfl, Nat.delannoyNumber_zero_right]
    | succ n ihn =>
      rw [lqBallCount_succ_one_succ, ihn, ihd (n + 1), ihd n, Nat.delannoyNumber_succ_succ]

/-- Uniform Delannoy upper bound for `lqBallCount d q n` (`1 ≤ q`). -/
theorem lqBallCount_le_delannoyNumber (d q n : ℕ) (hq1 : 1 ≤ q) :
    lqBallCount d q n ≤ Nat.delannoyNumber d n :=
  (lqBallCount_le_lqBallCount_one d q n hq1).trans_eq (lqBallCount_one_eq_delannoyNumber d n)

private lemma choose_le_pow_nat (d k : ℕ) : d.choose k ≤ d ^ k := by
  have h1 : d.choose k ≤ d.descFactorial k := by
    have h2 : d.choose k ≤ d.choose k * k.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at h2
    exact h2
  exact h1.trans (Nat.descFactorial_le_pow d k)

/-- Elementary binomial upper bound `Nat.delannoyNumber d n ≤ (2 * d + 1) ^ n`. -/
theorem delannoyNumber_le_two_mul_add_one_pow (d n : ℕ) :
    Nat.delannoyNumber d n ≤ (2 * d + 1) ^ n := by
  rw [Nat.delannoyNumber_def]
  have hle :
      (∑ k ∈ Finset.range (min d n + 1), 2 ^ k * d.choose k * n.choose k) ≤
      ∑ k ∈ Finset.range (min d n + 1), (2 * d) ^ k * 1 ^ (n - k) * n.choose k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (choose_le_pow_nat d k))
  have hsub :
      (∑ k ∈ Finset.range (min d n + 1), (2 * d) ^ k * 1 ^ (n - k) * n.choose k) ≤
      ∑ k ∈ Finset.range (n + 1), (2 * d) ^ k * 1 ^ (n - k) * n.choose k :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right d n)))
  exact (hle.trans hsub).trans_eq (add_pow (2 * d) 1 n).symm

/-- Elementary upper bound `lqBallCount d q n ≤ (2 * d + 1) ^ n` for `1 ≤ q`. -/
theorem lqBallCount_le_two_mul_add_one_pow (d q n : ℕ) (hq1 : 1 ≤ q) :
    lqBallCount d q n ≤ (2 * d + 1) ^ n :=
  (lqBallCount_le_delannoyNumber d q n hq1).trans (delannoyNumber_le_two_mul_add_one_pow d n)

/-- Small-scale `d ^ n` upper bound on Delannoy numbers: for `1 ≤ d`,
`Nat.delannoyNumber d n ≤ 3 ^ n * d ^ n`. -/
theorem delannoyNumber_le_three_pow_mul_pow {d n : ℕ} (hd : 1 ≤ d) :
    Nat.delannoyNumber d n ≤ 3 ^ n * d ^ n := by
  refine (delannoyNumber_le_two_mul_add_one_pow d n).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) n

/-- Small-scale `d ^ n` upper bound on $\ell^q$ ball lattice counts: for `1 ≤ q` and `1 ≤ d`,
`lqBallCount d q n ≤ 3 ^ n * d ^ n`. -/
theorem lqBallCount_le_three_pow_mul_pow {d q n : ℕ} (hq1 : 1 ≤ q) (hd : 1 ≤ d) :
    lqBallCount d q n ≤ 3 ^ n * d ^ n :=
  (lqBallCount_le_delannoyNumber d q n hq1).trans (delannoyNumber_le_three_pow_mul_pow hd)

end SmallScaleBounds

end Papers.arxiv_2608_28249
