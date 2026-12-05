module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, "Generalized
   Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences
   With Mismatched Filters", arXiv:2609.01112 (v1), https://arxiv.org/abs/2609.01112. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01112.Defs
import all Papers.arxiv_2609_01112.Defs
import Papers.arxiv_2609_01112.PhaseAndCirculant
import Papers.arxiv_2609_01112.MatrixBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Generalized Mismatched Filter Ambiguity Lower Bounds and Classical Specializations

This module establishes the generalized lower bound on the maximum aperiodic ambiguity sidelobe
magnitude over a low-ambiguity zone (LAZ) for a set of sequences paired with mismatched filters,
proves the Cauchy–Schwarz optimality of uniform delay and Doppler weights, derives the resulting
uniform-weight lower bounds, and specializes them to the classical Welch bound and the
Tan–Arlery–Rabaste–Lehmann–Ovarlez (TARLO) correlation lower bound.

## Main declarations

* `Papers.«arxiv-2609.01112».denom_pos_of_two_le_M`: positivity of the weight-dependent denominator
  $M^2 - M \sum_{p,u} \alpha_p^2 \beta_u^2$ whenever $M \ge 2$.
* `Papers.«arxiv-2609.01112».generalized_mismatched_af_bound_mul`,
  `Papers.«arxiv-2609.01112».generalized_mismatched_af_bound`: generalized LAZ ambiguity lower
  bound for arbitrary normalized delay and Doppler weight vectors $\boldsymbol{\alpha},
  \boldsymbol{\beta}$.
* `Papers.«arxiv-2609.01112».one_div_le_sum_sq_of_isWeightVector`,
  `Papers.«arxiv-2609.01112».sum_sq_eq_one_div_iff`: Cauchy–Schwarz $\ell^2$ lower bound
  $\sum_{i=0}^{Z-1} w_i^2 \ge 1/Z$ on weight vectors and characterization of uniform weights as
  the unique minimizer.
* `Papers.«arxiv-2609.01112».optimal_weights_mismatched_af_bound`: optimal uniform-weight LAZ
  ambiguity lower bound.
* `Papers.«arxiv-2609.01112».normalized_optimal_weights_mismatched_af_bound`: normalized optimal
  lower bound when diagonal and zero-delay auto-ambiguity maxima equal $1$.
* `Papers.«arxiv-2609.01112».welch_bound_algebraic_specialization`,
  `Papers.«arxiv-2609.01112».welch_bound_special_case`,
  `Papers.«arxiv-2609.01112».welch_bound_matched_sequences`: specialization to the Welch bound at
  $L_s = 0$, $Z_x = 2 L_x - 1$, $Z_y = 1$.
* `Papers.«arxiv-2609.01112».tarlo_correlation_bound_special_case`: specialization to the
  Tan–Arlery–Rabaste–Lehmann–Ovarlez correlation lower bound at $Z_x = L_x = K$, $Z_y = 1$.

## Source correspondence

* Section III-B (`\label{Sec:Proposed:Lower:Bound}`), Theorem 1 (`\label{Theorem:new:lower:bound}`,
  eq. (21)): `denom_pos_of_two_le_M`, `generalized_mismatched_af_bound_mul`,
  `generalized_mismatched_af_bound`.
* Section III-C (`\label{Sec:Proposed:Lower:Bound}`), Corollary 1
  (`\label{lower:bound:with:optimal:weights}`, eq. (23)) and eq. (24)
  (`\label{Optimal:weight:Lower:Bound}`): `one_div_le_sum_sq_of_isWeightVector`,
  `sum_sq_eq_one_div_iff`, `optimal_weights_mismatched_af_bound`,
  `normalized_optimal_weights_mismatched_af_bound`.
* Section IV-A (`\label{Sec:Rela:Existing:Litr}`), eq. (25)
  (`\label{Welch:Lower:Bound:Special:Case}`): `welch_bound_algebraic_specialization`,
  `welch_bound_special_case`, `welch_bound_matched_sequences`.
* Section IV-B (`\label{Sec:Rela:Existing:Litr}`), eq. (26)
  (`\label{Tan-Arlery-Rabaste-Lehmann-Ovarlez:bound}`): `tarlo_correlation_bound_special_case`.
-/

public section

namespace Papers.arxiv_2609_01112

open scoped BigOperators Matrix

section WeightNormBounds

private lemma sum_sq_le_one_of_isWeightVector {Z : ℕ}
    {w : Fin Z → ℝ} (hw : IsWeightVector w) :
    0 ≤ ∑ i : Fin Z, w i ^ 2 ∧ ∑ i : Fin Z, w i ^ 2 ≤ 1 := by
  obtain ⟨hw_nonneg, hw_sum⟩ := (isWeightVector_iff w).mp hw
  refine ⟨Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i), ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hw_sum
  have hi_le : w i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i)).trans_eq hw_sum
  nlinarith [hw_nonneg i]

private lemma double_sum_sq_le_one {Zx Zy : ℕ}
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ}
    (hα : IsWeightVector α) (hβ : IsWeightVector β) :
    0 ≤ ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2 ∧
      ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2 ≤ 1 := by
  obtain ⟨hα0, hα1⟩ := sum_sq_le_one_of_isWeightVector hα
  obtain ⟨hβ0, hβ1⟩ := sum_sq_le_one_of_isWeightVector hβ
  have hfact :
      ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2 =
        (∑ p : Fin Zx, α p ^ 2) * (∑ u : Fin Zy, β u ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact]
  exact ⟨mul_nonneg hα0 hβ0, by nlinarith⟩

/-- For `2 ≤ M` and normalized nonnegative weight vectors `α` and `β`, the denominator
`M ^ 2 - M * ∑ p, ∑ u, α p ^ 2 * β u ^ 2` is strictly positive. -/
theorem denom_pos_of_two_le_M {M Zx Zy : ℕ} (hM : 2 ≤ M)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ}
    (hα : IsWeightVector α) (hβ : IsWeightVector β) :
    0 < (M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2 := by
  obtain ⟨_, hS1⟩ := double_sum_sq_le_one hα hβ
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  nlinarith

end WeightNormBounds

section GeneralizedBound

private lemma lazRankBound_pos_of_add_ge_two (M Zx Zy Lx Ly : ℕ)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hL : 2 ≤ Lx + Ly) :
    0 < lazRankBound M Zx Zy Lx Ly := by
  rw [lazRankBound_def]
  have hM0 : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  have hZx0 : 0 < Zx := Nat.lt_of_lt_of_le Nat.zero_lt_one hZx
  have hZy0 : 0 < Zy := Nat.lt_of_lt_of_le Nat.zero_lt_one hZy
  have hlen : 0 < Lx + Ly - 1 := by omega
  exact lt_min (Nat.mul_pos (Nat.mul_pos hM0 hZx0) hZy0) hlen

private lemma aperiodicMismatchedCAF_eq_zero_of_zero_len {M Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin 0 → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) :
    aperiodicMismatchedCAF Ls x y m n τ ν = 0 := by
  rw [aperiodicMismatchedCAF_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_ge ((l : ℤ) - τ - (Ls : ℤ)) 0 with hneg | hge
  · simp [aperiodicExtend_of_neg (x m) hneg]
  · simp [aperiodicExtend_of_ge (x m) hge]

private lemma circulant_prod_diag_eq {M Lx Ly : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls) (hLx : 0 < Lx)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (m : Fin M) (u : ℕ) (p : Fin (Lx + Ly - 1)) :
    ((rightCirculant (dopplerSeq Ly Ls (x m) u)) *
      (rightCirculant (dopplerFilter Lx Ls (by omega) (y m) u))ᴴ) p p =
      aperiodicMismatchedCAF Ls x y m m 0 0 := by
  have hτ : |(p : ℤ) - (p : ℤ)| < (Lx + Ls : ℤ) := by
    simp only [sub_self, abs_zero]
    omega
  rw [circulant_dopplerSeq_mul_conjTranspose_dopplerFilter Ls hLy hLx x y m m u u p p hτ]
  simp

private lemma circulant_prod_entry_norm_sq_le {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls) (hLx : 0 < Lx) (hZx2 : Zx ≤ Lx + Ls)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (m n : Fin M) (p q : Fin Zx) (u v : Fin Zy) :
    ‖((rightCirculant (dopplerSeq Ly Ls (x m) u.1)) *
      (rightCirculant (dopplerFilter Lx Ls (by omega) (y n) v.1))ᴴ)
      ⟨p, by omega⟩ ⟨q, by omega⟩‖ ^ 2 ≤
      if (m, p, u) = (n, q, v) then zeroDelayMaxAFSq Ls x y Zy m
      else mismatchedMaxAFSq Ls x y Zx Zy := by
  have hp1 : -(Zx : ℤ) < (p.1 : ℤ) - (q.1 : ℤ) := by omega
  have hp2 : (p.1 : ℤ) - (q.1 : ℤ) < (Zx : ℤ) := by omega
  have hu1 : -(Zy : ℤ) < (u.1 : ℤ) - (v.1 : ℤ) := by omega
  have hu2 : (u.1 : ℤ) - (v.1 : ℤ) < (Zy : ℤ) := by omega
  have hτ : |((⟨p, by omega⟩ : Fin (Lx + Ly - 1)) : ℤ) -
      ((⟨q, by omega⟩ : Fin (Lx + Ly - 1)) : ℤ)| < (Lx + Ls : ℤ) := by
    dsimp only
    rw [abs_lt]
    omega
  rw [circulant_dopplerSeq_mul_conjTranspose_dopplerFilter Ls hLy hLx x y m n u.1 v.1 _ _ hτ]
  dsimp only
  have hexp :
      -2 * Real.pi * Complex.I * (((p.1 : ℤ) - (q.1 : ℤ) : ℤ) : ℂ) * (u.1 : ℂ) / (Ly : ℂ) =
        ((-2 * Real.pi * ((p.1 : ℝ) - (q.1 : ℝ)) * (u.1 : ℝ) / (Ly : ℝ) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl, rfl⟩
    simp only [sub_self] at hu1 hu2 ⊢
    exact norm_sq_le_zeroDelayMaxAFSq Ls x y m hu1 hu2
  · by_cases hmn : m ≠ n
    · exact norm_sq_le_mismatchedMaxAFSq_of_ne_idx Ls x y hmn hp1 hp2 hu1 hu2
    · push Not at hmn
      subst hmn
      have hpair : ((p.1 : ℤ) - (q.1 : ℤ), (u.1 : ℤ) - (v.1 : ℤ)) ≠ (0, 0) := by
        intro hzero
        have hp0 : (p.1 : ℤ) - (q.1 : ℤ) = 0 := congrArg Prod.fst hzero
        have hu0 : (u.1 : ℤ) - (v.1 : ℤ) = 0 := congrArg Prod.snd hzero
        exact heq (by rw [Fin.ext (by omega : p.1 = q.1), Fin.ext (by omega : u.1 = v.1)])
      exact norm_sq_le_mismatchedMaxAFSq_of_ne_pair Ls x y hpair hp1 hp2 hu1 hu2

/-- **Generalized Mismatched Filter Bound (Multiplicative Form)**: for `1 ≤ M`, `Ly = Lx + 2 * Ls`,
`1 ≤ Zx ≤ Lx + Ls`, `1 ≤ Zy ≤ Ly`, and normalized nonnegative weight vectors `α` and `β`,
the Frobenius norm bounds on `X * Yᴴ` yield the multiplicative inequality relating
`mismatchedMaxAFSq` to `zeroDelayMaxAFSq` and diagonal auto-ambiguity values. -/
theorem generalized_mismatched_af_bound_mul {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls) (hM : 1 ≤ M)
    (hZx1 : 1 ≤ Zx) (hZx2 : Zx ≤ Lx + Ls)
    (hZy1 : 1 ≤ Zy) (hZy2 : Zy ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ}
    (hα : IsWeightVector α) (hβ : IsWeightVector β) :
    ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 /
        (lazRankBound M Zx Zy Lx Ly : ℝ) -
      ∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
        zeroDelayMaxAFSq Ls x y Zy m * α p ^ 2 * β u ^ 2 ≤
      ((M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2) *
        mismatchedMaxAFSq Ls x y Zx Zy := by
  have hLy1 : 1 ≤ Ly := le_trans hZy1 hZy2
  rcases Nat.eq_zero_or_pos Lx with rfl | hLx
  · have hdiag0 : ∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ aperiodicMismatchedCAF_eq_zero_of_zero_len Ls x y m m 0 0
    have hzd_nonneg :
        0 ≤ ∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
          zeroDelayMaxAFSq Ls x y Zy m * α p ^ 2 * β u ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (zeroDelayMaxAFSq_nonneg Ls x y Zy m) (sq_nonneg _)) (sq_nonneg _)
    obtain ⟨_, hS1⟩ := double_sum_sq_le_one hα hβ
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have hcoeff_nonneg :
        0 ≤ (M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2 := by
      nlinarith
    have hrhs_nonneg := mul_nonneg hcoeff_nonneg (mismatchedMaxAFSq_nonneg Ls x y Zx Zy)
    rw [hdiag0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_sub]
    linarith
  · have hLs : Ls ≤ Ly := by omega
    have hZx' : Zx ≤ Lx + Ly - 1 := by omega
    have hl : 0 < lazRankBound M Zx Zy Lx Ly :=
      lazRankBound_pos_of_add_ge_two M Zx Zy Lx Ly hM hZx1 hZy1 (by omega)
    have hge := frobenius_sq_weightedProd_ge Ls hLs x y hZx' hα hβ hl
      (fun m p u ↦ circulant_prod_diag_eq Ls hLy hLx x y m u.1 ⟨p, lt_of_lt_of_le p.2 hZx'⟩)
    have hle := frobenius_sq_weightedProd_le Ls hLs x y hZx' hα hβ
      (fun m n p q u v ↦ circulant_prod_entry_norm_sq_le Ls hLy hLx hZx2 x y m n p q u v)
    have hcomb := hge.trans hle
    have hsplit :
        (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
          (zeroDelayMaxAFSq Ls x y Zy m - mismatchedMaxAFSq Ls x y Zx Zy) *
            α p ^ 2 * β u ^ 2) =
        (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
          zeroDelayMaxAFSq Ls x y Zy m * α p ^ 2 * β u ^ 2) -
        (M : ℝ) * (∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2) *
          mismatchedMaxAFSq Ls x y Zx Zy := by
      have hterm (m : Fin M) (p : Fin Zx) (u : Fin Zy) :
          (zeroDelayMaxAFSq Ls x y Zy m - mismatchedMaxAFSq Ls x y Zx Zy) *
            α p ^ 2 * β u ^ 2 =
          zeroDelayMaxAFSq Ls x y Zy m * α p ^ 2 * β u ^ 2 -
            mismatchedMaxAFSq Ls x y Zx Zy * (α p ^ 2 * β u ^ 2) := by
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith

/-- **Generalized Mismatched Filter Bound**: for `Ly = Lx + 2 * Ls`, `1 ≤ Zx ≤ Lx + Ls`,
`1 ≤ Zy ≤ Ly`, and normalized nonnegative weight vectors `α` and `β` with positive denominator
`M ^ 2 - M * ∑ p, ∑ u, α p ^ 2 * β u ^ 2 > 0`, the maximum squared LAZ sidelobe magnitude
`mismatchedMaxAFSq` satisfies the generalized lower bound. -/
theorem generalized_mismatched_af_bound {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls)
    (hZx1 : 1 ≤ Zx) (hZx2 : Zx ≤ Lx + Ls)
    (hZy1 : 1 ≤ Zy) (hZy2 : Zy ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ}
    (hα : IsWeightVector α) (hβ : IsWeightVector β)
    (h_denom : 0 < (M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2) :
    (1 / ((lazRankBound M Zx Zy Lx Ly : ℝ) *
        ((M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2))) *
      (‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 -
        (lazRankBound M Zx Zy Lx Ly : ℝ) *
          ∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
            zeroDelayMaxAFSq Ls x y Zy m * α p ^ 2 * β u ^ 2) ≤
      mismatchedMaxAFSq Ls x y Zx Zy := by
  have hM : 1 ≤ M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp at h_denom
  have hLy1 : 1 ≤ Ly := le_trans hZy1 hZy2
  have hl_pos : (0 : ℝ) < (lazRankBound M Zx Zy Lx Ly : ℝ) :=
    Nat.cast_pos.mpr (lazRankBound_pos_of_add_ge_two M Zx Zy Lx Ly hM hZx1 hZy1 (by omega))
  have hmul := generalized_mismatched_af_bound_mul Ls hLy hM hZx1 hZx2 hZy1 hZy2 x y hα hβ
  set l : ℝ := (lazRankBound M Zx Zy Lx Ly : ℝ)
  set D : ℝ := (M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2
  set A : ℝ := ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2
  set C : ℝ := ∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
    zeroDelayMaxAFSq Ls x y Zy m * α p ^ 2 * β u ^ 2
  set B : ℝ := mismatchedMaxAFSq Ls x y Zx Zy
  have h1 : A - l * C ≤ B * (l * D) := by
    have hl_ne : l ≠ 0 := ne_of_gt hl_pos
    have hmul' : (A / l - C) * l ≤ (D * B) * l :=
      mul_le_mul_of_nonneg_right hmul (le_of_lt hl_pos)
    have hsimp : (A / l - C) * l = A - l * C := by field_simp [hl_ne]
    linarith
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (mul_pos hl_pos h_denom)]
  exact h1

end GeneralizedBound

section OptimalWeights

private lemma sum_sub_uniformWeight_sq {Z : ℕ} (hZ : 0 < Z)
    {w : Fin Z → ℝ} (hw : IsWeightVector w) :
    ∑ i : Fin Z, (w i - uniformWeight Z i) ^ 2 =
      (∑ i : Fin Z, w i ^ 2) - 1 / (Z : ℝ) := by
  have hw_sum : ∑ i : Fin Z, w i = 1 := ((isWeightVector_iff w).mp hw).2
  have hZ0 : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZ)
  have hterm (i : Fin Z) :
      (w i - uniformWeight Z i) ^ 2 =
        w i ^ 2 - 2 * (1 / (Z : ℝ)) * w i + (1 / (Z : ℝ)) ^ 2 := by
    rw [uniformWeight_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hw_sum]
  field_simp [hZ0]
  ring

/-- Cauchy–Schwarz lower bound on the squared $\ell^2$ norm of any weight vector on `Fin Z`
(`0 < Z`): `1 / Z ≤ ∑ i, w i ^ 2`. -/
theorem one_div_le_sum_sq_of_isWeightVector {Z : ℕ} (hZ : 0 < Z)
    {w : Fin Z → ℝ} (hw : IsWeightVector w) :
    1 / (Z : ℝ) ≤ ∑ i : Fin Z, w i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin Z, (w i - uniformWeight Z i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [sum_sub_uniformWeight_sq hZ hw] at hnonneg
  linarith

/-- Equality holds in `1 / Z ≤ ∑ i, w i ^ 2` for a weight vector `w` (`0 < Z`) if and only if
`w = uniformWeight Z`. -/
theorem sum_sq_eq_one_div_iff {Z : ℕ} (hZ : 0 < Z)
    {w : Fin Z → ℝ} (hw : IsWeightVector w) :
    ∑ i : Fin Z, w i ^ 2 = 1 / (Z : ℝ) ↔ w = uniformWeight Z := by
  rw [← sub_eq_zero, ← sum_sub_uniformWeight_sq hZ hw,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  refine ⟨fun hall ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))),
    fun hweq i _ ↦ by rw [hweq, sub_self, sq, zero_mul]⟩

private lemma uniformWeight_double_sum_sq {Zx Zy : ℕ} (hZx : 0 < Zx) (hZy : 0 < Zy) :
    ∑ p : Fin Zx, ∑ u : Fin Zy, uniformWeight Zx p ^ 2 * uniformWeight Zy u ^ 2 =
      1 / ((Zx : ℝ) * (Zy : ℝ)) := by
  have hZx0 : (Zx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZx)
  have hZy0 : (Zy : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZy)
  simp only [uniformWeight_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hZx0, hZy0]

private lemma sum_const_mul_double_sq {Zx Zy : ℕ}
    (c : ℝ) (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) :
    (∑ p : Fin Zx, ∑ u : Fin Zy, c * α p ^ 2 * β u ^ 2) =
      c * ∑ p : Fin Zx, ∑ u : Fin Zy, α p ^ 2 * β u ^ 2 := by
  simp only [mul_assoc, Finset.mul_sum]

/-- **Optimal-Weight Mismatched Filter Bound**: specializing the generalized bound to the
uniform delay and Doppler weights `uniformWeight Zx` and `uniformWeight Zy` under
`1 < M * Zx * Zy` yields the optimal-weight lower bound on `mismatchedMaxAFSq`. -/
theorem optimal_weights_mismatched_af_bound {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls)
    (hZx1 : 1 ≤ Zx) (hZx2 : Zx ≤ Lx + Ls)
    (hZy1 : 1 ≤ Zy) (hZy2 : Zy ≤ Ly)
    (hMZZ : 1 < M * Zx * Zy)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) :
    (1 / ((lazRankBound M Zx Zy Lx Ly : ℝ) *
        ((M : ℝ) ^ 2 * (Zx : ℝ) * (Zy : ℝ) - (M : ℝ)))) *
      ((Zx : ℝ) * (Zy : ℝ) *
          ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 -
        (lazRankBound M Zx Zy Lx Ly : ℝ) *
          ∑ m : Fin M, zeroDelayMaxAFSq Ls x y Zy m) ≤
      mismatchedMaxAFSq Ls x y Zx Zy := by
  have hM : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp at hMZZ
  have hZx : 0 < Zx := by omega
  have hZy : 0 < Zy := by omega
  have hZx0 : (Zx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZx)
  have hZy0 : (Zy : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZy)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMZZ_real : (1 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) := by exact_mod_cast hMZZ
  have hS := uniformWeight_double_sum_sq hZx hZy
  have h_denom :
      0 < (M : ℝ) ^ 2 - (M : ℝ) *
        ∑ p : Fin Zx, ∑ u : Fin Zy, uniformWeight Zx p ^ 2 * uniformWeight Zy u ^ 2 := by
    rw [hS]
    have heq :
        (M : ℝ) ^ 2 - (M : ℝ) * (1 / ((Zx : ℝ) * (Zy : ℝ))) =
          ((M : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1)) / ((Zx : ℝ) * (Zy : ℝ)) := by
      field_simp [hZx0, hZy0]
    rw [heq]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hM) (by linarith))
      (mul_pos (Nat.cast_pos.mpr hZx) (Nat.cast_pos.mpr hZy))
  have hgen := generalized_mismatched_af_bound Ls hLy hZx1 hZx2 hZy1 hZy2 x y
    (isWeightVector_uniformWeight hZx) (isWeightVector_uniformWeight hZy) h_denom
  have hC :
      (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
        zeroDelayMaxAFSq Ls x y Zy m * uniformWeight Zx p ^ 2 * uniformWeight Zy u ^ 2) =
      (∑ m : Fin M, zeroDelayMaxAFSq Ls x y Zy m) / ((Zx : ℝ) * (Zy : ℝ)) := by
    have hinner (m : Fin M) :
        (∑ p : Fin Zx, ∑ u : Fin Zy,
          zeroDelayMaxAFSq Ls x y Zy m * uniformWeight Zx p ^ 2 * uniformWeight Zy u ^ 2) =
        zeroDelayMaxAFSq Ls x y Zy m / ((Zx : ℝ) * (Zy : ℝ)) := by
      rw [sum_const_mul_double_sq, hS, mul_one_div]
    simp_rw [hinner, ← Finset.sum_div]
  rw [hS, hC] at hgen
  have hl_ne : (lazRankBound M Zx Zy Lx Ly : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lazRankBound_pos_of_add_ge_two M Zx Zy Lx Ly
      (by omega) hZx1 hZy1 (by omega)))
  have hden_ne : (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1 ≠ 0 := by linarith
  have h_alg :
      (1 / ((lazRankBound M Zx Zy Lx Ly : ℝ) *
          ((M : ℝ) ^ 2 * (Zx : ℝ) * (Zy : ℝ) - (M : ℝ)))) *
        ((Zx : ℝ) * (Zy : ℝ) *
            ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 -
          (lazRankBound M Zx Zy Lx Ly : ℝ) *
            ∑ m : Fin M, zeroDelayMaxAFSq Ls x y Zy m) =
      (1 / ((lazRankBound M Zx Zy Lx Ly : ℝ) *
          ((M : ℝ) ^ 2 - (M : ℝ) * (1 / ((Zx : ℝ) * (Zy : ℝ)))))) *
        (‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 -
          (lazRankBound M Zx Zy Lx Ly : ℝ) *
            ((∑ m : Fin M, zeroDelayMaxAFSq Ls x y Zy m) / ((Zx : ℝ) * (Zy : ℝ)))) := by
    field_simp [hl_ne, hM0, hZx0, hZy0, hden_ne]
  rw [h_alg]
  exact hgen

/-- **Normalized Optimal-Weight Lower Bound**: when every diagonal auto-ambiguity value
`aperiodicMismatchedCAF Ls x y m m 0 0` equals `1` and every zero-delay maximum
`zeroDelayMaxAFSq Ls x y Zy m` equals `1`, the optimal-weight bound simplifies to
`(M * Zx * Zy - l) / (l * (M * Zx * Zy - 1)) ≤ mismatchedMaxAFSq Ls x y Zx Zy`. -/
theorem normalized_optimal_weights_mismatched_af_bound {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls)
    (hZx1 : 1 ≤ Zx) (hZx2 : Zx ≤ Lx + Ls)
    (hZy1 : 1 ≤ Zy) (hZy2 : Zy ≤ Ly)
    (hMZZ : 1 < M * Zx * Zy)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (h_diag : ∀ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0 = 1)
    (h_zeroDelay : ∀ m : Fin M, zeroDelayMaxAFSq Ls x y Zy m = 1) :
    ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (lazRankBound M Zx Zy Lx Ly : ℝ)) /
      ((lazRankBound M Zx Zy Lx Ly : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1)) ≤
      mismatchedMaxAFSq Ls x y Zx Zy := by
  have hM : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp at hMZZ
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hl_ne : (lazRankBound M Zx Zy Lx Ly : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lazRankBound_pos_of_add_ge_two M Zx Zy Lx Ly
      (by omega) hZx1 hZy1 (by omega)))
  have hMZZ_real : (1 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) := by exact_mod_cast hMZZ
  have hden_ne : (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1 ≠ 0 := by linarith
  have hopt := optimal_weights_mismatched_af_bound Ls hLy hZx1 hZx2 hZy1 hZy2 hMZZ x y
  have hsum_diag :
      ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 = (M : ℝ) ^ 2 := by
    simp only [h_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Complex.norm_natCast, sq]
  have hsum_zd : ∑ m : Fin M, zeroDelayMaxAFSq Ls x y Zy m = (M : ℝ) := by
    simp only [h_zeroDelay, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum_diag, hsum_zd] at hopt
  have h_alg :
      ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (lazRankBound M Zx Zy Lx Ly : ℝ)) /
        ((lazRankBound M Zx Zy Lx Ly : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1)) =
      (1 / ((lazRankBound M Zx Zy Lx Ly : ℝ) *
          ((M : ℝ) ^ 2 * (Zx : ℝ) * (Zy : ℝ) - (M : ℝ)))) *
        ((Zx : ℝ) * (Zy : ℝ) * (M : ℝ) ^ 2 - (lazRankBound M Zx Zy Lx Ly : ℝ) * (M : ℝ)) := by
    field_simp [hl_ne, hM0, hden_ne]
  rw [h_alg]
  exact hopt

end OptimalWeights

section Specializations

/-- Algebraic specialization of the normalized optimal lower bound at `Ls = 0`, `Ly = Lx`,
`Zx = 2 * Lx - 1`, and `Zy = 1`, where `lazRankBound M (2 * Lx - 1) 1 Lx Lx = 2 * Lx - 1`,
yielding the Welch bound `(M - 1) / (M * (2 * Lx - 1) - 1)`. -/
theorem welch_bound_algebraic_specialization {M Lx : ℕ} (hM : 0 < M) (hLx : 0 < Lx) :
    ((M : ℝ) * ((2 * Lx - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) -
        (lazRankBound M (2 * Lx - 1) 1 Lx Lx : ℝ)) /
      ((lazRankBound M (2 * Lx - 1) 1 Lx Lx : ℝ) *
        ((M : ℝ) * ((2 * Lx - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) - 1)) =
      ((M : ℝ) - 1) / ((M : ℝ) * (2 * (Lx : ℝ) - 1) - 1) := by
  have hrank : lazRankBound M (2 * Lx - 1) 1 Lx Lx = 2 * Lx - 1 := by
    rw [lazRankBound_def]
    have hle : Lx + Lx - 1 ≤ M * (2 * Lx - 1) * 1 := by
      have h1 : 1 * (2 * Lx - 1) ≤ M * (2 * Lx - 1) := Nat.mul_le_mul_right _ hM
      omega
    rw [min_eq_right hle]
    omega
  have hcast : ((2 * Lx - 1 : ℕ) : ℝ) = 2 * (Lx : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hLx_ge : (1 : ℝ) ≤ (Lx : ℝ) := Nat.one_le_cast.mpr hLx
  have h2L_ne : 2 * (Lx : ℝ) - 1 ≠ 0 := by linarith
  rw [hrank, hcast]
  simp only [Nat.cast_one, mul_one]
  by_cases hden : (M : ℝ) * (2 * (Lx : ℝ) - 1) - 1 = 0
  · simp [hden]
  · field_simp [h2L_ne, hden]

private lemma zeroDelayMaxAFSq_one_eq_one_of_diag {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m : Fin M)
    (hm : aperiodicMismatchedCAF Ls x y m m 0 0 = 1) :
    zeroDelayMaxAFSq Ls x y 1 m = 1 := by
  have h_ioo : Finset.Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} := by decide
  change (((Finset.Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).sup fun ν : ℤ ↦
    ‖aperiodicMismatchedCAF Ls x y m m 0 ν‖₊ ^ 2 : NNReal) : ℝ) = 1
  rw [h_ioo, Finset.sup_singleton, hm, nnNorm_one, one_pow, NNReal.coe_one]

/-- **Welch Bound Specialization (Mismatched Filters at `Ls = 0`)**: for `2 ≤ M`, `0 < Lx`, and
normalized diagonal correlation `aperiodicMismatchedCAF 0 x y m m 0 0 = 1`, the maximum squared
aperiodic sidelobe magnitude over `Zx = 2 * Lx - 1` and `Zy = 1` satisfies the Welch bound
`(M - 1) / (M * (2 * Lx - 1) - 1) ≤ mismatchedMaxAFSq 0 x y (2 * Lx - 1) 1`. -/
theorem welch_bound_special_case {M Lx : ℕ} (hM : 2 ≤ M) (hLx : 0 < Lx)
    (x y : Fin M → Fin Lx → ℂ)
    (h_diag : ∀ m : Fin M, aperiodicMismatchedCAF 0 x y m m 0 0 = 1) :
    ((M : ℝ) - 1) / ((M : ℝ) * (2 * (Lx : ℝ) - 1) - 1) ≤
      mismatchedMaxAFSq 0 x y (2 * Lx - 1) 1 := by
  let Zx := 2 * Lx - 1
  have hZx_pos : 0 < Zx := by omega
  have hZx_le : Zx ≤ Lx + Lx - 1 := by omega
  have hl_pos : 0 < lazRankBound M Zx 1 Lx Lx :=
    lazRankBound_pos (by omega) hZx_pos Nat.zero_lt_one hLx hLx
  have hα : IsWeightVector (uniformWeight Zx) := isWeightVector_uniformWeight hZx_pos
  have hβ : IsWeightVector (uniformWeight 1) := isWeightVector_uniformWeight Nat.zero_lt_one
  have hge := frobenius_sq_weightedProd_ge 0 (Nat.zero_le Lx) x y hZx_le hα hβ hl_pos
    (fun m p u ↦ circulant_prod_diag_eq 0 rfl hLx x y m u.1 ⟨p, lt_of_lt_of_le p.2 hZx_le⟩)
  have hentry :
      ∀ m n : Fin M, ∀ p q : Fin Zx, ∀ u v : Fin 1,
        ‖((rightCirculant (dopplerSeq Lx 0 (x m) u.1)) *
          (rightCirculant (dopplerFilter Lx 0 (Nat.zero_le Lx) (y n) v.1))ᴴ)
          ⟨p, lt_of_lt_of_le p.2 hZx_le⟩ ⟨q, lt_of_lt_of_le q.2 hZx_le⟩‖ ^ 2 ≤
          if (m, p, u) = (n, q, v) then zeroDelayMaxAFSq 0 x y 1 m
          else mismatchedMaxAFSq 0 x y Zx 1 := by
    intro m n p q u v
    obtain ⟨τ, hτ1, hτ2, hpq_iff, hnorm⟩ :=
      norm_circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_matched_full hLx x y m n u.1 v.1
        ⟨p, lt_of_lt_of_le p.2 hZx_le⟩ ⟨q, lt_of_lt_of_le q.2 hZx_le⟩
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp only [sub_self] at hnorm
    rw [hnorm]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl, _⟩
      rw [hpq_iff.mp rfl]
      exact norm_sq_le_zeroDelayMaxAFSq 0 x y m (by omega) (by omega)
    · by_cases hmn : m ≠ n
      · exact norm_sq_le_mismatchedMaxAFSq_of_ne_idx 0 x y hmn hτ1 hτ2 (by omega) (by omega)
      · push Not at hmn
        subst hmn
        have hp_ne : p ≠ q := fun hpq ↦ heq (by rw [hpq])
        have hτ_ne : τ ≠ 0 := fun hτ0 ↦ hp_ne (Fin.ext (congrArg
          (Fin.val : Fin (Lx + Lx - 1) → ℕ) (hpq_iff.mpr hτ0)))
        exact norm_sq_le_mismatchedMaxAFSq_of_ne_pair 0 x y
          (fun hpair ↦ hτ_ne (congrArg Prod.fst hpair)) hτ1 hτ2 (by omega) (by omega)
  have hcomb := hge.trans
    (frobenius_sq_weightedProd_le 0 (Nat.zero_le Lx) x y hZx_le hα hβ hentry)
  have hS :
      ∑ p : Fin Zx, ∑ u : Fin 1, uniformWeight Zx p ^ 2 * uniformWeight 1 u ^ 2 =
        1 / (Zx : ℝ) := by
    simpa only [Nat.cast_one, mul_one] using uniformWeight_double_sum_sq hZx_pos Nat.zero_lt_one
  have hsum_diag :
      ‖∑ m : Fin M, aperiodicMismatchedCAF 0 x y m m 0 0‖ ^ 2 = (M : ℝ) ^ 2 := by
    simp only [h_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Complex.norm_natCast, sq]
  have hsum_term :
      (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin 1,
        (zeroDelayMaxAFSq 0 x y 1 m - mismatchedMaxAFSq 0 x y Zx 1) *
          uniformWeight Zx p ^ 2 * uniformWeight 1 u ^ 2) =
      (M : ℝ) * (1 - mismatchedMaxAFSq 0 x y Zx 1) * (1 / (Zx : ℝ)) := by
    have hinner (m : Fin M) :
        (∑ p : Fin Zx, ∑ u : Fin 1,
          (zeroDelayMaxAFSq 0 x y 1 m - mismatchedMaxAFSq 0 x y Zx 1) *
            uniformWeight Zx p ^ 2 * uniformWeight 1 u ^ 2) =
        (1 - mismatchedMaxAFSq 0 x y Zx 1) * (1 / (Zx : ℝ)) := by
      rw [zeroDelayMaxAFSq_one_eq_one_of_diag 0 x y m (h_diag m), sum_const_mul_double_sq, hS]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_diag, hsum_term] at hcomb
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hZx_ge : (1 : ℝ) ≤ (Zx : ℝ) := Nat.one_le_cast.mpr hZx_pos
  have hZx_ne : (Zx : ℝ) ≠ 0 := by linarith
  have hl_ne : (lazRankBound M Zx 1 Lx Lx : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl_pos)
  have hden_pos : 0 < (lazRankBound M Zx 1 Lx Lx : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1) :=
    mul_pos (Nat.cast_pos.mpr hl_pos) (by nlinarith)
  have hstep :
      ((M : ℝ) * (Zx : ℝ) - (lazRankBound M Zx 1 Lx Lx : ℝ)) /
        ((lazRankBound M Zx 1 Lx Lx : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1)) ≤
        mismatchedMaxAFSq 0 x y Zx 1 := by
    rw [div_le_iff₀ hden_pos]
    have hcomb_mul := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg (le_of_lt (Nat.cast_pos.mpr hl_pos)) (le_of_lt (Nat.cast_pos.mpr hZx_pos)))
    have h_lhs :
        ((M : ℝ) ^ 2 / (lazRankBound M Zx 1 Lx Lx : ℝ)) *
            ((lazRankBound M Zx 1 Lx Lx : ℝ) * (Zx : ℝ)) =
          (M : ℝ) * ((M : ℝ) * (Zx : ℝ)) := by
      field_simp [hl_ne]
    have h_rhs :
        ((M : ℝ) * (1 - mismatchedMaxAFSq 0 x y Zx 1) * (1 / (Zx : ℝ)) +
            (M : ℝ) ^ 2 * mismatchedMaxAFSq 0 x y Zx 1) *
            ((lazRankBound M Zx 1 Lx Lx : ℝ) * (Zx : ℝ)) =
          (M : ℝ) * ((lazRankBound M Zx 1 Lx Lx : ℝ) +
            mismatchedMaxAFSq 0 x y Zx 1 *
              ((lazRankBound M Zx 1 Lx Lx : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1))) := by
      field_simp [hZx_ne]
      ring
    rw [h_lhs, h_rhs] at hcomb_mul
    have hcancel := le_of_mul_le_mul_left hcomb_mul (by linarith)
    linarith
  have hspec_eq :
      ((M : ℝ) - 1) / ((M : ℝ) * (2 * (Lx : ℝ) - 1) - 1) =
        ((M : ℝ) * (Zx : ℝ) - (lazRankBound M Zx 1 Lx Lx : ℝ)) /
          ((lazRankBound M Zx 1 Lx Lx : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1)) := by
    simpa only [Nat.cast_one, mul_one, Zx] using
      (welch_bound_algebraic_specialization (by omega : 0 < M) hLx).symm
  rw [hspec_eq]
  exact hstep

/-- **Classical Welch Bound for Unimodular Sequences**: for `2 ≤ M`, `0 < Lx`, and a set `x` of
`M` unimodular sequences of length `Lx`, the maximum squared aperiodic ambiguity sidelobe over all
delays `|τ| < 2 * Lx - 1` (`τ ≠ 0`) and cross-correlations satisfies
`(M - 1) / (M * (2 * Lx - 1) - 1) ≤ maxAFSq (aperiodicCAF x) (2 * Lx - 1) 1`. -/
theorem welch_bound_matched_sequences {M Lx : ℕ} (hM : 2 ≤ M) (hLx : 0 < Lx)
    (x : Fin M → Fin Lx → ℂ)
    (hx : ∀ m : Fin M, IsUnimodularSeq (x m)) :
    ((M : ℝ) - 1) / ((M : ℝ) * (2 * (Lx : ℝ) - 1) - 1) ≤
      maxAFSq (aperiodicCAF x) (2 * Lx - 1) 1 := by
  have h_diag : ∀ m : Fin M, aperiodicMismatchedCAF 0 x x m m 0 0 = 1 := by
    intro m
    rw [aperiodicMismatchedCAF_zero_shift_self, aperiodicCAF_def]
    have hterm (l : Fin Lx) :
        aperiodicExtend (x m) ((l : ℤ) - 0) * star (x m l) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (l : ℂ) / (Lx : ℂ)) =
        ((‖x m l‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : (l : ℤ) - 0 = (l.1 : ℤ) := sub_zero _
      rw [hsub, aperiodicExtend_of_lt (x m) l.1 l.2]
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, sequenceEnergy_eq_one_of_unimodular hLx (hx m), Complex.ofReal_one]
  have hspec := welch_bound_special_case hM hLx x x h_diag
  have hφ : aperiodicMismatchedCAF 0 x x = aperiodicCAF x := by
    funext m n τ ν
    exact aperiodicMismatchedCAF_zero_shift_self x m n τ ν
  change ((M : ℝ) - 1) / ((M : ℝ) * (2 * (Lx : ℝ) - 1) - 1) ≤
    maxAFSq (aperiodicMismatchedCAF 0 x x) (2 * Lx - 1) 1 at hspec
  rw [hφ] at hspec
  exact hspec

/-- **Tan–Arlery–Rabaste–Lehmann–Ovarlez (TARLO) Correlation Lower Bound Specialization**:
setting `Zx = Lx = K` and `Zy = 1` with `β = uniformWeight 1` in the generalized lower bound
recovers the TARLO correlation lower bound for mismatched filters. -/
theorem tarlo_correlation_bound_special_case {M Lx Ly K : ℕ} (Ls : ℕ)
    (hKLx : K = Lx) (hLy : Ly = Lx + 2 * Ls) (hK : 1 ≤ K)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin K → ℝ} (hα : IsWeightVector α)
    (h_denom : 0 < (M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin K, α p ^ 2) :
    (1 / ((M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin K, α p ^ 2)) *
      (‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 /
          (lazRankBound M K 1 Lx Ly : ℝ) -
        (∑ p : Fin K, α p ^ 2) * ∑ m : Fin M, zeroDelayMaxAFSq Ls x y 1 m) ≤
      mismatchedMaxAFSq Ls x y K 1 := by
  have hM : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp at h_denom
  have hS :
      ∑ p : Fin K, ∑ u : Fin 1, α p ^ 2 * uniformWeight 1 u ^ 2 =
        ∑ p : Fin K, α p ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [uniformWeight_apply]
  have h_denom' :
      0 < (M : ℝ) ^ 2 - (M : ℝ) *
        ∑ p : Fin K, ∑ u : Fin 1, α p ^ 2 * uniformWeight 1 u ^ 2 := by
    rw [hS]
    exact h_denom
  have hgen := generalized_mismatched_af_bound Ls hLy hK (by omega) le_rfl (by omega) x y
    hα (isWeightVector_uniformWeight Nat.zero_lt_one) h_denom'
  have hC :
      (∑ m : Fin M, ∑ p : Fin K, ∑ u : Fin 1,
        zeroDelayMaxAFSq Ls x y 1 m * α p ^ 2 * uniformWeight 1 u ^ 2) =
      (∑ p : Fin K, α p ^ 2) * ∑ m : Fin M, zeroDelayMaxAFSq Ls x y 1 m := by
    have hinner (m : Fin M) :
        (∑ p : Fin K, ∑ u : Fin 1,
          zeroDelayMaxAFSq Ls x y 1 m * α p ^ 2 * uniformWeight 1 u ^ 2) =
        zeroDelayMaxAFSq Ls x y 1 m * ∑ p : Fin K, α p ^ 2 := by
      rw [sum_const_mul_double_sq, hS]
    simp_rw [hinner, ← Finset.sum_mul, mul_comm]
  rw [hS, hC] at hgen
  have hl_ne : (lazRankBound M K 1 Lx Ly : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lazRankBound_pos_of_add_ge_two M K 1 Lx Ly
      (by omega) hK Nat.zero_lt_one (by omega)))
  have hD_ne : (M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin K, α p ^ 2 ≠ 0 := ne_of_gt h_denom
  have h_alg :
      (1 / ((M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin K, α p ^ 2)) *
        (‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 /
            (lazRankBound M K 1 Lx Ly : ℝ) -
          (∑ p : Fin K, α p ^ 2) * ∑ m : Fin M, zeroDelayMaxAFSq Ls x y 1 m) =
      (1 / ((lazRankBound M K 1 Lx Ly : ℝ) *
          ((M : ℝ) ^ 2 - (M : ℝ) * ∑ p : Fin K, α p ^ 2))) *
        (‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 -
          (lazRankBound M K 1 Lx Ly : ℝ) *
            ((∑ p : Fin K, α p ^ 2) * ∑ m : Fin M, zeroDelayMaxAFSq Ls x y 1 m)) := by
    field_simp [hl_ne, hD_ne]
  rw [h_alg]
  exact hgen

end Specializations

end Papers.arxiv_2609_01112
