module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.Quaternary
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Normalization, Spectral Duality, Gray Reduction, Compression, and Jedwab–Pender Boundary

Formalization of the reduction theory, length-2 reversible witness, and Jedwab–Pender second-family
arithmetic boundary for Nikita Lebedev, *Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66,
72, and 80* (`arXiv:2609.04589`), wired directly to
`PaperLib.Combinatorics.LegendrePair.Autocorrelation` and
`PaperLib.Combinatorics.LegendrePair.Quaternary`.

## Main declarations

* Sum condition and even-length normalization: `sum_paf_eq_norm_sum`,
  `sum_paf_complex_eq_normSq_sum`, `norm_sum_add_norm_sum_eq_two`,
  `normSq_sum_add_normSq_sum_eq_two`, `even_length_normalization`
* Power-spectral equivalence and midpoint equation: `paf_eq_neg_two_iff_psd_of_paf_zero`,
  `psd_without_zero_freq_insufficient`, `qlp_iff_powerSpectralDensity`, `midpoint_dft_normalized`,
  `midpoint_equation`
* Gray map, cross-correlation symmetry, and supplementary difference families: `gray_map_bijection`,
  `gray_map_toComplex`, `gray_paf_expansion`, `gray_row_qlp_iff_general`,
  `asymmetric_four_row_counterexample`, `sym_cross_corr_eq`, `symmetric_gray_row_qlp_iff`,
  `symmetric_gray_row_sdf_iff`, `binary_paf_symm`, `four_row_paf_first_half_iff`,
  `binary_paf_diff_count`, `sdf_parameter_double_count`, `qlp_sdf_parameter_double_count`
* Gray-row even/odd sums and divisor compression: `gray_row_even_odd_sums`,
  `divisor_compression_even`, `divisor_compression_paf`, `divisor_compression_energy`,
  `divisor_compression_int_even`, `divisor_compression_int_paf`, `divisor_compression_int_energy`,
  `divisor_compression_int_bound`
* Length-2 reversible witness and Jedwab–Pender second family boundary:
  `qlp_two_reversible_witness`, `jedwab_pender_second_family_admissible_primes`,
  `jedwab_pender_second_family_fails_at_83`

## Source correspondence

* `main.tex`:
  - Section `\label{sec:reduction}` (sum condition and `\label{lem:even-normalization}`):
    `sum_paf_eq_norm_sum`, `sum_paf_complex_eq_normSq_sum`, `norm_sum_add_norm_sum_eq_two`,
    `normSq_sum_add_normSq_sum_eq_two`, `even_length_normalization`.
  - Power-spectral equivalence `\eqref{eq:psd-total}` and zero-frequency sharpness:
    `paf_eq_neg_two_iff_psd_of_paf_zero`, `psd_without_zero_freq_insufficient`,
    `qlp_iff_powerSpectralDensity`.
  - Midpoint DFT and Diophantine equation `\eqref{eq:midpoint}`: `midpoint_dft_normalized`,
    `midpoint_equation`.
  - Gray map `\eqref{eq:gray}` and PAF expansion `\eqref{eq:gray-paf}`: `gray_map_bijection`,
    `gray_map_toComplex`, `gray_paf_expansion`, `gray_row_qlp_iff_general`,
    `asymmetric_four_row_counterexample`.
  - Lemma `\label{lem:sym-cross}`: `sym_cross_corr_eq`.
  - Proposition `\label{prop:gray-sds}`, `\eqref{eq:binary-four-sum}`, half-shift reduction,
    negative-support difference counts, and reversible SDF parameters:
    `symmetric_gray_row_qlp_iff`, `symmetric_gray_row_sdf_iff`, `binary_paf_symm`,
    `four_row_paf_first_half_iff`, `binary_paf_diff_count`, `sdf_parameter_double_count`,
    `qlp_sdf_parameter_double_count`.
  - Section `\label{sec:searches}` (Gray-row even/odd sums and divisor compression):
    `gray_row_even_odd_sums`, `divisor_compression_even`, `divisor_compression_paf`,
    `divisor_compression_energy`, `divisor_compression_int_even`, `divisor_compression_int_paf`,
    `divisor_compression_int_energy`, `divisor_compression_int_bound`.
  - Section `\label{sec:structure}` (length-2 reversible representative):
    `qlp_two_reversible_witness`.
  - Section `\label{sec:known}` (Jedwab–Pender second family applicability boundary):
    `jedwab_pender_second_family_admissible_primes`, `jedwab_pender_second_family_fails_at_83`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

/-! ### Sum Condition and Even-Length Normalization -/

section Normalization

/-- Total periodic autocorrelation sum identity over `ZMod ℓ` for Gaussian-integer sequences:
$\sum_k \mathrm{PAF}(X, k) = N(\sum_j X_j)$. -/
theorem sum_paf_eq_norm_sum {ℓ : ℕ} [NeZero ℓ] (X : ZMod ℓ → GaussianInt) :
    ∑ k : ZMod ℓ, Function.periodicAutocorr X k = ((∑ j : ZMod ℓ, X j).norm : GaussianInt) := by
  rw [Function.sum_periodicAutocorr, Zsqrtd.norm_eq_mul_conj]

/-- Total periodic autocorrelation sum identity over `ZMod ℓ` for complex sequences:
$\sum_k \mathrm{PAF}(X, k) = |\sum_j X_j|^2$. -/
theorem sum_paf_complex_eq_normSq_sum {ℓ : ℕ} [NeZero ℓ] (X : ZMod ℓ → ℂ) :
    ∑ k : ZMod ℓ, Function.periodicAutocorr X k = (Complex.normSq (∑ j : ZMod ℓ, X j) : ℂ) := by
  rw [Function.sum_periodicAutocorr, Complex.star_def, Complex.mul_conj]

/-- Gaussian-integer sum-norm condition for a quaternary Legendre pair:
$N(\sum_j A_j) + N(\sum_j B_j) = 2$. -/
theorem norm_sum_add_norm_sum_eq_two {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    (h : ZMod.IsQuaternaryLegendrePair A B) :
    (∑ j : ZMod ℓ, A j).norm + (∑ j : ZMod ℓ, B j).norm = 2 :=
  h.norm_sum_add_norm_sum

/-- Complex squared-modulus sum condition for a quaternary Legendre pair:
$|\sum_j A_j|^2 + |\sum_j B_j|^2 = 2$. -/
theorem normSq_sum_add_normSq_sum_eq_two {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    (h : ZMod.IsQuaternaryLegendrePair A B) :
    Complex.normSq (∑ j : ZMod ℓ, (A j : ℂ)) + Complex.normSq (∑ j : ZMod ℓ, (B j : ℂ)) = 2 :=
  h.normSq_sum_add_normSq_sum

/-- Kotsireas–Winterhof even-length normalization: every even-length quaternary Legendre pair is
`ZMod.QLPEquiv`-equivalent to one satisfying `∑ j, A' j = 0` and `∑ j, B' j = ⟨1, 1⟩`. -/
theorem even_length_normalization {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    (h : ZMod.IsQuaternaryLegendrePair A B) (heven : Even ℓ) :
    ∃ A' B', ZMod.QLPEquiv (A, B) (A', B') ∧ ZMod.IsQuaternaryLegendrePair A' B' ∧
      (∑ j : ZMod ℓ, A' j) = 0 ∧ (∑ j : ZMod ℓ, B' j) = ⟨1, 1⟩ :=
  h.exists_qlpEquiv_normalized_even heven

end Normalization

/-! ### Power-Spectral Equivalence and Midpoint Equation -/

section SpectralAndMidpoint

/-- Power-spectral equivalence for complex sequences satisfying the zero-shift total
`PAF(Ac, 0) + PAF(Bc, 0) = 2 * ℓ`: constant `-2` off-origin autocorrelation holds iff the
zero-frequency sum condition and `PSD(Ac, s) + PSD(Bc, s) = 2 * ℓ + 2` (`s ≠ 0`) hold. -/
theorem paf_eq_neg_two_iff_psd_of_paf_zero {ℓ : ℕ} [NeZero ℓ] {Ac Bc : ZMod ℓ → ℂ}
    (h0 : Function.periodicAutocorr Ac 0 + Function.periodicAutocorr Bc 0 = 2 * (ℓ : ℂ)) :
    (∀ k : ZMod ℓ, k ≠ 0 →
      Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k = -2) ↔
      Complex.normSq (∑ j : ZMod ℓ, Ac j) + Complex.normSq (∑ j : ZMod ℓ, Bc j) = 2 ∧
        ∀ s : ZMod ℓ, s ≠ 0 →
          ZMod.powerSpectralDensity Ac s + ZMod.powerSpectralDensity Bc s = 2 * (ℓ : ℝ) + 2 :=
  ZMod.periodicAutocorr_add_eq_neg_two_iff_powerSpectralDensity h0

/-- Insufficiency of nonzero-frequency PSD constancy alone on `ZMod ℓ` (`ℓ ≥ 2`) without the
zero-frequency constraint. -/
theorem psd_without_zero_freq_insufficient {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) :
    ∃ Ac Bc : ZMod ℓ → ℂ,
      (∀ s : ZMod ℓ, s ≠ 0 →
        ZMod.powerSpectralDensity Ac s + ZMod.powerSpectralDensity Bc s = 2 * (ℓ : ℝ) + 2) ∧
        ∃ k : ZMod ℓ, k ≠ 0 ∧
          Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k ≠ -2 :=
  ZMod.exists_complex_psd_eq_without_paf_eq hℓ

/-- Spectral characterization of quaternary Legendre pairs: unitary sequences `(A, B)` form a qLP
iff `PSD(A, s) + PSD(B, s) = 2 * ℓ + 2` for every nonzero frequency `s ≠ 0`. -/
theorem qlp_iff_powerSpectralDensity {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    (hA : ∀ j, A j ∈ unitary GaussianInt) (hB : ∀ j, B j ∈ unitary GaussianInt) :
    ZMod.IsQuaternaryLegendrePair A B ↔
      ∀ s : ZMod ℓ, s ≠ 0 →
        ZMod.powerSpectralDensity (fun j ↦ (A j : ℂ)) s +
          ZMod.powerSpectralDensity (fun j ↦ (B j : ℂ)) s = 2 * (ℓ : ℝ) + 2 :=
  ZMod.isQuaternaryLegendrePair_iff_powerSpectralDensity hA hB

/-- Midpoint DFT evaluations at frequency `m` for a normalized even-length pair on `ZMod (2 * m)`
in terms of the even-index sums `ZMod.evenIndexSum m A` and `ZMod.evenIndexSum m B`. -/
theorem midpoint_dft_normalized {m : ℕ} [NeZero m] {A B : ZMod (2 * m) → GaussianInt}
    (hA0 : (∑ j : ZMod (2 * m), A j) = 0) (hB0 : (∑ j : ZMod (2 * m), B j) = ⟨1, 1⟩) :
    ZMod.posDFT (fun j ↦ (A j : ℂ)) (m : ZMod (2 * m)) =
        2 * ((ZMod.evenIndexSum m A : GaussianInt) : ℂ) ∧
      ZMod.posDFT (fun j ↦ (B j : ℂ)) (m : ZMod (2 * m)) =
        2 * ((ZMod.evenIndexSum m B : GaussianInt) : ℂ) - (1 + Complex.I) :=
  ⟨ZMod.posDFT_midpoint_of_sum_eq_zero hA0, ZMod.posDFT_midpoint_of_sum_eq_one_add_I hB0⟩

/-- Exact midpoint quadratic Diophantine equation
$4(a_r^2 + a_i^2) + (2b_r - 1)^2 + (2b_i - 1)^2 = 4m + 2$ for a normalized even-length qLP on
`ZMod (2 * m)`. -/
theorem midpoint_equation {m : ℕ} [NeZero m] {A B : ZMod (2 * m) → GaussianInt}
    (h : ZMod.IsQuaternaryLegendrePair A B) (hA0 : (∑ j : ZMod (2 * m), A j) = 0)
    (hB0 : (∑ j : ZMod (2 * m), B j) = ⟨1, 1⟩) :
    4 * ((ZMod.evenIndexSum m A).re ^ 2 + (ZMod.evenIndexSum m A).im ^ 2) +
        (2 * (ZMod.evenIndexSum m B).re - 1) ^ 2 + (2 * (ZMod.evenIndexSum m B).im - 1) ^ 2 =
      2 * (2 * (m : ℤ)) + 2 :=
  h.midpoint_diophantine_eq hA0 hB0

end SpectralAndMidpoint

/-! ### Gray Map, Cross-Correlation Symmetry, and Supplementary Difference Families -/

section GrayAndSDF

/-- Bijection between pairs of `{1, -1}`-valued sequences on `ZMod ℓ` and
`unitary GaussianInt`-valued sequences via `ZMod.ofSignPairSeq` and
`(ZMod.grayRowPos, ZMod.grayRowNeg)`. -/
theorem gray_map_bijection {ℓ : ℕ} :
    (∀ {p q : ZMod ℓ → ℤ}, (∀ j, p j = 1 ∨ p j = -1) → (∀ j, q j = 1 ∨ q j = -1) →
      (∀ j, ZMod.ofSignPairSeq p q j ∈ unitary GaussianInt) ∧
        ZMod.grayRowPos (ZMod.ofSignPairSeq p q) = p ∧
        ZMod.grayRowNeg (ZMod.ofSignPairSeq p q) = q) ∧
    (∀ {X : ZMod ℓ → GaussianInt}, (∀ j, X j ∈ unitary GaussianInt) →
      (∀ j, ZMod.grayRowPos X j = 1 ∨ ZMod.grayRowPos X j = -1) ∧
        (∀ j, ZMod.grayRowNeg X j = 1 ∨ ZMod.grayRowNeg X j = -1) ∧
        ZMod.ofSignPairSeq (ZMod.grayRowPos X) (ZMod.grayRowNeg X) = X) :=
  ⟨fun hp hq ↦ ⟨ZMod.ofSignPairSeq_mem_unitary hp hq,
      ZMod.grayRowPos_ofSignPairSeq hp hq, ZMod.grayRowNeg_ofSignPairSeq hp hq⟩,
   fun hX ↦ ⟨ZMod.grayRowPos_eq_one_or_neg_one hX,
      ZMod.grayRowNeg_eq_one_or_neg_one hX, ZMod.ofSignPairSeq_grayRow hX⟩⟩

/-- Complex formula $\frac{p_j + q_j}{2} + i \frac{p_j - q_j}{2}$ for `ZMod.ofSignPairSeq`. -/
theorem gray_map_toComplex {ℓ : ℕ} {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) (j : ZMod ℓ) :
    ((ZMod.ofSignPairSeq p q j : GaussianInt) : ℂ) =
      ((p j + q j : ℂ) / 2) + Complex.I * ((p j - q j : ℂ) / 2) := by
  simpa only [ZMod.ofSignPairSeq_apply] using GaussianInt.toComplex_ofSignPair (hp j) (hq j)

/-- Periodic autocorrelation expansion of a Gray sequence `ZMod.ofSignPairSeq p q` in `ℂ`. -/
theorem gray_paf_expansion {ℓ : ℕ} [NeZero ℓ] {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) (k : ZMod ℓ) :
    ((Function.periodicAutocorr (ZMod.ofSignPairSeq p q) k : GaussianInt) : ℂ) =
      (((Function.periodicAutocorr p k + Function.periodicAutocorr q k : ℤ) : ℂ) / 2) +
        (Complex.I / 2) *
          ((Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k : ℤ) : ℂ) :=
  ZMod.toComplex_periodicAutocorr_ofSignPairSeq hp hq k

/-- General binary four-row criterion for a Gray pair `(ofSignPairSeq p q, ofSignPairSeq r s)` to
be a quaternary Legendre pair, combining four-row PAF sum `-4` and vanishing skew cross-term. -/
theorem gray_row_qlp_iff_general {ℓ : ℕ} [NeZero ℓ] {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    ZMod.IsQuaternaryLegendrePair (ZMod.ofSignPairSeq p q) (ZMod.ofSignPairSeq r s) ↔
      ∀ k : ZMod ℓ, k ≠ 0 →
        Function.periodicAutocorr p k + Function.periodicAutocorr q k +
            Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4 ∧
          Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k +
            Function.periodicCrossCorr r s k - Function.periodicCrossCorr s r k = 0 :=
  ZMod.isQuaternaryLegendrePair_ofSignPairSeq_iff hp hq hr hs

/-- Asymmetric four-row counterexample on `ZMod 3`: four `{1, -1}` sequences whose autocorrelations
sum to `-4` at all nonzero shifts yet whose cross-correlation condition fails. -/
theorem asymmetric_four_row_counterexample :
    ∃ p q r s : ZMod 3 → ℤ,
      (∀ j, p j = 1 ∨ p j = -1) ∧ (∀ j, q j = 1 ∨ q j = -1) ∧
        (∀ j, r j = 1 ∨ r j = -1) ∧ (∀ j, s j = 1 ∨ s j = -1) ∧
        (∀ k : ZMod 3, k ≠ 0 →
          Function.periodicAutocorr p k + Function.periodicAutocorr q k +
            Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4) ∧
        (∃ k : ZMod 3, k ≠ 0 ∧
          Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k +
            Function.periodicCrossCorr r s k - Function.periodicCrossCorr s r k ≠ 0) ∧
        ¬ ZMod.IsQuaternaryLegendrePair (ZMod.ofSignPairSeq p q) (ZMod.ofSignPairSeq r s) :=
  ZMod.exists_asymmetric_four_row_paf_not_qlp

/-- Reflection symmetry of periodic cross-correlation under trivial involution:
if `x` and `y` are `Function.Even`, then `C_{x, y}(k) = C_{y, x}(k)`. -/
theorem sym_cross_corr_eq {G : Type*} [AddCommGroup G] [Fintype G]
    {R : Type*} [CommSemiring R] [StarRing R] [TrivialStar R]
    {x y : G → R} (hx : Function.Even x) (hy : Function.Even y) (k : G) :
    Function.periodicCrossCorr x y k = Function.periodicCrossCorr y x k :=
  hx.periodicCrossCorr_comm hy k

/-- Symmetric Gray-row equivalence: for reflection-invariant `{1, -1}` rows `p, q, r, s`,
`(ofSignPairSeq p q, ofSignPairSeq r s)` is a qLP iff
`PAF(p, k) + PAF(q, k) + PAF(r, k) + PAF(s, k) = -4` for all `k ≠ 0`. -/
theorem symmetric_gray_row_qlp_iff {ℓ : ℕ} [NeZero ℓ] {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s) :
    ZMod.IsQuaternaryLegendrePair (ZMod.ofSignPairSeq p q) (ZMod.ofSignPairSeq r s) ↔
      ∀ k : ZMod ℓ, k ≠ 0 →
        Function.periodicAutocorr p k + Function.periodicAutocorr q k +
          Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4 :=
  ZMod.isQuaternaryLegendrePair_ofSignPairSeq_iff_of_even hp hq hr hs hep heq her hes

/-- Unnormalized supplementary difference family equivalence for symmetric `{1, -1}` Gray rows on
`ZMod ℓ` (`2 ≤ ℓ`). -/
theorem symmetric_gray_row_unnormalized_sdf_iff {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s) :
    ZMod.IsQuaternaryLegendrePair (ZMod.ofSignPairSeq p q) (ZMod.ofSignPairSeq r s) ↔
      ∃ lam : ℕ,
        #(Finset.negSupportFinset p) + #(Finset.negSupportFinset q) +
            #(Finset.negSupportFinset r) + #(Finset.negSupportFinset s) = ℓ + 1 + lam ∧
          Finset.IsSupplementaryDifferenceFamily
            ![Finset.negSupportFinset p, Finset.negSupportFinset q,
              Finset.negSupportFinset r, Finset.negSupportFinset s]
            ![#(Finset.negSupportFinset p), #(Finset.negSupportFinset q),
              #(Finset.negSupportFinset r), #(Finset.negSupportFinset s)]
            lam :=
  ZMod.isQuaternaryLegendrePair_even_iff_exists_sdf hℓ hp hq hr hs hep heq her hes

/-- Equivalence between normalized symmetric Gray-row quaternary Legendre pairs on `ZMod (2 * n)`
and reversible `(2n; (n, n, n - 1, n); 2n - 2)`-supplementary difference families formed by the
four negative-support sets `(D_p, D_q, D_r, D_s)`. -/
theorem symmetric_gray_row_sdf_iff {n : ℕ} [NeZero n] {p q r s : ZMod (2 * n) → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s) :
    (ZMod.IsQuaternaryLegendrePair (ZMod.ofSignPairSeq p q) (ZMod.ofSignPairSeq r s) ∧
      (∑ j : ZMod (2 * n), ZMod.ofSignPairSeq p q j) = 0 ∧
      (∑ j : ZMod (2 * n), ZMod.ofSignPairSeq r s j) = ⟨1, 1⟩) ↔
      Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset p, Finset.negSupportFinset q,
          Finset.negSupportFinset r, Finset.negSupportFinset s]
        ![n, n, n - 1, n] (2 * n - 2) ∧
        (Finset.negSupportFinset p).IsNegClosed ∧
        (Finset.negSupportFinset q).IsNegClosed ∧
        (Finset.negSupportFinset r).IsNegClosed ∧
        (Finset.negSupportFinset s).IsNegClosed := by
  have hrev :
      (Finset.negSupportFinset p).IsNegClosed ∧ (Finset.negSupportFinset q).IsNegClosed ∧
        (Finset.negSupportFinset r).IsNegClosed ∧ (Finset.negSupportFinset s).IsNegClosed :=
    ⟨(Finset.isNegClosed_negSupportFinset_iff hp).mpr hep,
      (Finset.isNegClosed_negSupportFinset_iff hq).mpr heq,
      (Finset.isNegClosed_negSupportFinset_iff hr).mpr her,
      (Finset.isNegClosed_negSupportFinset_iff hs).mpr hes⟩
  rw [ZMod.isQuaternaryLegendrePair_normalized_iff_isSupplementaryDifferenceFamily
    hp hq hr hs hep heq her hes]
  exact ⟨fun hsdf ↦ ⟨hsdf, hrev⟩, And.left⟩

/-- Shift-negation symmetry of periodic autocorrelation under trivial involution:
$\mathrm{PAF}(x, -k) = \mathrm{PAF}(x, k)$. -/
theorem binary_paf_symm {G : Type*} [AddCommGroup G] [Fintype G]
    {R : Type*} [CommSemiring R] [StarRing R] [TrivialStar R] (x : G → R) (k : G) :
    Function.periodicAutocorr x (-k) = Function.periodicAutocorr x k :=
  Function.periodicAutocorr_neg_of_trivialStar x k

/-- On `ZMod (2 * m)`, checking the four-row binary autocorrelation sum `-4` at the first `m`
shifts `1 ≤ k.val ≤ m` suffices for all nonzero shifts `k ≠ 0`. -/
theorem four_row_paf_first_half_iff {m : ℕ} [NeZero m] (p q r s : ZMod (2 * m) → ℤ) :
    (∀ k : ZMod (2 * m), k ≠ 0 →
      Function.periodicAutocorr p k + Function.periodicAutocorr q k +
        Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4) ↔
      ∀ k : ZMod (2 * m), 1 ≤ k.val → k.val ≤ m →
        Function.periodicAutocorr p k + Function.periodicAutocorr q k +
          Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4 := by
  constructor
  · intro h k hk1 _
    exact h k fun h0 ↦ by rw [h0, ZMod.val_zero] at hk1; omega
  · intro h k hk
    by_cases hle : k.val ≤ m
    · exact h k (Nat.pos_of_ne_zero fun hv ↦ hk ((ZMod.val_eq_zero k).mp hv)) hle
    · have hklt := k.val_lt
      have hnegval : (-k).val = 2 * m - k.val := by simp [ZMod.neg_val, hk]
      have h1 : 1 ≤ (-k).val := by omega
      have h2 : (-k).val ≤ m := by omega
      have hneg := h (-k) h1 h2
      rwa [binary_paf_symm p k, binary_paf_symm q k,
        binary_paf_symm r k, binary_paf_symm s k] at hneg

/-- Binary periodic autocorrelation formula via negative-support difference counts on `ZMod ℓ`:
$\mathrm{PAF}(x, k) = \ell - 4 |X| + 4 N_X(k)$. -/
theorem binary_paf_diff_count {ℓ : ℕ} [NeZero ℓ] {x : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (k : ZMod ℓ) :
    Function.periodicAutocorr x k =
      (ℓ : ℤ) - 4 * (#(Finset.negSupportFinset x) : ℤ) +
        4 * (Finset.addDiffCount (Finset.negSupportFinset x)
          (Finset.negSupportFinset x) k : ℤ) := by
  simpa only [ZMod.card] using Finset.periodicAutocorr_eq_of_sign hx k

/-- Parameter double-counting identity for any supplementary difference family:
$\sum_i \kappa(i)(\kappa(i) - 1) = \lambda (|G| - 1)$. -/
theorem sdf_parameter_double_count {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ}
    (hB : Finset.IsSupplementaryDifferenceFamily B κ lam) :
    ∑ i : ι, κ i * (κ i - 1) = lam * (Fintype.card G - 1) :=
  hB.sum_mul_sub_one_eq

/-- Arithmetic parameter consistency for the `(2n; (n, n, n - 1, n); 2n - 2)` supplementary
difference family (`1 ≤ n`). -/
theorem qlp_sdf_parameter_double_count {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin 4, ![n, n, n - 1, n] i * (![n, n, n - 1, n] i - 1) =
      (2 * n - 2) * (2 * n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      have h3 : 2 * (m + 1 + 1) - 2 = 2 * m + 2 := by omega
      have h4 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]
      ring

end GrayAndSDF

/-! ### Search Gray-Row Sums and Divisor Compression -/

section SearchReduction

/-- Even-index and odd-index sums of all four Gray rows determined by `ZMod.evenIndexSum m A` and
`ZMod.evenIndexSum m B` under the even-length normalization `∑ j, A j = 0` and
`∑ j, B j = ⟨1, 1⟩`. -/
theorem gray_row_even_odd_sums {m : ℕ} [NeZero m] {A B : ZMod (2 * m) → GaussianInt}
    (hA0 : (∑ j : ZMod (2 * m), A j) = 0) (hB0 : (∑ j : ZMod (2 * m), B j) = ⟨1, 1⟩) :
    (ZMod.evenIndexSum m (ZMod.grayRowPos A), ZMod.oddIndexSum m (ZMod.grayRowPos A)) =
        ((ZMod.evenIndexSum m A).re + (ZMod.evenIndexSum m A).im,
          -(ZMod.evenIndexSum m A).re - (ZMod.evenIndexSum m A).im) ∧
      (ZMod.evenIndexSum m (ZMod.grayRowNeg A), ZMod.oddIndexSum m (ZMod.grayRowNeg A)) =
        ((ZMod.evenIndexSum m A).re - (ZMod.evenIndexSum m A).im,
          -(ZMod.evenIndexSum m A).re + (ZMod.evenIndexSum m A).im) ∧
      (ZMod.evenIndexSum m (ZMod.grayRowPos B), ZMod.oddIndexSum m (ZMod.grayRowPos B)) =
        ((ZMod.evenIndexSum m B).re + (ZMod.evenIndexSum m B).im,
          2 - (ZMod.evenIndexSum m B).re - (ZMod.evenIndexSum m B).im) ∧
      (ZMod.evenIndexSum m (ZMod.grayRowNeg B), ZMod.oddIndexSum m (ZMod.grayRowNeg B)) =
        ((ZMod.evenIndexSum m B).re - (ZMod.evenIndexSum m B).im,
          -(ZMod.evenIndexSum m B).re + (ZMod.evenIndexSum m B).im) :=
  ⟨ZMod.evenIndexSum_oddIndexSum_grayRowPos_of_sum_eq_zero hA0,
    ZMod.evenIndexSum_oddIndexSum_grayRowNeg_of_sum_eq_zero hA0,
    ZMod.evenIndexSum_oddIndexSum_grayRowPos_of_sum_eq_one_add_I hB0,
    ZMod.evenIndexSum_oddIndexSum_grayRowNeg_of_sum_eq_one_add_I hB0⟩

/-- Rational half-compression `ZMod.halfCompress` preserves reflection invariance
(`Function.Even`). -/
theorem divisor_compression_even {ℓ d : ℕ} [NeZero ℓ] (hd : d ∣ ℓ) {x : ZMod ℓ → ℤ}
    (hx : Function.Even x) :
    Function.Even (ZMod.halfCompress hd x) :=
  ZMod.even_halfCompress hd hx

/-- Off-origin four-row rational compression identity on `ZMod (ℓ / d)`: combined nonzero PAF
compresses from `-4` to `-d` in `ℚ`. -/
theorem divisor_compression_paf {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)] (hd : d ∣ ℓ)
    {p q r s : ZMod ℓ → ℤ}
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4)
    {k : ZMod (ℓ / d)} (hk : k ≠ 0) :
    Function.periodicAutocorr (ZMod.halfCompress hd p) k +
      Function.periodicAutocorr (ZMod.halfCompress hd q) k +
      Function.periodicAutocorr (ZMod.halfCompress hd r) k +
      Function.periodicAutocorr (ZMod.halfCompress hd s) k = -(d : ℚ) :=
  ZMod.sum_periodicAutocorr_halfCompress_eq_neg_div hd hpaf hk

/-- Combined squared-entry energy `ℓ - d + 1` of the four rational compressed rows on
`ZMod (ℓ / d)`. -/
theorem divisor_compression_energy {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)] (hd : d ∣ ℓ)
    {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4) :
    (∑ m : ZMod (ℓ / d),
      (ZMod.halfCompress hd p m ^ 2 + ZMod.halfCompress hd q m ^ 2 +
        ZMod.halfCompress hd r m ^ 2 + ZMod.halfCompress hd s m ^ 2)) =
      (ℓ : ℚ) - (d : ℚ) + 1 :=
  ZMod.sum_sq_halfCompress_eq hd hp hq hr hs hpaf

/-- Integer half-compression `ZMod.halfIntCompress` preserves reflection invariance
(`Function.Even`). -/
theorem divisor_compression_int_even {ℓ d : ℕ} [NeZero ℓ] (hd : d ∣ ℓ) {x : ZMod ℓ → ℤ}
    (hx : Function.Even x) :
    Function.Even (ZMod.halfIntCompress hd x) :=
  ZMod.even_halfIntCompress hd hx

/-- Off-origin four-row integer compression identity when `d` is even: combined nonzero PAF
compresses from `-4` to `-d` in `ℤ`. -/
theorem divisor_compression_int_paf {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)] (hd : d ∣ ℓ)
    (hd_even : Even d) {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4)
    {k : ZMod (ℓ / d)} (hk : k ≠ 0) :
    Function.periodicAutocorr (ZMod.halfIntCompress hd p) k +
      Function.periodicAutocorr (ZMod.halfIntCompress hd q) k +
      Function.periodicAutocorr (ZMod.halfIntCompress hd r) k +
      Function.periodicAutocorr (ZMod.halfIntCompress hd s) k = -(d : ℤ) :=
  ZMod.sum_periodicAutocorr_halfIntCompress_eq_neg hd hd_even hp hq hr hs hpaf hk

/-- Combined squared-entry energy `ℓ - d + 1` of the four integer compressed rows on `ZMod (ℓ / d)`
when `d` is even. -/
theorem divisor_compression_int_energy {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)] (hd : d ∣ ℓ)
    (hd_even : Even d) {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4) :
    (∑ m : ZMod (ℓ / d),
      (ZMod.halfIntCompress hd p m ^ 2 + ZMod.halfIntCompress hd q m ^ 2 +
        ZMod.halfIntCompress hd r m ^ 2 + ZMod.halfIntCompress hd s m ^ 2)) =
      (ℓ : ℤ) - (d : ℤ) + 1 :=
  ZMod.sum_sq_halfIntCompress_eq hd hd_even hp hq hr hs hpaf

/-- Alphabet bound `|ZMod.halfIntCompress hd x m| ≤ d / 2` for an even divisor `d ∣ ℓ` and
`{1, -1}`-valued sequence `x`. -/
theorem divisor_compression_int_bound {ℓ d : ℕ} [NeZero ℓ] (hd : d ∣ ℓ) (hd_even : Even d)
    {x : ZMod ℓ → ℤ} (hx : ∀ j, x j = 1 ∨ x j = -1) (m : ZMod (ℓ / d)) :
    |ZMod.halfIntCompress hd x m| ≤ (d : ℤ) / 2 :=
  ZMod.abs_halfIntCompress_le hd hd_even hx m

end SearchReduction

/-! ### Length-2 Reversible Witness and Jedwab–Pender Boundary -/

section WitnessAndBoundary

/-- `(ZMod.qlpTwoA, ZMod.qlpTwoB)` is a normalized reversible quaternary Legendre pair of length
`2`: it satisfies the qLP condition, `∑ j, A j = 0`, `∑ j, B j = ⟨1, 1⟩`, and reflection
invariance of all four inverse Gray rows. -/
theorem qlp_two_reversible_witness :
    ZMod.IsQuaternaryLegendrePair ZMod.qlpTwoA ZMod.qlpTwoB ∧
      (∑ j : ZMod 2, ZMod.qlpTwoA j) = 0 ∧
      (∑ j : ZMod 2, ZMod.qlpTwoB j) = ⟨1, 1⟩ ∧
      Function.Even (ZMod.grayRowPos ZMod.qlpTwoA) ∧
      Function.Even (ZMod.grayRowNeg ZMod.qlpTwoA) ∧
      Function.Even (ZMod.grayRowPos ZMod.qlpTwoB) ∧
      Function.Even (ZMod.grayRowNeg ZMod.qlpTwoB) :=
  ⟨ZMod.isQuaternaryLegendrePair_two, ZMod.sum_qlpTwoA, ZMod.sum_qlpTwoB,
    ZMod.even_grayRowPos_qlpTwoA, ZMod.even_grayRowNeg_qlpTwoA,
    ZMod.even_grayRowPos_qlpTwoB, ZMod.even_grayRowNeg_qlpTwoB⟩

private lemma not_isPrimePow_of_two_primes {n : ℕ} (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsPrimePow n := by
  intro hn
  rw [isPrimePow_nat_iff n] at hn
  obtain ⟨r, _, hr, _, rfl⟩ := hn
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqn)
  exact hpq (hpr.trans hqr.symm)

private lemma prime_pow_witness {n : ℕ} (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hpk : p ^ k = n) :
    IsPrimePow n :=
  (isPrimePow_nat_iff n).mpr ⟨p, k, hp, hk, hpk⟩

private def isSmallOddCoprimeTarget (n : ℕ) : Bool :=
  n == 11 || n == 13 || n == 17 || n == 19 || n == 23 || n == 29 || n == 31 || n == 37 ||
    n == 41 || n == 43 || n == 47 || n == 53 || n == 59 || n == 61 || n == 67 || n == 71 ||
    n == 73 || n == 79

private def smallOddCoprimeOk : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if n % 2 == 1 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n != 0 && n != 1 then
      isSmallOddCoprimeTarget n else true) && smallOddCoprimeOk n

private lemma smallOddCoprimeOk_sound : ∀ N n : ℕ, smallOddCoprimeOk N = true → n < N →
    n % 2 = 1 → n % 3 ≠ 0 → n % 5 ≠ 0 → n % 7 ≠ 0 → n ≠ 0 → n ≠ 1 →
    isSmallOddCoprimeTarget n = true := by
  intro N
  induction N with
  | zero => intro _ _ hlt; omega
  | succ N ih =>
    intro n hok hlt h2 h3 h5 h7 h0 h1
    simp only [smallOddCoprimeOk, Bool.and_eq_true] at hok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
    · exact ih n hok.2 h h2 h3 h5 h7 h0 h1
    · have h1' := hok.1
      split_ifs at h1' with hcond
      · exact h1'
      · simp [h2, h3, h5, h7, h0, h1] at hcond

/-- Exact applicability characterization of the Jedwab–Pender second family below `83`: for every
odd prime `p < 83`, `2 * p - 1` is a prime power if and only if
`p ∈ {3, 5, 7, 13, 19, 31, 37, 41, 61, 79}`. -/
theorem jedwab_pender_second_family_admissible_primes :
    ∀ p : ℕ, p.Prime → Odd p → p < 83 →
      (IsPrimePow (2 * p - 1) ↔
        p ∈ ({3, 5, 7, 13, 19, 31, 37, 41, 61, 79} : Finset ℕ)) := by
  intro p hp hodd hlt
  constructor
  · intro hpow
    by_cases hp3 : p = 3
    · subst hp3; decide
    by_cases hp5 : p = 5
    · subst hp5; decide
    by_cases hp7 : p = 7
    · subst hp7; decide
    have hmod3 : p % 3 ≠ 0 := fun h3 ↦ hp3
      ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h3)).symm
    have hmod5 : p % 5 ≠ 0 := fun h5 ↦ hp5
      ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h5)).symm
    have hmod7 : p % 7 ≠ 0 := fun h7 ↦ hp7
      ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h7)).symm
    have htarg := smallOddCoprimeOk_sound 83 p rfl hlt (Nat.odd_iff.mp hodd)
      hmod3 hmod5 hmod7 hp.ne_zero hp.ne_one
    simp only [isSmallOddCoprimeTarget, Bool.or_eq_true, beq_iff_eq, or_assoc] at htarg
    rcases htarg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 7 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · decide
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 11 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · decide
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 5 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 19 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · decide
    · decide
    · decide
    · exact absurd hpow (not_isPrimePow_of_two_primes 5 17 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 31 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 5 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 13 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · decide
    · exact absurd hpow (not_isPrimePow_of_two_primes 7 19 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · exact absurd hpow (not_isPrimePow_of_two_primes 3 47 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · exact absurd hpow (not_isPrimePow_of_two_primes 5 29 (by decide) (by decide)
        (by decide) (by decide) (by decide))
    · decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : Nat.Prime 5).isPrimePow
    · exact prime_pow_witness 3 2 (by decide) (by omega) (by norm_num)
    · exact (by decide : Nat.Prime 13).isPrimePow
    · exact prime_pow_witness 5 2 (by decide) (by omega) (by norm_num)
    · exact (by decide : Nat.Prime 37).isPrimePow
    · exact (by decide : Nat.Prime 61).isPrimePow
    · exact (by decide : Nat.Prime 73).isPrimePow
    · exact prime_pow_witness 3 4 (by decide) (by omega) (by norm_num)
    · exact prime_pow_witness 11 2 (by decide) (by omega) (by norm_num)
    · exact (by decide : Nat.Prime 157).isPrimePow

/-- First failure of the Jedwab–Pender second family arithmetic condition at odd prime `83`
(length `166`), where `2 * 83 - 1 = 165 = 3 * 5 * 11` is not a prime power. -/
theorem jedwab_pender_second_family_fails_at_83 :
    Nat.Prime 83 ∧ ¬ IsPrimePow (2 * 83 - 1) :=
  ⟨by decide, not_isPrimePow_of_two_primes 3 5 (by decide) (by decide)
    (by decide) (by decide) (by decide)⟩

end WitnessAndBoundary

end Papers.arxiv_2609_04589
