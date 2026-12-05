module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, Lijie Wang, "The Narayana
   transformation", arXiv:2607.01572, https://arxiv.org/abs/2607.01572v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01572.NarayanaPolynomials
public import PaperLib.Analysis.Interlacing.PochhammerTransform
public import PaperLib.Analysis.Interlacing.RectConvolution

/-!
# The Generalized Narayana Transformation and Rectangular Additive Convolution

Formalizes the generalized Narayana basis transformation $\mathcal{T}_{N_m}$ and the proof of
Theorem 1.1 and Corollary 1.2 from Sections 1 and 2 of Jianxi Mao and Lijie Wang, *The Narayana
transformation* (`arXiv:2607.01572`), using Gribinski--Marcus rectangular additive convolution,
together with a concrete intended-domain witness and the quadratic counterexample showing that the
nonnegative-coefficients hypothesis cannot be omitted.

## Main declarations

- `narayanaTransform`, `narayanaTransform_def`, `narayanaTransform_apply`,
  `narayanaTransform_X_pow`, `narayanaTransform_one_eq`, `narayanaTransform_zero_eq`.
- `gribinski_marcus_rectAddConv`, `isNonposRealRooted_narayanaTransform`,
  `splitsNonpos_narayanaTransform`, `splitsNonpos_narayanaTransform_of_coeff_nonneg`.
- `isNonposRealRooted_narayanaATransform_and_narayanaBTransform`,
  `splitsNonpos_narayanaATransform_and_narayanaBTransform`.
- `isNonposRealRooted_narayanaTransform_witness`, `not_splits_narayanaTransform_counterexample`.

## Source correspondence

- `MW-Narayana.tex` (`arXiv:2607.01572`):
  - `L168-171`: `narayanaTransform`, `narayanaTransform_one_eq`, `narayanaTransform_zero_eq`.
  - Lemma 2.3 (`\ref{GM2.3}`): `gribinski_marcus_rectAddConv`.
  - Theorem 1.1 (`\ref{RZNARAYANA}`, proof `L285-351`): `isNonposRealRooted_narayanaTransform`,
    `splitsNonpos_narayanaTransform_of_coeff_nonneg`, `splitsNonpos_narayanaTransform`,
    `isNonposRealRooted_narayanaTransform_witness`.
  - Corollary 1.2 (`\ref{RZcoro}`):
    `isNonposRealRooted_narayanaATransform_and_narayanaBTransform`,
    `splitsNonpos_narayanaATransform_and_narayanaBTransform`.
  - Remark 2.4 (`L353-363`): `not_splits_narayanaTransform_counterexample`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial PaperLib

namespace Papers.arxiv_2607_01572

/-! ### Generalized Narayana basis transformation -/

section Definition

/-- Generalized Narayana basis transformation `T_{N_m}` sending `X^n ↦ N_{n,m}(X)`. -/
noncomputable def narayanaTransform (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.basisTransform (fun n ↦ narayanaGenPoly n m)

lemma narayanaTransform_def (m : ℕ) :
    narayanaTransform m = Polynomial.basisTransform (fun n ↦ narayanaGenPoly n m) := by rfl

/-- Evaluation of `narayanaTransform m` as `basisTransform (fun n ↦ narayanaGenPoly n m)`. -/
lemma narayanaTransform_apply (m : ℕ) (p : ℝ[X]) :
    narayanaTransform m p = Polynomial.basisTransform (fun n ↦ narayanaGenPoly n m) p := by rfl

@[simp] lemma narayanaTransform_X_pow (m n : ℕ) :
    narayanaTransform m (X ^ n) = narayanaGenPoly n m := by
  rw [narayanaTransform_def, basisTransform_X_pow]

/-- `narayanaTransform 1` maps `∑ a_k X^k` to `∑ a_k N_k^A(X)`. -/
lemma narayanaTransform_one_eq (p : ℝ[X]) :
    narayanaTransform 1 p = ∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * narayanaAPoly k := by
  rw [narayanaTransform_def, basisTransform_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [narayanaGenPoly_one_eq_narayanaAPoly]

/-- `narayanaTransform 0` maps `∑ a_k X^k` to `∑ a_k N_k^B(X)`. -/
lemma narayanaTransform_zero_eq (p : ℝ[X]) :
    narayanaTransform 0 p = ∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * narayanaBPoly k := by
  rw [narayanaTransform_def, basisTransform_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [narayanaGenPoly_zero_eq_narayanaBPoly]

end Definition

/-! ### Gribinski--Marcus convolution and Narayana transformation preservation -/

section MainTheorems

/-- Gribinski--Marcus rectangular additive convolution preserves nonnegative real-rootedness on
polynomials of degree at most `n` with strictly positive `X^n`-coefficients. -/
theorem gribinski_marcus_rectAddConv (n m : ℕ) {f g : ℝ[X]}
    (hfdeg : f.natDegree ≤ n) (hgdeg : g.natDegree ≤ n)
    (hf0 : 0 < f.coeff n) (hg0 : 0 < g.coeff n)
    (hf : f.Splits ∧ ∀ r ∈ f.roots, 0 ≤ r) (hg : g.Splits ∧ ∀ r ∈ g.roots, 0 ≤ r) :
    (rectAddConv n m f g).IsNonnegRealRooted :=
  Polynomial.isNonnegRealRooted_rectAddConv n m hfdeg hgdeg hf0 hg0 hf hg

private lemma rectAddGamma_mul_narayanaGenCoeff (n m i j : ℕ) (hij : i + j ≤ n) :
    rectAddGamma n m i j * narayanaGenCoeff m n j = narayanaGenCoeff m (n - i) j := by
  rw [rectAddGamma_of_add_le hij,
    narayanaGenCoeff_eq_choose_mul_factorial m n j (by omega),
    narayanaGenCoeff_eq_choose_mul_factorial m (n - i) j (by omega)]
  have hch1 : ((n.choose j : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
    refine (eq_div_iff (by positivity)).mpr ?_
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n)
  have hch2 : (((n - i).choose j : ℕ) : ℝ) =
      ((n - i).factorial : ℝ) / ((j.factorial : ℝ) * ((n - i - j).factorial : ℝ)) := by
    refine (eq_div_iff (by positivity)).mpr ?_
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n - i)
  have hs1 : n - i + m = n + m - i := by omega
  rw [hs1, hch1, hch2]
  push_cast
  have hd1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hd2 : ((n - i - j).factorial : ℝ) ≠ 0 := by positivity
  have hd3 : ((n + m).factorial : ℝ) ≠ 0 := by positivity
  have hd4 : ((n + m - i - j).factorial : ℝ) ≠ 0 := by positivity
  have hd5 : (j.factorial : ℝ) ≠ 0 := by positivity
  have hd6 : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  have hd7 : ((m + j).factorial : ℝ) ≠ 0 := by positivity
  have hd8 : ((n + m - j).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]

private lemma coeff_neg_comp (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      show C a * ((-1 : ℝ[X]) ^ m * X ^ m) = C ((-1 : ℝ) ^ m * a) * X ^ m by
        simp [C_pow, C_neg]; ring, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h]

private lemma neg_one_pow_mul_neg_one_pow_sub {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
  rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]
  norm_num

private lemma natDegree_narayanaTransform_of_ne_zero (m : ℕ) {p : ℝ[X]} (hp : p ≠ 0) :
    (narayanaTransform m p).natDegree = p.natDegree ∧
      (narayanaTransform m p).leadingCoeff = p.leadingCoeff := by
  set n := p.natDegree
  set q := narayanaTransform m p
  have hq_sum : q = ∑ k ∈ range (n + 1), C (p.coeff k) * narayanaGenPoly k m := by
    rw [show q = narayanaTransform m p from rfl, narayanaTransform_def, basisTransform_eq_sum]
  have hq_coeff : ∀ r : ℕ, q.coeff r = ∑ k ∈ range (n + 1), p.coeff k * narayanaGenCoeff m k r := by
    intro r
    rw [hq_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_C_mul, coeff_narayanaGenPoly_eq]
  have hq_n : q.coeff n = p.leadingCoeff := by
    rw [hq_coeff n, Finset.sum_eq_single n]
    · simp only [narayanaGenCoeff_self, mul_one, leadingCoeff]; rfl
    · intro k hk hkn
      rw [mem_range] at hk
      rw [narayanaGenCoeff_eq_zero_of_lt (by omega : k < n), mul_zero]
    · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self n))).elim
  have hq_gt : ∀ r : ℕ, n < r → q.coeff r = 0 := fun r hr ↦ by
    rw [hq_coeff r]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [mem_range] at hk
      rw [narayanaGenCoeff_eq_zero_of_lt (by omega : k < r), mul_zero]
  have hq_deg : q.natDegree = n :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hq_gt)
      (le_natDegree_of_ne_zero (hq_n ▸ leadingCoeff_ne_zero.mpr hp))
  refine ⟨hq_deg, ?_⟩
  rw [leadingCoeff, hq_deg, hq_n]

private lemma isNonposRealRooted_narayanaTransform_aux (m : ℕ) {p : ℝ[X]}
    (hp : p.IsNonposRealRooted) : (narayanaTransform m p).IsNonposRealRooted := by
  set n := p.natDegree
  set q := narayanaTransform m p
  have hq_deg_lc := natDegree_narayanaTransform_of_ne_zero m hp.ne_zero
  have hq_deg : q.natDegree = n := hq_deg_lc.1
  have hq_lc : 0 < q.leadingCoeff := hq_deg_lc.2 ▸ hp.leadingCoeff_pos
  have hq_coeff_n : 0 < q.coeff n := by rwa [← hq_deg, ← leadingCoeff]
  have hpow_nn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  let R : ℝ[X] := C ((-1 : ℝ) ^ n) * q.comp (-X)
  let f : ℝ[X] := C ((-1 : ℝ) ^ n) * p.comp (-X)
  let g : ℝ[X] := C ((-1 : ℝ) ^ n) * (narayanaGenPoly n m).comp (-X)
  have hf_coeff_n : f.coeff n = p.leadingCoeff := by
    simp only [f, coeff_C_mul, coeff_neg_comp, ← mul_assoc, hpow_nn, one_mul, leadingCoeff]; rfl
  have hf_deg_le : f.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    simp only [f, coeff_C_mul, coeff_neg_comp]
    rw [coeff_eq_zero_of_natDegree_lt hr, mul_zero, mul_zero]
  have hf_deg : f.natDegree = n :=
    le_antisymm hf_deg_le (le_natDegree_of_ne_zero (hf_coeff_n ▸ hp.leadingCoeff_pos.ne'))
  have hf_nn : f.IsNonnegRealRooted := by
    refine (isNonnegRealRooted_comp_neg_X_iff f).mp ?_
    have hcomp_f : C ((-1 : ℝ) ^ f.natDegree) * f.comp (-X) = p := by
      rw [hf_deg]
      simp only [f, mul_comp, C_comp, comp_neg_X_comp_neg_X, ← mul_assoc, ← C_mul, hpow_nn,
        map_one, one_mul]
    rwa [hcomp_f]
  have hg_coeff_n : g.coeff n = 1 := by
    simp only [g, coeff_C_mul, coeff_neg_comp, ← mul_assoc, hpow_nn, one_mul,
      coeff_narayanaGenPoly_eq, narayanaGenCoeff_self]
  have hg_deg_le : g.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    simp only [g, coeff_C_mul, coeff_neg_comp]
    rw [coeff_narayanaGenPoly_eq, narayanaGenCoeff_eq_zero_of_lt hr, mul_zero, mul_zero]
  have hg_deg : g.natDegree = n :=
    le_antisymm hg_deg_le (le_natDegree_of_ne_zero (hg_coeff_n ▸ one_ne_zero))
  have hg_nn : g.IsNonnegRealRooted := by
    refine (isNonnegRealRooted_comp_neg_X_iff g).mp ?_
    have hcomp_g : C ((-1 : ℝ) ^ g.natDegree) * g.comp (-X) = narayanaGenPoly n m := by
      rw [hg_deg]
      simp only [g, mul_comp, C_comp, comp_neg_X_comp_neg_X, ← mul_assoc, ← C_mul, hpow_nn,
        map_one, one_mul]
    rw [hcomp_g]
    exact isNonposRealRooted_narayanaGenPoly n m
  have hconv : (rectAddConv n m f g).IsNonnegRealRooted :=
    gribinski_marcus_rectAddConv n m hf_deg_le hg_deg_le (hf_coeff_n ▸ hp.leadingCoeff_pos)
      (hg_coeff_n ▸ one_pos) ⟨hf_nn.splits, fun r hr ↦ hf_nn.root_nonneg hr⟩
      ⟨hg_nn.splits, fun r hr ↦ hg_nn.root_nonneg hr⟩
  have hR_eq : R = rectAddConv n m f g := by
    ext r
    by_cases hr : r ≤ n
    · set l := n - r
      have hl : l ≤ n := Nat.sub_le n r
      have hr_eq : r = n - l := (Nat.sub_sub_self hr).symm
      rw [hr_eq, coeff_rectAddConv_sub n m hl]
      have hR_coeff : R.coeff (n - l) =
          (-1 : ℝ) ^ l * ∑ i ∈ range (l + 1),
            p.coeff (n - i) * narayanaGenCoeff m (n - i) (n - l) := by
        simp only [R, coeff_C_mul, coeff_neg_comp, ← mul_assoc,
          neg_one_pow_mul_neg_one_pow_sub hl]
        congr 1
        rw [show q = narayanaTransform m p from rfl, narayanaTransform_def, basisTransform_eq_sum,
          finsetSum_coeff, ← Finset.sum_range_reflect]
        have hsum_all : (∑ i ∈ range (n + 1),
            (C (p.coeff (n + 1 - 1 - i)) * narayanaGenPoly (n + 1 - 1 - i) m).coeff (n - l)) =
            ∑ i ∈ range (n + 1), p.coeff (n - i) * narayanaGenCoeff m (n - i) (n - l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show n + 1 - 1 - i = n - i by omega, coeff_C_mul, coeff_narayanaGenPoly_eq]
        rw [hsum_all]
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) ?_).symm
        intro i hi hnot
        rw [mem_range] at hi hnot
        rw [narayanaGenCoeff_eq_zero_of_lt (by omega : n - i < n - l), mul_zero]
      rw [hR_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      have hi_le_l : i ≤ l := Nat.lt_succ_iff.mp hi
      have hi_le_n : i ≤ n := hi_le_l.trans hl
      have hli_le_n : l - i ≤ n := (Nat.sub_le l i).trans hl
      have hf_c : f.coeff (n - i) = (-1 : ℝ) ^ i * p.coeff (n - i) := by
        simp only [f, coeff_C_mul, coeff_neg_comp, ← mul_assoc,
          neg_one_pow_mul_neg_one_pow_sub hi_le_n]
      have hg_c : g.coeff (n - (l - i)) =
          (-1 : ℝ) ^ (l - i) * narayanaGenCoeff m n (l - i) := by
        simp only [g, coeff_C_mul, coeff_neg_comp, ← mul_assoc,
          neg_one_pow_mul_neg_one_pow_sub hli_le_n, coeff_narayanaGenPoly_eq]
        rw [narayanaGenCoeff_symm hli_le_n]
      rw [hf_c, hg_c]
      have hgamma := rectAddGamma_mul_narayanaGenCoeff n m i (l - i) (by omega)
      have hsymm := narayanaGenCoeff_symm (m := m) (n := n - i) (k := l - i) (by omega)
      rw [show n - i - (l - i) = n - l by omega] at hsymm
      have hpow_l : (-1 : ℝ) ^ l = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (l - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le_l]
      calc (-1 : ℝ) ^ l * (p.coeff (n - i) * narayanaGenCoeff m (n - i) (n - l))
          = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (l - i) * p.coeff (n - i) *
              (rectAddGamma n m i (l - i) * narayanaGenCoeff m n (l - i)) := by
              rw [hpow_l, hgamma, hsymm]; ring
        _ = rectAddGamma n m i (l - i) * ((-1 : ℝ) ^ i * p.coeff (n - i)) *
              ((-1 : ℝ) ^ (l - i) * narayanaGenCoeff m n (l - i)) := by ring
    · have hgt : n < r := Nat.lt_of_not_ge hr
      rw [coeff_rectAddConv, ite_eq_right hr]
      simp only [R, coeff_C_mul, coeff_neg_comp]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < r), mul_zero, mul_zero]
  have hR_nn : R.IsNonnegRealRooted := hR_eq ▸ hconv
  have hR_deg : R.natDegree = n := by
    have hRc : R.coeff n = q.coeff n := by
      simp only [R, coeff_C_mul, coeff_neg_comp, ← mul_assoc, hpow_nn, one_mul]
    refine le_antisymm (hR_eq ▸ natDegree_rectAddConv_le n m f g) ?_
    exact le_natDegree_of_ne_zero (hRc ▸ hq_coeff_n.ne')
  have hq_from_R : C ((-1 : ℝ) ^ R.natDegree) * R.comp (-X) = q := by
    rw [hR_deg]
    simp only [R, mul_comp, C_comp, comp_neg_X_comp_neg_X, ← mul_assoc, ← C_mul, hpow_nn,
      map_one, one_mul]
  rw [← hq_from_R, isNonnegRealRooted_comp_neg_X_iff R]
  exact hR_nn

/-- If `p : ℝ[X]` is nonzero, has nonnegative coefficients, and splits over `ℝ`, then
`narayanaTransform m p` is nonpositive real-rooted for every `m : ℕ`. -/
theorem isNonposRealRooted_narayanaTransform (m : ℕ) {p : ℝ[X]}
    (hp_ne : p ≠ 0) (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (narayanaTransform m p).IsNonposRealRooted :=
  isNonposRealRooted_narayanaTransform_aux m
    (IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg
      ⟨hp_splits, leadingCoeff_pos_of_coeff_nonneg hp_ne hp_coeff⟩ hp_coeff)

/-- `narayanaTransform m` preserves `SplitsNonpos` for every `p : ℝ[X]` (including `p = 0` and
negative leading coefficients). -/
theorem splitsNonpos_narayanaTransform (m : ℕ) {p : ℝ[X]} (hp : p.SplitsNonpos) :
    (narayanaTransform m p).SplitsNonpos := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hneg : ∀ q : ℝ[X], (-q).SplitsNonpos ↔ q.SplitsNonpos := fun q ↦ by
    simp only [splitsNonpos_iff, roots_neg]
    exact ⟨fun ⟨hs, hr⟩ ↦ ⟨by simpa using hs.neg, hr⟩, fun ⟨hs, hr⟩ ↦ ⟨hs.neg, hr⟩⟩
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp0) with hneg_lc | hpos_lc
  · have hp_neg : (-p).IsNonposRealRooted :=
      (splitsNonpos_iff_isNonposRealRooted_of_pos (by rw [leadingCoeff_neg]; linarith)).mp
        ((hneg p).mpr hp)
    have hres := (isNonposRealRooted_narayanaTransform_aux m hp_neg).splitsNonpos
    rwa [map_neg, hneg] at hres
  · exact (isNonposRealRooted_narayanaTransform_aux m
      ((splitsNonpos_iff_isNonposRealRooted_of_pos hpos_lc).mp hp)).splitsNonpos

/-- For every splitting polynomial `p : ℝ[X]` with nonnegative coefficients (including `p = 0`),
`narayanaTransform m p` splits with nonpositive roots. -/
theorem splitsNonpos_narayanaTransform_of_coeff_nonneg (m : ℕ) {p : ℝ[X]}
    (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (narayanaTransform m p).SplitsNonpos :=
  splitsNonpos_narayanaTransform m (splitsNonpos_of_splits_of_coeff_nonneg hp_splits hp_coeff)

/-- Both the type-$A$ and type-$B$ Narayana transformations preserve nonpositive real-rootedness
on nonzero splitting polynomials with nonnegative coefficients. -/
theorem isNonposRealRooted_narayanaATransform_and_narayanaBTransform {p : ℝ[X]}
    (hp_ne : p ≠ 0) (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * narayanaAPoly k).IsNonposRealRooted ∧
      (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * narayanaBPoly k).IsNonposRealRooted := by
  rw [← narayanaTransform_one_eq, ← narayanaTransform_zero_eq]
  exact ⟨isNonposRealRooted_narayanaTransform 1 hp_ne hp_splits hp_coeff,
    isNonposRealRooted_narayanaTransform 0 hp_ne hp_splits hp_coeff⟩

/-- `SplitsNonpos` specialization of the type-$A$ and type-$B$ Narayana transformations for any
splitting polynomial with nonnegative coefficients. -/
theorem splitsNonpos_narayanaATransform_and_narayanaBTransform {p : ℝ[X]}
    (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * narayanaAPoly k).SplitsNonpos ∧
      (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * narayanaBPoly k).SplitsNonpos := by
  rw [← narayanaTransform_one_eq, ← narayanaTransform_zero_eq]
  exact ⟨splitsNonpos_narayanaTransform_of_coeff_nonneg 1 hp_splits hp_coeff,
    splitsNonpos_narayanaTransform_of_coeff_nonneg 0 hp_splits hp_coeff⟩

private lemma narayanaGenPoly_one_zero_one_two :
    narayanaGenPoly 0 1 = 1 ∧
      narayanaGenPoly 1 1 = X + 1 ∧
      narayanaGenPoly 2 1 = X ^ 2 + C 3 * X + 1 := by
  have hN0 : narayanaGenPoly 0 1 = 1 := by
    ext k; rw [coeff_narayanaGenPoly_eq, coeff_one]; cases k <;> simp
  have hN1 : narayanaGenPoly 1 1 = X + 1 := by
    rw [narayanaGenPoly_one_eq_narayanaAPoly]
    ext k; rw [coeff_narayanaAPoly, narayanaA_def]
    rcases k with _ | _ | k
    · norm_num [Nat.narayanaNumber_def]
    · simp only [coeff_add, coeff_X, coeff_one]; norm_num [Nat.narayanaNumber_def]
    · rw [Nat.narayanaNumber_eq_zero_of_lt (by omega : 1 + 1 < k + 2 + 1)]
      simp [coeff_X, coeff_one]
  have hN2 : narayanaGenPoly 2 1 = X ^ 2 + C 3 * X + 1 := by
    rw [narayanaGenPoly_one_eq_narayanaAPoly]
    ext k; rw [coeff_narayanaAPoly, narayanaA_def]
    rcases k with _ | _ | _ | k
    · norm_num [Nat.narayanaNumber_def]
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_one]
      norm_num [Nat.narayanaNumber_def]
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_one]
      norm_num [Nat.narayanaNumber_def]
    · rw [Nat.narayanaNumber_eq_zero_of_lt (by omega : 2 + 1 < k + 3 + 1)]
      simp only [Nat.cast_zero, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_one]
      simp [show k + 3 ≠ 2 by omega]
  exact ⟨hN0, hN1, hN2⟩

/-- Non-degenerate positive witness: `p(X) = (X + 1)(X + 2)` satisfies all hypotheses of the
Narayana transformation theorem jointly and maps under `narayanaTransform 1` to the nonpositive
real-rooted quadratic `X^2 + 6 X + 6`. -/
theorem isNonposRealRooted_narayanaTransform_witness :
    ((X + C 1) * (X + C 2) : ℝ[X]) ≠ 0 ∧
      ((X + C 1) * (X + C 2) : ℝ[X]).Splits ∧
      (∀ k, 0 ≤ ((X + C 1) * (X + C 2) : ℝ[X]).coeff k) ∧
      narayanaTransform 1 ((X + C 1) * (X + C 2)) = X ^ 2 + C 6 * X + C 6 ∧
      (narayanaTransform 1 ((X + C 1) * (X + C 2))).IsNonposRealRooted := by
  have hp_nr : ((X + C 1) * (X + C 2) : ℝ[X]).IsNonposRealRooted :=
    isNonposRealRooted_mul (isNonposRealRooted_X_add_C_of_nonneg zero_le_one)
      (isNonposRealRooted_X_add_C_of_nonneg (by norm_num))
  obtain ⟨hN0, hN1, hN2⟩ := narayanaGenPoly_one_zero_one_two
  have hp_eq : ((X + C 1) * (X + C 2) : ℝ[X]) = X ^ 2 + C 3 * X ^ 1 + C 2 * X ^ 0 := by
    simp only [pow_one, pow_zero, mul_one, map_one, map_ofNat]; ring
  have hp_coeff : ∀ k, 0 ≤ ((X + C 1) * (X + C 2) : ℝ[X]).coeff k := fun k ↦ by
    rw [hp_eq]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul]
    rcases k with _ | _ | _ | k <;> norm_num
  have himg : narayanaTransform 1 ((X + C 1) * (X + C 2)) = X ^ 2 + C 6 * X + C 6 := by
    rw [hp_eq, map_add, map_add, narayanaTransform_X_pow, narayanaTransform_def,
      basisTransform_C_mul_X_pow, basisTransform_C_mul_X_pow, hN2, hN1, hN0]
    simp only [map_ofNat]; ring
  exact ⟨hp_nr.ne_zero, hp_nr.splits, hp_coeff, himg,
    isNonposRealRooted_narayanaTransform 1 hp_nr.ne_zero hp_nr.splits hp_coeff⟩

/-- Sharpness counterexample: the nonnegative-coefficients assumption cannot be omitted;
`p(X) = (X - 4)(X - 6)` is positive-leading real-rooted, yet
`narayanaTransform 1 p = X^2 - 7 X + 15` does not split over `ℝ`. -/
theorem not_splits_narayanaTransform_counterexample :
    ((X - C 4) * (X - C 6) : ℝ[X]).IsPosLeadRealRooted ∧
      narayanaTransform 1 ((X - C 4) * (X - C 6)) = X ^ 2 - C 7 * X + C 15 ∧
      ¬ (narayanaTransform 1 ((X - C 4) * (X - C 6))).Splits := by
  have hp_pos : ((X - C 4) * (X - C 6) : ℝ[X]).IsPosLeadRealRooted :=
    isPosLeadRealRooted_mul (isPosLeadRealRooted_X_sub_C 4) (isPosLeadRealRooted_X_sub_C 6)
  obtain ⟨hN0, hN1, hN2⟩ := narayanaGenPoly_one_zero_one_two
  have hp_eq : ((X - C 4) * (X - C 6) : ℝ[X]) = X ^ 2 + C (-10) * X ^ 1 + C 24 * X ^ 0 := by
    simp only [pow_one, pow_zero, mul_one, map_neg, map_ofNat]; ring
  have himg : narayanaTransform 1 ((X - C 4) * (X - C 6)) = X ^ 2 - C 7 * X + C 15 := by
    rw [hp_eq, map_add, map_add, narayanaTransform_X_pow, narayanaTransform_def,
      basisTransform_C_mul_X_pow, basisTransform_C_mul_X_pow, hN2, hN1, hN0]
    simp only [map_neg, map_ofNat]; ring
  have hnot : ¬ (X ^ 2 - C 7 * X + C 15 : ℝ[X]).Splits := fun hs ↦ by
    have hne : (X ^ 2 - C 7 * X + C 15 : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval 0) h0; simp at this
    have hdeg : (X ^ 2 - C 7 * X + C 15 : ℝ[X]).natDegree = 2 := by
      have hsub : (X ^ 2 - C 7 * X : ℝ[X]).natDegree = 2 := by
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · refine (natDegree_neg (C 7 * X : ℝ[X])).le.trans_lt ?_
          exact (natDegree_C_mul_le 7 X).trans_lt (by simp)
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [hsub]
    have hempty : (X ^ 2 - C 7 * X + C 15 : ℝ[X]).roots = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ by
        have hev := (mem_roots hne).mp hr
        simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hev
        nlinarith [sq_nonneg (r - 7 / 2)]
    have hcard := hs.natDegree_eq_card_roots
    rw [hdeg, hempty, Multiset.card_zero] at hcard
    omega
  exact ⟨hp_pos, himg, by rwa [himg]⟩

end MainTheorems

end Papers.arxiv_2607_01572
