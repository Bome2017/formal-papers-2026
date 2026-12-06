module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xing Li, Bin Zhou,
"A negative exponent range for Audenaert's complementary McCarthy trace inequality",
arXiv:2608.20937 (v1), https://arxiv.org/abs/2608.20937v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.Heinz
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.LogMajorization
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import TauCeti.Analysis.Matrix.GeometricMean

import PaperLib.Analysis.Matrix.BlockNormCompression
import PaperLib.Analysis.Matrix.ProductLogMajorization
import PaperLib.Analysis.Matrix.SchattenDuhamel
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Preliminaries for the Complementary McCarthy Trace Inequality

This module formalizes Section 2 of Xing Li and Bin Zhou,
*A negative exponent range for Audenaert's complementary McCarthy trace inequality*
(`arXiv:2608.20937v1`):

1. Kubo--Ando weighted and symmetric harmonic and geometric means (`weightedHarmonicMean`,
   `harmonicMean`) and the weighted and symmetric harmonic--geometric--arithmetic mean chains
   (`weightedMeanChain`, `symmetricMeanChain`, Equations (2.1)--(2.2)).
2. Ando--Hiai product log-majorization and Schatten trace bounds for weighted geometric means
   (`andoHiai_weighted_logMajorization`, `trace_weightedGeometricMean_rpow_le`,
   `trace_geometricMean_rpow_le`, Lemma 2.1).
3. Trace monotonicity and equality characterization under the Loewner order
   (`re_trace_rpow_le_of_le`, `trace_rpow_le_of_le`, `eq_of_le_of_re_trace_rpow_eq`,
   `eq_of_le_of_trace_rpow_eq`, Lemma 2.2).
4. Finite-dimensional Schatten Hölder inequality in the full range `p, q, r > 0` (including the
   quasi-norm regime `0 < p, q, r < 1`) and its power-trace specializations
   (`schattenNorm_mul_le`, `schattenNorm_rpow_mul_rpow_le`, `schattenNorm_sqrt_mul_sqrt_le`,
   Lemma 2.3).
5. Audenaert's Schatten norm-compression inequalities for positive semidefinite `2 × 2` block
   matrices in both regimes `p ≥ 2` and `1 ≤ p ≤ 2` (`audenaert_norm_compression_two_le`,
   `audenaert_norm_compression_le_two`, Lemma 2.4).

## Main declarations

- `Papers.arxiv_2608_20937.weightedHarmonicMean`
- `Papers.arxiv_2608_20937.harmonicMean`
- `Papers.arxiv_2608_20937.weightedMeanChain`
- `Papers.arxiv_2608_20937.symmetricMeanChain`
- `Papers.arxiv_2608_20937.andoHiai_weighted_matrix_logMajorization`
- `Papers.arxiv_2608_20937.andoHiai_weighted_logMajorization`
- `Papers.arxiv_2608_20937.trace_weightedGeometricMean_rpow_le`
- `Papers.arxiv_2608_20937.trace_geometricMean_rpow_le`
- `Papers.arxiv_2608_20937.re_trace_rpow_le_of_le`
- `Papers.arxiv_2608_20937.eq_of_le_of_re_trace_rpow_eq`
- `Papers.arxiv_2608_20937.schattenNorm_mul_le`
- `Papers.arxiv_2608_20937.schattenNorm_rpow_mul_rpow_le`
- `Papers.arxiv_2608_20937.schattenNorm_sqrt_mul_sqrt_le`
- `Papers.arxiv_2608_20937.audenaert_norm_compression_two_le`
- `Papers.arxiv_2608_20937.audenaert_norm_compression_le_two`

## Source correspondence

`ak_complementary_mccarthy_arxiv.tex`:
- Equation (2.1) (`ak_complementary_mccarthy_arxiv.tex:143-145`): `weightedMeanChain`.
- Equation (2.2) (`ak_complementary_mccarthy_arxiv.tex:147-149`): `symmetricMeanChain`.
- Lemma 2.1 and Equations (2.3)--(2.5) (`ak_complementary_mccarthy_arxiv.tex:154-167`):
  `andoHiai_weighted_matrix_logMajorization`, `andoHiai_weighted_logMajorization`,
  `trace_weightedGeometricMean_rpow_le`, `trace_geometricMean_rpow_le`.
- Lemma 2.2 (`ak_complementary_mccarthy_arxiv.tex:185-191`): `re_trace_rpow_le_of_le`,
  `trace_rpow_le_of_le`, `eq_of_le_of_re_trace_rpow_eq`, `eq_of_le_of_trace_rpow_eq`.
- Lemma 2.3 and Equations (2.6)--(2.7) (`ak_complementary_mccarthy_arxiv.tex:211-230`):
  `schattenNorm_mul_le`, `schattenNorm_rpow_mul_rpow_le`, `schattenNorm_sqrt_mul_sqrt_le`.
- Lemma 2.4 and Equation (2.8) (`ak_complementary_mccarthy_arxiv.tex:277-289`):
  `audenaert_norm_compression_two_le`, `audenaert_norm_compression_le_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2608_20937

/-! ### Kubo--Ando Means and the Weighted Mean Chain -/

section KuboAndoMeans

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The weighted Kubo--Ando harmonic mean `X !_t Y = ((1 - t) X⁻¹ + t Y⁻¹)⁻¹` for
finite-dimensional matrices `X, Y`, aliasing the canonical `Matrix.weightedHarmonicMean`. -/
public abbrev weightedHarmonicMean (t : ℝ) (X Y : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.weightedHarmonicMean t X Y

/-- Definitional unfolding of `weightedHarmonicMean`. -/
lemma weightedHarmonicMean_def (t : ℝ) (X Y : Matrix n n 𝕜) :
    weightedHarmonicMean t X Y = ((1 - t) • X⁻¹ + t • Y⁻¹)⁻¹ :=
  Matrix.weightedHarmonicMean_def t X Y

/-- The symmetric Kubo--Ando harmonic mean `X ! Y = 2 (X : Y)` defined via the parallel sum. -/
public abbrev harmonicMean (X Y : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (2 : ℝ) • Matrix.parallelSum X Y

/-- Definitional unfolding of `harmonicMean`. -/
lemma harmonicMean_def (X Y : Matrix n n 𝕜) :
    harmonicMean X Y = (2 : ℝ) • Matrix.parallelSum X Y := rfl

/-- For positive definite `X, Y`, the weighted harmonic mean at `t = 1 / 2` coincides with the
symmetric harmonic mean `2 (X : Y)`. -/
theorem weightedHarmonicMean_inv_two_eq_harmonicMean {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) : weightedHarmonicMean ((1 : ℝ) / 2) X Y = harmonicMean X Y := by
  have hsum : (1 - (1 : ℝ) / 2) • X⁻¹ + ((1 : ℝ) / 2) • Y⁻¹ = ((1 : ℝ) / 2) • (X⁻¹ + Y⁻¹) := by
    rw [show (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 by ring, smul_add]
  have hmul : (((1 : ℝ) / 2) • (X⁻¹ + Y⁻¹)) * ((2 : ℝ) • (X⁻¹ + Y⁻¹)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hX.add_inv_posDef hY).isUnit),
      show ((1 : ℝ) / 2) * (2 : ℝ) = 1 by norm_num, one_smul]
  rw [weightedHarmonicMean_def, hsum, Matrix.inv_eq_right_inv hmul, harmonicMean_def,
    hX.parallelSum_eq_inv_add_inv hY]

/-- **Weighted Kubo--Ando mean chain** (Equation (2.1),
`ak_complementary_mccarthy_arxiv.tex:143-145`): for positive definite matrices `X, Y` and
`0 < t < 1`, `X !_t Y ≤ X #_t Y ≤ (1 - t) X + t Y`. -/
theorem weightedMeanChain {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    weightedHarmonicMean t X Y ≤ Matrix.weightedGeometricMean t X Y ∧
      Matrix.weightedGeometricMean t X Y ≤ (1 - t) • X + t • Y := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  exact ⟨hX.weightedHarmonicMean_le_weightedGeometricMean hY ht',
    hX.weightedGeometricMean_le_add ht' hY.posSemidef⟩

/-- **Symmetric Kubo--Ando mean chain** (Equation (2.2),
`ak_complementary_mccarthy_arxiv.tex:147-149`): for positive definite matrices `X, Y`,
`X ! Y ≤ X # Y ≤ (X + Y) / 2`. -/
theorem symmetricMeanChain {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    harmonicMean X Y ≤ TauCeti.geometricMean X Y ∧
      TauCeti.geometricMean X Y ≤ (1 / 2 : ℝ) • (X + Y) := by
  rw [harmonicMean_def]
  exact ⟨hX.two_smul_parallelSum_le_geometricMean hY, hX.geometricMean_le_half_smul_add hY⟩

end KuboAndoMeans

/-! ### Geometric Means and Products (Ando--Hiai Log-Majorization) -/

section AndoHiaiGeometricMean

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Geometric means and products, matrix log-majorization** (Lemma 2.1, Equation (2.3),
`ak_complementary_mccarthy_arxiv.tex:154-158`): for positive definite `X, Y` and `0 < t < 1`,
`X #_t Y ≺_log |X^(1 - t) Y^t|` (including exact determinant equality). -/
theorem andoHiai_weighted_matrix_logMajorization {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Matrix.IsLogMajorizedBy (Matrix.weightedGeometricMean t X Y)
      (CFC.abs (X ^ ((1 : ℝ) - t) * Y ^ t)) :=
  hX.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul hY (Ioo_subset_Icc_self ht)

/-- **Geometric means and products, exact log-majorization** (Lemma 2.1, Equation (2.3),
`ak_complementary_mccarthy_arxiv.tex:154-158`): for positive definite `X, Y` and `0 < t < 1`,
the decreasing eigenvalues of `X #_t Y` are log-majorized by the decreasing singular values of
`X^(1 - t) Y^t` (both all prefix-product inequalities and exact equality of the full products). -/
theorem andoHiai_weighted_logMajorization {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    TauCeti.IsLogMajorizedBy
        (hX.weightedGeometricMean_posDef hY t).posSemidef.isHermitian.eigenvalues₀
        (fun i ↦ (X ^ ((1 : ℝ) - t) * Y ^ t).toEuclideanLin.singularValues i) ∧
      ∏ i : Fin (Fintype.card n),
          (hX.weightedGeometricMean_posDef hY t).posSemidef.isHermitian.eigenvalues₀ i =
        ∏ i : Fin (Fintype.card n),
          (X ^ ((1 : ℝ) - t) * Y ^ t).toEuclideanLin.singularValues i := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine ⟨hX.eigenvalues₀_weightedGeometricMean_isLogMajorizedBy_singularValues hY ht', ?_⟩
  have hdet := (andoHiai_weighted_matrix_logMajorization hX hY ht).det_eq
  set M : Matrix n n 𝕜 := X ^ ((1 : ℝ) - t) * Y ^ t
  have hgm_herm := (hX.weightedGeometricMean_posDef hY t).posSemidef.isHermitian
  have habs_herm := Matrix.isHermitian_abs M
  let e : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hdet_eq_prod : ∀ {A : Matrix n n 𝕜} (hA : A.IsHermitian),
      A.det = ((∏ i : Fin (Fintype.card n), hA.eigenvalues₀ i : ℝ) : 𝕜) := fun {A} hA ↦ by
    rw [hA.det_eq_prod_eigenvalues, ← Equiv.prod_comp e]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hA.eigenvalues_apply_equivOfCardEq i]
  rw [hdet_eq_prod hgm_herm, hdet_eq_prod habs_herm] at hdet
  have hprod : ∏ i : Fin (Fintype.card n), hgm_herm.eigenvalues₀ i =
      ∏ i : Fin (Fintype.card n), habs_herm.eigenvalues₀ i :=
    RCLike.ofReal_injective hdet
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs M i).symm

/-- **Geometric means and products, weighted trace bound** (Lemma 2.1, Equation (2.4),
`ak_complementary_mccarthy_arxiv.tex:159-162`): for positive definite `X, Y`, `0 < t < 1`, and
`r > 0`, `re Tr((X #_t Y)^r) ≤ ‖X^(1 - t) Y^t‖_r^r`. -/
theorem trace_weightedGeometricMean_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    RCLike.re ((Matrix.weightedGeometricMean t X Y) ^ r).trace ≤
      Matrix.schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r :=
  hX.re_trace_weightedGeometricMean_rpow_le hY hr (Ioo_subset_Icc_self ht)

/-- Scalar-order variant of `trace_weightedGeometricMean_rpow_le` in `𝕜`. -/
theorem trace_weightedGeometricMean_rpow_le_scalar {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((Matrix.weightedGeometricMean t X Y) ^ r).trace ≤
      ((Matrix.schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r : ℝ) : 𝕜) :=
  hX.trace_weightedGeometricMean_rpow_le hY hr (Ioo_subset_Icc_self ht)

/-- **Geometric means and products, symmetric trace bound** (Lemma 2.1, Equation (2.5),
`ak_complementary_mccarthy_arxiv.tex:163-166`): for positive definite `X, Y` and `r > 0`,
`re Tr((X # Y)^r) ≤ ‖X^(1/2) Y^(1/2)‖_r^r`. -/
theorem trace_geometricMean_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r : ℝ} (hr : 0 < r) :
    RCLike.re ((TauCeti.geometricMean X Y) ^ r).trace ≤
      Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r := by
  have ht : ((1 : ℝ) / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := trace_weightedGeometricMean_rpow_le hX hY hr ht
  rw [hX.weightedGeometricMean_half Y, show (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 by ring] at h
  exact h

end AndoHiaiGeometricMean

/-! ### Trace Monotonicity and Equality -/

section TraceMonotonicity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_of_le {C D : Matrix n n 𝕜} (hC : C.PosSemidef) (hCD : C ≤ D) :
    D.PosSemidef := by
  simpa only [add_sub_cancel] using hC.add (Matrix.le_iff.mp hCD)

private lemma re_trace_rpow_eq_sum_eigenvalues₀ {C : Matrix n n 𝕜} (hC : C.PosSemidef) {r : ℝ}
    (hr : 0 < r) :
    RCLike.re (C ^ r).trace =
      ∑ j : Fin (Fintype.card n), (hC.isHermitian.eigenvalues₀ j) ^ r := by
  have hCr : (C ^ r).PosSemidef := Matrix.posSemidef_rpow C r
  rw [hCr.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  let e : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.ofReal_re, hCr.isHermitian.eigenvalues_apply_equivOfCardEq j, hC.eigenvalues₀_rpow hr]

private lemma eigenvalues₀_le_of_posSemidef_le {C D : Matrix n n 𝕜} (hC : C.PosSemidef)
    (hCD : C ≤ D) (j : Fin (Fintype.card n)) :
    hC.isHermitian.eigenvalues₀ j ≤ (posSemidef_of_le hC hCD).isHermitian.eigenvalues₀ j := by
  obtain ⟨E, hE, rfl⟩ : ∃ E : Matrix n n 𝕜, E.PosSemidef ∧ D = C + E :=
    ⟨D - C, Matrix.le_iff.mp hCD, (add_sub_cancel C D).symm⟩
  have hcard : 0 < Fintype.card n := Fin.pos j
  let last : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt hcard Nat.one_pos⟩
  have hsum : (j : ℕ) + Fintype.card n ≤ (j : ℕ) + (last : ℕ) + 1 := by
    simp only [last]
    omega
  have hweyl := hC.isHermitian.le_eigenvalues₀_add hE.isHermitian hsum
  have hnonneg : 0 ≤ hE.isHermitian.eigenvalues₀ last := hE.eigenvalues₀_nonneg last
  linarith

/-- **Trace monotonicity**: if `0 ≤ C ≤ D` (`C.PosSemidef` and
`C ≤ D`), then for every `r > 0`, `re Tr(C^r) ≤ re Tr(D^r)`. -/
theorem re_trace_rpow_le_of_le {C D : Matrix n n 𝕜} (hC : C.PosSemidef) (hCD : C ≤ D) {r : ℝ}
    (hr : 0 < r) : RCLike.re (C ^ r).trace ≤ RCLike.re (D ^ r).trace := by
  have hD : D.PosSemidef := posSemidef_of_le hC hCD
  rw [re_trace_rpow_eq_sum_eigenvalues₀ hC hr, re_trace_rpow_eq_sum_eigenvalues₀ hD hr]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact Real.rpow_le_rpow (hC.eigenvalues₀_nonneg j) (eigenvalues₀_le_of_posSemidef_le hC hCD j)
    hr.le

/-- Scalar-order variant of `re_trace_rpow_le_of_le` in `𝕜`. -/
theorem trace_rpow_le_of_le {C D : Matrix n n 𝕜} (hC : C.PosSemidef) (hCD : C ≤ D) {r : ℝ}
    (hr : 0 < r) : (C ^ r).trace ≤ (D ^ r).trace := by
  have him : ∀ {M : Matrix n n 𝕜}, M.PosSemidef → RCLike.im (M ^ r).trace = 0 := fun {M} _ ↦ by
    rw [(Matrix.posSemidef_rpow M r).isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [RCLike.le_iff_re_im]
  exact ⟨re_trace_rpow_le_of_le hC hCD hr,
    by rw [him hC, him (posSemidef_of_le hC hCD)]⟩

/-- **Trace monotonicity equality case**: if `0 ≤ C ≤ D`, `r > 0`,
and `re Tr(C^r) = re Tr(D^r)`, then `C = D`. -/
theorem eq_of_le_of_re_trace_rpow_eq {C D : Matrix n n 𝕜} (hC : C.PosSemidef) (hCD : C ≤ D)
    {r : ℝ} (hr : 0 < r) (heq : RCLike.re (C ^ r).trace = RCLike.re (D ^ r).trace) : C = D := by
  have hD : D.PosSemidef := posSemidef_of_le hC hCD
  rw [re_trace_rpow_eq_sum_eigenvalues₀ hC hr, re_trace_rpow_eq_sum_eigenvalues₀ hD hr] at heq
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (Fintype.card n))),
      (hC.isHermitian.eigenvalues₀ j) ^ r = (hD.isHermitian.eigenvalues₀ j) ^ r :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ Real.rpow_le_rpow (hC.eigenvalues₀_nonneg j)
      (eigenvalues₀_le_of_posSemidef_le hC hCD j) hr.le).mp heq
  have heig : ∀ j : Fin (Fintype.card n),
      hC.isHermitian.eigenvalues₀ j = hD.isHermitian.eigenvalues₀ j := fun j ↦
    (Real.rpow_left_injOn hr.ne') (hC.eigenvalues₀_nonneg j) (hD.eigenvalues₀_nonneg j)
      (hterm j (Finset.mem_univ j))
  have htr1 : RCLike.re (C ^ (1 : ℝ)).trace = RCLike.re (D ^ (1 : ℝ)).trace := by
    rw [re_trace_rpow_eq_sum_eigenvalues₀ hC zero_lt_one,
      re_trace_rpow_eq_sum_eigenvalues₀ hD zero_lt_one]
    simp only [Real.rpow_one, heig]
  rw [CFC.rpow_one C hC.nonneg, CFC.rpow_one D hD.nonneg] at htr1
  have hDC : (D - C).PosSemidef := Matrix.le_iff.mp hCD
  have hDC_re : RCLike.re (D - C).trace = 0 := by
    rw [Matrix.trace_sub, map_sub, htr1, sub_self]
  have hDC_tr : (D - C).trace = 0 := by
    have him : RCLike.im (D - C).trace = 0 := by
      rw [hDC.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp
    exact RCLike.ext (by simpa using hDC_re) (by simpa using him)
  exact (sub_eq_zero.mp (hDC.trace_eq_zero_iff.mp hDC_tr)).symm

/-- Scalar-order variant of `eq_of_le_of_re_trace_rpow_eq`. -/
theorem eq_of_le_of_trace_rpow_eq {C D : Matrix n n 𝕜} (hC : C.PosSemidef) (hCD : C ≤ D)
    {r : ℝ} (hr : 0 < r) (heq : (C ^ r).trace = (D ^ r).trace) : C = D :=
  eq_of_le_of_re_trace_rpow_eq hC hCD hr (congrArg RCLike.re heq)

end TraceMonotonicity

/-! ### Finite-Dimensional Schatten Hölder Inequality -/

section SchattenHolder

variable {𝕜 m l n : Type*} [RCLike 𝕜] [Fintype m] [Fintype l] [Fintype n]

/-- **Finite-dimensional Schatten Hölder inequality**: for `p, q, r > 0`
with `1 / r = 1 / p + 1 / q` and compatible matrices `U, V`, `‖U V‖_r ≤ ‖U‖_p ‖V‖_q` (covering
both the Banach range and the quasi-norm range `0 < p, q, r < 1`). -/
theorem schattenNorm_mul_le [DecidableEq l] [DecidableEq n] {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hpqr : 1 / r = 1 / p + 1 / q) (U : Matrix m l 𝕜) (V : Matrix l n 𝕜) :
    Matrix.schattenNorm r (U * V) ≤ Matrix.schattenNorm p U * Matrix.schattenNorm q V :=
  Matrix.schattenNorm_mul_le hp hq hr hpqr U V

variable [DecidableEq n]

/-- **Weighted Schatten Hölder power trace specialization** (Lemma 2.3, Equation (2.6),
`ak_complementary_mccarthy_arxiv.tex:216-221`): for `X, Y > 0`, `r > 0`, and `0 < t < 1`,
`‖X^(1 - t) Y^t‖_r^r ≤ (re Tr(X^r))^(1 - t) (re Tr(Y^r))^t`. -/
theorem schattenNorm_rpow_mul_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Matrix.schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r ≤
      (RCLike.re (X ^ r).trace) ^ (1 - t) * (RCLike.re (Y ^ r).trace) ^ t :=
  hX.schattenNorm_rpow_mul_rpow_le hY hr ht

/-- **Symmetric Schatten Hölder power trace specialization** (Lemma 2.3, Equation (2.7),
`ak_complementary_mccarthy_arxiv.tex:222-229`): for `X, Y > 0` and `r > 0`,
`‖X^(1/2) Y^(1/2)‖_r^r ≤ (re Tr(X^r))^(1/2) (re Tr(Y^r))^(1/2) ≤ (re Tr(X^r) + re Tr(Y^r)) / 2`. -/
theorem schattenNorm_sqrt_mul_sqrt_le {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {r : ℝ} (hr : 0 < r) :
    Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r ≤
        (RCLike.re (X ^ r).trace) ^ ((1 : ℝ) / 2) * (RCLike.re (Y ^ r).trace) ^ ((1 : ℝ) / 2) ∧
      (RCLike.re (X ^ r).trace) ^ ((1 : ℝ) / 2) * (RCLike.re (Y ^ r).trace) ^ ((1 : ℝ) / 2) ≤
        (RCLike.re (X ^ r).trace + RCLike.re (Y ^ r).trace) / 2 := by
  have ht : ((1 : ℝ) / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := schattenNorm_rpow_mul_rpow_le hX hY hr ht
  rw [show (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 by ring] at h1
  have hx_nonneg : 0 ≤ RCLike.re (X ^ r).trace := by
    simpa only [map_zero] using
      (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow X r).trace_nonneg).1
  have hy_nonneg : 0 ≤ RCLike.re (Y ^ r).trace := by
    simpa only [map_zero] using
      (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow Y r).trace_nonneg).1
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hx_nonneg hy_nonneg (by norm_num)
  refine ⟨h1, ?_⟩
  linarith [hamgm]

end SchattenHolder

/-! ### Audenaert's Norm-Compression Inequality -/

section AudenaertCompression

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Audenaert's norm-compression inequality for `p ≥ 2`** (Lemma 2.4, Equation (2.8),
`ak_complementary_mccarthy_arxiv.tex:277-289`): for any positive semidefinite `2 × 2` block
matrix `M = fromBlocks P Q Qᴴ R` with square diagonal blocks `P, R` and any `p ≥ 2`,
`‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p ≤ ‖M‖_p^p`. -/
theorem audenaert_norm_compression_two_le {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜}
    {R : Matrix n n 𝕜} (hM : (Matrix.fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : 2 ≤ p) :
    Matrix.schattenNorm p P ^ p + Matrix.schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * Matrix.schattenNorm p Q ^ p ≤
      Matrix.schattenNorm p (Matrix.fromBlocks P Q Qᴴ R) ^ p :=
  hM.le_schattenNorm_rpow_fromBlocks hp

/-- **Audenaert's norm-compression inequality for `1 ≤ p ≤ 2`**:
for any positive semidefinite `2 × 2` block matrix `M = fromBlocks P Q Qᴴ R` with square diagonal
blocks `P, R` and any `p ∈ [1, 2]`,
`‖M‖_p^p ≤ ‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p`. -/
theorem audenaert_norm_compression_le_two {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜}
    {R : Matrix n n 𝕜} (hM : (Matrix.fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ}
    (hp : p ∈ Icc (1 : ℝ) 2) :
    Matrix.schattenNorm p (Matrix.fromBlocks P Q Qᴴ R) ^ p ≤
      Matrix.schattenNorm p P ^ p + Matrix.schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * Matrix.schattenNorm p Q ^ p :=
  hM.schattenNorm_rpow_fromBlocks_le hp

end AudenaertCompression

end Papers.arxiv_2608_20937
