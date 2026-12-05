module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "Relative Invariants from
   Moving Frames on an Extended Manifold", arXiv:2601.06660, https://arxiv.org/abs/2601.06660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06660.Defs
public import Papers.arxiv_2601_06660.Cohomology
public import Papers.arxiv_2601_06660.ExtendedManifold
public import Papers.arxiv_2601_06660.ProjectiveFrame
public import Papers.arxiv_2601_06660.ProjectiveJacobian

/-!
# Standing-Hypothesis Non-Vacuity Witnesses and Verified Source Discrepancy Counterexamples

This file provides joint standing-hypothesis non-vacuity witnesses and compiling genuine-carrier
counterexamples for all six mathematical discrepancies identified in Leonid Bedratyuk,
*Relative Invariants from Moving Frames on an Extended Manifold* (`arXiv:2601.06660`).

## Main declarations

* `canonBase5`, `canonBox5`, `imageRect`, `imageIndicator`, `diag221GL`, `reflGL`: concrete
  canonical-carrier witnesses for the projective frame and integral-invariant counterexamples.
* `standing_hypotheses_extended_manifold_nonvacuous`,
  `standing_hypotheses_projective_frame_nonvacuous`: concrete domain witnesses satisfying all
  standing hypotheses of Sections 1–2 and Section 3 jointly.
* `erratum_one_naive_slice_counterexample`: refutes the naive slice `K ∩ {x_{m+1} = 1}` and its
  claimed `= 1` gauge normalization in the proof of Theorem `\ref{rho}`
  (`Relative_invariant_by_moving_frames_eng.tex:657–660`, `:712–718`).
* `erratum_two_invariant_field_counterexample`: refutes the unqualified equality
  `F(M)^G_μ = F(M̂)^G` and function-field generation in Theorem `\ref{gt}`(i)
  (`Relative_invariant_by_moving_frames_eng.tex:804–807`, `:858–878`) on `(ℝˣ, ℝˣ)` with `μ ≡ 1`.
* `printedFrameDelta`, `erratum_three_printed_frameDelta_counterexample`: exhibits general-position
  points where the printed Section 3.2 formula for `Δ` (`:1057`, repeating `(x₂, y₂)`) vanishes
  while `frameDelta ≠ 0`.
* `printedInvTotalJacobian`, `erratum_four_printed_invTotalJacobian_counterexample`: refutes the
  printed `\eqref{n>4}` exponent `2n - 1` (`:1097–1104`) at `n = 5`, even up to sign.
* `erratum_five_three_point_weight_counterexample`: refutes the claimed `-1/3` weight of `δ₁₂₃` for
  `n = 3` (`:1174`) under `diag(2, 2, 1) ∈ GL(3, ℝ)` (and `PGL(3, ℝ)`).
* `erratum_six_euclidean_signed_integral_counterexample`,
  `erratum_six_projective_signed_integral_counterexample`: refute signed integral invariance without
  `|·|` in Section 3.1 (`:950`) and Section 3.3 (`:1199–1204`) under reflection `diag(-1, 1, 1)`.

## Source correspondence

* `arXiv:2601.06660`, Sections 1–3: `standing_hypotheses_extended_manifold_nonvacuous`,
  `standing_hypotheses_projective_frame_nonvacuous` (joint satisfaction of standing hypotheses).
* `arXiv:2601.06660`, Section 2.2, Proof of Theorem `\ref{rho}` (`:657–660`, `:712–718`):
  `erratum_one_naive_slice_counterexample`.
* `arXiv:2601.06660`, Section 2.2, Theorem `\ref{gt}`(i) (`:804–807`, `:858–878`):
  `erratum_two_invariant_field_counterexample`.
* `arXiv:2601.06660`, Section 3.2 (`:1057`): `printedFrameDelta`,
  `erratum_three_printed_frameDelta_counterexample`.
* `arXiv:2601.06660`, Section 3.2, `\eqref{n>4}` (`:1097–1104`): `printedInvTotalJacobian`,
  `erratum_four_printed_invTotalJacobian_counterexample`.
* `arXiv:2601.06660`, Section 3.2 (`:1174`): `erratum_five_three_point_weight_counterexample`.
* `arXiv:2601.06660`, Section 3.1 (`:950`) and Section 3.3 (`:1199–1204`):
  `erratum_six_euclidean_signed_integral_counterexample`,
  `erratum_six_projective_signed_integral_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full details and repairs of Errata 1–6.
-/

public section

namespace Papers.arxiv_2601_06660

open Matrix MeasureTheory
open scoped Manifold ContDiff MatrixGroups

noncomputable section

/-! ### Private Matrix and Box-Estimate Helpers -/

private def diag3Mat (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a, b, c]

private lemma diag3Mat_det (a b c : ℝ) : (diag3Mat a b c).det = a * b * c := by
  simp [diag3Mat, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]

private lemma diag3Mat_projDenom (a b c : ℝ) (p : ℝ × ℝ) :
    projDenom (diag3Mat a b c) p = c := by
  simp [projDenom_apply, diag3Mat]

private lemma diag3Mat_projActMat (a b c : ℝ) (p : ℝ × ℝ) :
    projActMat (diag3Mat a b c) p = (a * p.1 / c, b * p.2 / c) := by
  ext <;> simp [projActMat_fst, projActMat_snd, diag3Mat]

private def diag3GL (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : GL (Fin 3) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diag3Mat a b c) <| by
    rw [diag3Mat_det]
    exact mul_ne_zero (mul_ne_zero ha hb) hc

private lemma diag3GL_val (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (diag3GL a b c ha hb hc).val = diag3Mat a b c := by
  rfl

/-- Concrete invertible scaling transformation `diag(2, 2, 1) ∈ GL (Fin 3) ℝ`. -/
def diag221GL : GL (Fin 3) ℝ :=
  diag3GL 2 2 1 (by norm_num) (by norm_num) (by norm_num)

private lemma diag221GL_val : diag221GL.val = diag3Mat 2 2 1 := by
  rfl

private def reflMat : Matrix (Fin 3) (Fin 3) ℝ :=
  diag3Mat (-1) 1 1

/-- Orientation-reversing planar reflection `diag(-1, 1, 1) ∈ GL (Fin 3) ℝ`. -/
def reflGL : GL (Fin 3) ℝ :=
  diag3GL (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)

private lemma reflGL_val : reflGL.val = reflMat := by
  rfl

private lemma totalJacobian_refl {n : ℕ} (x : Fin n → ℝ × ℝ) :
    totalJacobian reflMat x = (-1 : ℝ) ^ n := by
  simp only [totalJacobian_apply, singleJacobian_apply, reflMat, diag3Mat_det,
    diag3Mat_projDenom]
  simp

/-- Concrete base 5-point configuration extending `crossSection4` by `(2, 2)`. -/
def canonBase5 : Fin 5 → ℝ × ℝ :=
  ![(0, -1), (1, 1), (1, 0), (0, 0), (2, 2)]

private def canonEps : ℝ := (1 : ℝ) / 4096

/-- Compact 10-dimensional coordinate box centered at `canonBase5` with half-width `1 / 4096`. -/
def canonBox5 : Set (Fin 5 → ℝ × ℝ) :=
  Set.pi Set.univ fun i ↦
    Set.Icc ((canonBase5 i).1 - canonEps) ((canonBase5 i).1 + canonEps) ×ˢ
      Set.Icc ((canonBase5 i).2 - canonEps) ((canonBase5 i).2 + canonEps)

/-- Compact symmetric square `[-4, 4] × [-4, 4] ⊂ ℝ²` serving as a planar image domain. -/
def imageRect : Set (ℝ × ℝ) :=
  Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-4 : ℝ) 4

/-- Positive indicator image function supported on `imageRect`. -/
def imageIndicator : (ℝ × ℝ) → ℝ :=
  Set.indicator imageRect (fun _ ↦ 1)

private lemma mem_imageRect_of_abs_le {p : ℝ × ℝ} (h1 : |p.1| ≤ 4) (h2 : |p.2| ≤ 4) :
    p ∈ imageRect :=
  ⟨abs_le.mp h1, abs_le.mp h2⟩

private lemma measurableSet_canonBox5 : MeasurableSet canonBox5 :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.prod measurableSet_Icc

private lemma isCompact_canonBox5 : IsCompact canonBox5 :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_Icc

private lemma volume_canonBox5_pos : 0 < (volume : Measure (Fin 5 → ℝ × ℝ)) canonBox5 := by
  rw [canonBox5, volume_pi, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : 0 < (canonBase5 i).1 + canonEps - ((canonBase5 i).1 - canonEps) := by
    norm_num [canonEps]
  have h2 : 0 < (canonBase5 i).2 + canonEps - ((canonBase5 i).2 - canonEps) := by
    norm_num [canonEps]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr h1).ne' (ENNReal.ofReal_pos.mpr h2).ne'

private lemma volume_canonBox5_lt_top : (volume : Measure (Fin 5 → ℝ × ℝ)) canonBox5 < ⊤ :=
  isCompact_canonBox5.measure_lt_top

private lemma canonBox5_coord_bounds {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5) (i : Fin 5) :
    |(x i).1 - (canonBase5 i).1| ≤ canonEps ∧ |(x i).2 - (canonBase5 i).2| ≤ canonEps := by
  have hi := hx i (Set.mem_univ i)
  exact ⟨abs_le.mpr ⟨by linarith [hi.1.1], by linarith [hi.1.2]⟩,
    abs_le.mpr ⟨by linarith [hi.2.1], by linarith [hi.2.2]⟩⟩

private lemma canonBase5_abs_le_two (i : Fin 5) :
    |(canonBase5 i).1| ≤ 2 ∧ |(canonBase5 i).2| ≤ 2 := by
  fin_cases i <;> simp [canonBase5]

private lemma canonBox5_abs_le_three {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5) (i : Fin 5) :
    |(x i).1| ≤ 3 ∧ |(x i).2| ≤ 3 := by
  have hdiff := canonBox5_coord_bounds hx i
  have hbase := canonBase5_abs_le_two i
  have h1 : |(x i).1| ≤ |(x i).1 - (canonBase5 i).1| + |(canonBase5 i).1| := by
    have := abs_add_le ((x i).1 - (canonBase5 i).1) (canonBase5 i).1
    simpa [sub_add_cancel] using this
  have h2 : |(x i).2| ≤ |(x i).2 - (canonBase5 i).2| + |(canonBase5 i).2| := by
    have := abs_add_le ((x i).2 - (canonBase5 i).2) (canonBase5 i).2
    simpa [sub_add_cancel] using this
  constructor
  · linarith [hdiff.1, hbase.1, show canonEps ≤ 1 by norm_num [canonEps]]
  · linarith [hdiff.2, hbase.2, show canonEps ≤ 1 by norm_num [canonEps]]

private lemma abs_mul_sub_mul_le {a a' b b' : ℝ}
    (ha : |a - a'| ≤ canonEps) (hb : |b - b'| ≤ canonEps)
    (ha_bnd : |a| ≤ 3) (hb'_bnd : |b'| ≤ 3) :
    |a * b - a' * b'| ≤ 6 * canonEps := by
  have heq : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  calc
    |a * b - a' * b'| = |a * (b - b') + (a - a') * b'| := by rw [heq]
    _ ≤ |a * (b - b')| + |(a - a') * b'| := abs_add_le _ _
    _ = |a| * |b - b'| + |a - a'| * |b'| := by rw [abs_mul, abs_mul]
    _ ≤ 3 * canonEps + canonEps * 3 := add_le_add
      (mul_le_mul ha_bnd hb (abs_nonneg _) (by norm_num))
      (mul_le_mul ha hb'_bnd (abs_nonneg _) (by norm_num [canonEps]))
    _ = 6 * canonEps := by ring

private lemma abs_delta_sub_canonBase5 {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5)
    (i j k : Fin 5) :
    |delta (x i) (x j) (x k) - delta (canonBase5 i) (canonBase5 j) (canonBase5 k)| ≤
      36 * canonEps := by
  have hi := canonBox5_coord_bounds hx i
  have hj := canonBox5_coord_bounds hx j
  have hk := canonBox5_coord_bounds hx k
  have hxi := canonBox5_abs_le_three hx i
  have hxj := canonBox5_abs_le_three hx j
  have hxk := canonBox5_abs_le_three hx k
  have hbi := canonBase5_abs_le_two i
  have hbj := canonBase5_abs_le_two j
  have hbk := canonBase5_abs_le_two k
  have hbi3 : |(canonBase5 i).1| ≤ 3 ∧ |(canonBase5 i).2| ≤ 3 :=
    ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
  have hbj3 : |(canonBase5 j).1| ≤ 3 ∧ |(canonBase5 j).2| ≤ 3 :=
    ⟨by linarith [hbj.1], by linarith [hbj.2]⟩
  have hbk3 : |(canonBase5 k).1| ≤ 3 ∧ |(canonBase5 k).2| ≤ 3 :=
    ⟨by linarith [hbk.1], by linarith [hbk.2]⟩
  have t1 : |(x i).1 * (x j).2 - (canonBase5 i).1 * (canonBase5 j).2| ≤ 6 * canonEps :=
    abs_mul_sub_mul_le hi.1 hj.2 hxi.1 hbj3.2
  have t2 : |(x i).1 * (x k).2 - (canonBase5 i).1 * (canonBase5 k).2| ≤ 6 * canonEps :=
    abs_mul_sub_mul_le hi.1 hk.2 hxi.1 hbk3.2
  have t3 : |(x j).1 * (x i).2 - (canonBase5 j).1 * (canonBase5 i).2| ≤ 6 * canonEps :=
    abs_mul_sub_mul_le hj.1 hi.2 hxj.1 hbi3.2
  have t4 : |(x j).1 * (x k).2 - (canonBase5 j).1 * (canonBase5 k).2| ≤ 6 * canonEps :=
    abs_mul_sub_mul_le hj.1 hk.2 hxj.1 hbk3.2
  have t5 : |(x k).1 * (x i).2 - (canonBase5 k).1 * (canonBase5 i).2| ≤ 6 * canonEps :=
    abs_mul_sub_mul_le hk.1 hi.2 hxk.1 hbi3.2
  have t6 : |(x k).1 * (x j).2 - (canonBase5 k).1 * (canonBase5 j).2| ≤ 6 * canonEps :=
    abs_mul_sub_mul_le hk.1 hj.2 hxk.1 hbj3.2
  rw [delta_eq, delta_eq]
  set df1 := (x i).1 * (x j).2 - (canonBase5 i).1 * (canonBase5 j).2
  set df2 := (x i).1 * (x k).2 - (canonBase5 i).1 * (canonBase5 k).2
  set df3 := (x j).1 * (x i).2 - (canonBase5 j).1 * (canonBase5 i).2
  set df4 := (x j).1 * (x k).2 - (canonBase5 j).1 * (canonBase5 k).2
  set df5 := (x k).1 * (x i).2 - (canonBase5 k).1 * (canonBase5 i).2
  set df6 := (x k).1 * (x j).2 - (canonBase5 k).1 * (canonBase5 j).2
  have heq :
      ((x i).1 * (x j).2 - (x i).1 * (x k).2 - (x j).1 * (x i).2 +
          (x j).1 * (x k).2 + (x k).1 * (x i).2 - (x k).1 * (x j).2) -
        ((canonBase5 i).1 * (canonBase5 j).2 - (canonBase5 i).1 * (canonBase5 k).2 -
          (canonBase5 j).1 * (canonBase5 i).2 + (canonBase5 j).1 * (canonBase5 k).2 +
          (canonBase5 k).1 * (canonBase5 i).2 - (canonBase5 k).1 * (canonBase5 j).2) =
      df1 - df2 - df3 + df4 + df5 - df6 := by
    dsimp only [df1, df2, df3, df4, df5, df6]
    ring
  rw [heq]
  have s1 : |df1 - df2| ≤ |df1| + |df2| := abs_sub df1 df2
  have s2 : |df1 - df2 - df3| ≤ |df1 - df2| + |df3| := abs_sub (df1 - df2) df3
  have s3 : |df1 - df2 - df3 + df4| ≤ |df1 - df2 - df3| + |df4| := abs_add_le _ _
  have s4 : |df1 - df2 - df3 + df4 + df5| ≤ |df1 - df2 - df3 + df4| + |df5| := abs_add_le _ _
  have s5 : |df1 - df2 - df3 + df4 + df5 - df6| ≤
      |df1 - df2 - df3 + df4 + df5| + |df6| := abs_sub _ _
  linarith

private lemma abs_mul3_sub_le {a a' b b' c c' : ℝ}
    (ha : |a - a'| ≤ (1 : ℝ) / 100) (hb : |b - b'| ≤ (1 : ℝ) / 100)
    (hc : |c - c'| ≤ (1 : ℝ) / 100)
    (ha_bnd : |a| ≤ 3) (hb_bnd : |b| ≤ 3) (hb'_bnd : |b'| ≤ 3) (hc'_bnd : |c'| ≤ 3) :
    |a * b * c - a' * b' * c'| ≤ (27 : ℝ) / 100 := by
  have heq : a * b * c - a' * b' * c' =
      a * b * (c - c') + a * (b - b') * c' + (a - a') * b' * c' := by ring
  rw [heq]
  have h1 := abs_add_le (a * b * (c - c') + a * (b - b') * c') ((a - a') * b' * c')
  have h2 := abs_add_le (a * b * (c - c')) (a * (b - b') * c')
  have hab : |a| * |b| ≤ 9 := by
    nlinarith [abs_nonneg a, abs_nonneg b]
  have p1 : |a * b * (c - c')| ≤ 9 * ((1 : ℝ) / 100) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hab hc (abs_nonneg _) (by norm_num)
  have p2 : |a * (b - b') * c'| ≤ 9 * ((1 : ℝ) / 100) := by
    rw [abs_mul, abs_mul]
    have q : |a| * |b - b'| ≤ 3 * ((1 : ℝ) / 100) :=
      mul_le_mul ha_bnd hb (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg (a * (b - b')), abs_nonneg c', hc'_bnd]
  have p3 : |(a - a') * b' * c'| ≤ 9 * ((1 : ℝ) / 100) := by
    rw [abs_mul, abs_mul]
    have q : |a - a'| * |b'| ≤ ((1 : ℝ) / 100) * 3 :=
      mul_le_mul ha hb'_bnd (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg ((a - a') * b'), abs_nonneg c', hc'_bnd]
  linarith

private lemma canonBox5_invariants_bounds {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5) :
    IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3) ∧
      mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) ≠ 0 ∧
      (1 : ℝ) / 12 ≤ invTotalJacobian (by omega) x ∧
      (∀ i : Fin 5, x i ∈ imageRect) := by
  have hd : ∀ i j k : Fin 5,
      |delta (x i) (x j) (x k) - delta (canonBase5 i) (canonBase5 j) (canonBase5 k)| ≤
        (1 : ℝ) / 100 := fun i j k ↦
    (abs_delta_sub_canonBase5 hx i j k).trans (by norm_num [canonEps])
  have h012 : delta (canonBase5 0) (canonBase5 1) (canonBase5 2) = -1 := by
    rw [delta_eq]; norm_num [canonBase5]
  have h013 : delta (canonBase5 0) (canonBase5 1) (canonBase5 3) = 1 := by
    rw [delta_eq]; norm_num [canonBase5]
  have h023 : delta (canonBase5 0) (canonBase5 2) (canonBase5 3) = 1 := by
    rw [delta_eq]; norm_num [canonBase5]
  have h123 : delta (canonBase5 1) (canonBase5 2) (canonBase5 3) = -1 := by
    rw [delta_eq]; norm_num [canonBase5]
  have h034 : delta (canonBase5 0) (canonBase5 3) (canonBase5 4) = -2 := by
    rw [delta_eq]; norm_num [canonBase5]
  have h124 : delta (canonBase5 1) (canonBase5 2) (canonBase5 4) = 1 := by
    rw [delta_eq]; norm_num [canonBase5]
  have b012 := abs_le.mp (hd 0 1 2)
  have b013 := abs_le.mp (hd 0 1 3)
  have b023 := abs_le.mp (hd 0 2 3)
  have b123 := abs_le.mp (hd 1 2 3)
  have b034 := abs_le.mp (hd 0 3 4)
  have b124 := abs_le.mp (hd 1 2 4)
  rw [h012] at b012
  rw [h013] at b013
  rw [h023] at b023
  rw [h123] at b123
  rw [h034] at b034
  rw [h124] at b124
  have hgp : IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3) :=
    (isGeneralPosition4_iff _ _ _ _).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ht1 : |delta (x 1) (x 2) (x 3) * delta (x 0) (x 1) (x 2) * delta (x 0) (x 3) (x 4) -
      delta (canonBase5 1) (canonBase5 2) (canonBase5 3) *
        delta (canonBase5 0) (canonBase5 1) (canonBase5 2) *
        delta (canonBase5 0) (canonBase5 3) (canonBase5 4)| ≤ (27 : ℝ) / 100 :=
    abs_mul3_sub_le (hd 1 2 3) (hd 0 1 2) (hd 0 3 4)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rw [h012]; norm_num) (by rw [h034]; norm_num)
  have ht2 : |delta (x 0) (x 2) (x 3) * delta (x 0) (x 1) (x 3) * delta (x 1) (x 2) (x 4) -
      delta (canonBase5 0) (canonBase5 2) (canonBase5 3) *
        delta (canonBase5 0) (canonBase5 1) (canonBase5 3) *
        delta (canonBase5 1) (canonBase5 2) (canonBase5 4)| ≤ (27 : ℝ) / 100 :=
    abs_mul3_sub_le (hd 0 2 3) (hd 0 1 3) (hd 1 2 4)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rw [h013]; norm_num) (by rw [h124]; norm_num)
  have hmix_base :
      mixedComb (canonBase5 0) (canonBase5 1) (canonBase5 2) (canonBase5 3) (canonBase5 4) =
        -1 := by
    rw [mixedComb_def, h123, h012, h034, h023, h013, h124]
    norm_num
  have hmix_sub :
      |mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) - (-1)| ≤ (54 : ℝ) / 100 := by
    rw [← hmix_base, mixedComb_def, mixedComb_def]
    set s1 := delta (x 1) (x 2) (x 3) * delta (x 0) (x 1) (x 2) * delta (x 0) (x 3) (x 4) -
      delta (canonBase5 1) (canonBase5 2) (canonBase5 3) *
        delta (canonBase5 0) (canonBase5 1) (canonBase5 2) *
        delta (canonBase5 0) (canonBase5 3) (canonBase5 4)
    set s2 := delta (x 0) (x 2) (x 3) * delta (x 0) (x 1) (x 3) * delta (x 1) (x 2) (x 4) -
      delta (canonBase5 0) (canonBase5 2) (canonBase5 3) *
        delta (canonBase5 0) (canonBase5 1) (canonBase5 3) *
        delta (canonBase5 1) (canonBase5 2) (canonBase5 4)
    have heq :
        (delta (x 1) (x 2) (x 3) * delta (x 0) (x 1) (x 2) * delta (x 0) (x 3) (x 4) +
            delta (x 0) (x 2) (x 3) * delta (x 0) (x 1) (x 3) * delta (x 1) (x 2) (x 4)) -
          (delta (canonBase5 1) (canonBase5 2) (canonBase5 3) *
              delta (canonBase5 0) (canonBase5 1) (canonBase5 2) *
              delta (canonBase5 0) (canonBase5 3) (canonBase5 4) +
            delta (canonBase5 0) (canonBase5 2) (canonBase5 3) *
              delta (canonBase5 0) (canonBase5 1) (canonBase5 3) *
              delta (canonBase5 1) (canonBase5 2) (canonBase5 4)) = s1 + s2 := by
      dsimp only [s1, s2]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  have hmix_bnd := abs_le.mp hmix_sub
  have hmix_neg : mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) ≤ (-1 : ℝ) / 4 := by linarith
  have hmix_ne : mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) ≠ 0 := by linarith
  have hD_lb : (1 : ℝ) / 2 ≤ delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
      delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3) := by
    have p1 : (99 : ℝ) / 100 * ((99 : ℝ) / 100) ≤
        (-delta (x 0) (x 1) (x 2)) * delta (x 0) (x 1) (x 3) := by nlinarith
    have p2 : (99 : ℝ) / 100 * ((99 : ℝ) / 100) ≤
        delta (x 0) (x 2) (x 3) * (-delta (x 1) (x 2) (x 3)) := by nlinarith
    have eqD : delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
        delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3) =
        ((-delta (x 0) (x 1) (x 2)) * delta (x 0) (x 1) (x 3)) *
          (delta (x 0) (x 2) (x 3) * (-delta (x 1) (x 2) (x 3))) := by ring
    rw [eqD]
    nlinarith
  have hneg_mix_cube_pos : 0 < (-mixedComb (x 0) (x 1) (x 2) (x 3) (x 4)) ^ 3 :=
    pow_pos (by linarith) 3
  have hneg_mix_cube_ub : (-mixedComb (x 0) (x 1) (x 2) (x 3) (x 4)) ^ 3 ≤ 6 := by
    have h1 : 0 ≤ -mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) := by linarith
    have h2 : -mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) ≤ 7 / 4 := by linarith
    nlinarith [sq_nonneg (-mixedComb (x 0) (x 1) (x 2) (x 3) (x 4))]
  have hinv_eq := invTotalJacobian_eq (n := 5) (by omega) (x := x) hgp fun k ↦ by
    fin_cases k; exact hmix_ne
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub, zpow_one,
    Fin.prod_univ_one, Fin.val_zero, zero_add] at hinv_eq
  change invTotalJacobian (by omega) x =
      -1 * (delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
          delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3)) /
        mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) ^ 3 at hinv_eq
  have hinv_ge : (1 : ℝ) / 12 ≤ invTotalJacobian (by omega) x := by
    rw [hinv_eq]
    have hfrac : -1 * (delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
        delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3)) /
        mixedComb (x 0) (x 1) (x 2) (x 3) (x 4) ^ 3 =
        (delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
          delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3)) /
        ((-mixedComb (x 0) (x 1) (x 2) (x 3) (x 4)) ^ 3) := by ring
    rw [hfrac, le_div_iff₀ hneg_mix_cube_pos]
    nlinarith
  refine ⟨hgp, hmix_ne, hinv_ge, fun i ↦ ?_⟩
  have hbi := canonBox5_abs_le_three hx i
  exact mem_imageRect_of_abs_le (by linarith [hbi.1]) (by linarith [hbi.2])

private lemma canonBox5_h14 {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5) :
    ∀ k : Fin (5 - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0 := by
  intro k
  fin_cases k
  have hd := (abs_delta_sub_canonBase5 hx 0 3 4).trans
    (by norm_num [canonEps] : (36 : ℝ) * canonEps ≤ (1 : ℝ) / 100)
  have h034 : delta (canonBase5 0) (canonBase5 3) (canonBase5 4) = -2 := by
    rw [delta_eq]; norm_num [canonBase5]
  rw [h034] at hd
  have b := abs_le.mp hd
  exact ne_of_lt (show delta (x 0) (x 3) (x 4) < 0 by linarith)

private lemma canonBox5_h34 {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5) :
    ∀ k : Fin (5 - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0 := by
  intro k
  fin_cases k
  have hd := (abs_delta_sub_canonBase5 hx 2 3 4).trans
    (by norm_num [canonEps] : (36 : ℝ) * canonEps ≤ (1 : ℝ) / 100)
  have h234 : delta (canonBase5 2) (canonBase5 3) (canonBase5 4) = -2 := by
    rw [delta_eq]; norm_num [canonBase5]
  rw [h234] at hd
  have b := abs_le.mp hd
  exact ne_of_lt (show delta (x 2) (x 3) (x 4) < 0 by linarith)

private lemma imageProjIntegrand_canonBox5_eq {x : Fin 5 → ℝ × ℝ} (hx : x ∈ canonBox5) :
    imageProjIntegrand (by omega) 0 0 imageIndicator x = invTotalJacobian (by omega) x := by
  have hbox := canonBox5_invariants_bounds hx
  rw [imageProjIntegrand_def]
  have hprod : (∏ i : Fin 5, projIdxInv1 5 x i ^ (0 : Fin 5 → ℤ) i *
      projIdxInv2 5 x i ^ (0 : Fin 5 → ℤ) i * imageIndicator (x i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [imageIndicator, hbox.2.2.2 i]
  rw [hprod, mul_one]

private lemma integral_canonBox5_pos :
    0 < ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume := by
  have hformula : ∀ x ∈ canonBox5,
      imageProjIntegrand (by omega) 0 0 imageIndicator x =
        -(delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
            delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3)) /
          (delta (x 1) (x 2) (x 3) * delta (x 0) (x 1) (x 2) * delta (x 0) (x 3) (x 4) +
            delta (x 0) (x 2) (x 3) * delta (x 0) (x 1) (x 3) * delta (x 1) (x 2) (x 4)) ^ 3 := by
    intro x hx
    have hbox := canonBox5_invariants_bounds hx
    rw [imageProjIntegrand_canonBox5_eq hx,
      invTotalJacobian_eq (by omega) hbox.1 fun k ↦ by fin_cases k; exact hbox.2.1]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub, zpow_one,
      Fin.prod_univ_one, Fin.val_zero, zero_add, mixedComb_def]
    change -1 * (delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
        delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3)) /
        (delta (x 1) (x 2) (x 3) * delta (x 0) (x 1) (x 2) * delta (x 0) (x 3) (x 4) +
          delta (x 0) (x 2) (x 3) * delta (x 0) (x 1) (x 3) * delta (x 1) (x 2) (x 4)) ^ 3 = _
    ring
  have hcont : ContinuousOn (fun x : Fin 5 → ℝ × ℝ ↦
      -(delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
          delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3)) /
        (delta (x 1) (x 2) (x 3) * delta (x 0) (x 1) (x 2) * delta (x 0) (x 3) (x 4) +
          delta (x 0) (x 2) (x 3) * delta (x 0) (x 1) (x 3) * delta (x 1) (x 2) (x 4)) ^ 3)
      canonBox5 := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine Continuous.continuousOn ?_
      simp_rw [delta_eq]
      fun_prop
    · refine Continuous.continuousOn ?_
      simp_rw [delta_eq]
      fun_prop
    · intro x hx
      have hne := (canonBox5_invariants_bounds hx).2.1
      rw [mixedComb_def] at hne
      exact pow_ne_zero 3 hne
  have hint_eq : IntegrableOn (imageProjIntegrand (by omega) 0 0 imageIndicator)
      canonBox5 volume :=
    (hcont.congr hformula).integrableOn_compact isCompact_canonBox5
  have hint_const : IntegrableOn (fun _ : Fin 5 → ℝ × ℝ ↦ (1 : ℝ) / 12) canonBox5 volume :=
    integrableOn_const volume_canonBox5_lt_top.ne
  have hmono : ∫ _ in canonBox5, ((1 : ℝ) / 12) ∂volume ≤
      ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume :=
    setIntegral_mono_on hint_const hint_eq measurableSet_canonBox5 fun x hx ↦ by
      rw [imageProjIntegrand_canonBox5_eq hx]
      exact (canonBox5_invariants_bounds hx).2.2.1
  have hconst_pos : 0 < ∫ _ in canonBox5, ((1 : ℝ) / 12) ∂volume := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : 0 < volume.real canonBox5 :=
      ENNReal.toReal_pos volume_canonBox5_pos.ne' volume_canonBox5_lt_top.ne
    exact mul_pos hvol (by norm_num)
  linarith

/-! ### 1. Joint Standing-Hypothesis Non-Vacuity Witnesses -/

private lemma isRightMovingFrame_inv_units :
    MovingFrame.IsRightMovingFrame ℝˣ (fun x : ℝˣ ↦ x⁻¹) :=
  MovingFrame.isRightMovingFrame_iff.mpr fun g x ↦ by simp

private lemma isSmoothRightMovingFrameOn_inv_units :
    MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ (fun x : ℝˣ ↦ x⁻¹) :=
  MovingFrame.isSmoothRightMovingFrameOn_iff.mpr
    ⟨isOpen_univ, (contMDiff_inv (I := 𝓘(ℝ, ℝ)) (n := ∞) (G := ℝˣ)).contMDiffOn,
      isRightMovingFrame_inv_units.isRightMovingFrameOn Set.univ⟩

/-- Canonical space-independent multiplier `μ(g, x) = g` on `G = ℝˣ`, `M = ℝˣ`. -/
def canonTwistMul : ℝˣ → ℝˣ → ℝˣ := fun g _ ↦ g

/-- Bundled `Fact` witnessing that `canonTwistMul` satisfies the multiplier cocycle identity. -/
scoped instance instFactCanonTwistMul : Fact (IsMultiplier ℝˣ ℝˣ canonTwistMul) :=
  ⟨isMultiplier_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- **Standing-hypothesis non-vacuity witness for the extended-manifold framework**: on the genuine
1-dimensional Lie group `G = ℝˣ` acting smoothly on `M = ℝˣ` with smooth multiplier `μ g _ = g`
and smooth right moving frame `ρ x = x⁻¹`:
1. `(G, M, μ, ρ)` satisfies all Fels–Olver manifold, Lie-group, smoothness, freeness, and
   regularity hypotheses at `1 ∈ ℝˣ`;
2. `liftMovingFrame ρ` is a global smooth right moving frame on `ExtendedManifold μ`;
3. `H^1 = 1` (`Subsingleton (groupActionCohomology ℝˣ ℝˣ 1)`) and `μ` is realizable;
4. `invMultiplier μ ρ` is a weight `-1` relative invariant transcendental over
   `absInvSubring ℝˣ ℝˣ`, so `evalPolyAt μ ρ` is injective. -/
theorem standing_hypotheses_extended_manifold_nonvacuous :
    let ρ : ℝˣ → ℝˣ := fun x ↦ x⁻¹
    IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ canonTwistMul ∧
      MovingFrame.IsFreeActionNear ℝˣ (1 : ℝˣ) ∧
      MovingFrame.IsRegularActionAt ℝˣ (1 : ℝˣ) ∧
      MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ ∧
      MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Set.univ
        (liftMovingFrame (μ := canonTwistMul) ρ) ∧
      Subsingleton (groupActionCohomology ℝˣ ℝˣ 1) ∧
      IsRealizableMultiplier ℝˣ ℝˣ canonTwistMul ∧
      IsWeightedRelativeInvariant ℝˣ canonTwistMul (-1) (invMultiplier canonTwistMul ρ) ∧
      Function.Injective (evalPolyAt canonTwistMul ρ) := by
  intro ρ
  have hμ : IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ canonTwistMul :=
    isSmoothMultiplier_iff.mpr
      ⟨isMultiplier_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩, contMDiff_fst⟩
  have hρ_rf : MovingFrame.IsRightMovingFrame ℝˣ ρ := isRightMovingFrame_inv_units
  have hρ_sm : MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ :=
    isSmoothRightMovingFrameOn_inv_units
  have hρ_lift : MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      Set.univ (liftMovingFrame (μ := canonTwistMul) ρ) := by
    simpa only [Set.preimage_univ] using
      isSmoothRightMovingFrameOn_liftMovingFrame hμ.isMultiplier hρ_sm
  have hsub : Subsingleton (groupActionCohomology ℝˣ ℝˣ 1) :=
    subsingleton_groupActionCohomology hρ_rf 1 le_rfl
  have hreal : IsRealizableMultiplier ℝˣ ℝˣ canonTwistMul :=
    isRealizableMultiplier_of_isRightMovingFrame hρ_rf hμ.isMultiplier
  have hwit := witness_units_real_twisted_extended
  refine ⟨hμ, hρ_sm.isFreeActionNear (Set.mem_univ 1),
    hρ_sm.isRegularActionAt (Set.mem_univ 1), hρ_sm, hρ_lift, hsub, hreal,
    hwit.2.2.1, hwit.2.2.2.1⟩

/-- **Standing-hypothesis non-vacuity witness for planar projective moving frames and image
integrals**: exhibits a concrete 5-point configuration `canonBase5`, a compact domain `canonBox5`,
a compactly supported positive image function `imageIndicator`, and an orientation- and
denominator-preserving element `diag221GL ∈ GL (Fin 3) ℝ` satisfying all hypotheses of
`framePGL_right_equivariant`, `relInvariant_factors_through_projInvs`,
`invTotalJacobian_ne_zero`, `integral_image_projIntegrandAbs_eq`, and
`integral_image_projIntegrand_eq_of_pos_det_pos_denom` jointly. -/
theorem standing_hypotheses_projective_frame_nonvacuous :
    IsGeneralPosition4 (canonBase5 0) (canonBase5 1) (canonBase5 2) (canonBase5 3) ∧
      (∀ k : Fin (5 - 4),
        delta (canonBase5 0) (canonBase5 3) (canonBase5 ⟨k.val + 4, by omega⟩) ≠ 0 ∧
        delta (canonBase5 2) (canonBase5 3) (canonBase5 ⟨k.val + 4, by omega⟩) ≠ 0 ∧
        mixedComb (canonBase5 0) (canonBase5 1) (canonBase5 2) (canonBase5 3)
          (canonBase5 ⟨k.val + 4, by omega⟩) ≠ 0) ∧
      invTotalJacobian (by omega) canonBase5 = 1 ∧
      (0 < diag221GL.val.det ∧
        (∀ x ∈ canonBox5, ∀ i : Fin 5, 0 < projDenom diag221GL.val (x i)) ∧
        (∀ x ∈ canonBox5, IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3))) ∧
      0 < ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume ∧
      ∫ y in diagProjActMat diag221GL.val '' canonBox5,
          imageProjIntegrand (by omega) 0 0
            (fun p ↦ imageIndicator (projActMat (diag221GL⁻¹).val p)) y ∂volume =
        ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume := by
  have hgp5 : IsGeneralPosition4 (canonBase5 0) (canonBase5 1) (canonBase5 2) (canonBase5 3) := by
    rw [isGeneralPosition4_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [delta_eq, canonBase5]
  have h1434mix : ∀ k : Fin (5 - 4),
      delta (canonBase5 0) (canonBase5 3) (canonBase5 ⟨k.val + 4, by omega⟩) ≠ 0 ∧
      delta (canonBase5 2) (canonBase5 3) (canonBase5 ⟨k.val + 4, by omega⟩) ≠ 0 ∧
      mixedComb (canonBase5 0) (canonBase5 1) (canonBase5 2) (canonBase5 3)
        (canonBase5 ⟨k.val + 4, by omega⟩) ≠ 0 := by
    intro k
    fin_cases k
    refine ⟨?_, ?_, ?_⟩
    · simp [delta_eq, canonBase5]
    · simp [delta_eq, canonBase5]
    · simp [delta_eq, mixedComb_def, canonBase5]
      norm_num
  have hinv1 : invTotalJacobian (by omega) canonBase5 = 1 := by
    rw [invTotalJacobian_eq (by omega) hgp5 fun k ↦ (h1434mix k).2.2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub, zpow_one,
      Fin.prod_univ_one, Fin.val_zero, zero_add]
    change -1 * (delta (canonBase5 0) (canonBase5 1) (canonBase5 2) *
        delta (canonBase5 0) (canonBase5 1) (canonBase5 3) *
        delta (canonBase5 0) (canonBase5 2) (canonBase5 3) *
        delta (canonBase5 1) (canonBase5 2) (canonBase5 3)) /
        mixedComb (canonBase5 0) (canonBase5 1) (canonBase5 2) (canonBase5 3) (canonBase5 4) ^ 3 =
      1
    simp [delta_eq, mixedComb_def, canonBase5]
    norm_num
  have hdet : 0 < diag221GL.val.det := by
    rw [diag221GL_val, diag3Mat_det]
    norm_num
  have hden : ∀ x ∈ canonBox5, ∀ i : Fin 5, 0 < projDenom diag221GL.val (x i) := by
    intro x _ i
    rw [diag221GL_val, diag3Mat_projDenom]
    norm_num
  have hgp_box : ∀ x ∈ canonBox5, IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3) :=
    fun x hx ↦ (canonBox5_invariants_bounds hx).1
  have hint_pos := integral_canonBox5_pos
  have hint_eq := integral_image_projIntegrand_eq_of_pos_det_pos_denom (by omega) diag221GL
    hdet 0 0 imageIndicator measurableSet_canonBox5 hden hgp_box
    (fun _ hx ↦ canonBox5_h14 hx) (fun _ hx ↦ canonBox5_h34 hx)
    fun x hx k ↦ by fin_cases k; exact (canonBox5_invariants_bounds hx).2.1
  exact ⟨hgp5, h1434mix, hinv1, ⟨hdet, hden, hgp_box⟩, hint_pos, hint_eq⟩

/-! ### 2. Erratum 1: Proof of Theorem `\ref{rho}` Naive Slice (`:657–660`, `:712–718`) -/

/-- **Counterexample to the naive unit-weight slice**: on `(G, M) = (ℝˣ, ℝˣ)` with smooth
multiplier `μ g _ = g`, cross-section `K = {1}`, and smooth global right moving frame `ρ x = x⁻¹`
normalized on `K`, the extended point `p = ⟨1, 2⟩` satisfies the moving-frame and cross-section
normalization hypotheses, yet no `g ∈ ℝˣ` moves `p` into the naive slice `K ∩ {x_{m+1} = 1}`, and
the normalized gauge value `p.weight * μ (liftMovingFrame ρ p) p.proj` equals `2 ≠ 1`. -/
theorem erratum_one_naive_slice_counterexample :
    let μ : ℝˣ → ℝˣ → ℝˣ := fun g _ ↦ g
    let K : Set ℝˣ := {(1 : ℝˣ)}
    let ρ : ℝˣ → ℝˣ := fun x ↦ x⁻¹
    let u₂ : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)
    let p : ExtendedManifold μ := ⟨(1 : ℝˣ), u₂⟩
    IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ μ ∧
      MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ ∧
      (∀ y ∈ K, ρ y = 1) ∧
      (∀ x : ℝˣ, ρ x • x ∈ K) ∧
      (¬ ∃ g : ℝˣ, (g • p).proj ∈ K ∧ (g • p).weight = 1) ∧
      p.weight * μ (liftMovingFrame ρ p) p.proj ≠ 1 := by
  intro μ K ρ u₂ p
  have hμ : IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ μ :=
    isSmoothMultiplier_iff.mpr
      ⟨isMultiplier_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩, contMDiff_fst⟩
  have hρ_rf : MovingFrame.IsRightMovingFrame ℝˣ ρ := isRightMovingFrame_inv_units
  have hρ_sm : MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ :=
    isSmoothRightMovingFrameOn_inv_units
  have hK : ∀ y ∈ K, ρ y = 1 := by
    rintro y rfl
    simp [ρ]
  have hnorm : ∀ x : ℝˣ, ρ x • x ∈ K := fun x ↦ by
    simp [ρ, K]
  have hno_slice : ¬ ∃ g : ℝˣ, (g • p).proj ∈ K ∧ (g • p).weight = 1 := by
    rintro ⟨g, hgpK, hgpw⟩
    have hmem : g • (1 : ℝˣ) ∈ Set.univ ∩ K := by
      refine ⟨Set.mem_univ _, ?_⟩
      simpa [p, proj_smul, ExtendedManifold.proj_mk] using hgpK
    have hu_ne : u₂ ≠ (μ (ρ 1) 1)⁻¹ := by
      intro heq
      have hval := congrArg Units.val heq
      simp only [u₂, Units.val_mk0, ρ, μ, inv_one, Units.val_one] at hval
      norm_num at hval
    have hnot := not_mem_section_weight_one_of_ne (μ := μ)
      (hρ_rf.isRightMovingFrameOn Set.univ) (fun y hy ↦ hK y hy.2)
      (Set.mem_univ (1 : ℝˣ)) hu_ne hmem
    exact hnot hgpw
  have hgauge_ne : p.weight * μ (liftMovingFrame ρ p) p.proj ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    simp only [p, u₂, ExtendedManifold.proj_mk, liftMovingFrame_mk, ρ, μ, inv_one,
      Units.val_mk0, Units.val_one, mul_one] at hval
    norm_num at hval
  exact ⟨hμ, hρ_sm, hK, hnorm, hno_slice, hgauge_ne⟩

/-! ### 3. Erratum 2: Theorem `\ref{gt}`(i) Invariant Field Equality (`:804–807`, `:858–878`) -/

/-- **Counterexample to unqualified invariant-field equality and algebraicity**: on
`(G, M) = (ℝˣ, ℝˣ)` with the trivial smooth multiplier `μ₁ ≡ 1` and global smooth right moving
frame `ρ x = x⁻¹`:
1. Every integer-weighted relative invariant on `M` is an absolute invariant and hence constant;
2. `invWeightCoord μ₁ ρ` is a genuine absolute `G`-invariant on `ExtendedManifold μ₁` taking
   distinct values `1 ≠ 2` on the fiber over `1`, so it does not factor through `proj`;
3. `evalPolyOnExtended μ₁ ρ` is injective on `Polynomial (absInvSubring ℝˣ ℝˣ)` whereas
   `evalPolyAt μ₁ ρ` is not injective (`invMultiplier μ₁ ρ = 1` is algebraic over
   `absInvSubring ℝˣ ℝˣ`). -/
theorem erratum_two_invariant_field_counterexample :
    let μ₁ : ℝˣ → ℝˣ → ℝˣ := fun _ _ ↦ 1
    let ρ : ℝˣ → ℝˣ := fun x ↦ x⁻¹
    let u₂ : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)
    IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ μ₁ ∧
      MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ ∧
      (∀ (w : ℤ) (A : ℝˣ → ℝ), IsWeightedRelativeInvariant ℝˣ μ₁ w A →
        ∀ x : ℝˣ, A x = A 1) ∧
      IsAbsoluteInvariant ℝˣ (invWeightCoord μ₁ ρ) ∧
      invWeightCoord μ₁ ρ ⟨1, 1⟩ ≠ invWeightCoord μ₁ ρ ⟨1, u₂⟩ ∧
      (¬ ∃ f : ℝˣ → ℝ, invWeightCoord μ₁ ρ = fun p ↦ f p.proj) ∧
      Function.Injective (evalPolyOnExtended μ₁ ρ) ∧
      ¬ Function.Injective (evalPolyAt μ₁ ρ) := by
  intro μ₁ ρ u₂
  have hμ₁ : IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ μ₁ :=
    isSmoothMultiplier_iff.mpr ⟨isMultiplier_const_one ℝˣ ℝˣ, contMDiff_const⟩
  have hρ_rf : MovingFrame.IsRightMovingFrame ℝˣ ρ := isRightMovingFrame_inv_units
  have hρ_sm : MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ :=
    isSmoothRightMovingFrameOn_inv_units
  have hconst : ∀ (w : ℤ) (A : ℝˣ → ℝ), IsWeightedRelativeInvariant ℝˣ μ₁ w A →
      ∀ x : ℝˣ, A x = A 1 := by
    intro w A hA x
    simpa [μ₁] using (isWeightedRelativeInvariant_iff.mp hA) x 1
  have hinv_ext : IsAbsoluteInvariant ℝˣ (invWeightCoord μ₁ ρ) :=
    isAbsoluteInvariant_invWeightCoord hμ₁.isMultiplier hρ_rf
  have hne : invWeightCoord μ₁ ρ ⟨1, 1⟩ ≠ invWeightCoord μ₁ ρ ⟨1, u₂⟩ := by
    simp [invWeightCoord_apply, invMultiplier_apply, μ₁, u₂]
  have hno_proj : ¬ ∃ f : ℝˣ → ℝ, invWeightCoord μ₁ ρ = fun p ↦ f p.proj := by
    rintro ⟨f, hf⟩
    have h1 := congrFun hf ⟨1, 1⟩
    have h2 := congrFun hf ⟨1, u₂⟩
    simp only [ExtendedManifold.proj_mk] at h1 h2
    exact hne (h1.trans h2.symm)
  have hinj_ext : Function.Injective (evalPolyOnExtended μ₁ ρ) :=
    evalPolyOnExtended_injective μ₁ ρ
  have hninj_base : ¬ Function.Injective (evalPolyAt μ₁ ρ) := by
    rw [evalPolyAt_injective_iff]
    exact not_transcendental_invMultiplier_const_one ρ
  exact ⟨hμ₁, hρ_sm, hconst, hinv_ext, hne, hno_proj, hinj_ext, hninj_base⟩

/-! ### 4. Erratum 3: Printed Section 3.2 Formula for `Δ` (`:1057`) -/

/-- Degenerate denominator formula duplicating the second row `(x₂, y₂)` in the second `2 × 2`
determinant, causing the second term to vanish identically. -/
def printedFrameDelta (p₁ p₂ p₃ p₄ : ℝ × ℝ) : ℝ :=
  delta p₁ p₂ p₃ * delta p₂ p₃ p₄ * det2 p₁ p₄ +
    delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * det2 p₂ p₂

/-- Because `det2 p₂ p₂ = 0`, `printedFrameDelta` collapses identically to its first term. -/
theorem printedFrameDelta_eq (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    printedFrameDelta p₁ p₂ p₃ p₄ = delta p₁ p₂ p₃ * delta p₂ p₃ p₄ * det2 p₁ p₄ := by
  simp only [printedFrameDelta, det2_apply]
  ring

/-- **Counterexample showing `printedFrameDelta` vanishes on general-position points**: the points
`(0, 0), (1, 0), (0, 1), (2, 3)` are in general position (`IsGeneralPosition4`) with nonzero true
denominator `frameDelta`, yet `printedFrameDelta` vanishes identically because `(x₁, y₁) = (0, 0)`
makes `det2 p₁ p₄ = 0` while the second determinant has two identical rows `p₂, p₂`. -/
theorem erratum_three_printed_frameDelta_counterexample :
    let p₁ : ℝ × ℝ := (0, 0)
    let p₂ : ℝ × ℝ := (1, 0)
    let p₃ : ℝ × ℝ := (0, 1)
    let p₄ : ℝ × ℝ := (2, 3)
    IsGeneralPosition4 p₁ p₂ p₃ p₄ ∧
      printedFrameDelta p₁ p₂ p₃ p₄ = 0 ∧
      frameDelta p₁ p₂ p₃ p₄ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isGeneralPosition4_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [delta_eq] <;> norm_num
  · rw [printedFrameDelta_eq, det2_apply]
    norm_num
  · rw [frameDelta_def, delta_eq, delta_eq, delta_eq, delta_eq, det2_apply, det2_apply]
    norm_num

/-! ### 5. Erratum 4: Printed `\eqref{n>4}` Formula (`:1097–1104`) -/

/-- Formula for the invariantized total projective Jacobian with exponent `2n - 1` (instead of
`2n - 9`) and omitted sign `(-1)^(n - 4)`. -/
def printedInvTotalJacobian (n : ℕ) (x : Fin n → ℝ × ℝ) : ℝ :=
  if _ : 4 ≤ n then
    (delta (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) *
      delta (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨3, by omega⟩) *
      delta (x ⟨0, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) *
      delta (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)) ^ (2 * (n : ℤ) - 1) /
      ∏ k : Fin (n - 4),
        mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
          (x ⟨k.val + 4, by omega⟩) ^ 3
  else 0

/-- **Counterexample to the `2n - 1` exponent formula for `n ≥ 4`**: at `n = 5` on the generic
configuration `x₅ = ![(0, 0), (2, 0), (0, 2), (3, 5), (4, 1)]`, all standing general-position and
`mixedComb ≠ 0` hypotheses hold, yet `invTotalJacobian` differs from both
`+printedInvTotalJacobian` and `-printedInvTotalJacobian` (since `|D| = 2880 ≠ 1`), and
`printedInvTotalJacobian` fails the weight `-1` relative-invariant law under `diag(2, 2, 1)`. -/
theorem erratum_four_printed_invTotalJacobian_counterexample :
    let x₅ : Fin 5 → ℝ × ℝ := ![(0, 0), (2, 0), (0, 2), (3, 5), (4, 1)]
    IsGeneralPosition4 (x₅ 0) (x₅ 1) (x₅ 2) (x₅ 3) ∧
      (∀ k : Fin (5 - 4),
        mixedComb (x₅ 0) (x₅ 1) (x₅ 2) (x₅ 3) (x₅ ⟨k.val + 4, by omega⟩) ≠ 0) ∧
      invTotalJacobian (by omega) x₅ ≠ printedInvTotalJacobian 5 x₅ ∧
      invTotalJacobian (by omega) x₅ ≠ -printedInvTotalJacobian 5 x₅ ∧
      printedInvTotalJacobian 5 (diagProjActMat diag221GL.val x₅) ≠
        (totalJacobian diag221GL.val x₅)⁻¹ * printedInvTotalJacobian 5 x₅ := by
  intro x₅
  have hgp : IsGeneralPosition4 (x₅ 0) (x₅ 1) (x₅ 2) (x₅ 3) := by
    rw [isGeneralPosition4_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [delta_eq, x₅]; norm_num
  have hmix : ∀ k : Fin (5 - 4),
      mixedComb (x₅ 0) (x₅ 1) (x₅ 2) (x₅ 3) (x₅ ⟨k.val + 4, by omega⟩) ≠ 0 := by
    intro k
    fin_cases k
    simp [mixedComb_def, delta_eq, x₅]
    norm_num
  have hinv : invTotalJacobian (by omega) x₅ = (-1 : ℝ) * 2880 / 1176 ^ 3 := by
    rw [invTotalJacobian_eq (by omega) hgp hmix]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub, zpow_one,
      Fin.prod_univ_one, Fin.val_zero, zero_add]
    change (-1 : ℝ) * (delta (x₅ 0) (x₅ 1) (x₅ 2) * delta (x₅ 0) (x₅ 1) (x₅ 3) *
        delta (x₅ 0) (x₅ 2) (x₅ 3) * delta (x₅ 1) (x₅ 2) (x₅ 3)) /
        mixedComb (x₅ 0) (x₅ 1) (x₅ 2) (x₅ 3) (x₅ 4) ^ 3 = _
    simp [delta_eq, mixedComb_def, x₅]
    norm_num
  have hprint : printedInvTotalJacobian 5 x₅ = (2880 : ℝ) ^ 9 / 1176 ^ 3 := by
    rw [printedInvTotalJacobian]
    split_ifs
    · simp only [Nat.reduceSub, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub,
        Fin.prod_univ_one, Fin.val_zero, zero_add]
      change (delta (x₅ 0) (x₅ 1) (x₅ 2) * delta (x₅ 0) (x₅ 1) (x₅ 3) *
          delta (x₅ 0) (x₅ 2) (x₅ 3) * delta (x₅ 1) (x₅ 2) (x₅ 3)) ^ (9 : ℤ) /
          mixedComb (x₅ 0) (x₅ 1) (x₅ 2) (x₅ 3) (x₅ 4) ^ 3 = _
      simp [delta_eq, mixedComb_def, x₅]
      norm_num
    · omega
  have hne1 : invTotalJacobian (by omega) x₅ ≠ printedInvTotalJacobian 5 x₅ := by
    rw [hinv, hprint]
    norm_num
  have hne2 : invTotalJacobian (by omega) x₅ ≠ -printedInvTotalJacobian 5 x₅ := by
    rw [hinv, hprint]
    norm_num
  have hnot_rel : printedInvTotalJacobian 5 (diagProjActMat diag221GL.val x₅) ≠
      (totalJacobian diag221GL.val x₅)⁻¹ * printedInvTotalJacobian 5 x₅ := by
    let y₅ : Fin 5 → ℝ × ℝ := ![(0, 0), (4, 0), (0, 4), (6, 10), (8, 2)]
    have hact : diagProjActMat diag221GL.val x₅ = y₅ := by
      funext i
      rw [diagProjActMat_apply, diag221GL_val, diag3Mat_projActMat]
      fin_cases i <;> ext <;> simp [x₅, y₅] <;> norm_num
    have hprint_act : printedInvTotalJacobian 5 (diagProjActMat diag221GL.val x₅) =
        ((737280 : ℝ) ^ 9 / 75264 ^ 3) := by
      rw [hact, printedInvTotalJacobian]
      split_ifs
      · simp only [Nat.reduceSub, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub,
          Fin.prod_univ_one, Fin.val_zero, zero_add]
        change (delta (y₅ 0) (y₅ 1) (y₅ 2) * delta (y₅ 0) (y₅ 1) (y₅ 3) *
            delta (y₅ 0) (y₅ 2) (y₅ 3) * delta (y₅ 1) (y₅ 2) (y₅ 3)) ^ (9 : ℤ) /
            mixedComb (y₅ 0) (y₅ 1) (y₅ 2) (y₅ 3) (y₅ 4) ^ 3 = _
        simp [delta_eq, mixedComb_def, y₅]
        norm_num
      · omega
    have hJ : totalJacobian diag221GL.val x₅ = 1024 := by
      simp only [totalJacobian_apply, singleJacobian_apply, diag221GL_val, diag3Mat_det,
        diag3Mat_projDenom]
      norm_num
    rw [hprint_act, hprint, hJ]
    norm_num
  exact ⟨hgp, hmix, hne1, hne2, hnot_rel⟩

/-! ### 6. Erratum 5: Section 3.2 `n = 3` Weight of `δ₁₂₃` (`:1174`) -/

/-- **Counterexample to weight `-1/3` for `δ₁₂₃` when `n = 3`**: on the non-collinear 3-point
configuration `x₃ = ![(0, 0), (1, 0), (0, 1)]` under the positive-determinant,
positive-denominator projective map `diag221GL = diag(2, 2, 1)` (whose image in `PGL(Fin 3, ℝ)` is
nontrivial), `totalJacobian` equals `64` while `delta` scales from `1` to `4`, refuting both the
real-power (`rpow (-1/3)`) and algebraic (`p = -1, q = 3`) formulations of weight `-1/3`. -/
theorem erratum_five_three_point_weight_counterexample :
    let x₃ : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]
    let gPGL : PGL(Fin 3, ℝ) := ProjGenLinGroup.mk diag221GL
    delta (x₃ 0) (x₃ 1) (x₃ 2) ≠ 0 ∧
      0 < diag221GL.val.det ∧
      (∀ i : Fin 3, 0 < projDenom diag221GL.val (x₃ i)) ∧
      gPGL ≠ 1 ∧
      delta (projActMat diag221GL.val (x₃ 0)) (projActMat diag221GL.val (x₃ 1))
          (projActMat diag221GL.val (x₃ 2)) ≠
        totalJacobian diag221GL.val x₃ ^ ((-1 : ℝ) / 3) * delta (x₃ 0) (x₃ 1) (x₃ 2) ∧
      delta (projActPGL gPGL (x₃ 0)) (projActPGL gPGL (x₃ 1)) (projActPGL gPGL (x₃ 2)) ^ 3 ≠
        totalJacobianPGL gPGL x₃ ^ (-1 : ℤ) * delta (x₃ 0) (x₃ 1) (x₃ 2) ^ 3 := by
  intro x₃ gPGL
  have hd_ne : delta (x₃ 0) (x₃ 1) (x₃ 2) ≠ 0 := by
    simp [delta_eq, x₃]
  have hd_val : delta (x₃ 0) (x₃ 1) (x₃ 2) = 1 := by
    simp [delta_eq, x₃]
  have hdet : 0 < diag221GL.val.det := by
    rw [diag221GL_val, diag3Mat_det]
    norm_num
  have hden : ∀ i : Fin 3, 0 < projDenom diag221GL.val (x₃ i) := by
    intro i
    rw [diag221GL_val, diag3Mat_projDenom]
    norm_num
  have hgPGL : gPGL ≠ 1 := by
    intro h1
    dsimp only [gPGL] at h1
    change ProjGenLinGroup.mk diag221GL = ProjGenLinGroup.mk 1 at h1
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h1
    have hval := congrArg Units.val hu
    rw [Units.val_one, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply] at hval
    have h00 := congrFun (congrFun hval 0) 0
    have h22 := congrFun (congrFun hval 2) 2
    rw [Matrix.mul_diagonal, diag221GL_val] at h00 h22
    simp only [Matrix.one_apply_eq, diag3Mat, Matrix.diagonal_apply_eq] at h00 h22
    have h0_eq : (![2, 2, 1] : Fin 3 → ℝ) 0 = 2 := rfl
    have h2_eq : (![2, 2, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [h0_eq] at h00
    rw [h2_eq] at h22
    linarith
  have hJ : totalJacobian diag221GL.val x₃ = 64 := by
    simp only [totalJacobian_apply, singleJacobian_apply, diag221GL_val, diag3Mat_det,
      diag3Mat_projDenom]
    norm_num
  have hdelta_act :
      delta (projActMat diag221GL.val (x₃ 0)) (projActMat diag221GL.val (x₃ 1))
        (projActMat diag221GL.val (x₃ 2)) = 4 := by
    rw [diag221GL_val, diag3Mat_projActMat, diag3Mat_projActMat, diag3Mat_projActMat, delta_eq]
    simp [x₃]
    norm_num
  have hnrpow :
      delta (projActMat diag221GL.val (x₃ 0)) (projActMat diag221GL.val (x₃ 1))
          (projActMat diag221GL.val (x₃ 2)) ≠
        totalJacobian diag221GL.val x₃ ^ ((-1 : ℝ) / 3) * delta (x₃ 0) (x₃ 1) (x₃ 2) := by
    intro h
    rw [hdelta_act, hd_val, hJ, mul_one] at h
    have hpow := congrArg (fun r : ℝ ↦ r ^ (3 : ℕ)) h
    rw [← Real.rpow_natCast (64 ^ ((-1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
      show ((-1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one] at hpow
    norm_num at hpow
  have hnalg :
      delta (projActPGL gPGL (x₃ 0)) (projActPGL gPGL (x₃ 1)) (projActPGL gPGL (x₃ 2)) ^ 3 ≠
        totalJacobianPGL gPGL x₃ ^ (-1 : ℤ) * delta (x₃ 0) (x₃ 1) (x₃ 2) ^ 3 := by
    simp only [gPGL, projActPGL_mk, totalJacobianPGL_mk]
    rw [hdelta_act, hJ, hd_val]
    norm_num
  exact ⟨hd_ne, hdet, hden, hgPGL, hnrpow, hnalg⟩

/-! ### 7. Erratum 6: Signed Integral Invariance Without `|·|` (`:950`, `:1199–1204`) -/

/-- **Counterexample to signed Euclidean integral invariance without `|·|`**: on `E = ℝ` with the
orientation-reversing map `Φ x = -x` (`det(DΦ) = -1`), compact interval `s = [1, 2]`, and density
`F x = if 0 ≤ x then 1 else -1`, the signed transformation condition `F (Φ x) * det(DΦ) = F x`
holds everywhere on `s`, yet `∫ y in Φ '' s, F y ∂volume = -1 ≠ 1 = ∫ x in s, F x ∂volume`. -/
theorem erratum_six_euclidean_signed_integral_counterexample :
    let Φ : ℝ → ℝ := fun x ↦ -x
    let Φ' : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ
    let s : Set ℝ := Set.Icc 1 2
    let F : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
    MeasurableSet s ∧
      (∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) ∧
      Set.InjOn Φ s ∧
      (∀ x ∈ s, F (Φ x) * (Φ' x).toLinearMap.det = F x) ∧
      ∫ y in Φ '' s, F y ∂volume ≠ ∫ x in s, F x ∂volume := by
  intro Φ Φ' s F
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x := fun x _ ↦
    (hasFDerivAt_id x).neg.hasFDerivWithinAt
  have hinj : Set.InjOn Φ s := fun _ _ _ _ h ↦ neg_inj.mp h
  have hdet : ∀ x : ℝ, (Φ' x).toLinearMap.det = -1 := fun _ ↦ by
    have heq : ((-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
        (-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext
      simp
    simp only [Φ', heq, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one,
      mul_one]
  have hrel : ∀ x ∈ s, F (Φ x) * (Φ' x).toLinearMap.det = F x := by
    intro x hx
    rw [hdet x]
    have h1 : 1 ≤ x := hx.1
    have hneg : ¬ (0 ≤ -x) := by linarith
    have hpos : 0 ≤ x := by linarith
    simp [F, Φ, hneg, hpos]
  have himg : Φ '' s = Set.Icc (-2 : ℝ) (-1) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨-y, ⟨by linarith, by linarith⟩, by ring⟩
  have hlhs : ∫ y in Φ '' s, F y ∂volume = -1 := by
    rw [himg]
    have hcongr : ∫ y in Set.Icc (-2 : ℝ) (-1), F y ∂volume =
        ∫ _ in Set.Icc (-2 : ℝ) (-1), (-1 : ℝ) ∂volume :=
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        have hnot : ¬ (0 ≤ y) := by linarith [hy.2]
        simp [F, hnot]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    norm_num
  have hrhs : ∫ x in s, F x ∂volume = 1 := by
    have hcongr : ∫ x in s, F x ∂volume = ∫ _ in s, (1 : ℝ) ∂volume :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        have hpos : 0 ≤ x := by linarith [hx.1]
        simp [F, hpos]
    dsimp only [s] at hcongr ⊢
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    norm_num
  exact ⟨measurableSet_Icc, hderiv, hinj, hrel, by rw [hlhs, hrhs]; norm_num⟩

/-- **Counterexample to signed projective image integral invariance without `|·|`**: for `n = 5`,
`α = β = 0`, compactly supported positive image function `imageIndicator` on `[-4, 4] × [-4, 4]`,
compact domain `canonBox5`, and the reflection `reflGL = diag(-1, 1, 1) ∈ GL(3, ℝ)`
(with `totalJacobian = -1`), the signed projective image integral has positive value `> 0` on
`canonBox5` and flips sign to `-(∫ x in canonBox5, ...)` under `reflGL`, whereas
`integral_image_projIntegrandAbs_eq` preserves the integral with `|J_inv|`. -/
theorem erratum_six_projective_signed_integral_counterexample :
    IsCompact imageRect ∧
      (∀ p ∈ imageRect, 0 < imageIndicator p) ∧
      MeasurableSet canonBox5 ∧
      IsCompact canonBox5 ∧
      (∀ x ∈ canonBox5, IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3)) ∧
      (∀ x ∈ canonBox5, ∀ i : Fin 5, projDenom reflGL.val (x i) ≠ 0) ∧
      0 < ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume ∧
      ∫ y in diagProjActMat reflGL.val '' canonBox5,
          imageProjIntegrand (by omega) 0 0
            (fun p ↦ imageIndicator (projActMat (reflGL⁻¹).val p)) y ∂volume =
        -(∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume) ∧
      ∫ y in diagProjActMat reflGL.val '' canonBox5,
          imageProjIntegrand (by omega) 0 0
            (fun p ↦ imageIndicator (projActMat (reflGL⁻¹).val p)) y ∂volume ≠
        ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume := by
  have hrect_comp : IsCompact imageRect := isCompact_Icc.prod isCompact_Icc
  have hind_pos : ∀ p ∈ imageRect, 0 < imageIndicator p := fun p hp ↦ by
    simp [imageIndicator, hp]
  have hgp : ∀ x ∈ canonBox5, IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3) :=
    fun x hx ↦ (canonBox5_invariants_bounds hx).1
  have hden : ∀ x ∈ canonBox5, ∀ i : Fin 5, projDenom reflGL.val (x i) ≠ 0 := by
    intro x _ i
    rw [reflGL_val, reflMat, diag3Mat_projDenom]
    exact one_ne_zero
  have hint_pos := integral_canonBox5_pos
  have hflip :
      ∫ y in diagProjActMat reflGL.val '' canonBox5,
          imageProjIntegrand (by omega) 0 0
            (fun p ↦ imageIndicator (projActMat (reflGL⁻¹).val p)) y ∂volume =
        -(∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume) := by
    have : Measure.IsAddHaarMeasure (volume : Measure (Fin 5 → ℝ × ℝ)) := by
      have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
        Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
      exact Measure.pi.isAddHaarMeasure _
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_canonBox5
      (fun x hx ↦ (hasFDerivAt_diagProjActMat reflGL.val x (hden x hx)).hasFDerivWithinAt)
      (injOn_diagProjActMat reflGL hden)]
    have hcongr :
        ∫ x in canonBox5,
            |(diagProjActFDeriv reflGL.val x).det| •
              imageProjIntegrand (by omega) 0 0
                (fun p ↦ imageIndicator (projActMat (reflGL⁻¹).val p))
                (diagProjActMat reflGL.val x) ∂volume =
          ∫ x in canonBox5,
            -(imageProjIntegrand (by omega) 0 0 imageIndicator x) ∂volume := by
      refine setIntegral_congr_fun measurableSet_canonBox5 fun x hx ↦ ?_
      have hmix : ∀ k : Fin (5 - 4),
          mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
            (x ⟨k.val + 4, by omega⟩) ≠ 0 := by
        intro k
        fin_cases k
        exact (canonBox5_invariants_bounds hx).2.1
      rw [imageProjIntegrand_projActMat (by omega) reflGL 0 0 imageIndicator (hden x hx)
          (hgp x hx) (canonBox5_h14 hx) (canonBox5_h34 hx) hmix,
        show (diagProjActFDeriv reflGL.val x).det =
          (diagProjActFDeriv reflGL.val x).toLinearMap.det from rfl,
        det_diagProjActFDeriv reflGL.val x (hden x hx), reflGL_val, totalJacobian_refl,
        smul_eq_mul]
      norm_num
    rw [hcongr, integral_neg]
  have hne :
      ∫ y in diagProjActMat reflGL.val '' canonBox5,
          imageProjIntegrand (by omega) 0 0
            (fun p ↦ imageIndicator (projActMat (reflGL⁻¹).val p)) y ∂volume ≠
        ∫ x in canonBox5, imageProjIntegrand (by omega) 0 0 imageIndicator x ∂volume := by
    rw [hflip]
    linarith
  exact ⟨hrect_comp, hind_pos, measurableSet_canonBox5, isCompact_canonBox5, hgp, hden,
    hint_pos, hflip, hne⟩

end

end Papers.arxiv_2601_06660
