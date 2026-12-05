module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14620.SparsifiedSubmatrix

/-!
# Sparsified Submatrix Selection: `4 × 4` Tridiagonal Counterexample and Witnesses

Formalizes Proposition `prop:greedy_negative_thm` (`L350--371`, proof `L1106--1209`) of
`arXiv:2610.14620v1` under standard Lean axioms, together with joint non-vacuity witnesses for
both the negative proposition (`exists_nonvacuous_greedy_negative_witness`) and the threshold
converse (`exists_nonvacuous_above_threshold_witness`).

## Main declarations

- `prop_greedy_negative_thm`: For every `r ∈ (0, 1)` and
  `0 < δ < 2(1 - r)^3 / ((1 + r)^2 (2 - r))`, constructs a `4 × 4` real symmetric tridiagonal
  matrix `A` and unit initialization `x₀` with `λ_0 = 1`, `λ_1 = 1 - r`, unique leading
  eigenvector `±v_0` supported on `{0, 1, 2}`, `|⟪v_0, x₀⟫|^2 = δ`, and `⟪v_0, x_t⟫ = 0` for
  all `t ≥ 1`.
- `exists_nonvacuous_greedy_negative_witness`: Joint non-vacuity witness instantiating
  `prop_greedy_negative_thm` at `r = 1 / 2` and `δ = 1 / 27`.
- `exists_nonvacuous_above_threshold_witness`: Joint non-vacuity witness on a non-diagonal `3 × 3`
  real symmetric matrix (`A 0 1 ≠ 0`) instantiating
  `sparsifiedSubmatrix_above_threshold_nonzero_overlap`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620v1`):
  - Section 2.2.2 (`prop:greedy_negative_thm`, L350--371) and Section 6
    (`sec:analysis_sparsified_submatrix`, L1106--1209): `prop_greedy_negative_thm`.
  - Section 2.2.2 (`L384--405`): `exists_nonvacuous_above_threshold_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

section Counterexample

private noncomputable def negThreshold (q : ℝ) : ℝ :=
  2 * (1 - q) ^ 3 / ((1 + q) ^ 2 * (2 - q))

private lemma negThreshold_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < negThreshold q := by
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  dsimp only [negThreshold]
  positivity

private lemma negThreshold_strictAnti {r q : ℝ} (hr0 : 0 < r) (hrq : r < q) (hq1 : q < 1) :
    negThreshold q < negThreshold r := by
  have hq0 : 0 < q := hr0.trans hrq
  have h1q : 0 < 1 - q := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h2r : 0 < 2 - r := by linarith
  have hnum : 2 * (1 - q) ^ 3 < 2 * (1 - r) ^ 3 := by
    have hpow := pow_lt_pow_left₀ (show 1 - q < 1 - r by linarith) h1q.le (by decide : 3 ≠ 0)
    linarith
  have hden_pos_q : 0 < (1 + q) ^ 2 * (2 - q) := by positivity
  have hden_pos_r : 0 < (1 + r) ^ 2 * (2 - r) := by positivity
  have hden_lt : (1 + r) ^ 2 * (2 - r) < (1 + q) ^ 2 * (2 - q) := by
    have hpoly : (1 + q) ^ 2 * (2 - q) - (1 + r) ^ 2 * (2 - r) =
        (q - r) * (3 - (q ^ 2 + q * r + r ^ 2)) := by ring
    have h3 : 0 < 3 - (q ^ 2 + q * r + r ^ 2) := by nlinarith
    linarith [mul_pos (sub_pos.mpr hrq) h3]
  dsimp only [negThreshold]
  rw [div_lt_div_iff₀ hden_pos_q hden_pos_r]
  calc
    2 * (1 - q) ^ 3 * ((1 + r) ^ 2 * (2 - r))
        < 2 * (1 - r) ^ 3 * ((1 + r) ^ 2 * (2 - r)) :=
          mul_lt_mul_of_pos_right hnum hden_pos_r
    _ < 2 * (1 - r) ^ 3 * ((1 + q) ^ 2 * (2 - q)) :=
          mul_lt_mul_of_pos_left hden_lt (by positivity)

private lemma exists_q_between {r δ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hδ1 : δ < negThreshold r) :
    ∃ q ∈ Set.Ioo r 1, δ < negThreshold q ∧ negThreshold q < negThreshold r := by
  rcases hr with ⟨hr0, hr1⟩
  have h2r : 0 < 2 - r := by linarith
  have hden_ne : (1 + r) ^ 2 * (2 - r) ≠ 0 := by positivity
  have hcont : ContinuousAt negThreshold r := by
    refine ContinuousAt.div ?_ ?_ hden_ne
    · fun_prop
    · fun_prop
  have hev : ∀ᶠ q in nhds r, δ < negThreshold q :=
    hcont.eventually (lt_mem_nhds hδ1)
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hev
  let q := r + min (ε / 2) ((1 - r) / 2)
  have hqr : r < q := lt_add_of_pos_right r (lt_min (half_pos hε0) (half_pos (sub_pos.mpr hr1)))
  have hq1 : q < 1 := by
    dsimp only [q]
    linarith [min_le_right (ε / 2) ((1 - r) / 2)]
  have hdist : dist q r < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqr)]
    dsimp only [q]
    linarith [min_le_left (ε / 2) ((1 - r) / 2)]
  exact ⟨q, ⟨hqr, hq1⟩, hε hdist, negThreshold_strictAnti hr0 hqr hq1⟩

private noncomputable def rotC (q : ℝ) : ℝ :=
  Real.sqrt ((3 - q) / (3 + 3 * q))

private noncomputable def rotS (q : ℝ) : ℝ :=
  Real.sqrt (4 * q / (3 + 3 * q))

private noncomputable def subD (q : ℝ) : ℝ :=
  Real.sqrt ((1 - q ^ 2) / 2)

private lemma rotC_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < rotC q := by
  have h3q : 0 < 3 - q := by linarith
  exact Real.sqrt_pos.mpr (by positivity)

private lemma rotS_pos {q : ℝ} (hq0 : 0 < q) : 0 < rotS q :=
  Real.sqrt_pos.mpr (by positivity)

private lemma subD_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < subD q :=
  Real.sqrt_pos.mpr (by nlinarith)

private lemma rotC_sq_add_rotS_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    rotC q ^ 2 + rotS q ^ 2 = 1 := by
  have h3q : 0 < 3 - q := by linarith
  dsimp only [rotC, rotS]
  have hne : 1 + q ≠ 0 := by linarith
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hne]
  ring

private lemma subD_mul_rotS_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (subD q * rotS q) ^ 2 = 2 * q * (1 - q) / 3 := by
  dsimp only [subD, rotS]
  rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by positivity)]
  have hne : 1 + q ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma subD_mul_rotC_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (subD q * rotC q) ^ 2 = (1 - q) * (3 - q) / 6 := by
  have h3q : 0 < 3 - q := by linarith
  dsimp only [subD, rotC]
  rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by positivity)]
  have hne : 1 + q ≠ 0 := by linarith
  field_simp [hne]
  ring

private noncomputable def blockC (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := rotC q
  let s := rotS q
  !![c ^ 2 * (1 - q) + s ^ 2 * ((q - 1) / 2), (3 / 2) * (1 - q) * c * s;
     (3 / 2) * (1 - q) * c * s, s ^ 2 * (1 - q) + c ^ 2 * ((q - 1) / 2)]

private noncomputable def counterMat (q r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let C := blockC q
  let d := subD q
  !![C 0 0, C 0 1, 0, 0;
     C 1 0, C 1 1, d, 0;
     0,     d,     q, 0;
     0,     0,     0, 1 - r]

private lemma counterMat_isHermitian (q r : ℝ) : (counterMat q r).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [counterMat, blockC]

private lemma counterMat_tridiagonal (q r : ℝ) :
    ∀ i j : Fin 4, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → counterMat q r i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [counterMat]

private noncomputable def counterInit (q δ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let α := δ / negThreshold q
  WithLp.toLp 2 ![Real.sqrt α, 0, 0, Real.sqrt (1 - α)]

private lemma counterInit_norm {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ)
    (hδq : δ < negThreshold q) : ‖counterInit q δ‖ = 1 := by
  have hpos := negThreshold_pos hq0 hq1
  have hα0 : 0 < δ / negThreshold q := div_pos hδ0 hpos
  have hα1 : δ / negThreshold q < 1 := (div_lt_one hpos).mpr hδq
  have hsq : ‖counterInit q δ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [counterInit, Fin.sum_univ_four, Real.sq_sqrt hα0.le,
      Real.sq_sqrt (sub_nonneg.mpr hα1.le)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private noncomputable def rotH (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - q,           0,           subD q * rotS q;
     0,               (q - 1) / 2, subD q * rotC q;
     subD q * rotS q, subD q * rotC q, q]

private lemma rotH_isHermitian (q : ℝ) : (rotH q).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotH]

private noncomputable def rotQ (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![rotC q, -rotS q, 0;
     rotS q, rotC q,  0;
     0,      0,       1]

private lemma rotQ_inner {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪(rotQ q).toEuclideanLin u, (rotQ q).toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hcs := rotC_sq_add_rotS_sq hq0 hq1
  simp [PiLp.inner_apply, Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, rotQ]
  linear_combination (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) * hcs

private def pad4 (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, w.ofLp 2, 0]

private lemma pad4_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    pad4 (c • w) = c • pad4 w := by
  ext i
  fin_cases i <;> simp [pad4]

private lemma inner_pad4 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪pad4 u, pad4 v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three, pad4]

private lemma counterMat_pad4_rotQ {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (counterMat q r).toEuclideanLin (pad4 ((rotQ q).toEuclideanLin u)) =
      pad4 ((rotQ q).toEuclideanLin ((rotH q).toEuclideanLin u)) := by
  have hcs := rotC_sq_add_rotS_sq hq0 hq1
  ext i
  fin_cases i <;>
    simp [counterMat, blockC, pad4, rotQ, rotH, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_three]
  · linear_combination
      (rotC q * (1 - q) * u.ofLp 0 - rotS q * ((q - 1) / 2) * u.ofLp 1) * hcs
  · linear_combination
      (rotS q * (1 - q) * u.ofLp 0 + rotC q * ((q - 1) / 2) * u.ofLp 1 -
        subD q * u.ofLp 2) * hcs
  · ring

private noncomputable def hLeadVec (q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (3 * (1 + q) * (2 - q)))⁻¹ •
    WithLp.toLp 2 ![Real.sqrt (2 * (1 - q) * (3 - q)),
      Real.sqrt (2 * q * (1 - q)), Real.sqrt (3 * q * (3 - q))]

private lemma hLeadVec_norm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖hLeadVec q‖ = 1 := by
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h3q : 0 < 3 - q := by linarith
  let N := Real.sqrt (3 * (1 + q) * (2 - q))
  have hN_pos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  let raw : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.sqrt (2 * (1 - q) * (3 - q)),
      Real.sqrt (2 * q * (1 - q)), Real.sqrt (3 * q * (3 - q))]
  have hraw_sq : ‖raw‖ ^ 2 = N ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [raw, N, Fin.sum_univ_three, Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 - q) * (3 - q)),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * q * (1 - q)),
      Real.sq_sqrt (by positivity : 0 ≤ 3 * q * (3 - q)),
      Real.sq_sqrt (by positivity : 0 ≤ 3 * (1 + q) * (2 - q))]
    ring
  have hraw_norm : ‖raw‖ = N := (sq_eq_sq₀ (norm_nonneg _) hN_pos.le).mp hraw_sq
  change ‖N⁻¹ • raw‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos), hraw_norm,
    inv_mul_cancel₀ hN_pos.ne']

private lemma hLeadVec_eig {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (rotH q).toEuclideanLin (hLeadVec q) = (1 : ℝ) • hLeadVec q := by
  have h1q : 0 < 1 - q := by linarith
  have h3q : 0 < 3 - q := by linarith
  dsimp only [hLeadVec]
  rw [map_smul, one_smul]
  congr 1
  let a₀ := Real.sqrt (2 * (1 - q) * (3 - q))
  let a₁ := Real.sqrt (2 * q * (1 - q))
  let a₂ := Real.sqrt (3 * q * (3 - q))
  have hds2 : subD q * rotS q * a₂ = q * a₀ := by
    rw [← Real.sqrt_sq (mul_pos (subD_pos hq0 hq1) (rotS_pos hq0)).le,
      subD_mul_rotS_sq hq0 hq1, ← Real.sqrt_mul (by positivity)]
    have hid : 2 * q * (1 - q) / 3 * (3 * q * (3 - q)) = q ^ 2 * (2 * (1 - q) * (3 - q)) := by
      ring
    rw [hid, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq0.le]
  have hdc2 : subD q * rotC q * a₂ = ((3 - q) / 2) * a₁ := by
    rw [← Real.sqrt_sq (mul_pos (subD_pos hq0 hq1) (rotC_pos hq0 hq1)).le,
      subD_mul_rotC_sq hq0 hq1, ← Real.sqrt_mul (by positivity)]
    have hid : (1 - q) * (3 - q) / 6 * (3 * q * (3 - q)) =
        ((3 - q) / 2) ^ 2 * (2 * q * (1 - q)) := by
      ring
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hds0 : subD q * rotS q * a₀ = (2 * (1 - q) / 3) * a₂ := by
    rw [← Real.sqrt_sq (mul_pos (subD_pos hq0 hq1) (rotS_pos hq0)).le,
      subD_mul_rotS_sq hq0 hq1, ← Real.sqrt_mul (by positivity)]
    have hid : 2 * q * (1 - q) / 3 * (2 * (1 - q) * (3 - q)) =
        (2 * (1 - q) / 3) ^ 2 * (3 * q * (3 - q)) := by
      ring
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hdc1 : subD q * rotC q * a₁ = ((1 - q) / 3) * a₂ := by
    rw [← Real.sqrt_sq (mul_pos (subD_pos hq0 hq1) (rotC_pos hq0 hq1)).le,
      subD_mul_rotC_sq hq0 hq1, ← Real.sqrt_mul (by positivity)]
    have hid : (1 - q) * (3 - q) / 6 * (2 * q * (1 - q)) =
        ((1 - q) / 3) ^ 2 * (3 * q * (3 - q)) := by
      ring
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ext i
  fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, rotH]
  · linear_combination hds2
  · linear_combination hdc2
  · linear_combination hds0 + hdc1

private lemma rotQ_hLeadVec_coords {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 0 = Real.sqrt (negThreshold q) ∧
      0 < ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 1 ∧
      0 < ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 2 := by
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h3q : 0 < 3 - q := by linarith
  let N := Real.sqrt (3 * (1 + q) * (2 - q))
  have hN_pos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  let a₀ := Real.sqrt (2 * (1 - q) * (3 - q))
  let a₁ := Real.sqrt (2 * q * (1 - q))
  let a₂ := Real.sqrt (3 * q * (3 - q))
  have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr (by positivity)
  have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr (by positivity)
  have ha₂_pos : 0 < a₂ := Real.sqrt_pos.mpr (by positivity)
  have hc_pos := rotC_pos hq0 hq1
  have hs_pos := rotS_pos hq0
  have h0_eq : rotC q * a₀ - rotS q * a₁ =
      Real.sqrt (6 * (1 - q) ^ 3 / (1 + q)) := by
    let b := Real.sqrt (2 * (1 - q) / (3 * (1 + q)))
    have hca₀ : rotC q * a₀ = (3 - q) * b := by
      have hmul : rotC q * a₀ =
          Real.sqrt ((3 - q) / (3 + 3 * q) * (2 * (1 - q) * (3 - q))) := by
        dsimp only [rotC, a₀]
        rw [← Real.sqrt_mul (by positivity)]
      have hid : (3 - q) / (3 + 3 * q) * (2 * (1 - q) * (3 - q)) =
          (3 - q) ^ 2 * (2 * (1 - q) / (3 * (1 + q))) := by
        have hne : 1 + q ≠ 0 := by linarith
        field_simp [hne]
      rw [hmul, hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hsa₁ : rotS q * a₁ = 2 * q * b := by
      have hmul : rotS q * a₁ =
          Real.sqrt (4 * q / (3 + 3 * q) * (2 * q * (1 - q))) := by
        dsimp only [rotS, a₁]
        rw [← Real.sqrt_mul (by positivity)]
      have hid : 4 * q / (3 + 3 * q) * (2 * q * (1 - q)) =
          (2 * q) ^ 2 * (2 * (1 - q) / (3 * (1 + q))) := by
        have hne : 1 + q ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hmul, hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [hca₀, hsa₁]
    have hdiff : (3 - q) * b - 2 * q * b = 3 * (1 - q) * b := by ring
    rw [hdiff, ← Real.sqrt_sq (show 0 ≤ 3 * (1 - q) by linarith), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have hne : 1 + q ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hc0_eq : ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 0 =
      N⁻¹ * (rotC q * a₀ - rotS q * a₁) := by
    simp [hLeadVec, rotQ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
  have hc1_eq : ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 1 =
      N⁻¹ * (rotS q * a₀ + rotC q * a₁) := by
    simp [hLeadVec, rotQ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
  have hc2_eq : ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 2 = N⁻¹ * a₂ := by
    simp [hLeadVec, rotQ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc0_eq, h0_eq, inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
    congr 1
    dsimp only [negThreshold]
    have hne1 : 1 + q ≠ 0 := by linarith
    have hne2 : 2 - q ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  · rw [hc1_eq]; positivity
  · rw [hc2_eq]; positivity

private noncomputable def hGenVec (q μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![subD q * rotS q / (μ - (1 - q)),
    subD q * rotC q / (μ - (q - 1) / 2), 1]

private noncomputable def hUnitVec (q μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖hGenVec q μ‖⁻¹ • hGenVec q μ

private lemma hUnitVec_norm (q μ : ℝ) : ‖hUnitVec q μ‖ = 1 := by
  have hne : hGenVec q μ ≠ 0 := by
    intro h0
    have h2 : (hGenVec q μ).ofLp 2 = 0 := by simp [h0]
    simp [hGenVec] at h2
  dsimp only [hUnitVec]
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private lemma hUnitVec_eig {q μ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hμ : μ = q - 1 ∨ μ = (1 - q) / 2) :
    (rotH q).toEuclideanLin (hUnitVec q μ) = μ • hUnitVec q μ := by
  dsimp only [hUnitVec]
  rw [map_smul, smul_comm]
  congr 1
  have hd1 : μ - (1 - q) ≠ 0 := by rcases hμ with rfl | rfl <;> linarith
  have hd2 : μ - (q - 1) / 2 ≠ 0 := by rcases hμ with rfl | rfl <;> linarith
  have hds2 := subD_mul_rotS_sq hq0 hq1
  have hdc2 := subD_mul_rotC_sq hq0 hq1
  have hrow1 : (q - 1) / 2 * (subD q * rotC q / (μ - (q - 1) / 2)) + subD q * rotC q =
      μ * (subD q * rotC q / (μ - (q - 1) / 2)) := by
    have hdiv : (μ - (q - 1) / 2) * (subD q * rotC q / (μ - (q - 1) / 2)) = subD q * rotC q :=
      mul_div_cancel₀ _ hd2
    linear_combination -hdiv
  ext i
  fin_cases i
  · simp [hGenVec, rotH, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    field_simp [hd1]; ring
  · dsimp
    have h1' : (rotH q *ᵥ (hGenVec q μ).ofLp) 1 =
        (q - 1) / 2 * (subD q * rotC q / (μ - (q - 1) / 2)) + subD q * rotC q := by
      simp [hGenVec, rotH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1'' : (hGenVec q μ).ofLp 1 = subD q * rotC q / (μ - (q - 1) / 2) := rfl
    rw [h1', h1'', hrow1]
  · dsimp
    have h2' : (rotH q *ᵥ (hGenVec q μ).ofLp) 2 =
        (subD q * rotS q) ^ 2 / (μ - (1 - q)) +
          (subD q * rotC q) ^ 2 / (μ - (q - 1) / 2) + q := by
      simp [hGenVec, rotH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have h2'' : (hGenVec q μ).ofLp 2 = 1 := rfl
    have h1q : 1 - q ≠ 0 := by linarith
    have hrow : (subD q * rotS q) ^ 2 / (μ - (1 - q)) +
        (subD q * rotC q) ^ 2 / (μ - (q - 1) / 2) + q = μ := by
      rw [hds2, hdc2]
      rcases hμ with rfl | rfl
      · have hs1 : (2 * q * (1 - q) / 3) / (q - 1 - (1 - q)) = -q / 3 := by
          rw [show q - 1 - (1 - q) = -2 * (1 - q) by ring]
          field_simp [h1q]
        have hc1 : ((1 - q) * (3 - q) / 6) / (q - 1 - (q - 1) / 2) = -(3 - q) / 3 := by
          rw [show q - 1 - (q - 1) / 2 = -(1 - q) / 2 by ring]
          field_simp [h1q]; ring
        rw [hs1, hc1]; ring
      · have hs2 : (2 * q * (1 - q) / 3) / ((1 - q) / 2 - (1 - q)) = -4 * q / 3 := by
          rw [show (1 - q) / 2 - (1 - q) = -(1 - q) / 2 by ring]
          field_simp [h1q]; ring
        have hc2 : ((1 - q) * (3 - q) / 6) / ((1 - q) / 2 - (q - 1) / 2) = (3 - q) / 6 := by
          rw [show (1 - q) / 2 - (q - 1) / 2 = 1 - q by ring]
          field_simp [h1q]
        rw [hs2, hc2]; ring
    rw [h2', h2'', mul_one, hrow]

private lemma rotH_orthog_of_ne {q μ ν : ℝ} (u v : EuclideanSpace ℝ (Fin 3))
    (hu : (rotH q).toEuclideanLin u = μ • u) (hv : (rotH q).toEuclideanLin v = ν • v)
    (hne : μ ≠ ν) : ⟪u, v⟫_ℝ = 0 := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (rotH_isHermitian q)
  have h1 : ⟪(rotH q).toEuclideanLin u, v⟫_ℝ = μ * ⟪u, v⟫_ℝ := by
    rw [hu, inner_smul_left, starRingEnd_apply, star_trivial]
  have h2 : ⟪(rotH q).toEuclideanLin u, v⟫_ℝ = ν * ⟪u, v⟫_ℝ := by
    rw [hsym u v, hv, inner_smul_right]
  have hmul : (μ - ν) * ⟪u, v⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma step1_blockC_mulVec_norm_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (y0 y1 : ℝ) :
    (blockC q 0 0 * y0 + blockC q 0 1 * y1) ^ 2 +
        (blockC q 1 0 * y0 + blockC q 1 1 * y1) ^ 2 ≤
      (1 - q) ^ 2 * (y0 ^ 2 + y1 ^ 2) := by
  have hcs := rotC_sq_add_rotS_sq hq0 hq1
  let c := rotC q
  let s := rotS q
  have hcs0 : c ^ 2 + s ^ 2 - 1 = 0 := by dsimp only [c, s]; linarith
  let u0 := c * y0 + s * y1
  let u1 := -s * y0 + c * y1
  have hu_norm : u0 ^ 2 + u1 ^ 2 = y0 ^ 2 + y1 ^ 2 := by
    have hid : (u0 ^ 2 + u1 ^ 2) - (y0 ^ 2 + y1 ^ 2) =
        (c ^ 2 + s ^ 2 - 1) * (y0 ^ 2 + y1 ^ 2) := by
      dsimp only [u0, u1]; ring
    rw [hcs0, zero_mul, sub_eq_zero] at hid
    exact hid
  have hr0 : blockC q 0 0 * y0 + blockC q 0 1 * y1 =
      c * ((1 - q) * u0) - s * ((q - 1) / 2 * u1) := by
    dsimp only [blockC, u0, u1, c, s]; simp; ring
  have hr1 : blockC q 1 0 * y0 + blockC q 1 1 * y1 =
      s * ((1 - q) * u0) + c * ((q - 1) / 2 * u1) := by
    dsimp only [blockC, u0, u1, c, s]; simp; ring
  have hquad :
      (c * ((1 - q) * u0) - s * ((q - 1) / 2 * u1)) ^ 2 +
        (s * ((1 - q) * u0) + c * ((q - 1) / 2 * u1)) ^ 2 =
      (1 - q) ^ 2 * u0 ^ 2 + ((q - 1) / 2) ^ 2 * u1 ^ 2 := by
    have hid :
        ((c * ((1 - q) * u0) - s * ((q - 1) / 2 * u1)) ^ 2 +
          (s * ((1 - q) * u0) + c * ((q - 1) / 2 * u1)) ^ 2) -
          ((1 - q) ^ 2 * u0 ^ 2 + ((q - 1) / 2) ^ 2 * u1 ^ 2) =
        (c ^ 2 + s ^ 2 - 1) * ((1 - q) ^ 2 * u0 ^ 2 + ((q - 1) / 2) ^ 2 * u1 ^ 2) := by
      ring
    rw [hcs0, zero_mul, sub_eq_zero] at hid
    exact hid
  have hcoeff : ((q - 1) / 2) ^ 2 ≤ (1 - q) ^ 2 := by
    have h1q : 0 ≤ 1 - q := by linarith
    nlinarith
  rw [hr0, hr1, hquad, ← hu_norm]
  nlinarith [sq_nonneg u1]

private lemma step1_support_subset {q r δ : ℝ} (hrq : r < q) (hr0 : 0 < r) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδq : δ < negThreshold q) {x₁ : EuclideanSpace ℝ (Fin 4)}
    (hstep : IsSparsifiedSubmatrixStep (counterMat q r) (counterMat_isHermitian q r)
      (counterInit q δ) x₁) :
    vecSupport x₁ ⊆ {3} := by
  classical
  have hq0 : 0 < q := hr0.trans hrq
  have hpos := negThreshold_pos hq0 hq1
  have hα0 : 0 < δ / negThreshold q := div_pos hδ0 hpos
  have hα1 : δ / negThreshold q < 1 := (div_lt_one hpos).mpr hδq
  have hsupp0 : vecSupport (counterInit q δ) = {0, 3} := by
    ext k
    rw [mem_vecSupport_iff]
    fin_cases k
    · change Real.sqrt (δ / negThreshold q) ≠ 0 ↔ _
      simp [Real.sqrt_ne_zero'.mpr hα0]
    · simp [counterInit]
    · simp [counterInit]
    · change Real.sqrt (1 - δ / negThreshold q) ≠ 0 ↔ _
      simp [Real.sqrt_ne_zero'.mpr (sub_pos.mpr hα1)]
  have hc01_pos : 0 < counterMat q r 1 0 := by
    have hc := rotC_pos hq0 hq1
    have hs := rotS_pos hq0
    have h1q : 0 < 1 - q := by linarith
    change 0 < 3 / 2 * (1 - q) * rotC q * rotS q
    positivity
  have hS1 : supportExpandStep (counterMat q r) (vecSupport (counterInit q δ)) = {0, 1, 3} := by
    rw [hsupp0]
    ext k
    rw [mem_supportExpandStep_iff]
    fin_cases k
    · simp
    · refine iff_of_true (Or.inr ⟨0, by simp, hc01_pos.ne'⟩) (by simp)
    · refine iff_of_false ?_ (by simp)
      rintro (h | ⟨j, hj, hne⟩)
      · simp at h
      · rcases Finset.mem_insert.mp hj with rfl | hj3
        · simp [counterMat] at hne
        · rw [Finset.mem_singleton.mp hj3] at hne; simp [counterMat] at hne
    · simp
  let S₁ := supportExpandStep (counterMat q r) (vecSupport (counterInit q δ))
  have hS1_eq : S₁ = {0, 1, 3} := hS1
  rw [isSparsifiedSubmatrixStep_def] at hstep
  rcases hstep with ⟨μ, xTilde, hl, rfl⟩
  have h0S : (0 : Fin 4) ∈ S₁ := by rw [hS1_eq]; simp
  have h1S : (1 : Fin 4) ∈ S₁ := by rw [hS1_eq]; simp
  have h2S : (2 : Fin 4) ∉ S₁ := by rw [hS1_eq]; simp
  have h3S : (3 : Fin 4) ∈ S₁ := by rw [hS1_eq]; simp
  let e3 : EuclideanSpace ℝ S₁ :=
    WithLp.toLp 2 fun i : S₁ ↦ if i.1 = 3 then 1 else 0
  have he3_norm : ‖e3‖ = 1 := by
    have hsq : ‖e3‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single ⟨3, h3S⟩]
      · simp [e3]
      · intro i _ hi
        have hne : i.1 ≠ 3 := fun h ↦ hi (Subtype.ext h)
        simp [e3, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have he3_eig :
      ((counterMat q r).finsetPrincipalSubmatrix S₁).toEuclideanLin e3 = (1 - r) • e3 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.finsetPrincipalSubmatrix_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨3, h3S⟩]
    · have hi : i.1 ∈ ({0, 1, 3} : Finset (Fin 4)) := hS1_eq ▸ i.2
      rcases Finset.mem_insert.mp hi with hi0 | hi13
      · simp [e3, hi0, counterMat]
      · rcases Finset.mem_insert.mp hi13 with hi1 | hi3
        · simp [e3, hi1, counterMat]
        · have hi3' : i.1 = 3 := Finset.mem_singleton.mp hi3
          simp [e3, hi3', counterMat]
    · intro j _ hj
      have hne : j.1 ≠ 3 := fun h ↦ hj (Subtype.ext h)
      simp [e3, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hμ_ge : 1 - r ≤ |μ| := by
    have hbd := abs_re_inner_toEuclideanLin_le hl e3
    rw [he3_eig, inner_smul_right, real_inner_self_eq_norm_sq, he3_norm, one_pow, mul_one,
      RCLike.re_to_real, abs_of_pos (sub_pos.mpr (hrq.trans hq1))] at hbd
    simpa [he3_norm] using hbd
  have hl_eig := ((isLeadingEigenpair_def _ _ _ _).mp hl).1
  rw [isEigenpair_def] at hl_eig
  have hemb : (embedPrincipalSubmatrix (counterMat q r) S₁).toEuclideanLin (embedVec S₁ xTilde) =
      μ • embedVec S₁ xTilde := by
    rw [toEuclideanLin_embedPrincipalSubmatrix_embedVec, hl_eig.2, embedVec_smul]
    simp
  let y0 : ℝ := xTilde.ofLp ⟨0, h0S⟩
  let y1 : ℝ := xTilde.ofLp ⟨1, h1S⟩
  have hy2_zero : (embedVec S₁ xTilde).ofLp 2 = 0 := embedVec_apply_notMem xTilde h2S
  have hrow0 : blockC q 0 0 * y0 + blockC q 0 1 * y1 = μ * y0 := by
    have he := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 0) hemb
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, embedPrincipalSubmatrix_apply, PiLp.smul_apply, smul_eq_mul,
      embedVec_apply_mem _ h0S, embedVec_apply_mem _ h1S, hy2_zero] at he
    have h00 : (if (0 : Fin 4) ∈ S₁ ∧ (0 : Fin 4) ∈ S₁ then counterMat q r 0 0 else 0) =
        blockC q 0 0 := by simp [h0S, counterMat]
    have h01 : (if (0 : Fin 4) ∈ S₁ ∧ (1 : Fin 4) ∈ S₁ then counterMat q r 0 1 else 0) =
        blockC q 0 1 := by simp [h0S, h1S, counterMat]
    have h03 : (if (0 : Fin 4) ∈ S₁ ∧ (3 : Fin 4) ∈ S₁ then counterMat q r 0 3 else 0) = 0 := by
      simp [counterMat]
    rw [h00, h01, h03] at he
    simpa [y0, y1] using he
  have hrow1 : blockC q 1 0 * y0 + blockC q 1 1 * y1 = μ * y1 := by
    have he := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 1) hemb
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, embedPrincipalSubmatrix_apply, PiLp.smul_apply, smul_eq_mul,
      embedVec_apply_mem _ h0S, embedVec_apply_mem _ h1S, hy2_zero] at he
    have h10 : (if (1 : Fin 4) ∈ S₁ ∧ (0 : Fin 4) ∈ S₁ then counterMat q r 1 0 else 0) =
        blockC q 1 0 := by simp [h0S, h1S, counterMat]
    have h11 : (if (1 : Fin 4) ∈ S₁ ∧ (1 : Fin 4) ∈ S₁ then counterMat q r 1 1 else 0) =
        blockC q 1 1 := by simp [h1S, counterMat]
    have h13 : (if (1 : Fin 4) ∈ S₁ ∧ (3 : Fin 4) ∈ S₁ then counterMat q r 1 3 else 0) = 0 := by
      simp [counterMat]
    rw [h10, h11, h13] at he
    simpa [y0, y1] using he
  have hquad_le := step1_blockC_mulVec_norm_sq hq0 hq1 y0 y1
  rw [hrow0, hrow1] at hquad_le
  have hsq_lt : (1 - q) ^ 2 < μ ^ 2 := by
    rw [← sq_abs μ]
    have h1q : 0 < 1 - q := by linarith
    have hlt : 1 - q < |μ| := lt_of_lt_of_le (by linarith) hμ_ge
    nlinarith
  have hy_zero : y0 ^ 2 + y1 ^ 2 = 0 := by
    have hmul : (μ ^ 2 - (1 - q) ^ 2) * (y0 ^ 2 + y1 ^ 2) ≤ 0 := by linarith
    have hle : y0 ^ 2 + y1 ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hsq_lt)
    exact le_antisymm hle (by positivity)
  have hy0 : y0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg y0, sq_nonneg y1])
  have hy1 : y1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg y0, sq_nonneg y1])
  intro k hk
  rw [mem_vecSupport_iff] at hk
  rw [Finset.mem_singleton]
  by_contra hk3
  have hkS : k ∈ S₁ := vecSupport_embedVec_subset S₁ xTilde ((mem_vecSupport_iff _ k).mpr hk)
  rw [hS1_eq] at hkS
  rcases Finset.mem_insert.mp hkS with rfl | hk13
  · rw [embedVec_apply_mem _ h0S] at hk; exact hk hy0
  · rcases Finset.mem_insert.mp hk13 with rfl | hk3'
    · rw [embedVec_apply_mem _ h1S] at hk; exact hk hy1
    · exact hk3 (Finset.mem_singleton.mp hk3')

private noncomputable def counterVecs (q : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![pad4 ((rotQ q).toEuclideanLin (hLeadVec q)),
    WithLp.toLp 2 ![0, 0, 0, 1],
    pad4 ((rotQ q).toEuclideanLin (hUnitVec q (q - 1))),
    pad4 ((rotQ q).toEuclideanLin (hUnitVec q ((1 - q) / 2)))]

private lemma counterVecs_orthonormal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Orthonormal ℝ (counterVecs q) := by
  let u0 := hLeadVec q
  let u2 := hUnitVec q (q - 1)
  let u3 := hUnitVec q ((1 - q) / 2)
  let v1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
  have hu0_eig := hLeadVec_eig hq0 hq1
  have hu2_eig := hUnitVec_eig hq0 hq1 (Or.inl rfl)
  have hu3_eig := hUnitVec_eig hq0 hq1 (Or.inr rfl)
  have hnorm_pad : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      ‖pad4 ((rotQ q).toEuclideanLin u)‖ = 1 := fun u hu ↦ by
    have hsq : ‖pad4 ((rotQ q).toEuclideanLin u)‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_pad4, rotQ_inner hq0 hq1,
        real_inner_self_eq_norm_sq, hu]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv1_norm : ‖v1‖ = 1 := by
    have hsq : ‖v1‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v1, Fin.sum_univ_four]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv1_orth : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪pad4 u, v1⟫_ℝ = 0 := fun u ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_four, pad4, v1]
  have horth_pad : ∀ {u u' : EuclideanSpace ℝ (Fin 3)} {μ ν : ℝ},
      (rotH q).toEuclideanLin u = μ • u → (rotH q).toEuclideanLin u' = ν • u' → μ ≠ ν →
      ⟪pad4 ((rotQ q).toEuclideanLin u), pad4 ((rotQ q).toEuclideanLin u')⟫_ℝ = 0 :=
    fun hu hu' hne ↦ by
      rw [inner_pad4, rotQ_inner hq0 hq1]
      exact rotH_orthog_of_ne _ _ hu hu' hne
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hnorm_pad u0 (hLeadVec_norm hq0 hq1)
    · exact hv1_norm
    · exact hnorm_pad u2 (hUnitVec_norm q _)
    · exact hnorm_pad u3 (hUnitVec_norm q _)
  · fin_cases i <;> fin_cases j <;> dsimp only [counterVecs]
    · exact absurd rfl hij
    · exact hv1_orth _
    · exact horth_pad hu0_eig hu2_eig (by linarith)
    · exact horth_pad hu0_eig hu3_eig (by linarith)
    · rw [real_inner_comm]; exact hv1_orth _
    · exact absurd rfl hij
    · rw [real_inner_comm]; exact hv1_orth _
    · rw [real_inner_comm]; exact hv1_orth _
    · rw [real_inner_comm]; exact horth_pad hu0_eig hu2_eig (by linarith)
    · exact hv1_orth _
    · exact absurd rfl hij
    · exact horth_pad hu2_eig hu3_eig (by linarith)
    · rw [real_inner_comm]; exact horth_pad hu0_eig hu3_eig (by linarith)
    · exact hv1_orth _
    · rw [real_inner_comm]; exact horth_pad hu2_eig hu3_eig (by linarith)
    · exact absurd rfl hij

private noncomputable def counterBasis {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  have hortho := counterVecs_orthonormal hq0 hq1
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let bas := basisOfOrthonormalOfCardEqFinrank hortho hcard
  have hcoe : (bas : Fin 4 → EuclideanSpace ℝ (Fin 4)) = counterVecs q := by
    ext i k
    simp [bas, coe_basisOfOrthonormalOfCardEqFinrank]
  bas.toOrthonormalBasis (by rw [hcoe]; exact hortho)

private lemma counterBasis_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : Fin 4) :
    counterBasis hq0 hq1 i = counterVecs q i := by
  dsimp only [counterBasis]
  rw [Module.Basis.coe_toOrthonormalBasis]
  ext k
  simp [coe_basisOfOrthonormalOfCardEqFinrank]

private lemma counterMat_isEigenSystem {q r : ℝ} (hrq : r < q) (hr0 : 0 < r) (hq1 : q < 1) :
    IsEigenSystem (counterMat q r) 4 ![1, 1 - r, q - 1, (1 - q) / 2]
      (counterBasis (hr0.trans hrq) hq1) := by
  have hq0 : 0 < q := hr0.trans hrq
  have hr1 : r < 1 := hrq.trans hq1
  rw [isEigenSystem_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [counterBasis_apply]
    fin_cases i
    · dsimp [counterVecs]
      rw [counterMat_pad4_rotQ hq0 hq1, hLeadVec_eig hq0 hq1, one_smul, one_smul]
    · dsimp [counterVecs]
      ext k
      fin_cases k <;> simp [counterMat]
    · dsimp [counterVecs]
      rw [counterMat_pad4_rotQ hq0 hq1, hUnitVec_eig hq0 hq1 (Or.inl rfl), map_smul, pad4_smul]
    · dsimp [counterVecs]
      rw [counterMat_pad4_rotQ hq0 hq1, hUnitVec_eig hq0 hq1 (Or.inr rfl), map_smul, pad4_smul]
  · let f : Fin 4 → ℝ := fun k ↦ |(![1, 1 - r, q - 1, (1 - q) / 2] : Fin 4 → ℝ) k|
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = 1 - r := by simp [f, abs_of_pos (sub_pos.mpr hr1)]
    have hf2 : f 2 = 1 - q := by
      have hneg : q - 1 < 0 := by linarith
      simp [f, abs_of_neg hneg]
    have hf3 : f 3 = (1 - q) / 2 := by
      simp [f, abs_of_pos (half_pos (sub_pos.mpr hq1))]
    change f j ≤ f i
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first | exact absurd hij (by decide) | exact le_rfl | linarith

private lemma counterMat_leading_eigenvector_unique {q r : ℝ} (hr0 : 0 < r) (hrq : r < q)
    (hq1 : q < 1) (u : EuclideanSpace ℝ (Fin 4))
    (hu : IsLeadingEigenpair (counterMat q r) (counterMat_isHermitian q r) 1 u) :
    u = counterBasis (hr0.trans hrq) hq1 0 ∨ u = -counterBasis (hr0.trans hrq) hq1 0 := by
  have hq0 : 0 < q := hr0.trans hrq
  have hr1 : r < 1 := hrq.trans hq1
  let A := counterMat q r
  let lam : Fin 4 → ℝ := ![1, 1 - r, q - 1, (1 - q) / 2]
  let v := counterBasis hq0 hq1
  have hsys : IsEigenSystem A 4 lam v := counterMat_isEigenSystem hrq hr0 hq1
  have hAb := ((isEigenSystem_def A 4 lam v).mp hsys).1
  have hu_eig := ((isLeadingEigenpair_def A (counterMat_isHermitian q r) 1 u).mp hu).1
  rw [isEigenpair_def] at hu_eig
  obtain ⟨hu_norm, hu_mul⟩ := hu_eig
  have hparseval_Au : ∑ i : Fin 4, lam i ^ 2 * ‖⟪v i, u⟫_ℝ‖ ^ 2 = 1 := by
    rw [← norm_sq_toEuclideanLin_eq_sum A v lam hAb u, hu_mul]
    simp [hu_norm]
  have hparseval_u : ∑ i : Fin 4, ‖⟪v i, u⟫_ℝ‖ ^ 2 = 1 := by
    rw [v.sum_sq_norm_inner_right u, hu_norm, one_pow]
  have hdiff :
      (1 - lam 1 ^ 2) * ‖⟪v 1, u⟫_ℝ‖ ^ 2 +
        (1 - lam 2 ^ 2) * ‖⟪v 2, u⟫_ℝ‖ ^ 2 +
        (1 - lam 3 ^ 2) * ‖⟪v 3, u⟫_ℝ‖ ^ 2 = 0 := by
    rw [Fin.sum_univ_four] at hparseval_Au hparseval_u
    have h0 : lam 0 = 1 := rfl
    rw [h0, one_pow, one_mul] at hparseval_Au
    linarith
  have h1_pos : 0 < 1 - lam 1 ^ 2 := by
    have h1 : lam 1 = 1 - r := rfl
    rw [h1]
    nlinarith
  have h2_pos : 0 < 1 - lam 2 ^ 2 := by
    have h2 : lam 2 = q - 1 := rfl
    rw [h2]
    nlinarith
  have h3_pos : 0 < 1 - lam 3 ^ 2 := by
    have h3 : lam 3 = (1 - q) / 2 := rfl
    rw [h3]
    nlinarith
  have h1_nn : 0 ≤ (1 - lam 1 ^ 2) * ‖⟪v 1, u⟫_ℝ‖ ^ 2 := mul_nonneg h1_pos.le (sq_nonneg _)
  have h2_nn : 0 ≤ (1 - lam 2 ^ 2) * ‖⟪v 2, u⟫_ℝ‖ ^ 2 := mul_nonneg h2_pos.le (sq_nonneg _)
  have h3_nn : 0 ≤ (1 - lam 3 ^ 2) * ‖⟪v 3, u⟫_ℝ‖ ^ 2 := mul_nonneg h3_pos.le (sq_nonneg _)
  have hc1 : ⟪v 1, u⟫_ℝ = 0 := by
    have hz : (1 - lam 1 ^ 2) * ‖⟪v 1, u⟫_ℝ‖ ^ 2 = 0 := by linarith
    have hsq : ‖⟪v 1, u⟫_ℝ‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left h1_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hc2 : ⟪v 2, u⟫_ℝ = 0 := by
    have hz : (1 - lam 2 ^ 2) * ‖⟪v 2, u⟫_ℝ‖ ^ 2 = 0 := by linarith
    have hsq : ‖⟪v 2, u⟫_ℝ‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left h2_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hc3 : ⟪v 3, u⟫_ℝ = 0 := by
    have hz : (1 - lam 3 ^ 2) * ‖⟪v 3, u⟫_ℝ‖ ^ 2 = 0 := by linarith
    have hsq : ‖⟪v 3, u⟫_ℝ‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left h3_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hu_repr : u = ⟪v 0, u⟫_ℝ • v 0 := by
    conv_lhs => rw [← v.sum_repr' u]
    rw [Fin.sum_univ_four, hc1, hc2, hc3]
    simp
  have hc0_sq : ⟪v 0, u⟫_ℝ ^ 2 = 1 := by
    rw [Fin.sum_univ_four, hc1, hc2, hc3] at hparseval_u
    simpa [Real.norm_eq_abs, sq_abs] using hparseval_u
  rcases sq_eq_one_iff.mp hc0_sq with hc0 | hc0
  · left; rw [hu_repr, hc0, one_smul]
  · right; rw [hu_repr, hc0, neg_one_smul]

/-- Proposition `prop:greedy_negative_thm` (`L350--371`, proof `L1106--1209`): for any relative gap
`r ∈ (0, 1)` and initial squared overlap `0 < δ < 2(1 - r)^3 / ((1 + r)^2 (2 - r))`, there exists
a `4 × 4` real symmetric tridiagonal matrix `A` and unit vector `x₀` with `λ_0 = 1`,
`λ_1 = 1 - r`, unique leading eigenvector `±v_0` with `supp(v_0) = {0, 1, 2}`,
`|⟪v_0, x₀⟫|^2 = δ`, and `⟪v_0, x_t⟫ = 0` for all `t ≥ 1`. -/
theorem prop_greedy_negative_thm (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 2 * (1 - r) ^ 3 / ((1 + r) ^ 2 * (2 - r))) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian) (x₀ : EuclideanSpace ℝ (Fin 4))
      (lam : Fin 4 → ℝ) (v : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))),
      A.IsTridiagonal ∧
      (∀ i j : Fin 4, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → A i j = 0) ∧
      ‖x₀‖ = 1 ∧
      IsEigenSystem A 4 lam v ∧ IsLeadingEigenpair A hA 1 (v 0) ∧
      lam 0 = 1 ∧ lam 1 = 1 - r ∧
      (∀ u : EuclideanSpace ℝ (Fin 4), IsLeadingEigenpair A hA 1 u → u = v 0 ∨ u = -v 0) ∧
      vecSupport (v 0) = {0, 1, 2} ∧
      |⟪v 0, x₀⟫_ℝ| ^ 2 = δ ∧
      (∃ x : ℕ → EuclideanSpace ℝ (Fin 4), IsSparsifiedSubmatrixSeq A hA x₀ x) ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin 4),
        IsSparsifiedSubmatrixSeq A hA x₀ x → ∀ t : ℕ, 1 ≤ t → ⟪v 0, x t⟫_ℝ = 0 := by
  classical
  obtain ⟨q, ⟨hrq, hq1⟩, hδq, _⟩ := exists_q_between hr hδ1
  have hr0 : 0 < r := hr.1
  have hq0 : 0 < q := hr0.trans hrq
  let A := counterMat q r
  let hA := counterMat_isHermitian q r
  let x₀ := counterInit q δ
  let lam : Fin 4 → ℝ := ![1, 1 - r, q - 1, (1 - q) / 2]
  let v := counterBasis hq0 hq1
  have hsys : IsEigenSystem A 4 lam v := counterMat_isEigenSystem hrq hr0 hq1
  have hv0 : v 0 = pad4 ((rotQ q).toEuclideanLin (hLeadVec q)) := by
    dsimp only [v]
    rw [counterBasis_apply]
    rfl
  have hx₀_norm : ‖x₀‖ = 1 := counterInit_norm hq0 hq1 hδ0 hδq
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hx₀_norm; exact hx₀_norm)
  have hlead : IsLeadingEigenpair A hA 1 (v 0) := by
    have h := hsys.isLeadingEigenpair_zero hA (by decide)
    change IsLeadingEigenpair A hA (lam 0) (v 0) at h
    have hlam0 : lam 0 = 1 := rfl
    rwa [hlam0] at h
  refine ⟨A, hA, x₀, lam, v, (Matrix.isTridiagonal_iff).mpr (counterMat_tridiagonal q r),
    counterMat_tridiagonal q r, hx₀_norm, hsys,
    hlead, rfl, rfl,
    counterMat_leading_eigenvector_unique hr0 hrq hq1, ?_, ?_,
    exists_isSparsifiedSubmatrixSeq hA hx₀_ne, ?_⟩
  · rw [hv0]
    obtain ⟨hc0, hc1, hc2⟩ := rotQ_hLeadVec_coords hq0 hq1
    have hc0_pos : 0 < ((rotQ q).toEuclideanLin (hLeadVec q)).ofLp 0 := by
      rw [hc0]; exact Real.sqrt_pos.mpr (negThreshold_pos hq0 hq1)
    ext k
    rw [mem_vecSupport_iff]
    fin_cases k
    · exact iff_of_true hc0_pos.ne' (by simp)
    · exact iff_of_true hc1.ne' (by simp)
    · exact iff_of_true hc2.ne' (by simp)
    · exact iff_of_false (by simp [pad4]) (by simp)
  · rw [hv0]
    obtain ⟨hc0, _, _⟩ := rotQ_hLeadVec_coords hq0 hq1
    have hpos := negThreshold_pos hq0 hq1
    have hinner : ⟪pad4 ((rotQ q).toEuclideanLin (hLeadVec q)), x₀⟫_ℝ = Real.sqrt δ := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      have h0 : (pad4 ((rotQ q).toEuclideanLin (hLeadVec q))).ofLp 0 =
          Real.sqrt (negThreshold q) := hc0
      have h3 : (pad4 ((rotQ q).toEuclideanLin (hLeadVec q))).ofLp 3 = 0 := by simp [pad4]
      have hx1 : x₀.ofLp 1 = 0 := by simp [x₀, counterInit]
      have hx2 : x₀.ofLp 2 = 0 := by simp [x₀, counterInit]
      have hx0 : x₀.ofLp 0 = Real.sqrt (δ / negThreshold q) := by simp [x₀, counterInit]
      rw [h0, h3, hx0, hx1, hx2, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply,
        RCLike.inner_apply]
      simp only [conj_trivial, mul_zero, zero_mul, add_zero]
      rw [mul_comm, ← Real.sqrt_mul hpos.le, mul_div_cancel₀ δ hpos.ne']
    rw [hinner, abs_of_nonneg (Real.sqrt_nonneg δ), Real.sq_sqrt hδ0.le]
  · intro x hseq t ht
    rw [isSparsifiedSubmatrixSeq_def] at hseq
    have hsub : ∀ k : ℕ, vecSupport (x (k + 1)) ⊆ {3} := by
      intro k
      induction k with
      | zero =>
        have hstep0 : IsSparsifiedSubmatrixStep A hA x₀ (x 1) := by
          simpa [hseq.1] using hseq.2 0
        exact step1_support_subset hrq hr0 hq1 hδ0 hδq hstep0
      | succ k ih =>
        have hstepk := hseq.2 (k + 1)
        rw [isSparsifiedSubmatrixStep_def] at hstepk
        rcases hstepk with ⟨μ, xTilde, -, hxt⟩
        rw [hxt]
        refine (vecSupport_embedVec_subset _ _).trans ?_
        have hS_sub : supportExpandStep A (vecSupport (x (k + 1))) ⊆ supportExpandStep A {3} :=
          supportExpandStep_mono A ih
        refine hS_sub.trans ?_
        intro m hm
        rw [mem_supportExpandStep_iff] at hm
        rw [Finset.mem_singleton]
        rcases hm with hm3 | ⟨j, hj, hAmj⟩
        · exact Finset.mem_singleton.mp hm3
        · rw [Finset.mem_singleton.mp hj] at hAmj
          fin_cases m
          · exfalso; apply hAmj; simp [A, counterMat]
          · exfalso; apply hAmj; simp [A, counterMat]
          · exfalso; apply hAmj; simp [A, counterMat]
          · rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hxk : vecSupport (x (k + 1)) ⊆ {3} := hsub k
    have hv0_3 : (v 0).ofLp 3 = 0 := by rw [hv0]; simp [pad4]
    have hzero_coord : ∀ i : Fin 4, i ≠ 3 → (x (k + 1)).ofLp i = 0 := fun i hi ↦ by
      by_contra hne
      have hi3 := hxk ((mem_vecSupport_iff (x (k + 1)) i).mpr hne)
      exact hi (Finset.mem_singleton.mp hi3)
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [hv0_3, hzero_coord 0 (by decide), hzero_coord 1 (by decide),
      hzero_coord 2 (by decide)]

end Counterexample

section NonVacuity

private noncomputable def aboveThreshVecs : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![(4 / 5 : ℝ), 3 / 5, 0],
    WithLp.toLp 2 ![(-3 / 5 : ℝ), 4 / 5, 0],
    WithLp.toLp 2 ![(0 : ℝ), 0, 1]]

private lemma aboveThreshVecs_orthonormal : Orthonormal ℝ aboveThreshVecs := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  fin_cases i <;> fin_cases j <;> simp [aboveThreshVecs] <;> norm_num

private noncomputable def aboveThreshMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(41 / 50 : ℝ), 6 / 25, 0;
     6 / 25,        17 / 25, 0;
     0,             0,       1 / 4]

private lemma aboveThreshMat_isHermitian : aboveThreshMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aboveThreshMat]

/-- Joint non-vacuity witness for `prop_greedy_negative_thm` instantiating `r = 1 / 2` and
`δ = 1 / 27` (`1 / 27 < 2 / 27`). -/
theorem exists_nonvacuous_greedy_negative_witness :
    ∃ (r δ : ℝ), r = 1 / 2 ∧ δ = 1 / 27 ∧
      r ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < δ ∧
      δ < 2 * (1 - r) ^ 3 / ((1 + r) ^ 2 * (2 - r)) ∧
      ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian) (x₀ : EuclideanSpace ℝ (Fin 4))
        (lam : Fin 4 → ℝ) (v : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))),
        A.IsTridiagonal ∧
        (∀ i j : Fin 4, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → A i j = 0) ∧
        ‖x₀‖ = 1 ∧
        IsEigenSystem A 4 lam v ∧ IsLeadingEigenpair A hA 1 (v 0) ∧
        lam 0 = 1 ∧ lam 1 = 1 - r ∧
        (∀ u : EuclideanSpace ℝ (Fin 4), IsLeadingEigenpair A hA 1 u → u = v 0 ∨ u = -v 0) ∧
        vecSupport (v 0) = {0, 1, 2} ∧
        |⟪v 0, x₀⟫_ℝ| ^ 2 = δ ∧
        (∃ x : ℕ → EuclideanSpace ℝ (Fin 4), IsSparsifiedSubmatrixSeq A hA x₀ x) ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin 4),
          IsSparsifiedSubmatrixSeq A hA x₀ x → ∀ t : ℕ, 1 ≤ t → ⟪v 0, x t⟫_ℝ = 0 := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ0 : (0 : ℝ) < 1 / 27 := by norm_num
  have hδ1 : (1 / 27 : ℝ) < 2 * (1 - (1 / 2 : ℝ)) ^ 3 / ((1 + 1 / 2) ^ 2 * (2 - 1 / 2)) := by
    norm_num
  exact ⟨1 / 2, 1 / 27, rfl, rfl, hr, hδ0, hδ1,
    prop_greedy_negative_thm (1 / 2) hr (1 / 27) hδ0 hδ1⟩

/-- Joint non-vacuity witness on a non-diagonal `3 × 3` real symmetric matrix (`A 0 1 ≠ 0`)
confirming that all hypotheses of `sparsifiedSubmatrix_above_threshold_nonzero_overlap` hold
jointly and entail its conclusion. -/
theorem exists_nonvacuous_above_threshold_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
      (lam : Fin 3 → ℝ) (v : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
      (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℕ → EuclideanSpace ℝ (Fin 3)),
      2 ≤ Fintype.card (Fin 3) ∧ A 0 1 ≠ 0 ∧
      IsEigenSystem A (Fintype.card (Fin 3)) lam v ∧
      lam ⟨0, by omega⟩ = 1 ∧
      r ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin 3, i ≠ ⟨0, by omega⟩ → |lam i| ≤ 1 - r) ∧
      ‖x₀‖ = 1 ∧
      2 * (1 - r) ^ 3 / ((1 + r) ^ 2 * (2 - r)) < ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2 ∧
      IsSparsifiedSubmatrixSeq A hA x₀ x ∧
      ∀ t : ℕ, 1 ≤ t →
        1 - r < RCLike.re ⟪x t, A.toEuclideanLin (x t)⟫_ℝ ∧ ⟪v ⟨0, by omega⟩, x t⟫_ℝ ≠ 0 := by
  let A := aboveThreshMat
  have hA : A.IsHermitian := aboveThreshMat_isHermitian
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let bas := basisOfOrthonormalOfCardEqFinrank aboveThreshVecs_orthonormal hcard
  have hcoe : (bas : Fin 3 → EuclideanSpace ℝ (Fin 3)) = aboveThreshVecs := by
    ext i k
    simp [bas, coe_basisOfOrthonormalOfCardEqFinrank]
  let v : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    bas.toOrthonormalBasis (by rw [hcoe]; exact aboveThreshVecs_orthonormal)
  have hv_eq : ∀ i : Fin 3, v i = aboveThreshVecs i := fun i ↦ by
    change (bas.toOrthonormalBasis _) i = aboveThreshVecs i
    rw [Module.Basis.coe_toOrthonormalBasis, hcoe]
  let lam : Fin 3 → ℝ := ![(1 : ℝ), 1 / 2, 1 / 4]
  have hsys3 : IsEigenSystem A 3 lam v := by
    rw [isEigenSystem_def]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hv_eq i]
      fin_cases i <;>
        · ext k
          fin_cases k <;>
            simp [A, aboveThreshMat, aboveThreshVecs, lam, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply] <;>
            norm_num
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact le_rfl
        | (simp [lam]; norm_num)
  have hsys : IsEigenSystem A (Fintype.card (Fin 3)) lam v := hsys3
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrest : ∀ i : Fin 3, i ≠ ⟨0, by omega⟩ → |lam i| ≤ 1 - (1 / 2 : ℝ) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [lam]; norm_num
    · simp [lam]; norm_num
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x₀, Fin.sum_univ_three]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hx₀_norm; exact hx₀_norm)
  have hinner : ⟪v ⟨0, by omega⟩, x₀⟫_ℝ = 4 / 5 := by
    change ⟪v 0, x₀⟫_ℝ = 4 / 5
    rw [hv_eq 0, PiLp.inner_apply, Fin.sum_univ_three]
    simp [aboveThreshVecs, x₀]
  have hoverlap :
      2 * (1 - (1 / 2 : ℝ)) ^ 3 / ((1 + 1 / 2) ^ 2 * (2 - 1 / 2)) <
        ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2 := by
    rw [hinner]
    norm_num
  obtain ⟨x, hseq⟩ := exists_isSparsifiedSubmatrixSeq hA hx₀_ne
  have hA01 : A 0 1 ≠ 0 := by
    simp [A, aboveThreshMat]
  exact ⟨A, hA, lam, v, 1 / 2, x₀, x, by decide, hA01, hsys, rfl, hr, hrest, hx₀_norm,
    hoverlap, hseq, sparsifiedSubmatrix_above_threshold_nonzero_overlap (by decide) hsys rfl hr
      hrest hx₀_norm hoverlap hseq⟩

end NonVacuity

end Papers.arxiv_2610_14620
