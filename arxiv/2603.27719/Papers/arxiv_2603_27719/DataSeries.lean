module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Del Gaudio, Manos Chatzakis,
   Gayathiri Ravendirane, Botao Peng, Themis Palpanas, "DaiSy: A Library for Scalable Data
   Series Similarity Search", arXiv:2603.27719, https://arxiv.org/abs/2603.27719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data Series, Euclidean Distances, Early Abandoning, and Z-Normalization

This module formalizes the foundational data series definitions, Euclidean (`L2` and `L2 Squared`)
distance measures, early-abandoning distance evaluation, and z-normalization properties described
in Sections 2 and 3.2–3.3 of Del Gaudio et al., *DaiSy: A Library for Scalable Data Series
Similarity Search* (`arXiv:2603.27719`, `main.tex:142, 148, 237–246`).

## Main definitions

- `Papers.arxiv_2603_27719.DataSeries`: real-valued data series of length `n`, modeled on
  Mathlib's canonical `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2603_27719.TimestampedSeries`: sequence of value-position pairs
  `(u_i, t_i)` (`main.tex:142`) with canonical projection `toDataSeries`.
- `Papers.arxiv_2603_27719.l2Dist` and `Papers.arxiv_2603_27719.l2Sq`: Euclidean distance
  and squared Euclidean distance (`main.tex:148`).
- `Papers.arxiv_2603_27719.l2SqEarlyAbandon`: early-terminating squared Euclidean distance
  evaluation against a best-so-far threshold (`main.tex:240`).
- `Papers.arxiv_2603_27719.zNormalize`: z-normalization of a data series (`main.tex:245`).

## Main results

- `l2Dist_eq_sqrt_l2Sq` and `l2Dist_le_iff_l2Sq_le`: exact formula and order-equivalence of
  `L2` and `L2 Squared` (`main.tex:148`).
- `l2SqEarlyAbandon_eq_none_iff` and `l2SqEarlyAbandon_eq_some_iff`: exact correctness of
  early-terminating partial-sum evaluation (`main.tex:240`).
- `seriesMean_zNormalize`, `seriesVariance_zNormalize`, `seriesStdDev_zNormalize`,
  `zNormalize_affine`, and `l2Sq_zNormalize_eq_pearson`: mean `0`, standard deviation `1`,
  positive affine invariance, and Pearson-correlation identity for z-normalized series
  (`main.tex:245`).
-/

public section

namespace Papers.arxiv_2603_27719

/-- A real-valued data series (or vector) of dimensionality `n`, represented canonically in
Mathlib's Euclidean `L²` space `EuclideanSpace ℝ (Fin n)` (`main.tex:142, 148`). -/
public abbrev DataSeries (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- A timestamped data series `S = {p₁, …, pₙ}` where each point `pᵢ = (uᵢ, tᵢ)` records a
value `uᵢ` at position `tᵢ` (`main.tex:142`). -/
@[ext] public structure TimestampedSeries (n : ℕ) where
  /-- Value coordinate `uᵢ` at index `i`. -/
  value : Fin n → ℝ
  /-- Position (or timestamp) coordinate `tᵢ` at index `i`. -/
  position : Fin n → ℝ

/-- Canonical projection of a timestamped data series onto its `DataSeries n` of values. -/
public def TimestampedSeries.toDataSeries {n : ℕ} (S : TimestampedSeries n) : DataSeries n :=
  WithLp.toLp 2 S.value

/-- Coordinate value of the canonical projection `S.toDataSeries`. -/
public theorem TimestampedSeries.toDataSeries_apply {n : ℕ}
    (S : TimestampedSeries n) (i : Fin n) :
    S.toDataSeries i = S.value i := by
  rfl

/-- Constant data series taking value `c` at every index `i : Fin n`. -/
public def constSeries (n : ℕ) (c : ℝ) : DataSeries n :=
  WithLp.toLp 2 (fun _ : Fin n ↦ c)

/-- Coordinate value of a constant data series. -/
public theorem constSeries_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    constSeries n c i = c := by
  rfl

/-- Euclidean (`L2`) distance between two data series `T` and `S` of length `n`
(`main.tex:148`). -/
public noncomputable def l2Dist {n : ℕ} (T S : DataSeries n) : ℝ :=
  dist T S

/-- Squared Euclidean (`L2 Squared`) distance `∑ i, (T i - S i) ^ 2` between two data series
(`main.tex:148`). -/
public def l2Sq {n : ℕ} (T S : DataSeries n) : ℝ :=
  ∑ i : Fin n, (T i - S i) ^ 2

/-- Coordinate-sum formula for `l2Sq`. -/
public theorem l2Sq_eq_sum {n : ℕ} (T S : DataSeries n) :
    l2Sq T S = ∑ i : Fin n, (T i - S i) ^ 2 := by
  rfl

/-- `L2 Squared` equals the square of the Euclidean distance `dist T S`. -/
public theorem l2Sq_eq_dist_sq {n : ℕ} (T S : DataSeries n) :
    l2Sq T S = l2Dist T S ^ 2 := by
  unfold l2Sq l2Dist
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Exact `L2` distance formula `L2S(T, S) = √(∑ i, (T i - S i) ^ 2)` (`main.tex:148`). -/
public theorem l2Dist_eq_sqrt_l2Sq {n : ℕ} (T S : DataSeries n) :
    l2Dist T S = Real.sqrt (l2Sq T S) := by
  rw [l2Sq_eq_dist_sq]
  unfold l2Dist
  rw [Real.sqrt_sq dist_nonneg]

/-- Euclidean `L2` distance is symmetric. -/
public theorem l2Dist_symm {n : ℕ} (T S : DataSeries n) :
    l2Dist T S = l2Dist S T := by
  unfold l2Dist
  exact dist_comm T S

/-- Squared Euclidean distance is nonnegative. -/
public theorem l2Sq_nonneg {n : ℕ} (T S : DataSeries n) : 0 ≤ l2Sq T S := by
  unfold l2Sq
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (T i - S i)

/-- Squared Euclidean distance from a series to itself is zero. -/
@[simp] public theorem l2Sq_self {n : ℕ} (S : DataSeries n) : l2Sq S S = 0 := by
  simp [l2Sq]

/-- Squared Euclidean distance is symmetric. -/
public theorem l2Sq_symm {n : ℕ} (T S : DataSeries n) : l2Sq T S = l2Sq S T := by
  unfold l2Sq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Squared Euclidean distance vanishes if and only if the two series are equal. -/
public theorem l2Sq_eq_zero_iff {n : ℕ} (T S : DataSeries n) :
    l2Sq T S = 0 ↔ T = S := by
  rw [l2Sq_eq_dist_sq, sq_eq_zero_iff]
  exact dist_eq_zero

/-- Order-equivalence between `L2` and `L2 Squared` (`main.tex:148`): replacing Euclidean
distance by squared Euclidean distance preserves all distance comparisons. -/
public theorem l2Dist_le_iff_l2Sq_le {n : ℕ} (T₁ T₂ S : DataSeries n) :
    l2Dist T₁ S ≤ l2Dist T₂ S ↔ l2Sq T₁ S ≤ l2Sq T₂ S := by
  rw [l2Dist_eq_sqrt_l2Sq, l2Dist_eq_sqrt_l2Sq,
    Real.sqrt_le_sqrt_iff (l2Sq_nonneg T₂ S)]

/-- Strict order-equivalence between `L2` and `L2 Squared` (`main.tex:148`). -/
public theorem l2Dist_lt_iff_l2Sq_lt {n : ℕ} (T₁ T₂ S : DataSeries n) :
    l2Dist T₁ S < l2Dist T₂ S ↔ l2Sq T₁ S < l2Sq T₂ S := by
  rw [l2Dist_eq_sqrt_l2Sq, l2Dist_eq_sqrt_l2Sq,
    Real.sqrt_lt_sqrt_iff (l2Sq_nonneg T₁ S)]

/-! ### Early-Terminating Squared Euclidean Distance (`main.tex:240`) -/

/-- Partial squared Euclidean distance accumulated over the first `m` coordinates (`i.1 < m`). -/
public def l2SqPrefix {n : ℕ} (T S : DataSeries n) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), (T i - S i) ^ 2

@[simp] public theorem l2SqPrefix_zero {n : ℕ} (T S : DataSeries n) :
    l2SqPrefix T S 0 = 0 := by
  simp [l2SqPrefix]

/-- Stepping the prefix length from `m` to `m + 1` adds the `m`-th squared difference when
`m < n`. -/
public theorem l2SqPrefix_succ_of_lt {n : ℕ} (T S : DataSeries n) {m : ℕ} (hm : m < n) :
    l2SqPrefix T S (m + 1) = l2SqPrefix T S m + (T ⟨m, hm⟩ - S ⟨m, hm⟩) ^ 2 := by
  unfold l2SqPrefix
  have hset :
      Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Partial squared Euclidean sums are monotonically non-decreasing in the prefix length. -/
public theorem l2SqPrefix_mono {n : ℕ} (T S : DataSeries n) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    l2SqPrefix T S m₁ ≤ l2SqPrefix T S m₂ := by
  unfold l2SqPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ sq_nonneg _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Once `m ≥ n`, the partial sum equals the full squared Euclidean distance. -/
public theorem l2SqPrefix_eq_l2Sq {n : ℕ} (T S : DataSeries n) {m : ℕ} (hm : n ≤ m) :
    l2SqPrefix T S m = l2Sq T S := by
  unfold l2SqPrefix l2Sq
  have hset : Finset.univ.filter (fun i : Fin n ↦ i.1 < m) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le i.2 hm
  rw [hset]

/-- Every partial squared Euclidean sum is bounded above by the full `L2 Squared` distance. -/
public theorem l2SqPrefix_le_l2Sq {n : ℕ} (T S : DataSeries n) (m : ℕ) :
    l2SqPrefix T S m ≤ l2Sq T S := by
  by_cases hm : m ≤ n
  · calc
      l2SqPrefix T S m ≤ l2SqPrefix T S n := l2SqPrefix_mono T S hm
      _ = l2Sq T S := l2SqPrefix_eq_l2Sq T S le_rfl
  · rw [l2SqPrefix_eq_l2Sq T S (le_of_not_ge hm)]

private noncomputable def l2SqEarlyAbandonAux {n : ℕ} (T S : DataSeries n) (bsf : ℝ) :
    ∀ (m : ℕ), m ≤ n → ℝ → Option ℝ
  | m, hm, acc =>
      if hlt : m < n then
        let acc' := acc + (T ⟨m, hlt⟩ - S ⟨m, hlt⟩) ^ 2
        if bsf < acc' then
          none
        else
          l2SqEarlyAbandonAux T S bsf (m + 1) hlt acc'
      else
        if bsf < acc then none else some acc
termination_by m _ _ => n - m

/-- Early-terminating `L2 Squared` evaluation against an upper bound `bsf` (`main.tex:240`).
Stops and returns `none` as soon as the partial squared distance strictly exceeds `bsf`;
otherwise finishes and returns `some (l2Sq T S)`. -/
public noncomputable def l2SqEarlyAbandon {n : ℕ} (T S : DataSeries n) (bsf : ℝ) : Option ℝ :=
  if bsf < 0 then none else l2SqEarlyAbandonAux T S bsf 0 (Nat.zero_le n) 0

private theorem l2SqEarlyAbandonAux_spec {n : ℕ} (T S : DataSeries n) (bsf : ℝ) :
    ∀ (k m : ℕ), n - m = k → (hm : m ≤ n) →
      l2SqPrefix T S m ≤ bsf →
      (l2SqEarlyAbandonAux T S bsf m hm (l2SqPrefix T S m) =
        if bsf < l2Sq T S then none else some (l2Sq T S))
  | 0, m, hk, hm, _ => by
      have hmn : m = n := by omega
      subst hmn
      unfold l2SqEarlyAbandonAux
      simp only [lt_self_iff_false, ↓reduceDIte]
      rw [l2SqPrefix_eq_l2Sq T S le_rfl]
  | k + 1, m, hk, hm, _ => by
      have hlt : m < n := by omega
      unfold l2SqEarlyAbandonAux
      simp only [hlt, ↓reduceDIte]
      have hstep :
          l2SqPrefix T S m + (T ⟨m, hlt⟩ - S ⟨m, hlt⟩) ^ 2 = l2SqPrefix T S (m + 1) :=
        (l2SqPrefix_succ_of_lt T S hlt).symm
      rw [hstep]
      by_cases hgt : bsf < l2SqPrefix T S (m + 1)
      · have hfull : bsf < l2Sq T S := lt_of_lt_of_le hgt (l2SqPrefix_le_l2Sq T S (m + 1))
        simp [hgt, hfull]
      · simp only [hgt, ↓reduceIte]
        exact l2SqEarlyAbandonAux_spec T S bsf k (m + 1) (by omega) hlt (le_of_not_gt hgt)

/-- Exact characterization of `l2SqEarlyAbandon` (`main.tex:240`): early termination returns
`none` if and only if the true `L2 Squared` distance strictly exceeds `bsf`, and returns
`some (l2Sq T S)` otherwise. -/
public theorem l2SqEarlyAbandon_eq {n : ℕ} (T S : DataSeries n) (bsf : ℝ) :
    l2SqEarlyAbandon T S bsf = if bsf < l2Sq T S then none else some (l2Sq T S) := by
  unfold l2SqEarlyAbandon
  by_cases hneg : bsf < 0
  · have hlt : bsf < l2Sq T S := lt_of_lt_of_le hneg (l2Sq_nonneg T S)
    simp [hneg, hlt]
  · simp only [hneg, ↓reduceIte]
    have hzero : l2SqPrefix T S 0 ≤ bsf := by
      rw [l2SqPrefix_zero]
      exact le_of_not_gt hneg
    simpa [l2SqPrefix_zero] using
      l2SqEarlyAbandonAux_spec T S bsf n 0 (by omega) (Nat.zero_le n) hzero

/-- Early abandoning prunes a candidate (`none`) if and only if `bsf < l2Sq T S`. -/
public theorem l2SqEarlyAbandon_eq_none_iff {n : ℕ} (T S : DataSeries n) (bsf : ℝ) :
    l2SqEarlyAbandon T S bsf = none ↔ bsf < l2Sq T S := by
  rw [l2SqEarlyAbandon_eq]
  split_ifs with h <;> simp [h]

/-- Early abandoning returns `some d` if and only if `d = l2Sq T S` and `l2Sq T S ≤ bsf`. -/
public theorem l2SqEarlyAbandon_eq_some_iff {n : ℕ} (T S : DataSeries n) (bsf d : ℝ) :
    l2SqEarlyAbandon T S bsf = some d ↔ d = l2Sq T S ∧ l2Sq T S ≤ bsf := by
  rw [l2SqEarlyAbandon_eq]
  split_ifs with h
  · constructor
    · intro h'
      cases h'
    · intro ⟨_, hle⟩
      exact absurd h (not_lt_of_ge hle)
  · simp only [Option.some.injEq, eq_comm]
    exact ⟨fun hd ↦ ⟨hd, le_of_not_gt h⟩, fun ⟨hd, _⟩ ↦ hd⟩

/-! ### Z-Normalization (`main.tex:244–246`) -/

/-- Arithmetic mean `(1 / n) ∑ i, S i` of a data series `S` of length `n`. -/
public noncomputable def seriesMean {n : ℕ} (S : DataSeries n) : ℝ :=
  (∑ i : Fin n, S i) / (n : ℝ)

/-- Population variance `(1 / n) ∑ i, (S i - μ)^2` of a data series `S`. -/
public noncomputable def seriesVariance {n : ℕ} (S : DataSeries n) : ℝ :=
  (∑ i : Fin n, (S i - seriesMean S) ^ 2) / (n : ℝ)

/-- Population standard deviation `√(seriesVariance S)` of a data series `S`. -/
public noncomputable def seriesStdDev {n : ℕ} (S : DataSeries n) : ℝ :=
  Real.sqrt (seriesVariance S)

/-- Z-normalized data series with entries `(S i - μ) / σ` (`main.tex:245`). -/
public noncomputable def zNormalize {n : ℕ} (S : DataSeries n) : DataSeries n :=
  WithLp.toLp 2 (fun i : Fin n ↦ (S i - seriesMean S) / seriesStdDev S)

/-- Coordinate-sum formula for `seriesMean`. -/
public theorem seriesMean_eq_sum_div {n : ℕ} (S : DataSeries n) :
    seriesMean S = (∑ i : Fin n, S i) / (n : ℝ) := by
  rfl

/-- Coordinate-sum formula for `seriesVariance`. -/
public theorem seriesVariance_eq_sum_div {n : ℕ} (S : DataSeries n) :
    seriesVariance S = (∑ i : Fin n, (S i - seriesMean S) ^ 2) / (n : ℝ) := by
  rfl

/-- Square-root formula for `seriesStdDev`. -/
public theorem seriesStdDev_eq_sqrt {n : ℕ} (S : DataSeries n) :
    seriesStdDev S = Real.sqrt (seriesVariance S) := by
  rfl

/-- Coordinate value of a z-normalized data series. -/
public theorem zNormalize_apply {n : ℕ} (S : DataSeries n) (i : Fin n) :
    zNormalize S i = (S i - seriesMean S) / seriesStdDev S := by
  rfl

/-- Population variance of any data series is nonnegative. -/
public theorem seriesVariance_nonneg {n : ℕ} (S : DataSeries n) :
    0 ≤ seriesVariance S := by
  unfold seriesVariance
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Population standard deviation is nonnegative. -/
public theorem seriesStdDev_nonneg {n : ℕ} (S : DataSeries n) :
    0 ≤ seriesStdDev S :=
  Real.sqrt_nonneg _

/-- Square of the standard deviation equals the population variance. -/
public theorem seriesStdDev_sq {n : ℕ} (S : DataSeries n) :
    seriesStdDev S ^ 2 = seriesVariance S :=
  Real.sq_sqrt (seriesVariance_nonneg S)

/-- Positive standard deviation is equivalent to positive variance. -/
public theorem seriesStdDev_pos_iff {n : ℕ} (S : DataSeries n) :
    0 < seriesStdDev S ↔ 0 < seriesVariance S :=
  Real.sqrt_pos

/-- Sum of centered coordinates vanishes whenever `0 < n`. -/
public theorem sum_sub_seriesMean {n : ℕ} (hn : 0 < n) (S : DataSeries n) :
    ∑ i : Fin n, (S i - seriesMean S) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold seriesMean
  field_simp [hn']
  ring

/-- A z-normalized data series has mean `0` (`main.tex:245`). -/
public theorem seriesMean_zNormalize {n : ℕ} (hn : 0 < n) {S : DataSeries n}
    (hσ : 0 < seriesStdDev S) :
    seriesMean (zNormalize S) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hσ' : seriesStdDev S ≠ 0 := ne_of_gt hσ
  unfold seriesMean
  simp only [zNormalize_apply]
  rw [← Finset.sum_div, div_eq_iff hn', zero_mul, div_eq_iff hσ', zero_mul]
  exact sum_sub_seriesMean hn S

/-- A z-normalized data series has population variance `1` (`main.tex:245`). -/
public theorem seriesVariance_zNormalize {n : ℕ} (hn : 0 < n) {S : DataSeries n}
    (hσ : 0 < seriesStdDev S) :
    seriesVariance (zNormalize S) = 1 := by
  have hmean : seriesMean (zNormalize S) = 0 := seriesMean_zNormalize hn hσ
  unfold seriesVariance
  rw [hmean]
  simp only [zNormalize_apply, sub_zero, div_pow]
  rw [← Finset.sum_div, div_div, mul_comm (seriesStdDev S ^ 2) (n : ℝ), ← div_div,
    seriesStdDev_sq]
  have hvar : seriesVariance S ≠ 0 := ne_of_gt ((seriesStdDev_pos_iff S).mp hσ)
  exact div_self hvar

/-- A z-normalized data series has standard deviation `1` (`main.tex:245`). -/
public theorem seriesStdDev_zNormalize {n : ℕ} (hn : 0 < n) {S : DataSeries n}
    (hσ : 0 < seriesStdDev S) :
    seriesStdDev (zNormalize S) = 1 := by
  unfold seriesStdDev
  rw [seriesVariance_zNormalize hn hσ, Real.sqrt_one]

/-- Mean transforms affinely under scaling and constant shift. -/
public theorem seriesMean_affine {n : ℕ} (hn : 0 < n) (a b : ℝ) (S : DataSeries n) :
    seriesMean (a • S + constSeries n b) = a * seriesMean S + b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold seriesMean
  have hsum :
      ∑ i : Fin n, (a • S + constSeries n b) i = a * (∑ i : Fin n, S i) + (n : ℝ) * b := by
    calc
      ∑ i : Fin n, (a • S + constSeries n b) i
          = ∑ i : Fin n, (a * S i + b) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [constSeries_apply]
      _ = ∑ i : Fin n, a * S i + ∑ _ : Fin n, b := Finset.sum_add_distrib
      _ = a * (∑ i : Fin n, S i) + (n : ℝ) * b := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  rw [hsum]
  field_simp [hn']

/-- Variance scales quadratically under affine transformations and is shift-invariant. -/
public theorem seriesVariance_affine {n : ℕ} (hn : 0 < n) (a b : ℝ) (S : DataSeries n) :
    seriesVariance (a • S + constSeries n b) = a ^ 2 * seriesVariance S := by
  unfold seriesVariance
  rw [seriesMean_affine hn a b S]
  have hsum :
      ∑ i : Fin n, ((a • S + constSeries n b) i - (a * seriesMean S + b)) ^ 2 =
        a ^ 2 * ∑ i : Fin n, (S i - seriesMean S) ^ 2 := by
    calc
      ∑ i : Fin n, ((a • S + constSeries n b) i - (a * seriesMean S + b)) ^ 2
          = ∑ i : Fin n, a ^ 2 * (S i - seriesMean S) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : (a • S + constSeries n b) i = a * S i + b := by simp [constSeries_apply]
            rw [hi]
            ring
      _ = a ^ 2 * ∑ i : Fin n, (S i - seriesMean S) ^ 2 := (Finset.mul_sum _ _ _).symm
  rw [hsum, mul_div_assoc]

/-- Standard deviation scales linearly by `a` under positive scaling and constant shift. -/
public theorem seriesStdDev_affine {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (S : DataSeries n) :
    seriesStdDev (a • S + constSeries n b) = a * seriesStdDev S := by
  unfold seriesStdDev
  rw [seriesVariance_affine hn a b S, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Z-normalization is invariant under strictly positive affine transformations (`a > 0`). -/
public theorem zNormalize_affine {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (S : DataSeries n) :
    zNormalize (a • S + constSeries n b) = zNormalize S := by
  ext i
  simp only [zNormalize_apply]
  rw [seriesMean_affine hn a b S, seriesStdDev_affine hn (le_of_lt ha) b S]
  have hi : (a • S + constSeries n b) i = a * S i + b := by simp [constSeries_apply]
  rw [hi]
  have hnum : a * S i + b - (a * seriesMean S + b) = a * (S i - seriesMean S) := by ring
  rw [hnum, mul_div_mul_left _ _ (ne_of_gt ha)]

/-- Pearson correlation coefficient between two data series `T` and `S`. -/
public noncomputable def pearsonCorr {n : ℕ} (T S : DataSeries n) : ℝ :=
  (∑ i : Fin n, (T i - seriesMean T) * (S i - seriesMean S)) /
    ((n : ℝ) * seriesStdDev T * seriesStdDev S)

/-- Squared Euclidean distance between z-normalized series equals `2 * n * (1 - r)` where `r`
is their Pearson correlation coefficient. -/
public theorem l2Sq_zNormalize_eq_pearson {n : ℕ} (hn : 0 < n) {T S : DataSeries n}
    (hT : 0 < seriesStdDev T) (hS : 0 < seriesStdDev S) :
    l2Sq (zNormalize T) (zNormalize S) = 2 * (n : ℝ) * (1 - pearsonCorr T S) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hT' : seriesStdDev T ≠ 0 := ne_of_gt hT
  have hS' : seriesStdDev S ≠ 0 := ne_of_gt hS
  have hsumT : ∑ i : Fin n, (zNormalize T i) ^ 2 = (n : ℝ) := by
    have hv := seriesVariance_zNormalize hn hT
    unfold seriesVariance at hv
    rw [seriesMean_zNormalize hn hT] at hv
    simp only [sub_zero] at hv
    exact (div_eq_iff hn').mp hv |>.trans (one_mul _)
  have hsumS : ∑ i : Fin n, (zNormalize S i) ^ 2 = (n : ℝ) := by
    have hv := seriesVariance_zNormalize hn hS
    unfold seriesVariance at hv
    rw [seriesMean_zNormalize hn hS] at hv
    simp only [sub_zero] at hv
    exact (div_eq_iff hn').mp hv |>.trans (one_mul _)
  have hcross :
      ∑ i : Fin n, zNormalize T i * zNormalize S i = (n : ℝ) * pearsonCorr T S := by
    unfold pearsonCorr
    simp only [zNormalize_apply]
    have hterm :
        ∀ i : Fin n,
          (T i - seriesMean T) / seriesStdDev T * ((S i - seriesMean S) / seriesStdDev S) =
            ((T i - seriesMean T) * (S i - seriesMean S)) /
              (seriesStdDev T * seriesStdDev S) := fun i ↦ by
      field_simp [hT', hS']
    simp_rw [hterm, ← Finset.sum_div]
    field_simp [hn', hT', hS']
  unfold l2Sq
  have hexpand :
      ∑ i : Fin n, (zNormalize T i - zNormalize S i) ^ 2 =
        (∑ i : Fin n, (zNormalize T i) ^ 2) -
          2 * (∑ i : Fin n, zNormalize T i * zNormalize S i) +
          (∑ i : Fin n, (zNormalize S i) ^ 2) := by
    have h1 :
        ∑ i : Fin n, (zNormalize T i - zNormalize S i) ^ 2 =
          ∑ i : Fin n,
            ((zNormalize T i) ^ 2 - 2 * (zNormalize T i * zNormalize S i) +
              (zNormalize S i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hsumT, hsumS, hcross]
  ring

end Papers.arxiv_2603_27719
