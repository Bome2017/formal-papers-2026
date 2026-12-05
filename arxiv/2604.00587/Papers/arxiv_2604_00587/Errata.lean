module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Rusu, Gabriela Ileana Sebe,
   "Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions",
   arXiv:2604.00587 (arXiv:2604.00587v1), https://arxiv.org/abs/2604.00587v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Jarnik
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric
public import Papers.arxiv_2604_00587.DimensionPreservation
public import Papers.arxiv_2604_00587.HolderMap
public import Papers.arxiv_2604_00587.SparseSequence

import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Counterexamples and Sharp Repairs for `arXiv:2604.00587v1`

This module formalizes explicit genuine-carrier counterexamples and sharp repairs under standard
Lean axioms for two mathematical discrepancies in Andreas Rusu and Gabriela Ileana Sebe,
"Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions" (`arXiv:2604.00587v1`,
source file `Rusu_Sebe_DCDS-S_v4.tex`):

1. **Terminating $\theta$-expansion at $x = \theta$**: In Section 1, Eq. (1.1), the paper states
   that every irrational $x \in [0, \theta]$ admits an infinite $\theta$-expansion with digits
   $\ell_n(x) \ge m$. However, for $m = 2$ and $\theta = 1/\sqrt{2}$, the point $x = \theta$
   belongs to $[0, \theta] \setminus \mathbb{Q}$ and satisfies all standing hypotheses, yet
   $T_\theta(\theta) = 0$ and $\ell_2(\theta) = \top$ (`erratum_terminating_theta`). The sharp
   sufficient condition for an infinite $\theta$-expansion on $[0, \theta]$ is
   $x \notin \mathbb{Q}\theta$ (`infiniteExpansion_of_not_rat_mul`).
2. **Rational seed images under digit deletion**: In Section 3.2.2 (Definition 3.4), Section 3.3.1
   (Definition 3.8), and Lemma 3.10, the paper omits
   $y \notin \mathbb{Q}$ in the initial definition of $E_{M,\theta}(\alpha)$ and states that
   deleting the sparsely inserted digits at $\{n_k\}_{k \ge N_0}$ maps every point of
   $F(\ell_1, \dots, \ell_L)$ into $X_M \subseteq [0, \theta] \setminus \mathbb{Q}$. Starting from
   the rational periodic point $x_0 = 1/2$ (with digits $2, \overline{2, 4}$ for $m = 2$,
   $\theta = 1/\sqrt{2}$, $M = 6$), inserting the sparse digits via `insertionMap` produces an
   irrational number $y \in F(\ell_1, \dots, \ell_{n_{N_0}})$ whose `seedMap` image is
   $f(y) = x_0 = 1/2 \notin X_6$ (`erratum_rational_seed_image`). Replacing $X_M$ by the
   unrestricted bounded-digit set (`seedMap_mem_unrestrictedBoundedDigitsSet` in `HolderMap.lean`),
   which has the same Hausdorff dimension, repairs the dimension argument.

For the third discrepancy (adjacent subcylinder contact in Step 1 of Lemma 3.9), see
`Papers.arxiv_2604_00587.SubcylinderGap`.

## Main declarations

* `erratum_terminating_theta`, `infiniteExpansion_of_not_rat_mul`: counterexample $x = \theta$ and
  sharp condition $x \notin \mathbb{Q}\theta$ for non-terminating $\theta$-expansions.
* `erratum_rational_seed_image`: irrationality proof via $\mathbb{Z}[\theta]$ norm bounds for the
  inserted image `insertionMap θ N₀ 1 (1 / 2)` of $x_0 = 1/2$, proving membership in
  `cylinderPiece θ 2 6 N₀ (sparseSeq N₀) 1 w` and `seedMap θ N₀ y = 1 / 2 ∉ boundedDigitsSet θ 2 6`.

## Source correspondence

* `Rusu_Sebe_DCDS-S_v4.tex`:
  - Section 1, Eq. (1.1): `erratum_terminating_theta`, `infiniteExpansion_of_not_rat_mul`.
  - Section 3.2.2 (Definition 3.4), Section 3.3.1 (Definition 3.8), & Lemma 3.10:
    `erratum_rational_seed_image`.

## Formalization Notes

* Formalizes the terminating expansion discrepancy at $x = \theta$ and the rational seed image
  discrepancy in `arXiv:2604.00587v1`.
-/

public section

namespace Papers.arxiv_2604_00587

/-! ### Standing Parameter Helpers for $m = 2$, $\theta = 1/\sqrt{2}$ -/

private lemma not_isSquare_of_lt {n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt r k with hr | hr
  · nlinarith
  · have : k + 1 ≤ r := hr; nlinarith

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma standing_params_two :
    let m : ℕ := 2
    let θ : ℝ := 1 / Real.sqrt 2
    0 < θ ∧ θ < 1 ∧ 0 < m ∧ ¬ IsSquare m ∧ θ ^ 2 = 1 / (m : ℝ) ∧ Irrational θ := by
  intro m θ
  have hsqrt := sqrt_two_bounds
  have hθ0 : 0 < θ := one_div_pos.mpr (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr hsqrt.1
  have hm0 : 0 < m := by decide
  have hm_nsq : ¬ IsSquare m := not_isSquare_of_lt (k := 1) (by decide) (by decide)
  have hθm : θ ^ 2 = 1 / (m : ℝ) := by
    simp only [θ, m, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat]
  exact ⟨hθ0, hθ1, hm0, hm_nsq, hθm,
    ThetaExpansion.irrational_of_sq_eq_inv_not_isSquare hθ0 hm_nsq hθm⟩

/-! ### Terminating $\theta$-Expansion at $x = \theta$ -/

/-- Explicit counterexample showing that an irrational point $x \in [0, \theta]$ need not admit an
infinite $\theta$-expansion: for $m = 2$ and $\theta = 1/\sqrt{2}$, the point
$x = \theta \in [0, \theta] \setminus \mathbb{Q}$ satisfies all standing hypotheses
($0 < \theta < 1$, $m > 0$ non-square, $\theta^2 = 1/m$, $\theta \notin \mathbb{Q}$), yet
$T_\theta(\theta) = 0$, $\ell_2(\theta) = \top$, and $\neg \mathrm{InfiniteExpansion}\,\theta\,x$.
-/
theorem erratum_terminating_theta :
    let m : ℕ := 2
    let θ : ℝ := 1 / Real.sqrt 2
    let x : ℝ := θ
    0 < θ ∧ θ < 1 ∧ 0 < m ∧ ¬ IsSquare m ∧ θ ^ 2 = 1 / (m : ℝ) ∧ Irrational θ ∧
      x ∈ Set.Icc 0 θ ∧ Irrational x ∧
      ThetaExpansion.gaussMap θ x = 0 ∧ ThetaExpansion.digit θ x 2 = ⊤ ∧
      ¬ ThetaExpansion.InfiniteExpansion θ x := by
  intro m θ x
  obtain ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr⟩ := standing_params_two
  have hmap : ThetaExpansion.gaussMap θ x = 0 := ThetaExpansion.gaussMap_self_eq_zero hθ0 hm0 hθm
  have hdig2 : ThetaExpansion.digit θ x 2 = ⊤ := ThetaExpansion.digit_self_succ_succ hθ0 hm0 hθm 0
  exact ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr, ⟨hθ0.le, le_rfl⟩, hirr, hmap, hdig2,
    fun hinf ↦ hinf 2 (by omega) hdig2⟩

/-- Sharp sufficient condition for a non-terminating $\theta$-expansion: if $\theta > 0$ satisfies
$\theta^2 = 1/m$ ($m \ge 1$) and $x \in [0, \theta]$ is not a rational multiple of $\theta$, then
`ThetaExpansion.InfiniteExpansion θ x` holds. -/
theorem infiniteExpansion_of_not_rat_mul {θ x : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hx : x ∈ Set.Icc 0 θ)
    (hx_not : ∀ q : ℚ, x ≠ (q : ℝ) * θ) :
    ThetaExpansion.InfiniteExpansion θ x := by
  have h_iter : ∀ n : ℕ, ∀ q : ℚ, (ThetaExpansion.gaussMap θ)^[n] x ≠ (q : ℝ) * θ := by
    intro n
    induction n with
    | zero => simpa using hx_not
    | succ n ih =>
      set y := (ThetaExpansion.gaussMap θ)^[n] x
      have hy_icc : y ∈ Set.Icc 0 θ := ThetaExpansion.iterate_gaussMap_mem_Icc hθ0 hx n
      have hy0 : y ≠ 0 := by simpa using ih 0
      have hy_ioc : y ∈ Set.Ioc 0 θ := ⟨lt_of_le_of_ne hy_icc.1 (Ne.symm hy0), hy_icc.2⟩
      rw [Function.iterate_succ_apply', ThetaExpansion.gaussMap_of_mem hy_ioc]
      intro q hq
      set k : ℤ := ⌊1 / (θ * y)⌋
      have h1y : 1 / y = ((q : ℝ) + (k : ℝ)) * θ := by linarith
      have hqk_ne : (q + k : ℚ) ≠ 0 := by
        intro h0
        have h0r : (q : ℝ) + (k : ℝ) = 0 := by exact_mod_cast h0
        rw [h0r, zero_mul] at h1y
        exact one_div_ne_zero hy0 h1y
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
      have hθ_ne : θ ≠ 0 := hθ0.ne'
      have hmqk : (((m : ℚ) / (q + k) : ℚ) : ℝ) * θ = y := by
        push_cast
        have hqk_r : ((q : ℝ) + (k : ℝ)) ≠ 0 := by exact_mod_cast hqk_ne
        have hy_eq : y = 1 / (((q : ℝ) + (k : ℝ)) * θ) := by rw [← h1y, one_div_one_div]
        rw [hy_eq]
        have hsq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
        field_simp; linarith
      exact ih ((m : ℚ) / (q + k)) hmqk.symm
  rw [ThetaExpansion.infiniteExpansion_iff_iterate_ne_zero]
  intro n; simpa using h_iter n 0

/-! ### Sparse Digit Insertion, Deletion Map, and General Digit Bounds -/

private lemma mem_sparseImage_iff {N₀ i : ℕ} :
    i ∈ (Finset.Icc N₀ i).image sparseSeq ↔ IsInsertedIndex N₀ i := by
  rw [Finset.mem_image, isInsertedIndex_def]
  exact ⟨fun ⟨k, hk, hsp⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, hsp⟩,
    fun ⟨k, hkN, hsp⟩ ↦ ⟨k, Finset.mem_Icc.mpr
      ⟨hkN, le_trans (Nat.le_succ k) (hsp ▸ succ_le_sparseSeq k)⟩, hsp⟩⟩

private noncomputable def nonInsertedCount (N₀ n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i ↦ i ∉ (Finset.Icc N₀ i).image sparseSeq)).card

private theorem nonInsertedCount_def (N₀ n : ℕ) :
    nonInsertedCount N₀ n =
      ((Finset.Icc 1 n).filter (fun i ↦ i ∉ (Finset.Icc N₀ i).image sparseSeq)).card := by rfl

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

@[simp] private theorem nonInsertedCount_zero (N₀ : ℕ) : nonInsertedCount N₀ 0 = 0 := by
  simp [nonInsertedCount_def]

private theorem nonInsertedCount_succ_of_inserted {N₀ n : ℕ} (h : IsInsertedIndex N₀ (n + 1)) :
    nonInsertedCount N₀ (n + 1) = nonInsertedCount N₀ n := by
  rw [nonInsertedCount_def, nonInsertedCount_def, Icc_one_succ, Finset.filter_insert,
    ite_eq_right_iff.mpr (fun hnot ↦ absurd (mem_sparseImage_iff.mpr h) hnot)]

private theorem nonInsertedCount_succ_of_not_inserted {N₀ n : ℕ}
    (h : ¬ IsInsertedIndex N₀ (n + 1)) :
    nonInsertedCount N₀ (n + 1) = nonInsertedCount N₀ n + 1 := by
  rw [nonInsertedCount_def, nonInsertedCount_def, Icc_one_succ, Finset.filter_insert]
  have hnm : n + 1 ∉ (Finset.Icc N₀ (n + 1)).image sparseSeq :=
    fun hm ↦ h (mem_sparseImage_iff.mp hm)
  rw [ite_eq_left_iff.mpr (fun hm ↦ absurd hnm hm), Finset.card_insert_of_notMem]
  exact fun hm ↦ (by simp : n + 1 ∉ Finset.Icc 1 n) (Finset.mem_filter.mp hm).1

private theorem nonInsertedCount_mono {N₀ m n : ℕ} (hmn : m ≤ n) :
    nonInsertedCount N₀ m ≤ nonInsertedCount N₀ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_cancel' hmn).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (Nat.le_add_right m d); rw [← Nat.add_assoc]
    by_cases hins : IsInsertedIndex N₀ (m + d + 1)
    · rw [nonInsertedCount_succ_of_inserted hins]; exact ih'
    · rw [nonInsertedCount_succ_of_not_inserted hins]; omega

private theorem nonInsertedCount_strictMonoOn {N₀ a b : ℕ} (hab : a < b)
    (hb : ¬ IsInsertedIndex N₀ b) : nonInsertedCount N₀ a < nonInsertedCount N₀ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hle := nonInsertedCount_mono (N₀ := N₀) (by omega : a ≤ k)
  rw [nonInsertedCount_succ_of_not_inserted hb]; omega

private theorem nonInsertedCount_pos {N₀ i : ℕ} (hi : 1 ≤ i) (hnot : ¬ IsInsertedIndex N₀ i) :
    1 ≤ nonInsertedCount N₀ i := by
  have hlt := nonInsertedCount_strictMonoOn (a := 0) (by omega : 0 < i) hnot
  rw [nonInsertedCount_zero] at hlt; omega

private lemma exp_rpow_three_fourths_gt {k : ℕ} (hk : 1 ≤ k) :
    2 + (k : ℝ) ^ 3 / 24 ≤ Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4)) := by
  set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu_nn : 0 ≤ u := Real.rpow_nonneg hk_nn _
  have hsum := Real.sum_le_exp_of_nonneg hu_nn 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  norm_num [Nat.factorial] at hsum
  have hu1 : 1 ≤ u := Real.one_le_rpow (Nat.one_le_cast.mpr hk) (by norm_num)
  have hu4 : u ^ 4 = (k : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]; norm_num
  have hu2_nn : 0 ≤ u ^ 2 / 2 := by positivity
  have hu3_nn : 0 ≤ u ^ 3 / 6 := by positivity
  rw [← hu4]; linarith

private lemma two_mul_lt_sparseSeq {k : ℕ} (hk : 16 ≤ k) : 2 * k < sparseSeq k := by
  have hexp := exp_rpow_three_fourths_gt (by omega : 1 ≤ k)
  have hk_real : (16 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hpoly : (2 * k + 1 : ℝ) ≤ 2 + (k : ℝ) ^ 3 / 24 := by nlinarith [sq_nonneg ((k : ℝ) - 16)]
  have hlt : (2 * k : ℝ) < (sparseSeq k : ℝ) := by
    rw [sparseSeq_def]; linarith [Nat.lt_floor_add_one (Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4)))]
  exact_mod_cast hlt

private theorem exists_le_nonInsertedCount (N₀ r : ℕ) : ∃ n : ℕ, r ≤ nonInsertedCount N₀ n := by
  refine ⟨2 * r + 32, ?_⟩
  set n := 2 * r + 32
  have hsub : (Finset.Icc 1 n).filter (fun i ↦ i ∈ (Finset.Icc N₀ i).image sparseSeq) ⊆
      (Finset.range (r + 16)).image sparseSeq := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc, mem_sparseImage_iff, isInsertedIndex_def] at hj
    obtain ⟨k, _, rfl⟩ := hj.2
    rcases lt_or_ge k 16 with hk16 | hk16
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · have := two_mul_lt_sparseSeq hk16
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hcard :
      ((Finset.Icc 1 n).filter (fun i ↦ i ∈ (Finset.Icc N₀ i).image sparseSeq)).card ≤ r + 16 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have hsum :
      ((Finset.Icc 1 n).filter (fun i ↦ i ∈ (Finset.Icc N₀ i).image sparseSeq)).card +
        nonInsertedCount N₀ n = n := by
    rw [nonInsertedCount_def, Finset.card_filter_add_card_filter_not]; simp [Nat.card_Icc]
  omega

private noncomputable def nthNonInserted (N₀ r : ℕ) : ℕ :=
  if r = 0 then 0 else Nat.find (exists_le_nonInsertedCount N₀ r)

private theorem nthNonInserted_def (N₀ r : ℕ) :
    nthNonInserted N₀ r =
      if r = 0 then 0 else Nat.find (exists_le_nonInsertedCount N₀ r) := by rfl

@[simp] private theorem nthNonInserted_zero (N₀ : ℕ) : nthNonInserted N₀ 0 = 0 := by
  simp [nthNonInserted_def]

private theorem nthNonInserted_spec {N₀ r : ℕ} (hr : 1 ≤ r) :
    1 ≤ nthNonInserted N₀ r ∧ ¬ IsInsertedIndex N₀ (nthNonInserted N₀ r) ∧
      nonInsertedCount N₀ (nthNonInserted N₀ r) = r := by
  have hdef : nthNonInserted N₀ r = Nat.find (exists_le_nonInsertedCount N₀ r) := by
    rw [nthNonInserted_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hdef]
  set hex := exists_le_nonInsertedCount N₀ r; set n := Nat.find hex
  have hn_ge : r ≤ nonInsertedCount N₀ n := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0; rw [show n = 0 by omega, nonInsertedCount_zero] at hn_ge; omega
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn_pos).symm⟩
  have hk_lt : nonInsertedCount N₀ k < r := Nat.lt_of_not_ge (Nat.find_min hex (by omega : k < n))
  have hnot_ins : ¬ IsInsertedIndex N₀ n := fun hins ↦ by
    rw [hk] at hins hn_ge; rw [nonInsertedCount_succ_of_inserted hins] at hn_ge; omega
  have hcnt : nonInsertedCount N₀ n = nonInsertedCount N₀ k + 1 := by
    rw [hk] at hnot_ins ⊢; exact nonInsertedCount_succ_of_not_inserted hnot_ins
  exact ⟨hn_pos, hnot_ins, by omega⟩

private theorem nthNonInserted_nonInsertedCount {N₀ i : ℕ} (hi : 1 ≤ i)
    (hnot : ¬ IsInsertedIndex N₀ i) : nthNonInserted N₀ (nonInsertedCount N₀ i) = i := by
  obtain ⟨_, hj_not, hj_cnt⟩ := nthNonInserted_spec (N₀ := N₀) (nonInsertedCount_pos hi hnot)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := nonInsertedCount_strictMonoOn hlt hnot; omega
  · have := nonInsertedCount_strictMonoOn hgt hj_not; omega

private noncomputable def insertedSeq (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun i f ↦
    if i = 0 then 0
    else if i ∈ (Finset.Icc N₀ i).image sparseSeq then
      Nat.floor (α * ((∑ j ∈ Finset.range (i - 1),
        if hj : j + 1 < i then f (j + 1) hj else 0 : ℕ) : ℝ) /
        (Real.log i * Real.log (Real.log i)))
    else a₀ (nonInsertedCount N₀ i)

private theorem insertedSeq_def (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertedSeq N₀ α a₀ =
      WellFounded.fix Nat.lt_wfRel.wf fun i f ↦
        if i = 0 then 0
        else if i ∈ (Finset.Icc N₀ i).image sparseSeq then
          Nat.floor (α * ((∑ j ∈ Finset.range (i - 1),
            if hj : j + 1 < i then f (j + 1) hj else 0 : ℕ) : ℝ) /
            (Real.log i * Real.log (Real.log i)))
        else a₀ (nonInsertedCount N₀ i) := by rfl

@[simp] private theorem insertedSeq_zero (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertedSeq N₀ α a₀ 0 = 0 := by
  rw [insertedSeq_def, WellFounded.fix_eq]; simp

private theorem insertedSeq_of_inserted {N₀ k : ℕ} (hk : N₀ ≤ k) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertedSeq N₀ α a₀ (sparseSeq k) =
      Nat.floor (α * ((∑ j ∈ Finset.range (sparseSeq k - 1),
        insertedSeq N₀ α a₀ (j + 1) : ℕ) : ℝ) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
  rw [insertedSeq_def, WellFounded.fix_eq]
  have hsp_pos : sparseSeq k ≠ 0 := (sparseSeq_pos k).ne'
  have hins : sparseSeq k ∈ (Finset.Icc N₀ (sparseSeq k)).image sparseSeq :=
    mem_sparseImage_iff.mpr ⟨k, hk, rfl⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsp_pos),
    ite_eq_left_iff.mpr (fun h ↦ absurd hins h)]
  have hsum : (∑ j ∈ Finset.range (sparseSeq k - 1),
      if hj : j + 1 < sparseSeq k then insertedSeq N₀ α a₀ (j + 1) else 0) =
      ∑ j ∈ Finset.range (sparseSeq k - 1), insertedSeq N₀ α a₀ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; split_ifs <;> first | rfl | omega
  rw [← insertedSeq_def, hsum]

private theorem insertedSeq_of_not_inserted {N₀ i : ℕ} (hi : 1 ≤ i)
    (hnot : ¬ IsInsertedIndex N₀ i) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertedSeq N₀ α a₀ i = a₀ (nonInsertedCount N₀ i) := by
  rw [insertedSeq_def, WellFounded.fix_eq]
  have hnm : i ∉ (Finset.Icc N₀ i).image sparseSeq := fun hm ↦ hnot (mem_sparseImage_iff.mp hm)
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]

private lemma floor_inserted_ge_succ {m M N₀ k : ℕ} (hm0 : 0 < m) (hN₀ : 2 ≤ N₀) (hk : N₀ ≤ k)
    {α : ℝ} (hA : CondA m M α k) {S : ℕ} (hS : (sparseSeq k - 1) * m ≤ S) :
    M + 1 ≤
      Nat.floor (α * (S : ℝ) / (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
  have hk2 : 2 ≤ k := hN₀.trans hk
  have h3r : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr (three_le_sparseSeq hk2)
  have hexp : Real.exp 1 < sparseSeq k := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h3r
  have hlog1 : 1 < Real.log (sparseSeq k) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hD_pos : 0 < Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) :=
    mul_pos (by linarith) (Real.log_pos hlog1)
  rw [condA_def] at hA
  have hα_pos : 0 < α := by
    have hdiv_pos : 0 < α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) :=
      lt_trans (by positivity : (0 : ℝ) < (M : ℝ) + 1) hA
    have hnum_pos := (div_pos_iff_of_pos_right hD_pos).mp hdiv_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) * ((sparseSeq k : ℝ) - 1) :=
      mul_pos (Nat.cast_pos.mpr hm0) (by linarith)
    nlinarith
  have hS_real : ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hcast : ((sparseSeq k - 1 : ℕ) : ℝ) = (sparseSeq k : ℝ) - 1 := by
    rw [Nat.cast_sub (sparseSeq_pos k)]; simp
  have hnum : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤ α * (S : ℝ) := by rw [← hcast]; nlinarith
  have hdiv : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) /
      (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) ≤
      α * (S : ℝ) / (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) := by gcongr
  refine Nat.le_floor ?_
  push_cast; linarith

private theorem insertedSeq_digit_bounds {m M N₀ : ℕ} (hm0 : 0 < m) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) {a₀ : ℕ → ℕ}
    (ha₀ : ∀ r, 1 ≤ r → m ≤ a₀ r ∧ a₀ r ≤ M) :
    (∀ i, 1 ≤ i → m ≤ insertedSeq N₀ α a₀ i) ∧
    (∀ k, N₀ ≤ k → M + 1 ≤ insertedSeq N₀ α a₀ (sparseSeq k)) ∧
    (∀ i, 1 ≤ i → ¬ IsInsertedIndex N₀ i →
      m ≤ insertedSeq N₀ α a₀ i ∧ insertedSeq N₀ α a₀ i ≤ M) := by
  have hm_le_M : m ≤ M := (ha₀ 1 le_rfl).1.trans (ha₀ 1 le_rfl).2
  have hw_ge_m : ∀ i, 1 ≤ i → m ≤ insertedSeq N₀ α a₀ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi1
      by_cases hins : IsInsertedIndex N₀ i
      · obtain ⟨k, hkN, rfl⟩ := hins
        rw [insertedSeq_of_inserted hkN]
        have hsum : (sparseSeq k - 1) * m ≤
            ∑ j ∈ Finset.range (sparseSeq k - 1), insertedSeq N₀ α a₀ (j + 1) := by
          calc (sparseSeq k - 1) * m
              = ∑ _j ∈ Finset.range (sparseSeq k - 1), m := by
                  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range (sparseSeq k - 1), insertedSeq N₀ α a₀ (j + 1) :=
                Finset.sum_le_sum fun j hj ↦
                  ih (j + 1) (by have := Finset.mem_range.mp hj; omega) (Nat.succ_pos j)
        exact le_trans (by omega) (floor_inserted_ge_succ hm0 hN₀ hkN (hA k hkN) hsum)
      · rw [insertedSeq_of_not_inserted hi1 hins]
        exact (ha₀ _ (nonInsertedCount_pos hi1 hins)).1
  refine ⟨hw_ge_m, ?_, fun i hi1 hins ↦ ?_⟩
  · intro k hk
    rw [insertedSeq_of_inserted hk]
    have hsum : (sparseSeq k - 1) * m ≤
        ∑ j ∈ Finset.range (sparseSeq k - 1), insertedSeq N₀ α a₀ (j + 1) := by
      calc (sparseSeq k - 1) * m
          = ∑ _j ∈ Finset.range (sparseSeq k - 1), m := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (sparseSeq k - 1), insertedSeq N₀ α a₀ (j + 1) :=
            Finset.sum_le_sum fun j _ ↦ hw_ge_m (j + 1) (Nat.succ_pos j)
    exact floor_inserted_ge_succ hm0 hN₀ hk (hA k hk) hsum
  · rw [insertedSeq_of_not_inserted hi1 hins]
    exact ha₀ _ (nonInsertedCount_pos hi1 hins)

/-! ### Orbit of $x_0 = 1/2$ and Möbius Tail Helpers -/

private lemma half_orbit_and_digits :
    let θ : ℝ := 1 / Real.sqrt 2
    let x₀ : ℝ := 1 / 2
    let uEven : ℝ := 2 - Real.sqrt 2
    let uOdd : ℝ := 1 - Real.sqrt 2 / 2
    uEven ∈ Set.Ioo 0 θ ∧ uOdd ∈ Set.Ioo 0 θ ∧
      (∀ k : ℕ, (ThetaExpansion.gaussMap θ)^[2 * k + 1] x₀ = uEven) ∧
      (∀ k : ℕ, (ThetaExpansion.gaussMap θ)^[2 * k + 2] x₀ = uOdd) ∧
      ThetaExpansion.InfiniteExpansion θ x₀ ∧
      ThetaExpansion.natDigit θ x₀ 1 = 2 ∧
      (∀ k : ℕ, ThetaExpansion.natDigit θ x₀ (2 * k + 2) = 2) ∧
      (∀ k : ℕ, ThetaExpansion.natDigit θ x₀ (2 * k + 3) = 4) := by
  intro θ x₀ uEven uOdd
  obtain ⟨hsqrt1, hsqrt2⟩ := sqrt_two_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by linarith
  have hx₀_ioc : x₀ ∈ Set.Ioc 0 θ :=
    ⟨by norm_num, one_div_le_one_div_of_le (by linarith) (by linarith : Real.sqrt 2 ≤ 2)⟩
  have huEven_ioo : uEven ∈ Set.Ioo 0 θ :=
    ⟨by linarith, by rw [show uEven = 2 - Real.sqrt 2 from rfl, show θ = 1 / Real.sqrt 2 from rfl,
      lt_div_iff₀ (by linarith : 0 < Real.sqrt 2)]; nlinarith⟩
  have huOdd_eq : uOdd = uEven / 2 := by simp only [uOdd, uEven]; ring
  have huOdd_ioo : uOdd ∈ Set.Ioo 0 θ := by
    rw [huOdd_eq]; exact ⟨by linarith [huEven_ioo.1], by linarith [huEven_ioo.2]⟩
  have hinv_x₀ : 1 / (θ * x₀) = 2 * Real.sqrt 2 := by simp only [θ, x₀]; field_simp
  have hfl_x₀ : ⌊1 / (θ * x₀)⌋ = 2 := by
    rw [hinv_x₀, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmap_x₀ : ThetaExpansion.gaussMap θ x₀ = uEven := by
    rw [ThetaExpansion.gaussMap_of_mem hx₀_ioc, hfl_x₀]
    simp only [x₀, θ, uEven, Int.cast_ofNat]; field_simp; nlinarith
  have hden_even : 2 - Real.sqrt 2 ≠ 0 := by linarith
  have hinv_uEven : 1 / (θ * uEven) = Real.sqrt 2 + 1 := by
    simp only [θ, uEven]; field_simp; nlinarith
  have hfl_uEven : ⌊1 / (θ * uEven)⌋ = 2 := by
    rw [hinv_uEven, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmap_uEven : ThetaExpansion.gaussMap θ uEven = uOdd := by
    rw [ThetaExpansion.gaussMap_of_mem (Set.Ioo_subset_Ioc_self huEven_ioo), hfl_uEven]
    simp only [uEven, θ, uOdd, Int.cast_ofNat]; field_simp; nlinarith
  have hinv_uOdd : 1 / (θ * uOdd) = 2 * Real.sqrt 2 + 2 := by
    have hθ_ne : θ ≠ 0 := by simp only [θ]; positivity
    have huE_ne : uEven ≠ 0 := huEven_ioo.1.ne'
    have h2 : 1 / (θ * (uEven / 2)) = 2 * (1 / (θ * uEven)) := by field_simp
    rw [huOdd_eq, h2, hinv_uEven]; ring
  have hfl_uOdd : ⌊1 / (θ * uOdd)⌋ = 4 := by
    rw [hinv_uOdd, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmap_uOdd : ThetaExpansion.gaussMap θ uOdd = uEven := by
    rw [ThetaExpansion.gaussMap_of_mem (Set.Ioo_subset_Ioc_self huOdd_ioo), hfl_uOdd, huOdd_eq]
    simp only [uEven, θ, Int.cast_ofNat]; field_simp; nlinarith
  have horb : ∀ k : ℕ, (ThetaExpansion.gaussMap θ)^[2 * k + 1] x₀ = uEven ∧
      (ThetaExpansion.gaussMap θ)^[2 * k + 2] x₀ = uOdd := by
    intro k; induction k with
    | zero =>
      refine ⟨by simpa using hmap_x₀, ?_⟩
      rw [show 2 * 0 + 2 = (2 * 0 + 1) + 1 from rfl, Function.iterate_succ_apply',
        show (ThetaExpansion.gaussMap θ)^[2 * 0 + 1] x₀ = uEven by simpa using hmap_x₀, hmap_uEven]
    | succ k ih =>
      have h1 : (ThetaExpansion.gaussMap θ)^[2 * (k + 1) + 1] x₀ = uEven := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply',
          ih.2, hmap_uOdd]
      refine ⟨h1, ?_⟩
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
        h1, hmap_uEven]
  have hinf : ThetaExpansion.InfiniteExpansion θ x₀ := by
    rw [ThetaExpansion.infiniteExpansion_iff_iterate_ne_zero]
    rintro (_ | n)
    · norm_num [x₀]
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k + 1 = 2 * k + 1 by omega, (horb k).1]; exact huEven_ioo.1.ne'
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, (horb k).2]; exact huOdd_ioo.1.ne'
  have hx₀_ne : x₀ ≠ 0 := by norm_num [x₀]
  have hdig1 : ThetaExpansion.natDigit θ x₀ 1 = 2 := by
    rw [ThetaExpansion.natDigit_def, ThetaExpansion.digit_succ, Function.iterate_zero_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx₀_ne), hfl_x₀]; rfl
  have hdig_even : ∀ k : ℕ, ThetaExpansion.natDigit θ x₀ (2 * k + 2) = 2 := fun k ↦ by
    rw [ThetaExpansion.natDigit_def, ThetaExpansion.digit_succ, (horb k).1,
      ite_eq_right_iff.mpr (fun h ↦ absurd h huEven_ioo.1.ne'), hfl_uEven]; rfl
  have hdig_odd : ∀ k : ℕ, ThetaExpansion.natDigit θ x₀ (2 * k + 3) = 4 := fun k ↦ by
    rw [ThetaExpansion.natDigit_def, ThetaExpansion.digit_succ, (horb k).2,
      ite_eq_right_iff.mpr (fun h ↦ absurd h huOdd_ioo.1.ne'), hfl_uOdd]; rfl
  exact ⟨huEven_ioo, huOdd_ioo, fun k ↦ (horb k).1, fun k ↦ (horb k).2,
    hinf, hdig1, hdig_even, hdig_odd⟩

private lemma half_digits_bounds {n : ℕ} (hn : 1 ≤ n) :
    let θ : ℝ := 1 / Real.sqrt 2
    2 ≤ ThetaExpansion.natDigit θ (1 / 2) n ∧ ThetaExpansion.natDigit θ (1 / 2) n ≤ 6 := by
  intro θ
  obtain ⟨_, _, _, _, _, hdig1, hdig_even, hdig_odd⟩ := half_orbit_and_digits
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hdig1]; omega
  · obtain ⟨t, ht⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    subst ht
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 2 = 2 * k + 2 by omega, hdig_even k]; omega
    · rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, hdig_odd k]; omega

private lemma insertedSeq_bounds {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hA : ∀ k, N₀ ≤ k → CondA 2 6 1 k) :
    let θ : ℝ := 1 / Real.sqrt 2
    let w := insertedSeq N₀ 1 (ThetaExpansion.natDigit θ (1 / 2))
    (∀ i, 1 ≤ i → 2 ≤ w i) ∧
    (∀ k, N₀ ≤ k → 7 ≤ w (sparseSeq k)) ∧
    (∀ i, 1 ≤ i → ¬ IsInsertedIndex N₀ i → 2 ≤ w i ∧ w i ≤ 6) :=
  insertedSeq_digit_bounds (by decide : 0 < 2) hN₀ hA fun _ hr ↦ half_digits_bounds hr

private lemma digit_one_and_gaussMap_inv_add {θ : ℝ} (hθ0 : 0 < θ) {m d : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hd : m ≤ d) {y : ℝ} (hy0 : 0 < y) (hyθ : y < θ) :
    let x := 1 / ((d : ℝ) * θ + y)
    x ∈ Set.Ioo 0 θ ∧ ThetaExpansion.digit θ x 1 = (d : ℕ∞) ∧
      ThetaExpansion.gaussMap θ x = y := by
  intro x
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hm0.trans_le hd)
  have hden_pos : 0 < (d : ℝ) * θ + y := by positivity
  have hx_pos : 0 < x := one_div_pos.mpr hden_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hd_cast : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hx_lt : x < θ := by
    rw [show x = 1 / ((d : ℝ) * θ + y) from rfl, div_lt_iff₀ hden_pos]; nlinarith
  have hx_ioc : x ∈ Set.Ioc 0 θ := ⟨hx_pos, hx_lt.le⟩
  have hinv_eq : 1 / (θ * x) = (d : ℝ) + y / θ := by
    simp only [x]; have hθ_ne : θ ≠ 0 := hθ0.ne'; field_simp
  have hfl : ⌊1 / (θ * x)⌋ = (d : ℤ) := by
    rw [hinv_eq, Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨le_add_of_nonneg_right (div_nonneg hy0.le hθ0.le),
      by linarith [(div_lt_one hθ0).mpr hyθ]⟩
  have hdig : ThetaExpansion.digit θ x 1 = (d : ℕ∞) := by
    rw [ThetaExpansion.digit_succ, Function.iterate_zero_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx_pos.ne'), hfl, Int.toNat_natCast]
  have hmap : ThetaExpansion.gaussMap θ x = y := by
    rw [ThetaExpansion.gaussMap_of_mem hx_ioc, hfl, Int.cast_natCast]
    simp only [x]; have hden_ne : (d : ℝ) * θ + y ≠ 0 := hden_pos.ne'; field_simp; ring
  exact ⟨⟨hx_pos, hx_lt⟩, hdig, hmap⟩

private lemma digit_add_eq_digit_iterate (θ x : ℝ) :
    ∀ n j : ℕ, 1 ≤ j →
      ThetaExpansion.digit θ x (n + j) =
        ThetaExpansion.digit θ ((ThetaExpansion.gaussMap θ)^[n] x) j
  | 0, j, _ => by simp
  | n + 1, j, hj => by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    rw [show n + 1 + (r + 1) = (n + r) + 2 by omega, ThetaExpansion.digit_succ_succ,
      show n + r + 1 = n + (r + 1) by omega,
      digit_add_eq_digit_iterate θ (ThetaExpansion.gaussMap θ x) n (r + 1) (by omega),
      ← Function.iterate_succ_apply]

private lemma mobiusEval_tail_digits {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ i → m ≤ w i) :
    ∀ n : ℕ, ∀ u ∈ Set.Ioo 0 θ,
      ThetaExpansion.mobiusEval θ w n u ∈ Set.Ioo 0 θ ∧
      (∀ i, 1 ≤ i → i ≤ n →
        ThetaExpansion.digit θ (ThetaExpansion.mobiusEval θ w n u) i = (w i : ℕ∞)) ∧
      (ThetaExpansion.gaussMap θ)^[n] (ThetaExpansion.mobiusEval θ w n u) = u
  | 0, u, hu => ⟨by simpa using hu, fun i hi1 hi0 ↦ by omega, by simp⟩
  | k + 1, u, hu => by
    have hk1 : m ≤ w (k + 1) := hw (k + 1) (Nat.succ_pos k)
    have hk1_pos : (0 : ℝ) < w (k + 1) := Nat.cast_pos.mpr (hm0.trans_le hk1)
    have hu0 : 0 < u := hu.1
    have hden_pos : 0 < (w (k + 1) : ℝ) * θ + u := by positivity
    set v : ℝ := 1 / ((w (k + 1) : ℝ) * θ + u)
    obtain ⟨hv_ioo, hv_dig, hv_map⟩ :=
      digit_one_and_gaussMap_inv_add hθ0 hm0 hθm hk1 hu.1 hu.2
    obtain ⟨ih_ioo, ih_dig, ih_iter⟩ := mobiusEval_tail_digits hθ0 hm0 hθm w hw k v hv_ioo
    rw [ThetaExpansion.mobiusEval_succ θ w k hden_pos]
    refine ⟨ih_ioo, fun i hi1 hik ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hik with hlt | rfl
      · exact ih_dig i hi1 (Nat.lt_succ_iff.mp hlt)
      · rw [digit_add_eq_digit_iterate θ (ThetaExpansion.mobiusEval θ w k v) k 1 le_rfl, ih_iter]
        exact hv_dig
    · rw [Function.iterate_succ_apply', ih_iter, hv_map]

/-! ### $\mathbb{Z}[\theta]$ Norm Bounds and Irrationality -/

private structure ZTheta where
  re : ℤ
  im : ℤ
private noncomputable def ZTheta.val (z : ZTheta) : ℝ := (z.re : ℝ) + (z.im : ℝ) * (1 / Real.sqrt 2)
private noncomputable def ZTheta.conj (z : ZTheta) : ℝ :=
  (z.re : ℝ) - (z.im : ℝ) * (1 / Real.sqrt 2)
private def ZTheta.add (z₁ z₂ : ZTheta) : ZTheta := ⟨z₁.re + z₂.re, z₁.im + z₂.im⟩
private def ZTheta.sub (z₁ z₂ : ZTheta) : ZTheta := ⟨z₁.re - z₂.re, z₁.im - z₂.im⟩
private def ZTheta.smul (c : ℤ) (z : ZTheta) : ZTheta := ⟨c * z.re, c * z.im⟩
private def ZTheta.mulTwoTheta (z : ZTheta) : ZTheta := ⟨z.im, 2 * z.re⟩
private def ZTheta.mulEven (z₁ z₂ : ZTheta) : ZTheta :=
  ⟨z₁.re * z₂.re + (z₁.im / 2) * z₂.im, z₁.re * z₂.im + z₁.im * z₂.re⟩

private lemma ZTheta.add_val (z₁ z₂ : ZTheta) : (z₁.add z₂).val = z₁.val + z₂.val := by
  simp only [ZTheta.add, ZTheta.val]; push_cast; ring
private lemma ZTheta.add_conj (z₁ z₂ : ZTheta) : (z₁.add z₂).conj = z₁.conj + z₂.conj := by
  simp only [ZTheta.add, ZTheta.conj]; push_cast; ring
private lemma ZTheta.sub_val (z₁ z₂ : ZTheta) : (z₁.sub z₂).val = z₁.val - z₂.val := by
  simp only [ZTheta.sub, ZTheta.val]; push_cast; ring
private lemma ZTheta.sub_conj (z₁ z₂ : ZTheta) : (z₁.sub z₂).conj = z₁.conj - z₂.conj := by
  simp only [ZTheta.sub, ZTheta.conj]; push_cast; ring
private lemma ZTheta.smul_val (c : ℤ) (z : ZTheta) : (z.smul c).val = (c : ℝ) * z.val := by
  simp only [ZTheta.smul, ZTheta.val]; push_cast; ring
private lemma ZTheta.smul_conj (c : ℤ) (z : ZTheta) : (z.smul c).conj = (c : ℝ) * z.conj := by
  simp only [ZTheta.smul, ZTheta.conj]; push_cast; ring

private lemma not_sq_eq_nat_mul_sq {d : ℕ} (hd : ¬ IsSquare d) (a b : ℤ) (hb : b ≠ 0) :
    a ^ 2 ≠ (d : ℤ) * b ^ 2 := by
  intro h
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hd
  have hrat : ((a : ℚ) / (b : ℚ)) ^ 2 = (d : ℚ) := by
    have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hq : (a : ℚ) ^ 2 = (d : ℚ) * (b : ℚ) ^ 2 := by exact_mod_cast h
    field_simp; linarith
  have hsq : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = Real.sqrt d ∨
      (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = -Real.sqrt d := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (Nat.cast_nonneg d)]; exact_mod_cast hrat
  rcases hsq with hpos | hneg
  · exact hirr ⟨(a : ℚ) / (b : ℚ), hpos⟩
  · exact hirr ⟨-((a : ℚ) / (b : ℚ)), by rw [Rat.cast_neg, hneg, neg_neg]⟩

private lemma inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma ZTheta.mulTwoTheta_val (z : ZTheta) :
    z.mulTwoTheta.val = 2 * (1 / Real.sqrt 2) * z.val := by
  simp only [ZTheta.mulTwoTheta, ZTheta.val, one_div]; push_cast; ring_nf
  rw [inv_sqrt_two_sq]; ring

private lemma ZTheta.mulTwoTheta_conj (z : ZTheta) :
    z.mulTwoTheta.conj = -(2 * (1 / Real.sqrt 2)) * z.conj := by
  simp only [ZTheta.mulTwoTheta, ZTheta.conj, one_div]; push_cast; ring_nf
  rw [inv_sqrt_two_sq]; ring

private lemma ZTheta.mulEven_val {z₁ z₂ : ZTheta} (h : 2 ∣ z₁.im) :
    (z₁.mulEven z₂).val = z₁.val * z₂.val := by
  obtain ⟨k, hk⟩ := h
  simp only [ZTheta.mulEven, ZTheta.val, hk, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    one_div]
  push_cast; ring_nf; rw [inv_sqrt_two_sq]; ring

private lemma ZTheta.mulEven_conj {z₁ z₂ : ZTheta} (h : 2 ∣ z₁.im) :
    (z₁.mulEven z₂).conj = z₁.conj * z₂.conj := by
  obtain ⟨k, hk⟩ := h
  simp only [ZTheta.mulEven, ZTheta.conj, hk, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    one_div]
  push_cast; ring_nf; rw [inv_sqrt_two_sq]; ring

private lemma ZTheta.norm_lower_bound {z : ZTheta} (hz : z.val ≠ 0) :
    (1 / 2 : ℝ) ≤ |z.val| * |z.conj| := by
  have hprod : z.val * z.conj = ((2 * z.re ^ 2 - z.im ^ 2 : ℤ) : ℝ) / 2 := by
    simp only [ZTheta.val, ZTheta.conj, one_div]; push_cast; ring_nf
    rw [inv_sqrt_two_sq]; ring
  have hint_ne : (2 * z.re ^ 2 - z.im ^ 2 : ℤ) ≠ 0 := by
    intro heq
    have h2 : z.im ^ 2 = (2 : ℤ) * z.re ^ 2 := by omega
    by_cases hre : z.re = 0
    · have him : z.im = 0 := by nlinarith
      apply hz; simp [ZTheta.val, hre, him]
    · exact not_sq_eq_nat_mul_sq (not_isSquare_of_lt (n := 2) (k := 1) (by decide) (by decide))
        z.im z.re hre h2
  have habs_int : (1 : ℝ) ≤ |((2 * z.re ^ 2 - z.im ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint_ne
  rw [← abs_mul, hprod, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

private noncomputable def insCount (N₀ n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i ↦ i ∈ (Finset.Icc N₀ i).image sparseSeq)).card

private lemma insCount_zero (N₀ : ℕ) : insCount N₀ 0 = 0 := by simp [insCount]

private lemma insCount_succ_of_inserted {N₀ n : ℕ} (h : IsInsertedIndex N₀ (n + 1)) :
    insCount N₀ (n + 1) = insCount N₀ n + 1 := by
  simp only [insCount, Icc_one_succ, Finset.filter_insert]
  have hm : n + 1 ∈ (Finset.Icc N₀ (n + 1)).image sparseSeq := mem_sparseImage_iff.mpr h
  have hnot_icc : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn), Finset.card_insert_of_notMem]
  exact fun h' ↦ hnot_icc (Finset.mem_filter.mp h').1

private lemma insCount_succ_of_not_inserted {N₀ n : ℕ} (h : ¬ IsInsertedIndex N₀ (n + 1)) :
    insCount N₀ (n + 1) = insCount N₀ n := by
  simp only [insCount, Icc_one_succ, Finset.filter_insert]
  have hm : n + 1 ∉ (Finset.Icc N₀ (n + 1)).image sparseSeq :=
    fun hx ↦ h (mem_sparseImage_iff.mp hx)
  rw [ite_eq_right_iff.mpr (fun hx ↦ absurd hx hm)]

private lemma insCount_mono {N₀ m n : ℕ} (hmn : m ≤ n) :
    insCount N₀ m ≤ insCount N₀ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_cancel' hmn).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (Nat.le_add_right m d)
    rw [← Nat.add_assoc]
    by_cases hins : IsInsertedIndex N₀ (m + d + 1)
    · rw [insCount_succ_of_inserted hins]; omega
    · rw [insCount_succ_of_not_inserted hins]; exact ih'

private lemma insCount_sparseSeq_le {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (k : ℕ) :
    insCount N₀ (sparseSeq k) ≤ k := by
  have hsub : (Finset.Icc 1 (sparseSeq k)).filter
      (fun i ↦ i ∈ (Finset.Icc N₀ i).image sparseSeq) ⊆ (Finset.Icc 1 k).image sparseSeq := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc, mem_sparseImage_iff, isInsertedIndex_def] at hj
    obtain ⟨i, hiN, rfl⟩ := hj.2
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_Icc.mpr ⟨hN₀.trans hiN, strictMono_sparseSeq.le_iff_le.mp hj.1.2⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by simp [Nat.card_Icc]))

private lemma ztheta_recurrence {N₀ : ℕ} (hN₀ : 2 ≤ N₀) (X : ℕ → ℝ)
    (hX_rec : ∀ j, X (j + 2) =
      (insertedSeq N₀ 1 (ThetaExpansion.natDigit (1 / Real.sqrt 2) (1 / 2)) (j + 2) : ℝ) *
        (1 / Real.sqrt 2) * X (j + 1) + X j)
    (z₀ z₁ : ZTheta) (hz₀_val : z₀.val = X 0) (hz₀_conj : |z₀.conj| ≤ X 0)
    (hz₁_val : z₁.val = X 1) (hz₁_conj : |z₁.conj| ≤ X 1) :
    ∀ n : ℕ, ∃ z : ZTheta,
      z.val = (2 : ℝ) ^ insCount N₀ n * X n ∧ |z.conj| ≤ (2 : ℝ) ^ insCount N₀ n * X n := by
  set θ : ℝ := 1 / Real.sqrt 2
  set w := insertedSeq N₀ 1 (ThetaExpansion.natDigit θ (1 / 2))
  have hθ_pos : 0 < θ := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have pair : ∀ n : ℕ,
      (∃ z : ZTheta, z.val = (2 : ℝ) ^ insCount N₀ n * X n ∧
        |z.conj| ≤ (2 : ℝ) ^ insCount N₀ n * X n) ∧
      (∃ z : ZTheta, z.val = (2 : ℝ) ^ insCount N₀ (n + 1) * X (n + 1) ∧
        |z.conj| ≤ (2 : ℝ) ^ insCount N₀ (n + 1) * X (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have hs0 : insCount N₀ 0 = 0 := insCount_zero N₀
      have hnot1 : ¬ IsInsertedIndex N₀ 1 := by
        rintro ⟨k, hk, _⟩; have := three_le_sparseSeq (hN₀.trans hk); omega
      have hs1 : insCount N₀ 1 = 0 := by rw [insCount_succ_of_not_inserted hnot1, insCount_zero]
      exact ⟨⟨z₀, by simpa [hs0] using hz₀_val, by simpa [hs0] using hz₀_conj⟩,
        ⟨z₁, by simpa [hs1] using hz₁_val, by simpa [hs1] using hz₁_conj⟩⟩
    | succ j ih =>
      obtain ⟨⟨za, hza_v, hza_c⟩, ⟨zb, hzb_v, hzb_c⟩⟩ := ih
      refine ⟨⟨zb, hzb_v, hzb_c⟩, ?_⟩
      set s₀ := insCount N₀ j; set s₁ := insCount N₀ (j + 1); set s₂ := insCount N₀ (j + 2)
      have hs02 : s₀ ≤ s₂ := insCount_mono (by omega)
      have hpow02 : (2 : ℝ) ^ (s₂ - s₀) * (2 : ℝ) ^ s₀ = (2 : ℝ) ^ s₂ := by
        rw [← pow_add, Nat.sub_add_cancel hs02]
      have hrec : X (j + 2) = (w (j + 2) : ℝ) * θ * X (j + 1) + X j := hX_rec j
      obtain ⟨c, hc_eq⟩ : ∃ c : ℕ, (c : ℝ) * 2 * (2 : ℝ) ^ s₁ = (w (j + 2) : ℝ) * (2 : ℝ) ^ s₂ := by
        by_cases hins : IsInsertedIndex N₀ (j + 2)
        · refine ⟨w (j + 2), ?_⟩
          have hs2 : s₂ = s₁ + 1 := insCount_succ_of_inserted hins
          rw [hs2, pow_succ]; ring
        · have hs2 : s₂ = s₁ := insCount_succ_of_not_inserted hins
          have hw_eq : w (j + 2) =
              ThetaExpansion.natDigit θ (1 / 2) (nonInsertedCount N₀ (j + 2)) :=
            insertedSeq_of_not_inserted (by omega : 1 ≤ j + 2) hins 1
              (ThetaExpansion.natDigit θ (1 / 2))
          obtain ⟨_, _, _, _, _, hdig1, hdig_even, hdig_odd⟩ := half_orbit_and_digits
          set r := nonInsertedCount N₀ (j + 2)
          have hr1 : 1 ≤ r := nonInsertedCount_pos (by omega) hins
          obtain ⟨k, hk⟩ : ∃ k, w (j + 2) = 2 * k := by
            rcases eq_or_lt_of_le hr1 with hr_eq1 | hr2
            · exact ⟨1, by rw [hw_eq, ← hr_eq1]; exact hdig1⟩
            · obtain ⟨t, ht⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
              rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact ⟨1, by
                  rw [hw_eq, ht, show m + m + 2 = 2 * m + 2 by omega]; exact hdig_even m⟩
              · exact ⟨2, by
                  rw [hw_eq, ht, show 2 * m + 1 + 2 = 2 * m + 3 by omega]; exact hdig_odd m⟩
          refine ⟨k, ?_⟩
          have hw_cast : (w (j + 2) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
          rw [hs2, hw_cast]; ring
      let z := (zb.mulTwoTheta.smul (c : ℤ)).add (za.smul (2 ^ (s₂ - s₀) : ℤ))
      have hterm1 : (c : ℝ) * (2 * θ * ((2 : ℝ) ^ s₁ * X (j + 1))) =
          (2 : ℝ) ^ s₂ * ((w (j + 2) : ℝ) * θ * X (j + 1)) := by
        calc (c : ℝ) * (2 * θ * ((2 : ℝ) ^ s₁ * X (j + 1)))
            = ((c : ℝ) * 2 * (2 : ℝ) ^ s₁) * θ * X (j + 1) := by ring
          _ = ((w (j + 2) : ℝ) * (2 : ℝ) ^ s₂) * θ * X (j + 1) := by rw [hc_eq]
          _ = (2 : ℝ) ^ s₂ * ((w (j + 2) : ℝ) * θ * X (j + 1)) := by ring
      have hterm2 : (2 : ℝ) ^ (s₂ - s₀) * ((2 : ℝ) ^ s₀ * X j) = (2 : ℝ) ^ s₂ * X j := by
        rw [← mul_assoc, hpow02]
      refine ⟨z, ?_, ?_⟩
      · simp only [z, ZTheta.add_val, ZTheta.smul_val, ZTheta.mulTwoTheta_val, hza_v, hzb_v]
        push_cast; change (c : ℝ) * (2 * θ * ((2 : ℝ) ^ s₁ * X (j + 1))) +
          (2 : ℝ) ^ (s₂ - s₀) * ((2 : ℝ) ^ s₀ * X j) = (2 : ℝ) ^ s₂ * X (j + 2)
        rw [hterm1, hterm2, hrec]; ring
      · simp only [z, ZTheta.add_conj, ZTheta.smul_conj, ZTheta.mulTwoTheta_conj]; push_cast
        have htri := abs_add_le
          ((c : ℝ) * (-(2 * θ) * zb.conj)) ((2 : ℝ) ^ (s₂ - s₀) * za.conj)
        simp only [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * θ),
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s₂ - s₀))] at htri
        have hmul1 : (c : ℝ) * (2 * θ * |zb.conj|) ≤
            (c : ℝ) * (2 * θ * ((2 : ℝ) ^ s₁ * X (j + 1))) := by gcongr
        have hmul2 : (2 : ℝ) ^ (s₂ - s₀) * |za.conj| ≤
            (2 : ℝ) ^ (s₂ - s₀) * ((2 : ℝ) ^ s₀ * X j) := by gcongr
        change |(c : ℝ) * (-(2 * θ) * zb.conj) + (2 : ℝ) ^ (s₂ - s₀) * za.conj| ≤
          (2 : ℝ) ^ s₂ * X (j + 2)
        have hrhs : (2 : ℝ) ^ s₂ * X (j + 2) =
            (c : ℝ) * (2 * θ * ((2 : ℝ) ^ s₁ * X (j + 1))) +
              (2 : ℝ) ^ (s₂ - s₀) * ((2 : ℝ) ^ s₀ * X j) := by
          rw [hterm1, hterm2, hrec]; ring
        rw [hrhs]; linarith
  exact fun n ↦ (pair n).1

private lemma convNum_le_convDen {θ : ℝ} (hθ0 : 0 < θ) (w : ℕ → ℕ) (hw1 : 2 ≤ w 1) :
    1 ≤ 2 * θ → ∀ n : ℕ, ThetaExpansion.convNum θ w n ≤ ThetaExpansion.convDen θ w n := by
  intro h2θ
  have pair : ∀ n : ℕ,
      ThetaExpansion.convNum θ w n ≤ ThetaExpansion.convDen θ w n ∧
      ThetaExpansion.convNum θ w (n + 1) ≤ ThetaExpansion.convDen θ w (n + 1) := by
    intro n; induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [Nat.zero_add, ThetaExpansion.convNum_one, ThetaExpansion.convDen_one]
      have hw1_r : (2 : ℝ) ≤ w 1 := Nat.cast_le.mpr hw1; nlinarith
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [ThetaExpansion.convNum_succ, ThetaExpansion.convNumPrev_succ,
        ThetaExpansion.convDen_succ, ThetaExpansion.convDenPrev_succ]
      have hw_nn : (0 : ℝ) ≤ (w (j + 2) : ℝ) * θ := by positivity
      nlinarith [ih.1, ih.2]
  exact fun n ↦ (pair n).1

private lemma convDen_step_growth {θ : ℝ} (hθ0 : 0 < θ) (hθm : θ ^ 2 = 1 / 2)
    (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ i → 2 ≤ w i) :
    ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      (3 : ℝ) ^ ((m₂ - m₁) / 2) * ThetaExpansion.convDen θ w m₁ ≤
        ThetaExpansion.convDen θ w m₂ := by
  have h2θ : 1 ≤ 2 * θ :=
    (sq_le_sq₀ zero_le_one (by positivity)).mp (by rw [one_pow, mul_pow, hθm]; norm_num)
  have hw1 : ∀ i, 1 ≤ i → 1 ≤ w i := fun i hi ↦ le_trans (by decide) (hw i hi)
  have hstep1 : ∀ j : ℕ, ThetaExpansion.convDen θ w j ≤ ThetaExpansion.convDen θ w (j + 1) := by
    intro j; rw [ThetaExpansion.convDen_succ]
    have hq_nn : 0 ≤ ThetaExpansion.convDen θ w j :=
      (ThetaExpansion.convDen_pos hθ0 (n := j) (fun i hi _ ↦ hw1 i hi)).le
    have hqp_nn : 0 ≤ ThetaExpansion.convDenPrev θ w j :=
      ThetaExpansion.convDenPrev_nonneg hθ0 (n := j) (fun i hi _ ↦ hw1 i hi)
    have hw_j : (2 : ℝ) ≤ w (j + 1) := Nat.cast_le.mpr (hw (j + 1) (Nat.succ_pos j))
    have h1 := mul_le_mul_of_nonneg_right
      (le_trans h2θ (mul_le_mul_of_nonneg_right hw_j hθ0.le)) hq_nn
    linarith
  have hstep2 : ∀ j : ℕ,
      3 * ThetaExpansion.convDen θ w j ≤ ThetaExpansion.convDen θ w (j + 2) := by
    intro j
    rw [ThetaExpansion.convDen_succ, ThetaExpansion.convDenPrev_succ, ThetaExpansion.convDen_succ]
    have hq_nn : 0 ≤ ThetaExpansion.convDen θ w j :=
      (ThetaExpansion.convDen_pos hθ0 (n := j) (fun i hi _ ↦ hw1 i hi)).le
    have hqp_nn : 0 ≤ ThetaExpansion.convDenPrev θ w j :=
      ThetaExpansion.convDenPrev_nonneg hθ0 (n := j) (fun i hi _ ↦ hw1 i hi)
    have hw_j1 : (2 : ℝ) ≤ w (j + 1) := Nat.cast_le.mpr (hw (j + 1) (by omega))
    have hw_j2 : (2 : ℝ) ≤ w (j + 2) := Nat.cast_le.mpr (hw (j + 2) (by omega))
    have h1 : 2 * θ * ThetaExpansion.convDen θ w j ≤
        (w (j + 1) : ℝ) * θ * ThetaExpansion.convDen θ w j +
          ThetaExpansion.convDenPrev θ w j := by
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_j1 hθ0.le) hq_nn
      linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hw_j2 hθ0.le) h1
      (by positivity) (by positivity)
    have hid : (2 * θ) * (2 * θ * ThetaExpansion.convDen θ w j) +
        ThetaExpansion.convDen θ w j = 3 * ThetaExpansion.convDen θ w j := by
      calc (2 * θ) * (2 * θ * ThetaExpansion.convDen θ w j) + ThetaExpansion.convDen θ w j
          = (4 * θ ^ 2 + 1) * ThetaExpansion.convDen θ w j := by ring
        _ = 3 * ThetaExpansion.convDen θ w j := by rw [hθm]; ring
    linarith
  have heven : ∀ m₁ t : ℕ,
      (3 : ℝ) ^ t * ThetaExpansion.convDen θ w m₁ ≤ ThetaExpansion.convDen θ w (m₁ + 2 * t) := by
    intro m₁ t; induction t with
    | zero => simp
    | succ t ih =>
      rw [mul_add, mul_one, ← Nat.add_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hstep2 (m₁ + 2 * t))
  intro m₁ m₂ hm
  obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := ⟨m₂ - m₁, (Nat.add_sub_cancel' hm).symm⟩
  rw [Nat.add_sub_cancel_left]
  rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by omega, Nat.mul_div_right t (by decide)]; exact heven m₁ t
  · rw [show (2 * t + 1) / 2 = t by omega, ← Nat.add_assoc]
    exact (heven m₁ t).trans (hstep1 (m₁ + 2 * t))

private lemma sparseSeq_gap_ge {k : ℕ} (hk : 1000 ≤ k) :
    4 * k + 4 ≤ sparseSeq (k + 1) - sparseSeq k := by
  have hk1 : 1 ≤ k := by omega
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
  set a : ℝ := (k : ℝ) ^ ((1 : ℝ) / 4); set b : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have ha1 : 1 ≤ a := Real.one_le_rpow (Nat.one_le_cast.mpr hk1) (by norm_num)
  have hab : a ≤ b :=
    Real.rpow_le_rpow hk_nn (by exact_mod_cast (by omega : k ≤ k + 1)) (by norm_num)
  have ha4 : a ^ 4 = k := by rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]; norm_num
  have hb4 : b ^ 4 = ((k + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_nn]; norm_num
  have hb_le_2a : b ≤ 2 * a := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 4 ≠ 0)).mp (by
      rw [hb4, show (2 * a) ^ 4 = 16 * a ^ 4 by ring, ha4]
      exact_mod_cast (by omega : k + 1 ≤ 16 * k))
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba_sub : 1 / (15 * a ^ 3) ≤ b - a := by
    have hid : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = 1 := by
      calc (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = b ^ 4 - a ^ 4 := by ring
        _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by rw [hb4, ha4]
        _ = 1 := by push_cast; ring
    have hsum_le : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 15 * a ^ 3 := by
      have h1 : b ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ (by positivity) hb_le_2a 3
      have h2 : b ^ 2 * a ≤ (2 * a) ^ 2 * a := by gcongr
      have h3 : b * a ^ 2 ≤ (2 * a) * a ^ 2 := by gcongr
      linarith [show (2 * a) ^ 3 = 8 * a ^ 3 by ring,
        show (2 * a) ^ 2 * a = 4 * a ^ 3 by ring, show (2 * a) * a ^ 2 = 2 * a ^ 3 by ring]
    rw [div_le_iff₀ (by positivity)]
    exact hid.symm.trans_le (mul_le_mul_of_nonneg_left hsum_le hba_nn)
  have ha_le_k : a ≤ k := (le_self_pow₀ ha1 (by decide)).trans_eq ha4
  have hu_diff : 1 / (5 * (k : ℝ)) ≤ b ^ 3 - a ^ 3 := by
    have hid : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    have hquad : 3 * a ^ 2 ≤ b ^ 2 + b * a + a ^ 2 := by nlinarith
    rw [hid]
    calc 1 / (5 * (k : ℝ)) ≤ 1 / (5 * a) := by gcongr
      _ = (1 / (15 * a ^ 3)) * (3 * a ^ 2) := by
          have ha0 : a ≠ 0 := by positivity
          field_simp; ring
      _ ≤ (b - a) * (b ^ 2 + b * a + a ^ 2) := mul_le_mul hba_sub hquad (by positivity) hba_nn
  have ha3 : a ^ 3 = (k : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]; norm_num
  have hb3 : b ^ 3 = ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_nn]; norm_num
  have hexp_u₀ : (k : ℝ) ^ 3 / 24 ≤ Real.exp (a ^ 3) := by
    rw [ha3]; linarith [exp_rpow_three_fourths_gt hk1]
  have hexp_diff : (k : ℝ) ^ 2 / 120 ≤ Real.exp (b ^ 3) - Real.exp (a ^ 3) := by
    have h1 : b ^ 3 - a ^ 3 ≤ Real.exp (b ^ 3 - a ^ 3) - 1 := by
      linarith [Real.add_one_le_exp (b ^ 3 - a ^ 3)]
    have hmul : Real.exp (a ^ 3) * (b ^ 3 - a ^ 3) ≤ Real.exp (b ^ 3) - Real.exp (a ^ 3) := by
      calc Real.exp (a ^ 3) * (b ^ 3 - a ^ 3)
          ≤ Real.exp (a ^ 3) * (Real.exp (b ^ 3 - a ^ 3) - 1) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (b ^ 3) - Real.exp (a ^ 3) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    calc (k : ℝ) ^ 2 / 120 = ((k : ℝ) ^ 3 / 24) * (1 / (5 * (k : ℝ))) := by field_simp; ring
      _ ≤ Real.exp (a ^ 3) * (b ^ 3 - a ^ 3) := by gcongr
      _ ≤ Real.exp (b ^ 3) - Real.exp (a ^ 3) := hmul
  have hsp_k_le : (sparseSeq k : ℝ) ≤ Real.exp (a ^ 3) := by
    rw [sparseSeq_def, ha3]; exact Nat.floor_le (Real.exp_pos _).le
  have hsp_k1_gt : Real.exp (b ^ 3) - 1 < (sparseSeq (k + 1) : ℝ) := by
    rw [sparseSeq_def, ← hb3]; linarith [Nat.lt_floor_add_one (Real.exp (b ^ 3))]
  have hk_real : (1000 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hpoly : ((4 * k + 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 120 - 1 := by
    push_cast; nlinarith [sq_nonneg ((k : ℝ) - 1000)]
  have hle_sp : sparseSeq k ≤ sparseSeq (k + 1) := strictMono_sparseSeq.monotone (Nat.le_succ k)
  exact_mod_cast (by rw [Nat.cast_sub hle_sp]; linarith :
    ((4 * k + 4 : ℕ) : ℝ) ≤ ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ))

private lemma ztheta_scale_prev {N₀ n' : ℕ} (zp' : ZTheta) {X : ℕ → ℝ}
    (hv : zp'.val = (2 : ℝ) ^ insCount N₀ n' * X n')
    (hc : |zp'.conj| ≤ (2 : ℝ) ^ insCount N₀ n' * X n') :
    let z := zp'.smul (2 ^ (insCount N₀ (n' + 1) - insCount N₀ n') : ℤ)
    z.val = (2 : ℝ) ^ insCount N₀ (n' + 1) * X n' ∧
      |z.conj| ≤ (2 : ℝ) ^ insCount N₀ (n' + 1) * X n' := by
  intro z
  have hs : insCount N₀ n' ≤ insCount N₀ (n' + 1) := insCount_mono (Nat.le_succ n')
  refine ⟨?_, ?_⟩
  · rw [ZTheta.smul_val, hv]; push_cast; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
  · rw [ZTheta.smul_conj]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
      (by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs])

private lemma ztheta_lincomb_conj (za zb twoU : ZTheta) (heven : 2 ∣ twoU.im)
    (h2U : |twoU.conj| ≤ 8) {s A B C : ℝ} (hs : 0 ≤ s)
    (ha : |za.conj| ≤ s * A) (hb : |zb.conj| ≤ s * B) (hAC : A ≤ C) (hBC : B ≤ C) :
    |((za.smul 2).add (twoU.mulEven zb)).conj| ≤ 10 * s * C := by
  rw [ZTheta.add_conj, ZTheta.smul_conj, ZTheta.mulEven_conj heven]; push_cast
  have htri := abs_add_le ((2 : ℝ) * za.conj) (twoU.conj * zb.conj)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  have h1 : 2 * |za.conj| ≤ 2 * (s * C) := by nlinarith
  have h2 : |twoU.conj| * |zb.conj| ≤ 8 * (s * C) :=
    mul_le_mul h2U (hb.trans (mul_le_mul_of_nonneg_left hBC hs)) (abs_nonneg _) (by norm_num)
  linarith

private lemma half_iterate_mem_and_twoU {r : ℕ} (hr1 : 1 ≤ r) :
    let θ : ℝ := 1 / Real.sqrt 2
    let u : ℝ := (ThetaExpansion.gaussMap θ)^[r] (1 / 2)
    let twoU : ZTheta := if Odd r then ⟨4, -4⟩ else ⟨2, -2⟩
    u ∈ Set.Ioo 0 θ ∧ 2 ∣ twoU.im ∧ twoU.val = 2 * u ∧ |twoU.conj| ≤ 8 := by
  intro θ u twoU
  obtain ⟨huEven, huOdd, horb_even, horb_odd, _, _, _, _⟩ := half_orbit_and_digits
  obtain ⟨hθ0, hθ1, _, _, _, _⟩ := standing_params_two
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
  have heven_im : 2 ∣ twoU.im := by dsimp only [twoU]; split_ifs <;> decide
  have hconj : |twoU.conj| ≤ 8 := by
    dsimp only [twoU]; split_ifs <;> simp only [ZTheta.conj] <;> push_cast
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases Nat.even_or_odd r' with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hodd : Odd r := ⟨t, by omega⟩
    have hu_eq : u = 2 - Real.sqrt 2 := by
      dsimp only [u]; rw [hr', show t + t + 1 = 2 * t + 1 by omega]; exact horb_even t
    refine ⟨hu_eq ▸ huEven, heven_im, ?_, hconj⟩
    simp only [twoU, ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), ZTheta.val, hu_eq]
    push_cast; field_simp; nlinarith
  · have hnodd : ¬ Odd r := Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩
    have hu_eq : u = 1 - Real.sqrt 2 / 2 := by
      dsimp only [u]; rw [hr', show 2 * t + 1 + 1 = 2 * t + 2 by omega]; exact horb_odd t
    refine ⟨hu_eq ▸ huOdd, heven_im, ?_, hconj⟩
    simp only [twoU, ite_eq_right_iff.mpr (fun h ↦ absurd h hnodd), ZTheta.val, hu_eq]
    push_cast; field_simp; nlinarith

private lemma xTilde_cylinder_and_ne {N₀ k : ℕ} (hN₀ : 2 ≤ N₀)
    (hA : ∀ j, N₀ ≤ j → CondA 2 6 1 j) (hkN : N₀ ≤ k) (hk1000 : 1000 ≤ k) :
    let θ : ℝ := 1 / Real.sqrt 2
    let w := insertedSeq N₀ 1 (ThetaExpansion.natDigit θ (1 / 2))
    let n := sparseSeq k
    let r := nonInsertedCount N₀ n
    let u := (ThetaExpansion.gaussMap θ)^[r] (1 / 2)
    let xTilde := ThetaExpansion.mobiusEval θ w n u
    1 ≤ r ∧ xTilde ∈ ThetaExpansion.fullCylinder θ (sparseSeq (k + 1) - 1) w ∧
      ThetaExpansion.evalSeq θ w ≠ xTilde := by
  intro θ w n r u xTilde
  obtain ⟨hθ0, _, hm0, _, hθm, _⟩ := standing_params_two
  obtain ⟨hw_ge2, hw_ins7, _⟩ := insertedSeq_bounds hN₀ hA
  have hn3 : 3 ≤ n := three_le_sparseSeq (hN₀.trans hkN)
  have hr1 : 1 ≤ r := by
    have hnot1 : ¬ IsInsertedIndex N₀ 1 := by
      rintro ⟨j, hj, _⟩; have := three_le_sparseSeq (hN₀.trans hj); omega
    have h1 : nonInsertedCount N₀ 1 = 1 := by
      rw [nonInsertedCount_succ_of_not_inserted hnot1, nonInsertedCount_zero]
    have := nonInsertedCount_mono (N₀ := N₀) (by omega : 1 ≤ n); omega
  have hu_ioo : u ∈ Set.Ioo 0 θ := (half_iterate_mem_and_twoU hr1).1
  have hx₀_inf : ThetaExpansion.InfiniteExpansion θ (1 / 2) := half_orbit_and_digits.2.2.2.2.1
  obtain ⟨hxTilde_ioo, hxTilde_pref, hxTilde_iter⟩ :=
    mobiusEval_tail_digits hθ0 hm0 hθm w hw_ge2 n u hu_ioo
  have hgap : 4 * k + 4 ≤ sparseSeq (k + 1) - n := sparseSeq_gap_ge hk1000
  refine ⟨hr1, ?_, ?_⟩
  · rw [ThetaExpansion.mem_fullCylinder_iff]
    refine ⟨hxTilde_ioo.1.le, hxTilde_ioo.2.le, fun i hi1 hiN ↦ ?_⟩
    by_cases hin : i ≤ n
    · exact hxTilde_pref i hi1 hin
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, (Nat.add_sub_cancel' (by omega)).symm⟩
      have hj1 : 1 ≤ j := by omega
      have hnot_ins : ∀ t, 1 ≤ t → t ≤ j → ¬ IsInsertedIndex N₀ (n + t) := by
        intro t ht1 htj ⟨k', _, hk'⟩
        have := strictMono_sparseSeq.lt_iff_lt.mp (by omega : sparseSeq k < sparseSeq k')
        have := strictMono_sparseSeq.lt_iff_lt.mp (by omega : sparseSeq k' < sparseSeq (k + 1))
        omega
      have hcnt_add : ∀ t, t ≤ j → nonInsertedCount N₀ (n + t) = r + t := by
        intro t; induction t with
        | zero => simp [r]
        | succ t iht =>
          intro ht
          have hn_ni : ¬ IsInsertedIndex N₀ (n + t + 1) := by
            rw [Nat.add_assoc]; exact hnot_ins (t + 1) (by omega) ht
          rw [← Nat.add_assoc, nonInsertedCount_succ_of_not_inserted hn_ni, iht (by omega)]; omega
      have hw_nj : w (n + j) = ThetaExpansion.natDigit θ (1 / 2) (r + j) := by
        dsimp only [w]
        rw [insertedSeq_of_not_inserted (by omega) (hnot_ins j hj1 le_rfl), hcnt_add j le_rfl]
      rw [digit_add_eq_digit_iterate θ xTilde n j hj1, hxTilde_iter,
        ← digit_add_eq_digit_iterate θ (1 / 2) r j hj1,
        ← ThetaExpansion.coe_natDigit_eq_digit hx₀_inf (by omega), hw_nj]
  · intro heq
    set d := sparseSeq (k + 1) - n
    have hd1 : 1 ≤ d := by omega
    have hdig_y : ThetaExpansion.digit θ (ThetaExpansion.evalSeq θ w) (sparseSeq (k + 1)) =
        (w (sparseSeq (k + 1)) : ℕ∞) :=
      ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hw_ge2 (sparseSeq_pos (k + 1))
    have hdig_xT : ThetaExpansion.digit θ xTilde (sparseSeq (k + 1)) =
        (ThetaExpansion.natDigit θ (1 / 2) (r + d) : ℕ∞) := by
      rw [show sparseSeq (k + 1) = n + d by omega,
        digit_add_eq_digit_iterate θ xTilde n d hd1, hxTilde_iter,
        ← digit_add_eq_digit_iterate θ (1 / 2) r d hd1,
        ← ThetaExpansion.coe_natDigit_eq_digit hx₀_inf (by omega)]
    rw [heq, hdig_xT, Nat.cast_inj] at hdig_y
    have : 7 ≤ w (sparseSeq (k + 1)) := hw_ins7 (k + 1) (by omega)
    have : ThetaExpansion.natDigit θ (1 / 2) (r + d) ≤ 6 :=
      (half_digits_bounds (by omega : 1 ≤ r + d)).2
    omega

private lemma ztheta_approx_lower_bound {N₀ k : ℕ} (hN₀ : 2 ≤ N₀)
    (hA : ∀ j, N₀ ≤ j → CondA 2 6 1 j) {p : ℤ} {q : ℕ} (hq_pos : 0 < q)
    {y : ℝ} (hy_eq : ((p : ℝ) / (q : ℝ)) = y) :
    let θ : ℝ := 1 / Real.sqrt 2
    let w := insertedSeq N₀ 1 (ThetaExpansion.natDigit θ (1 / 2))
    let n := sparseSeq k
    let r := nonInsertedCount N₀ n
    let u := (ThetaExpansion.gaussMap θ)^[r] (1 / 2)
    let xTilde := ThetaExpansion.mobiusEval θ w n u
    1 ≤ r → y ≠ xTilde →
      (1 / 2 : ℝ) ≤
        (40 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ)) * (4 : ℝ) ^ k *
          ThetaExpansion.convDen θ w n ^ 2) * |y - xTilde| := by
  intro θ w n r u xTilde hr1 hy_ne_xTilde
  obtain ⟨hθ0, hθ1, hm0, _, hθm, _⟩ := standing_params_two
  obtain ⟨hw_ge2, _, _⟩ := insertedSeq_bounds hN₀ hA
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hw1_eq2 : w 1 = 2 := by
    have hnot1 : ¬ IsInsertedIndex N₀ 1 := by
      rintro ⟨j, hj, _⟩; have := three_le_sparseSeq (hN₀.trans hj); omega
    dsimp only [w]; rw [insertedSeq_of_not_inserted le_rfl hnot1,
      show nonInsertedCount N₀ 1 = 1 by
        rw [nonInsertedCount_succ_of_not_inserted hnot1, nonInsertedCount_zero]]
    exact half_orbit_and_digits.2.2.2.2.2.1
  have hP_lift := ztheta_recurrence hN₀ (ThetaExpansion.convNum θ w)
    (fun j ↦ ThetaExpansion.convNum_succ θ w (j + 1)) ⟨0, 0⟩ ⟨1, 0⟩
    (by norm_num [ZTheta.val]) (by norm_num [ZTheta.conj])
    (by norm_num [ZTheta.val]) (by norm_num [ZTheta.conj])
  have hQ_lift := ztheta_recurrence hN₀ (ThetaExpansion.convDen θ w)
    (fun j ↦ ThetaExpansion.convDen_succ θ w (j + 1)) ⟨1, 0⟩ ⟨0, 2⟩
    (by norm_num [ZTheta.val]) (by norm_num [ZTheta.conj])
    (by simp only [ZTheta.val, ThetaExpansion.convDen_one, hw1_eq2]; push_cast; dsimp [θ]; ring)
    (by simp only [ZTheta.conj, ThetaExpansion.convDen_one, hw1_eq2]; push_cast; dsimp only [θ]
        rw [zero_sub, abs_neg, abs_of_pos (by positivity)])
  have h2θ : 1 ≤ 2 * θ :=
    (sq_le_sq₀ zero_le_one (by positivity)).mp (by rw [one_pow, mul_pow, hθm]; norm_num)
  have hP_le_Q : ∀ m, ThetaExpansion.convNum θ w m ≤ ThetaExpansion.convDen θ w m :=
    convNum_le_convDen hθ0 w (hw_ge2 1 le_rfl) h2θ
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (sparseSeq_pos k)).symm⟩
  obtain ⟨hu_ioo, htwoU_even, htwoU_val, htwoU_conj⟩ := half_iterate_mem_and_twoU hr1
  let twoU : ZTheta := if Odd r then ⟨4, -4⟩ else ⟨2, -2⟩
  obtain ⟨zp, hzp_v, hzp_c⟩ := hP_lift n; obtain ⟨zq, hzq_v, hzq_c⟩ := hQ_lift n
  obtain ⟨zp', hzp'_v, hzp'_c⟩ := hP_lift n'; obtain ⟨zq', hzq'_v, hzq'_c⟩ := hQ_lift n'
  obtain ⟨hzpp_v, hzpp_c⟩ := ztheta_scale_prev zp' hzp'_v hzp'_c
  obtain ⟨hzqp_v, hzqp_c⟩ := ztheta_scale_prev zq' hzq'_v hzq'_c
  let zpp := zp'.smul (2 ^ (insCount N₀ (n' + 1) - insCount N₀ n') : ℤ)
  let zqp := zq'.smul (2 ^ (insCount N₀ (n' + 1) - insCount N₀ n') : ℤ)
  set Qn := ThetaExpansion.convDen θ w n; set Qnp := ThetaExpansion.convDenPrev θ w n
  set Pn := ThetaExpansion.convNum θ w n; set Pnp := ThetaExpansion.convNumPrev θ w n
  have hw1_all : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ w i := fun i hi _ ↦ le_trans (by decide) (hw_ge2 i hi)
  have hQn_pos : 0 < Qn := ThetaExpansion.convDen_pos hθ0 hw1_all
  have hQnp_nn : 0 ≤ Qnp := ThetaExpansion.convDenPrev_nonneg hθ0 hw1_all
  have hQnp_le : Qnp ≤ Qn :=
    (ThetaExpansion.convDenPrev_le_mul_convDen hθ0 hm0 hθm (fun i hi _ ↦ hw_ge2 i hi)).trans
      (mul_le_of_le_one_left hQn_pos.le hθ1.le)
  have hQnp_eq : Qnp = ThetaExpansion.convDen θ w n' := by
    dsimp only [Qnp]; rw [hn', ThetaExpansion.convDenPrev_succ]
  have hPnp_eq : Pnp = ThetaExpansion.convNum θ w n' := by
    dsimp only [Pnp]; rw [hn', ThetaExpansion.convNumPrev_succ]
  have hPnp_le : Pnp ≤ Qn := (hPnp_eq ▸ hP_le_Q n').trans (hQnp_eq ▸ hQnp_le)
  set Dn := Qn + u * Qnp; set Nn := Pn + u * Pnp
  have hu_pos : 0 < u := hu_ioo.1
  have hu_lt1 : u < 1 := hu_ioo.2.trans hθ1
  have hDn_pos : 0 < Dn := by positivity
  have hDn_le : Dn ≤ 2 * Qn := by
    have : u * Qnp ≤ 1 * Qn := mul_le_mul hu_lt1.le hQnp_le hQnp_nn zero_le_one
    linarith
  let dHat := (zq.smul 2).add (twoU.mulEven zqp)
  let nHat := (zp.smul 2).add (twoU.mulEven zpp)
  have hsn : insCount N₀ n = insCount N₀ (n' + 1) := by rw [hn']
  have hzqp_v' : zqp.val = (2 : ℝ) ^ insCount N₀ n * Qnp := by rw [hQnp_eq, hsn]; exact hzqp_v
  have hzpp_v' : zpp.val = (2 : ℝ) ^ insCount N₀ n * Pnp := by rw [hPnp_eq, hsn]; exact hzpp_v
  have hzqp_c' : |zqp.conj| ≤ (2 : ℝ) ^ insCount N₀ n * Qnp := by rw [hQnp_eq, hsn]; exact hzqp_c
  have hzpp_c' : |zpp.conj| ≤ (2 : ℝ) ^ insCount N₀ n * Pnp := by rw [hPnp_eq, hsn]; exact hzpp_c
  have hdHat_v : dHat.val = (2 : ℝ) ^ (insCount N₀ n + 1) * Dn := by
    rw [ZTheta.add_val, ZTheta.smul_val, ZTheta.mulEven_val htwoU_even,
      hzq_v, htwoU_val, hzqp_v', pow_succ']; push_cast; dsimp only [Dn]; ring
  have hnHat_v : nHat.val = (2 : ℝ) ^ (insCount N₀ n + 1) * Nn := by
    rw [ZTheta.add_val, ZTheta.smul_val, ZTheta.mulEven_val htwoU_even,
      hzp_v, htwoU_val, hzpp_v', pow_succ']; push_cast; dsimp only [Nn]; ring
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ insCount N₀ n := by positivity
  have hdHat_c := ztheta_lincomb_conj zq zqp twoU htwoU_even htwoU_conj hpow_nn hzq_c hzqp_c'
    le_rfl hQnp_le
  have hnHat_c := ztheta_lincomb_conj zp zpp twoU htwoU_even htwoU_conj hpow_nn hzp_c hzpp_c'
    (hP_le_Q n) hPnp_le
  let alphaHat := (dHat.smul p).sub (nHat.smul (q : ℤ))
  have hxTilde_eq : xTilde = Nn / Dn := by
    dsimp only [xTilde, Nn, Dn, Pn, Pnp, Qn, Qnp]; rw [ThetaExpansion.mobiusEval_def]
  have halpha_v : alphaHat.val =
      (2 : ℝ) ^ (insCount N₀ n + 1) * (q : ℝ) * Dn * (y - xTilde) := by
    rw [ZTheta.sub_val, ZTheta.smul_val, ZTheta.smul_val, hdHat_v, hnHat_v, ← hy_eq, hxTilde_eq]
    push_cast; have hDn0 : Dn ≠ 0 := hDn_pos.ne'; have hq0' : (q : ℝ) ≠ 0 := hq_real.ne'
    field_simp
  have halpha_ne : alphaHat.val ≠ 0 := by
    rw [halpha_v]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hq_real.ne') hDn_pos.ne')
      (sub_ne_zero.mpr hy_ne_xTilde)
  have halpha_c :
      |alphaHat.conj| ≤ 10 * (|(p : ℝ)| + (q : ℝ)) * (2 : ℝ) ^ insCount N₀ n * Qn := by
    rw [ZTheta.sub_conj, ZTheta.smul_conj, ZTheta.smul_conj]; push_cast
    have htri := abs_sub ((p : ℝ) * dHat.conj) ((q : ℝ) * nHat.conj)
    rw [abs_mul, abs_mul, abs_of_pos hq_real] at htri
    have h1 : |(p : ℝ)| * |dHat.conj| ≤ |(p : ℝ)| * (10 * (2 : ℝ) ^ insCount N₀ n * Qn) := by gcongr
    have h2 : (q : ℝ) * |nHat.conj| ≤ (q : ℝ) * (10 * (2 : ℝ) ^ insCount N₀ n * Qn) := by gcongr
    linarith
  have hnorm := ZTheta.norm_lower_bound halpha_ne
  have halpha_v_upper : |alphaHat.val| ≤
      4 * (q : ℝ) * (2 : ℝ) ^ insCount N₀ n * Qn * |y - xTilde| := by
    rw [halpha_v, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (insCount N₀ n + 1)),
      abs_of_pos hq_real, abs_of_pos hDn_pos, pow_succ']
    calc 2 * (2 : ℝ) ^ insCount N₀ n * (q : ℝ) * Dn * |y - xTilde|
        ≤ 2 * (2 : ℝ) ^ insCount N₀ n * (q : ℝ) * (2 * Qn) * |y - xTilde| := by gcongr
      _ = 4 * (q : ℝ) * (2 : ℝ) ^ insCount N₀ n * Qn * |y - xTilde| := by ring
  have h4pow : (2 : ℝ) ^ insCount N₀ n * (2 : ℝ) ^ insCount N₀ n = (4 : ℝ) ^ insCount N₀ n := by
    rw [← mul_pow]; norm_num
  have hprod_upper : (1 / 2 : ℝ) ≤
      (40 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ)) * (4 : ℝ) ^ insCount N₀ n * Qn ^ 2) *
        |y - xTilde| := by
    have h1 := mul_le_mul halpha_v_upper halpha_c (abs_nonneg _) (by positivity)
    have h2 :
        (4 * (q : ℝ) * (2 : ℝ) ^ insCount N₀ n * Qn * |y - xTilde|) *
            (10 * (|(p : ℝ)| + (q : ℝ)) * (2 : ℝ) ^ insCount N₀ n * Qn) =
          (40 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ)) *
            ((2 : ℝ) ^ insCount N₀ n * (2 : ℝ) ^ insCount N₀ n) * Qn ^ 2) * |y - xTilde| := by
      ring
    rw [h2, h4pow] at h1; linarith
  have hs_le_k : (4 : ℝ) ^ insCount N₀ n ≤ (4 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (insCount_sparseSeq_le (by omega) k)
  have hmul_le : 40 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ)) * (4 : ℝ) ^ insCount N₀ n * Qn ^ 2 ≤
      40 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ)) * (4 : ℝ) ^ k * Qn ^ 2 := by gcongr
  exact hprod_upper.trans (mul_le_mul_of_nonneg_right hmul_le (abs_nonneg _))

private lemma irrational_inserted_evalSeq {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hA : ∀ k, N₀ ≤ k → CondA 2 6 1 k) :
    let θ : ℝ := 1 / Real.sqrt 2
    let w := insertedSeq N₀ 1 (ThetaExpansion.natDigit θ (1 / 2))
    Irrational (ThetaExpansion.evalSeq θ w) := by
  intro θ w
  obtain ⟨hθ0, _, hm0, _, hθm, _⟩ := standing_params_two
  change 0 < θ at hθ0; change θ ^ 2 = 1 / (2 : ℝ) at hθm
  obtain ⟨hw_ge2, _, _⟩ := insertedSeq_bounds hN₀ hA
  change ∀ i, 1 ≤ i → 2 ≤ w i at hw_ge2
  set y : ℝ := ThetaExpansion.evalSeq θ w
  rintro ⟨qRat, hy_rat⟩
  set p : ℤ := qRat.num; set q : ℕ := qRat.den
  have hq_pos : 0 < q := Nat.pos_of_ne_zero qRat.den_nz
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hy_eq : ((p : ℝ) / (q : ℝ)) = y := by rwa [Rat.cast_def] at hy_rat
  let C₀ : ℝ := 80 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ))
  have h_asymp : ∀ k : ℕ, max N₀ 1000 ≤ k → (81 : ℝ) ^ k ≤ C₀ * θ * (4 : ℝ) ^ k := by
    intro k hk_max
    have hkN : N₀ ≤ k := (le_max_left N₀ 1000).trans hk_max
    have hk1000 : 1000 ≤ k := (le_max_right N₀ 1000).trans hk_max
    set n := sparseSeq k; set N := sparseSeq (k + 1) - 1
    have hgap : 4 * k + 4 ≤ sparseSeq (k + 1) - n := sparseSeq_gap_ge hk1000
    obtain ⟨hr1, hxTilde_cyl, hy_ne⟩ := xTilde_cylinder_and_ne hN₀ hA hkN hk1000
    set xTilde := ThetaExpansion.mobiusEval θ w n
      ((ThetaExpansion.gaussMap θ)^[nonInsertedCount N₀ n] (1 / 2))
    have hlower := ztheta_approx_lower_bound hN₀ hA (k := k) hq_pos hy_eq hr1 hy_ne
    have hy_cyl : y ∈ ThetaExpansion.fullCylinder θ N w :=
      ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw_ge2 N
    have hdist_upper : |y - xTilde| ≤ θ / ThetaExpansion.convDen θ w N ^ 2 :=
      ThetaExpansion.dist_le_of_mem_fullCylinder hθ0 hm0 hθm (by omega : 1 ≤ N)
        (fun i hi _ ↦ hw_ge2 i hi) hy_cyl hxTilde_cyl
    set Qn := ThetaExpansion.convDen θ w n
    have hQn_pos : 0 < Qn :=
      ThetaExpansion.convDen_pos hθ0 (fun i hi _ ↦ le_trans (by decide) (hw_ge2 i hi))
    have hQ_grow := convDen_step_growth hθ0 (by simpa using hθm) w hw_ge2 n N (by omega)
    have hpow3 : (9 : ℝ) ^ k ≤ (3 : ℝ) ^ ((N - n) / 2) := by
      calc (9 : ℝ) ^ k = (3 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
        _ ≤ (3 : ℝ) ^ ((N - n) / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hQN_ge : (9 : ℝ) ^ k * Qn ≤ ThetaExpansion.convDen θ w N :=
      (mul_le_mul_of_nonneg_right hpow3 hQn_pos.le).trans hQ_grow
    have hQN_sq : (81 : ℝ) ^ k * Qn ^ 2 ≤ ThetaExpansion.convDen θ w N ^ 2 := by
      calc (81 : ℝ) ^ k * Qn ^ 2 = ((9 : ℝ) ^ 2) ^ k * Qn ^ 2 := by norm_num
        _ = ((9 : ℝ) ^ k * Qn) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul, mul_pow]
        _ ≤ ThetaExpansion.convDen θ w N ^ 2 := pow_le_pow_left₀ (by positivity) hQN_ge 2
    have hupper_k : |y - xTilde| ≤ θ / ((81 : ℝ) ^ k * Qn ^ 2) :=
      hdist_upper.trans (div_le_div_of_nonneg_left hθ0.le (by positivity) hQN_sq)
    have hcomb := hlower.trans (mul_le_mul_of_nonneg_left hupper_k (by positivity))
    have hQn0 : Qn ≠ 0 := hQn_pos.ne'
    have h81_0 : (81 : ℝ) ^ k ≠ 0 := by positivity
    have hsimp : (40 * (q : ℝ) * (|(p : ℝ)| + (q : ℝ)) * (4 : ℝ) ^ k * Qn ^ 2) *
        (θ / ((81 : ℝ) ^ k * Qn ^ 2)) = (C₀ * θ * (4 : ℝ) ^ k) / (2 * (81 : ℝ) ^ k) := by
      simp only [C₀]; field_simp; ring
    rw [hsimp, le_div_iff₀ (by positivity)] at hcomb; linarith
  have htend : Filter.Tendsto (fun k : ℕ ↦ (81 / 4 : ℝ) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (C₀ * θ))
  set k := max K (max N₀ 1000)
  have h1 := hK k (le_max_left K _); have h2 := h_asymp k (le_max_right K _)
  rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)] at h1; linarith

/-! ### Main Rational Seed Counterexample -/

private lemma nonInsertedCount_eq_deletedIdx (N₀ : ℕ) :
    ∀ n : ℕ, nonInsertedCount N₀ n = deletedIdx N₀ n
  | 0 => by rw [nonInsertedCount_zero, deletedIdx_def, insertedCount_zero]
  | n + 1 => by
    by_cases h : IsInsertedIndex N₀ (n + 1)
    · rw [nonInsertedCount_succ_of_inserted h, deletedIdx_def,
        insertedCount_succ_of_inserted h, nonInsertedCount_eq_deletedIdx N₀ n, deletedIdx_def]
      have hle := (insertedCount_le_sub N₀ n).trans (Nat.sub_le n N₀)
      omega
    · rw [nonInsertedCount_succ_of_not_inserted h, deletedIdx_def,
        insertedCount_succ_of_not_inserted h, nonInsertedCount_eq_deletedIdx N₀ n, deletedIdx_def]
      have hle := (insertedCount_le_sub N₀ n).trans (Nat.sub_le n N₀)
      omega

private lemma insertedSeq_eq_insertionDigits (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) :
    ∀ i : ℕ, insertedSeq N₀ α a₀ i = insertionDigits N₀ α a₀ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | n
    · simp
    · by_cases hins : IsInsertedIndex N₀ (n + 1)
      · obtain ⟨k, hkN, hk_eq⟩ := hins
        rw [← hk_eq, insertedSeq_of_inserted hkN, insertionDigits_of_inserted hkN]
        have hsum : (∑ j ∈ Finset.range (sparseSeq k - 1), insertedSeq N₀ α a₀ (j + 1)) =
            ∑ j ∈ Finset.range (sparseSeq k - 1), insertionDigits N₀ α a₀ (j + 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact ih (j + 1) (by omega)
        rw [hsum]
      · rw [insertedSeq_of_not_inserted (Nat.succ_pos n) hins,
          insertionDigits_of_not_inserted (Nat.succ_pos n) hins, nonInsertedCount_eq_deletedIdx]

/-- Explicit counterexample showing that deleting sparse inserted digits via `seedMap` from a point
of `cylinderPiece θ m M N₀ (sparseSeq N₀) α w` can produce a rational seed outside
`ThetaExpansion.boundedDigitsSet θ m M`: for $m = 2$, $\theta = 1/\sqrt{2}$, $M = 6 > 2m + 1$,
$\alpha = 1$, and $N_0 \ge 16$ from `exists_strong_threshold`, the rational point $x_0 = 1/2$ has
periodic $\theta$-expansion $(2, \overline{2, 4})$ and lies in
`ThetaExpansion.unrestrictedBoundedDigitsSet θ 2 6 \ ThetaExpansion.boundedDigitsSet θ 2 6`, while
inserting the sparse digits via `insertionMap θ N₀ 1 x₀` yields an irrational point
$y \in \mathrm{cylinderPiece}\,\theta\,2\,6\,N_0\,(\mathrm{sparseSeq}\,N_0)\,1\,w$ satisfying
`seedMap θ N₀ y = 1 / 2 ∉ ThetaExpansion.boundedDigitsSet θ 2 6` (repaired by
`seedMap_mem_unrestrictedBoundedDigitsSet` and `dimH_boundedDigitsSet_eq_unrestricted`). -/
theorem erratum_rational_seed_image :
    let m : ℕ := 2
    let θ : ℝ := 1 / Real.sqrt 2
    let M : ℕ := 6
    let α : ℝ := 1
    let x₀ : ℝ := 1 / 2
    0 < θ ∧ θ < 1 ∧ 0 < m ∧ ¬ IsSquare m ∧ θ ^ 2 = 1 / (m : ℝ) ∧ Irrational θ ∧
      2 * m + 1 < M ∧
      x₀ ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M ∧
      ¬ Irrational x₀ ∧
      x₀ ∉ ThetaExpansion.boundedDigitsSet θ m M ∧
      ThetaExpansion.InfiniteExpansion θ x₀ ∧
      ThetaExpansion.natDigit θ x₀ 1 = 2 ∧
      (∀ k : ℕ, ThetaExpansion.natDigit θ x₀ (2 * k + 2) = 2) ∧
      (∀ k : ℕ, ThetaExpansion.natDigit θ x₀ (2 * k + 3) = 4) ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        (∀ k, N₀ ≤ k → CondA m M α k ∧ CondB α k ∧ CondC k) ∧
        let w := insertionDigits N₀ α (ThetaExpansion.natDigit θ x₀)
        let y := insertionMap θ N₀ α x₀
        IsAdmissiblePrefix m M N₀ α (sparseSeq N₀) w ∧
        y ∈ rawConstructedSubset θ m M N₀ α ∧
        Irrational y ∧
        y ∈ cylinderPiece θ m M N₀ (sparseSeq N₀) α w ∧
        seedMap θ N₀ y = x₀ ∧
        seedMap θ N₀ y ∉ ThetaExpansion.boundedDigitsSet θ m M := by
  intro m θ M α x₀
  obtain ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr_θ⟩ := standing_params_two
  obtain ⟨_, _, _, _, hx₀_inf, hdig1, hdig_even, hdig_odd⟩ := half_orbit_and_digits
  have hx₀_icc : x₀ ∈ Set.Icc 0 θ :=
    ⟨by norm_num [x₀], one_div_le_one_div_of_le (by linarith [sqrt_two_bounds.1])
      (by linarith [sqrt_two_bounds.2] : Real.sqrt 2 ≤ 2)⟩
  have hx₀_unres : x₀ ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M := by
    rw [ThetaExpansion.mem_unrestrictedBoundedDigitsSet_iff]
    refine ⟨hx₀_icc.1, hx₀_icc.2, fun n hn ↦ ?_⟩
    rw [← ThetaExpansion.coe_natDigit_eq_digit hx₀_inf hn]
    exact_mod_cast half_digits_bounds hn
  have hx₀_rat : ¬ Irrational x₀ := fun hirr ↦ hirr ⟨1 / 2, by norm_num [x₀]⟩
  have hx₀_not_bd : x₀ ∉ ThetaExpansion.boundedDigitsSet θ m M := by
    rw [ThetaExpansion.mem_boundedDigitsSet_iff]; exact fun h ↦ hx₀_rat h.2.2.1
  obtain ⟨N₀, hN₀_16, hcond, _⟩ := exists_strong_threshold hm0 M (by norm_num : (0 : ℝ) < α)
  have hN₀_2 : 2 ≤ N₀ := by omega
  have hA : ∀ k, N₀ ≤ k → CondA m M α k := fun k hk ↦ (hcond k hk).1
  refine ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr_θ, by decide, hx₀_unres, hx₀_rat, hx₀_not_bd,
    hx₀_inf, hdig1, hdig_even, hdig_odd, N₀, hN₀_16, hcond, ?_⟩
  intro w y
  have hw_eq : insertedSeq N₀ α (ThetaExpansion.natDigit θ x₀) = w :=
    funext (insertedSeq_eq_insertionDigits N₀ α (ThetaExpansion.natDigit θ x₀))
  have hy_eq : ThetaExpansion.evalSeq θ w = y :=
    (insertionMap_def θ N₀ α x₀).symm
  have hy_eq_ins :
      ThetaExpansion.evalSeq θ (insertedSeq N₀ α (ThetaExpansion.natDigit θ x₀)) = y := by
    rw [hw_eq, hy_eq]
  obtain ⟨hw_ge2, _, _⟩ := insertedSeq_bounds hN₀_2 hA
  rw [hw_eq] at hw_ge2
  have hy_raw : y ∈ rawConstructedSubset θ m M N₀ α :=
    insertionMap_mem_rawConstructedSubset hθ0 hm0 hθm hN₀_2 hA hx₀_unres
  have hy_ioo : y ∈ Set.Ioo 0 θ := by
    rw [← hy_eq]
    exact ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw_ge2
  have hy_dig : ∀ i, 1 ≤ i → ThetaExpansion.natDigit θ y i = w i := by
    intro i hi
    rw [← hy_eq]
    exact ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw_ge2 hi
  have hadm : IsAdmissiblePrefix m M N₀ α (sparseSeq N₀) w := by
    rw [isAdmissiblePrefix_iff_exists_mem hθ0 hm0 (by decide : m ≤ M) hθm hN₀_2 hA]
    exact ⟨y, hy_raw, fun i hi _ ↦ hy_dig i hi⟩
  have hy_irr : Irrational y := by
    rw [← hy_eq_ins]
    exact irrational_inserted_evalSeq hN₀_2 hA
  have hy_cyl : y ∈ ThetaExpansion.cylinder θ (sparseSeq N₀) w := by
    rw [ThetaExpansion.mem_cylinder_iff]
    refine ⟨hy_ioo.1.le, hy_ioo.2.le, hy_irr, fun i hi _ ↦ ?_⟩
    rw [← hy_eq]
    exact ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hw_ge2 hi
  have hy_piece : y ∈ cylinderPiece θ m M N₀ (sparseSeq N₀) α w := by
    rw [mem_cylinderPiece_iff, mem_constructedSubset_iff]
    exact ⟨⟨hy_raw, hy_irr⟩, hy_cyl⟩
  have hseed : seedMap θ N₀ y = x₀ :=
    seedMap_insertionMap hθ0 hm0 hθm hN₀_2 hA hx₀_unres
  refine ⟨hadm, hy_raw, hy_irr, hy_piece, hseed, ?_⟩
  rwa [hseed]

end Papers.arxiv_2604_00587

end
