module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Girard, Alain Plagne, "The
   Davenport constant of low-dimensional boxes", arXiv:2610.16562,
   https://arxiv.org/abs/2610.16562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16562.PlanarMatrix

import Mathlib.Tactic.LinearCombination

/-!
# Three-Supported Davenport Constant and Extremal Zero-Sum Sequences in Two-Dimensional Boxes

Two-dimensional box results of Girard and Plagne (`arXiv:2610.16562v1`): the explicit minimal
zero-sum sequence $S(m)$ over $\llbracket -m, m \rrbracket^2$ of support size $3$ and length
$4m^2 - q(m)$, the Cramer-kernel and sign-pattern matrix reductions, the exact evaluation
$\mathsf{D}^{(3)}(\llbracket -m, m \rrbracket^2) = 4m^2 - q(m)$ and inverse uniqueness up to square
symmetries and term reordering for all $m \ge 2$, the resulting lower bounds on
$\mathsf{D}(\llbracket -m, m \rrbracket^2)$, the `Prop` formulation and support-size equivalence of
the two-dimensional box Davenport conjecture, and the base-case evaluation
$\mathsf{D}(\llbracket -1, 1 \rrbracket^2) = 4$.

## Main declarations

- `extremalSupp2D`, `extremalMult2D`, `extremalLen2D`, `extremalSeq2D`, `extremalLen2D_eq`,
  `range_extremalSeq2D_subset_intSymmBox`, `ncard_range_extremalSeq2D`,
  `isMinimalZeroSumSeq_extremalSeq2D`: explicit three-element-supported planar sequence $S(m)$ and
  its minimality for all $m \ge 2$.
- `supportMatrix_mem_primMinorMatrices2x3_and_eq_minorAbsSum2x3`,
  `exists_analogous_mem_signPatternPrimMatrices2x3_of_maximal`: Cramer-kernel primitivity and
  sign-pattern analogy reductions for extremal support-$3$ minimal zero-sum sequences.
- `supportDavenportConst_three_intSymmBox_two`,
  `supportDavenportConst_three_intSymmBox_two_two`,
  `isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff`: exact formula
  $\mathsf{D}^{(3)}(\llbracket -m, m \rrbracket^2) = 4m^2 - q(m)$ and inverse classification for
  all $m \ge 2$.
- `four_mul_sq_sub_leastNonDivPrime_le_subsetDavenportConst`,
  `four_mul_sq_sub_one_add_four_log_le_subsetDavenportConst`,
  `exists_isBigO_log_four_mul_sq_sub_le_subsetDavenportConst`: lower bounds on
  $\mathsf{D}(\llbracket -m, m \rrbracket^2)$.
- `Box2DDavenportValueConjecture`, `Box2DDavenportConjecture`,
  `box2DDavenportConjecture_iff_forall_maximal_ncard_range_eq_three`,
  `subsetDavenportConst_intSymmBox_two_one`: open conjecture predicates (`Prop`), unconditional
  equivalence with every maximal minimal zero-sum sequence having support cardinality $3$, and
  exact unit-square evaluation $\mathsf{D}(\llbracket -1, 1 \rrbracket^2) = 4$.

## Source correspondence

Cites `Davenport_low_dim_boxes.tex`:

- Base case $\mathsf{D}(\llbracket -1, 1 \rrbracket^2) = 4$ (line 120):
  `subsetDavenportConst_intSymmBox_two_one`.
- Explicit sequence $S(m)$ and lower-bound minimality (lines 145–167, 250–320):
  `extremalSupp2D`, `extremalMult2D`, `extremalLen2D`, `extremalSeq2D`, `extremalLen2D_eq`,
  `range_extremalSeq2D_subset_intSymmBox`, `ncard_range_extremalSeq2D`,
  `isMinimalZeroSumSeq_extremalSeq2D`.
- `\label{th1}` and $m = 2$ specialization (lines 169–177, 370–390):
  `supportDavenportConst_three_intSymmBox_two`, `supportDavenportConst_three_intSymmBox_two_two`,
  `isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff`.
- `\label{improvement44}` (lines 181–191):
  `four_mul_sq_sub_leastNonDivPrime_le_subsetDavenportConst`,
  `four_mul_sq_sub_one_add_four_log_le_subsetDavenportConst`,
  `exists_isBigO_log_four_mul_sq_sub_le_subsetDavenportConst`.
- `\label{conj8999}` (lines 198–202): `Box2DDavenportValueConjecture`, `Box2DDavenportConjecture`,
  `box2DDavenportConjecture_iff_forall_maximal_ncard_range_eq_three`.
- Unlabelled Cramer-kernel primitivity lemma and `\label{lelele6}` (lines 415–508):
  `supportMatrix_mem_primMinorMatrices2x3_and_eq_minorAbsSum2x3`,
  `exists_analogous_mem_signPatternPrimMatrices2x3_of_maximal`.

## Formalization Notes

None in this module (the negative-minor statement discrepancy on $\mathcal{C}'$ is isolated and
resolved in `Papers.arxiv_2610_16562.PlanarMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2610_16562

open PaperLib PaperLib.Set

private lemma isMinimalZeroSumSeq_comp_equiv' {ℓ₁ ℓ₂ : ℕ} {f : Fin ℓ₂ → Fin 2 → ℤ}
    (e : Fin ℓ₁ ≃ Fin ℓ₂) : IsMinimalZeroSumSeq (f ∘ e) ↔ IsMinimalZeroSumSeq f := by
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero,
    isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
  have hzs : IsZeroSumSeq (f ∘ e) ↔ IsZeroSumSeq f := by
    rw [isZeroSumSeq_iff, isZeroSumSeq_iff]
    exact (Equiv.sum_comp e f).symm ▸ Iff.rfl
  rw [hzs]
  refine and_congr_right fun _ ↦ ⟨fun h I hI hsum ↦ ?_, fun h I hI hsum ↦ ?_⟩
  · have hI' : (I.image e.symm).Nonempty := hI.image _
    have hsum' : ∑ i ∈ I.image e.symm, (f ∘ e) i = 0 := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ e.symm.injective hxy)]
      simpa using hsum
    have huniv := h _ hI' hsum'
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hj : e.symm j ∈ I.image e.symm := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp hj with ⟨k, hk, hkj⟩
    rwa [← e.symm.injective hkj]
  · have hI' : (I.image e).Nonempty := hI.image _
    have hsum' : ∑ j ∈ I.image e, f j = 0 := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ e.injective hxy)]
      exact hsum
    have huniv := h _ hI' hsum'
    ext i
    simp only [Finset.mem_univ, iff_true]
    have hi : e i ∈ I.image e := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp hi with ⟨k, hk, hki⟩
    rwa [← e.injective hki]

private lemma isMinimalZeroSumSeq_comp_addEquiv' {ℓ : ℕ} {f : Fin ℓ → Fin 2 → ℤ}
    (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) :
    IsMinimalZeroSumSeq (g ∘ f) ↔ IsMinimalZeroSumSeq f := by
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero,
    isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
  have hzs : IsZeroSumSeq (g ∘ f) ↔ IsZeroSumSeq f := by
    rw [isZeroSumSeq_iff, isZeroSumSeq_iff]
    change ∑ i, g (f i) = 0 ↔ ∑ i, f i = 0
    rw [← map_sum g f Finset.univ, map_eq_zero_iff g g.injective]
  rw [hzs]
  refine and_congr_right fun _ ↦ ⟨fun h I hI hsum ↦ ?_, fun h I hI hsum ↦ ?_⟩
  · refine h I hI ?_
    change ∑ i ∈ I, g (f i) = 0
    rw [← map_sum g f I, hsum, map_zero]
  · refine h I hI ?_
    rw [← map_eq_zero_iff g g.injective, map_sum]
    exact hsum

/-! ### Cramer Kernel Helpers and Explicit Sequence $S(m)$ -/

private lemma sum_cramerVec2x3_smul_col (A : Matrix (Fin 2) (Fin 3) ℤ) :
    ∑ j : Fin 3, cramerVec2x3 A j • (fun r ↦ A r j) = 0 := by
  ext r
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    cramerVec2x3_zero, cramerVec2x3_one, cramerVec2x3_two, det_eraseCol2x3_zero,
    det_eraseCol2x3_one, det_eraseCol2x3_two]
  fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> ring

private lemma sum_smul_col_eq_zero_iff_cramerVec2x3 {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : cramerVec2x3 A ≠ 0) (c : Fin 3 → ℤ) :
    ∑ j : Fin 3, c j • (fun r ↦ A r j) = 0 ↔
      ∃ s t : ℤ, s ≠ 0 ∧ ∀ j : Fin 3, s * c j = t * cramerVec2x3 A j := by
  refine ⟨fun hsum ↦ ?_, fun ⟨s, t, hs, hst⟩ ↦ ?_⟩
  · have h0 : c 0 * A 0 0 + c 1 * A 0 1 + c 2 * A 0 2 = 0 := by
      simpa [Fin.sum_univ_three] using congrFun hsum 0
    have h1 : c 0 * A 1 0 + c 1 * A 1 1 + c 2 * A 1 2 = 0 := by
      simpa [Fin.sum_univ_three] using congrFun hsum 1
    have h01 : cramerVec2x3 A 0 * c 1 = c 0 * cramerVec2x3 A 1 := by
      simp only [cramerVec2x3_zero, cramerVec2x3_one, det_eraseCol2x3_zero, det_eraseCol2x3_one]
      linear_combination A 1 2 * h0 - A 0 2 * h1
    have h02 : cramerVec2x3 A 0 * c 2 = c 0 * cramerVec2x3 A 2 := by
      simp only [cramerVec2x3_zero, cramerVec2x3_two, det_eraseCol2x3_zero, det_eraseCol2x3_two]
      linear_combination -(A 1 1 * h0 - A 0 1 * h1)
    have h12 : cramerVec2x3 A 1 * c 2 = c 1 * cramerVec2x3 A 2 := by
      simp only [cramerVec2x3_one, cramerVec2x3_two, det_eraseCol2x3_one, det_eraseCol2x3_two]
      linear_combination A 1 0 * h0 - A 0 0 * h1
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hA
    refine ⟨cramerVec2x3 A i₀, c i₀, hi₀, fun j ↦ ?_⟩
    fin_cases i₀ <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [mul_comm (cramerVec2x3 A 0) (c 0), mul_comm (cramerVec2x3 A 1) (c 1),
        mul_comm (cramerVec2x3 A 2) (c 2), mul_comm (cramerVec2x3 A 1) (c 0),
        mul_comm (c 1) (cramerVec2x3 A 0), mul_comm (cramerVec2x3 A 2) (c 0),
        mul_comm (c 2) (cramerVec2x3 A 0), mul_comm (cramerVec2x3 A 2) (c 1),
        mul_comm (c 2) (cramerVec2x3 A 1)]
  · ext r
    have hcram : ∑ j : Fin 3, cramerVec2x3 A j * A r j = 0 := by
      simpa using congrFun (sum_cramerVec2x3_smul_col A) r
    refine mul_left_cancel₀ hs ?_
    calc
      s * (∑ j : Fin 3, c j • (fun r ↦ A r j)) r = ∑ j : Fin 3, (s * c j) * A r j := by
        simp [Finset.mul_sum, mul_assoc]
      _ = t * ∑ j : Fin 3, cramerVec2x3 A j * A r j := by simp_rw [hst, mul_assoc, ← Finset.mul_sum]
      _ = s * 0 := by rw [hcram, mul_zero, mul_zero]

private lemma sign_uniform_cramerVec2x3_of_analogous {A B : Matrix (Fin 2) (Fin 3) ℤ}
    (h : AreAnalogous2x3 A B)
    (hs : (∀ j, 0 < cramerVec2x3 A j) ∨ (∀ j, cramerVec2x3 A j < 0)) :
    (∀ j, 0 < cramerVec2x3 B j) ∨ (∀ j, cramerVec2x3 B j < 0) := by
  obtain ⟨g, σ, hg, hB⟩ := h; obtain ⟨u, hu⟩ := AreAnalogous2x3.exists_unit_cramerVec2x3 hg hB
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases hs with hpos | hneg
  · exact Or.inl fun j ↦ by simpa [hu j] using hpos (σ j)
  · exact Or.inr fun j ↦ by simpa [hu j] using hneg (σ j)
  · exact Or.inr fun j ↦ by simpa [hu j] using hpos (σ j)
  · exact Or.inl fun j ↦ by simpa [hu j] using hneg (σ j)

/-- Support tuple of $S(m)$: `(m, m)`, `(-m, m - 1)`, and `(m - leastNonDivPrime m, -m)`. -/
def extremalSupp2D (m : ℕ) : Fin 3 → Fin 2 → ℤ :=
  ![![(m : ℤ), m], ![-(m : ℤ), (m : ℤ) - 1], ![(m : ℤ) - leastNonDivPrime m, -(m : ℤ)]]

theorem extremalSupp2D_def (m : ℕ) : extremalSupp2D m =
    ![![(m : ℤ), m], ![-(m : ℤ), (m : ℤ) - 1], ![(m : ℤ) - leastNonDivPrime m, -(m : ℤ)]] := rfl
@[simp, grind =] theorem extremalSupp2D_zero (m : ℕ) : extremalSupp2D m 0 = ![(m : ℤ), m] := rfl
@[simp, grind =] theorem extremalSupp2D_one (m : ℕ) :
    extremalSupp2D m 1 = ![-(m : ℤ), (m : ℤ) - 1] := rfl
@[simp, grind =] theorem extremalSupp2D_two (m : ℕ) :
    extremalSupp2D m 2 = ![(m : ℤ) - leastNonDivPrime m, -(m : ℤ)] := rfl

/-- Multiplicity tuple of $S(m)$: `q(m)(m - 1) + m`, `2m^2 - m q(m)`, and `2m^2 - m`. -/
def extremalMult2D (m : ℕ) : Fin 3 → ℕ :=
  ![leastNonDivPrime m * (m - 1) + m, 2 * m ^ 2 - m * leastNonDivPrime m, 2 * m ^ 2 - m]

theorem extremalMult2D_def (m : ℕ) : extremalMult2D m =
    ![leastNonDivPrime m * (m - 1) + m, 2 * m ^ 2 - m * leastNonDivPrime m, 2 * m ^ 2 - m] := rfl
@[simp, grind =] theorem extremalMult2D_zero (m : ℕ) :
    extremalMult2D m 0 = leastNonDivPrime m * (m - 1) + m := rfl
@[simp, grind =] theorem extremalMult2D_one (m : ℕ) :
    extremalMult2D m 1 = 2 * m ^ 2 - m * leastNonDivPrime m := rfl
@[simp, grind =] theorem extremalMult2D_two (m : ℕ) : extremalMult2D m 2 = 2 * m ^ 2 - m := rfl

/-- Total length $\sum_{i=0}^2 \mathrm{extremalMult2D}(m)_i$ of $S(m)$. -/
def extremalLen2D (m : ℕ) : ℕ := ∑ i : Fin 3, extremalMult2D m i

theorem extremalLen2D_def (m : ℕ) : extremalLen2D m = ∑ i : Fin 3, extremalMult2D m i := rfl

/-- Explicit extremal minimal zero-sum sequence $S(m)$ over $\llbracket -m, m \rrbracket^2$. -/
def extremalSeq2D (m : ℕ) : Fin (extremalLen2D m) → Fin 2 → ℤ :=
  seqOfMultiplicity (extremalSupp2D m) (extremalMult2D m)

theorem extremalSeq2D_def (m : ℕ) :
    extremalSeq2D m = seqOfMultiplicity (extremalSupp2D m) (extremalMult2D m) := rfl

private lemma leastNonDivPrime_lt_two_mul {m : ℕ} (hm : 2 ≤ m) : leastNonDivPrime m < 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp
  · exact (leastNonDivPrime_lt_self hm3).trans (by omega)

private lemma one_le_extremalMult2D {m : ℕ} (hm : 2 ≤ m) (i : Fin 3) : 1 ≤ extremalMult2D m i := by
  have hlt := leastNonDivPrime_lt_two_mul hm
  obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩; rw [hq] at hlt
  have hmul : m * q < 2 * m ^ 2 := by nlinarith
  have hm2 : m < 2 * m ^ 2 := by nlinarith
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, extremalMult2D_zero,
    extremalMult2D_one, extremalMult2D_two, hq] <;> omega

private lemma cramerVec2x3_extremalMatrix2x3_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin 3) :
    cramerVec2x3 (extremalMatrix2x3 m) i = (extremalMult2D m i : ℤ) := by
  obtain ⟨h0, h1, h2, _⟩ := cramerVec2x3_and_minorGcd2x3_extremalMatrix2x3 hm
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact h0
  · exact h1
  · exact h2

private lemma extremalMult2D_eq_natAbs_det {m : ℕ} (hm : 2 ≤ m) (i : Fin 3) :
    extremalMult2D m i = ((eraseCol2x3 (extremalMatrix2x3 m) i).det).natAbs := by
  rw [← natAbs_cramerVec2x3, cramerVec2x3_extremalMatrix2x3_eq hm i, Int.natAbs_natCast]

/-- For every `m ≥ 2`, `extremalLen2D m = 4 * m ^ 2 - leastNonDivPrime m`. -/
theorem extremalLen2D_eq {m : ℕ} (hm : 2 ≤ m) :
    extremalLen2D m = 4 * m ^ 2 - leastNonDivPrime m := by
  have hlt := leastNonDivPrime_lt_two_mul hm
  have hq4 := (leastNonDivPrime_lt_four_mul_sq hm).le
  rw [extremalLen2D_def, Fin.sum_univ_three, extremalMult2D_zero, extremalMult2D_one,
    extremalMult2D_two]
  obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩; rw [hq] at hlt hq4 ⊢
  zify [show 1 ≤ m by omega, show m * q ≤ 2 * m ^ 2 by nlinarith,
    show m ≤ 2 * m ^ 2 by nlinarith, hq4]; ring

/-- For every `m ≥ 2`, `Set.range (extremalSeq2D m) ⊆ Set.intSymmBox 2 m`. -/
theorem range_extremalSeq2D_subset_intSymmBox {m : ℕ} (hm : 2 ≤ m) :
    Set.range (extremalSeq2D m) ⊆ Set.intSymmBox 2 m := by
  rw [extremalSeq2D_def]; refine (range_seqOfMultiplicity_subset _ _).trans ?_
  have hlt := leastNonDivPrime_lt_two_mul hm
  obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩; rw [hq] at hlt
  rintro _ ⟨i, rfl⟩ r; fin_cases i <;> fin_cases r <;> simp [Set.mem_Icc, hq] <;> omega

/-- For every `m ≥ 2`, `(Set.range (extremalSeq2D m)).ncard = 3`. -/
theorem ncard_range_extremalSeq2D {m : ℕ} (hm : 2 ≤ m) :
    (Set.range (extremalSeq2D m)).ncard = 3 := by
  rw [extremalSeq2D_def]
  refine ncard_range_seqOfMultiplicity (fun i j hij ↦ ?_) (one_le_extremalMult2D hm)
  have h1 := congrFun hij 1
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      extremalSupp2D_zero, extremalSupp2D_one, extremalSupp2D_two, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1; omega)

/-- For every `m ≥ 2`, `extremalSeq2D m` is a minimal zero-sum sequence. -/
theorem isMinimalZeroSumSeq_extremalSeq2D {m : ℕ} (hm : 2 ≤ m) :
    IsMinimalZeroSumSeq (extremalSeq2D m) := by
  let r : Fin 3 → ℤ := cramerVec2x3 (extremalMatrix2x3 m)
  have hr_eq : ∀ i, r i = (extremalMult2D m i : ℤ) := cramerVec2x3_extremalMatrix2x3_eq hm
  have hr_pos : ∀ i, 0 < r i := fun i ↦ hr_eq i ▸ Nat.cast_pos.mpr (one_le_extremalMult2D hm i)
  have hr_ne : r ≠ 0 := fun h0 ↦ (hr_pos 0).ne' (congrFun h0 0)
  have hgcd : (Finset.univ : Finset (Fin 3)).gcd (fun i ↦ (r i).natAbs) = 1 := by
    simpa [r, ← minorGcd2x3_def] using (cramerVec2x3_and_minorGcd2x3_extremalMatrix2x3 hm).2.2.2
  have hcol : extremalSupp2D m = fun j k ↦ extremalMatrix2x3 m k j := by
    ext j k; fin_cases j <;> fin_cases k <;> simp
  have hmult_eq : extremalMult2D m = fun i ↦ (r i).natAbs :=
    funext fun i ↦ by rw [hr_eq i, Int.natAbs_natCast]
  have hmin := isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_ratKernel (v := extremalSupp2D m)
    hr_pos hgcd (fun c ↦ hcol ▸ sum_smul_col_eq_zero_iff_cramerVec2x3 hr_ne c)
  change IsMinimalZeroSumSeq (seqOfMultiplicity (extremalSupp2D m) (extremalMult2D m))
  rwa [hmult_eq]

private lemma four_mul_sq_sub_leastNonDivPrime_le_supportDavenportConst {m : ℕ} (hm : 2 ≤ m) :
    4 * m ^ 2 - leastNonDivPrime m ≤ supportDavenportConst 3 (Set.intSymmBox 2 m) := by
  have hlt := leastNonDivPrime_lt_four_mul_sq hm
  have hle := (isMinimalZeroSumSeq_extremalSeq2D hm).le_supportDavenportConst
    (by rw [extremalLen2D_eq hm]; omega) (range_extremalSeq2D_subset_intSymmBox hm)
    (ncard_range_extremalSeq2D hm) (Set.finite_intSymmBox 2 m)
  rwa [extremalLen2D_eq hm] at hle

/-! ### Cramer-Kernel Primitivity and Sign-Pattern Analogy Reductions -/

private lemma injective_of_ncard_range_eq_three {α : Type*} {s : Fin 3 → α}
    (hcard : (Set.range s).ncard = 3) : Function.Injective s := by
  classical
  cases nonempty_fintype (Set.range s)
  let f : Fin 3 → Set.range s := fun i ↦ ⟨s i, ⟨i, rfl⟩⟩
  have hfin_card : Fintype.card (Set.range s) = Fintype.card (Fin 3) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard, Fintype.card_fin]
  have hf_inj := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨fun ⟨_, ⟨i, rfl⟩⟩ ↦ ⟨i, rfl⟩, hfin_card.symm⟩).1
  exact fun _ _ hij ↦ hf_inj (Subtype.ext hij)

private lemma det_eraseCol2x3_ne_zero_of_gt_oneDim {m ℓ : ℕ} (hm : 2 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} (hsub : Set.range S ⊆ Set.intSymmBox 2 m)
    (hℓ_gt : 2 * m - 1 < ℓ) (hmin : IsMinimalZeroSumSeq S)
    {s : Fin 3 → Fin 2 → ℤ} (hs : Set.range s = Set.range S)
    {μ : Fin 3 → ℕ} (hμ_pos : ∀ j, 1 ≤ μ j)
    (hzsum : ∑ j : Fin 3, μ j • s j = 0) (i : Fin 3) :
    (eraseCol2x3 (Matrix.of fun r j ↦ s j r) i).det ≠ 0 := fun hdet0 ↦ by
  let j₁ := i.succAbove 0; let j₂ := i.succAbove 1; let n : Fin 2 → ℤ := ![-s j₂ 1, s j₂ 0]
  have hs_ne0 : s j₂ ≠ 0 := fun hj0 ↦ by
    rcases (hs ▸ ⟨j₂, hj0⟩ : (0 : Fin 2 → ℤ) ∈ Set.range S) with ⟨k, hk0⟩
    exact hmin.ne_zero (by omega) k hk0
  have hn_ne : n ≠ 0 := fun hn0 ↦ hs_ne0 <| by
    have h0 := congrFun hn0 0; have h1 := congrFun hn0 1
    simp only [n, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext r; simp only [Pi.zero_apply]; fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      omega
  have horth_j₂ : ∑ r : Fin 2, n r * s j₂ r = 0 := by simp [n, Fin.sum_univ_two]; ring
  have horth_j₁ : ∑ r : Fin 2, n r * s j₁ r = 0 := by
    have hd : s j₁ 0 * s j₂ 1 - s j₂ 0 * s j₁ 1 = 0 := by
      simpa [eraseCol2x3_def, Matrix.det_fin_two, j₁, j₂] using hdet0
    simp only [n, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -hd
  have hsum0 := congrFun hzsum 0; have hsum1 := congrFun hzsum 1
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, nsmul_eq_mul]
    at hsum0 hsum1
  have hdot_all : ∑ j : Fin 3, (μ j : ℤ) * (∑ r : Fin 2, n r * s j r) = 0 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; linear_combination n 0 * hsum0 + n 1 * hsum1
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_two
    (fun k ↦ (μ (i.succAbove k) : ℤ) * ∑ r : Fin 2, n r * s (i.succAbove k) r)] at hdot_all
  change (μ i : ℤ) * (∑ r : Fin 2, n r * s i r) + ((μ j₁ : ℤ) * (∑ r : Fin 2, n r * s j₁ r) +
    (μ j₂ : ℤ) * (∑ r : Fin 2, n r * s j₂ r)) = 0 at hdot_all
  rw [horth_j₁, horth_j₂, mul_zero, mul_zero, add_zero, add_zero] at hdot_all
  have horth_i : ∑ r : Fin 2, n r * s i r = 0 :=
    (mul_eq_zero.mp hdot_all).resolve_left (Nat.cast_ne_zero.mpr (by have := hμ_pos i; omega))
  have horth_s (j : Fin 3) : ∑ r : Fin 2, n r * s j r = 0 := by
    by_cases hji : j = i
    · exact hji ▸ horth_i
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; fin_cases k
      · exact horth_j₁
      · exact horth_j₂
  have horth_S (k : Fin ℓ) : ∑ r : Fin 2, n r * S k r = 0 := by
    rcases (hs.symm ▸ ⟨k, rfl⟩ : S k ∈ Set.range s) with ⟨j, hjk⟩; exact hjk ▸ horth_s j
  have h1D := le_subsetDavenportConst_of_orthogonal_intSymmBox (by omega) hsub hmin hn_ne horth_S
  rw [subsetDavenportConst_intSymmBox_one hm] at h1D; omega

private lemma cramer_prim_of_support_three {m ℓ : ℕ} (hm : 2 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} (hsub : Set.range S ⊆ Set.intSymmBox 2 m)
    (hcard : (Set.range S).ncard = 3) (hlen_lb : 4 * m ^ 2 - leastNonDivPrime m ≤ ℓ)
    (hmin : IsMinimalZeroSumSeq S) {s : Fin 3 → Fin 2 → ℤ} (hs : Set.range s = Set.range S) :
    let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun r j ↦ s j r
    A ∈ primMinorMatrices2x3 m ∧ ℓ = minorAbsSum2x3 A ∧
      ((∀ j, 0 < cramerVec2x3 A j) ∨ (∀ j, cramerVec2x3 A j < 0)) ∧
      ∃ (e : Fin ℓ ≃ Fin (∑ j : Fin 3, ((eraseCol2x3 A j).det).natAbs)),
        ∀ k, S k = seqOfMultiplicity s (fun j ↦ ((eraseCol2x3 A j).det).natAbs) (e k) := by
  intro A
  obtain ⟨μ, e, hμ_pos, hS_eq⟩ := exists_equiv_seqOfMultiplicity_of_range_eq
    (injective_of_ncard_range_eq_three (hs.symm ▸ hcard)) hs.symm
  have hℓ_eq_sum : ℓ = ∑ j : Fin 3, μ j := by simpa using Fintype.card_congr e
  have hlt2m := leastNonDivPrime_lt_two_mul hm
  have hℓ_gt : 2 * m - 1 < ℓ := by
    obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩
    rw [hq] at hlt2m hlen_lb; have : 4 * m ≤ 4 * m ^ 2 := by nlinarith
    omega
  have hmin_seq : IsMinimalZeroSumSeq (seqOfMultiplicity s μ) := by
    rw [show seqOfMultiplicity s μ = S ∘ e.symm from
      funext fun r ↦ by simpa using (hS_eq (e.symm r)).symm]
    exact (isMinimalZeroSumSeq_comp_equiv' e.symm).mpr hmin
  have hbnd : ∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ) := fun r j ↦ hsub (hs ▸ ⟨j, rfl⟩) r
  have hdet_ne : ∀ i : Fin 3, (eraseCol2x3 A i).det ≠ 0 :=
    det_eraseCol2x3_ne_zero_of_gt_oneDim hm hsub hℓ_gt hmin hs hμ_pos
      (isZeroSumSeq_seqOfMultiplicity_iff.mp hmin_seq.isZeroSumSeq)
  have hcram_ne : cramerVec2x3 A ≠ 0 := fun h0 ↦ hdet_ne 0 (by simpa using congrFun h0 0)
  obtain ⟨hg_pos, hsign, _, hμ_div, hmul_len⟩ :=
    eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel hcram_ne
      (fun c ↦ sum_smul_col_eq_zero_iff_cramerVec2x3 hcram_ne c) hμ_pos hmin_seq
  have hg_eq : (Finset.univ : Finset (Fin 3)).gcd (fun j ↦ (cramerVec2x3 A j).natAbs) =
      minorGcd2x3 A := by simp [minorGcd2x3_def]
  have hsum_eq : ∑ j : Fin 3, (cramerVec2x3 A j).natAbs = minorAbsSum2x3 A := by
    simp [minorAbsSum2x3_def]
  rw [hg_eq] at hg_pos hμ_div hmul_len; rw [hsum_eq, ← hℓ_eq_sum] at hmul_len
  have hdet_le (i : Fin 3) : ((eraseCol2x3 A i).det).natAbs ≤ 2 * m ^ 2 := by
    have habs (r : Fin 2) (j : Fin 3) : |A r j| ≤ (m : ℤ) := abs_le.mpr (hbnd r j)
    have hprod (r₁ : Fin 2) (c₁ : Fin 3) (r₂ : Fin 2) (c₂ : Fin 3) :
        |A r₁ c₁ * A r₂ c₂ - A r₁ c₂ * A r₂ c₁| ≤ 2 * (m : ℤ) ^ 2 := by
      have hp1 : |A r₁ c₁ * A r₂ c₂| ≤ (m : ℤ) ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (habs r₁ c₁) (habs r₂ c₂) (abs_nonneg _) (Nat.cast_nonneg m)
      have hp2 : |A r₁ c₂ * A r₂ c₁| ≤ (m : ℤ) ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (habs r₁ c₂) (habs r₂ c₁) (abs_nonneg _) (Nat.cast_nonneg m)
      linarith [abs_sub (A r₁ c₁ * A r₂ c₂) (A r₁ c₂ * A r₂ c₁)]
    refine Nat.cast_le (α := ℤ).mp ?_; rw [Int.natCast_natAbs]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [det_eraseCol2x3_zero, det_eraseCol2x3_one, det_eraseCol2x3_two] <;>
      exact_mod_cast hprod _ _ _ _
  have hsum_le_6 : minorAbsSum2x3 A ≤ 6 * m ^ 2 := by
    rw [minorAbsSum2x3_def, Fin.sum_univ_three]
    have := hdet_le 0; have := hdet_le 1; have := hdet_le 2; omega
  have hgcd_one : minorGcd2x3 A = 1 := by
    have hle6 := (Nat.mul_le_mul_left _ hlen_lb).trans (hmul_len.trans_le hsum_le_6)
    have htwo_gt : 6 * m ^ 2 < 2 * (4 * m ^ 2 - leastNonDivPrime m) := by
      rcases eq_or_lt_of_le hm with rfl | hm3
      · simp
      · have hq_lt := leastNonDivPrime_lt_self hm3
        obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩
        rw [hq] at hq_lt ⊢; zify [show q ≤ 4 * m ^ 2 by nlinarith]; nlinarith
    obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩
    rw [hq] at hle6 htwo_gt; nlinarith
  have hμ_eq : μ = fun j ↦ ((eraseCol2x3 A j).det).natAbs :=
    funext fun j ↦ by simpa [hgcd_one] using hμ_div j
  refine ⟨⟨hbnd, hdet_ne, hgcd_one⟩, by simpa [hgcd_one] using hmul_len, hsign, ?_⟩
  subst hμ_eq; exact ⟨e, hS_eq⟩

private lemma opp_sign_of_det_gt_sq {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : A ∈ primMinorMatrices2x3 m) (hx₁ : 0 ≤ A 0 0) (hx₂ : 0 ≤ A 1 0)
    (hdet : m ^ 2 < ((eraseCol2x3 A 2).det).natAbs) :
    (A 0 1 < 0 ∧ 0 < A 1 1) ∨ (0 < A 0 1 ∧ A 1 1 < 0) := by
  have hgt_int : (m : ℤ) ^ 2 < |A 0 0 * A 1 1 - A 0 1 * A 1 0| := by
    simpa [Int.natCast_natAbs, det_eraseCol2x3_two] using Nat.cast_lt (α := ℤ).mpr hdet
  have hx₁M := (hA.1 0 0).2; have hx₂M := (hA.1 1 0).2
  have hy₁lo := (hA.1 0 1).1; have hy₁hi := (hA.1 0 1).2
  have hy₂lo := (hA.1 1 1).1; have hy₂hi := (hA.1 1 1).2
  by_contra! hnot
  rcases le_or_gt (A 0 1) 0 with hy₁_le | hy₁_gt
  · rcases le_or_gt (A 1 1) 0 with hy₂_le | hy₂_gt
    · linarith [(abs_le.mpr ⟨by nlinarith, by nlinarith⟩ :
        |A 0 0 * A 1 1 - A 0 1 * A 1 0| ≤ (m : ℤ) ^ 2)]
    · have hy₁_zero := le_antisymm hy₁_le (not_lt.mp fun hlt ↦ (hnot.1 hlt).not_gt hy₂_gt)
      rw [hy₁_zero, zero_mul, sub_zero, abs_of_nonneg (mul_nonneg hx₁ hy₂_gt.le)] at hgt_int
      nlinarith
  · have hy₂_ge := hnot.2 hy₁_gt
    linarith [(abs_le.mpr ⟨by nlinarith, by nlinarith⟩ :
      |A 0 0 * A 1 1 - A 0 1 * A 1 0| ≤ (m : ℤ) ^ 2)]

private lemma exists_analogous_signPattern_of_prim {m : ℕ}
    {A : Matrix (Fin 2) (Fin 3) ℤ} (hA : A ∈ primMinorMatrices2x3 m)
    (hgt : 3 * m ^ 2 < minorAbsSum2x3 A)
    (hsign_cram : (∀ j, 0 < cramerVec2x3 A j) ∨ (∀ j, cramerVec2x3 A j < 0)) :
    ∃ B ∈ signPatternPrimMatrices2x3 m,
      AreAnalogous2x3 A B ∧ minorAbsSum2x3 B = minorAbsSum2x3 A ∧ 0 < (eraseCol2x3 B 0).det := by
  have hex_i₀ : ∃ i₀ : Fin 3, m ^ 2 < ((eraseCol2x3 A i₀).det).natAbs := by
    by_contra! hall; rw [minorAbsSum2x3_def, Fin.sum_univ_three] at hgt
    have := hall 0; have := hall 1; have := hall 2; omega
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
  let A₁ : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun r j ↦ A r (σ₁ j)
  let ε₂ : Fin 2 → Units ℤ := fun r ↦ if 0 ≤ A₁ r 0 then 1 else -1
  let g₂ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := signedPerm2D 1 ε₂
  have hg₂ : IsSquareSymmetry g₂ := (isSquareSymmetry_iff g₂).mpr ⟨1, ε₂, fun _ _ ↦ rfl⟩
  let A₂ : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun r j ↦ g₂ (fun i ↦ A₁ i j) r
  have hana₂ : AreAnalogous2x3 A A₂ := ⟨g₂, σ₁, hg₂, fun _ _ ↦ rfl⟩
  have hA₂_col0 : 0 ≤ A₂ 0 0 ∧ 0 ≤ A₂ 1 0 := by
    refine ⟨?_, ?_⟩ <;>
    · dsimp only [A₂, Matrix.of_apply, g₂, ε₂]; rw [signedPerm2D_apply, Equiv.Perm.one_apply]
      split_ifs with h <;> simp <;> omega
  have hA₂_det2 : m ^ 2 < ((eraseCol2x3 A₂ 2).det).natAbs := by
    obtain ⟨u, hu⟩ := AreAnalogous2x3.exists_unit_cramerVec2x3 hg₂
      (A := A) (B := A₂) (σ := σ₁) (fun _ _ ↦ rfl)
    rwa [← natAbs_cramerVec2x3, hu 2, Int.natAbs_mul, Int.natAbs_of_isUnit u.isUnit, one_mul,
      natAbs_cramerVec2x3, Equiv.swap_apply_right]
  have hA₂_opp := opp_sign_of_det_gt_sq ((hana₂.mem_primMinorMatrices2x3_iff).mp hA)
    hA₂_col0.1 hA₂_col0.2 hA₂_det2
  have hex_A₃ : ∃ A₃ : Matrix (Fin 2) (Fin 3) ℤ,
      AreAnalogous2x3 A A₃ ∧ 0 ≤ A₃ 0 0 ∧ 0 ≤ A₃ 1 0 ∧ A₃ 0 1 < 0 ∧ 0 < A₃ 1 1 := by
    rcases hA₂_opp with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
    · exact ⟨A₂, hana₂, hA₂_col0.1, hA₂_col0.2, hy₁, hy₂⟩
    · exact ⟨Matrix.of fun r j ↦ squareSwapXY (fun i ↦ A₂ i j) r,
        hana₂.trans ⟨squareSwapXY, 1, isSquareSymmetry_squareSwapXY, fun _ _ ↦ rfl⟩,
        hA₂_col0.2, hA₂_col0.1, hy₂, hy₁⟩
  obtain ⟨A₃, hana₃, hx₁0, hx₂0, hy₁_neg, hy₂_pos⟩ := hex_A₃
  have hA₃_cram := sign_uniform_cramerVec2x3_of_analogous hana₃ hsign_cram
  have hz₂_neg : A₃ 1 2 < 0 := by
    have hrow1 := congrFun (sum_cramerVec2x3_smul_col A₃) 1
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hrow1
    rcases hA₃_cram with hpos | hneg
    · have := hpos 0; have := hpos 1; have := hpos 2; nlinarith
    · have := hneg 0; have := hneg 1; have := hneg 2; nlinarith
  have hex_B : ∃ B : Matrix (Fin 2) (Fin 3) ℤ,
      AreAnalogous2x3 A B ∧ B ∈ signPatternPrimMatrices2x3 m := by
    rcases le_or_gt 0 (A₃ 0 2) with hz₁_nn | hz₁_neg
    · have hA₃_p := (hana₃.mem_primMinorMatrices2x3_iff).mp hA
      exact ⟨A₃, hana₃, hA₃_p, ⟨hA₃_p.1, hx₁0, hy₁_neg.le, hz₁_nn, hx₂0, hy₂_pos.le, hz₂_neg.le⟩⟩
    · let B : Matrix (Fin 2) (Fin 3) ℤ :=
        Matrix.of fun r j ↦ squareReflectX (fun i ↦ A₃ i (Equiv.swap 0 1 j)) r
      have hanaB := hana₃.trans ⟨squareReflectX, Equiv.swap 0 1, isSquareSymmetry_squareReflectX,
        fun _ _ ↦ rfl⟩
      have hB_p := (hanaB.mem_primMinorMatrices2x3_iff).mp hA
      refine ⟨B, hanaB, hB_p, ⟨hB_p.1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals dsimp only [B, Matrix.of_apply]; simp only [squareReflectX_apply_zero,
        squareReflectX_apply_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
          (show (2 : Fin 3) ≠ 1 by decide)]; omega
  obtain ⟨B, hanaB, hB_mem⟩ := hex_B
  have hB_cram := sign_uniform_cramerVec2x3_of_analogous hanaB hsign_cram
  have hd2_pos : 0 < cramerVec2x3 B 2 := by
    obtain ⟨_, b00, b01, _, b10, b11, _⟩ := hB_mem.2
    exact lt_of_le_of_ne (by rw [cramerVec2x3_two, det_eraseCol2x3_two]; nlinarith)
      (hB_mem.1.2.1 2).symm
  have hd0_pos : 0 < (eraseCol2x3 B 0).det := by
    rcases hB_cram with hpos | hneg
    · exact hpos 0
    · exact absurd hd2_pos (not_lt.mpr (hneg 2).le)
  exact ⟨B, hB_mem, hanaB, hanaB.minorAbsSum2x3_eq.symm, hd0_pos⟩

/-- For `m ≥ 3`, the column matrix of any extremal support-`3` minimal zero-sum sequence in
`Set.intSymmBox 2 m` belongs to `primMinorMatrices2x3 m` and has `minorAbsSum2x3` equal to
`supportDavenportConst 3 (Set.intSymmBox 2 m)`. -/
theorem supportMatrix_mem_primMinorMatrices2x3_and_eq_minorAbsSum2x3 {m ℓ : ℕ} (hm : 3 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} (hsub : Set.range S ⊆ Set.intSymmBox 2 m)
    (hcard : (Set.range S).ncard = 3)
    (hlen : ℓ = supportDavenportConst 3 (Set.intSymmBox 2 m))
    (hmin : IsMinimalZeroSumSeq S) {s : Fin 3 → Fin 2 → ℤ} (hs : Set.range s = Set.range S) :
    (Matrix.of fun r j ↦ s j r) ∈ primMinorMatrices2x3 m ∧
      supportDavenportConst 3 (Set.intSymmBox 2 m) =
        minorAbsSum2x3 (Matrix.of fun r j ↦ s j r) := by
  have hlb := hlen ▸ four_mul_sq_sub_leastNonDivPrime_le_supportDavenportConst (by omega)
  obtain ⟨hprim, hℓ_eq, _, _⟩ := cramer_prim_of_support_three (by omega) hsub hcard hlb hmin hs
  exact ⟨hprim, hlen ▸ hℓ_eq⟩

/-- For `m ≥ 3`, the column matrix of any extremal support-`3` minimal zero-sum sequence in
`Set.intSymmBox 2 m` is analogous to a matrix `B ∈ signPatternPrimMatrices2x3 m` with
`0 < (eraseCol2x3 B 0).det` and `supportDavenportConst 3 (Set.intSymmBox 2 m)` equal to
`minorAbsSum2x3 B`. -/
theorem exists_analogous_mem_signPatternPrimMatrices2x3_of_maximal {m ℓ : ℕ} (hm : 3 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} (hsub : Set.range S ⊆ Set.intSymmBox 2 m)
    (hcard : (Set.range S).ncard = 3)
    (hlen : ℓ = supportDavenportConst 3 (Set.intSymmBox 2 m))
    (hmin : IsMinimalZeroSumSeq S) {s : Fin 3 → Fin 2 → ℤ} (hs : Set.range s = Set.range S) :
    ∃ B ∈ signPatternPrimMatrices2x3 m,
      AreAnalogous2x3 (Matrix.of fun r j ↦ s j r) B ∧ 0 < (eraseCol2x3 B 0).det ∧
        supportDavenportConst 3 (Set.intSymmBox 2 m) = minorAbsSum2x3 B := by
  have hlb := hlen ▸ four_mul_sq_sub_leastNonDivPrime_le_supportDavenportConst (by omega)
  obtain ⟨hprim, hℓ_eq, hsign, _⟩ := cramer_prim_of_support_three (by omega) hsub hcard hlb hmin hs
  have hgt3 : 3 * m ^ 2 < minorAbsSum2x3 (Matrix.of fun r j ↦ s j r) := by
    have hq_lt := leastNonDivPrime_lt_self hm
    obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩
    rw [hq] at hq_lt hlb
    have h4 : m ≤ 4 * m ^ 2 := by nlinarith
    have h3 : 3 * m ^ 2 + m < 4 * m ^ 2 := by nlinarith
    omega
  obtain ⟨B, hB_mem, hana, hsum_eq, hd0_pos⟩ :=
    exists_analogous_signPattern_of_prim hprim hgt3 hsign
  exact ⟨B, hB_mem, hana, hd0_pos, by rw [← hlen, hℓ_eq, hsum_eq]⟩

/-! ### Exact Evaluation of $\mathsf{D}^{(3)}(\llbracket -m, m \rrbracket^2)$ and Inverse Theorem -/

private lemma m_eq_two_signPatternPrim_pos_det_classify
    {B : Matrix (Fin 2) (Fin 3) ℤ} (hB : B ∈ signPatternPrimMatrices2x3 2)
    (hdet : 0 < (eraseCol2x3 B 0).det) (hge : 13 ≤ minorAbsSum2x3 B) :
    minorAbsSum2x3 B = 13 ∧ AreAnalogous2x3 B (extremalMatrix2x3 2) := by
  have hsign : B ∈ signPatternMatrices2x3 2 := hB.2
  obtain ⟨⟨hbnd, _, hgcd⟩, ⟨_, h00, h01, h02, h10, h11, h12⟩⟩ := hB
  set u := -B 0 1; set v := -B 1 2
  have hu2 : u ≤ 2 := by have := (hbnd 0 1).1; omega
  have hv2 : v ≤ 2 := by have := (hbnd 1 2).1; omega
  have hz2 : B 0 2 ≤ 2 := (hbnd 0 2).2; have hy2 : B 1 1 ≤ 2 := (hbnd 1 1).2
  have hx1_2 : B 0 0 ≤ 2 := (hbnd 0 0).2; have hx2_2 : B 1 0 ≤ 2 := (hbnd 1 0).2
  have hdet_uv : B 0 2 * B 1 1 < u * v := by rw [det_eraseCol2x3_zero] at hdet; nlinarith
  have huv_eq_two : u = 2 ∧ v = 2 := by
    by_contra hnot; have huv_sum : u + v ≤ 3 := by omega
    have huv_prod : u * v ≤ 2 := by
      rcases le_or_gt u 1 with hu1 | hu_gt1
      · nlinarith
      · have : v ≤ 1 := by omega
        nlinarith
    have hcoe := coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3 hsign
    rw [show B 1 2 * B 0 1 - B 0 2 * B 1 1 = u * v - B 0 2 * B 1 1 by ring,
      abs_of_pos (by linarith)] at hcoe
    have hlin1 : (B 1 1 - B 1 2) * B 0 0 ≤ (B 1 1 + v) * 2 := by nlinarith
    have hlin2 : (B 0 2 - B 0 1) * B 1 0 ≤ (B 0 2 + u) * 2 := by nlinarith
    have hid : 16 - ((B 1 1 + v) * 2 + (B 0 2 + u) * 2 + (u * v - B 0 2 * B 1 1)) =
        (2 - B 0 2) * (2 - B 1 1) + 2 * (4 - (u + v)) + (4 - u * v) := by ring
    have hle12 : (minorAbsSum2x3 B : ℤ) ≤ 12 := by nlinarith
    omega
  have hy1_eq : B 0 1 = -2 := by linarith [huv_eq_two.1]
  have hz2_eq : B 1 2 = -2 := by linarith [huv_eq_two.2]
  have hfin81 : ∀ x₁ x₂ z₁ y₂ : Fin 3, z₁.1 * y₂.1 < 4 →
      Nat.gcd (4 - z₁.1 * y₂.1)
        (Nat.gcd (2 * x₁.1 + z₁.1 * x₂.1) (x₁.1 * y₂.1 + 2 * x₂.1)) = 1 →
      13 ≤ (4 - z₁.1 * y₂.1) + (2 * x₁.1 + z₁.1 * x₂.1) + (x₁.1 * y₂.1 + 2 * x₂.1) →
      (x₁.1 = 1 ∧ x₂.1 = 2 ∧ z₁.1 = 2 ∧ y₂.1 = 1) ∨
        (x₁.1 = 2 ∧ x₂.1 = 1 ∧ z₁.1 = 1 ∧ y₂.1 = 2) := by decide
  let x₁n : Fin 3 := ⟨(B 0 0).toNat, by omega⟩; let x₂n : Fin 3 := ⟨(B 1 0).toNat, by omega⟩
  let z₁n : Fin 3 := ⟨(B 0 2).toNat, by omega⟩; let y₂n : Fin 3 := ⟨(B 1 1).toNat, by omega⟩
  have hx₁c : (x₁n.1 : ℤ) = B 0 0 := Int.toNat_of_nonneg h00
  have hx₂c : (x₂n.1 : ℤ) = B 1 0 := Int.toNat_of_nonneg h10
  have hz₁c : (z₁n.1 : ℤ) = B 0 2 := Int.toNat_of_nonneg h02
  have hy₂c : (y₂n.1 : ℤ) = B 1 1 := Int.toNat_of_nonneg h11
  have hlt4 : z₁n.1 * y₂n.1 < 4 := by
    exact_mod_cast (by nlinarith [huv_eq_two.1, huv_eq_two.2] : (z₁n.1 : ℤ) * (y₂n.1 : ℤ) < 4)
  have hd0_nat : ((eraseCol2x3 B 0).det).natAbs = 4 - z₁n.1 * y₂n.1 := by
    rw [det_eraseCol2x3_zero, hy1_eq, hz2_eq, ← hz₁c, ← hy₂c,
      show (-2 : ℤ) * -2 - z₁n.1 * y₂n.1 = ((4 - z₁n.1 * y₂n.1 : ℕ) : ℤ) by
        rw [Nat.cast_sub hlt4.le]; push_cast; ring, Int.natAbs_natCast]
  have hd1_nat : ((eraseCol2x3 B 1).det).natAbs = 2 * x₁n.1 + z₁n.1 * x₂n.1 := by
    rw [det_eraseCol2x3_one, hz2_eq, ← hx₁c, ← hx₂c, ← hz₁c,
      show (x₁n.1 : ℤ) * -2 - z₁n.1 * x₂n.1 = -((2 * x₁n.1 + z₁n.1 * x₂n.1 : ℕ) : ℤ) by
        push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
  have hd2_nat : ((eraseCol2x3 B 2).det).natAbs = x₁n.1 * y₂n.1 + 2 * x₂n.1 := by
    rw [det_eraseCol2x3_two, hy1_eq, ← hx₁c, ← hx₂c, ← hy₂c,
      show (x₁n.1 : ℤ) * y₂n.1 - -2 * x₂n.1 = ((x₁n.1 * y₂n.1 + 2 * x₂n.1 : ℕ) : ℤ) by
        push_cast; ring, Int.natAbs_natCast]
  have hsum_nat : minorAbsSum2x3 B =
      (4 - z₁n.1 * y₂n.1) + (2 * x₁n.1 + z₁n.1 * x₂n.1) + (x₁n.1 * y₂n.1 + 2 * x₂n.1) := by
    rw [minorAbsSum2x3_def, Fin.sum_univ_three, hd0_nat, hd1_nat, hd2_nat]
  have hgcd_nat : Nat.gcd (4 - z₁n.1 * y₂n.1)
      (Nat.gcd (2 * x₁n.1 + z₁n.1 * x₂n.1) (x₁n.1 * y₂n.1 + 2 * x₂n.1)) = 1 := by
    apply Nat.dvd_one.mp
    suffices Nat.gcd (4 - z₁n.1 * y₂n.1)
        (Nat.gcd (2 * x₁n.1 + z₁n.1 * x₂n.1) (x₁n.1 * y₂n.1 + 2 * x₂n.1)) ∣ minorGcd2x3 B by
      rwa [hgcd] at this
    rw [minorGcd2x3_def]; refine Finset.dvd_gcd fun i _ ↦ ?_
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hd0_nat]; exact Nat.gcd_dvd_left _ _
    · rw [hd1_nat]; exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · rw [hd2_nat]; exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  let rot : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := signedPerm2D (Equiv.swap 0 1) ![-1, 1]
  have hrot : IsSquareSymmetry rot :=
    (isSquareSymmetry_iff rot).mpr ⟨Equiv.swap 0 1, ![-1, 1], fun _ _ ↦ rfl⟩
  let cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let B₀ : Matrix (Fin 2) (Fin 3) ℤ :=
    Matrix.of fun r j ↦ (![![1, 2], ![-2, 1], ![2, -2]] : Fin 3 → Fin 2 → ℤ) j r
  have hB₀E : AreAnalogous2x3 B₀ (extremalMatrix2x3 2) := ⟨rot, cyc, hrot, fun r j ↦ by
    fin_cases r <;> fin_cases j <;> simp [rot, cyc, B₀, Equiv.swap_apply_def]⟩
  rcases hfin81 x₁n x₂n z₁n y₂n hlt4 hgcd_nat (hsum_nat ▸ hge) with
    ⟨hx₁e, hx₂e, hz₁e, hy₂e⟩ | ⟨hx₁e, hx₂e, hz₁e, hy₂e⟩
  · have hx₁v : B 0 0 = 1 := by rw [← hx₁c, hx₁e]; rfl
    have hx₂v : B 1 0 = 2 := by rw [← hx₂c, hx₂e]; rfl
    have hz₁v : B 0 2 = 2 := by rw [← hz₁c, hz₁e]; rfl
    have hy₂v : B 1 1 = 1 := by rw [← hy₂c, hy₂e]; rfl
    exact ⟨by rw [hsum_nat, hx₁e, hx₂e, hz₁e, hy₂e],
      (show B = B₀ by ext r j; fin_cases r <;> fin_cases j <;>
        simp [B₀, hx₁v, hx₂v, hy1_eq, hz2_eq, hz₁v, hy₂v]) ▸ hB₀E⟩
  · have hx₁v : B 0 0 = 2 := by rw [← hx₁c, hx₁e]; rfl
    have hx₂v : B 1 0 = 1 := by rw [← hx₂c, hx₂e]; rfl
    have hz₁v : B 0 2 = 1 := by rw [← hz₁c, hz₁e]; rfl
    have hy₂v : B 1 1 = 2 := by rw [← hy₂c, hy₂e]; rfl
    have hBB₀ : AreAnalogous2x3 B B₀ :=
      ⟨squareSwapXY, Equiv.swap 1 2, isSquareSymmetry_squareSwapXY, fun r j ↦ by
        fin_cases r <;> fin_cases j <;>
          simp [B₀, Equiv.swap_apply_def, hx₁v, hx₂v, hy1_eq, hz2_eq, hz₁v, hy₂v]⟩
    exact ⟨by rw [hsum_nat, hx₁e, hx₂e, hz₁e, hy₂e], hBB₀.trans hB₀E⟩

private lemma seqEquivUpToSquareSymm_of_perm_mult {ℓ : ℕ}
    {S : Fin ℓ → Fin 2 → ℤ} {s₁ s₂ : Fin 3 → Fin 2 → ℤ} {μ₁ μ₂ : Fin 3 → ℕ}
    (e : Fin ℓ ≃ Fin (∑ i, μ₁ i)) (hS : ∀ k, S k = seqOfMultiplicity s₁ μ₁ (e k))
    {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)} (hg : IsSquareSymmetry g)
    (σ : Equiv.Perm (Fin 3)) (hs : ∀ j, s₂ j = g (s₁ (σ j))) (hμ : ∀ j, μ₂ j = μ₁ (σ j)) :
    SeqEquivUpToSquareSymm S (seqOfMultiplicity s₂ μ₂) := by
  let eSigma : ((i : Fin 3) × Fin (μ₁ i)) ≃ ((j : Fin 3) × Fin (μ₂ j)) :=
    Equiv.sigmaCongr σ.symm fun i ↦ finCongr (by rw [hμ, σ.apply_symm_apply])
  let eFin : Fin (∑ i, μ₁ i) ≃ Fin (∑ j, μ₂ j) :=
    (finSigmaFinEquiv.symm.trans eSigma).trans finSigmaFinEquiv
  refine seqEquivUpToSquareSymm_iff_equiv.mpr ⟨g, e.trans eFin, hg, fun k ↦ ?_⟩
  obtain ⟨⟨i, r⟩, hp⟩ := finSigmaFinEquiv.surjective (e k)
  have hSk : S k = s₁ i := by rw [hS k, ← hp, seqOfMultiplicity_finSigmaFinEquiv]
  have heFin : eFin (e k) = finSigmaFinEquiv (eSigma ⟨i, r⟩) := by
    dsimp only [eFin]; rw [← hp]; exact congrArg finSigmaFinEquiv
      (congrArg eSigma (finSigmaFinEquiv.symm_apply_apply ⟨i, r⟩))
  rw [Equiv.trans_apply, heFin, seqOfMultiplicity_finSigmaFinEquiv, hSk]
  change s₂ (σ.symm i) = g (s₁ i); rw [hs (σ.symm i), σ.apply_symm_apply]

private lemma seqEquivUpToSquareSymm_of_analogous_cramer {m ℓ : ℕ} (hm : 2 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} {s : Fin 3 → Fin 2 → ℤ}
    (e : Fin ℓ ≃ Fin (∑ j : Fin 3, ((eraseCol2x3 (Matrix.of fun r j ↦ s j r) j).det).natAbs))
    (hS : ∀ k, S k = seqOfMultiplicity s
      (fun j ↦ ((eraseCol2x3 (Matrix.of fun r j ↦ s j r) j).det).natAbs) (e k))
    (hana : AreAnalogous2x3 (Matrix.of fun r j ↦ s j r) (extremalMatrix2x3 m)) :
    SeqEquivUpToSquareSymm S (extremalSeq2D m) := by
  obtain ⟨g, σ, hg, hcol⟩ := hana
  obtain ⟨u, hu⟩ := AreAnalogous2x3.exists_unit_cramerVec2x3 hg hcol
  refine seqEquivUpToSquareSymm_of_perm_mult e hS hg σ (fun j ↦ ?_) (fun j ↦ ?_)
  · ext r
    have hs_col : extremalSupp2D m j r = extremalMatrix2x3 m r j := by
      fin_cases r <;> fin_cases j <;> simp
    rw [hs_col, hcol r j]; rfl
  · rw [extremalMult2D_eq_natAbs_det hm j, ← natAbs_cramerVec2x3, hu j, Int.natAbs_mul,
      Int.natAbs_of_isUnit u.isUnit, one_mul, natAbs_cramerVec2x3]

private lemma le_and_equiv_of_support_three {m ℓ : ℕ} (hm : 2 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} (hsub : Set.range S ⊆ Set.intSymmBox 2 m)
    (hcard : (Set.range S).ncard = 3) (hlen_lb : 4 * m ^ 2 - leastNonDivPrime m ≤ ℓ)
    (hmin : IsMinimalZeroSumSeq S) :
    ℓ = 4 * m ^ 2 - leastNonDivPrime m ∧ SeqEquivUpToSquareSymm S (extremalSeq2D m) := by
  obtain ⟨s, _, _, _, hs, _, _⟩ := exists_equiv_seqOfMultiplicity_of_ncard_range hcard
  obtain ⟨hprim, hℓ_eq, hsign, e, hS⟩ := cramer_prim_of_support_three hm hsub hcard hlen_lb hmin hs
  have hgt3 : 3 * m ^ 2 < minorAbsSum2x3 (Matrix.of fun r j ↦ s j r) := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · simp at hlen_lb; omega
    · have hq_lt := leastNonDivPrime_lt_self hm3
      obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩
      rw [hq] at hq_lt hlen_lb; have : 3 * m ^ 2 + m < 4 * m ^ 2 := by nlinarith
      omega
  obtain ⟨B, hB_mem, hana, hsum_eq, hd0_pos⟩ :=
    exists_analogous_signPattern_of_prim hprim hgt3 hsign
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have hge13 : 13 ≤ minorAbsSum2x3 B := by simp at hlen_lb; omega
    obtain ⟨hB13, hanaBE⟩ := m_eq_two_signPatternPrim_pos_det_classify hB_mem hd0_pos hge13
    have hℓ13 : ℓ = 4 * 2 ^ 2 - leastNonDivPrime 2 := by simp; omega
    exact ⟨hℓ13, seqEquivUpToSquareSymm_of_analogous_cramer (by decide) e hS (hana.trans hanaBE)⟩
  · have hB_le := minorAbsSum2x3_le_of_mem_signPatternPrimMatrices2x3 hm3 hB_mem
    have hB_max : minorAbsSum2x3 B = 4 * m ^ 2 - leastNonDivPrime m := by omega
    obtain ⟨_, _, hanaBE⟩ := entries_eq_neg_of_maximizer_of_pos_det hm3 hB_mem hB_max hd0_pos
    exact ⟨by omega, seqEquivUpToSquareSymm_of_analogous_cramer hm e hS (hana.trans hanaBE)⟩

/-- Exact three-supported Davenport constant of two-dimensional symmetric integer boxes: for every
integer `m ≥ 2`, `supportDavenportConst 3 (Set.intSymmBox 2 m) = 4 * m ^ 2 - leastNonDivPrime m`. -/
theorem supportDavenportConst_three_intSymmBox_two {m : ℕ} (hm : 2 ≤ m) :
    supportDavenportConst 3 (Set.intSymmBox 2 m) = 4 * m ^ 2 - leastNonDivPrime m := by
  have hlb := four_mul_sq_sub_leastNonDivPrime_le_supportDavenportConst hm
  have hlt := leastNonDivPrime_lt_four_mul_sq hm
  obtain ⟨S, hsub, hcard, hmin⟩ := exists_isMinimalZeroSumSeq_supportDavenportConst
    (Set.finite_intSymmBox 2 m) ((Nat.sub_pos_of_lt hlt).trans_le hlb)
  exact (le_and_equiv_of_support_three hm hsub hcard hlb hmin).1

/-- Explicit `m = 2` evaluation: `supportDavenportConst 3 (Set.intSymmBox 2 2) = 13`. -/
theorem supportDavenportConst_three_intSymmBox_two_two :
    supportDavenportConst 3 (Set.intSymmBox 2 2) = 13 := by
  simpa using supportDavenportConst_three_intSymmBox_two (m := 2) (by decide)

/-- Inverse characterization of extremal three-supported minimal zero-sum sequences over
`Set.intSymmBox 2 m` (`m ≥ 2`). -/
theorem isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff {m ℓ : ℕ} (hm : 2 ≤ m)
    {S : Fin ℓ → Fin 2 → ℤ} :
    (Set.range S ⊆ Set.intSymmBox 2 m ∧ (Set.range S).ncard = 3 ∧
      ℓ = supportDavenportConst 3 (Set.intSymmBox 2 m) ∧ IsMinimalZeroSumSeq S) ↔
      SeqEquivUpToSquareSymm S (extremalSeq2D m) := by
  refine ⟨fun ⟨hsub, hcard, hlen, hmin⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hlb : 4 * m ^ 2 - leastNonDivPrime m ≤ ℓ := by
      rw [hlen, supportDavenportConst_three_intSymmBox_two hm]
    exact (le_and_equiv_of_support_three hm hsub hcard hlb hmin).2
  · refine ⟨(heq.range_subset_intSymmBox_iff).mpr (range_extremalSeq2D_subset_intSymmBox hm),
      heq.ncard_range_eq.trans (ncard_range_extremalSeq2D hm), ?_,
      (heq.isMinimalZeroSumSeq_iff).mpr (isMinimalZeroSumSeq_extremalSeq2D hm)⟩
    rw [heq.length_eq, extremalLen2D_eq hm, supportDavenportConst_three_intSymmBox_two hm]

/-! ### Lower Bounds on $\mathsf{D}(\llbracket -m, m \rrbracket^2)$ -/

/-- For every integer `m ≥ 2`,
`4 * m ^ 2 - leastNonDivPrime m ≤ subsetDavenportConst (Set.intSymmBox 2 m)`. -/
theorem four_mul_sq_sub_leastNonDivPrime_le_subsetDavenportConst {m : ℕ} (hm : 2 ≤ m) :
    4 * m ^ 2 - leastNonDivPrime m ≤ subsetDavenportConst (Set.intSymmBox 2 m) := by
  rw [← supportDavenportConst_three_intSymmBox_two hm]
  exact supportDavenportConst_le_subsetDavenportConst 3 (Set.finite_intSymmBox 2 m)

/-- Explicit logarithmic lower bound on $\mathsf{D}(\llbracket -m, m \rrbracket^2)$ (`m ≥ 2`). -/
theorem four_mul_sq_sub_one_add_four_log_le_subsetDavenportConst {m : ℕ} (hm : 2 ≤ m) :
    4 * (m : ℝ) ^ 2 - (1 + 4 * Real.log m) ≤
      (subsetDavenportConst (Set.intSymmBox 2 m) : ℝ) := by
  have hnat : ((4 * m ^ 2 - leastNonDivPrime m : ℕ) : ℝ) ≤
      (subsetDavenportConst (Set.intSymmBox 2 m) : ℝ) :=
    Nat.cast_le.mpr (four_mul_sq_sub_leastNonDivPrime_le_subsetDavenportConst hm)
  rw [Nat.cast_sub (leastNonDivPrime_lt_four_mul_sq hm).le] at hnat
  push_cast at hnat; linarith [leastNonDivPrime_le_one_add_four_mul_log hm]

/-- Asymptotic big-`O` lower bound on $\mathsf{D}(\llbracket -m, m \rrbracket^2)$. -/
theorem exists_isBigO_log_four_mul_sq_sub_le_subsetDavenportConst :
    ∃ f : ℕ → ℝ, f =O[Filter.atTop] (fun m : ℕ ↦ Real.log m) ∧
      ∀ m : ℕ, 2 ≤ m →
        4 * (m : ℝ) ^ 2 - f m ≤ (subsetDavenportConst (Set.intSymmBox 2 m) : ℝ) := by
  refine ⟨fun m ↦ (leastNonDivPrime m : ℝ), leastNonDivPrime_isBigO_log, fun m hm ↦ ?_⟩
  have hnat : ((4 * m ^ 2 - leastNonDivPrime m : ℕ) : ℝ) ≤
      (subsetDavenportConst (Set.intSymmBox 2 m) : ℝ) :=
    Nat.cast_le.mpr (four_mul_sq_sub_leastNonDivPrime_le_subsetDavenportConst hm)
  rw [Nat.cast_sub (leastNonDivPrime_lt_four_mul_sq hm).le] at hnat
  push_cast at hnat; exact hnat

/-! ### Open Conjecture on $\mathsf{D}(\llbracket -m, m \rrbracket^2)$ and Base Case $m = 1$ -/

/-- Value part of Girard and Plagne's conjecture on two-dimensional boxes (`Prop`). -/
def Box2DDavenportValueConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → subsetDavenportConst (Set.intSymmBox 2 m) = 4 * m ^ 2 - leastNonDivPrime m

theorem box2DDavenportValueConjecture_def : Box2DDavenportValueConjecture =
    (∀ m : ℕ, 2 ≤ m → subsetDavenportConst (Set.intSymmBox 2 m) = 4 * m ^ 2 - leastNonDivPrime m) :=
  rfl
@[simp, grind =] theorem box2DDavenportValueConjecture_iff : Box2DDavenportValueConjecture ↔
    ∀ m : ℕ, 2 ≤ m → subsetDavenportConst (Set.intSymmBox 2 m) = 4 * m ^ 2 - leastNonDivPrime m :=
  Iff.rfl

/-- Full Girard--Plagne conjecture on two-dimensional boxes (`Prop`). -/
def Box2DDavenportConjecture : Prop :=
  Box2DDavenportValueConjecture ∧
    ∀ (m ℓ : ℕ), 2 ≤ m → ∀ S : Fin ℓ → Fin 2 → ℤ,
      (Set.range S ⊆ Set.intSymmBox 2 m ∧ ℓ = subsetDavenportConst (Set.intSymmBox 2 m) ∧
        IsMinimalZeroSumSeq S) ↔ SeqEquivUpToSquareSymm S (extremalSeq2D m)

theorem box2DDavenportConjecture_def : Box2DDavenportConjecture =
    (Box2DDavenportValueConjecture ∧ ∀ (m ℓ : ℕ), 2 ≤ m → ∀ S : Fin ℓ → Fin 2 → ℤ,
      (Set.range S ⊆ Set.intSymmBox 2 m ∧ ℓ = subsetDavenportConst (Set.intSymmBox 2 m) ∧
        IsMinimalZeroSumSeq S) ↔ SeqEquivUpToSquareSymm S (extremalSeq2D m)) := rfl
@[simp, grind =] theorem box2DDavenportConjecture_iff : Box2DDavenportConjecture ↔
    Box2DDavenportValueConjecture ∧ ∀ (m ℓ : ℕ), 2 ≤ m → ∀ S : Fin ℓ → Fin 2 → ℤ,
      (Set.range S ⊆ Set.intSymmBox 2 m ∧ ℓ = subsetDavenportConst (Set.intSymmBox 2 m) ∧
        IsMinimalZeroSumSeq S) ↔ SeqEquivUpToSquareSymm S (extremalSeq2D m) := Iff.rfl

/-- `Box2DDavenportConjecture` implies `Box2DDavenportValueConjecture`. -/
theorem Box2DDavenportConjecture.value (h : Box2DDavenportConjecture) :
    Box2DDavenportValueConjecture := h.1

/-- Equivalence proved under standard Lean axioms: `Box2DDavenportConjecture` holds if and only
if every maximal-length minimal zero-sum sequence over `Set.intSymmBox 2 m` (`m ≥ 2`) has support
of cardinality `3`. -/
theorem box2DDavenportConjecture_iff_forall_maximal_ncard_range_eq_three :
    Box2DDavenportConjecture ↔
      ∀ (m ℓ : ℕ), 2 ≤ m → ∀ S : Fin ℓ → Fin 2 → ℤ,
        Set.range S ⊆ Set.intSymmBox 2 m → ℓ = subsetDavenportConst (Set.intSymmBox 2 m) →
          IsMinimalZeroSumSeq S → (Set.range S).ncard = 3 := by
  refine ⟨fun ⟨_, huniq⟩ m ℓ hm S hsub hlen hmin ↦
    ((huniq m ℓ hm S).mp ⟨hsub, hlen, hmin⟩).ncard_range_eq.trans (ncard_range_extremalSeq2D hm),
    fun hcard3 ↦ ?_⟩
  have hval (m : ℕ) (hm : 2 ≤ m) :
      subsetDavenportConst (Set.intSymmBox 2 m) = 4 * m ^ 2 - leastNonDivPrime m := by
    obtain ⟨hpos, S₀, hsub₀, hmin₀⟩ := exists_isMinimalZeroSumSeq_subsetDavenportConst
      (Set.finite_intSymmBox 2 m) (Set.zero_mem_intSymmBox 2 m)
    have hle_supp := hmin₀.le_supportDavenportConst hpos hsub₀
      (hcard3 m _ hm S₀ hsub₀ rfl hmin₀) (Set.finite_intSymmBox 2 m)
    have hge_supp := supportDavenportConst_le_subsetDavenportConst 3 (Set.finite_intSymmBox 2 m)
    rw [le_antisymm hle_supp hge_supp, supportDavenportConst_three_intSymmBox_two hm]
  refine ⟨box2DDavenportValueConjecture_iff.mpr hval, fun m ℓ hm S ↦ ?_⟩
  have hsupp_eq : subsetDavenportConst (Set.intSymmBox 2 m) =
      supportDavenportConst 3 (Set.intSymmBox 2 m) := by
    rw [hval m hm, supportDavenportConst_three_intSymmBox_two hm]
  exact ⟨fun ⟨hsub, hlen, hmin⟩ ↦ (isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff hm).mp
      ⟨hsub, hcard3 m ℓ hm S hsub hlen hmin, hlen.trans hsupp_eq, hmin⟩,
    fun heq ↦ let ⟨hsub, _, hlen, hmin⟩ :=
      (isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff hm).mpr heq
      ⟨hsub, hlen.trans hsupp_eq.symm, hmin⟩⟩

private lemma step_avoid_invol {ℓ : ℕ} (hℓ : 5 ≤ ℓ) {a : Fin ℓ → Fin 2 → ℤ}
    (ha : IsMinimalZeroSumSeq a) {g₀ f : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)}
    (hg₀ : IsSquareSymmetry g₀) (hf : IsSquareSymmetry f) (hinv : ∀ x, f (f x) = x)
    {u : Fin 2 → ℤ} (hfu : f u = -u) (hu_ne : u ≠ 0) :
    ∃ g' : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ), IsSquareSymmetry g' ∧ u ∉ Set.range (g' ∘ a) ∧
      ∀ w, w ∉ Set.range (g₀ ∘ a) → f w ∉ Set.range (g₀ ∘ a) → w ∉ Set.range (g' ∘ a) := by
  classical
  let c := g₀ ∘ a
  have hc_min : IsMinimalZeroSumSeq c := (isMinimalZeroSumSeq_comp_addEquiv' g₀).mpr ha
  let g' : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := if u ∈ Set.range c then g₀.trans f else g₀
  have hg' : IsSquareSymmetry g' := by
    dsimp only [g']; split_ifs
    · exact hg₀.trans hf
    · exact hg₀
  have hcomp : g' ∘ a = if u ∈ Set.range c then f ∘ c else c := by dsimp [g', c]; split_ifs <;> rfl
  refine ⟨g', hg', ?_, fun w hw hfw ↦ ?_⟩ <;> rw [hcomp]
  · split_ifs with h
    · rcases h with ⟨j, hj⟩; rintro ⟨i, hi⟩
      have hci : c i = -u := by have := congrArg f hi; rwa [Function.comp_apply, hinv, hfu] at this
      have hij : i ≠ j := fun heq ↦ hu_ne <| by
        subst heq; ext r; have h0 := congrFun (hj.symm.trans hci) r
        simp only [Pi.neg_apply, Pi.zero_apply] at h0 ⊢; omega
      have huniv := (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hc_min).2 {i, j}
        ⟨i, by simp⟩ (by rw [Finset.sum_pair hij, hci, hj, neg_add_cancel])
      have hcard := congrArg Finset.card huniv
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard; omega
    · exact h
  · split_ifs with h
    · rintro ⟨i, hi⟩
      exact hfw ⟨i, by have := congrArg f hi; rwa [Function.comp_apply, hinv] at this⟩
    · exact hw

private lemma exists_squareSymmetry_range_subset_four {ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    {a : Fin ℓ → Fin 2 → ℤ} (haX : Set.range a ⊆ Set.intSymmBox 2 1)
    (ha : IsMinimalZeroSumSeq a) :
    ∃ g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ), IsSquareSymmetry g ∧
      ∀ i, (g ∘ a) i ∈ ({![-1, -1], ![1, 0], ![0, 1], ![1, -1]} : Set (Fin 2 → ℤ)) := by
  have vec2 (u : Fin 2 → ℤ) : ![u 0, u 1] = u := by ext r; fin_cases r <;> rfl
  let refY : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := signedPerm2D 1 ![1, -1]
  have hrefY : IsSquareSymmetry refY := (isSquareSymmetry_iff _).mpr ⟨1, ![1, -1], fun _ _ ↦ rfl⟩
  obtain ⟨g₁, hg₁, hn10_1, _⟩ := step_avoid_invol hℓ ha IsSquareSymmetry.refl
    isSquareSymmetry_squareReflectX (fun x ↦ by ext r; fin_cases r <;> simp)
    (u := ![-1, 0]) (by ext r; fin_cases r <;> simp)
    (fun h ↦ by have := congrFun h 0; simp at this)
  obtain ⟨g₂, hg₂, hn01_2, hpres₂⟩ := step_avoid_invol hℓ ha hg₁ hrefY
    (fun x ↦ by ext r; fin_cases r <;> simp [refY])
    (u := ![0, -1]) (by ext r; fin_cases r <;> simp [refY])
    (fun h ↦ by have := congrFun h 1; simp at this)
  have hn10_2 : ![-1, 0] ∉ Set.range (g₂ ∘ a) := hpres₂ ![-1, 0] hn10_1
    (by rwa [show refY ![-1, 0] = ![-1, 0] by ext r; fin_cases r <;> simp [refY]])
  obtain ⟨g, hg, hb_nm11, hpres₃⟩ := step_avoid_invol hℓ ha hg₂ isSquareSymmetry_squareSwapXY
    (fun x ↦ by ext r; fin_cases r <;> simp)
    (u := ![-1, 1]) (by ext r; fin_cases r <;> simp)
    (fun h ↦ by have := congrFun h 0; simp at this)
  have hb_n10 : ![-1, 0] ∉ Set.range (g ∘ a) := hpres₃ ![-1, 0] hn10_2
    (by rwa [show squareSwapXY ![-1, 0] = ![0, -1] by ext r; fin_cases r <;> simp])
  have hb_n01 : ![0, -1] ∉ Set.range (g ∘ a) := hpres₃ ![0, -1] hn01_2
    (by rwa [show squareSwapXY ![0, -1] = ![-1, 0] by ext r; fin_cases r <;> simp])
  let b := g ∘ a
  have hb_min : IsMinimalZeroSumSeq b := (isMinimalZeroSumSeq_comp_addEquiv' g).mpr ha
  have hbX (i : Fin ℓ) : b i ∈ Set.intSymmBox 2 1 := (hg.mem_intSymmBox_iff).mpr (haX ⟨i, rfl⟩)
  have hmem_pair {x y : ℤ} {i : Fin ℓ} (hx : b i 0 = x) (hy : b i 1 = y) : ![x, y] ∈ Set.range b :=
    ⟨i, by rw [← hx, ← hy, vec2]⟩
  have hb_n00 : ![0, 0] ∉ Set.range b := by
    rintro ⟨i, hi⟩
    exact hb_min.ne_zero (by omega) i (hi.trans (by ext r; fin_cases r <;> rfl))
  have hb_sum0 : ∑ i, b i 0 = 0 := by simpa using congrFun (isZeroSumSeq_iff.mp hb_min.1) 0
  have hb_sum1 : ∑ i, b i 1 = 0 := by simpa using congrFun (isZeroSumSeq_iff.mp hb_min.1) 1
  have hb_has_nn : ![-1, -1] ∈ Set.range b := by
    by_contra hnn
    have hge0 (i : Fin ℓ) : 0 ≤ b i 0 + b i 1 := by
      have hi0 := hbX i 0; have hi1 := hbX i 1; simp only [Set.mem_Icc, Nat.cast_one] at hi0 hi1
      by_contra hlt
      rcases (by omega : (b i 0 = -1 ∧ b i 1 = -1) ∨ (b i 0 = -1 ∧ b i 1 = 0) ∨
          (b i 0 = 0 ∧ b i 1 = -1)) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hnn (hmem_pair hx hy)
      · exact hb_n10 (hmem_pair hx hy)
      · exact hb_n01 (hmem_pair hx hy)
    have hsum01 : ∑ i : Fin ℓ, (b i 0 + b i 1) = 0 := by
      rw [Finset.sum_add_distrib, hb_sum0, hb_sum1, add_zero]
    have hall_1 (i : Fin ℓ) : b i 0 = 1 := by
      have hi0 := hbX i 0; have hi1 := hbX i 1; simp only [Set.mem_Icc, Nat.cast_one] at hi0 hi1
      have h0i := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge0 j).mp hsum01 i
        (Finset.mem_univ i)
      by_contra hne1
      rcases (by omega : (b i 0 = 0 ∧ b i 1 = 0) ∨ (b i 0 = -1 ∧ b i 1 = 1)) with
        ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hb_n00 (hmem_pair hx hy)
      · exact hb_nm11 (hmem_pair hx hy)
    simp only [hall_1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hb_sum0; omega
  have hb_n11 : ![1, 1] ∉ Set.range b := by
    rcases hb_has_nn with ⟨j, hj⟩; rintro ⟨i, hi⟩
    have hij : i ≠ j := fun heq ↦ by subst heq; have := congrFun (hj.symm.trans hi) 0; simp at this
    have huniv := (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hb_min).2 {i, j}
      ⟨i, by simp⟩ (by rw [Finset.sum_pair hij, hi, hj]; ext r; fin_cases r <;> simp)
    have hc_card := congrArg Finset.card huniv
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hc_card; omega
  refine ⟨g, hg, fun i ↦ ?_⟩
  have hi0 := hbX i 0; have hi1 := hbX i 1; simp only [Set.mem_Icc, Nat.cast_one] at hi0 hi1
  have hne0 : ¬(b i 0 = 0 ∧ b i 1 = 0) := fun ⟨hx, hy⟩ ↦ hb_n00 (hmem_pair hx hy)
  have hne1 : ¬(b i 0 = -1 ∧ b i 1 = 0) := fun ⟨hx, hy⟩ ↦ hb_n10 (hmem_pair hx hy)
  have hne2 : ¬(b i 0 = 0 ∧ b i 1 = -1) := fun ⟨hx, hy⟩ ↦ hb_n01 (hmem_pair hx hy)
  have hne3 : ¬(b i 0 = -1 ∧ b i 1 = 1) := fun ⟨hx, hy⟩ ↦ hb_nm11 (hmem_pair hx hy)
  have hne4 : ¬(b i 0 = 1 ∧ b i 1 = 1) := fun ⟨hx, hy⟩ ↦ hb_n11 (hmem_pair hx hy)
  rcases (by omega : (b i 0 = -1 ∧ b i 1 = -1) ∨ (b i 0 = 1 ∧ b i 1 = 0) ∨
      (b i 0 = 0 ∧ b i 1 = 1) ∨ (b i 0 = 1 ∧ b i 1 = -1)) with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ((vec2 (b i)).symm.trans (by rw [hx, hy]))
  · exact Or.inr (Or.inl ((vec2 (b i)).symm.trans (by rw [hx, hy])))
  · exact Or.inr (Or.inr (Or.inl ((vec2 (b i)).symm.trans (by rw [hx, hy]))))
  · exact Or.inr (Or.inr (Or.inr ((vec2 (b i)).symm.trans (by rw [hx, hy]))))

private lemma no_minimalZeroSumSeq_ge_five_of_four {ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    {b : Fin ℓ → Fin 2 → ℤ} (hb_min : IsMinimalZeroSumSeq b)
    (hb_mem : ∀ i, b i ∈ ({![-1, -1], ![1, 0], ![0, 1], ![1, -1]} : Set (Fin 2 → ℤ))) : False := by
  classical
  let v : Fin 4 → Fin 2 → ℤ := ![![-1, -1], ![1, 0], ![0, 1], ![1, -1]]
  let F : Fin 4 → Finset (Fin ℓ) := fun k ↦ Finset.univ.filter (fun i : Fin ℓ ↦ b i = v k)
  have hv_inj : Function.Injective v := fun k₁ k₂ hk ↦ by
    have h0 := congrFun hk 0; have h1 := congrFun hk 1
    fin_cases k₁ <;> fin_cases k₂ <;> simp [v] at h0 h1 ⊢
  have hF_disj {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) : Disjoint (F k₁) (F k₂) :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne <| hv_inj <|
      (Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2
  have hF_sum (f : (Fin 2 → ℤ) → ℤ) : ∑ i : Fin ℓ, f (b i) = ∑ k : Fin 4, (F k).card * f (v k) := by
    have hunion : (Finset.univ : Finset (Fin 4)).biUnion F = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, F,
        Finset.mem_filter]
      rcases hb_mem i with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    rw [← hunion, Finset.sum_biUnion fun _ _ _ _ hne ↦ hF_disj hne]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg f (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
  have hcard_tot : (F 0).card + (F 1).card + (F 2).card + (F 3).card = ℓ := by
    have h1 := hF_sum (fun _ ↦ 1)
    simp only [Fin.sum_univ_four, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1; omega
  have hb_sum0 : ∑ i, b i 0 = 0 := by simpa using congrFun (isZeroSumSeq_iff.mp hb_min.1) 0
  have hb_sum1 : ∑ i, b i 1 = 0 := by simpa using congrFun (isZeroSumSeq_iff.mp hb_min.1) 1
  have heq0 : -((F 0).card : ℤ) + (F 1).card + (F 3).card = 0 := by
    have h0 := hF_sum (fun u ↦ u 0); rw [hb_sum0] at h0
    simp only [Fin.sum_univ_four, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0; linarith
  have heq1 : -((F 0).card : ℤ) + (F 2).card - (F 3).card = 0 := by
    have h1 := hF_sum (fun u ↦ u 1); rw [hb_sum1] at h1
    simp only [Fin.sum_univ_four, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h1; linarith
  have hmin_univ := (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hb_min).2
  by_cases hc1 : 1 ≤ (F 1).card
  · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 1 ≤ (F 0).card)
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hc1
    obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 1 ≤ (F 2).card)
    have h01 : i₀ ≠ i₁ := fun h ↦ Finset.disjoint_left.mp (hF_disj (by decide)) hi₀ (h ▸ hi₁)
    have h02 : i₀ ≠ i₂ := fun h ↦ Finset.disjoint_left.mp (hF_disj (by decide)) hi₀ (h ▸ hi₂)
    have h12 : i₁ ≠ i₂ := fun h ↦ Finset.disjoint_left.mp (hF_disj (by decide)) hi₁ (h ▸ hi₂)
    let I : Finset (Fin ℓ) := {i₀, i₁, i₂}
    have hIsum : ∑ i ∈ I, b i = 0 := by
      simp only [I, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
        or_self, not_false_eq_true, Finset.sum_singleton, (Finset.mem_filter.mp hi₀).2,
        (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
      ext r; fin_cases r <;> simp [v]
    have huniv := congrArg Finset.card (hmin_univ I ⟨i₀, by simp [I]⟩ hIsum)
    simp only [I, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton, h01, h02,
      h12, or_self, not_false_eq_true, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin] at huniv; omega
  · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 1 ≤ (F 0).card)
    obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 1 ≤ (F 3).card)
    obtain ⟨J₂, hJ₂_sub, hJ₂_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (F 2).card)
    have h03 : i₀ ≠ i₃ := fun h ↦ Finset.disjoint_left.mp (hF_disj (by decide)) hi₀ (h ▸ hi₃)
    have hi₀_J₂ : i₀ ∉ J₂ := fun h ↦
      Finset.disjoint_left.mp (hF_disj (by decide)) hi₀ (hJ₂_sub h)
    have hi₃_J₂ : i₃ ∉ J₂ := fun h ↦
      Finset.disjoint_left.mp (hF_disj (by decide)) hi₃ (hJ₂_sub h)
    let I : Finset (Fin ℓ) := insert i₀ (insert i₃ J₂)
    have hJ₂_sum : ∑ i ∈ J₂, b i = 2 • v 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hJ₂_sub hi)).2,
        Finset.sum_const, hJ₂_card]
    have hIsum : ∑ i ∈ I, b i = 0 := by
      simp only [I, Finset.sum_insert, Finset.mem_insert, h03, hi₀_J₂, hi₃_J₂, or_self,
        not_false_eq_true, hJ₂_sum, (Finset.mem_filter.mp hi₀).2, (Finset.mem_filter.mp hi₃).2]
      ext r; fin_cases r <;> simp [v]
    have huniv := congrArg Finset.card (hmin_univ I ⟨i₀, by simp [I]⟩ hIsum)
    simp only [I, Finset.card_insert_of_notMem, Finset.mem_insert, h03, hi₀_J₂, hi₃_J₂, or_self,
      not_false_eq_true, hJ₂_card, Finset.card_univ, Fintype.card_fin] at huniv; omega

/-- Exact unit-square Davenport constant: `subsetDavenportConst (Set.intSymmBox 2 1) = 4`. -/
theorem subsetDavenportConst_intSymmBox_two_one :
    subsetDavenportConst (Set.intSymmBox 2 1) = 4 := by
  apply le_antisymm
  · rw [subsetDavenportConst_def]
    by_cases hne : ({ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → Fin 2 → ℤ,
        Set.range a ⊆ Set.intSymmBox 2 1 ∧ IsMinimalZeroSumSeq a}).Nonempty
    · refine csSup_le hne fun ℓ ⟨_, a, haX, ha⟩ ↦ ?_
      by_contra! hgt
      obtain ⟨g, _, hmem⟩ := exists_squareSymmetry_range_subset_four hgt haX ha
      exact no_minimalZeroSumSeq_ge_five_of_four hgt
        ((isMinimalZeroSumSeq_comp_addEquiv' g).mpr ha) hmem
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  · let v : Fin 3 → Fin 2 → ℤ := ![![1, 1], ![1, -1], ![-1, 0]]
    let r : Fin 3 → ℤ := ![1, 1, 2]
    have hr_pos : ∀ i : Fin 3, 0 < r i := fun i ↦ by fin_cases i <;> decide
    have hker (c : Fin 3 → ℤ) : ∑ i, c i • v i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r i := by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v, r,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨h0, h1⟩ ↦ ⟨c 0, fun i ↦ by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      have hc0 := ht 0; have hc1 := ht 1; have hc2 := ht 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2; omega
    have hmin := isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel (v := v) hr_pos hker
    have hlen : ∑ i : Fin 3, (r i).natAbs = 4 := by decide
    have hrange : Set.range (seqOfMultiplicity v (fun i ↦ (r i).natAbs)) ⊆ Set.intSymmBox 2 1 := by
      refine (range_seqOfMultiplicity_subset v _).trans ?_
      rintro _ ⟨i, rfl⟩ k; fin_cases i <;> fin_cases k <;> simp [v, Set.mem_Icc]
    exact hlen ▸ hmin.le_subsetDavenportConst (by decide) hrange (Set.finite_intSymmBox 2 1)

end Papers.arxiv_2610_16562

end
