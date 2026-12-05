module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_19714.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Walk Setup, Parameters, Potentials, and Invariants

This module sets up the signed-row representation, algorithmic and exponential parameters,
walk state, row classifications, quadratically corrected row potentials, gradients, and the
step-by-step walk invariant for the partial-rounding random walk in Section 3.2 of Dylan J.
Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"*:

1. **Signed row duplication (`signedRows`)**: vertical concatenation of `A` and `-A`, column
   $\ell_1$ bound `2 * d`, column graph preservation, and $\ell_\infty$ discrepancy control.
2. **Walk and exponential parameters (`d₀_val`, `d₀_val_def`, `C_val`, `C_val_def`, `c₀_val`,
   `c₀_val_def`, `walkK`, `walkL`, `walkB`, `walkH`, `walkBeta`, `walkAlpha`, `expLambda`, `expP`,
   `expTheta`)**: positivity, monotonicity, summability of `walkB` and `√walkH`, threshold bounds
   on `walkBeta` and `walkK`, and coupling bounds.
3. **Walk state, potentials, gradients, and invariant (`WalkState`, `rowSize`, `mediumRows`,
   `largeRows`, `terminalRows`, `rowPotential`, `rowGrad`, `initWalkState`, `WalkInvariant`)**:
   exact Taylor step formula, entry and gradient bounds, initialization, and the walk
   discrepancy bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

open scoped Matrix

/-! ### Signed Row Duplication -/

section SignedRows

/-- Vertical concatenation of `A` and `-A`, giving `2 * m` signed rows in
`Fin (2 * m) → Fin n → ℝ`. -/
def signedRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (2 * m)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < m then A ⟨i.1, hi⟩ j else -A ⟨i.1 - m, by omega⟩ j

/-- Definitional formula for `signedRows`. -/
theorem signedRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedRows A = Matrix.of fun i j ↦
      if hi : i.1 < m then A ⟨i.1, hi⟩ j else -A ⟨i.1 - m, by omega⟩ j := by rfl

/-- Entry evaluation for `signedRows`. -/
@[simp]
theorem signedRows_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (2 * m)) (j : Fin n) :
    signedRows A i j =
      if hi : i.1 < m then A ⟨i.1, hi⟩ j else -A ⟨i.1 - m, by omega⟩ j := by rfl

/-- Entries in the top half (`i.1 < m`) of `signedRows A` agree with `A`. -/
theorem signedRows_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin (2 * m)} (hi : i.1 < m) (j : Fin n) :
    signedRows A i j = A ⟨i.1, hi⟩ j := by simp [hi]

/-- Entries in the bottom half (`m ≤ i.1`) of `signedRows A` equal `-A`. -/
theorem signedRows_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin (2 * m)} (hi : m ≤ i.1) (j : Fin n) :
    signedRows A i j = -A ⟨i.1 - m, by omega⟩ j := by simp [show ¬ i.1 < m by omega]

/-- Top-half entry lookup indexed directly by `Fin m`. -/
theorem signedRows_mk_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : signedRows A ⟨i.1, by omega⟩ j = A i j := by simp [i.isLt]

/-- Bottom-half entry lookup indexed directly by `Fin m`. -/
theorem signedRows_mk_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : signedRows A ⟨i.1 + m, by omega⟩ j = -A i j := by
  simp [show ¬ (i.1 + m < m) by omega]

/-- Uniform entry bound on `A` transfers to `signedRows A`. -/
theorem abs_signedRows_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hA : ∀ i j, |A i j| ≤ c) (i : Fin (2 * m)) (j : Fin n) :
    |signedRows A i j| ≤ c := by
  rw [signedRows_apply]
  split_ifs with hi
  · exact hA _ j
  · rw [abs_neg]; exact hA _ j

/-- Entry bounds in `[-1, 1]` are preserved by `signedRows`. -/
theorem abs_signedRows_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, |A i j| ≤ 1) (i : Fin (2 * m)) (j : Fin n) :
    |signedRows A i j| ≤ 1 := abs_signedRows_le hA i j

/-- Each column of `signedRows A` has $\ell_1$ sum equal to twice that of `A`. -/
theorem absColSum_signedRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    absColSum (signedRows A) j = 2 * absColSum A j := by
  rw [absColSum_def, absColSum_def]
  have heq : (∑ i : Fin (2 * m), |signedRows A i j|) =
      ∑ i : Fin (m + m), |signedRows A ((finCongr (two_mul m)).symm i) j| :=
    (Equiv.sum_comp (finCongr (two_mul m)).symm fun i ↦ |signedRows A i j|).symm
  rw [heq, Fin.sum_univ_add]
  have h1 :
      (∑ i : Fin m, |signedRows A ((finCongr (two_mul m)).symm (Fin.castAdd m i)) j|) =
        ∑ i : Fin m, |A i j| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : ((finCongr (two_mul m)).symm (Fin.castAdd m i) : Fin (2 * m)) =
        ⟨i.1, by omega⟩ := by ext; simp
    rw [hidx, signedRows_mk_lt]
  have h2 :
      (∑ i : Fin m, |signedRows A ((finCongr (two_mul m)).symm (Fin.natAdd m i)) j|) =
        ∑ i : Fin m, |A i j| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : ((finCongr (two_mul m)).symm (Fin.natAdd m i) : Fin (2 * m)) =
        ⟨i.1 + m, by omega⟩ := by ext; simp
    rw [hidx, signedRows_mk_add, abs_neg]
  rw [h1, h2]; ring

/-- If every column of `A` has $\ell_1$ sum at most `d`, then every column of `signedRows A`
has $\ell_1$ sum at most `2 * d`. -/
theorem sum_abs_signedRows_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d : ℝ}
    (hd : ∀ j : Fin n, absColSum A j ≤ d) (j : Fin n) :
    ∑ i : Fin (2 * m), |signedRows A i j| ≤ 2 * d := by
  calc ∑ i : Fin (2 * m), |signedRows A i j|
      = absColSum (signedRows A) j := (absColSum_def _ _).symm
    _ = 2 * absColSum A j := absColSum_signedRows A j
    _ ≤ 2 * d := mul_le_mul_of_nonneg_left (hd j) (by norm_num)

/-- Top-half matrix-vector product of `signedRows A` equals `A *ᵥ v`. -/
theorem signedRows_mulVec_mk_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin m) :
    (signedRows A *ᵥ v) ⟨i.1, by omega⟩ = (A *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signedRows_mk_lt]

/-- Bottom-half matrix-vector product of `signedRows A` equals `-(A *ᵥ v)`. -/
theorem signedRows_mulVec_mk_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin m) :
    (signedRows A *ᵥ v) ⟨i.1 + m, by omega⟩ = -(A *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signedRows_mk_add, neg_mul]

/-- Upper bounds on all signed row sums of `signedRows A *ᵥ (x - z)` yield an $\ell_\infty$
bound on `A *ᵥ (x - z)`. -/
theorem norm_mulVec_sub_le_of_signedRows_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x z : Fin n → ℝ} {B : ℝ}
    (hrow : ∀ i : Fin (2 * m), (signedRows A *ᵥ (x - z)) i ≤ B) (hB : 0 ≤ B) :
    ‖A *ᵥ (x - z)‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hneg := hrow ⟨i.1 + m, by omega⟩
    rw [signedRows_mulVec_mk_add] at hneg
    linarith
  · have hpos := hrow ⟨i.1, by omega⟩
    rwa [signedRows_mulVec_mk_lt] at hpos

/-- `signedRows A` has the same column graph as `A`. -/
theorem columnGraph_signedRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    columnGraph (signedRows A) = columnGraph A := by
  ext j₁ j₂
  simp only [columnGraph_adj, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨i, hi1, hi2⟩
    rw [signedRows_apply] at hi1 hi2
    split_ifs at hi1 hi2 with h
    · exact ⟨⟨i.1, h⟩, hi1, hi2⟩
    · exact ⟨⟨i.1 - m, by omega⟩, neg_ne_zero.mp hi1, neg_ne_zero.mp hi2⟩
  · rintro ⟨i, hi1, hi2⟩
    refine ⟨⟨i.1, by omega⟩, ?_, ?_⟩ <;> rwa [signedRows_mk_lt]

/-- Independent sets in `columnGraph (signedRows A)` coincide with those in `columnGraph A`. -/
theorem isIndepSet_columnGraph_signedRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Set (Fin n)) :
    (columnGraph (signedRows A)).IsIndepSet R ↔ (columnGraph A).IsIndepSet R := by
  rw [columnGraph_signedRows]

end SignedRows

/-! ### Walk and Exponential Parameters -/

section WalkParameters

/-- Baseline sparsity threshold $d_0 = 100000$. -/
def d₀_val : ℝ := 100000

/-- Definitional formula for `d₀_val`. -/
theorem d₀_val_def : d₀_val = (100000 : ℝ) := by rfl

/-- Baseline multiplier $C = 250$ in $b \ge C \sqrt{d}$. -/
def C_val : ℝ := 250

/-- Definitional formula for `C_val`. -/
theorem C_val_def : C_val = (250 : ℝ) := by rfl

/-- Baseline upper multiplier $c_0 = 1$ in $b \le c_0 d$. -/
def c₀_val : ℝ := 1

/-- Definitional formula for `c₀_val`. -/
theorem c₀_val_def : c₀_val = (1 : ℝ) := by rfl

/-- Column budget threshold $k_\ell = (2d) \cdot 100^{-\ell}$ for rows at level at least
$\ell$. -/
noncomputable def walkK (d : ℝ) (l : ℕ) : ℝ := (2 * d) * (100 : ℝ)⁻¹ ^ l

/-- Definitional formula for `walkK`. -/
theorem walkK_def (d : ℝ) (l : ℕ) : walkK d l = (2 * d) * (100 : ℝ)⁻¹ ^ l := by rfl

/-- `walkK d 0 = 2 * d`. -/
theorem walkK_zero (d : ℝ) : walkK d 0 = 2 * d := by simp [walkK_def]

/-- `walkK d (l + 1) = walkK d l / 100`. -/
theorem walkK_succ (d : ℝ) (l : ℕ) : walkK d (l + 1) = walkK d l / 100 := by
  rw [walkK_def, walkK_def, pow_succ]; ring

/-- `walkK d l` is nonnegative when `0 ≤ d`. -/
theorem walkK_nonneg {d : ℝ} (hd : 0 ≤ d) (l : ℕ) : 0 ≤ walkK d l := by
  rw [walkK_def]; positivity

/-- `walkK d l` is strictly positive when `0 < d`. -/
theorem walkK_pos {d : ℝ} (hd : 0 < d) (l : ℕ) : 0 < walkK d l := by
  rw [walkK_def]; positivity

/-- `walkK d` is antitone when `0 ≤ d`. -/
theorem walkK_antitone {d : ℝ} (hd : 0 ≤ d) : Antitone (walkK d) := by
  intro l₁ l₂ h
  rw [walkK_def, walkK_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by linarith)

/-- For `0 < d` and `0 < b`, there exists `l : ℕ` with `walkK d l ≤ b`. -/
theorem exists_walkK_le (d b : ℝ) (hd : 0 < d) (hb : 0 < b) : ∃ l : ℕ, walkK d l ≤ b := by
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos hb (by linarith : 0 < 2 * d))
    (by norm_num : (100 : ℝ)⁻¹ < 1)
  refine ⟨l, ?_⟩
  rw [walkK_def]
  exact ((lt_div_iff₀' (by linarith : 0 < 2 * d)).mp hl).le

/-- Maximum discrepancy level $L = \min\{\ell \ge 0 : k_\ell \le b\}$. -/
noncomputable def walkL (d b : ℝ) : ℕ :=
  @dite ℕ (0 < d ∧ 0 < b) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) (exists_walkK_le d b h.1 h.2))
    (fun _ ↦ 0)

/-- Definitional formula for `walkL`. -/
theorem walkL_def (d b : ℝ) :
    walkL d b =
      @dite ℕ (0 < d ∧ 0 < b) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) (exists_walkK_le d b h.1 h.2))
        (fun _ ↦ 0) := by rfl

/-- Outside the positive parameter domain, `walkL d b = 0`. -/
theorem walkL_eq_zero_of_not_pos {d b : ℝ} (h : ¬ (0 < d ∧ 0 < b)) : walkL d b = 0 := by
  simp [walkL_def, h]

/-- Threshold characterization of `walkL`: for `0 < d` and `0 < b`, `walkL d b ≤ l` iff
`walkK d l ≤ b`. -/
theorem walkL_le_iff {d b : ℝ} (hd : 0 < d) (hb : 0 < b) {l : ℕ} :
    walkL d b ≤ l ↔ walkK d l ≤ b := by
  rw [walkL_def]
  split_ifs with h
  · constructor
    · intro hle
      have hspec :
          walkK d (@Nat.find _ (Classical.decPred _) (exists_walkK_le d b h.1 h.2)) ≤ b :=
        @Nat.find_spec _ (Classical.decPred _) (exists_walkK_le d b h.1 h.2)
      exact (walkK_antitone hd.le hle).trans hspec
    · intro hl
      exact @Nat.find_min' _ (Classical.decPred _) (exists_walkK_le d b h.1 h.2) l hl
  · exact absurd ⟨hd, hb⟩ h

/-- For `0 < d` and `0 < b`, `walkK d (walkL d b) ≤ b`. -/
theorem walkK_walkL_le {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    walkK d (walkL d b) ≤ b := (walkL_le_iff hd hb).mp le_rfl

/-- Below `walkL d b`, `walkK d l` strictly exceeds `b`. -/
theorem lt_walkK_of_lt_walkL {d b : ℝ} (hd : 0 < d) (hb : 0 < b) {l : ℕ}
    (hl : l < walkL d b) : b < walkK d l := by
  by_contra hle
  rw [not_lt] at hle
  exact absurd ((walkL_le_iff hd hb).mpr hle) (not_le_of_gt hl)

/-- When `b ≤ d` and `0 < d`, `0 < b`, we have `1 ≤ walkL d b`. -/
theorem one_le_walkL {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) :
    1 ≤ walkL d b := by
  by_contra hlt
  have hzero : walkL d b = 0 := by omega
  have hle : walkK d 0 ≤ b := hzero ▸ walkK_walkL_le hd hb
  rw [walkK_zero] at hle
  linarith

/-- Specification of `walkL`: `b / 100 < walkK d (walkL d b) ≤ b`. -/
theorem walkL_spec {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) :
    b / 100 < walkK d (walkL d b) ∧ walkK d (walkL d b) ≤ b := by
  refine ⟨?_, walkK_walkL_le hd hb⟩
  have h1 : 1 ≤ walkL d b := one_le_walkL hd hb hbd
  have hlt : b < walkK d (walkL d b - 1) :=
    lt_walkK_of_lt_walkL hd hb (Nat.sub_lt h1 Nat.one_pos)
  have hsucc : walkK d (walkL d b) = walkK d (walkL d b - 1) / 100 := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, walkK_succ]
  linarith

/-- At level `L + 1`, `walkK d (walkL d b + 1) ≤ b / 100`. -/
theorem walkK_walkL_succ_le {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    walkK d (walkL d b + 1) ≤ b / 100 := by
  rw [walkK_succ]; linarith [walkK_walkL_le hd hb]

/-- Under `100000 ≤ d`, `250 * √d ≤ b`, and `b ≤ d`, we have `100 ≤ walkK d (walkL d b)`. -/
theorem hundred_le_walkK_walkL {d b : ℝ} (hd : 100000 ≤ d) (hb_low : 250 * √d ≤ b)
    (hbd : b ≤ d) : 100 ≤ walkK d (walkL d b) := by
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_low
  have hsqrt : (40 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) hd_pos.le).mpr (by linarith)
  linarith [(walkL_spec hd_pos hb_pos hbd).1]

/-- Discrepancy threshold parameter $b_\ell = b (\ell + 1)^2 5^{-\ell}$. -/
noncomputable def walkB (b : ℝ) (l : ℕ) : ℝ := b * ((l : ℝ) + 1) ^ 2 * (5 : ℝ)⁻¹ ^ l

/-- Definitional formula for `walkB`. -/
theorem walkB_def (b : ℝ) (l : ℕ) :
    walkB b l = b * ((l : ℝ) + 1) ^ 2 * (5 : ℝ)⁻¹ ^ l := by rfl

/-- `walkB b l` is nonnegative when `0 ≤ b`. -/
theorem walkB_nonneg {b : ℝ} (hb : 0 ≤ b) (l : ℕ) : 0 ≤ walkB b l := by
  rw [walkB_def]; positivity

/-- `walkB b l` is strictly positive when `0 < b`. -/
theorem walkB_pos {b : ℝ} (hb : 0 < b) (l : ℕ) : 0 < walkB b l := by
  rw [walkB_def]; positivity

/-- Medium/large row size threshold $H_\ell = 100 \cdot 2^\ell k_\ell$. -/
noncomputable def walkH (d : ℝ) (l : ℕ) : ℝ := 100 * (2 : ℝ) ^ l * walkK d l

/-- Definitional formula for `walkH`. -/
theorem walkH_def (d : ℝ) (l : ℕ) : walkH d l = 100 * (2 : ℝ) ^ l * walkK d l := by rfl

/-- `walkH d l` is nonnegative when `0 ≤ d`. -/
theorem walkH_nonneg {d : ℝ} (hd : 0 ≤ d) (l : ℕ) : 0 ≤ walkH d l := by
  rw [walkH_def]; have hk := walkK_nonneg hd l; positivity

/-- `walkH d l` is strictly positive when `0 < d`. -/
theorem walkH_pos {d : ℝ} (hd : 0 < d) (l : ℕ) : 0 < walkH d l := by
  rw [walkH_def]; have hk := walkK_pos hd l; positivity

/-- Expanded formula `walkH d l = 200 * d * (50 : ℝ)⁻¹ ^ l`. -/
theorem walkH_eq (d : ℝ) (l : ℕ) : walkH d l = 200 * d * (50 : ℝ)⁻¹ ^ l := by
  rw [walkH_def, walkK_def]
  calc 100 * (2 : ℝ) ^ l * (2 * d * (100 : ℝ)⁻¹ ^ l)
      = 200 * d * ((2 : ℝ) * (100 : ℝ)⁻¹) ^ l := by rw [mul_pow]; ring
    _ = 200 * d * (50 : ℝ)⁻¹ ^ l := by norm_num

/-- Quadratic potential coefficient $\beta_\ell = b_\ell / H_\ell$. -/
noncomputable def walkBeta (d b : ℝ) (l : ℕ) : ℝ := walkB b l / walkH d l

/-- Definitional formula for `walkBeta`. -/
theorem walkBeta_def (d b : ℝ) (l : ℕ) : walkBeta d b l = walkB b l / walkH d l := by rfl

/-- `walkBeta d b l` is nonnegative when `0 ≤ d` and `0 ≤ b`. -/
theorem walkBeta_nonneg {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (l : ℕ) :
    0 ≤ walkBeta d b l := by
  rw [walkBeta_def]; exact div_nonneg (walkB_nonneg hb l) (walkH_nonneg hd l)

/-- `walkBeta d b l` is strictly positive when `0 < d` and `0 < b`. -/
theorem walkBeta_pos {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (l : ℕ) :
    0 < walkBeta d b l := by
  rw [walkBeta_def]; exact div_pos (walkB_pos hb l) (walkH_pos hd l)

private theorem two_mul_sq_add_two_le_ten_pow (k : ℕ) :
    2 * ((k : ℝ) + 2) ^ 2 ≤ (10 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep : ((k : ℝ) + 3) ^ 2 ≤ 10 * ((k : ℝ) + 2) ^ 2 := by nlinarith
    calc 2 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2
        = 2 * ((k : ℝ) + 3) ^ 2 := by push_cast; ring
      _ ≤ 10 * (2 * ((k : ℝ) + 2) ^ 2) := by linarith
      _ ≤ 10 * (10 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (10 : ℝ) ^ (k + 1 + 1) := by rw [← pow_succ']

/-- For all active levels `l ≤ walkL d b`, `walkBeta d b l ≤ 1 / 2` (with `≤ 1 / 200` at
`l = 0`). -/
theorem walkBeta_le_half {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    {l : ℕ} (hl : l ≤ walkL d b) : walkBeta d b l ≤ 1 / 2 := by
  cases l with
  | zero =>
    rw [walkBeta_def, walkB_def, walkH_eq]
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero]
    rw [div_le_iff₀ (by positivity)]
    linarith
  | succ k =>
    have hK_le : walkK d (walkL d b) ≤ walkK d (k + 1) := walkK_antitone hd.le hl
    have hk_pos : 0 < walkK d (k + 1) := walkK_pos hd (k + 1)
    have hratio : b / (100 * walkK d (k + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(walkL_spec hd hb hbd).1]
    have hfactor : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 / (10 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 := two_mul_sq_add_two_le_ten_pow k
      push_cast; linarith
    have hprod : walkBeta d b (k + 1) =
        (b / (100 * walkK d (k + 1))) *
          ((((k + 1 : ℕ) : ℝ) + 1) ^ 2 / (10 : ℝ) ^ (k + 1)) := by
      rw [walkBeta_def, walkB_def, walkH_def]
      have h5 : (5 : ℝ)⁻¹ ^ (k + 1) = ((10 : ℝ) ^ (k + 1))⁻¹ * (2 : ℝ) ^ (k + 1) := by
        rw [← inv_pow, ← mul_pow]; norm_num
      rw [h5]
      field_simp [hk_pos.ne']
    rw [hprod]
    calc (b / (100 * walkK d (k + 1))) *
          ((((k + 1 : ℕ) : ℝ) + 1) ^ 2 / (10 : ℝ) ^ (k + 1))
        ≤ 1 * (1 / 2) := mul_le_mul hratio hfactor (by positivity) (by norm_num)
      _ = 1 / 2 := one_mul _

/-- Covariance multiplier $\alpha_\ell = 40 \cdot 2^\ell \max(1, k_\ell / b)$. -/
noncomputable def walkAlpha (d b : ℝ) (l : ℕ) : ℝ :=
  40 * (2 : ℝ) ^ l * max 1 (walkK d l / b)

/-- Definitional formula for `walkAlpha`. -/
theorem walkAlpha_def (d b : ℝ) (l : ℕ) :
    walkAlpha d b l = 40 * (2 : ℝ) ^ l * max 1 (walkK d l / b) := by rfl

/-- `walkAlpha d b l` is strictly positive for all `d, b, l`. -/
theorem walkAlpha_pos (d b : ℝ) (l : ℕ) : 0 < walkAlpha d b l := by
  rw [walkAlpha_def]
  have h1 : 0 < max (1 : ℝ) (walkK d l / b) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- Ratio bound `(walkK d l / b) / walkAlpha d b l ≤ 1 / (40 * 2 ^ l)`. -/
theorem walkK_div_b_div_walkAlpha_le {d b : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (l : ℕ) :
    (walkK d l / b) / walkAlpha d b l ≤ 1 / (40 * (2 : ℝ) ^ l) := by
  rw [walkAlpha_def]
  have hk_nonneg : 0 ≤ walkK d l / b := div_nonneg (walkK_nonneg hd l) hb.le
  have hmax_pos : 0 < max (1 : ℝ) (walkK d l / b) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc (walkK d l / b) / (40 * (2 : ℝ) ^ l * max 1 (walkK d l / b))
      ≤ max 1 (walkK d l / b) / (40 * (2 : ℝ) ^ l * max 1 (walkK d l / b)) :=
        div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = 1 / (40 * (2 : ℝ) ^ l) := by field_simp [hmax_pos.ne']

/-- Ratio bound `walkAlpha d b l / walkK d l ≤ 4000 * 2 ^ l / b` for `l ≤ walkL d b`. -/
theorem walkAlpha_div_walkK_le {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    {l : ℕ} (hl : l ≤ walkL d b) :
    walkAlpha d b l / walkK d l ≤ 4000 * (2 : ℝ) ^ l / b := by
  have hk_pos : 0 < walkK d l := walkK_pos hd l
  have hk_low : b / 100 < walkK d l :=
    lt_of_lt_of_le (walkL_spec hd hb hbd).1 (walkK_antitone hd.le hl)
  have hmax_le : max 1 (walkK d l / b) / walkK d l ≤ 100 / b := by
    rw [div_le_iff₀ hk_pos]
    refine max_le ?_ ?_
    · rw [div_mul_eq_mul_div, one_le_div hb]; linarith
    · rw [div_le_iff₀ hb]
      calc walkK d l
          ≤ walkK d l * 100 := le_mul_of_one_le_right hk_pos.le (by norm_num)
        _ = 100 / b * walkK d l * b := by field_simp [hb.ne']
  calc walkAlpha d b l / walkK d l
      = 40 * (2 : ℝ) ^ l * (max 1 (walkK d l / b) / walkK d l) := by rw [walkAlpha_def]; ring
    _ ≤ 40 * (2 : ℝ) ^ l * (100 / b) := mul_le_mul_of_nonneg_left hmax_le (by positivity)
    _ = 4000 * (2 : ℝ) ^ l / b := by ring

/-- Exponential scale parameter $\lambda_\ell = 10(\ell + 1) / b_\ell$. -/
noncomputable def expLambda (b : ℝ) (l : ℕ) : ℝ := 10 * ((l : ℝ) + 1) / walkB b l

/-- Definitional formula for `expLambda`. -/
theorem expLambda_def (b : ℝ) (l : ℕ) :
    expLambda b l = 10 * ((l : ℝ) + 1) / walkB b l := by rfl

/-- `expLambda b l` is nonnegative when `0 ≤ b`. -/
theorem expLambda_nonneg {b : ℝ} (hb : 0 ≤ b) (l : ℕ) : 0 ≤ expLambda b l := by
  rw [expLambda_def]; exact div_nonneg (by positivity) (walkB_nonneg hb l)

/-- `expLambda b l` is strictly positive when `0 < b`. -/
theorem expLambda_pos {b : ℝ} (hb : 0 < b) (l : ℕ) : 0 < expLambda b l := by
  rw [expLambda_def]; exact div_pos (by positivity) (walkB_pos hb l)

/-- Exponential cap inverse parameter $p_\ell = e^{-10(\ell + 1)}$. -/
noncomputable def expP (l : ℕ) : ℝ := Real.exp (-(10 * ((l : ℝ) + 1)))

/-- Definitional formula for `expP`. -/
theorem expP_def (l : ℕ) : expP l = Real.exp (-(10 * ((l : ℝ) + 1))) := by rfl

/-- `expP l` is strictly positive. -/
theorem expP_pos (l : ℕ) : 0 < expP l := by rw [expP_def]; exact Real.exp_pos _

/-- `expP l ≤ 1` for all `l`. -/
theorem expP_le_one (l : ℕ) : expP l ≤ 1 := by
  rw [expP_def, Real.exp_le_one_iff]
  linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]

/-- Power representation `expP l = Real.exp (-10) ^ (l + 1)`. -/
theorem expP_eq_pow (l : ℕ) : expP l = Real.exp (-10) ^ (l + 1) := by
  rw [expP_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Drift parameter $\theta_\ell = \beta_\ell / 24$. -/
noncomputable def expTheta (d b : ℝ) (l : ℕ) : ℝ := walkBeta d b l / 24

/-- Definitional formula for `expTheta`. -/
theorem expTheta_def (d b : ℝ) (l : ℕ) : expTheta d b l = walkBeta d b l / 24 := by rfl

/-- `expTheta d b l` is strictly positive when `0 < d` and `0 < b`. -/
theorem expTheta_pos {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (l : ℕ) : 0 < expTheta d b l := by
  rw [expTheta_def]; exact div_pos (walkBeta_pos hd hb l) (by norm_num)

private theorem sq_add_one_mul_inv_five_pow_le (l : ℕ) :
    ((l : ℝ) + 1) ^ 2 * (5 : ℝ)⁻¹ ^ l ≤ 3 * (2 : ℝ)⁻¹ ^ l := by
  have hmul : ((l : ℝ) + 1) ^ 2 * (2 : ℝ) ^ l ≤ 3 * (5 : ℝ) ^ l := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl
      · norm_num
      · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        have hstep : 2 * ((l : ℝ) + 2) ^ 2 ≤ 5 * ((l : ℝ) + 1) ^ 2 := by nlinarith
        calc (((l + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (l + 1)
            = (2 * ((l : ℝ) + 2) ^ 2) * (2 : ℝ) ^ l := by push_cast; rw [pow_succ]; ring
          _ ≤ (5 * ((l : ℝ) + 1) ^ 2) * (2 : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = 5 * (((l : ℝ) + 1) ^ 2 * (2 : ℝ) ^ l) := by ring
          _ ≤ 5 * (3 * (5 : ℝ) ^ l) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 3 * (5 : ℝ) ^ (l + 1) := by rw [pow_succ]; ring
  rw [inv_pow, inv_pow]
  have h5 : (0 : ℝ) < (5 : ℝ) ^ l := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  calc ((l : ℝ) + 1) ^ 2 * ((5 : ℝ) ^ l)⁻¹
      = (((l : ℝ) + 1) ^ 2 * (2 : ℝ) ^ l) * ((5 : ℝ) ^ l)⁻¹ * ((2 : ℝ) ^ l)⁻¹ := by
        field_simp [h2.ne', h5.ne']
    _ ≤ (3 * (5 : ℝ) ^ l) * ((5 : ℝ) ^ l)⁻¹ * ((2 : ℝ) ^ l)⁻¹ := by
        gcongr
    _ = 3 * ((2 : ℝ) ^ l)⁻¹ := by field_simp [h2.ne', h5.ne']

private theorem sum_inv_two_pow_le (N : ℕ) :
    ∑ l ∈ Finset.range N, (2 : ℝ)⁻¹ ^ l ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
  norm_num; linarith

/-- Sum of `walkB b l` over `l ≤ walkL d b` is at most `6 * b`. -/
theorem sum_walkB_le {d b : ℝ} (hb : 0 ≤ b) :
    ∑ l ∈ Finset.range (walkL d b + 1), walkB b l ≤ 6 * b := by
  calc ∑ l ∈ Finset.range (walkL d b + 1), walkB b l
      = b * ∑ l ∈ Finset.range (walkL d b + 1), ((l : ℝ) + 1) ^ 2 * (5 : ℝ)⁻¹ ^ l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by rw [walkB_def]; ring
    _ ≤ b * ∑ l ∈ Finset.range (walkL d b + 1), (3 * (2 : ℝ)⁻¹ ^ l) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ sq_add_one_mul_inv_five_pow_le l) hb
    _ = 3 * b * ∑ l ∈ Finset.range (walkL d b + 1), (2 : ℝ)⁻¹ ^ l := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 3 * b * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le _) (by positivity)
    _ = 6 * b := by ring

/-- Sum of `√(walkH d l)` over `l ≤ walkL d b` is at most `20 * √(2 * d)`. -/
theorem sum_sqrt_walkH_le {d b : ℝ} (hd : 0 ≤ d) :
    ∑ l ∈ Finset.range (walkL d b + 1), √(walkH d l) ≤ 20 * √(2 * d) := by
  have hterm : ∀ l : ℕ, √(walkH d l) ≤ 10 * √(2 * d) * (2 : ℝ)⁻¹ ^ l := by
    intro l
    have hH_le : walkH d l ≤ (10 * √(2 * d) * (2 : ℝ)⁻¹ ^ l) ^ 2 := by
      rw [walkH_eq]
      have hsq : (10 * √(2 * d) * (2 : ℝ)⁻¹ ^ l) ^ 2 = 100 * (2 * d) * (4 : ℝ)⁻¹ ^ l := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have h24 : ((2 : ℝ)⁻¹ ^ l) ^ 2 = (4 : ℝ)⁻¹ ^ l := by
          rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
        rw [h24]; ring
      rw [hsq]
      have h50 : (50 : ℝ)⁻¹ ^ l ≤ (4 : ℝ)⁻¹ ^ l :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) l
      calc 200 * d * (50 : ℝ)⁻¹ ^ l = 100 * (2 * d) * (50 : ℝ)⁻¹ ^ l := by ring
        _ ≤ 100 * (2 * d) * (4 : ℝ)⁻¹ ^ l := mul_le_mul_of_nonneg_left h50 (by linarith)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hH_le⟩
  calc ∑ l ∈ Finset.range (walkL d b + 1), √(walkH d l)
      ≤ ∑ l ∈ Finset.range (walkL d b + 1), (10 * √(2 * d) * (2 : ℝ)⁻¹ ^ l) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 10 * √(2 * d) * ∑ l ∈ Finset.range (walkL d b + 1), (2 : ℝ)⁻¹ ^ l := by
        rw [← Finset.mul_sum]
    _ ≤ 10 * √(2 * d) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_two_pow_le _) (by positivity)
    _ = 20 * √(2 * d) := by ring

/-- Product identity `expLambda b l * walkB b l = 10 * (l + 1)` when `0 < b`. -/
theorem expLambda_mul_walkB {b : ℝ} (hb : 0 < b) (l : ℕ) :
    expLambda b l * walkB b l = 10 * ((l : ℝ) + 1) := by
  rw [expLambda_def]; exact div_mul_cancel₀ _ (walkB_pos hb l).ne'

/-- Under `0 < d` and `250 * √d ≤ b`, we have `expLambda b l * √(walkH d l) ≤ 1`. -/
theorem expLambda_mul_sqrt_walkH_le {d b : ℝ} (hd : 0 < d) (hb_low : 250 * √d ≤ b) (l : ℕ) :
    expLambda b l * √(walkH d l) ≤ 1 := by
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd)) hb_low
  have hnonneg : 0 ≤ expLambda b l * √(walkH d l) :=
    mul_nonneg (expLambda_nonneg hb_pos.le l) (Real.sqrt_nonneg _)
  have hb_sq : 62500 * d ≤ b ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hb_low 2
    rw [mul_pow, Real.sq_sqrt hd.le] at h1; linarith
  have hsq : (expLambda b l * √(walkH d l)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (walkH_nonneg hd.le l), expLambda_def, walkB_def, walkH_eq]
    have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
    have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
    have h5 : ((5 : ℝ) ^ l) ^ 2 = (25 : ℝ) ^ l := by
      rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
    have h50 : (50 : ℝ) ^ l = (25 : ℝ) ^ l * (2 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have hlne : ((l : ℝ) + 1) ≠ 0 := by linarith
    have hprod_eq : (10 * ((l : ℝ) + 1) / (b * ((l : ℝ) + 1) ^ 2 * (5 : ℝ)⁻¹ ^ l)) ^ 2 *
        (200 * d * (50 : ℝ)⁻¹ ^ l) =
        (20000 * d / b ^ 2) / (((l : ℝ) + 1) ^ 2 * (2 : ℝ) ^ l) := by
      rw [inv_pow, inv_pow, h50]
      field_simp [hb_pos.ne', hlne]
      rw [h5]; ring
    rw [hprod_eq, div_le_one (by positivity)]
    have hfrac : 20000 * d / b ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hb_pos 2)]; linarith
    have hden : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 * (2 : ℝ) ^ l := by
      nlinarith [sq_nonneg ((l : ℝ) + 1)]
    exact hfrac.trans hden
  nlinarith

private theorem nat_add_one_le_two_pow (l : ℕ) : (l : ℝ) + 1 ≤ (2 : ℝ) ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih => push_cast; rw [pow_succ']; linarith

/-- Under `100000 ≤ d`, `250 * √d ≤ b`, `b ≤ d`, and `l ≤ walkL d b`,
`expLambda b l * walkBeta d b l ≤ 1 / 1000`. -/
theorem expLambda_mul_walkBeta_le {d b : ℝ} (hd : 100000 ≤ d) (hb_low : 250 * √d ≤ b)
    (hbd : b ≤ d) {l : ℕ} (hl : l ≤ walkL d b) :
    expLambda b l * walkBeta d b l ≤ 1 / 1000 := by
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_low
  have hk_low : 100 ≤ walkK d l :=
    (hundred_le_walkK_walkL hd hb_low hbd).trans (walkK_antitone hd_pos.le hl)
  have hB_pos : 0 < walkB b l := walkB_pos hb_pos l
  have hH_pos : 0 < walkH d l := walkH_pos hd_pos l
  have hmul : expLambda b l * walkBeta d b l =
      10 * ((l : ℝ) + 1) / (100 * (2 : ℝ) ^ l * walkK d l) := by
    rw [expLambda_def, walkBeta_def, walkH_def]; field_simp [hB_pos.ne', hH_pos.ne']
  rw [hmul, div_le_iff₀ (by positivity)]
  calc 10 * ((l : ℝ) + 1) ≤ 10 * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_left (nat_add_one_le_two_pow l) (by norm_num)
    _ = (1 / 1000) * (100 * (2 : ℝ) ^ l * 100) := by ring
    _ ≤ (1 / 1000) * (100 * (2 : ℝ) ^ l * walkK d l) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_low (by positivity)) (by norm_num)

/-- Under `0 < d` and `250 * √d ≤ b`, we have `expLambda b l / expTheta d b l ≤ 1`. -/
theorem expLambda_div_expTheta_le_one {d b : ℝ} (hd : 0 < d) (hb_low : 250 * √d ≤ b) (l : ℕ) :
    expLambda b l / expTheta d b l ≤ 1 := by
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd)) hb_low
  have hb_sq : 62500 * d ≤ b ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hb_low 2
    rw [mul_pow, Real.sq_sqrt hd.le] at h1; linarith
  have heq : expLambda b l / expTheta d b l =
      (48000 * d / b ^ 2) / (((l : ℝ) + 1) ^ 3 * (2 : ℝ) ^ l) := by
    rw [expLambda_def, expTheta_def, walkBeta_def, walkB_def, walkH_eq, inv_pow, inv_pow]
    have hlne : ((l : ℝ) + 1) ≠ 0 := by linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
    have h5 : ((5 : ℝ) ^ l) ^ 2 = (25 : ℝ) ^ l := by
      rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
    have h50 : (50 : ℝ) ^ l = (25 : ℝ) ^ l * (2 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    rw [h50]
    field_simp [hb_pos.ne', hlne]
    rw [h5]; ring
  rw [heq, div_le_one (by positivity)]
  have hfrac : 48000 * d / b ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hb_pos 2)]; linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
  have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hc : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := one_le_pow₀ hl1
  exact hfrac.trans (by nlinarith)

/-- Logarithmic upper bound on `walkL d b`: `((walkL d b : ℝ) + 1) ≤ Real.log (2 * d) + 2`
whenever `1 ≤ d` and `1 ≤ b`. -/
theorem walkL_le_log {d b : ℝ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    (walkL d b : ℝ) + 1 ≤ Real.log (2 * d) + 2 := by
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_pos : 0 ≤ Real.log (2 * d) := (Real.log_pos (by linarith)).le
  rcases Nat.eq_zero_or_pos (walkL d b) with h0 | hpos
  · rw [h0]; norm_num; linarith
  · have hlt : b < walkK d (walkL d b - 1) :=
      lt_walkK_of_lt_walkL hd_pos hb_pos (Nat.sub_lt hpos Nat.one_pos)
    rw [walkK_def, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at hlt
    have hpow_lt : (100 : ℝ) ^ (walkL d b - 1) < 2 * d := by
      have h1 : (100 : ℝ) ^ (walkL d b - 1) ≤ b * (100 : ℝ) ^ (walkL d b - 1) :=
        le_mul_of_one_le_left (by positivity) hb
      linarith
    have hlog_pow : ((walkL d b - 1 : ℕ) : ℝ) * Real.log 100 ≤ Real.log (2 * d) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_lt.le
    have h4_le : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hexp4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [hexp4]
      have hpow : Real.exp 1 ^ 4 < (3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    have hm1 : (0 : ℝ) ≤ ((walkL d b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcast : (walkL d b : ℝ) = ((walkL d b - 1 : ℕ) : ℝ) + 1 := by
      have hsub : (walkL d b - 1) + 1 = walkL d b := Nat.sub_add_cancel hpos
      exact_mod_cast hsub.symm
    have h4mul : 4 * ((walkL d b - 1 : ℕ) : ℝ) ≤ ((walkL d b - 1 : ℕ) : ℝ) * Real.log 100 := by
      nlinarith
    rw [hcast]; linarith

/-- Under `100000 ≤ d` and `250 * √d ≤ b`, we have `(walkL d b : ℝ) + 1 ≤ 2 * Real.log (2 * d)`.
-/
theorem walkL_add_one_le_two_mul_log {d b : ℝ} (hd : 100000 ≤ d) (hb_low : 250 * √d ≤ b) :
    (walkL d b : ℝ) + 1 ≤ 2 * Real.log (2 * d) := by
  have hd1 : 1 ≤ d := by linarith
  have hsqrt : (1 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hb1 : 1 ≤ b := by linarith
  have hlog2 : 2 ≤ Real.log (2 * d) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [hexp2]
    have hpow : Real.exp 1 ^ 2 < (3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
  linarith [walkL_le_log hd1 hb1]

/-- Initial potential normalization bound:
`∑ l ∈ Finset.range (walkL d b + 1), (2 * d / walkK d l) * expP l < 1 / 1000`. -/
theorem sum_walkD_div_walkK_mul_expP_lt {d b : ℝ} (hd : 0 < d) :
    ∑ l ∈ Finset.range (walkL d b + 1), (2 * d / walkK d l) * expP l < 1 / 1000 := by
  have hexp10 : (9000 : ℝ) < Real.exp 10 := by
    have h1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 10 ≠ 0)
    have hexp_eq : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp_eq]; linarith [show (9000 : ℝ) < (5 / 2 : ℝ) ^ 10 by norm_num]
  have hexp_neg10 : Real.exp (-10) < 1 / 9000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]; linarith
  have h100_le : 100 * Real.exp (-10) ≤ (2 : ℝ)⁻¹ := by linarith
  have hterm : ∀ l : ℕ,
      (2 * d / walkK d l) * expP l = Real.exp (-10) * (100 * Real.exp (-10)) ^ l := by
    intro l
    rw [walkK_def, expP_eq_pow, pow_succ', mul_pow, inv_pow]
    have h100ne : (100 : ℝ)⁻¹ ^ l ≠ 0 := by positivity
    rw [inv_pow] at h100ne
    field_simp [hd.ne', h100ne]
  have hsum : ∑ l ∈ Finset.range (walkL d b + 1), (2 * d / walkK d l) * expP l ≤
      Real.exp (-10) * 2 := by
    calc ∑ l ∈ Finset.range (walkL d b + 1), (2 * d / walkK d l) * expP l
        = Real.exp (-10) *
            ∑ l ∈ Finset.range (walkL d b + 1), (100 * Real.exp (-10)) ^ l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ hterm l
      _ ≤ Real.exp (-10) * ∑ l ∈ Finset.range (walkL d b + 1), (2 : ℝ)⁻¹ ^ l :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
            pow_le_pow_left₀ (by positivity) h100_le l) (Real.exp_pos (-10)).le
      _ ≤ Real.exp (-10) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_le _) (Real.exp_pos (-10)).le
  linarith

end WalkParameters

/-! ### Walk State, Row Classifications, Potentials, Gradients, and Invariant -/

section WalkStateAndPotential

/-- State of the Bansal--Jiang partial-rounding random walk: current fractional vector `x`,
alive coordinate set `alive`, exceptional frozen column set `frozenB`, row levels `level`,
and recorded baseline row sums `recSum`. -/
@[ext]
structure WalkState (m n : ℕ) where
  /-- Current fractional vector $x \in [-1, 1]^n$. -/
  x : Fin n → ℝ
  /-- Set of active (unfrozen) column coordinates $S \subseteq \{0, \dots, n-1\}$. -/
  alive : Finset (Fin n)
  /-- Set of exceptional columns $B$ frozen due to high-level column-budget violations. -/
  frozenB : Finset (Fin n)
  /-- Current discrepancy level $\ell_i \in \{0, \dots, L+1\}$ for each signed row $i$. -/
  level : Fin (2 * m) → ℕ
  /-- Recorded baseline row sum $c_i$ when row $i$ entered its current medium level. -/
  recSum : Fin (2 * m) → ℝ

/-- Active row size $s_i(S) = \sum_{j \in S} |a_{ij}|$. -/
noncomputable def rowSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin (2 * m)) : ℝ := ∑ j ∈ S, |signedRows A i j|

/-- Definitional formula for `rowSize`. -/
theorem rowSize_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin (2 * m)) :
    rowSize A S i = ∑ j ∈ S, |signedRows A i j| := by rfl

/-- `rowSize` over the empty column set is zero. -/
@[simp]
theorem rowSize_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (2 * m)) :
    rowSize A ∅ i = 0 := by simp [rowSize_def]

/-- `rowSize` is always nonnegative. -/
theorem rowSize_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin (2 * m)) : 0 ≤ rowSize A S i := by
  rw [rowSize_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `rowSize` is monotone with respect to inclusion of alive column sets. -/
theorem rowSize_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂) (i : Fin (2 * m)) :
    rowSize A S₁ i ≤ rowSize A S₂ i := by
  rw [rowSize_def, rowSize_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ abs_nonneg _

/-- Double-counting identity exchanging sums over rows `I` and columns `S`. -/
theorem sum_rowSize_eq_sum_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin (2 * m))) (S : Finset (Fin n)) :
    ∑ i ∈ I, rowSize A S i = ∑ j ∈ S, ∑ i ∈ I, |signedRows A i j| := by
  simp_rw [rowSize_def]; exact Finset.sum_comm

/-- When all entries of `A` lie in `[-1, 1]`, $\sum_{j \in S} a_{ij}^2 \le s_i(S)$. -/
theorem sum_sq_le_rowSize {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (S : Finset (Fin n)) (i : Fin (2 * m)) :
    ∑ j ∈ S, (signedRows A i j) ^ 2 ≤ rowSize A S i := by
  rw [rowSize_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have habs : |signedRows A i j| ≤ 1 := abs_signedRows_le_one hA i j
  rw [← sq_abs (signedRows A i j)]
  nlinarith [abs_nonneg (signedRows A i j)]

/-- Row-sum difference across vectors agreeing outside `S` and bounded in `[-1, 1]` is at most
`2 * rowSize A S i`. -/
theorem rowSum_sub_le_two_mul_rowSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) {x y : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1) (hagree : ∀ j ∉ S, x j = y j)
    (i : Fin (2 * m)) :
    (∑ j : Fin n, signedRows A i j * x j) - (∑ j : Fin n, signedRows A i j * y j) ≤
      2 * rowSize A S i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hsub : (∑ j : Fin n, signedRows A i j * (x j - y j)) =
      ∑ j ∈ S, signedRows A i j * (x j - y j) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hzero : ∑ j ∈ Finset.univ \ S, signedRows A i j * (x j - y j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hagree j (Finset.mem_sdiff.mp hj).2, sub_self, mul_zero]
    rw [hzero, zero_add]
  rw [hsub, rowSize_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc signedRows A i j * (x j - y j)
      ≤ |signedRows A i j * (x j - y j)| := le_abs_self _
    _ = |signedRows A i j| * |x j - y j| := abs_mul _ _
    _ ≤ |signedRows A i j| * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |x j - y j| ≤ |x j| + |y j| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hx j) (hy j)
          _ = 2 := by norm_num
    _ = 2 * |signedRows A i j| := by ring

/-- Medium rows $\mathcal{M}_\ell$ at level `l ≤ walkL d b` (`b < s_i(S) ≤ H_l`). -/
noncomputable def mediumRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (l : ℕ) : Finset (Fin (2 * m)) := by
  classical
  exact Finset.univ.filter fun i ↦
    st.level i = l ∧ l ≤ walkL d b ∧ b < rowSize A st.alive i ∧ rowSize A st.alive i ≤ walkH d l

/-- Definitional formula for `mediumRows`. -/
theorem mediumRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (l : ℕ)
    [DecidablePred fun i : Fin (2 * m) ↦
      st.level i = l ∧ l ≤ walkL d b ∧ b < rowSize A st.alive i ∧
        rowSize A st.alive i ≤ walkH d l] :
    mediumRows A d b st l =
      Finset.univ.filter fun i ↦
        st.level i = l ∧ l ≤ walkL d b ∧ b < rowSize A st.alive i ∧
          rowSize A st.alive i ≤ walkH d l := by
  dsimp [mediumRows]; congr!

/-- Membership characterization for `mediumRows`. -/
@[simp]
theorem mem_mediumRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (l : ℕ) (i : Fin (2 * m)) :
    i ∈ mediumRows A d b st l ↔
      st.level i = l ∧ l ≤ walkL d b ∧ b < rowSize A st.alive i ∧
        rowSize A st.alive i ≤ walkH d l := by
  classical rw [mediumRows_def]; simp

/-- Large rows $\mathcal{H}$ (`st.level i ≤ walkL d b` and `H_{st.level i} < s_i(S)`). -/
noncomputable def largeRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : ℝ) (b : ℝ) (st : WalkState m n) : Finset (Fin (2 * m)) := by
  classical
  exact Finset.univ.filter fun i ↦
    st.level i ≤ walkL d b ∧ walkH d (st.level i) < rowSize A st.alive i

/-- Definitional formula for `largeRows`. -/
theorem largeRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n)
    [DecidablePred fun i : Fin (2 * m) ↦
      st.level i ≤ walkL d b ∧ walkH d (st.level i) < rowSize A st.alive i] :
    largeRows A d b st =
      Finset.univ.filter fun i ↦
        st.level i ≤ walkL d b ∧ walkH d (st.level i) < rowSize A st.alive i := by
  dsimp [largeRows]; congr!

/-- Membership characterization for `largeRows`. -/
@[simp]
theorem mem_largeRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) :
    i ∈ largeRows A d b st ↔
      st.level i ≤ walkL d b ∧ walkH d (st.level i) < rowSize A st.alive i := by
  classical rw [largeRows_def]; simp

/-- Terminal rows $\mathcal{T}$ at final level `walkL d b + 1` with `b < s_i(S)`. -/
noncomputable def terminalRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) : Finset (Fin (2 * m)) := by
  classical
  exact Finset.univ.filter fun i ↦ st.level i = walkL d b + 1 ∧ b < rowSize A st.alive i

/-- Definitional formula for `terminalRows`. -/
theorem terminalRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n)
    [DecidablePred fun i : Fin (2 * m) ↦
      st.level i = walkL d b + 1 ∧ b < rowSize A st.alive i] :
    terminalRows A d b st =
      Finset.univ.filter fun i ↦
        st.level i = walkL d b + 1 ∧ b < rowSize A st.alive i := by
  dsimp [terminalRows]; congr!

/-- Membership characterization for `terminalRows`. -/
@[simp]
theorem mem_terminalRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) :
    i ∈ terminalRows A d b st ↔
      st.level i = walkL d b + 1 ∧ b < rowSize A st.alive i := by
  classical rw [terminalRows_def]; simp

/-- `mediumRows` at different levels are disjoint. -/
theorem disjoint_mediumRows_of_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    Disjoint (mediumRows A d b st l₁) (mediumRows A d b st l₂) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [mem_mediumRows_iff] at hi1 hi2; exact hne (hi1.1.symm.trans hi2.1)

/-- `mediumRows` and `largeRows` are disjoint. -/
theorem disjoint_mediumRows_largeRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (l : ℕ) :
    Disjoint (mediumRows A d b st l) (largeRows A d b st) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [mem_mediumRows_iff] at hi1; rw [mem_largeRows_iff] at hi2
  linarith [hi1.1 ▸ hi2.2, hi1.2.2.2]

/-- `mediumRows` and `terminalRows` are disjoint. -/
theorem disjoint_mediumRows_terminalRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (l : ℕ) :
    Disjoint (mediumRows A d b st l) (terminalRows A d b st) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [mem_mediumRows_iff] at hi1; rw [mem_terminalRows_iff] at hi2; omega

/-- `largeRows` and `terminalRows` are disjoint. -/
theorem disjoint_largeRows_terminalRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) :
    Disjoint (largeRows A d b st) (terminalRows A d b st) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [mem_largeRows_iff] at hi1; rw [mem_terminalRows_iff] at hi2; omega

/-- Quadratically corrected row potential
$Y_i = \langle a_i, x \rangle - c_i + \beta_{\min(\ell_i, L)} \sum_{j \in S} a_{ij}^2(1-x_j^2)$.
-/
noncomputable def rowPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) : ℝ :=
  (∑ j : Fin n, signedRows A i j * st.x j) - st.recSum i +
    walkBeta d b (min (st.level i) (walkL d b)) *
      ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j) ^ 2)

/-- Definitional formula for `rowPotential`. -/
theorem rowPotential_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) :
    rowPotential A d b st i =
      (∑ j : Fin n, signedRows A i j * st.x j) - st.recSum i +
        walkBeta d b (min (st.level i) (walkL d b)) *
          ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j) ^ 2) := by rfl

/-- Gradient $u_i$ of `rowPotential` extended by zero outside `st.alive`. -/
noncomputable def rowGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) (j : Fin n) : ℝ :=
  if j ∈ st.alive then
    signedRows A i j -
      2 * walkBeta d b (min (st.level i) (walkL d b)) * (signedRows A i j) ^ 2 * st.x j
  else 0

/-- Unapplied definitional formula for `rowGrad A d b st i`. -/
theorem rowGrad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) :
    rowGrad A d b st i = fun j ↦
      if j ∈ st.alive then
        signedRows A i j -
          2 * walkBeta d b (min (st.level i) (walkL d b)) * (signedRows A i j) ^ 2 * st.x j
      else 0 := by rfl

/-- Entry evaluation for `rowGrad`. -/
@[simp]
theorem rowGrad_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (st : WalkState m n) (i : Fin (2 * m)) (j : Fin n) :
    rowGrad A d b st i j =
      if j ∈ st.alive then
        signedRows A i j -
          2 * walkBeta d b (min (st.level i) (walkL d b)) * (signedRows A i j) ^ 2 * st.x j
      else 0 := by rfl

/-- Exact Taylor step identity for `rowPotential` along a step `v` supported on `st.alive`. -/
theorem rowPotential_add_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) {v : Fin n → ℝ}
    (hv : ∀ j ∉ st.alive, v j = 0) (i : Fin (2 * m)) :
    rowPotential A d b { st with x := st.x + eps • v } i - rowPotential A d b st i =
      eps * (rowGrad A d b st i ⬝ᵥ v) -
        walkBeta d b (min (st.level i) (walkL d b)) * eps ^ 2 *
          ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 := by
  rw [rowPotential_def, rowPotential_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set β : ℝ := walkBeta d b (min (st.level i) (walkL d b))
  have hlin : (∑ j : Fin n, signedRows A i j * (st.x j + eps * v j)) -
      (∑ j : Fin n, signedRows A i j * st.x j) =
      eps * ∑ j ∈ st.alive, signedRows A i j * v j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff (Finset.subset_univ st.alive)]
    have hzero : ∑ j ∈ Finset.univ \ st.alive,
        (signedRows A i j * (st.x j + eps * v j) - signedRows A i j * st.x j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hv j (Finset.mem_sdiff.mp hj).2]; ring
    rw [hzero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : β * (∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j + eps * v j) ^ 2)) -
      β * (∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j) ^ 2)) =
      eps * ∑ j ∈ st.alive, (-(2 * β * (signedRows A i j) ^ 2 * st.x j)) * v j -
        β * eps ^ 2 * ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : rowGrad A d b st i ⬝ᵥ v =
      ∑ j ∈ st.alive,
        (signedRows A i j - 2 * β * (signedRows A i j) ^ 2 * st.x j) * v j := by
    simp only [dotProduct]
    rw [← Finset.sum_sdiff (Finset.subset_univ st.alive)]
    have hzero : ∑ j ∈ Finset.univ \ st.alive, rowGrad A d b st i j * v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [rowGrad_apply, (Finset.mem_sdiff.mp hj).2]
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [rowGrad_apply, hj, β]
  have hgrad : eps * (rowGrad A d b st i ⬝ᵥ v) =
      eps * (∑ j ∈ st.alive, signedRows A i j * v j) +
        eps * ∑ j ∈ st.alive, (-(2 * β * (signedRows A i j) ^ 2 * st.x j)) * v j := by
    rw [hdot, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Shrinking `st.alive` does not increase `rowPotential` when `|st.x j| ≤ 1`, `0 ≤ d`, and
`0 ≤ b`. -/
theorem rowPotential_mono_alive {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (st : WalkState m n)
    (hx : ∀ j, |st.x j| ≤ 1) {S' : Finset (Fin n)} (hS : S' ⊆ st.alive) (i : Fin (2 * m)) :
    rowPotential A d b { st with alive := S' } i ≤ rowPotential A d b st i := by
  rw [rowPotential_def, rowPotential_def]
  dsimp only
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (walkBeta_nonneg hd hb _))
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ ↦ ?_
  have hsq : (st.x j) ^ 2 ≤ 1 := by
    rw [← sq_abs (st.x j)]; nlinarith [hx j, abs_nonneg (st.x j)]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq)

/-- Row sum minus baseline `recSum` is bounded above by `rowPotential`. -/
theorem rowSum_sub_recSum_le_rowPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (st : WalkState m n)
    (hx : ∀ j, |st.x j| ≤ 1) (i : Fin (2 * m)) :
    (∑ j : Fin n, signedRows A i j * st.x j) - st.recSum i ≤ rowPotential A d b st i := by
  rw [rowPotential_def]
  refine le_add_of_nonneg_right (mul_nonneg (walkBeta_nonneg hd hb _) ?_)
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hsq : (st.x j) ^ 2 ≤ 1 := by
    rw [← sq_abs (st.x j)]; nlinarith [hx j, abs_nonneg (st.x j)]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq)

/-- Entry potential bound: if `recSum i = ∑ j, signedRows A i j * st.x j`, `st.level i = l`,
`l ≤ walkL d b`, and `rowSize A st.alive i ≤ walkH d l`, then `rowPotential A d b st i ≤ walkB b l`.
-/
theorem rowPotential_le_walkB_of_recSum_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) {st : WalkState m n} {i : Fin (2 * m)} {l : ℕ}
    (hA : ∀ r c, |A r c| ≤ 1) (hl : st.level i = l) (hlL : l ≤ walkL d b)
    (hsize : rowSize A st.alive i ≤ walkH d l)
    (hrec : st.recSum i = ∑ j : Fin n, signedRows A i j * st.x j) :
    rowPotential A d b st i ≤ walkB b l := by
  rw [rowPotential_def, hrec, sub_self, zero_add, hl, min_eq_left hlL]
  have hsum : ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j) ^ 2) ≤
      rowSize A st.alive i := by
    calc ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j) ^ 2)
        ≤ ∑ j ∈ st.alive, (signedRows A i j) ^ 2 := Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg (st.x j)])
      _ ≤ rowSize A st.alive i := sum_sq_le_rowSize hA st.alive i
  have hβ := walkBeta_nonneg hd.le hb l
  calc walkBeta d b l * ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (1 - (st.x j) ^ 2)
      ≤ walkBeta d b l * rowSize A st.alive i := mul_le_mul_of_nonneg_left hsum hβ
    _ ≤ walkBeta d b l * walkH d l := mul_le_mul_of_nonneg_left hsize hβ
    _ = walkB b l := by rw [walkBeta_def]; exact div_mul_cancel₀ _ (walkH_pos hd l).ne'

/-- Pointwise gradient bound `|rowGrad A d b st i j| ≤ 2 * |signedRows A i j|`. -/
theorem abs_rowGrad_le_two_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hx : ∀ j, |st.x j| ≤ 1)
    (i : Fin (2 * m)) (j : Fin n) :
    |rowGrad A d b st i j| ≤ 2 * |signedRows A i j| := by
  rw [rowGrad_apply]
  split_ifs with hj
  · have hβ0 : 0 ≤ walkBeta d b (min (st.level i) (walkL d b)) :=
      walkBeta_nonneg hd.le hb.le _
    have hβ1 : walkBeta d b (min (st.level i) (walkL d b)) ≤ 1 / 2 :=
      walkBeta_le_half hd hb hbd (min_le_right _ _)
    have ha : |signedRows A i j| ≤ 1 := abs_signedRows_le_one hA i j
    have ha_sq : |signedRows A i j| ^ 2 ≤ |signedRows A i j| := by
      nlinarith [abs_nonneg (signedRows A i j)]
    have hxj : |st.x j| ≤ 1 := hx j
    calc |signedRows A i j -
            2 * walkBeta d b (min (st.level i) (walkL d b)) * (signedRows A i j) ^ 2 * st.x j|
        ≤ |signedRows A i j| +
            |2 * walkBeta d b (min (st.level i) (walkL d b)) * (signedRows A i j) ^ 2 * st.x j| :=
          abs_sub _ _
      _ = |signedRows A i j| +
            (2 * walkBeta d b (min (st.level i) (walkL d b))) * |signedRows A i j| ^ 2 *
              |st.x j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hβ0, abs_pow]
      _ ≤ |signedRows A i j| + 1 * |signedRows A i j| * 1 := by
          refine add_le_add le_rfl ?_
          refine mul_le_mul (mul_le_mul (by linarith) ha_sq (sq_nonneg _) (by norm_num))
            hxj (abs_nonneg _) (by positivity)
      _ = 2 * |signedRows A i j| := by ring
  · rw [abs_zero]; exact mul_nonneg (by norm_num) (abs_nonneg _)

/-- Squared $\ell_2$ gradient bound `∑ j ∈ st.alive, (rowGrad A d b st i j) ^ 2 ≤ 4 * walkH d l`
whenever `rowSize A st.alive i ≤ walkH d l`. -/
theorem norm_sq_rowGrad_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hx : ∀ j, |st.x j| ≤ 1) {i : Fin (2 * m)} {l : ℕ}
    (hsize : rowSize A st.alive i ≤ walkH d l) :
    ∑ j ∈ st.alive, (rowGrad A d b st i j) ^ 2 ≤ 4 * walkH d l := by
  calc ∑ j ∈ st.alive, (rowGrad A d b st i j) ^ 2
      ≤ ∑ j ∈ st.alive, (2 * |signedRows A i j|) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs (rowGrad A d b st i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_rowGrad_le_two_mul hd hb hbd hA hx i j) 2
    _ = 4 * ∑ j ∈ st.alive, (signedRows A i j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]; ring
    _ ≤ 4 * rowSize A st.alive i :=
        mul_le_mul_of_nonneg_left (sum_sq_le_rowSize hA _ _) (by norm_num)
    _ ≤ 4 * walkH d l := mul_le_mul_of_nonneg_left hsize (by norm_num)

/-- Dot-product Cauchy--Schwarz bound `|rowGrad A d b st i ⬝ᵥ v| ≤ 2 * √(walkH d l)` for any
vector `v` with `v ⬝ᵥ v ≤ 1` when `rowSize A st.alive i ≤ walkH d l`. -/
theorem abs_dotProduct_rowGrad_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hx : ∀ j, |st.x j| ≤ 1) {i : Fin (2 * m)} {l : ℕ}
    (hsize : rowSize A st.alive i ≤ walkH d l) {v : Fin n → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    |rowGrad A d b st i ⬝ᵥ v| ≤ 2 * √(walkH d l) := by
  have hcs : (rowGrad A d b st i ⬝ᵥ v) ^ 2 ≤
      (∑ j : Fin n, (rowGrad A d b st i j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (rowGrad A d b st i) v
  have hsum_grad : ∑ j : Fin n, (rowGrad A d b st i j) ^ 2 =
      ∑ j ∈ st.alive, (rowGrad A d b st i j) ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ st.alive)]
    have hzero : ∑ j ∈ Finset.univ \ st.alive, (rowGrad A d b st i j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [rowGrad_apply, (Finset.mem_sdiff.mp hj).2]
    rw [hzero, zero_add]
  have hsum_v : ∑ j : Fin n, (v j) ^ 2 = v ⬝ᵥ v := by simp only [dotProduct, sq]
  have hv_nonneg : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
  have hsq_le : (rowGrad A d b st i ⬝ᵥ v) ^ 2 ≤ (2 * √(walkH d l)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (walkH_nonneg hd.le l)]
    calc (rowGrad A d b st i ⬝ᵥ v) ^ 2
        ≤ (∑ j ∈ st.alive, (rowGrad A d b st i j) ^ 2) * (v ⬝ᵥ v) := by
          rwa [← hsum_grad, ← hsum_v]
      _ ≤ (4 * walkH d l) * 1 :=
          mul_le_mul (norm_sq_rowGrad_le hd hb hbd hA hx hsize) hv hv_nonneg
            (mul_nonneg (by norm_num) (walkH_nonneg hd.le l))
      _ = (2 : ℝ) ^ 2 * walkH d l := by ring
  rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg (rowGrad A d b st i ⬝ᵥ v), Real.sqrt_nonneg (walkH d l)]

/-- Initial walk state constructed from `A`, starting point `z`, and step size `eps`. -/
noncomputable def initWalkState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) : WalkState m n := by
  classical
  exact {
    x := z
    alive := Finset.univ.filter fun j ↦ |z j| < 1 - eps
    frozenB := ∅
    level := fun _ ↦ 0
    recSum := fun i ↦ ∑ j : Fin n, signedRows A i j * z j
  }

/-- Definitional formula for `initWalkState`. -/
theorem initWalkState_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) [DecidablePred fun j : Fin n ↦ |z j| < 1 - eps] :
    initWalkState A z eps = {
      x := z
      alive := Finset.univ.filter fun j ↦ |z j| < 1 - eps
      frozenB := ∅
      level := fun _ ↦ 0
      recSum := fun i ↦ ∑ j : Fin n, signedRows A i j * z j
    } := by
  dsimp [initWalkState]; congr!

/-- Initial `x` equals `z`. -/
@[simp]
theorem initWalkState_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) : (initWalkState A z eps).x = z := by rfl

/-- Membership in `(initWalkState A z eps).alive`. -/
@[simp]
theorem mem_initWalkState_alive_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) (j : Fin n) :
    j ∈ (initWalkState A z eps).alive ↔ |z j| < 1 - eps := by
  classical rw [initWalkState_def]; simp

/-- Initial `frozenB` is empty. -/
@[simp]
theorem initWalkState_frozenB {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) : (initWalkState A z eps).frozenB = ∅ := by rfl

/-- Initial row levels are all zero. -/
@[simp]
theorem initWalkState_level {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) (i : Fin (2 * m)) : (initWalkState A z eps).level i = 0 := by rfl

/-- Initial recorded baseline sums equal `⟨a_i, z⟩`. -/
@[simp]
theorem initWalkState_recSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) (i : Fin (2 * m)) :
    (initWalkState A z eps).recSum i = ∑ j : Fin n, signedRows A i j * z j := by rfl

/-- Step invariant preserved throughout the while loop of Algorithm 1. -/
def WalkInvariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (z : Fin n → ℝ) (eps : ℝ) (st : WalkState m n) : Prop :=
  (∀ j : Fin n, |st.x j| ≤ 1) ∧
  (∀ j ∈ st.alive, |st.x j| < 1 - eps) ∧
  Disjoint st.alive st.frozenB ∧
  (∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
    ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l) ∧
  (∀ j ∈ st.frozenB, ∃ l : ℕ, l ≤ walkL d b ∧
    walkK d (l + 1) <
      ∑ i ∈ Finset.univ.filter (fun i ↦ l + 1 ≤ st.level i), |signedRows A i j|) ∧
  (∀ i : Fin (2 * m), st.level i ≤ walkL d b + 1) ∧
  (∀ i : Fin (2 * m),
    st.recSum i - ∑ j : Fin n, signedRows A i j * z j ≤
      ∑ l ∈ Finset.range (min (st.level i) (walkL d b)),
        (2 * walkB b l + 2 * eps * √(walkH d l))) ∧
  (∀ i ∈ largeRows A d b st,
    ∑ j : Fin n, signedRows A i j * st.x j - ∑ j : Fin n, signedRows A i j * z j ≤
      ∑ l ∈ Finset.range (st.level i), (2 * walkB b l + 2 * eps * √(walkH d l))) ∧
  (∀ l : ℕ, ∀ i ∈ mediumRows A d b st l, rowPotential A d b st i < 2 * walkB b l) ∧
  (∀ i ∈ terminalRows A d b st,
    rowPotential A d b st i < 2 * walkB b (walkL d b) + 2 * eps * √(walkH d (walkL d b))) ∧
  (∀ i : Fin (2 * m), rowSize A st.alive i ≤ b →
    ∃ S₀ : Finset (Fin n), st.alive ⊆ S₀ ∧ rowSize A S₀ i ≤ b ∧
      ∃ x₀ : Fin n → ℝ, (∀ j : Fin n, |x₀ j| ≤ 1) ∧ (∀ j ∉ S₀, st.x j = x₀ j) ∧
        (∑ j : Fin n, signedRows A i j * x₀ j - ∑ j : Fin n, signedRows A i j * z j ≤
          ∑ l ∈ Finset.range (walkL d b + 1), (2 * walkB b l + 2 * eps * √(walkH d l))))

/-- Definitional formula for `WalkInvariant`. -/
theorem walkInvariant_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (z : Fin n → ℝ) (eps : ℝ) (st : WalkState m n) :
    WalkInvariant A d b z eps st = (
      (∀ j : Fin n, |st.x j| ≤ 1) ∧
      (∀ j ∈ st.alive, |st.x j| < 1 - eps) ∧
      Disjoint st.alive st.frozenB ∧
      (∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
        ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l) ∧
      (∀ j ∈ st.frozenB, ∃ l : ℕ, l ≤ walkL d b ∧
        walkK d (l + 1) <
          ∑ i ∈ Finset.univ.filter (fun i ↦ l + 1 ≤ st.level i), |signedRows A i j|) ∧
      (∀ i : Fin (2 * m), st.level i ≤ walkL d b + 1) ∧
      (∀ i : Fin (2 * m), st.recSum i - ∑ j : Fin n, signedRows A i j * z j ≤
        ∑ l ∈ Finset.range (min (st.level i) (walkL d b)),
          (2 * walkB b l + 2 * eps * √(walkH d l))) ∧
      (∀ i ∈ largeRows A d b st,
        ∑ j : Fin n, signedRows A i j * st.x j - ∑ j : Fin n, signedRows A i j * z j ≤
          ∑ l ∈ Finset.range (st.level i), (2 * walkB b l + 2 * eps * √(walkH d l))) ∧
      (∀ l : ℕ, ∀ i ∈ mediumRows A d b st l, rowPotential A d b st i < 2 * walkB b l) ∧
      (∀ i ∈ terminalRows A d b st,
        rowPotential A d b st i <
          2 * walkB b (walkL d b) + 2 * eps * √(walkH d (walkL d b))) ∧
      (∀ i : Fin (2 * m), rowSize A st.alive i ≤ b →
        ∃ S₀ : Finset (Fin n), st.alive ⊆ S₀ ∧ rowSize A S₀ i ≤ b ∧
          ∃ x₀ : Fin n → ℝ, (∀ j : Fin n, |x₀ j| ≤ 1) ∧ (∀ j ∉ S₀, st.x j = x₀ j) ∧
            (∑ j : Fin n, signedRows A i j * x₀ j - ∑ j : Fin n, signedRows A i j * z j ≤
              ∑ l ∈ Finset.range (walkL d b + 1),
                (2 * walkB b l + 2 * eps * √(walkH d l))))) := by
  rfl

/-- Logical equivalence characterization of `WalkInvariant`. -/
theorem walkInvariant_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n} :
    WalkInvariant A d b z eps st ↔
      (∀ j : Fin n, |st.x j| ≤ 1) ∧ (∀ j ∈ st.alive, |st.x j| < 1 - eps) ∧
      Disjoint st.alive st.frozenB ∧
      (∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
        ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l) ∧
      (∀ j ∈ st.frozenB, ∃ l : ℕ, l ≤ walkL d b ∧
        walkK d (l + 1) <
          ∑ i ∈ Finset.univ.filter (fun i ↦ l + 1 ≤ st.level i), |signedRows A i j|) ∧
      (∀ i : Fin (2 * m), st.level i ≤ walkL d b + 1) ∧
      (∀ i : Fin (2 * m), st.recSum i - ∑ j : Fin n, signedRows A i j * z j ≤
        ∑ l ∈ Finset.range (min (st.level i) (walkL d b)),
          (2 * walkB b l + 2 * eps * √(walkH d l))) ∧
      (∀ i ∈ largeRows A d b st,
        ∑ j : Fin n, signedRows A i j * st.x j - ∑ j : Fin n, signedRows A i j * z j ≤
          ∑ l ∈ Finset.range (st.level i), (2 * walkB b l + 2 * eps * √(walkH d l))) ∧
      (∀ l : ℕ, ∀ i ∈ mediumRows A d b st l, rowPotential A d b st i < 2 * walkB b l) ∧
      (∀ i ∈ terminalRows A d b st,
        rowPotential A d b st i <
          2 * walkB b (walkL d b) + 2 * eps * √(walkH d (walkL d b))) ∧
      (∀ i : Fin (2 * m), rowSize A st.alive i ≤ b →
        ∃ S₀ : Finset (Fin n), st.alive ⊆ S₀ ∧ rowSize A S₀ i ≤ b ∧
          ∃ x₀ : Fin n → ℝ, (∀ j : Fin n, |x₀ j| ≤ 1) ∧ (∀ j ∉ S₀, st.x j = x₀ j) ∧
            (∑ j : Fin n, signedRows A i j * x₀ j - ∑ j : Fin n, signedRows A i j * z j ≤
              ∑ l ∈ Finset.range (walkL d b + 1),
                (2 * walkB b l + 2 * eps * √(walkH d l)))) :=
  Iff.rfl

/-- Projection: every coordinate of `st.x` stays in `[-1, 1]`. -/
theorem WalkInvariant.x_abs_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) : ∀ j : Fin n, |st.x j| ≤ 1 := h.1

/-- Projection: every alive coordinate satisfies `|st.x j| < 1 - eps`. -/
theorem WalkInvariant.alive_lt_one_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) : ∀ j ∈ st.alive, |st.x j| < 1 - eps := h.2.1

/-- Projection: `st.alive` and `st.frozenB` are disjoint. -/
theorem WalkInvariant.disjoint_alive_frozenB {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) : Disjoint st.alive st.frozenB := h.2.2.1

/-- Projection: alive coordinates satisfy column budgets for `1 ≤ l ≤ walkL d b + 1`. -/
theorem WalkInvariant.col_budget {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ j ∈ st.alive, ∀ l : ℕ, 1 ≤ l → l ≤ walkL d b + 1 →
      ∑ i ∈ Finset.univ.filter (fun i ↦ l ≤ st.level i), |signedRows A i j| ≤ walkK d l :=
  h.2.2.2.1

/-- Projection: every coordinate in `st.frozenB` violates some column budget `l + 1`. -/
theorem WalkInvariant.frozenB_budget {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ j ∈ st.frozenB, ∃ l : ℕ, l ≤ walkL d b ∧
      walkK d (l + 1) <
        ∑ i ∈ Finset.univ.filter (fun i ↦ l + 1 ≤ st.level i), |signedRows A i j| :=
  h.2.2.2.2.1

/-- Projection: every row level is at most `walkL d b + 1`. -/
theorem WalkInvariant.level_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) : ∀ i : Fin (2 * m), st.level i ≤ walkL d b + 1 :=
  h.2.2.2.2.2.1

/-- Projection: recorded baseline sum increment bound. -/
theorem WalkInvariant.recSum_sub_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ i : Fin (2 * m), st.recSum i - ∑ j : Fin n, signedRows A i j * z j ≤
      ∑ l ∈ Finset.range (min (st.level i) (walkL d b)),
        (2 * walkB b l + 2 * eps * √(walkH d l)) :=
  h.2.2.2.2.2.2.1

/-- Projection: large rows bound `⟨a_i, st.x⟩ - ⟨a_i, z⟩` by level increments `< st.level i`. -/
theorem WalkInvariant.large_rowSum_sub_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ i ∈ largeRows A d b st,
      ∑ j : Fin n, signedRows A i j * st.x j - ∑ j : Fin n, signedRows A i j * z j ≤
        ∑ l ∈ Finset.range (st.level i), (2 * walkB b l + 2 * eps * √(walkH d l)) :=
  h.2.2.2.2.2.2.2.1

/-- Projection: medium rows satisfy `rowPotential < 2 * walkB b l`. -/
theorem WalkInvariant.medium_potential_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ l : ℕ, ∀ i ∈ mediumRows A d b st l, rowPotential A d b st i < 2 * walkB b l :=
  h.2.2.2.2.2.2.2.2.1

/-- Projection: terminal rows satisfy `rowPotential < 2 * walkB b L + 2 * eps * √(walkH d L)`. -/
theorem WalkInvariant.terminal_potential_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ i ∈ terminalRows A d b st,
      rowPotential A d b st i < 2 * walkB b (walkL d b) + 2 * eps * √(walkH d (walkL d b)) :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Projection: small rows admit a superset `S₀ ⊇ st.alive` of size `≤ b` and witness `x₀`
agreeing outside `S₀`. -/
theorem WalkInvariant.small_row_witness {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (h : WalkInvariant A d b z eps st) :
    ∀ i : Fin (2 * m), rowSize A st.alive i ≤ b →
      ∃ S₀ : Finset (Fin n), st.alive ⊆ S₀ ∧ rowSize A S₀ i ≤ b ∧
        ∃ x₀ : Fin n → ℝ, (∀ j : Fin n, |x₀ j| ≤ 1) ∧ (∀ j ∉ S₀, st.x j = x₀ j) ∧
          (∑ j : Fin n, signedRows A i j * x₀ j - ∑ j : Fin n, signedRows A i j * z j ≤
            ∑ l ∈ Finset.range (walkL d b + 1), (2 * walkB b l + 2 * eps * √(walkH d l))) :=
  h.2.2.2.2.2.2.2.2.2.2

/-- The initial state `initWalkState A z eps` satisfies `WalkInvariant`. -/
theorem walkInvariant_initWalkState {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (heps : 0 ≤ eps) :
    WalkInvariant A d b z eps (initWalkState A z eps) := by
  refine ⟨hz, ?_, Finset.disjoint_empty_right _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact (mem_initWalkState_alive_iff A z eps j).mp hj
  · intro j _ l hl1 _
    have hempty :
        Finset.univ.filter (fun i : Fin (2 * m) ↦ l ≤ (initWalkState A z eps).level i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, initWalkState_level, true_and] at hi; omega
    rw [hempty, Finset.sum_empty]; exact walkK_nonneg hd.le l
  · intro j hj; simp at hj
  · intro i; simp
  · intro i; simp [sub_self]
  · intro i _; simp [sub_self]
  · intro l i hi
    rw [mem_mediumRows_iff] at hi
    rcases hi with ⟨hl0, hlL, _, hsize⟩
    rw [initWalkState_level] at hl0; subst hl0
    have hpot := rowPotential_le_walkB_of_recSum_eq hd hb.le hA rfl hlL hsize rfl
    rw [initWalkState_level] at hpot; linarith [walkB_pos hb 0]
  · intro i hi; rw [mem_terminalRows_iff] at hi; simp only [initWalkState_level] at hi; omega
  · intro i hsmall
    refine ⟨(initWalkState A z eps).alive, Finset.Subset.rfl, hsmall, z, hz, fun _ _ ↦ rfl, ?_⟩
    rw [sub_self]
    exact Finset.sum_nonneg fun l _ ↦ by
      nlinarith [walkB_nonneg hb.le l, Real.sqrt_nonneg (walkH d l)]

/-- Any state satisfying `WalkInvariant` bounds every signed row discrepancy relative to `z`. -/
theorem rowSum_sub_init_le_of_walkInvariant {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (heps : 0 ≤ eps)
    (hinv : WalkInvariant A d b z eps st) (i : Fin (2 * m)) :
    (∑ j : Fin n, signedRows A i j * st.x j) - (∑ j : Fin n, signedRows A i j * z j) ≤
      ∑ l ∈ Finset.range (walkL d b + 1), (2 * walkB b l + 2 * eps * √(walkH d l)) + 2 * b := by
  have hterm_nonneg : ∀ l : ℕ, 0 ≤ 2 * walkB b l + 2 * eps * √(walkH d l) := fun l ↦
    add_nonneg (mul_nonneg (by norm_num) (walkB_nonneg hb l))
      (mul_nonneg (mul_nonneg (by norm_num) heps) (Real.sqrt_nonneg _))
  by_cases hsmall : rowSize A st.alive i ≤ b
  · obtain ⟨S₀, _, hS₀_size, x₀, hx₀, hagree, hbound⟩ := hinv.small_row_witness i hsmall
    have hdiff := (rowSum_sub_le_two_mul_rowSize A S₀ hinv.x_abs_le_one hx₀ hagree i).trans
      (mul_le_mul_of_nonneg_left hS₀_size (by norm_num))
    linarith
  · rw [not_le] at hsmall
    have hrec := hinv.recSum_sub_le i
    by_cases hl : st.level i ≤ walkL d b
    · by_cases hlarge : walkH d (st.level i) < rowSize A st.alive i
      · have hlarge_le :=
          hinv.large_rowSum_sub_le i ((mem_largeRows_iff A d b st i).mpr ⟨hl, hlarge⟩)
        have hsum_le : ∑ l ∈ Finset.range (st.level i), (2 * walkB b l + 2 * eps * √(walkH d l)) ≤
            ∑ l ∈ Finset.range (walkL d b + 1), (2 * walkB b l + 2 * eps * √(walkH d l)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (hl.trans (Nat.le_succ _))) fun l _ _ ↦ hterm_nonneg l
        linarith
      · rw [not_lt] at hlarge
        have hiM : i ∈ mediumRows A d b st (st.level i) :=
          (mem_mediumRows_iff A d b st (st.level i) i).mpr ⟨rfl, hl, hsmall, hlarge⟩
        have hpot := (rowSum_sub_recSum_le_rowPotential A hd hb st hinv.x_abs_le_one i).trans_lt
          (hinv.medium_potential_lt (st.level i) i hiM)
        rw [min_eq_left hl] at hrec
        have hrange :
            (∑ l ∈ Finset.range (st.level i), (2 * walkB b l + 2 * eps * √(walkH d l))) +
              2 * walkB b (st.level i) ≤
            ∑ l ∈ Finset.range (st.level i + 1), (2 * walkB b l + 2 * eps * √(walkH d l)) := by
          rw [Finset.sum_range_succ]
          linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) heps)
            (Real.sqrt_nonneg (walkH d (st.level i)))]
        have hsum_le : ∑ l ∈ Finset.range (st.level i + 1),
              (2 * walkB b l + 2 * eps * √(walkH d l)) ≤
            ∑ l ∈ Finset.range (walkL d b + 1), (2 * walkB b l + 2 * eps * √(walkH d l)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hl)) fun l _ _ ↦ hterm_nonneg l
        linarith
    · have hlt_eq : st.level i = walkL d b + 1 := by have hle := hinv.level_le i; omega
      have hpot := (rowSum_sub_recSum_le_rowPotential A hd hb st hinv.x_abs_le_one i).trans_lt
        (hinv.terminal_potential_lt i ((mem_terminalRows_iff A d b st i).mpr ⟨hlt_eq, hsmall⟩))
      have hmin : min (st.level i) (walkL d b) = walkL d b := by rw [hlt_eq]; omega
      rw [hmin] at hrec; rw [Finset.sum_range_succ]; linarith

/-- Explicit linear bound on signed row discrepancy under `WalkInvariant`:
`≤ 14 * b + 40 * eps * √(2 * d)`. -/
theorem rowSum_sub_init_le_explicit_of_walkInvariant {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (heps : 0 ≤ eps)
    (hinv : WalkInvariant A d b z eps st) (i : Fin (2 * m)) :
    (∑ j : Fin n, signedRows A i j * st.x j) - (∑ j : Fin n, signedRows A i j * z j) ≤
      14 * b + 40 * eps * √(2 * d) := by
  have h1 := rowSum_sub_init_le_of_walkInvariant hd hb heps hinv i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  nlinarith [sum_walkB_le hb (d := d), sum_sqrt_walkH_le hd (b := b)]

end WalkStateAndPotential
end Papers.arxiv_2609_19714
