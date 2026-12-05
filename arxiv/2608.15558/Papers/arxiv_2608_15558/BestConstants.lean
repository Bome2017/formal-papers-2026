module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2608_15558.Defs

/-!
# Best Constants and Tang–Zhang Conjecture for arXiv:2608.15558

This module defines the fixed-dimension and dimension-free extremal constants comparing
`‖∑ k, A k‖_p` with `‖∑ k, |A k|‖_p` (and the `p = ∞` operator-norm and rank-one variants),
establishes their supremum APIs and `p = 1` benchmark identities, and states the Tang–Zhang
Schatten norm conjecture.

## Main declarations

- **Fixed-dimension and dimension-free best constants**:
  `Papers.arxiv_2608_15558.schattenAbsConstFixed`,
  `Papers.arxiv_2608_15558.schattenAbsConst`,
  `Papers.arxiv_2608_15558.schattenAbsRankOneConstFixed`,
  `Papers.arxiv_2608_15558.schattenAbsRankOneConst`,
  `Papers.arxiv_2608_15558.opNormAbsConstFixed`,
  `Papers.arxiv_2608_15558.opNormAbsConst`,
  `Papers.arxiv_2608_15558.opNormAbsRankOneConstFixed`,
  `Papers.arxiv_2608_15558.opNormAbsRankOneConst`, together with their `_def`, `_nonneg`,
  `bddAbove_*`, `nonempty_*`, `*_le_natCast`, witness lower-bound, `*_le_iff`, and `p = 1`
  benchmark (`schattenAbsConstFixed_one`, `schattenAbsConst_one`) APIs.
- **Tang–Zhang Schatten norm conjecture**:
  `Papers.arxiv_2608_15558.TangZhangConjecture`,
  `Papers.arxiv_2608_15558.tangZhangConjecture_def`,
  `Papers.arxiv_2608_15558.tangZhangConjecture_iff`.

## Source correspondence

Corresponds to Section 1 of `paper.tex` (`arXiv:2608.15558`):
- `\label{eq:def-cpmn}` and `\label{eq:def-cpm}`: `schattenAbsConstFixed`, `schattenAbsConst`,
  `schattenAbsRankOneConstFixed`, `schattenAbsRankOneConst`, `opNormAbsConstFixed`,
  `opNormAbsConst`, `opNormAbsRankOneConstFixed`, `opNormAbsRankOneConst`,
  `schattenAbsConstFixed_one`, `schattenAbsConst_one`.
- Tang–Zhang conjecture: `TangZhangConjecture`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-! ### Fixed-Dimension and All-Dimensional Best Constants -/

section BestConstants

/-- Fixed-dimension best constant `c_p^abs(m, n)` comparing `‖∑ k, A k‖_p` to `‖∑ k, |A k|‖_p`
over nonzero `m`-tuples of `n × n` complex matrices. -/
def schattenAbsConstFixed (p : ℝ) (m n : ℕ) : ℝ :=
  sSup { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) }

/-- Dimension-free best constant `c_p(m) = sup_{n ≥ 1} c_p^abs(m, n)` for `m`-tuples of complex
square matrices. -/
def schattenAbsConst (p : ℝ) (m : ℕ) : ℝ :=
  sSup { schattenAbsConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) }

/-- Fixed-dimension rank-at-most-one best constant comparing `‖∑ k, A k‖_p` to `‖∑ k, |A k|‖_p`
over nonzero `m`-tuples of `n × n` complex matrices of rank at most one. -/
def schattenAbsRankOneConstFixed (p : ℝ) (m n : ℕ) : ℝ :=
  sSup { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) }

/-- Dimension-free rank-at-most-one best constant across all matrix sizes `n ≥ 1`. -/
def schattenAbsRankOneConst (p : ℝ) (m : ℕ) : ℝ :=
  sSup { schattenAbsRankOneConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) }

/-- Fixed-dimension operator-norm (`p = ∞`) best constant `c_∞^abs(m, n)` over nonzero
`m`-tuples of `n × n` complex matrices. -/
def opNormAbsConstFixed (m n : ℕ) : ℝ :=
  sSup { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) }

/-- Dimension-free operator-norm (`p = ∞`) best constant `c_∞(m) = sup_{n ≥ 1} c_∞^abs(m, n)`. -/
def opNormAbsConst (m : ℕ) : ℝ :=
  sSup { opNormAbsConstFixed m n | (n : ℕ) (_ : 1 ≤ n) }

/-- Fixed-dimension operator-norm (`p = ∞`) best constant over nonzero `m`-tuples of `n × n`
complex matrices of rank at most one. -/
def opNormAbsRankOneConstFixed (m n : ℕ) : ℝ :=
  sSup { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) }

/-- Dimension-free operator-norm (`p = ∞`) rank-at-most-one best constant across `n ≥ 1`. -/
def opNormAbsRankOneConst (m : ℕ) : ℝ :=
  sSup { opNormAbsRankOneConstFixed m n | (n : ℕ) (_ : 1 ≤ n) }

/-- Definitional expansion of `schattenAbsConstFixed`. -/
theorem schattenAbsConstFixed_def (p : ℝ) (m n : ℕ) :
    schattenAbsConstFixed p m n =
      sSup { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
        (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) } := by
  delta schattenAbsConstFixed; rfl

/-- Definitional expansion of `schattenAbsConst`. -/
theorem schattenAbsConst_def (p : ℝ) (m : ℕ) :
    schattenAbsConst p m = sSup { schattenAbsConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) } := by
  delta schattenAbsConst; rfl

/-- Definitional expansion of `schattenAbsRankOneConstFixed`. -/
theorem schattenAbsRankOneConstFixed_def (p : ℝ) (m n : ℕ) :
    schattenAbsRankOneConstFixed p m n =
      sSup { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
        (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) } := by
  delta schattenAbsRankOneConstFixed; rfl

/-- Definitional expansion of `schattenAbsRankOneConst`. -/
theorem schattenAbsRankOneConst_def (p : ℝ) (m : ℕ) :
    schattenAbsRankOneConst p m =
      sSup { schattenAbsRankOneConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) } := by
  delta schattenAbsRankOneConst; rfl

/-- Definitional expansion of `opNormAbsConstFixed`. -/
theorem opNormAbsConstFixed_def (m n : ℕ) :
    opNormAbsConstFixed m n =
      sSup { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
        (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) } := by
  delta opNormAbsConstFixed; rfl

/-- Definitional expansion of `opNormAbsConst`. -/
theorem opNormAbsConst_def (m : ℕ) :
    opNormAbsConst m = sSup { opNormAbsConstFixed m n | (n : ℕ) (_ : 1 ≤ n) } := by
  delta opNormAbsConst; rfl

/-- Definitional expansion of `opNormAbsRankOneConstFixed`. -/
theorem opNormAbsRankOneConstFixed_def (m n : ℕ) :
    opNormAbsRankOneConstFixed m n =
      sSup { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
        (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) } := by
  delta opNormAbsRankOneConstFixed; rfl

/-- Definitional expansion of `opNormAbsRankOneConst`. -/
theorem opNormAbsRankOneConst_def (m : ℕ) :
    opNormAbsRankOneConst m =
      sSup { opNormAbsRankOneConstFixed m n | (n : ℕ) (_ : 1 ≤ n) } := by
  delta opNormAbsRankOneConst; rfl

/-- `schattenAbsConstFixed` is nonnegative for all parameters. -/
theorem schattenAbsConstFixed_nonneg (p : ℝ) (m n : ℕ) : 0 ≤ schattenAbsConstFixed p m n :=
  Real.sSup_nonneg <| by
    rintro _ ⟨A, -, rfl⟩
    exact div_nonneg (schattenNorm_nonneg p _) (schattenNorm_nonneg p _)

/-- `schattenAbsConst` is nonnegative for all parameters. -/
theorem schattenAbsConst_nonneg (p : ℝ) (m : ℕ) : 0 ≤ schattenAbsConst p m :=
  Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact schattenAbsConstFixed_nonneg p m n)

/-- `schattenAbsRankOneConstFixed` is nonnegative for all parameters. -/
theorem schattenAbsRankOneConstFixed_nonneg (p : ℝ) (m n : ℕ) :
    0 ≤ schattenAbsRankOneConstFixed p m n :=
  Real.sSup_nonneg <| by
    rintro _ ⟨A, -, -, rfl⟩
    exact div_nonneg (schattenNorm_nonneg p _) (schattenNorm_nonneg p _)

/-- `schattenAbsRankOneConst` is nonnegative for all parameters. -/
theorem schattenAbsRankOneConst_nonneg (p : ℝ) (m : ℕ) : 0 ≤ schattenAbsRankOneConst p m :=
  Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact schattenAbsRankOneConstFixed_nonneg p m n)

/-- `opNormAbsConstFixed` is nonnegative for all parameters. -/
theorem opNormAbsConstFixed_nonneg (m n : ℕ) : 0 ≤ opNormAbsConstFixed m n :=
  Real.sSup_nonneg (by rintro _ ⟨A, -, rfl⟩; positivity)

/-- `opNormAbsConst` is nonnegative for all parameters. -/
theorem opNormAbsConst_nonneg (m : ℕ) : 0 ≤ opNormAbsConst m :=
  Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact opNormAbsConstFixed_nonneg m n)

/-- `opNormAbsRankOneConstFixed` is nonnegative for all parameters. -/
theorem opNormAbsRankOneConstFixed_nonneg (m n : ℕ) : 0 ≤ opNormAbsRankOneConstFixed m n :=
  Real.sSup_nonneg (by rintro _ ⟨A, -, -, rfl⟩; positivity)

/-- `opNormAbsRankOneConst` is nonnegative for all parameters. -/
theorem opNormAbsRankOneConst_nonneg (m : ℕ) : 0 ≤ opNormAbsRankOneConst m :=
  Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact opNormAbsRankOneConstFixed_nonneg m n)

private lemma schattenNorm_sum_div_le_natCast {p : ℝ} {m n : ℕ} (hp : 1 ≤ p)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) ≤ m := by
  rcases eq_or_lt_of_le (schattenNorm_nonneg p (∑ k, CFC.abs (A k))) with h0 | hpos
  · rw [← h0, div_zero]; exact Nat.cast_nonneg m
  · exact (div_le_iff₀ hpos).mpr (schattenNorm_sum_le_card_mul_sum_abs hp A)

private lemma l2_opNorm_sum_div_le_natCast {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ ≤ m := by
  rcases eq_or_lt_of_le (norm_nonneg (∑ k, CFC.abs (A k))) with h0 | hpos
  · rw [← h0, div_zero]; exact Nat.cast_nonneg m
  · exact (div_le_iff₀ hpos).mpr (l2_opNorm_sum_le_card_mul_sum_abs A)

private lemma exists_rankOne_psd_witness {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) ℂ,
      A ≠ 0 ∧ (∀ k, (A k).rank ≤ 1) ∧ (∀ k, (A k).PosSemidef) := by
  let k₀ : Fin m := ⟨0, hm⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let E : Matrix (Fin n) (Fin n) ℂ :=
    vecMulVec (Pi.single i₀ (1 : ℂ)) (star (Pi.single i₀ (1 : ℂ)))
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun M ↦ M i₀ i₀) h
    simp [E, vecMulVec_apply] at h1
  have hE_psd : E.PosSemidef := posSemidef_vecMulVec_self_star _
  have hE_rank : E.rank ≤ 1 := rank_vecMulVec_le _ _
  refine ⟨Pi.single k₀ E, ?_, ?_, ?_⟩
  · intro h; exact hE_ne (by simpa using congrFun h k₀)
  · intro k; by_cases hk : k = k₀ <;> simp [hk, hE_rank]
  · intro k; by_cases hk : k = k₀
    · simp [hk, hE_psd]
    · simp [hk, PosSemidef.zero]

/-- For `1 ≤ p`, the ratio set defining `schattenAbsConstFixed` is bounded above. -/
theorem bddAbove_schattenAbsConstFixed_set {p : ℝ} (hp : 1 ≤ p) (m n : ℕ) :
    BddAbove { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) } :=
  ⟨m, by rintro _ ⟨A, -, rfl⟩; exact schattenNorm_sum_div_le_natCast hp A⟩

/-- For `1 ≤ m` and `1 ≤ n`, the ratio set defining `schattenAbsConstFixed` is nonempty. -/
theorem nonempty_schattenAbsConstFixed_set (p : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) }.Nonempty := by
  obtain ⟨A, hA, -, -⟩ := exists_rankOne_psd_witness hm hn
  exact ⟨_, A, hA, rfl⟩

/-- Universal upper bound `schattenAbsConstFixed p m n ≤ m` for `1 ≤ p`. -/
theorem schattenAbsConstFixed_le_natCast {p : ℝ} (hp : 1 ≤ p) (m n : ℕ) :
    schattenAbsConstFixed p m n ≤ m :=
  Real.sSup_le (by rintro _ ⟨A, -, rfl⟩; exact schattenNorm_sum_div_le_natCast hp A)
    (Nat.cast_nonneg m)

/-- For `1 ≤ p`, the set `{ schattenAbsConstFixed p m n | n ≥ 1 }` is bounded above. -/
theorem bddAbove_schattenAbsConst_set {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    BddAbove { schattenAbsConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) } :=
  ⟨m, by rintro _ ⟨n, -, rfl⟩; exact schattenAbsConstFixed_le_natCast hp m n⟩

/-- The dimension-indexed set defining `schattenAbsConst` is nonempty. -/
theorem nonempty_schattenAbsConst_set (p : ℝ) (m : ℕ) :
    { schattenAbsConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) }.Nonempty :=
  ⟨_, 1, le_rfl, rfl⟩

/-- Universal upper bound `schattenAbsConst p m ≤ m` for `1 ≤ p`. -/
theorem schattenAbsConst_le_natCast {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    schattenAbsConst p m ≤ m :=
  Real.sSup_le (by rintro _ ⟨n, -, rfl⟩; exact schattenAbsConstFixed_le_natCast hp m n)
    (Nat.cast_nonneg m)

/-- For `1 ≤ p`, the ratio set defining `schattenAbsRankOneConstFixed` is bounded above. -/
theorem bddAbove_schattenAbsRankOneConstFixed_set {p : ℝ} (hp : 1 ≤ p) (m n : ℕ) :
    BddAbove { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) } :=
  ⟨m, by rintro _ ⟨A, -, -, rfl⟩; exact schattenNorm_sum_div_le_natCast hp A⟩

/-- For `1 ≤ m` and `1 ≤ n`, the ratio set defining `schattenAbsRankOneConstFixed` is
nonempty. -/
theorem nonempty_schattenAbsRankOneConstFixed_set (p : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    { schattenNorm p (∑ k : Fin m, A k) / schattenNorm p (∑ k : Fin m, CFC.abs (A k)) |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) }.Nonempty := by
  obtain ⟨A, hA, hrk, -⟩ := exists_rankOne_psd_witness hm hn
  exact ⟨_, A, hA, hrk, rfl⟩

/-- Universal upper bound `schattenAbsRankOneConstFixed p m n ≤ m` for `1 ≤ p`. -/
theorem schattenAbsRankOneConstFixed_le_natCast {p : ℝ} (hp : 1 ≤ p) (m n : ℕ) :
    schattenAbsRankOneConstFixed p m n ≤ m :=
  Real.sSup_le (by rintro _ ⟨A, -, -, rfl⟩; exact schattenNorm_sum_div_le_natCast hp A)
    (Nat.cast_nonneg m)

/-- For `1 ≤ p`, the set `{ schattenAbsRankOneConstFixed p m n | n ≥ 1 }` is bounded above. -/
theorem bddAbove_schattenAbsRankOneConst_set {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    BddAbove { schattenAbsRankOneConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) } :=
  ⟨m, by rintro _ ⟨n, -, rfl⟩; exact schattenAbsRankOneConstFixed_le_natCast hp m n⟩

/-- The dimension-indexed set defining `schattenAbsRankOneConst` is nonempty. -/
theorem nonempty_schattenAbsRankOneConst_set (p : ℝ) (m : ℕ) :
    { schattenAbsRankOneConstFixed p m n | (n : ℕ) (_ : 1 ≤ n) }.Nonempty :=
  ⟨_, 1, le_rfl, rfl⟩

/-- Universal upper bound `schattenAbsRankOneConst p m ≤ m` for `1 ≤ p`. -/
theorem schattenAbsRankOneConst_le_natCast {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    schattenAbsRankOneConst p m ≤ m :=
  Real.sSup_le (by rintro _ ⟨n, -, rfl⟩; exact schattenAbsRankOneConstFixed_le_natCast hp m n)
    (Nat.cast_nonneg m)

/-- The ratio set defining `opNormAbsConstFixed` is bounded above. -/
theorem bddAbove_opNormAbsConstFixed_set (m n : ℕ) :
    BddAbove { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) } :=
  ⟨m, by rintro _ ⟨A, -, rfl⟩; exact l2_opNorm_sum_div_le_natCast A⟩

/-- For `1 ≤ m` and `1 ≤ n`, the ratio set defining `opNormAbsConstFixed` is nonempty. -/
theorem nonempty_opNormAbsConstFixed_set {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) }.Nonempty := by
  obtain ⟨A, hA, -, -⟩ := exists_rankOne_psd_witness hm hn
  exact ⟨_, A, hA, rfl⟩

/-- Universal upper bound `opNormAbsConstFixed m n ≤ m`. -/
theorem opNormAbsConstFixed_le_natCast (m n : ℕ) : opNormAbsConstFixed m n ≤ m :=
  Real.sSup_le (by rintro _ ⟨A, -, rfl⟩; exact l2_opNorm_sum_div_le_natCast A) (Nat.cast_nonneg m)

/-- The set `{ opNormAbsConstFixed m n | n ≥ 1 }` is bounded above. -/
theorem bddAbove_opNormAbsConst_set (m : ℕ) :
    BddAbove { opNormAbsConstFixed m n | (n : ℕ) (_ : 1 ≤ n) } :=
  ⟨m, by rintro _ ⟨n, -, rfl⟩; exact opNormAbsConstFixed_le_natCast m n⟩

/-- The dimension-indexed set defining `opNormAbsConst` is nonempty. -/
theorem nonempty_opNormAbsConst_set (m : ℕ) :
    { opNormAbsConstFixed m n | (n : ℕ) (_ : 1 ≤ n) }.Nonempty :=
  ⟨_, 1, le_rfl, rfl⟩

/-- Universal upper bound `opNormAbsConst m ≤ m`. -/
theorem opNormAbsConst_le_natCast (m : ℕ) : opNormAbsConst m ≤ m :=
  Real.sSup_le (by rintro _ ⟨n, -, rfl⟩; exact opNormAbsConstFixed_le_natCast m n)
    (Nat.cast_nonneg m)

/-- The ratio set defining `opNormAbsRankOneConstFixed` is bounded above. -/
theorem bddAbove_opNormAbsRankOneConstFixed_set (m n : ℕ) :
    BddAbove { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) } :=
  ⟨m, by rintro _ ⟨A, -, -, rfl⟩; exact l2_opNorm_sum_div_le_natCast A⟩

/-- For `1 ≤ m` and `1 ≤ n`, the ratio set defining `opNormAbsRankOneConstFixed` is nonempty. -/
theorem nonempty_opNormAbsRankOneConstFixed_set {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    { ‖∑ k : Fin m, A k‖ / ‖∑ k : Fin m, CFC.abs (A k)‖ |
      (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (_ : A ≠ 0) (_ : ∀ k, (A k).rank ≤ 1) }.Nonempty := by
  obtain ⟨A, hA, hrk, -⟩ := exists_rankOne_psd_witness hm hn
  exact ⟨_, A, hA, hrk, rfl⟩

/-- Universal upper bound `opNormAbsRankOneConstFixed m n ≤ m`. -/
theorem opNormAbsRankOneConstFixed_le_natCast (m n : ℕ) : opNormAbsRankOneConstFixed m n ≤ m :=
  Real.sSup_le (by rintro _ ⟨A, -, -, rfl⟩; exact l2_opNorm_sum_div_le_natCast A)
    (Nat.cast_nonneg m)

/-- The set `{ opNormAbsRankOneConstFixed m n | n ≥ 1 }` is bounded above. -/
theorem bddAbove_opNormAbsRankOneConst_set (m : ℕ) :
    BddAbove { opNormAbsRankOneConstFixed m n | (n : ℕ) (_ : 1 ≤ n) } :=
  ⟨m, by rintro _ ⟨n, -, rfl⟩; exact opNormAbsRankOneConstFixed_le_natCast m n⟩

/-- The dimension-indexed set defining `opNormAbsRankOneConst` is nonempty. -/
theorem nonempty_opNormAbsRankOneConst_set (m : ℕ) :
    { opNormAbsRankOneConstFixed m n | (n : ℕ) (_ : 1 ≤ n) }.Nonempty :=
  ⟨_, 1, le_rfl, rfl⟩

/-- Universal upper bound `opNormAbsRankOneConst m ≤ m`. -/
theorem opNormAbsRankOneConst_le_natCast (m : ℕ) : opNormAbsRankOneConst m ≤ m :=
  Real.sSup_le (by rintro _ ⟨n, -, rfl⟩; exact opNormAbsRankOneConstFixed_le_natCast m n)
    (Nat.cast_nonneg m)

/-- Single-witness lower bound for `schattenAbsConstFixed` (`1 ≤ p`). -/
theorem div_le_schattenAbsConstFixed {p : ℝ} {m n : ℕ} (hp : 1 ≤ p)
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} (hA : A ≠ 0) :
    schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) ≤
      schattenAbsConstFixed p m n :=
  le_csSup (bddAbove_schattenAbsConstFixed_set hp m n) ⟨A, hA, rfl⟩

/-- For `1 ≤ p` and `1 ≤ n`, `schattenAbsConstFixed p m n ≤ schattenAbsConst p m`. -/
theorem schattenAbsConstFixed_le_schattenAbsConst {p : ℝ} {m n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    schattenAbsConstFixed p m n ≤ schattenAbsConst p m :=
  le_csSup (bddAbove_schattenAbsConst_set hp m) ⟨n, hn, rfl⟩

/-- Single-witness lower bound for `schattenAbsRankOneConstFixed` (`1 ≤ p`). -/
theorem div_le_schattenAbsRankOneConstFixed {p : ℝ} {m n : ℕ} (hp : 1 ≤ p)
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} (hA : A ≠ 0) (hrank : ∀ k, (A k).rank ≤ 1) :
    schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) ≤
      schattenAbsRankOneConstFixed p m n :=
  le_csSup (bddAbove_schattenAbsRankOneConstFixed_set hp m n) ⟨A, hA, hrank, rfl⟩

/-- For `1 ≤ p` and `1 ≤ n`, `schattenAbsRankOneConstFixed p m n ≤ schattenAbsRankOneConst p m`. -/
theorem schattenAbsRankOneConstFixed_le_schattenAbsRankOneConst {p : ℝ} {m n : ℕ}
    (hp : 1 ≤ p) (hn : 1 ≤ n) :
    schattenAbsRankOneConstFixed p m n ≤ schattenAbsRankOneConst p m :=
  le_csSup (bddAbove_schattenAbsRankOneConst_set hp m) ⟨n, hn, rfl⟩

/-- Restricting to rank-at-most-one summands cannot increase the fixed-dimension Schatten constant
(`1 ≤ p`). -/
theorem schattenAbsRankOneConstFixed_le_schattenAbsConstFixed {p : ℝ} {m n : ℕ} (hp : 1 ≤ p) :
    schattenAbsRankOneConstFixed p m n ≤ schattenAbsConstFixed p m n :=
  Real.sSup_le (by rintro _ ⟨A, hA, -, rfl⟩; exact div_le_schattenAbsConstFixed hp hA)
    (schattenAbsConstFixed_nonneg p m n)

/-- Restricting to rank-at-most-one summands cannot increase the dimension-free Schatten constant
(`1 ≤ p`). -/
theorem schattenAbsRankOneConst_le_schattenAbsConst {p : ℝ} {m : ℕ} (hp : 1 ≤ p) :
    schattenAbsRankOneConst p m ≤ schattenAbsConst p m :=
  csSup_le (nonempty_schattenAbsRankOneConst_set p m) (by
    rintro _ ⟨n, hn, rfl⟩
    exact (schattenAbsRankOneConstFixed_le_schattenAbsConstFixed hp).trans
      (schattenAbsConstFixed_le_schattenAbsConst hp hn))

/-- Single-witness lower bound for `opNormAbsConstFixed`. -/
theorem div_le_opNormAbsConstFixed {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hA : A ≠ 0) :
    ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ ≤ opNormAbsConstFixed m n :=
  le_csSup (bddAbove_opNormAbsConstFixed_set m n) ⟨A, hA, rfl⟩

/-- For `1 ≤ n`, `opNormAbsConstFixed m n ≤ opNormAbsConst m`. -/
theorem opNormAbsConstFixed_le_opNormAbsConst {m n : ℕ} (hn : 1 ≤ n) :
    opNormAbsConstFixed m n ≤ opNormAbsConst m :=
  le_csSup (bddAbove_opNormAbsConst_set m) ⟨n, hn, rfl⟩

/-- Single-witness lower bound for `opNormAbsRankOneConstFixed`. -/
theorem div_le_opNormAbsRankOneConstFixed {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hA : A ≠ 0) (hrank : ∀ k, (A k).rank ≤ 1) :
    ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ ≤ opNormAbsRankOneConstFixed m n :=
  le_csSup (bddAbove_opNormAbsRankOneConstFixed_set m n) ⟨A, hA, hrank, rfl⟩

/-- For `1 ≤ n`, `opNormAbsRankOneConstFixed m n ≤ opNormAbsRankOneConst m`. -/
theorem opNormAbsRankOneConstFixed_le_opNormAbsRankOneConst {m n : ℕ} (hn : 1 ≤ n) :
    opNormAbsRankOneConstFixed m n ≤ opNormAbsRankOneConst m :=
  le_csSup (bddAbove_opNormAbsRankOneConst_set m) ⟨n, hn, rfl⟩

/-- Restricting to rank-at-most-one summands cannot increase `opNormAbsConstFixed`. -/
theorem opNormAbsRankOneConstFixed_le_opNormAbsConstFixed (m n : ℕ) :
    opNormAbsRankOneConstFixed m n ≤ opNormAbsConstFixed m n :=
  Real.sSup_le (by rintro _ ⟨A, hA, -, rfl⟩; exact div_le_opNormAbsConstFixed hA)
    (opNormAbsConstFixed_nonneg m n)

/-- Restricting to rank-at-most-one summands cannot increase `opNormAbsConst`. -/
theorem opNormAbsRankOneConst_le_opNormAbsConst (m : ℕ) :
    opNormAbsRankOneConst m ≤ opNormAbsConst m :=
  csSup_le (nonempty_opNormAbsRankOneConst_set m) (by
    rintro _ ⟨n, hn, rfl⟩
    exact (opNormAbsRankOneConstFixed_le_opNormAbsConstFixed m n).trans
      (opNormAbsConstFixed_le_opNormAbsConst hn))

/-- Sharp upper-bound characterization of `schattenAbsConstFixed` (`1 ≤ p`, `1 ≤ m`, `1 ≤ n`). -/
theorem schattenAbsConstFixed_le_iff {p : ℝ} {m n : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c : ℝ} :
    schattenAbsConstFixed p m n ≤ c ↔
      ∀ A : Fin m → Matrix (Fin n) (Fin n) ℂ, A ≠ 0 →
        schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) ≤ c :=
  ⟨fun h _ hA ↦ (div_le_schattenAbsConstFixed hp hA).trans h,
   fun h ↦ csSup_le (nonempty_schattenAbsConstFixed_set p hm hn)
     (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)⟩

/-- Sharp upper-bound characterization of `schattenAbsConst` (`1 ≤ p`). -/
theorem schattenAbsConst_le_iff {p : ℝ} {m : ℕ} (hp : 1 ≤ p) {c : ℝ} :
    schattenAbsConst p m ≤ c ↔ ∀ n : ℕ, 1 ≤ n → schattenAbsConstFixed p m n ≤ c :=
  ⟨fun h _ hn ↦ (schattenAbsConstFixed_le_schattenAbsConst hp hn).trans h,
   fun h ↦ csSup_le (nonempty_schattenAbsConst_set p m) (by rintro _ ⟨n, hn, rfl⟩; exact h n hn)⟩

/-- Sharp upper-bound characterization of `schattenAbsRankOneConstFixed` (`1 ≤ p`, `1 ≤ m`,
`1 ≤ n`). -/
theorem schattenAbsRankOneConstFixed_le_iff {p : ℝ} {m n : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hn : 1 ≤ n) {c : ℝ} :
    schattenAbsRankOneConstFixed p m n ≤ c ↔
      ∀ A : Fin m → Matrix (Fin n) (Fin n) ℂ, A ≠ 0 → (∀ k, (A k).rank ≤ 1) →
        schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) ≤ c :=
  ⟨fun h _ hA hrk ↦ (div_le_schattenAbsRankOneConstFixed hp hA hrk).trans h,
   fun h ↦ csSup_le (nonempty_schattenAbsRankOneConstFixed_set p hm hn)
     (by rintro _ ⟨A, hA, hrk, rfl⟩; exact h A hA hrk)⟩

/-- Sharp upper-bound characterization of `schattenAbsRankOneConst` (`1 ≤ p`). -/
theorem schattenAbsRankOneConst_le_iff {p : ℝ} {m : ℕ} (hp : 1 ≤ p) {c : ℝ} :
    schattenAbsRankOneConst p m ≤ c ↔
      ∀ n : ℕ, 1 ≤ n → schattenAbsRankOneConstFixed p m n ≤ c :=
  ⟨fun h _ hn ↦ (schattenAbsRankOneConstFixed_le_schattenAbsRankOneConst hp hn).trans h,
   fun h ↦ csSup_le (nonempty_schattenAbsRankOneConst_set p m)
     (by rintro _ ⟨n, hn, rfl⟩; exact h n hn)⟩

/-- Sharp upper-bound characterization of `opNormAbsConstFixed` (`1 ≤ m`, `1 ≤ n`). -/
theorem opNormAbsConstFixed_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {c : ℝ} :
    opNormAbsConstFixed m n ≤ c ↔
      ∀ A : Fin m → Matrix (Fin n) (Fin n) ℂ, A ≠ 0 →
        ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ ≤ c :=
  ⟨fun h _ hA ↦ (div_le_opNormAbsConstFixed hA).trans h,
   fun h ↦ csSup_le (nonempty_opNormAbsConstFixed_set hm hn)
     (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)⟩

/-- Sharp upper-bound characterization of `opNormAbsConst`. -/
theorem opNormAbsConst_le_iff {m : ℕ} {c : ℝ} :
    opNormAbsConst m ≤ c ↔ ∀ n : ℕ, 1 ≤ n → opNormAbsConstFixed m n ≤ c :=
  ⟨fun h _ hn ↦ (opNormAbsConstFixed_le_opNormAbsConst hn).trans h,
   fun h ↦ csSup_le (nonempty_opNormAbsConst_set m) (by rintro _ ⟨n, hn, rfl⟩; exact h n hn)⟩

/-- Sharp upper-bound characterization of `opNormAbsRankOneConstFixed` (`1 ≤ m`, `1 ≤ n`). -/
theorem opNormAbsRankOneConstFixed_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {c : ℝ} :
    opNormAbsRankOneConstFixed m n ≤ c ↔
      ∀ A : Fin m → Matrix (Fin n) (Fin n) ℂ, A ≠ 0 → (∀ k, (A k).rank ≤ 1) →
        ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ ≤ c :=
  ⟨fun h _ hA hrk ↦ (div_le_opNormAbsRankOneConstFixed hA hrk).trans h,
   fun h ↦ csSup_le (nonempty_opNormAbsRankOneConstFixed_set hm hn)
     (by rintro _ ⟨A, hA, hrk, rfl⟩; exact h A hA hrk)⟩

/-- Sharp upper-bound characterization of `opNormAbsRankOneConst`. -/
theorem opNormAbsRankOneConst_le_iff {m : ℕ} {c : ℝ} :
    opNormAbsRankOneConst m ≤ c ↔ ∀ n : ℕ, 1 ≤ n → opNormAbsRankOneConstFixed m n ≤ c :=
  ⟨fun h _ hn ↦ (opNormAbsRankOneConstFixed_le_opNormAbsRankOneConst hn).trans h,
   fun h ↦ csSup_le (nonempty_opNormAbsRankOneConst_set m)
     (by rintro _ ⟨n, hn, rfl⟩; exact h n hn)⟩

/-- **Trace-norm (`p = 1`) fixed-dimension constant**: for `1 ≤ m` and `1 ≤ n`,
`schattenAbsConstFixed 1 m n = 1`. -/
theorem schattenAbsConstFixed_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    schattenAbsConstFixed 1 m n = 1 := by
  refine le_antisymm ?_ ?_
  · refine (schattenAbsConstFixed_le_iff le_rfl hm hn).mpr fun A hA ↦ ?_
    have hpos : 0 < schattenNorm 1 (∑ k, CFC.abs (A k)) :=
      schattenNorm_sum_abs_pos zero_lt_one hA
    rw [div_le_one hpos]
    calc schattenNorm 1 (∑ k, A k)
        ≤ ∑ k : Fin m, schattenNorm 1 (A k) := schattenNorm_finset_sum_le Finset.univ le_rfl A
      _ = ∑ k : Fin m, Complex.re (CFC.abs (A k)).trace := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← schattenNorm_abs 1 (A k), schattenNorm_one_of_posSemidef (posSemidef_abs (A k)),
            RCLike.re_to_complex]
      _ = Complex.re (∑ k : Fin m, CFC.abs (A k)).trace := by
          rw [trace_sum, Complex.re_sum]
      _ = schattenNorm 1 (∑ k, CFC.abs (A k)) := by
          rw [schattenNorm_one_of_posSemidef (sum_abs_posSemidef A), RCLike.re_to_complex]
  · obtain ⟨A, hA, -, hpsd⟩ := exists_rankOne_psd_witness hm hn
    have habs : ∑ k : Fin m, CFC.abs (A k) = ∑ k : Fin m, A k :=
      Finset.sum_congr rfl fun k _ ↦ abs_of_posSemidef (hpsd k)
    have hpos : 0 < schattenNorm 1 (∑ k, CFC.abs (A k)) :=
      schattenNorm_sum_abs_pos zero_lt_one hA
    have hdiv : schattenNorm 1 (∑ k, A k) / schattenNorm 1 (∑ k, CFC.abs (A k)) = 1 := by
      rw [← habs, div_self hpos.ne']
    exact hdiv.symm.trans_le (div_le_schattenAbsConstFixed le_rfl hA)

/-- **Trace-norm (`p = 1`) dimension-free constant**: for `1 ≤ m`, `schattenAbsConst 1 m = 1`. -/
theorem schattenAbsConst_one {m : ℕ} (hm : 1 ≤ m) : schattenAbsConst 1 m = 1 := by
  refine le_antisymm ?_ ?_
  · exact (schattenAbsConst_le_iff le_rfl).mpr fun n hn ↦ (schattenAbsConstFixed_one hm hn).le
  · exact (schattenAbsConstFixed_one hm le_rfl).symm.trans_le
      (schattenAbsConstFixed_le_schattenAbsConst le_rfl le_rfl)

/-- The **Tang–Zhang Schatten norm conjecture**: for every integer `m ≥ 2` and real exponent
`p > 1`, the dimension-free best constant `schattenAbsConst p m` equals `tangZhangConst p m`. -/
def TangZhangConjecture : Prop :=
  ∀ ⦃m : ℕ⦄, 2 ≤ m → ∀ ⦃p : ℝ⦄, 1 < p → schattenAbsConst p m = tangZhangConst p m

/-- Definitional expansion of `TangZhangConjecture`. -/
theorem tangZhangConjecture_def :
    TangZhangConjecture =
      (∀ ⦃m : ℕ⦄, 2 ≤ m → ∀ ⦃p : ℝ⦄, 1 < p → schattenAbsConst p m = tangZhangConst p m) := by
  delta TangZhangConjecture; rfl

/-- Logical equivalence unfolding `TangZhangConjecture`. -/
@[simp, grind =]
theorem tangZhangConjecture_iff :
    TangZhangConjecture ↔
      ∀ ⦃m : ℕ⦄, 2 ≤ m → ∀ ⦃p : ℝ⦄, 1 < p → schattenAbsConst p m = tangZhangConst p m := by
  rw [tangZhangConjecture_def]

end BestConstants

end Papers.arxiv_2608_15558
