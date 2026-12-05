module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.SignMagnitude
public import Papers.arxiv_2607_22524.Bezout
public import Papers.arxiv_2607_22524.MatrixExec

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Hermite Normal Form Transition Kernel, Width Ledger, and Bounded-Column HNF

Formalizes the shared HNF transition kernel (`HnfState`, `HnfScalarStep`, `HnfTransition`,
`HnfCoveredExec`), the closed Hermite width and work bounds (Section 7.2, Appendix A.2--A.3),
and bounded-column HNF execution (`boundedColumnHnfPure`, `boundedColumnHnfExec`) for Junye Ji,
*Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form in Lean 4*
(`arXiv:2607.22524`).

## Main definitions

* `IsRowHermiteNormalForm`, `IsPrefixRowHNF`: row upper-triangular Hermite normal form and
  prefix HNF predicates.
* `principalMinorWidth`, `principalStageWidth`, `principalStageBoundary`, `principalMatrixWidth`,
  `principalMulWidth`, `principalInvWidth`, `transformWidth`, `denseReplayBound`, `phnfBound`,
  `preparedBound`, `colMatrixWidth`, `colMulWidth`, `colInvWidth`, `columnBound`,
  `passMulWidth`, `passInvWidth`: closed Appendix A.2--A.3 bounds (`eq:principalwidths`--
  `eq:bcinverseapp`, `eq:transformwidth`--`eq:columnbound`).
* `HnfState`, `HnfScalarStep`, `HnfTransition`, `HnfCoveredExec`: shared value-producing HNF
  transition kernel with shared Bezout run and coverage invariants (Sections 3.2, 6.2).
* `boundedColumnHnfPure`, `boundedColumnHnfExec`: pure and instrumented bounded-column HNF.

## Main results

* `det_of_lower_zero`, `matrixBitLength_le_of_isRowHermiteNormalForm`: upper-triangular
  determinant formula and entry-width domination by determinant bit length.
* `HnfCoveredExec.cost_le`: unified transition-sequence trace cost domination by
  `s * scalarBound w_op + denseReplayBound n s w_mat w_mul w_inv`.
* `boundedColumnHnfExec_val`, `boundedColumnHnfExec_spec`: alignment, one-column HNF
  postconditions, width bounds (`B_C`, `U_C`, `I_C`), and cost bound (`Column`).

## References

* Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
  in Lean 4*, `arXiv:2607.22524`, Sections 3.2, 6.2, 7.2, Appendix A.2--A.3.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Row Hermite normal form predicates and determinant entry bound -/

/-- Upper-triangular row Hermite normal form predicate on `n × n` integer matrices:
strictly positive pivots, zero entries below the diagonal, and `0 ≤ H i j < H j j` above. -/
structure IsRowHermiteNormalForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- Entries strictly below the main diagonal vanish. -/
  lower_zero : ∀ ⦃i j : Fin n⦄, j < i → H i j = 0
  /-- All diagonal pivots are strictly positive. -/
  diag_pos : ∀ i : Fin n, 0 < H i i
  /-- Entries strictly above the main diagonal are nonnegative. -/
  above_nonneg : ∀ ⦃i j : Fin n⦄, i < j → 0 ≤ H i j
  /-- Entries strictly above column `j`'s pivot are strictly less than `H j j`. -/
  above_lt : ∀ ⦃i j : Fin n⦄, i < j → H i j < H j j

/-- Prefix upper-triangular row HNF on the leading `t × t` block. -/
structure IsPrefixRowHNF {n : ℕ} (t : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- Entries strictly below the diagonal in rows `< t` vanish. -/
  lower_zero : ∀ ⦃i j : Fin n⦄, i.val < t → j < i → B i j = 0
  /-- Pivots in rows `< t` are strictly positive. -/
  diag_pos : ∀ ⦃i : Fin n⦄, i.val < t → 0 < B i i
  /-- Entries above the diagonal inside the leading `t × t` block are nonnegative. -/
  above_nonneg : ∀ ⦃i j : Fin n⦄, i.val < t → j.val < t → i < j → 0 ≤ B i j
  /-- Entries above the diagonal inside the leading `t × t` block are `< B j j`. -/
  above_lt : ∀ ⦃i j : Fin n⦄, i.val < t → j.val < t → i < j → B i j < B j j

/-- Full-dimension prefix HNF is `IsRowHermiteNormalForm`. -/
theorem isRowHermiteNormalForm_of_prefix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPrefixRowHNF n B) : IsRowHermiteNormalForm B where
  lower_zero _ _ hji := h.lower_zero (by omega) hji
  diag_pos i := h.diag_pos i.isLt
  above_nonneg i j hij := h.above_nonneg i.isLt j.isLt hij
  above_lt i j hij := h.above_lt i.isLt j.isLt hij

/-- Determinant of any upper-triangular matrix (`j < i → H i j = 0`) is the product of its
diagonal entries. -/
theorem det_of_lower_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hlow : ∀ ⦃i j : Fin n⦄, j < i → H i j = 0) :
    H.det = ∏ i : Fin n, H i i :=
  Matrix.det_of_isUpperTriangular fun _ _ hji ↦ hlow hji

/-- Every entry of a row HNF matrix `H` satisfies `0 ≤ H i j ≤ H.det`, hence
`matrixBitLength H ≤ integerBitLength H.det`. -/
theorem matrixBitLength_le_of_isRowHermiteNormalForm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsRowHermiteNormalForm H) :
    matrixBitLength H ≤ integerBitLength H.det := by
  have hdet : H.det = ∏ k : Fin n, H k k := det_of_lower_zero hH.lower_zero
  have hdet_pos : 0 < H.det := by
    rw [hdet]
    exact Finset.prod_pos fun k _ ↦ hH.diag_pos k
  rw [matrixBitLength_le_iff]
  intro i j
  have hjj_le : (H j j).natAbs ≤ H.det.natAbs := by
    have hdvd : H j j ∣ H.det := by
      rw [hdet]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hdet_pos)) (Int.natAbs_dvd_natAbs.mpr hdvd)
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnonneg := hH.above_nonneg hij
    have hlt := hH.above_lt hij
    have hpos := hH.diag_pos j
    have habs : (H i j).natAbs ≤ (H j j).natAbs := by omega
    exact Nat.size_le_size (le_trans habs hjj_le)
  · exact Nat.size_le_size hjj_le
  · rw [hH.lower_zero hji, integerBitLength_zero]
    exact Nat.zero_le _

/-- Every reversible step has unimodular determinant `|det s.fwd| = 1`. -/
theorem ReversibleStep.natAbs_det_fwd {n : ℕ} (s : ReversibleStep n) :
    s.fwd.det.natAbs = 1 := by
  have h1 : s.fwd.det * s.inv.det = 1 := by
    rw [← Matrix.det_mul, s.mul_inv, Matrix.det_one]
  have h2 : s.fwd.det.natAbs * s.inv.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, h1]; rfl
  exact Nat.eq_one_of_mul_eq_one_right h2

/-! ### Closed Hermite width and work bounds (Section 7.2, Appendix A.2--A.3) -/

/-- Principal stage minor width `m(t, b) = (t + 1) * ((t + 1) + (b + 1)) + 2` (Appendix A.2). -/
@[expose] def principalMinorWidth (t b : ℕ) : ℕ :=
  (t + 1) * ((t + 1) + (b + 1)) + 2

/-- Principal stage post-elimination row width `o(t, b) = (b + 1) + m(t, b)` (Appendix A.2). -/
@[expose] def principalElimRowWidth (t b : ℕ) : ℕ :=
  (b + 1) + principalMinorWidth t b

/-- Principal stage reduction-coefficient width `c(t, b) = 2 * (o(t, b) + 1) + 1` (Appendix A.2). -/
@[expose] def principalRedCoeffWidth (t b : ℕ) : ℕ :=
  2 * (principalElimRowWidth t b + 1) + 1

/-- Principal stage reduction row width `r(t, b) = 2 + c(t, b) + o(t, b)` (Appendix A.2). -/
@[expose] def principalRedRowWidth (t b : ℕ) : ℕ :=
  2 + principalRedCoeffWidth t b + principalElimRowWidth t b

/-- Principal stage pivot-phase width `h(t, b) = (b + 1) + m(t, b) + r(t, b)` (Appendix A.2). -/
@[expose] def principalPivotStageWidth (t b : ℕ) : ℕ :=
  (b + 1) + principalMinorWidth t b + principalRedRowWidth t b

/-- Principal stage inner reduction width `i(t, b) = (h(t, b) + 1) + (t * (r(t, b) + 3) + 1)`
(Appendix A.2). -/
@[expose] def principalInnerWidth (t b : ℕ) : ℕ :=
  (principalPivotStageWidth t b + 1) + (t * (principalRedRowWidth t b + 3) + 1)

/-- Principal stage total width `P_stage(t, b) = (i(t, b) + 1) + (m(t, b) + 1)` (Appendix A.2). -/
@[expose] def principalStageWidth (t b : ℕ) : ℕ :=
  (principalInnerWidth t b + 1) + (principalMinorWidth t b + 1)

/-- Principal stage boundary width `g(t, b) = 2*b + 2*t + 2*t*(t + b) + 4` (Appendix A.2). -/
@[expose] def principalStageBoundary (t b : ℕ) : ℕ :=
  2 * b + 2 * t + 2 * t * (t + b) + 4

/-- Common principal matrix width `P(n, b) = (b + 1) + P_stage(n, g(n, b))`
(`eq:principalwidths`). -/
@[expose] def principalMatrixWidth (n b : ℕ) : ℕ :=
  (b + 1) + principalStageWidth n (principalStageBoundary n b)

/-- Principal forward multiplier width `U_P(n, b)` (`eq:principalmultiplierapp`). -/
@[expose] def principalMulWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (k + 1) + principalMatrixWidth (k + 1) b + k * (k + b) + 2

/-- Principal inverse multiplier width `I_P(n, b)` (`eq:principalinverseapp`). -/
@[expose] def principalInvWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (k + 1) + b + k * (k + principalMatrixWidth (k + 1) b) + 2

/-- Step transformation matrix width `ρ(n, f, i) = n.size + f + i` (`eq:transformwidth`). -/
@[expose] def transformWidth (n f i : ℕ) : ℕ :=
  n.size + f + i

/-- Dense replay cost bound `Dense(n, s, b, f, i)` (`eq:densereplay`). -/
@[expose] def denseReplayBound (n s b f i : ℕ) : ℕ :=
  let ρ := transformWidth n f i
  s * (matMulBound n ρ b + 2 * matMulBound n ρ ρ)

/-- Principal HNF execution bound `PHNF(n, b)` (`eq:phnf`). -/
@[expose] def phnfBound (n b : ℕ) : ℕ :=
  n ^ 3 * scalarBound (principalMatrixWidth n b) +
    denseReplayBound n (n ^ 3) (principalMatrixWidth n b)
      (principalMulWidth n b) (principalInvWidth n b)

/-- Prepared principal HNF execution bound `Prepared(n, b)` (`eq:preparedprincipal`). -/
@[expose] def preparedBound (n b : ℕ) : ℕ :=
  prepBound n b + phnfBound n b +
    matMulBound n (principalMulWidth n b) 1 +
    matMulBound n 1 (principalInvWidth n b)

/-- Bounded-column intermediate matrix width `B_C(n, b)` (`eq:bcintermediateapp`). -/
@[expose] def colMatrixWidth : ℕ → ℕ → ℕ
  | 0, b => b + 1
  | k + 1, b => b + k * ((k + 1).size + 2 * (b + 1) + 6) + 1

/-- Bounded-column forward multiplier width `U_C(n, b)` (`eq:bcmultiplierapp`). -/
@[expose] def colMulWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (k + 1).size + colMatrixWidth (k + 1) b + detWidthBound k b

/-- Bounded-column inverse multiplier width `I_C(n, b)` (`eq:bcinverseapp`). -/
@[expose] def colInvWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (k + 1).size + b + detWidthBound k (colMatrixWidth (k + 1) b)

/-- Bounded-column HNF execution bound `Column(n, b)` (`eq:columnbound`). -/
@[expose] def columnBound (n b : ℕ) : ℕ :=
  n * scalarBound b +
    denseReplayBound n n (colMatrixWidth n b) (colMulWidth n b) (colInvWidth n b)

/-- Prepared principal pass forward multiplier width `P_M(k, b, δ)` (Appendix A.3). -/
@[expose] def passMulWidth (k b δ : ℕ) : ℕ :=
  (k + 1).size + δ + detWidthBound k b

/-- Prepared principal pass inverse multiplier width `P_I(k, b, δ)` (Appendix A.3). -/
@[expose] def passInvWidth (k b δ : ℕ) : ℕ :=
  (k + 1).size + b + detWidthBound k δ

/-! ### Monotonicity lemmas for Hermite bounds -/

/-- Monotonicity of `principalMinorWidth`. -/
theorem principalMinorWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalMinorWidth t₁ b₁ ≤ principalMinorWidth t₂ b₂ := by
  unfold principalMinorWidth
  have h1 : t₁ + 1 ≤ t₂ + 1 := by omega
  have h2 : (t₁ + 1) + (b₁ + 1) ≤ (t₂ + 1) + (b₂ + 1) := by omega
  have hm := Nat.mul_le_mul h1 h2
  omega

/-- Monotonicity of `principalElimRowWidth`. -/
theorem principalElimRowWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalElimRowWidth t₁ b₁ ≤ principalElimRowWidth t₂ b₂ := by
  unfold principalElimRowWidth
  have := principalMinorWidth_mono ht hb
  omega

/-- Monotonicity of `principalRedCoeffWidth`. -/
theorem principalRedCoeffWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalRedCoeffWidth t₁ b₁ ≤ principalRedCoeffWidth t₂ b₂ := by
  unfold principalRedCoeffWidth
  have := principalElimRowWidth_mono ht hb
  omega

/-- Monotonicity of `principalRedRowWidth`. -/
theorem principalRedRowWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalRedRowWidth t₁ b₁ ≤ principalRedRowWidth t₂ b₂ := by
  unfold principalRedRowWidth
  have h1 := principalRedCoeffWidth_mono ht hb
  have h2 := principalElimRowWidth_mono ht hb
  omega

/-- Monotonicity of `principalPivotStageWidth`. -/
theorem principalPivotStageWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalPivotStageWidth t₁ b₁ ≤ principalPivotStageWidth t₂ b₂ := by
  unfold principalPivotStageWidth
  have h1 := principalMinorWidth_mono ht hb
  have h2 := principalRedRowWidth_mono ht hb
  omega

/-- Monotonicity of `principalInnerWidth`. -/
theorem principalInnerWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalInnerWidth t₁ b₁ ≤ principalInnerWidth t₂ b₂ := by
  unfold principalInnerWidth
  have h1 := principalPivotStageWidth_mono ht hb
  have h2 := principalRedRowWidth_mono ht hb
  have hm := Nat.mul_le_mul ht (show principalRedRowWidth t₁ b₁ + 3 ≤
    principalRedRowWidth t₂ b₂ + 3 by omega)
  omega

/-- Monotonicity of `principalStageWidth`. -/
theorem principalStageWidth_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalStageWidth t₁ b₁ ≤ principalStageWidth t₂ b₂ := by
  unfold principalStageWidth
  have h1 := principalInnerWidth_mono ht hb
  have h2 := principalMinorWidth_mono ht hb
  omega

/-- Monotonicity of `principalStageBoundary`. -/
theorem principalStageBoundary_mono {t₁ t₂ b₁ b₂ : ℕ} (ht : t₁ ≤ t₂) (hb : b₁ ≤ b₂) :
    principalStageBoundary t₁ b₁ ≤ principalStageBoundary t₂ b₂ := by
  unfold principalStageBoundary
  have hm := Nat.mul_le_mul (show 2 * t₁ ≤ 2 * t₂ by omega) (show t₁ + b₁ ≤ t₂ + b₂ by omega)
  omega

/-- Monotonicity of `principalMatrixWidth`. -/
theorem principalMatrixWidth_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    principalMatrixWidth n₁ b₁ ≤ principalMatrixWidth n₂ b₂ := by
  unfold principalMatrixWidth
  have h := principalStageWidth_mono hn (principalStageBoundary_mono hn hb)
  omega

/-- Monotonicity of `principalMulWidth`. -/
theorem principalMulWidth_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    principalMulWidth n₁ b₁ ≤ principalMulWidth n₂ b₂ := by
  cases n₁ with
  | zero => exact Nat.zero_le _
  | succ k₁ =>
    cases n₂ with
    | zero => omega
    | succ k₂ =>
      simp only [principalMulWidth]
      have hk : k₁ ≤ k₂ := by omega
      have hp := principalMatrixWidth_mono hn hb
      have hm := Nat.mul_le_mul hk (show k₁ + b₁ ≤ k₂ + b₂ by omega)
      omega

/-- Monotonicity of `principalInvWidth`. -/
theorem principalInvWidth_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    principalInvWidth n₁ b₁ ≤ principalInvWidth n₂ b₂ := by
  cases n₁ with
  | zero => exact Nat.zero_le _
  | succ k₁ =>
    cases n₂ with
    | zero => omega
    | succ k₂ =>
      simp only [principalInvWidth]
      have hk : k₁ ≤ k₂ := by omega
      have hp := principalMatrixWidth_mono hn hb
      have hm := Nat.mul_le_mul hk (show k₁ + principalMatrixWidth (k₁ + 1) b₁ ≤
        k₂ + principalMatrixWidth (k₂ + 1) b₂ by omega)
      omega

/-- Monotonicity of `transformWidth`. -/
theorem transformWidth_mono {n₁ n₂ f₁ f₂ i₁ i₂ : ℕ}
    (hn : n₁ ≤ n₂) (hf : f₁ ≤ f₂) (hi : i₁ ≤ i₂) :
    transformWidth n₁ f₁ i₁ ≤ transformWidth n₂ f₂ i₂ := by
  unfold transformWidth
  have hs := Nat.size_le_size hn
  omega

/-- Monotonicity of `denseReplayBound`. -/
theorem denseReplayBound_mono {n₁ n₂ s₁ s₂ b₁ b₂ f₁ f₂ i₁ i₂ : ℕ}
    (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂) (hf : f₁ ≤ f₂) (hi : i₁ ≤ i₂) :
    denseReplayBound n₁ s₁ b₁ f₁ i₁ ≤ denseReplayBound n₂ s₂ b₂ f₂ i₂ := by
  unfold denseReplayBound
  have hρ := transformWidth_mono hn hf hi
  have hm1 := matMulBound_mono hn hρ hb
  have hm2 := matMulBound_mono hn hρ hρ
  exact Nat.mul_le_mul hs (by omega)

/-- Monotonicity of `phnfBound`. -/
theorem phnfBound_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    phnfBound n₁ b₁ ≤ phnfBound n₂ b₂ := by
  unfold phnfBound
  have hn3 : n₁ ^ 3 ≤ n₂ ^ 3 := Nat.pow_le_pow_left hn 3
  have hp := principalMatrixWidth_mono hn hb
  have hu := principalMulWidth_mono hn hb
  have hi := principalInvWidth_mono hn hb
  have hs := Nat.mul_le_mul hn3 (scalarBound_mono hp)
  have hd := denseReplayBound_mono hn hn3 hp hu hi
  omega

/-- Monotonicity of `prepBound` in both arguments. -/
theorem prepBound_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    prepBound n₁ b₁ ≤ prepBound n₂ b₂ := by
  have hleft : ∀ m k, m ≤ k → prepBound m b₁ ≤ prepBound k b₁ := by
    intro m k hmk
    induction k with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hmk
      subst this; exact le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
      · exact le_refl _
      · have := ih (Nat.le_of_lt_succ hlt)
        rw [prepBound_succ]
        omega
  exact le_trans (hleft n₁ n₂ hn) (prepBound_mono_right hb)

/-- Monotonicity of `preparedBound`. -/
theorem preparedBound_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    preparedBound n₁ b₁ ≤ preparedBound n₂ b₂ := by
  unfold preparedBound
  have h1 := prepBound_mono hn hb
  have h2 := phnfBound_mono hn hb
  have h3 := matMulBound_mono hn (principalMulWidth_mono hn hb) (le_refl 1)
  have h4 := matMulBound_mono hn (le_refl 1) (principalInvWidth_mono hn hb)
  omega

/-- Monotonicity of `colMatrixWidth`. -/
theorem colMatrixWidth_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    colMatrixWidth n₁ b₁ ≤ colMatrixWidth n₂ b₂ := by
  cases n₁ with
  | zero =>
    cases n₂ with
    | zero => simp [colMatrixWidth]; omega
    | succ k₂ => simp [colMatrixWidth]; omega
  | succ k₁ =>
    cases n₂ with
    | zero => omega
    | succ k₂ =>
      simp only [colMatrixWidth]
      have hs : (k₁ + 1).size ≤ (k₂ + 1).size := Nat.size_le_size hn
      have hm := Nat.mul_le_mul (show k₁ ≤ k₂ by omega)
        (show (k₁ + 1).size + 2 * (b₁ + 1) + 6 ≤ (k₂ + 1).size + 2 * (b₂ + 1) + 6 by omega)
      omega

/-- Monotonicity of `colMulWidth`. -/
theorem colMulWidth_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    colMulWidth n₁ b₁ ≤ colMulWidth n₂ b₂ := by
  cases n₁ with
  | zero => exact Nat.zero_le _
  | succ k₁ =>
    cases n₂ with
    | zero => omega
    | succ k₂ =>
      simp only [colMulWidth]
      have hs : (k₁ + 1).size ≤ (k₂ + 1).size := Nat.size_le_size hn
      have hbc := colMatrixWidth_mono hn hb
      have hd := detWidthBound_mono (show k₁ ≤ k₂ by omega) hb
      omega

/-- Monotonicity of `colInvWidth`. -/
theorem colInvWidth_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    colInvWidth n₁ b₁ ≤ colInvWidth n₂ b₂ := by
  cases n₁ with
  | zero => exact Nat.zero_le _
  | succ k₁ =>
    cases n₂ with
    | zero => omega
    | succ k₂ =>
      simp only [colInvWidth]
      have hs : (k₁ + 1).size ≤ (k₂ + 1).size := Nat.size_le_size hn
      have hd := detWidthBound_mono (show k₁ ≤ k₂ by omega) (colMatrixWidth_mono hn hb)
      omega

/-- Monotonicity of `columnBound`. -/
theorem columnBound_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    columnBound n₁ b₁ ≤ columnBound n₂ b₂ := by
  unfold columnBound
  have h1 := Nat.mul_le_mul hn (scalarBound_mono hb)
  have h2 := denseReplayBound_mono hn hn (colMatrixWidth_mono hn hb)
    (colMulWidth_mono hn hb) (colInvWidth_mono hn hb)
  omega

/-- Monotonicity of `passMulWidth`. -/
theorem passMulWidth_mono {k₁ k₂ b₁ b₂ δ₁ δ₂ : ℕ}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hδ : δ₁ ≤ δ₂) :
    passMulWidth k₁ b₁ δ₁ ≤ passMulWidth k₂ b₂ δ₂ := by
  unfold passMulWidth
  have hs : (k₁ + 1).size ≤ (k₂ + 1).size := Nat.size_le_size (by omega)
  have hd := detWidthBound_mono hk hb
  omega

/-- Monotonicity of `passInvWidth`. -/
theorem passInvWidth_mono {k₁ k₂ b₁ b₂ δ₁ δ₂ : ℕ}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hδ : δ₁ ≤ δ₂) :
    passInvWidth k₁ b₁ δ₁ ≤ passInvWidth k₂ b₂ δ₂ := by
  unfold passInvWidth
  have hs : (k₁ + 1).size ≤ (k₂ + 1).size := Nat.size_le_size (by omega)
  have hd := detWidthBound_mono hk hδ
  omega

/-! ### Semantic equations and width comparisons for Appendix A.2 bounds -/

/-- Base case `U_P(0, b) = 0`. -/
@[simp] theorem principalMulWidth_zero (b : ℕ) : principalMulWidth 0 b = 0 := rfl

/-- Step case `U_P(k + 1, b) = (k + 1) + P(k + 1, b) + k * (k + b) + 2`. -/
theorem principalMulWidth_succ (k b : ℕ) :
    principalMulWidth (k + 1) b = (k + 1) + principalMatrixWidth (k + 1) b + k * (k + b) + 2 := rfl

/-- Base case `I_P(0, b) = 0`. -/
@[simp] theorem principalInvWidth_zero (b : ℕ) : principalInvWidth 0 b = 0 := rfl

/-- Step case `I_P(k + 1, b) = (k + 1) + b + k * (k + P(k + 1, b)) + 2`. -/
theorem principalInvWidth_succ (k b : ℕ) :
    principalInvWidth (k + 1) b = (k + 1) + b + k * (k + principalMatrixWidth (k + 1) b) + 2 := rfl

/-- Base case `B_C(0, b) = b + 1`. -/
@[simp] theorem colMatrixWidth_zero (b : ℕ) : colMatrixWidth 0 b = b + 1 := rfl

/-- Step case `B_C(k + 1, b) = b + k * ((k + 1).size + 2 * (b + 1) + 6) + 1`. -/
theorem colMatrixWidth_succ (k b : ℕ) :
    colMatrixWidth (k + 1) b = b + k * ((k + 1).size + 2 * (b + 1) + 6) + 1 := rfl

/-- Base case `U_C(0, b) = 0`. -/
@[simp] theorem colMulWidth_zero (b : ℕ) : colMulWidth 0 b = 0 := rfl

/-- Step case `U_C(k + 1, b) = (k + 1).size + B_C(k + 1, b) + D(k, b)`. -/
theorem colMulWidth_succ (k b : ℕ) :
    colMulWidth (k + 1) b = (k + 1).size + colMatrixWidth (k + 1) b + detWidthBound k b := rfl

/-- Base case `I_C(0, b) = 0`. -/
@[simp] theorem colInvWidth_zero (b : ℕ) : colInvWidth 0 b = 0 := rfl

/-- Step case `I_C(k + 1, b) = (k + 1).size + b + D(k, B_C(k + 1, b))`. -/
theorem colInvWidth_succ (k b : ℕ) :
    colInvWidth (k + 1) b =
      (k + 1).size + b + detWidthBound k (colMatrixWidth (k + 1) b) := rfl

/-- Lower bound `b ≤ g(t, b)` on the principal stage boundary. -/
theorem le_principalStageBoundary (t b : ℕ) : b ≤ principalStageBoundary t b := by
  unfold principalStageBoundary; omega

/-- Lower bound `1 ≤ m(t, b)` on the principal minor width. -/
theorem one_le_principalMinorWidth (t b : ℕ) : 1 ≤ principalMinorWidth t b := by
  unfold principalMinorWidth; omega

/-- Minor-width domination `D(j + 1, b₀) ≤ m(t, b₀)` for `j ≤ t`. -/
theorem detWidthBound_le_principalMinorWidth {j t b₀ : ℕ} (hj : j ≤ t) :
    detWidthBound (j + 1) b₀ ≤ principalMinorWidth t b₀ := by
  unfold principalMinorWidth
  exact detWidthBound_le_mul_add (show j + 1 ≤ t + 1 by omega) (show b₀ ≤ b₀ + 1 by omega)

/-- Lower bound `m(t, b₀) ≤ o(t, b₀)`. -/
theorem principalMinorWidth_le_elimRow (t b₀ : ℕ) :
    principalMinorWidth t b₀ ≤ principalElimRowWidth t b₀ := by
  unfold principalElimRowWidth; omega

/-- Lower bound `b₀ ≤ o(t, b₀)`. -/
theorem le_principalElimRowWidth (t b₀ : ℕ) : b₀ ≤ principalElimRowWidth t b₀ := by
  unfold principalElimRowWidth; omega

/-- Lower bound `b₀ + m(t, b₀) + 1 ≤ o(t, b₀)`. -/
theorem add_minor_succ_le_elimRow (t b₀ : ℕ) :
    b₀ + principalMinorWidth t b₀ + 1 ≤ principalElimRowWidth t b₀ := by
  unfold principalElimRowWidth; omega

/-- Width comparison `o(t, b₀) + t * (o(t, b₀) + 1) ≤ P_stage(t, b₀)` for all `t, b₀`. -/
theorem elim_plus_red_le_principalStageWidth (t b₀ : ℕ) :
    principalElimRowWidth t b₀ + t * (principalElimRowWidth t b₀ + 1) ≤
      principalStageWidth t b₀ := by
  unfold principalStageWidth principalInnerWidth principalPivotStageWidth
    principalRedRowWidth principalRedCoeffWidth principalElimRowWidth
  have h1 : (b₀ + 1) + principalMinorWidth t b₀ + 1 ≤
      2 + (2 * ((b₀ + 1) + principalMinorWidth t b₀ + 1) + 1) +
        ((b₀ + 1) + principalMinorWidth t b₀) + 3 := by
    omega
  have hm := Nat.mul_le_mul_left t h1
  omega

/-- Stage-width domination `P_stage(t, g(t, b)) ≤ P(n, b)` for `t ≤ n`. -/
theorem principalStageWidth_le_principalMatrixWidth {t n b : ℕ} (ht : t ≤ n) :
    principalStageWidth t (principalStageBoundary t b) ≤ principalMatrixWidth n b := by
  unfold principalMatrixWidth
  have h1 := principalStageWidth_mono ht (principalStageBoundary_mono ht (le_refl b))
  omega

/-- Determinant-width domination `D(k + 1, b) ≤ P(k + 1, b)`. -/
theorem detWidthBound_le_principalMatrixWidth (k b : ℕ) :
    detWidthBound (k + 1) b ≤ principalMatrixWidth (k + 1) b := by
  have h1 : detWidthBound (k + 1) b ≤
      principalMinorWidth (k + 1) (principalStageBoundary (k + 1) b) :=
    le_trans (detWidthBound_mono (le_refl (k + 1)) (le_principalStageBoundary (k + 1) b))
      (detWidthBound_le_principalMinorWidth (show k ≤ k + 1 by omega))
  have h2 : principalMinorWidth (k + 1) (principalStageBoundary (k + 1) b) ≤
      principalStageWidth (k + 1) (principalStageBoundary (k + 1) b) := by
    unfold principalStageWidth; omega
  exact le_trans (le_trans h1 h2) (principalStageWidth_le_principalMatrixWidth (le_refl (k + 1)))

/-- Prepared principal HNF sum bound (`eq:preparedprincipal`). -/
theorem sum_le_preparedBound {n b c1 c2 c3 c4 : ℕ}
    (h1 : c1 ≤ prepBound n b) (h2 : c2 ≤ phnfBound n b)
    (h3 : c3 ≤ matMulBound n (principalMulWidth n b) 1)
    (h4 : c4 ≤ matMulBound n 1 (principalInvWidth n b)) :
    c1 + c2 + c3 + c4 ≤ preparedBound n b := by
  unfold preparedBound; omega

/-! ### Shared Hermite state transition kernel (Sections 3.2, 6.2) -/

/-- State of the shared left-row HNF transition kernel `(B, U, U⁻¹)` (Section 3.2). -/
@[ext] structure HnfState (n : ℕ) where
  /-- Current transformed matrix `B = U * A`. -/
  mat : Matrix (Fin n) (Fin n) ℤ
  /-- Accumulated left unimodular multiplier `U`. -/
  mul : Matrix (Fin n) (Fin n) ℤ
  /-- Explicit inverse `U⁻¹`. -/
  inv : Matrix (Fin n) (Fin n) ℤ

/-- Initial HNF kernel state `(A, I, I)`. -/
def HnfState.init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : HnfState n :=
  ⟨A, 1, 1⟩

/-- Matrix field of `HnfState.init A`. -/
@[simp] theorem HnfState.init_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (HnfState.init A).mat = A := by rfl

/-- Multiplier field of `HnfState.init A`. -/
@[simp] theorem HnfState.init_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (HnfState.init A).mul = 1 := by rfl

/-- Inverse field of `HnfState.init A`. -/
@[simp] theorem HnfState.init_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (HnfState.init A).inv = 1 := by rfl

/-- Validity invariant of an `HnfState` relative to input `A`:
`U * A = B`, `U⁻¹ * B = A`, `U⁻¹ * U = I`, and `U * U⁻¹ = I`. -/
structure HnfStateValid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (st : HnfState n) : Prop where
  /-- Forward invariant `U * A = B`. -/
  mul_eq : st.mul * A = st.mat
  /-- Reverse invariant `U⁻¹ * B = A`. -/
  inv_eq : st.inv * st.mat = A
  /-- Left-inverse identity `U⁻¹ * U = I`. -/
  inv_mul : st.inv * st.mul = 1
  /-- Right-inverse identity `U * U⁻¹ = I`. -/
  mul_inv : st.mul * st.inv = 1

/-- Initial state `(A, I, I)` is valid for `A`. -/
theorem HnfStateValid.init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    HnfStateValid A (HnfState.init A) where
  mul_eq := Matrix.one_mul A
  inv_eq := Matrix.one_mul A
  inv_mul := Matrix.one_mul 1
  mul_inv := Matrix.one_mul 1

/-- A valid HNF state preserves `|det B| = |det A|`. -/
theorem HnfStateValid.natAbs_det_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (hv : HnfStateValid A st) : st.mat.det.natAbs = A.det.natAbs := by
  have hu : st.mul.det.natAbs = 1 := by
    have h1 : st.mul.det * st.inv.det = 1 := by
      rw [← Matrix.det_mul, hv.mul_inv, Matrix.det_one]
    have h2 : st.mul.det.natAbs * st.inv.det.natAbs = 1 := by
      rw [← Int.natAbs_mul, h1]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h2
  rw [← hv.mul_eq, Matrix.det_mul, Int.natAbs_mul, hu, one_mul]

/-- A valid HNF state preserves nonsingularity. -/
theorem HnfStateValid.det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (hv : HnfStateValid A st) (hA : A.det ≠ 0) : st.mat.det ≠ 0 := by
  intro h0
  have := hv.natAbs_det_eq
  rw [h0] at this
  exact hA (Int.natAbs_eq_zero.mp this.symm)

/-- The three scalar transition forms of the shared HNF kernel (Section 3.2, Section 6.2):
Bezout elimination (binding one shared `BoundedBezoutResult`), reduction above a pivot
(binding one `DivModResult`), and row normalization (`normUnitVal`). -/
inductive HnfScalarStep (n : ℕ) where
  /-- Bezout elimination on distinct rows `(i, j)` sharing a single stored `BoundedBezoutResult`. -/
  | bezout (i j : Fin n) (hij : i ≠ j) (x y : ℤ)
      (run : BoundedBezoutResult) (hrun : run = boundedBezoutRun x y)
  /-- Reduction above a pivot adding `-run.quot` times row `j` to row `i`. -/
  | reduceAbove (i j : Fin n) (hij : i ≠ j) (a b : ℤ)
      (run : DivModResult) (hrun : run = signMagnitudeDivModRun a b)
  /-- Row normalization scaling row `i` by `normUnitVal x ∈ {1, -1}`. -/
  | normalize (i : Fin n) (x : ℤ)

/-- Reversible elementary row transformation `(F, F⁻¹)` generated by an `HnfScalarStep`.
For `.bezout`, `F` and `F⁻¹` are built directly from the stored `run` (Proposition 6.1). -/
def HnfScalarStep.step {n : ℕ} : HnfScalarStep n → ReversibleStep n
  | .bezout i j hij x y run hrun =>
      have hspec := boundedBezoutRun_spec x y
      bezoutRowStepOfRun i j hij run
        (by rw [hrun]; exact hspec.2.2.2.2.1)
        (by rw [hrun]; exact hspec.2.2.2.2.2.1)
  | .reduceAbove i j hij _ _ run _ =>
      rowAddStep i j hij (-run.quot)
  | .normalize i x =>
      rowScaleStep i (normUnitVal x) (normUnitVal_mul_self x)

/-- Arithmetic leaf charge generated by an `HnfScalarStep`.
For `.bezout`, the charge leaf references the exact same stored `run` as `.step`. -/
def HnfScalarStep.charge {n : ℕ} : HnfScalarStep n → ArithCharge
  | .bezout _ _ _ x y run hrun => .bezoutBlock x y run hrun
  | .reduceAbove _ _ _ a b run hrun => .divMod a b run hrun
  | .normalize _ x => .normUnit x

/-- Operand bit-length upper bound predicate for an `HnfScalarStep`. -/
def HnfScalarStep.OperandBound {n : ℕ} (w : ℕ) : HnfScalarStep n → Prop
  | .bezout _ _ _ x y _ _ => integerBitLength x ≤ w ∧ integerBitLength y ≤ w
  | .reduceAbove _ _ _ a b _ _ => integerBitLength a ≤ w ∧ integerBitLength b ≤ w
  | .normalize _ x => integerBitLength x ≤ w

/-- Every `HnfScalarStep` whose operands have bit length `≤ w` has charge cost `≤ Scalar(w)`. -/
theorem HnfScalarStep.charge_cost_le {n w : ℕ} {sc : HnfScalarStep n}
    (hw : sc.OperandBound w) : sc.charge.cost ≤ scalarBound w := by
  cases sc with
  | bezout i j hij x y run hrun =>
    simp only [HnfScalarStep.charge, ArithCharge.cost_bezoutBlock]
    rw [hrun]
    exact boundedBezoutRun_cost_le hw.1 hw.2
  | reduceAbove i j hij a b run hrun =>
    simp only [HnfScalarStep.charge, ArithCharge.cost_divMod]
    rw [hrun]
    have hd := le_trans (signMagnitudeDivModRun_cost_le a b) (divCost_mono hw.1 hw.2)
    exact le_trans hd (divCost_le_scalarBound w)
  | normalize i x =>
    simp only [HnfScalarStep.charge, ArithCharge.cost_normUnit]
    exact le_trans (by omega) (two_le_scalarBound w)

/-- Entry formula for multiplying on the left by `(HnfScalarStep.bezout ...).step.fwd`. -/
theorem HnfScalarStep.step_bezout_mul_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (x y : ℤ) (run : BoundedBezoutResult) (hrun : run = boundedBezoutRun x y)
    (M : Matrix (Fin n) (Fin n) ℤ) (a c : Fin n) :
    ((HnfScalarStep.bezout i j hij x y run hrun).step.fwd * M) a c =
      if a = i then run.fwdMat 0 0 * M i c + run.fwdMat 0 1 * M j c
      else if a = j then run.fwdMat 1 0 * M i c + run.fwdMat 1 1 * M j c
      else M a c :=
  bezoutRowStepOfRun_mul_apply i j hij run _ _ M a c

/-- Reversible step of `.reduceAbove`. -/
@[simp] theorem HnfScalarStep.step_reduceAbove {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a b : ℤ) (run : DivModResult) (hrun : run = signMagnitudeDivModRun a b) :
    (HnfScalarStep.reduceAbove i j hij a b run hrun).step = rowAddStep i j hij (-run.quot) := by
  rfl

/-- Reversible step of `.normalize`. -/
@[simp] theorem HnfScalarStep.step_normalize {n : ℕ} (i : Fin n) (x : ℤ) :
    (HnfScalarStep.normalize i x).step = rowScaleStep i (normUnitVal x) (normUnitVal_mul_self x) :=
  by rfl

/-- Operand bound of `.bezout`. -/
theorem HnfScalarStep.operandBound_bezout {n w : ℕ} (i j : Fin n) (hij : i ≠ j)
    (x y : ℤ) (run : BoundedBezoutResult) (hrun : run = boundedBezoutRun x y)
    (hx : integerBitLength x ≤ w) (hy : integerBitLength y ≤ w) :
    (HnfScalarStep.bezout i j hij x y run hrun).OperandBound w :=
  ⟨hx, hy⟩

/-- Operand bound of `.reduceAbove`. -/
theorem HnfScalarStep.operandBound_reduceAbove {n w : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a b : ℤ) (run : DivModResult) (hrun : run = signMagnitudeDivModRun a b)
    (ha : integerBitLength a ≤ w) (hb : integerBitLength b ≤ w) :
    (HnfScalarStep.reduceAbove i j hij a b run hrun).OperandBound w :=
  ⟨ha, hb⟩

/-- Operand bound of `.normalize`. -/
theorem HnfScalarStep.operandBound_normalize {n w : ℕ} (i : Fin n) (x : ℤ)
    (hx : integerBitLength x ≤ w) :
    (HnfScalarStep.normalize i x).OperandBound w :=
  hx

/-- Pure application of a reversible step `(F, F⁻¹)` to an `HnfState`. -/
def applyStepPure {n : ℕ} (st : HnfState n) (s : ReversibleStep n) : HnfState n :=
  ⟨s.fwd * st.mat, s.fwd * st.mul, st.inv * s.inv⟩

/-- Matrix field of `applyStepPure`. -/
@[simp] theorem applyStepPure_mat {n : ℕ} (st : HnfState n) (s : ReversibleStep n) :
    (applyStepPure st s).mat = s.fwd * st.mat := by rfl

/-- Multiplier field of `applyStepPure`. -/
@[simp] theorem applyStepPure_mul {n : ℕ} (st : HnfState n) (s : ReversibleStep n) :
    (applyStepPure st s).mul = s.fwd * st.mul := by rfl

/-- Inverse field of `applyStepPure`. -/
@[simp] theorem applyStepPure_inv {n : ℕ} (st : HnfState n) (s : ReversibleStep n) :
    (applyStepPure st s).inv = st.inv * s.inv := by rfl

/-- Applying a reversible step preserves `HnfStateValid`. -/
theorem HnfStateValid.applyStep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (hv : HnfStateValid A st) (s : ReversibleStep n) :
    HnfStateValid A (applyStepPure st s) where
  mul_eq := by
    dsimp only [applyStepPure]
    rw [Matrix.mul_assoc, hv.mul_eq]
  inv_eq := by
    dsimp only [applyStepPure]
    calc st.inv * s.inv * (s.fwd * st.mat)
        = st.inv * (s.inv * s.fwd) * st.mat := by simp only [Matrix.mul_assoc]
      _ = st.inv * 1 * st.mat := by rw [s.inv_mul]
      _ = A := by rw [Matrix.mul_one, hv.inv_eq]
  inv_mul := by
    dsimp only [applyStepPure]
    calc st.inv * s.inv * (s.fwd * st.mul)
        = st.inv * (s.inv * s.fwd) * st.mul := by simp only [Matrix.mul_assoc]
      _ = st.inv * 1 * st.mul := by rw [s.inv_mul]
      _ = 1 := by rw [Matrix.mul_one, hv.inv_mul]
  mul_inv := by
    dsimp only [applyStepPure]
    calc s.fwd * st.mul * (st.inv * s.inv)
        = s.fwd * (st.mul * st.inv) * s.inv := by simp only [Matrix.mul_assoc]
      _ = s.fwd * 1 * s.inv := by rw [hv.mul_inv]
      _ = 1 := by rw [Matrix.mul_one, s.mul_inv]

/-- One instrumented HNF transition executing a scalar step and three dense matrix products
`B' = F * B`, `U' = F * U`, `U'⁻¹ = U⁻¹ * F⁻¹` (Sections 3.2, 6.2). -/
structure HnfTransition (n : ℕ) where
  /-- Incoming state `(B, U, U⁻¹)`. -/
  src : HnfState n
  /-- Outgoing state `(B', U', U'⁻¹)`. -/
  dst : HnfState n
  /-- Scalar step (carrying the shared Bezout / divMod / unit run). -/
  scalar : HnfScalarStep n
  /-- Instrumented product `F * B`. -/
  matProd : Matrix (Fin n) (Fin n) ℤ × List ArithCharge
  /-- Instrumented product `F * U`. -/
  mulProd : Matrix (Fin n) (Fin n) ℤ × List ArithCharge
  /-- Instrumented product `U⁻¹ * F⁻¹`. -/
  invProd : Matrix (Fin n) (Fin n) ℤ × List ArithCharge
  /-- Proof that `matProd` is `matMulExec scalar.step.fwd src.mat`. -/
  hmat : matProd = matMulExec scalar.step.fwd src.mat
  /-- Proof that `mulProd` is `matMulExec scalar.step.fwd src.mul`. -/
  hmul : mulProd = matMulExec scalar.step.fwd src.mul
  /-- Proof that `invProd` is `matMulExec src.inv scalar.step.inv`. -/
  hinv : invProd = matMulExec src.inv scalar.step.inv
  /-- Proof that `dst.mat = matProd.1`. -/
  hdst_mat : dst.mat = matProd.1
  /-- Proof that `dst.mul = mulProd.1`. -/
  hdst_mul : dst.mul = mulProd.1
  /-- Proof that `dst.inv = invProd.1`. -/
  hdst_inv : dst.inv = invProd.1

/-- Execute one instrumented HNF transition from state `st` and scalar step `sc`. -/
def execHnfTransition {n : ℕ} (st : HnfState n) (sc : HnfScalarStep n) : HnfTransition n :=
  let mp := matMulExec sc.step.fwd st.mat
  let up := matMulExec sc.step.fwd st.mul
  let ip := matMulExec st.inv sc.step.inv
  ⟨st, ⟨mp.1, up.1, ip.1⟩, sc, mp, up, ip, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete charge list emitted by one `HnfTransition`: the scalar leaf followed by the
three dense product traces. -/
def HnfTransition.trace {n : ℕ} (tr : HnfTransition n) : List ArithCharge :=
  [tr.scalar.charge] ++ tr.matProd.2 ++ tr.mulProd.2 ++ tr.invProd.2

/-- Alignment: every `HnfTransition` refines `applyStepPure tr.src tr.scalar.step`. -/
theorem HnfTransition.dst_eq_pure {n : ℕ} (tr : HnfTransition n) :
    tr.dst = applyStepPure tr.src tr.scalar.step := by
  ext i j
  · rw [tr.hdst_mat, tr.hmat, matMulExec_val]; rfl
  · rw [tr.hdst_mul, tr.hmul, matMulExec_val]; rfl
  · rw [tr.hdst_inv, tr.hinv, matMulExec_val]; rfl

/-- Cost bound for one `HnfTransition`: using `F = U' * U⁻¹` and `F⁻¹ = U * (U')⁻¹`,
both `F` and `F⁻¹` have width `≤ ρ(n, w_mul, w_inv)`, giving the exact dense-replay formula. -/
theorem HnfTransition.cost_le {n w_op w_mat w_mul w_inv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {tr : HnfTransition n}
    (hv : HnfStateValid A tr.src)
    (hop : tr.scalar.OperandBound w_op)
    (hmat : matrixBitLength tr.src.mat ≤ w_mat)
    (hmul_src : matrixBitLength tr.src.mul ≤ w_mul)
    (hinv_src : matrixBitLength tr.src.inv ≤ w_inv)
    (hmul_dst : matrixBitLength tr.dst.mul ≤ w_mul)
    (hinv_dst : matrixBitLength tr.dst.inv ≤ w_inv) :
    traceCost tr.trace ≤ scalarBound w_op +
      (matMulBound n (transformWidth n w_mul w_inv) w_mat +
        2 * matMulBound n (transformWidth n w_mul w_inv) (transformWidth n w_mul w_inv)) := by
  have hdst := tr.dst_eq_pure
  have hF_eq : tr.scalar.step.fwd = tr.dst.mul * tr.src.inv := by
    rw [hdst]
    dsimp only [applyStepPure]
    rw [Matrix.mul_assoc, hv.mul_inv, Matrix.mul_one]
  have hFinv_eq : tr.scalar.step.inv = tr.src.mul * tr.dst.inv := by
    rw [hdst]
    dsimp only [applyStepPure]
    rw [← Matrix.mul_assoc, hv.mul_inv, Matrix.one_mul]
  have hF_bl : matrixBitLength tr.scalar.step.fwd ≤ transformWidth n w_mul w_inv := by
    rw [hF_eq]
    exact matrixBitLength_mul_le hmul_dst hinv_src
  have hFinv_bl : matrixBitLength tr.scalar.step.inv ≤ transformWidth n w_mul w_inv := by
    rw [hFinv_eq]
    exact matrixBitLength_mul_le hmul_src hinv_dst
  have hmul_le_ρ : w_mul ≤ transformWidth n w_mul w_inv := by
    unfold transformWidth; omega
  have hinv_le_ρ : w_inv ≤ transformWidth n w_mul w_inv := by
    unfold transformWidth; omega
  have hc_sc := tr.scalar.charge_cost_le hop
  have hc_mat : traceCost tr.matProd.2 ≤ matMulBound n (transformWidth n w_mul w_inv) w_mat := by
    rw [tr.hmat]
    exact matMulExec_cost_le hF_bl hmat
  have hc_mul : traceCost tr.mulProd.2 ≤
      matMulBound n (transformWidth n w_mul w_inv) (transformWidth n w_mul w_inv) := by
    rw [tr.hmul]
    exact matMulExec_cost_le hF_bl (le_trans hmul_src hmul_le_ρ)
  have hc_inv : traceCost tr.invProd.2 ≤
      matMulBound n (transformWidth n w_mul w_inv) (transformWidth n w_mul w_inv) := by
    rw [tr.hinv]
    exact matMulExec_cost_le (le_trans hinv_src hinv_le_ρ) hFinv_bl
  unfold HnfTransition.trace
  simp only [traceCost_append, traceCost_cons, traceCost_nil]
  omega

/-- Inductive chain predicate connecting an initial state `init`, a transition list `ts`,
and the resulting state `final`. -/
def HnfChain {n : ℕ} : HnfState n → List (HnfTransition n) → HnfState n → Prop
  | init, [], final => final = init
  | init, tr :: rest, final => tr.src = init ∧ HnfChain tr.dst rest final

/-- Appending one transition to the end of an `HnfChain`. -/
theorem HnfChain.append_singleton {n : ℕ} {init mid : HnfState n} {ts : List (HnfTransition n)}
    (hc : HnfChain init ts mid) {tr : HnfTransition n} (hsrc : tr.src = mid) :
    HnfChain init (ts ++ [tr]) tr.dst := by
  induction ts generalizing init with
  | nil =>
    simp only [HnfChain] at hc
    simp only [List.nil_append, HnfChain]
    exact ⟨by rw [hsrc, hc], trivial⟩
  | cons t rest ih =>
    simp only [HnfChain] at hc
    simp only [List.cons_append, HnfChain]
    exact ⟨hc.1, ih hc.2⟩

/-- Every transition in a valid `HnfChain` from `HnfState.init A` has valid `src` and `dst`. -/
theorem HnfChain.valid_of_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {init final : HnfState n} {ts : List (HnfTransition n)}
    (hinit : HnfStateValid A init) (hc : HnfChain init ts final) :
    HnfStateValid A final ∧ ∀ tr ∈ ts, HnfStateValid A tr.src ∧ HnfStateValid A tr.dst := by
  induction ts generalizing init with
  | nil =>
    simp only [HnfChain] at hc
    subst hc
    exact ⟨hinit, fun _ h ↦ by cases h⟩
  | cons t rest ih =>
    simp only [HnfChain] at hc
    have ht_src : HnfStateValid A t.src := hc.1 ▸ hinit
    have ht_dst : HnfStateValid A t.dst := by
      rw [t.dst_eq_pure]
      exact ht_src.applyStep t.scalar.step
    have hrest := ih ht_dst hc.2
    refine ⟨hrest.1, ?_⟩
    intro tr hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨ht_src, ht_dst⟩
    · exact hrest.2 tr hmem'

/-- Covered HNF execution sequence bundling the resulting state, the exact transition list,
the flattened trace, and the chain and coverage proofs (Section 6.2, Proposition 6.1). -/
structure HnfCoveredExec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) where
  /-- Final HNF state `(B, U, U⁻¹)`. -/
  state : HnfState n
  /-- Exact sequence of executed transitions. -/
  transitions : List (HnfTransition n)
  /-- Flattened trace concatenating every transition trace once in order. -/
  trace : List ArithCharge
  /-- Chain connecting `HnfState.init A` to `state` along `transitions`. -/
  chain : HnfChain (HnfState.init A) transitions state
  /-- Coverage identity: `trace` is the concatenation of all transition traces. -/
  htrace : trace = (transitions.map HnfTransition.trace).flatten

/-- Source state of `execHnfTransition st sc`. -/
@[simp] theorem execHnfTransition_src {n : ℕ} (st : HnfState n) (sc : HnfScalarStep n) :
    (execHnfTransition st sc).src = st := by rfl

/-- Scalar step of `execHnfTransition st sc`. -/
@[simp] theorem execHnfTransition_scalar {n : ℕ} (st : HnfState n) (sc : HnfScalarStep n) :
    (execHnfTransition st sc).scalar = sc := by rfl

/-- Empty covered execution starting at `HnfState.init A`. -/
def HnfCoveredExec.init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : HnfCoveredExec A where
  state := HnfState.init A
  transitions := []
  trace := []
  chain := rfl
  htrace := rfl

/-- State of `HnfCoveredExec.init A`. -/
@[simp] theorem HnfCoveredExec.init_state {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (HnfCoveredExec.init A).state = HnfState.init A := by rfl

/-- Transitions of `HnfCoveredExec.init A`. -/
@[simp] theorem HnfCoveredExec.init_transitions {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (HnfCoveredExec.init A).transitions = [] := by rfl

/-- Trace of `HnfCoveredExec.init A`. -/
@[simp] theorem HnfCoveredExec.init_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (HnfCoveredExec.init A).trace = [] := by rfl

/-- Extend a covered execution by one instrumented scalar step `sc`. -/
def HnfCoveredExec.step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (ex : HnfCoveredExec A) (sc : HnfScalarStep n) : HnfCoveredExec A :=
  let tr := execHnfTransition ex.state sc
  { state := tr.dst
    transitions := ex.transitions ++ [tr]
    trace := ex.trace ++ tr.trace
    chain := ex.chain.append_singleton rfl
    htrace := by
      rw [ex.htrace, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil] }

/-- Transitions of `ex.step sc`. -/
@[simp] theorem HnfCoveredExec.step_transitions {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (ex : HnfCoveredExec A) (sc : HnfScalarStep n) :
    (ex.step sc).transitions = ex.transitions ++ [execHnfTransition ex.state sc] := by rfl

/-- State of `ex.step sc` equals `(execHnfTransition ex.state sc).dst`. -/
theorem HnfCoveredExec.step_state_eq_dst {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (ex : HnfCoveredExec A) (sc : HnfScalarStep n) :
    (ex.step sc).state = (execHnfTransition ex.state sc).dst := by rfl

/-- The final state of any `HnfCoveredExec A` satisfies `HnfStateValid A`. -/
theorem HnfCoveredExec.valid {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (ex : HnfCoveredExec A) :
    HnfStateValid A ex.state :=
  (ex.chain.valid_of_mem (HnfStateValid.init A)).1

/-- Unified trace cost bound for any `HnfCoveredExec A`: if the transition count is `≤ s`,
each transition has operand width `≤ w_op`, matrix width `≤ w_mat`, and multiplier widths
`≤ w_mul, w_inv`, then `traceCost ex.trace ≤ s * Scalar(w_op) + Dense(...)`. -/
theorem HnfCoveredExec.cost_le {n s w_op w_mat w_mul w_inv : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (ex : HnfCoveredExec A)
    (hlen : ex.transitions.length ≤ s)
    (hstep : ∀ tr ∈ ex.transitions,
      tr.scalar.OperandBound w_op ∧
      matrixBitLength tr.src.mat ≤ w_mat ∧
      matrixBitLength tr.src.mul ≤ w_mul ∧
      matrixBitLength tr.src.inv ≤ w_inv ∧
      matrixBitLength tr.dst.mul ≤ w_mul ∧
      matrixBitLength tr.dst.inv ≤ w_inv) :
    traceCost ex.trace ≤ s * scalarBound w_op + denseReplayBound n s w_mat w_mul w_inv := by
  have hval := (ex.chain.valid_of_mem (HnfStateValid.init A)).2
  set stepBound := scalarBound w_op +
    (matMulBound n (transformWidth n w_mul w_inv) w_mat +
      2 * matMulBound n (transformWidth n w_mul w_inv) (transformWidth n w_mul w_inv))
  have hsum : ∀ (ts : List (HnfTransition n)),
      (∀ tr ∈ ts, traceCost tr.trace ≤ stepBound) →
      traceCost (ts.map HnfTransition.trace).flatten ≤ ts.length * stepBound := by
    intro ts
    induction ts with
    | nil =>
      intro _; simp
    | cons tr rest ih =>
      intro hall
      simp only [List.map_cons, List.flatten_cons, traceCost_append, List.length_cons, Nat.succ_mul]
      have h1 := hall tr (List.mem_cons_self ..)
      have h2 := ih fun t ht ↦ hall t (List.mem_cons_of_mem _ ht)
      omega
  have hall : ∀ tr ∈ ex.transitions, traceCost tr.trace ≤ stepBound := by
    intro tr hmem
    have htr := hstep tr hmem
    exact tr.cost_le (hval tr hmem).1 htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1
      htr.2.2.2.2.1 htr.2.2.2.2.2
  have htot : traceCost ex.trace ≤ s * stepBound := by
    rw [ex.htrace]
    exact le_trans (hsum ex.transitions hall) (Nat.mul_le_mul_right stepBound hlen)
  unfold denseReplayBound
  calc traceCost ex.trace
      ≤ s * stepBound := htot
    _ = s * scalarBound w_op +
        s * (matMulBound n (transformWidth n w_mul w_inv) w_mat +
          2 * matMulBound n (transformWidth n w_mul w_inv) (transformWidth n w_mul w_inv)) := by
        rw [Nat.mul_add]

/-! ### Bounded-column HNF (Section 3.3, Section 7.2, Appendix A.2) -/

/-- Pure Bezout loop for bounded-column HNF eliminating rows `1, ..., r` of column `0`
into row `0`. -/
def boundedColumnLoopPure {k : ℕ} :
    HnfState (k + 1) → (r : ℕ) → r ≤ k → HnfState (k + 1)
  | st, 0, _ => st
  | st, r + 1, hr =>
      let prev := boundedColumnLoopPure st r (Nat.le_of_succ_le hr)
      let rowIdx : Fin (k + 1) := ⟨r + 1, by omega⟩
      let hne : (0 : Fin (k + 1)) ≠ rowIdx := by
        intro h; exact Nat.succ_ne_zero r (congrArg Fin.val h).symm
      applyStepPure prev (bezoutRowStep 0 rowIdx hne (prev.mat 0 0) (prev.mat rowIdx 0))

/-- Pure bounded-column HNF on an `n × n` matrix (normalizes row `0`, then eliminates rows `1..k`
in column `0` via Bezout steps). -/
def boundedColumnHnfPure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : HnfState n :=
  match n, A with
  | 0, A => HnfState.init A
  | k + 1, A =>
      let st0 := applyStepPure (HnfState.init A)
        (rowScaleStep 0 (normUnitVal (A 0 0)) (normUnitVal_mul_self (A 0 0)))
      boundedColumnLoopPure st0 k (le_refl k)

/-- Instrumented Bezout loop for bounded-column HNF returning a covered execution. -/
def boundedColumnLoopExec {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} :
    HnfCoveredExec A → (r : ℕ) → r ≤ k → HnfCoveredExec A
  | ex, 0, _ => ex
  | ex, r + 1, hr =>
      let prev := boundedColumnLoopExec ex r (Nat.le_of_succ_le hr)
      let rowIdx : Fin (k + 1) := ⟨r + 1, by omega⟩
      let hne : (0 : Fin (k + 1)) ≠ rowIdx := by
        intro h; exact Nat.succ_ne_zero r (congrArg Fin.val h).symm
      let x := prev.state.mat 0 0
      let y := prev.state.mat rowIdx 0
      prev.step (.bezout 0 rowIdx hne x y (boundedBezoutRun x y) rfl)

/-- Instrumented bounded-column HNF returning a covered execution (`HnfCoveredExec A`). -/
def boundedColumnHnfExec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : HnfCoveredExec A :=
  match n, A with
  | 0, A => HnfCoveredExec.init A
  | k + 1, A =>
      let ex0 := (HnfCoveredExec.init A).step (.normalize 0 (A 0 0))
      boundedColumnLoopExec ex0 k (le_refl k)

/-- `HnfCoveredExec.step` updates the state by `applyStepPure`. -/
theorem HnfCoveredExec.step_state {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (ex : HnfCoveredExec A) (sc : HnfScalarStep n) :
    (ex.step sc).state = applyStepPure ex.state sc.step :=
  (execHnfTransition ex.state sc).dst_eq_pure

/-- Two `ReversibleStep`s with equal forward matrices are equal. -/
theorem ReversibleStep.eq_of_fwd_eq {n : ℕ} {s₁ s₂ : ReversibleStep n}
    (hf : s₁.fwd = s₂.fwd) : s₁ = s₂ := by
  have hi : s₁.inv = s₂.inv := by
    calc s₁.inv = s₁.inv * 1 := (Matrix.mul_one _).symm
      _ = s₁.inv * (s₂.fwd * s₂.inv) := by rw [s₂.mul_inv]
      _ = (s₁.inv * s₁.fwd) * s₂.inv := by rw [← hf, Matrix.mul_assoc]
      _ = s₂.inv := by rw [s₁.inv_mul, Matrix.one_mul]
  cases s₁; cases s₂
  simp only [ReversibleStep.mk.injEq] at hf hi ⊢
  exact ⟨hf, hi⟩

/-- The reversible step of `.bezout` on `boundedBezoutRun x y` is `bezoutRowStep`. -/
theorem HnfScalarStep.step_bezout {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x y : ℤ) :
    (HnfScalarStep.bezout i j hij x y (boundedBezoutRun x y) rfl).step =
      bezoutRowStep i j hij x y := by
  apply ReversibleStep.eq_of_fwd_eq
  have hmul : (HnfScalarStep.bezout i j hij x y (boundedBezoutRun x y) rfl).step.fwd * 1 =
      (bezoutRowStep i j hij x y).fwd * 1 := by
    ext a c
    dsimp only [HnfScalarStep.step]
    rw [bezoutRowStepOfRun_mul_apply, bezoutRowStep_mul_apply]
  simpa using hmul

private theorem boundedColumnLoopExec_val {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (ex : HnfCoveredExec A) :
    ∀ (r : ℕ) (hr : r ≤ k),
      (boundedColumnLoopExec ex r hr).state = boundedColumnLoopPure ex.state r hr := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    simp only [boundedColumnLoopExec, boundedColumnLoopPure]
    rw [HnfCoveredExec.step_state, HnfScalarStep.step_bezout, ih (Nat.le_of_succ_le hr)]

/-- Alignment: `boundedColumnHnfExec` computes the exact same state as `boundedColumnHnfPure`. -/
theorem boundedColumnHnfExec_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (boundedColumnHnfExec A).state = boundedColumnHnfPure A := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [boundedColumnHnfExec, boundedColumnHnfPure]
    rw [boundedColumnLoopExec_val]
    congr 1
    simp only [HnfCoveredExec.step]
    exact (execHnfTransition _ _).dst_eq_pure

private theorem boundedColumnLoopExec_spec {k b : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} (hA : matrixBitLength A ≤ b) :
    let ex0 := (HnfCoveredExec.init A).step (.normalize 0 (A 0 0))
    ∀ (r : ℕ) (hr : r ≤ k),
      let ex := boundedColumnLoopExec ex0 r hr
      0 ≤ ex.state.mat 0 0 ∧
      (∀ i : Fin (k + 1), i.val ≤ r → ex.state.mat 0 0 ∣ A i 0) ∧
      (ex.state.mat 0 0 = 0 ↔ ∀ i : Fin (k + 1), i.val ≤ r → A i 0 = 0) ∧
      (∀ i : Fin (k + 1), 0 < i.val → i.val ≤ r → ex.state.mat i 0 = 0) ∧
      (∀ i j : Fin (k + 1), r < i.val → ex.state.mat i j = A i j) ∧
      matrixBitLength ex.state.mat ≤ b + r * (b + 2) + 1 ∧
      ex.transitions.length = r + 1 ∧
      (∀ tr ∈ ex.transitions,
        tr.scalar.OperandBound b ∧
        matrixBitLength tr.src.mat ≤ colMatrixWidth (k + 1) b ∧
        matrixBitLength tr.dst.mat ≤ colMatrixWidth (k + 1) b) := by
  intro ex0 r
  have hex0_eq : ex0.state = applyStepPure (HnfState.init A)
      (rowScaleStep 0 (normUnitVal (A 0 0)) (normUnitVal_mul_self (A 0 0))) :=
    (execHnfTransition _ _).dst_eq_pure
  have hex0_mat : ∀ i j : Fin (k + 1),
      ex0.state.mat i j = if i = 0 then normUnitVal (A 0 0) * A 0 j else A i j := by
    intro i j
    rw [hex0_eq]
    exact rowScaleStep_mul_apply 0 _ _ A i j
  have hex0_bl : matrixBitLength ex0.state.mat ≤ b := by
    rw [matrixBitLength_le_iff]
    intro i j
    rw [hex0_mat]
    split_ifs
    · have hu_abs : (normUnitVal (A 0 0)).natAbs = 1 := by
        have h1 : (normUnitVal (A 0 0)).natAbs * (normUnitVal (A 0 0)).natAbs = 1 := by
          rw [← Int.natAbs_mul, normUnitVal_mul_self]; rfl
        exact Nat.eq_one_of_mul_eq_one_right h1
      have h1 : (normUnitVal (A 0 0) * A 0 j).natAbs = (A 0 j).natAbs := by
        rw [Int.natAbs_mul, hu_abs, one_mul]
      change (normUnitVal (A 0 0) * A 0 j).natAbs.size ≤ b
      rw [h1]
      exact le_trans (integerBitLength_entry_le_matrixBitLength A 0 j) hA
    · exact le_trans (integerBitLength_entry_le_matrixBitLength A i j) hA
  have hbc_ge : ∀ m ≤ k, b + m * (b + 2) + 1 ≤ colMatrixWidth (k + 1) b := by
    intro m hm
    simp only [colMatrixWidth]
    have hmul := Nat.mul_le_mul hm (show b + 2 ≤ (k + 1).size + 2 * (b + 1) + 6 by omega)
    omega
  induction r with
  | zero =>
    intro hr
    dsimp only [boundedColumnLoopExec]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hex0_mat 0 0]; simp only [↓reduceIte, normUnitVal_mul]; exact Int.natCast_nonneg _
    · intro i hi
      have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst hi0
      rw [hex0_mat 0 0]; simp only [↓reduceIte]
      exact ⟨normUnitVal (A 0 0), by
        rw [mul_comm (normUnitVal (A 0 0) * A 0 0), ← mul_assoc, normUnitVal_mul_self, one_mul]⟩
    · constructor
      · intro h0 i hi
        have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
        subst hi0
        rw [hex0_mat 0 0] at h0
        simp only [↓reduceIte] at h0
        have hu : normUnitVal (A 0 0) ≠ 0 := by
          intro hu0; have := normUnitVal_mul_self (A 0 0); rw [hu0] at this; norm_num at this
        exact (mul_eq_zero.mp h0).resolve_left hu
      · intro hall
        rw [hex0_mat 0 0]
        simp [hall 0 (by simp)]
    · intro i hpos hle; omega
    · intro i j hgt
      rw [hex0_mat i j]
      have hne : i ≠ 0 := by intro h; subst h; simp at hgt
      simp [hne]
    · omega
    · rfl
    · intro tr hmem
      simp only [ex0, HnfCoveredExec.step, HnfCoveredExec.init, List.nil_append,
        List.mem_singleton] at hmem
      subst hmem
      refine ⟨le_trans (integerBitLength_entry_le_matrixBitLength A 0 0) hA, ?_, ?_⟩
      · exact le_trans hA (le_trans (by omega) (hbc_ge 0 (Nat.zero_le k)))
      · exact le_trans hex0_bl (le_trans (by omega) (hbc_ge 0 (Nat.zero_le k)))
  | succ r ih =>
    intro hr
    have hprev := ih (Nat.le_of_succ_le hr)
    set prev := boundedColumnLoopExec ex0 r (Nat.le_of_succ_le hr)
    set rowIdx : Fin (k + 1) := ⟨r + 1, by omega⟩
    have hne : (0 : Fin (k + 1)) ≠ rowIdx := by
      intro h; exact Nat.succ_ne_zero r (congrArg Fin.val h).symm
    set x := prev.state.mat 0 0
    set y := prev.state.mat rowIdx 0
    set bz := boundedBezoutRun x y
    have hbz := boundedBezoutRun_spec x y
    set tr := execHnfTransition prev.state (.bezout 0 rowIdx hne x y bz rfl)
    have htr_dst : tr.dst = applyStepPure prev.state
        (HnfScalarStep.bezout 0 rowIdx hne x y bz rfl).step :=
      tr.dst_eq_pure
    have htr_mat : ∀ a c : Fin (k + 1),
        tr.dst.mat a c =
          if a = 0 then bz.fwdMat 0 0 * prev.state.mat 0 c + bz.fwdMat 0 1 * prev.state.mat rowIdx c
          else if a = rowIdx then
            bz.fwdMat 1 0 * prev.state.mat 0 c + bz.fwdMat 1 1 * prev.state.mat rowIdx c
          else prev.state.mat a c := by
      intro a c
      rw [htr_dst]
      exact bezoutRowStepOfRun_mul_apply 0 rowIdx hne bz _ _ prev.state.mat a c
    have hy_eq : ∀ c : Fin (k + 1), prev.state.mat rowIdx c = A rowIdx c :=
      fun c ↦ hprev.2.2.2.2.1 rowIdx c (by simp [rowIdx])
    have hx_bl : integerBitLength x ≤ b := by
      by_cases hx0 : x = 0
      · rw [hx0, integerBitLength_zero]; exact Nat.zero_le b
      · have hnotall : ¬ (∀ i : Fin (k + 1), i.val ≤ r → A i 0 = 0) := fun hall ↦
          hx0 (hprev.2.2.1.mpr hall)
        push Not at hnotall
        obtain ⟨i₀, hi₀_le, hi₀_ne⟩ := hnotall
        exact le_trans (integerBitLength_le_of_dvd hi₀_ne (hprev.2.1 i₀ hi₀_le))
          (le_trans (integerBitLength_entry_le_matrixBitLength A i₀ 0) hA)
    have hy_bl : integerBitLength y ≤ b := by
      change integerBitLength (prev.state.mat rowIdx 0) ≤ b
      rw [hy_eq 0]
      exact le_trans (integerBitLength_entry_le_matrixBitLength A rowIdx 0) hA
    have hcoeff_bl :
        integerBitLength (bz.fwdMat 0 0) ≤ b + 1 ∧
        integerBitLength (bz.fwdMat 0 1) ≤ b + 1 ∧
        integerBitLength (bz.fwdMat 1 0) ≤ b + 1 ∧
        integerBitLength (bz.fwdMat 1 1) ≤ b + 1 := by
      have hmax1 : ∀ z : ℤ, integerBitLength z ≤ b → (max 1 z.natAbs).size ≤ b + 1 := by
        intro z hz
        rcases le_total 1 z.natAbs with h1 | h1
        · rw [max_eq_right h1]; exact le_trans hz (Nat.le_succ b)
        · rw [max_eq_left h1]; norm_num
      refine ⟨le_trans (Nat.size_le_size hbz.2.2.2.2.2.2.2.2.2.2.1) (hmax1 y hy_bl),
        le_trans (Nat.size_le_size hbz.2.2.2.2.2.2.2.2.2.2.2.1) (hmax1 x hx_bl),
        le_trans (Nat.size_le_size hbz.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (le_trans hy_bl (Nat.le_succ b)),
        le_trans (Nat.size_le_size hbz.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (hmax1 x hx_bl)⟩
    have hM_ge : b ≤ b + r * (b + 2) + 1 := by omega
    have hdst_bl : matrixBitLength tr.dst.mat ≤ b + (r + 1) * (b + 2) + 1 := by
      rw [matrixBitLength_le_iff]
      intro a c
      rw [htr_mat a c]
      have hprev_bl := hprev.2.2.2.2.2.1
      have h0c : integerBitLength (prev.state.mat 0 c) ≤ b + r * (b + 2) + 1 :=
        le_trans (integerBitLength_entry_le_matrixBitLength _ 0 c) hprev_bl
      have hrc : integerBitLength (prev.state.mat rowIdx c) ≤ b := by
        rw [hy_eq c]; exact le_trans (integerBitLength_entry_le_matrixBitLength A rowIdx c) hA
      have hlin : ∀ u v : ℤ, integerBitLength u ≤ b + 1 → integerBitLength v ≤ b + 1 →
          integerBitLength (u * prev.state.mat 0 c + v * prev.state.mat rowIdx c) ≤
            b + (r + 1) * (b + 2) + 1 := by
        intro u v hu hv
        have ht1 := le_trans (integerBitLength_mul_le u _) (Nat.add_le_add hu h0c)
        have ht2 := le_trans (integerBitLength_mul_le v _) (Nat.add_le_add hv hrc)
        have hadd := integerBitLength_add_le (u * prev.state.mat 0 c) (v * prev.state.mat rowIdx c)
        rw [Nat.succ_mul]
        have hm : max (integerBitLength (u * prev.state.mat 0 c))
            (integerBitLength (v * prev.state.mat rowIdx c)) ≤
            b + r * (b + 2) + 1 + (b + 1) := by
          apply max_le <;> omega
        omega
      split_ifs
      · exact hlin _ _ hcoeff_bl.1 hcoeff_bl.2.1
      · exact hlin _ _ hcoeff_bl.2.2.1 hcoeff_bl.2.2.2
      · have hac := le_trans (integerBitLength_entry_le_matrixBitLength _ a c) hprev_bl
        rw [Nat.succ_mul]; omega
    have h00_eq : tr.dst.mat 0 0 = bz.gcd := by
      rw [htr_mat 0 0]; simp only [↓reduceIte]
      exact hbz.2.2.2.2.2.2.1
    have hr0_eq : tr.dst.mat rowIdx 0 = 0 := by
      rw [htr_mat rowIdx 0]; simp only [Ne.symm hne, ↓reduceIte]
      exact hbz.2.2.2.2.2.2.2.1
    dsimp only [boundedColumnLoopExec, HnfCoveredExec.step]
    refine ⟨?_, ?_, ?_, ?_, ?_, hdst_bl, ?_, ?_⟩
    · rw [h00_eq]; exact hbz.1
    · intro i hi
      rw [h00_eq]
      by_cases hil : i.val ≤ r
      · exact dvd_trans hbz.2.1 (hprev.2.1 i hil)
      · have hieq : i = rowIdx := by ext; change i.val = r + 1; omega
        subst hieq
        rw [← hy_eq 0]
        exact hbz.2.2.1
    · rw [h00_eq]
      constructor
      · intro hg0 i hi
        by_cases hil : i.val ≤ r
        · have hx0 : x = 0 := by have := hbz.2.1; rw [hg0] at this; exact zero_dvd_iff.mp this
          exact hprev.2.2.1.mp hx0 i hil
        · have hieq : i = rowIdx := by ext; change i.val = r + 1; omega
          subst hieq
          rw [← hy_eq 0]
          have := hbz.2.2.1; rw [hg0] at this; exact zero_dvd_iff.mp this
      · intro hall
        have hx0 : x = 0 := hprev.2.2.1.mpr fun i hil ↦ hall i (Nat.le_succ_of_le hil)
        have hy0 : y = 0 := by
          change prev.state.mat rowIdx 0 = 0
          rw [hy_eq 0]
          exact hall rowIdx (le_refl _)
        have hbz0 : (boundedBezoutRun 0 0).gcd = 0 := by
          have := (boundedBezoutRun_spec 0 0).2.2.2.2.2.2.1
          simpa using this.symm
        simpa [bz, hx0, hy0] using hbz0
    · intro i hpos hle
      by_cases hil : i.val ≤ r
      · have hi0 : i ≠ 0 := by intro h; subst h; simp at hpos
        have hir : i ≠ rowIdx := by intro h; subst h; simp [rowIdx] at hil
        rw [htr_mat i 0]; simp only [hi0, hir, ↓reduceIte]
        exact hprev.2.2.2.1 i hpos hil
      · have hieq : i = rowIdx := by ext; change i.val = r + 1; omega
        subst hieq
        exact hr0_eq
    · intro i j hgt
      have hi0 : i ≠ 0 := by intro h; subst h; simp at hgt
      have hir : i ≠ rowIdx := by intro h; subst h; simp [rowIdx] at hgt
      rw [htr_mat i j]; simp only [hi0, hir, ↓reduceIte]
      exact hprev.2.2.2.2.1 i j (by omega)
    · simp only [List.length_append, List.length_singleton]
      have hlen_prev : prev.transitions.length = r + 1 := hprev.2.2.2.2.2.2.1
      change prev.transitions.length + 1 = r + 1 + 1
      omega
    · intro t hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem_prev | rfl
      · exact hprev.2.2.2.2.2.2.2 t hmem_prev
      · exact ⟨⟨hx_bl, hy_bl⟩,
          le_trans hprev.2.2.2.2.2.1 (hbc_ge r (Nat.le_of_succ_le hr)),
          le_trans hdst_bl (hbc_ge (r + 1) hr)⟩

/-- Full specification of `boundedColumnHnfExec` for any nonsingular matrix `A` with
`matrixBitLength A ≤ b`: one-column HNF postconditions, matrix and multiplier width bounds
(`B_C`, `U_C`, `I_C`), and trace cost bound `Column(n, b)` (`eq:columnbound`). -/
theorem boundedColumnHnfExec_spec {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) (hb : matrixBitLength A ≤ b) :
    let ex := boundedColumnHnfExec A
    HnfStateValid A ex.state ∧
    (∀ hpos : 0 < n,
      0 < ex.state.mat ⟨0, hpos⟩ ⟨0, hpos⟩ ∧
      (∀ i : Fin n, i ≠ ⟨0, hpos⟩ → ex.state.mat i ⟨0, hpos⟩ = 0) ∧
      (∀ i : Fin n, ex.state.mat ⟨0, hpos⟩ ⟨0, hpos⟩ ∣ A i ⟨0, hpos⟩)) ∧
    matrixBitLength ex.state.mat ≤ colMatrixWidth n b ∧
    matrixBitLength ex.state.mul ≤ colMulWidth n b ∧
    matrixBitLength ex.state.inv ≤ colInvWidth n b ∧
    traceCost ex.trace ≤ columnBound n b := by
  cases n with
  | zero =>
    dsimp only [boundedColumnHnfExec]
    refine ⟨HnfStateValid.init A, fun h ↦ by omega, ?_, ?_, ?_, ?_⟩
    · exact matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i
    · exact matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i
    · exact matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i
    · simp [HnfCoveredExec.init]
  | succ k =>
    have hloop := boundedColumnLoopExec_spec hb k (le_refl k)
    set ex := boundedColumnHnfExec A
    have hval : HnfStateValid A ex.state := ex.valid
    have h00_ne : ex.state.mat 0 0 ≠ 0 := by
      intro h0
      have hall0 : ∀ i : Fin (k + 1), A i 0 = 0 :=
        fun i ↦ hloop.2.2.1.mp h0 i (Nat.le_of_lt_succ i.isLt)
      have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hall0
      exact hA hdet0
    have h00_pos : 0 < ex.state.mat 0 0 := lt_of_le_of_ne hloop.1 (Ne.symm h00_ne)
    have hbc : matrixBitLength ex.state.mat ≤ colMatrixWidth (k + 1) b := by
      have h1 : matrixBitLength ex.state.mat ≤ b + k * (b + 2) + 1 := hloop.2.2.2.2.2.1
      simp only [colMatrixWidth]
      have hm := Nat.mul_le_mul_left k (show b + 2 ≤ (k + 1).size + 2 * (b + 1) + 6 by omega)
      omega
    have hmul_bl : matrixBitLength ex.state.mul ≤ colMulWidth (k + 1) b := by
      simpa only [colMulWidth] using matrixBitLength_of_mul_eq hA hval.mul_eq hb hbc
    have hinv_bl : matrixBitLength ex.state.inv ≤ colInvWidth (k + 1) b := by
      simpa only [colInvWidth] using
        matrixBitLength_of_mul_eq (hval.det_ne_zero hA) hval.inv_eq hbc hb
    have hcost : traceCost ex.trace ≤ columnBound (k + 1) b := by
      have hchain_val := (ex.chain.valid_of_mem (HnfStateValid.init A)).2
      have hlen_ex : ex.transitions.length = k + 1 := hloop.2.2.2.2.2.2.1
      refine ex.cost_le (by rw [hlen_ex]) ?_
      intro tr hmem
      have htr := hloop.2.2.2.2.2.2.2 tr hmem
      have hv_src := (hchain_val tr hmem).1
      have hv_dst := (hchain_val tr hmem).2
      refine ⟨htr.1, htr.2.1, ?_, ?_, ?_, ?_⟩
      · simpa only [colMulWidth] using matrixBitLength_of_mul_eq hA hv_src.mul_eq hb htr.2.1
      · simpa only [colInvWidth] using
          matrixBitLength_of_mul_eq (hv_src.det_ne_zero hA) hv_src.inv_eq htr.2.1 hb
      · simpa only [colMulWidth] using matrixBitLength_of_mul_eq hA hv_dst.mul_eq hb htr.2.2
      · simpa only [colInvWidth] using
          matrixBitLength_of_mul_eq (hv_dst.det_ne_zero hA) hv_dst.inv_eq htr.2.2 hb
    refine ⟨hval, ?_, hbc, hmul_bl, hinv_bl, hcost⟩
    intro _
    refine ⟨h00_pos, ?_, ?_⟩
    · intro i hi
      have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      exact hloop.2.2.2.1 i hpos (Nat.le_of_lt_succ i.isLt)
    · intro i
      exact hloop.2.1 i (Nat.le_of_lt_succ i.isLt)

end Papers.arxiv_2607_22524
