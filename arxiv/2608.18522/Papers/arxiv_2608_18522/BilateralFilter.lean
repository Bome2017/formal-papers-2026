module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Sample-Specific Channel Gramians, Shifted Operators, and Bilateral Chebyshev Filter

Core definitions, algebraic and entrywise `@[simp, grind =]` APIs, Chebyshev polynomial evaluation
bridges, Hermitian and positive-semidefinite preservation lemmas, complex GCNO layer definitions,
and non-degenerate `Fin 2` witnesses from `arXiv:2608.18522v1`.

## Main declarations

- `channelLeftGram`, `channelRightGram`: polymorphic left and right multi-channel matrix Gramians
  `G_L(X) = ∑ c, X_c * X_c^H` and `G_R(X) = ∑ c, X_c^H * X_c`, with `channelLeftGram_def`,
  `channelRightGram_def`, entrywise and algebraic `@[simp, grind =]` lemmas, trace equality
  `trace_channelLeftGram_eq_trace_channelRightGram`, Hermitian symmetry
  (`isHermitian_channelLeftGram`, `isHermitian_channelRightGram`), and positive semidefiniteness
  (`posSemidef_channelLeftGram`, `posSemidef_channelRightGram`).
- `traceNormOp`, `shiftedGramOp`: regularized trace-normalized operator
  `G_bar(G, ε) = tr(G + ε I)⁻¹ (G + ε I)` and shifted operator `A(G, ε) = 2 G_bar(G, ε) - I`,
  with `_def` and `@[simp, grind =]` entry lemmas, unit-trace identity
  `trace_traceNormOp_of_ne_zero`, and Hermitian preservation (`isHermitian_traceNormOp`,
  `isHermitian_shiftedGramOp`).
- `chebyshevEval`: Chebyshev matrix polynomials of the first kind `T_q(A)` via the three-term
  recurrence, with `chebyshevEval_def`, `chebyshevEval_eq_aeval`, commutativity
  `commute_chebyshevEval`, adjoint equivariance `chebyshevEval_conjTranspose`, and
  `isHermitian_chebyshevEval`.
- `bilateralChebyshevFilter`, `bivariateChebyshevResponse`: bilateral Chebyshev matrix filter
  `∑_{c, p, q} Θ_{o, c, p, q} T_p(A_L) X_c T_q(A_R)` and bivariate transfer polynomial
  `h_θ(x, y) = ∑_{p, q} θ_{p, q} T_p(x) T_q(y)`, with `_def`, `@[simp, grind =]` lemmas,
  linearity identities, and trigonometric evaluation `bivariateChebyshevResponse_cos`.
- `gcnoReceiveGram`, `gcnoTransmitGram`, `gcnoNormalizedGramR`, `gcnoNormalizedGramT`,
  `gcnoShiftedOpR`, `gcnoShiftedOpT`, `gcnoLinearCore`, `gcnoResidualLayer`: complex-valued
  discrete GCNO operators and residual pre-nonlinearity layer.
- `bilateralChebyshevFilter_fin_two_witness`, `bivariateChebyshevResponse_fin_two_witness`:
  concrete non-degenerate `Fin 2` witnesses.

## Source correspondence

Formalizes the discrete Gramian-Chebyshev filter definitions of `arXiv:2608.18522v1`:

- `Sections/Methodology.tex` (`\label{eq:gcno-gramians}`, lines 87–147): `channelLeftGram`,
  `channelRightGram`,
  `gcnoReceiveGram`, `gcnoTransmitGram`, `bilateralChebyshevFilter`, `gcnoLinearCore`.
- `Sections/Appendix_B.tex` (`\label{eq:app_gram_normalization}`, lines 132–170, 425–455,
  800–820): `traceNormOp`,
  `shiftedGramOp`, `gcnoNormalizedGramR`, `gcnoNormalizedGramT`, `gcnoShiftedOpR`,
  `gcnoShiftedOpT`, `chebyshevEval`, `bivariateChebyshevResponse`, `gcnoResidualLayer`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_18522

open Matrix

/-! ### 1. Polymorphic Multi-Channel Left and Right Gramians -/

section ChannelGrams

variable {𝕜 m n ι : Type*} [RCLike 𝕜]

/-- Left multi-channel Gramian `G_L(X) = ∑ c, X_c * X_c^H` of a family of rectangular matrices
`X_c : Matrix m n 𝕜`. -/
def channelLeftGram [Fintype n] [Fintype ι] (X : ι → Matrix m n 𝕜) : Matrix m m 𝕜 :=
  ∑ c, X c * (X c)ᴴ

/-- Definitional equation for `channelLeftGram`. -/
theorem channelLeftGram_def [Fintype n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    channelLeftGram X = ∑ c, X c * (X c)ᴴ :=
  rfl

/-- Right multi-channel Gramian `G_R(X) = ∑ c, X_c^H * X_c` of a family of rectangular matrices
`X_c : Matrix m n 𝕜`. -/
def channelRightGram [Fintype m] [Fintype ι] (X : ι → Matrix m n 𝕜) : Matrix n n 𝕜 :=
  ∑ c, (X c)ᴴ * X c

/-- Definitional equation for `channelRightGram`. -/
theorem channelRightGram_def [Fintype m] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    channelRightGram X = ∑ c, (X c)ᴴ * X c :=
  rfl

/-- Entrywise formula for `channelLeftGram`. -/
@[simp, grind =]
theorem channelLeftGram_apply [Fintype n] [Fintype ι]
    (X : ι → Matrix m n 𝕜) (i j : m) :
    channelLeftGram X i j = ∑ c, ∑ k, X c i k * star (X c j k) := by
  simp [channelLeftGram, Matrix.sum_apply, Matrix.mul_apply]

/-- Entrywise formula for `channelRightGram`. -/
@[simp, grind =]
theorem channelRightGram_apply [Fintype m] [Fintype ι]
    (X : ι → Matrix m n 𝕜) (i j : n) :
    channelRightGram X i j = ∑ c, ∑ k, star (X c k i) * X c k j := by
  simp [channelRightGram, Matrix.sum_apply, Matrix.mul_apply]

/-- The left channel Gramian of the zero channel family vanishes. -/
@[simp, grind =]
theorem channelLeftGram_zero [Fintype n] [Fintype ι] :
    channelLeftGram (0 : ι → Matrix m n 𝕜) = 0 := by
  simp [channelLeftGram]

/-- The right channel Gramian of the zero channel family vanishes. -/
@[simp, grind =]
theorem channelRightGram_zero [Fintype m] [Fintype ι] :
    channelRightGram (0 : ι → Matrix m n 𝕜) = 0 := by
  simp [channelRightGram]

/-- Scalar homogeneity of `channelLeftGram`. -/
@[simp, grind =]
theorem channelLeftGram_smul [Fintype n] [Fintype ι] (a : 𝕜) (X : ι → Matrix m n 𝕜) :
    channelLeftGram (a • X) = (a * star a) • channelLeftGram X := by
  ext i j
  simp only [channelLeftGram_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Scalar homogeneity of `channelRightGram`. -/
@[simp, grind =]
theorem channelRightGram_smul [Fintype m] [Fintype ι] (a : 𝕜) (X : ι → Matrix m n 𝕜) :
    channelRightGram (a • X) = (star a * a) • channelRightGram X := by
  ext i j
  simp only [channelRightGram_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Replacing each channel by its conjugate transpose swaps `channelRightGram` to
`channelLeftGram`. -/
theorem channelRightGram_conjTranspose [Fintype n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    channelRightGram (fun c ↦ (X c)ᴴ) = channelLeftGram X := by
  simp [channelRightGram, channelLeftGram]

/-- Replacing each channel by its conjugate transpose swaps `channelLeftGram` to
`channelRightGram`. -/
theorem channelLeftGram_conjTranspose [Fintype m] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    channelLeftGram (fun c ↦ (X c)ᴴ) = channelRightGram X := by
  simp [channelLeftGram, channelRightGram]

/-- The left and right channel Gramians have equal trace. -/
theorem trace_channelLeftGram_eq_trace_channelRightGram
    [Fintype m] [Fintype n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    (channelLeftGram X).trace = (channelRightGram X).trace := by
  simp only [channelLeftGram, channelRightGram, trace_sum]
  exact Finset.sum_congr rfl fun c _ ↦ trace_mul_comm (X c) (X c)ᴴ

/-- The left channel Gramian `channelLeftGram X` is Hermitian. -/
theorem isHermitian_channelLeftGram [Fintype n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    (channelLeftGram X).IsHermitian :=
  Finset.sum_induction _ (fun M : Matrix m m 𝕜 ↦ M.IsHermitian)
    (fun _ _ ↦ IsHermitian.add) isHermitian_zero
    fun c _ ↦ isHermitian_mul_conjTranspose_self (X c)

/-- The right channel Gramian `channelRightGram X` is Hermitian. -/
theorem isHermitian_channelRightGram [Fintype m] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    (channelRightGram X).IsHermitian :=
  Finset.sum_induction _ (fun M : Matrix n n 𝕜 ↦ M.IsHermitian)
    (fun _ _ ↦ IsHermitian.add) isHermitian_zero
    fun c _ ↦ isHermitian_conjTranspose_mul_self (X c)

/-- The left channel Gramian `channelLeftGram X` is positive semidefinite. -/
theorem posSemidef_channelLeftGram [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    [Fintype n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    (channelLeftGram X).PosSemidef :=
  posSemidef_sum Finset.univ fun c _ ↦ posSemidef_self_mul_conjTranspose (X c)

/-- The right channel Gramian `channelRightGram X` is positive semidefinite. -/
theorem posSemidef_channelRightGram [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    [Fintype m] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    (channelRightGram X).PosSemidef :=
  posSemidef_sum Finset.univ fun c _ ↦ posSemidef_conjTranspose_mul_self (X c)

end ChannelGrams

/-! ### 2. Regularized Trace Normalization and Shifted Gramian Operators -/

section TraceNormAndShift

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Regularized trace-normalized operator
`G_bar(G, ε) = tr(G + ε I)⁻¹ • (G + ε I)` (with totalized field inversion `0⁻¹ = 0`). -/
noncomputable def traceNormOp (G : Matrix m m 𝕜) (ε : ℝ) : Matrix m m 𝕜 :=
  ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)⁻¹ • (G + (ε : 𝕜) • (1 : Matrix m m 𝕜))

/-- Definitional equation for `traceNormOp`. -/
theorem traceNormOp_def (G : Matrix m m 𝕜) (ε : ℝ) :
    traceNormOp G ε =
      ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)⁻¹ • (G + (ε : 𝕜) • (1 : Matrix m m 𝕜)) :=
  rfl

/-- Shifted Gramian operator `A(G, ε) = 2 • traceNormOp G ε - I`. -/
noncomputable def shiftedGramOp (G : Matrix m m 𝕜) (ε : ℝ) : Matrix m m 𝕜 :=
  (2 : 𝕜) • traceNormOp G ε - (1 : Matrix m m 𝕜)

/-- Definitional equation for `shiftedGramOp`. -/
theorem shiftedGramOp_def (G : Matrix m m 𝕜) (ε : ℝ) :
    shiftedGramOp G ε = (2 : 𝕜) • traceNormOp G ε - (1 : Matrix m m 𝕜) :=
  rfl

/-- Entrywise formula for `traceNormOp`. -/
@[simp, grind =]
theorem traceNormOp_apply (G : Matrix m m 𝕜) (ε : ℝ) (i j : m) :
    traceNormOp G ε i j =
      (G.trace + Fintype.card m * (ε : 𝕜))⁻¹ *
        (G i j + if i = j then (ε : 𝕜) else 0) := by
  simp [traceNormOp, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, mul_comm (ε : 𝕜)]

/-- Entrywise formula for `shiftedGramOp`. -/
@[simp, grind =]
theorem shiftedGramOp_apply (G : Matrix m m 𝕜) (ε : ℝ) (i j : m) :
    shiftedGramOp G ε i j =
      (2 : 𝕜) *
        ((G.trace + Fintype.card m * (ε : 𝕜))⁻¹ *
          (G i j + if i = j then (ε : 𝕜) else 0)) -
        if i = j then 1 else 0 := by
  simp [shiftedGramOp, Matrix.one_apply]

/-- At `G = 0` and `ε = 0`, `traceNormOp` vanishes. -/
@[simp, grind =]
theorem traceNormOp_zero_zero : traceNormOp (0 : Matrix m m 𝕜) 0 = 0 := by
  simp [traceNormOp]

/-- At `G = 0` and `ε = 0`, `shiftedGramOp` equals `-I`. -/
@[simp, grind =]
theorem shiftedGramOp_zero_zero :
    shiftedGramOp (0 : Matrix m m 𝕜) 0 = -(1 : Matrix m m 𝕜) := by
  simp [shiftedGramOp]

/-- Whenever `tr(G + ε I) ≠ 0`, `traceNormOp G ε` has unit trace. -/
theorem trace_traceNormOp_of_ne_zero {G : Matrix m m 𝕜} {ε : ℝ}
    (htr : (G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace ≠ 0) :
    (traceNormOp G ε).trace = 1 := by
  rw [traceNormOp, trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]

/-- If `G` is Hermitian, then `traceNormOp G ε` is Hermitian for every real `ε`. -/
theorem isHermitian_traceNormOp {G : Matrix m m 𝕜} (hG : G.IsHermitian) (ε : ℝ) :
    (traceNormOp G ε).IsHermitian := by
  have hε : IsSelfAdjoint (ε : 𝕜) := isSelfAdjoint_iff.mpr (RCLike.conj_ofReal ε)
  have hH : (G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian :=
    hG.add (isHermitian_one.smul hε)
  have htr : IsSelfAdjoint (((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)⁻¹) := by
    rw [isSelfAdjoint_iff, star_inv₀]
    congr 1
    rw [trace, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hH.apply i i
  exact hH.smul htr

/-- If `G` is Hermitian, then `shiftedGramOp G ε` is Hermitian for every real `ε`. -/
theorem isHermitian_shiftedGramOp {G : Matrix m m 𝕜} (hG : G.IsHermitian) (ε : ℝ) :
    (shiftedGramOp G ε).IsHermitian :=
  ((isHermitian_traceNormOp hG ε).smul (by simp)).sub isHermitian_one

end TraceNormAndShift

/-! ### 3. Chebyshev Matrix Polynomial Evaluation -/

section ChebyshevEval

variable {𝕜 m : Type*} [CommRing 𝕜] [Fintype m] [DecidableEq m]

/-- Evaluation `T_q(A)` of the `q`-th Chebyshev polynomial of the first kind on a square matrix
`A : Matrix m m 𝕜` via the recurrence `T_0(A) = I`, `T_1(A) = A`, and
`T_{q+2}(A) = 2 A T_{q+1}(A) - T_q(A)`. -/
def chebyshevEval (A : Matrix m m 𝕜) : ℕ → Matrix m m 𝕜
  | 0 => 1
  | 1 => A
  | q + 2 => 2 * A * chebyshevEval A (q + 1) - chebyshevEval A q

/-- Definitional pattern-matching expansion of `chebyshevEval`. -/
theorem chebyshevEval_def (A : Matrix m m 𝕜) (q : ℕ) :
    chebyshevEval A q = match q with
      | 0 => 1
      | 1 => A
      | k + 2 => 2 * A * chebyshevEval A (k + 1) - chebyshevEval A k := by
  cases q with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base case `T_0(A) = I`. -/
@[simp, grind =]
theorem chebyshevEval_zero (A : Matrix m m 𝕜) : chebyshevEval A 0 = 1 :=
  rfl

/-- Base case `T_1(A) = A`. -/
@[simp, grind =]
theorem chebyshevEval_one (A : Matrix m m 𝕜) : chebyshevEval A 1 = A :=
  rfl

/-- Three-term recurrence step `T_{q+2}(A) = 2 A T_{q+1}(A) - T_q(A)`. -/
@[simp, grind =]
theorem chebyshevEval_succ_succ (A : Matrix m m 𝕜) (q : ℕ) :
    chebyshevEval A (q + 2) = 2 * A * chebyshevEval A (q + 1) - chebyshevEval A q :=
  rfl

/-- Quadratic Chebyshev matrix polynomial `T_2(A) = 2 A^2 - I`. -/
theorem chebyshevEval_two (A : Matrix m m 𝕜) :
    chebyshevEval A 2 = 2 * A * A - 1 :=
  rfl

/-- Equivalence between `chebyshevEval A q` and unital algebra evaluation
`Polynomial.aeval A (Polynomial.Chebyshev.T 𝕜 q)`. -/
theorem chebyshevEval_eq_aeval (A : Matrix m m 𝕜) (q : ℕ) :
    chebyshevEval A q = Polynomial.aeval A (Polynomial.Chebyshev.T 𝕜 q) := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q ih1 ih2 =>
    have hcast2 : ((q + 2 : ℕ) : ℤ) = (q : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
    rw [chebyshevEval_succ_succ, hcast2, Polynomial.Chebyshev.T_add_two, ← hcast1]
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, ← ih1, ← ih2]

/-- Every square matrix `A` commutes with `chebyshevEval A q`. -/
theorem commute_chebyshevEval (A : Matrix m m 𝕜) (q : ℕ) :
    Commute A (chebyshevEval A q) := by
  rw [Commute, SemiconjBy]
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q ih1 ih2 =>
    rw [chebyshevEval_succ_succ, mul_sub, sub_mul, ← ih1]
    congr 1
    have h2A : A * (2 * A) = 2 * A * A := by
      rw [two_mul, mul_add, add_mul]
    calc
      A * (2 * A * chebyshevEval A (q + 1))
        = (A * (2 * A)) * chebyshevEval A (q + 1) := by rw [← mul_assoc]
      _ = (2 * A * A) * chebyshevEval A (q + 1) := by rw [h2A]
      _ = 2 * A * (A * chebyshevEval A (q + 1)) := by rw [mul_assoc]
      _ = 2 * A * (chebyshevEval A (q + 1) * A) := by rw [ih2]
      _ = 2 * A * chebyshevEval A (q + 1) * A := by rw [← mul_assoc]

/-- Chebyshev matrix polynomials of the same matrix commute with each other. -/
theorem chebyshevEval_mul_comm (A : Matrix m m 𝕜) (p q : ℕ) :
    chebyshevEval A p * chebyshevEval A q = chebyshevEval A q * chebyshevEval A p := by
  simp only [chebyshevEval_eq_aeval, ← map_mul, mul_comm]

/-- Evaluating any Chebyshev polynomial of the first kind at the identity matrix yields the
identity matrix. -/
@[simp, grind =]
theorem chebyshevEval_one_matrix (q : ℕ) :
    chebyshevEval (1 : Matrix m m 𝕜) q = 1 := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q ih1 ih2 =>
    rw [chebyshevEval_succ_succ, ih1, ih2, mul_one, mul_one, ← one_add_one_eq_two,
      add_sub_cancel_right]

/-- Conjugate transpose of `T_q(A)` equals `T_q(A^H)`. -/
@[simp, grind =]
theorem chebyshevEval_conjTranspose [StarRing 𝕜] (A : Matrix m m 𝕜) (q : ℕ) :
    (chebyshevEval A q)ᴴ = chebyshevEval Aᴴ q := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q ih1 ih2 =>
    rw [chebyshevEval_succ_succ, chebyshevEval_succ_succ, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_ofNat, ih1, ih2,
      mul_assoc, (commute_chebyshevEval Aᴴ (q + 1)).eq, ← mul_assoc]
    congr 1
    rw [mul_two, two_mul]

/-- If `A` is Hermitian, then `chebyshevEval A q` is Hermitian for every degree `q : ℕ`. -/
theorem isHermitian_chebyshevEval [StarRing 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) (q : ℕ) : (chebyshevEval A q).IsHermitian := by
  rw [IsHermitian, chebyshevEval_conjTranspose, hA.eq]

end ChebyshevEval

/-! ### 4. Bilateral Chebyshev Matrix Filter and Bivariate Transfer Polynomial -/

section BilateralFilter

variable {𝕜 m n ι ι' : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] [Fintype ι]

/-- Bilateral Chebyshev matrix filter
`F(Θ, ε, X)_o = ∑_{c, p, q} Θ_{o, c, p, q} • (T_p(A_L) * X_c * T_q(A_R))`, where
`A_L = shiftedGramOp (channelLeftGram X) ε` and `A_R = shiftedGramOp (channelRightGram X) ε`. -/
noncomputable def bilateralChebyshevFilter {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') : Matrix m n 𝕜 :=
  ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
    Θ o c p q • (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p *
      X c * chebyshevEval (shiftedGramOp (channelRightGram X) ε) q)

/-- Definitional equation for `bilateralChebyshevFilter`. -/
theorem bilateralChebyshevFilter_def {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    bilateralChebyshevFilter Θ ε X o =
      ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q • (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p *
          X c * chebyshevEval (shiftedGramOp (channelRightGram X) ε) q) :=
  rfl

/-- Entrywise expansion of `bilateralChebyshevFilter`. -/
@[simp, grind =]
theorem bilateralChebyshevFilter_apply {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') (i : m) (j : n) :
    bilateralChebyshevFilter Θ ε X o i j =
      ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q * (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p *
          X c * chebyshevEval (shiftedGramOp (channelRightGram X) ε) q) i j := by
  simp [bilateralChebyshevFilter, Matrix.sum_apply]

/-- Zero filter weights produce the zero matrix. -/
@[simp, grind =]
theorem bilateralChebyshevFilter_zero_weights {Q : ℕ}
    (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    bilateralChebyshevFilter (0 : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) ε X o = 0 := by
  simp [bilateralChebyshevFilter]

/-- Filtering the zero channel family produces the zero matrix. -/
@[simp, grind =]
theorem bilateralChebyshevFilter_zero_channels {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (o : ι') :
    bilateralChebyshevFilter Θ ε (0 : ι → Matrix m n 𝕜) o = 0 := by
  simp [bilateralChebyshevFilter]

/-- At degree `Q = 0`, `bilateralChebyshevFilter` reduces to channel mixing
`∑ c, Θ_{o, c, 0, 0} • X_c`. -/
@[simp, grind =]
theorem bilateralChebyshevFilter_degree_zero
    (Θ : ι' → ι → Fin 1 → Fin 1 → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    bilateralChebyshevFilter (Q := 0) Θ ε X o = ∑ c : ι, Θ o c 0 0 • X c := by
  simp [bilateralChebyshevFilter]

/-- Additivity of `bilateralChebyshevFilter` in the filter weight tensor. -/
theorem bilateralChebyshevFilter_add_weights {Q : ℕ}
    (Θ₁ Θ₂ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    bilateralChebyshevFilter (Θ₁ + Θ₂) ε X o =
      bilateralChebyshevFilter Θ₁ ε X o + bilateralChebyshevFilter Θ₂ ε X o := by
  simp only [bilateralChebyshevFilter, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bilateralChebyshevFilter` in the filter weight tensor. -/
theorem bilateralChebyshevFilter_smul_weights {Q : ℕ} (a : 𝕜)
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    bilateralChebyshevFilter (fun o' c p q ↦ a * Θ o' c p q) ε X o =
      a • bilateralChebyshevFilter Θ ε X o := by
  simp only [bilateralChebyshevFilter, ← smul_smul, ← Finset.smul_sum]

end BilateralFilter

section BivariateResponse

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]

/-- Bivariate Chebyshev transfer polynomial
`h_θ(x, y) = ∑ p, ∑ q, θ_{p, q} T_p(x) T_q(y)`. -/
noncomputable def bivariateChebyshevResponse {Q : ℕ}
    (θ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) (x y : ℝ) : 𝕜 :=
  ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
    θ p q * ((Polynomial.Chebyshev.T 𝕜 p).eval (algebraMap ℝ 𝕜 x) *
      (Polynomial.Chebyshev.T 𝕜 q).eval (algebraMap ℝ 𝕜 y))

/-- Definitional equation for `bivariateChebyshevResponse`. -/
theorem bivariateChebyshevResponse_def {Q : ℕ}
    (θ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) (x y : ℝ) :
    bivariateChebyshevResponse θ x y =
      ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        θ p q * ((Polynomial.Chebyshev.T 𝕜 p).eval (algebraMap ℝ 𝕜 x) *
          (Polynomial.Chebyshev.T 𝕜 q).eval (algebraMap ℝ 𝕜 y)) :=
  rfl

/-- Representation of `bivariateChebyshevResponse` via `algebraMap ℝ 𝕜` applied to real Chebyshev
polynomial evaluations. -/
theorem bivariateChebyshevResponse_eq_algebraMap {Q : ℕ}
    (θ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) (x y : ℝ) :
    bivariateChebyshevResponse θ x y =
      ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        θ p q * algebraMap ℝ 𝕜 ((Polynomial.Chebyshev.T ℝ p).eval x *
          (Polynomial.Chebyshev.T ℝ q).eval y) := by
  simp [bivariateChebyshevResponse, map_mul]

/-- Zero transfer coefficients yield zero response. -/
@[simp, grind =]
theorem bivariateChebyshevResponse_zero {Q : ℕ} (x y : ℝ) :
    bivariateChebyshevResponse (0 : Fin (Q + 1) → Fin (Q + 1) → 𝕜) x y = 0 := by
  simp [bivariateChebyshevResponse]

/-- At degree `Q = 0`, `bivariateChebyshevResponse` reduces to the constant coefficient `θ 0 0`. -/
@[simp, grind =]
theorem bivariateChebyshevResponse_degree_zero
    (θ : Fin 1 → Fin 1 → 𝕜) (x y : ℝ) :
    bivariateChebyshevResponse (Q := 0) θ x y = θ 0 0 := by
  simp [bivariateChebyshevResponse]

/-- At `(x, y) = (1, 1)`, `bivariateChebyshevResponse` equals the sum of all coefficients. -/
@[simp, grind =]
theorem bivariateChebyshevResponse_one_one {Q : ℕ}
    (θ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) :
    bivariateChebyshevResponse θ 1 1 = ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1), θ p q := by
  simp [bivariateChebyshevResponse]

/-- Additivity of `bivariateChebyshevResponse` in the coefficient array. -/
theorem bivariateChebyshevResponse_add {Q : ℕ}
    (θ₁ θ₂ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) (x y : ℝ) :
    bivariateChebyshevResponse (θ₁ + θ₂) x y =
      bivariateChebyshevResponse θ₁ x y + bivariateChebyshevResponse θ₂ x y := by
  simp only [bivariateChebyshevResponse, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bivariateChebyshevResponse` in the coefficient array. -/
theorem bivariateChebyshevResponse_smul {Q : ℕ} (a : 𝕜)
    (θ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) (x y : ℝ) :
    bivariateChebyshevResponse (fun p q ↦ a * θ p q) x y =
      a * bivariateChebyshevResponse θ x y := by
  simp only [bivariateChebyshevResponse, mul_assoc, ← Finset.mul_sum]

/-- Trigonometric evaluation of `bivariateChebyshevResponse` at `(x, y) = (cos ϑ₁, cos ϑ₂)`. -/
theorem bivariateChebyshevResponse_cos {Q : ℕ}
    (θ : Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ϑ₁ ϑ₂ : ℝ) :
    bivariateChebyshevResponse θ (Real.cos ϑ₁) (Real.cos ϑ₂) =
      ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        θ p q * algebraMap ℝ 𝕜 (Real.cos (p * ϑ₁) * Real.cos (q * ϑ₂)) := by
  rw [bivariateChebyshevResponse_eq_algebraMap]
  simp [Polynomial.Chebyshev.T_real_cos]

end BivariateResponse

/-! ### 5. Complex-Valued Discrete GCNO Operators and Residual Layer -/

section DiscreteGCNOLayer

open scoped ComplexOrder

/-- Receive-side channel Gramian `G_r(X) = ∑ c, X_c * X_c^H` of a multi-channel complex feature
state `X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ`. -/
noncomputable def gcnoReceiveGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) : Matrix (Fin N_r) (Fin N_r) ℂ :=
  channelLeftGram X

/-- Definitional equation for `gcnoReceiveGram`. -/
theorem gcnoReceiveGram_def {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    gcnoReceiveGram X = channelLeftGram X :=
  rfl

/-- Entrywise formula for `gcnoReceiveGram`. -/
@[simp, grind =]
theorem gcnoReceiveGram_apply {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (i j : Fin N_r) :
    gcnoReceiveGram X i j = ∑ c : Fin C, ∑ k : Fin N_t, X c i k * star (X c j k) :=
  channelLeftGram_apply X i j

/-- The receive Gramian of the zero feature state vanishes. -/
@[simp, grind =]
theorem gcnoReceiveGram_zero {N_r N_t C : ℕ} :
    gcnoReceiveGram (0 : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) = 0 :=
  channelLeftGram_zero

/-- Hermitian symmetry of `gcnoReceiveGram X`. -/
theorem isHermitian_gcnoReceiveGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    (gcnoReceiveGram X).IsHermitian :=
  isHermitian_channelLeftGram X

/-- Positive semidefiniteness of `gcnoReceiveGram X`. -/
theorem posSemidef_gcnoReceiveGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    (gcnoReceiveGram X).PosSemidef :=
  posSemidef_channelLeftGram X

/-- Transmit-side channel Gramian `G_t(X) = ∑ c, X_c^H * X_c` of a multi-channel complex feature
state `X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ`. -/
noncomputable def gcnoTransmitGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  channelRightGram X

/-- Definitional equation for `gcnoTransmitGram`. -/
theorem gcnoTransmitGram_def {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    gcnoTransmitGram X = channelRightGram X :=
  rfl

/-- Entrywise formula for `gcnoTransmitGram`. -/
@[simp, grind =]
theorem gcnoTransmitGram_apply {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (i j : Fin N_t) :
    gcnoTransmitGram X i j = ∑ c : Fin C, ∑ k : Fin N_r, star (X c k i) * X c k j :=
  channelRightGram_apply X i j

/-- The transmit Gramian of the zero feature state vanishes. -/
@[simp, grind =]
theorem gcnoTransmitGram_zero {N_r N_t C : ℕ} :
    gcnoTransmitGram (0 : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) = 0 :=
  channelRightGram_zero

/-- Hermitian symmetry of `gcnoTransmitGram X`. -/
theorem isHermitian_gcnoTransmitGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    (gcnoTransmitGram X).IsHermitian :=
  isHermitian_channelRightGram X

/-- Positive semidefiniteness of `gcnoTransmitGram X`. -/
theorem posSemidef_gcnoTransmitGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    (gcnoTransmitGram X).PosSemidef :=
  posSemidef_channelRightGram X

/-- Equal trace of receive and transmit Gramians `gcnoReceiveGram X` and `gcnoTransmitGram X`. -/
theorem trace_gcnoReceiveGram_eq_trace_gcnoTransmitGram {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    (gcnoReceiveGram X).trace = (gcnoTransmitGram X).trace :=
  trace_channelLeftGram_eq_trace_channelRightGram X

/-- Regularized trace-normalized receive Gramian operator
`G_bar_r(X, ε) = tr(G_r(X) + ε I)⁻¹ (G_r(X) + ε I)`. -/
noncomputable def gcnoNormalizedGramR {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) : Matrix (Fin N_r) (Fin N_r) ℂ :=
  traceNormOp (gcnoReceiveGram X) ε

/-- Definitional equation for `gcnoNormalizedGramR`. -/
theorem gcnoNormalizedGramR_def {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    gcnoNormalizedGramR X ε = traceNormOp (gcnoReceiveGram X) ε :=
  rfl

/-- Entrywise formula for `gcnoNormalizedGramR`. -/
@[simp, grind =]
theorem gcnoNormalizedGramR_apply {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) (i j : Fin N_r) :
    gcnoNormalizedGramR X ε i j =
      ((gcnoReceiveGram X).trace + (N_r : ℂ) * (ε : ℂ))⁻¹ *
        ((∑ c : Fin C, ∑ k : Fin N_t, X c i k * star (X c j k)) +
          if i = j then (ε : ℂ) else 0) := by
  simp [gcnoNormalizedGramR_def]

/-- Hermitian symmetry of `gcnoNormalizedGramR X ε`. -/
theorem isHermitian_gcnoNormalizedGramR {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    (gcnoNormalizedGramR X ε).IsHermitian :=
  isHermitian_traceNormOp (isHermitian_gcnoReceiveGram X) ε

/-- Regularized trace-normalized transmit Gramian operator
`G_bar_t(X, ε) = tr(G_t(X) + ε I)⁻¹ (G_t(X) + ε I)`. -/
noncomputable def gcnoNormalizedGramT {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  traceNormOp (gcnoTransmitGram X) ε

/-- Definitional equation for `gcnoNormalizedGramT`. -/
theorem gcnoNormalizedGramT_def {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    gcnoNormalizedGramT X ε = traceNormOp (gcnoTransmitGram X) ε :=
  rfl

/-- Entrywise formula for `gcnoNormalizedGramT`. -/
@[simp, grind =]
theorem gcnoNormalizedGramT_apply {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) (i j : Fin N_t) :
    gcnoNormalizedGramT X ε i j =
      ((gcnoTransmitGram X).trace + (N_t : ℂ) * (ε : ℂ))⁻¹ *
        ((∑ c : Fin C, ∑ k : Fin N_r, star (X c k i) * X c k j) +
          if i = j then (ε : ℂ) else 0) := by
  simp [gcnoNormalizedGramT_def]

/-- Hermitian symmetry of `gcnoNormalizedGramT X ε`. -/
theorem isHermitian_gcnoNormalizedGramT {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    (gcnoNormalizedGramT X ε).IsHermitian :=
  isHermitian_traceNormOp (isHermitian_gcnoTransmitGram X) ε

/-- Shifted receive Gramian operator `A_r(X, ε) = 2 G_bar_r(X, ε) - I`. -/
noncomputable def gcnoShiftedOpR {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) : Matrix (Fin N_r) (Fin N_r) ℂ :=
  shiftedGramOp (gcnoReceiveGram X) ε

/-- Definitional equation for `gcnoShiftedOpR`. -/
theorem gcnoShiftedOpR_def {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    gcnoShiftedOpR X ε = shiftedGramOp (gcnoReceiveGram X) ε :=
  rfl

/-- Entrywise formula for `gcnoShiftedOpR`. -/
@[simp, grind =]
theorem gcnoShiftedOpR_apply {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) (i j : Fin N_r) :
    gcnoShiftedOpR X ε i j =
      (2 : ℂ) *
        (((gcnoReceiveGram X).trace + (N_r : ℂ) * (ε : ℂ))⁻¹ *
          ((∑ c : Fin C, ∑ k : Fin N_t, X c i k * star (X c j k)) +
            if i = j then (ε : ℂ) else 0)) -
        if i = j then 1 else 0 := by
  simp [gcnoShiftedOpR_def]

/-- Hermitian symmetry of `gcnoShiftedOpR X ε`. -/
theorem isHermitian_gcnoShiftedOpR {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    (gcnoShiftedOpR X ε).IsHermitian :=
  isHermitian_shiftedGramOp (isHermitian_gcnoReceiveGram X) ε

/-- Shifted transmit Gramian operator `A_t(X, ε) = 2 G_bar_t(X, ε) - I`. -/
noncomputable def gcnoShiftedOpT {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  shiftedGramOp (gcnoTransmitGram X) ε

/-- Definitional equation for `gcnoShiftedOpT`. -/
theorem gcnoShiftedOpT_def {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    gcnoShiftedOpT X ε = shiftedGramOp (gcnoTransmitGram X) ε :=
  rfl

/-- Entrywise formula for `gcnoShiftedOpT`. -/
@[simp, grind =]
theorem gcnoShiftedOpT_apply {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) (i j : Fin N_t) :
    gcnoShiftedOpT X ε i j =
      (2 : ℂ) *
        (((gcnoTransmitGram X).trace + (N_t : ℂ) * (ε : ℂ))⁻¹ *
          ((∑ c : Fin C, ∑ k : Fin N_r, star (X c k i) * X c k j) +
            if i = j then (ε : ℂ) else 0)) -
        if i = j then 1 else 0 := by
  simp [gcnoShiftedOpT_def]

/-- Hermitian symmetry of `gcnoShiftedOpT X ε`. -/
theorem isHermitian_gcnoShiftedOpT {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    (gcnoShiftedOpT X ε).IsHermitian :=
  isHermitian_shiftedGramOp (isHermitian_gcnoTransmitGram X) ε

/-- Linear bilateral Gramian-Chebyshev spectral filtering core
`F_Θ(X)_o = ∑_{c, p, q} Θ_{o, c, p, q} T_p(A_r(X, ε)) X_c T_q(A_t(X, ε))`. -/
noncomputable def gcnoLinearCore {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out) :
    Matrix (Fin N_r) (Fin N_t) ℂ :=
  bilateralChebyshevFilter Θ ε X o

/-- Definitional equation for `gcnoLinearCore`. -/
theorem gcnoLinearCore_def {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out) :
    gcnoLinearCore Θ ε X o = bilateralChebyshevFilter Θ ε X o :=
  rfl

/-- Entrywise expansion of `gcnoLinearCore`. -/
@[simp, grind =]
theorem gcnoLinearCore_apply {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out)
    (i : Fin N_r) (j : Fin N_t) :
    gcnoLinearCore Θ ε X o i j =
      ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q * (chebyshevEval (gcnoShiftedOpR X ε) p *
          X c * chebyshevEval (gcnoShiftedOpT X ε) q) i j :=
  bilateralChebyshevFilter_apply Θ ε X o i j

/-- Zero filter weights produce the zero output channel in `gcnoLinearCore`. -/
@[simp, grind =]
theorem gcnoLinearCore_zero_weights {N_r N_t C_in C_out Q : ℕ}
    (ε : ℝ) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out) :
    gcnoLinearCore (0 : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ) ε X o = 0 :=
  bilateralChebyshevFilter_zero_weights ε X o

/-- Filtering the zero feature state produces the zero output channel in `gcnoLinearCore`. -/
@[simp, grind =]
theorem gcnoLinearCore_zero_channels {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ) (ε : ℝ) (o : Fin C_out) :
    gcnoLinearCore Θ ε (0 : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) o = 0 :=
  bilateralChebyshevFilter_zero_channels Θ ε o

/-- Residual pre-nonlinearity GCNO layer `X_o + F_Θ(X)_o` for equal input and output channel
width `C`. -/
noncomputable def gcnoResidualLayer {N_r N_t C Q : ℕ}
    (Θ : Fin C → Fin C → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C) :
    Matrix (Fin N_r) (Fin N_t) ℂ :=
  X o + gcnoLinearCore Θ ε X o

/-- Definitional equation for `gcnoResidualLayer`. -/
theorem gcnoResidualLayer_def {N_r N_t C Q : ℕ}
    (Θ : Fin C → Fin C → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C) :
    gcnoResidualLayer Θ ε X o = X o + gcnoLinearCore Θ ε X o :=
  rfl

/-- Entrywise expansion of `gcnoResidualLayer`. -/
@[simp, grind =]
theorem gcnoResidualLayer_apply {N_r N_t C Q : ℕ}
    (Θ : Fin C → Fin C → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C)
    (i : Fin N_r) (j : Fin N_t) :
    gcnoResidualLayer Θ ε X o i j =
      X o i j + ∑ c : Fin C, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q * (chebyshevEval (gcnoShiftedOpR X ε) p *
          X c * chebyshevEval (gcnoShiftedOpT X ε) q) i j := by
  simp [gcnoResidualLayer_def]

/-- With zero filter weights, `gcnoResidualLayer` acts as the identity on channel `o`. -/
@[simp, grind =]
theorem gcnoResidualLayer_zero_weights {N_r N_t C Q : ℕ}
    (ε : ℝ) (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C) :
    gcnoResidualLayer (0 : Fin C → Fin C → Fin (Q + 1) → Fin (Q + 1) → ℂ) ε X o = X o := by
  simp [gcnoResidualLayer_def]

/-- Evaluated on the zero feature state, `gcnoResidualLayer` vanishes. -/
@[simp, grind =]
theorem gcnoResidualLayer_zero_channels {N_r N_t C Q : ℕ}
    (Θ : Fin C → Fin C → Fin (Q + 1) → Fin (Q + 1) → ℂ) (ε : ℝ) (o : Fin C) :
    gcnoResidualLayer Θ ε (0 : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) o = 0 := by
  simp [gcnoResidualLayer_def]

end DiscreteGCNOLayer

/-! ### 6. Concrete `Fin 2` Non-Degenerate Witnesses -/

section Witnesses

/-- Non-diagonal `Fin 2` single-channel witness demonstrating asymmetric left and right channel
Gramians (`G_L(X) ≠ G_R(X)`), Hermitian preservation, exact rational entries of `traceNormOp`,
`shiftedGramOp`, and `chebyshevEval`, and the exact action of `bilateralChebyshevFilter`. -/
theorem bilateralChebyshevFilter_fin_two_witness :
    let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 0 then 0 else 1
    let Θ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ :=
      fun _ _ p q ↦ if p.1 = 1 ∧ q.1 = 1 then 5 else 0
    channelLeftGram X = (Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1) ∧
      channelRightGram X = (Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then 2 else 1) ∧
      channelLeftGram X ≠ channelRightGram X ∧
      (shiftedGramOp (channelLeftGram X) 1).IsHermitian ∧
      shiftedGramOp (channelLeftGram X) 1 =
        (1 / 5 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
          if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then -1 else 2) ∧
      shiftedGramOp (channelRightGram X) 1 =
        (1 / 5 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
          if i.1 = 0 ∧ j.1 = 0 then -1 else if i.1 = 1 ∧ j.1 = 1 then 1 else 2) ∧
      chebyshevEval (shiftedGramOp (channelLeftGram X) 1) 2 =
        (-3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      bilateralChebyshevFilter Θ 1 X 0 = X 0 := by
  intro X Θ
  have hGL :
      channelLeftGram X =
        Matrix.of (fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hGR :
      channelRightGram X =
        Matrix.of (fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then 2 else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hne : channelLeftGram X ≠ channelRightGram X := by
    rw [hGL, hGR]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  have hAL :
      shiftedGramOp (channelLeftGram X) 1 =
        (1 / 5 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
          if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then -1 else 2) := by
    rw [hGL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace] <;> norm_num
  have hAR :
      shiftedGramOp (channelRightGram X) 1 =
        (1 / 5 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
          if i.1 = 0 ∧ j.1 = 0 then -1 else if i.1 = 1 ∧ j.1 = 1 then 1 else 2) := by
    rw [hGR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace] <;> norm_num
  have hT2 : chebyshevEval (shiftedGramOp (channelLeftGram X) 1) 2 =
      (-3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hAL, chebyshevEval_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.ofNat_apply] <;> norm_num
  have hF : bilateralChebyshevFilter Θ 1 X 0 = X 0 := by
    ext i j
    simp only [bilateralChebyshevFilter_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Θ]
    rw [hAL, hAR]
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply] <;> norm_num
  exact ⟨hGL, hGR, hne, isHermitian_shiftedGramOp (isHermitian_channelLeftGram X) 1,
    hAL, hAR, hT2, hF⟩

/-- Concrete evaluation witness for `bivariateChebyshevResponse` of degree `Q = 2`. -/
theorem bivariateChebyshevResponse_fin_two_witness :
    let θ : Fin 3 → Fin 3 → ℝ :=
      fun p q ↦ if p = 2 ∧ q = 1 then 4 else if p = 0 ∧ q = 0 then 1 else 0
    bivariateChebyshevResponse θ (1 / 2) (-1 / 2) = 2 := by
  intro θ
  simp only [bivariateChebyshevResponse, Fin.sum_univ_succ, Fin.sum_univ_zero, θ]
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).eval (2⁻¹ : ℝ) = -1 / 2 := by
    rw [Polynomial.Chebyshev.T_two]
    norm_num
  simp [hT2]
  norm_num

end Witnesses

end Papers.arxiv_2608_18522
