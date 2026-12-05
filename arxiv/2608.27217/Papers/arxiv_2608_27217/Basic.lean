module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Akresh, Jacob Beckey, "Tight Bounds
   for Purity and Product Testing from Partial Transposition", arXiv:2608.27217,
   https://arxiv.org/abs/2608.27217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Quantum Operators, Partial Transposition, and Trace-Norm Inequalities

Core operator primitives and preliminary inequalities for the formalization of
Oren Akresh and Jacob Beckey, *Tight Bounds for Purity and Product Testing from Partial
Transposition* (`arXiv:2608.27217`, Preliminaries & End Matter).

## Main definitions

* `Papers.arxiv_2608_27217.maxMixed`: the maximally mixed state `τ_d = (1 / d) • 1`.
* `Papers.arxiv_2608_27217.tensorPower`: the `n`-fold tensor power `A^{⊗ n}` on `Fin n → ι`.
* `Papers.arxiv_2608_27217.tensorWithTail`: `A ⊗ ρ^{⊗ (n - m)}` for `m ≤ n`.
* `Papers.arxiv_2608_27217.partialTranspose`: partial transposition `X^{Γ_S}` on sites `S`.
* `Papers.arxiv_2608_27217.IsPPTBothEffect`, `Papers.arxiv_2608_27217.IsPPTBothPOVM`:
  the PPT-BOTH condition `0 ⪯ M^{Γ_S} ⪯ 1` for every `S ⊆ [n]` (`main.tex` Eq. (142)/(295)).

## Main results

* `Papers.arxiv_2608_27217.trace_partialTranspose_mul`: `tr(X^{Γ_S} Y^{Γ_S}) = tr(XY)`.
* `Papers.arxiv_2608_27217.traceNorm_eq_trace_re_of_posSemidef`: `‖A‖₁ = tr(A)` for `A ⪰ 0`.
* `Papers.arxiv_2608_27217.traceNorm_kronecker`: `‖A ⊗ B‖₁ = ‖A‖₁ ‖B‖₁`.
* `Papers.arxiv_2608_27217.posSemidef_mul_of_commute`: `X, Y ⪰ 0` and `[X, Y] = 0` imply
  `XY ⪰ 0`.
* `Papers.arxiv_2608_27217.norm_trace_mul_le_half_traceNorm`: `0 ⪯ X ⪯ 1` and traceless
  Hermitian `Y` imply `‖tr(XY)‖ ≤ ‖Y‖₁ / 2`.
* `Papers.arxiv_2608_27217.traceDistance_maxMixed_pureState`: `d_tr(τ_d, |ψ⟩⟨ψ|) = 1 - 1 / d`.
-/

public section

namespace Papers.arxiv_2608_27217

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type*}

/-! ### Helper lemmas on Hermitian trace and positive semidefinite matrices -/

/-- The trace of the product of two Hermitian matrices is real (zero imaginary part). -/
theorem trace_mul_im_eq_zero_of_isHermitian [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  have hre := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at hre
  linarith

/-- For two Hermitian matrices, the norm of `tr(A * B)` equals `|(tr(A * B)).re|`. -/
theorem norm_trace_mul_eq_abs_re_of_isHermitian [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖(A * B).trace‖ = |(A * B).trace.re| := by
  have him := trace_mul_im_eq_zero_of_isHermitian hA hB
  have hre : (A * B).trace = ((A * B).trace.re : ℂ) :=
    Complex.ext rfl (by simp [him])
  conv_lhs => rw [hre]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The trace of a positive semidefinite matrix is real and equals its real part cast to `ℂ`. -/
theorem trace_eq_ofReal_re_of_posSemidef [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : A.trace = (A.trace.re : ℂ) := by
  have h := Complex.nonneg_iff.mp hA.trace_nonneg
  exact Complex.ext rfl (by simp [h.2])

/-- A nonnegative real scalar multiple of a positive semidefinite matrix is
positive semidefinite. -/
theorem posSemidef_ofReal_smul {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [show (c : ℂ) • A = c • A from rfl]
  exact hA.smul hc

/-- If `A` and `B` are positive semidefinite and commute, then `A * B` is positive semidefinite. -/
theorem posSemidef_mul_of_commute [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : A * B = B * A) :
    (A * B).PosSemidef := by
  classical
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS2 : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS_comm : Commute S B := by
    change Commute (CFC.sqrt A) B
    rw [CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal hcomm NNReal.sqrt
  have hEq : A * B = S * B * Sᴴ := by
    rw [hS_herm, Matrix.mul_assoc, ← hS_comm.eq, ← Matrix.mul_assoc, hS2]
  rw [hEq]
  exact hB.mul_mul_conjTranspose_same S

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_eq_trace_re_of_posSemidef [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : A.traceNorm = A.trace.re := by
  have hH := hA.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have heig : ∀ i, 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg
  have hsum_abs : ∑ i : ι, |hH.eigenvalues i| = ∑ i : ι, hH.eigenvalues i :=
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (heig i)
  rw [hsum_abs]
  have htr := hH.trace_eq_sum_eigenvalues
  have hre := congrArg Complex.re htr
  simp only [Complex.re_sum] at hre
  exact hre.symm

/-- Reindexing a square matrix by an equivalence preserves its trace. -/
theorem trace_reindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Reindexing a square matrix by an equivalence preserves its trace norm. -/
theorem traceNorm_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  let P : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hsum : ∑ k : κ, star (if e i = k then (1 : ℂ) else 0) *
        (if e j = k then 1 else 0) =
        if e j = e i then 1 else 0 := by
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk
        have : ¬ e i = k := fun h => hk h.symm
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ (e i)) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp
    · have : ¬ e j = e i := fun h => hij (e.injective h.symm)
      simp [hij, this]
  have hconj : Matrix.reindex e e A = P * A * Pᴴ := by
    ext k₁ k₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    have h1 : ∀ i, (P * A) k₁ i = A (e.symm k₁) i := by
      intro i
      rw [Matrix.mul_apply]
      simp only [P, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm k₁)]
      · simp
      · intro j _ hj
        have : ¬ e j = k₁ := fun h => hj (e.injective (by simp [h]))
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · simp
    · intro i _ hi
      have : ¬ e i = k₂ := fun h => hi (e.injective (by simp [h]))
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hconj]
  exact Matrix.traceNorm_isometry_conj hP A

/-- The trace norm is multiplicative over Kronecker products: `‖A ⊗ₖ B‖₁ = ‖A‖₁ * ‖B‖₁`. -/
theorem traceNorm_kronecker [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  have hA : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hB : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  let SA := CFC.sqrt (Aᴴ * A)
  let SB := CFC.sqrt (Bᴴ * B)
  have hSA_psd : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSB_psd : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSA2 : SA * SA = Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hSB2 : SB * SB = Bᴴ * B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  have hprod_psd : (SA ⊗ₖ SB).PosSemidef := hSA_psd.kronecker hSB_psd
  have hsq : (SA ⊗ₖ SB) * (SA ⊗ₖ SB) = (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, hSA2, hSB2, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = SA ⊗ₖ SB :=
    CFC.sqrt_unique hsq hprod_psd.nonneg
  unfold Matrix.traceNorm
  rw [hsqrt, Matrix.trace_kronecker]
  have hSA_tr := trace_eq_ofReal_re_of_posSemidef hSA_psd
  have hSB_tr := trace_eq_ofReal_re_of_posSemidef hSB_psd
  conv_lhs => rw [hSA_tr, hSB_tr]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- If `0 ⪯ X ⪯ 1` and `Y` has zero trace, then `|(tr(X * Y)).re| ≤ ‖Y‖₁ / 2`. -/
theorem abs_re_trace_mul_le_half_traceNorm [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX0 : X.PosSemidef) (hX1 : (1 - X).PosSemidef)
    (hYtr : Y.trace = 0) : |(X * Y).trace.re| ≤ Y.traceNorm / 2 := by
  let P : POVM Bool ι :=
    { effect := fun b => bif b then X else 1 - X
      posSemidef := fun b => by cases b <;> simpa using ‹_›
      sum_effect := by simp }
  have hbound := P.half_sum_abs_densityProb_sub_le_traceDistance Y 0
  have htrue : P.densityProb Y true - P.densityProb 0 true = (X * Y).trace.re := by
    simp [POVM.densityProb, P]
  have hfalse : P.densityProb Y false - P.densityProb 0 false = -(X * Y).trace.re := by
    simp [POVM.densityProb, P, sub_mul, trace_sub, hYtr]
  rw [Fintype.sum_bool, htrue, hfalse, abs_neg] at hbound
  unfold traceDistance at hbound
  rw [sub_zero] at hbound
  linarith

/-- If `0 ⪯ X ⪯ 1` and `Y` is Hermitian with zero trace, then `‖tr(X * Y)‖ ≤ ‖Y‖₁ / 2`. -/
theorem norm_trace_mul_le_half_traceNorm [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX0 : X.PosSemidef) (hX1 : (1 - X).PosSemidef)
    (hY : Y.IsHermitian) (hYtr : Y.trace = 0) : ‖(X * Y).trace‖ ≤ Y.traceNorm / 2 := by
  rw [norm_trace_mul_eq_abs_re_of_isHermitian hX0.isHermitian hY]
  exact abs_re_trace_mul_le_half_traceNorm hX0 hX1 hYtr

/-! ### Maximally mixed state and distance to pure states -/

/-- The **maximally mixed state** `τ_ι = (|ι|)⁻¹ • 1` on `ℂ^ι`. -/
noncomputable def maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

@[simp]
theorem maxMixed_apply [Fintype ι] [DecidableEq ι] (i j : ι) :
    maxMixed ι i j = if i = j then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  rw [maxMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `maxMixed ι` is positive semidefinite. -/
theorem posSemidef_maxMixed [Fintype ι] [DecidableEq ι] : (maxMixed ι).PosSemidef := by
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have heq : maxMixed ι = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp [maxMixed]
  rw [heq]
  exact posSemidef_ofReal_smul hc Matrix.PosSemidef.one

/-- `maxMixed ι` is Hermitian. -/
theorem isHermitian_maxMixed [Fintype ι] [DecidableEq ι] : (maxMixed ι).IsHermitian :=
  posSemidef_maxMixed.isHermitian

/-- `maxMixed ι` is invariant under transpose. -/
@[simp]
theorem transpose_maxMixed [Fintype ι] [DecidableEq ι] : (maxMixed ι)ᵀ = maxMixed ι := by
  simp [maxMixed]

/-- `maxMixed ι` has trace `1` when `ι` is nonempty. -/
theorem trace_maxMixed [Fintype ι] [DecidableEq ι] [Nonempty ι] : (maxMixed ι).trace = 1 := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [maxMixed, trace_smul, trace_one, hcard]

/-- `maxMixed ι` is a density matrix when `ι` is nonempty. -/
theorem isDensityMatrix_maxMixed [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maxMixed ι) :=
  ⟨posSemidef_maxMixed, trace_maxMixed⟩

/-- `maxMixed ι` is invariant under unitary conjugation. -/
theorem conj_unitary_maxMixed [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : U * maxMixed ι * Uᴴ = maxMixed ι := by
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  simp [maxMixed, hUU]

/-- The trace norm of `maxMixed ι` equals `1` when `ι` is nonempty. -/
theorem traceNorm_maxMixed [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (maxMixed ι).traceNorm = 1 := by
  rw [traceNorm_eq_trace_re_of_posSemidef posSemidef_maxMixed, trace_maxMixed]
  simp

/-- The trace distance between any pure state `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`) and the maximally mixed state
`τ_d` is `1 - 1 / d` (`main.tex` lines 161–163). -/
theorem traceDistance_pureState_maxMixed [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState ψ) (maxMixed ι) = 1 - (Fintype.card ι : ℝ)⁻¹ := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let P : Matrix ι ι ℂ := pureState ψ
  have hP_psd : P.PosSemidef := posSemidef_pureState ψ
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hP2 : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, pureState_apply]
    calc
      ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
          = ψ.ofLp i * (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
      _ = ψ.ofLp i * ((‖ψ‖ ^ 2 : ℝ) : ℂ) * star (ψ.ofLp j) := by
              have hsum : (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
                rw [EuclideanSpace.norm_sq_eq]
                push_cast
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                push_cast
                rfl
              rw [hsum]
      _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hψ]; simp
  have hQ_psd : (1 - P).PosSemidef := by
    have hQ_herm : (1 - P).IsHermitian := isHermitian_one.sub hP_herm
    have hQ2 : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [hQ_herm.eq, hQ2]
    rw [heq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  have hdecomp : P - maxMixed ι =
      (((1 - d⁻¹ : ℝ) : ℂ) • P) - (((d⁻¹ : ℝ) : ℂ) • (1 - P)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, maxMixed_apply, Matrix.one_apply, smul_eq_mul]
    push_cast [d]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hA_psd : (((1 - d⁻¹ : ℝ) : ℂ) • P).PosSemidef := by
    have h1 : 0 ≤ 1 - d⁻¹ := by
      have hcard_ge : (1 : ℕ) ≤ Fintype.card ι :=
        Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
      have hle : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hcard_ge
      have : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle
      linarith
    exact posSemidef_ofReal_smul h1 hP_psd
  have hB_psd : (((d⁻¹ : ℝ) : ℂ) • (1 - P)).PosSemidef :=
    posSemidef_ofReal_smul (inv_nonneg.mpr hd_pos.le) hQ_psd
  have hA_tr : ((((1 - d⁻¹ : ℝ) : ℂ) • P).trace).re = 1 - d⁻¹ := by
    rw [trace_smul, smul_eq_mul, trace_pureState, hψ]
    simp
  have hB_tr : ((((d⁻¹ : ℝ) : ℂ) • (1 - P)).trace).re = 1 - d⁻¹ := by
    rw [trace_smul, smul_eq_mul, trace_sub, trace_one, trace_pureState, hψ]
    simp only [one_pow, Complex.ofReal_one, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.natCast_re, Complex.one_re, zero_mul, sub_zero]
    change d⁻¹ * (d - 1) = 1 - d⁻¹
    field_simp [hd_pos.ne']
  have hle : traceDistance P (maxMixed ι) ≤ 1 - d⁻¹ := by
    unfold traceDistance
    rw [hdecomp, sub_eq_add_neg]
    have htri := Matrix.traceNorm_add_le (((1 - d⁻¹ : ℝ) : ℂ) • P)
      (-(((d⁻¹ : ℝ) : ℂ) • (1 - P)))
    rw [Matrix.traceNorm_neg, traceNorm_eq_trace_re_of_posSemidef hA_psd,
      traceNorm_eq_trace_re_of_posSemidef hB_psd, hA_tr, hB_tr] at htri
    linarith
  have hge : 1 - d⁻¹ ≤ traceDistance P (maxMixed ι) := by
    have htr0 : (P - maxMixed ι).trace = 0 := by
      rw [trace_sub, trace_pureState, hψ, trace_maxMixed]
      simp
    have hbound := abs_re_trace_mul_le_half_traceNorm hP_psd hQ_psd htr0
    have hmul : P * (P - maxMixed ι) = ((1 - d⁻¹ : ℝ) : ℂ) • P := by
      rw [mul_sub, hP2, maxMixed, Matrix.mul_smul, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, d]
      push_cast
      ring
    rw [hmul, hA_tr] at hbound
    unfold traceDistance
    exact (le_abs_self _).trans hbound
  exact le_antisymm hle hge

/-- Symmetric form: `traceDistance (maxMixed ι) (pureState ψ) = 1 - 1 / d`. -/
theorem traceDistance_maxMixed_pureState [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    traceDistance (maxMixed ι) (pureState ψ) = 1 - (Fintype.card ι : ℝ)⁻¹ := by
  rw [traceDistance_comm, traceDistance_pureState_maxMixed hψ]

/-! ### `n`-fold tensor powers and tail tensor products -/

/-- The `n`-fold tensor power `A^{⊗ n}` on `Fin n → ι`. -/
def tensorPower (n : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, A (x i) (y i)

@[simp]
theorem tensorPower_apply (n : ℕ) (A : Matrix ι ι ℂ) (x y : Fin n → ι) :
    tensorPower n A x y = ∏ i : Fin n, A (x i) (y i) := by
  rfl

/-- `tensorPower n 1 = 1`. -/
@[simp]
theorem tensorPower_one [DecidableEq ι] (n : ℕ) :
    tensorPower n (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  rw [tensorPower_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply, ite_eq_right hi])

/-- `tensorPower n` is multiplicative: `(A * B)^{⊗ n} = A^{⊗ n} * B^{⊗ n}`. -/
theorem tensorPower_mul [Fintype ι] (n : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext x z
  rw [tensorPower_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, tensorPower_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

/-- `(A^{⊗ n})ᴴ = (Aᴴ)^{⊗ n}`. -/
theorem tensorPower_conjTranspose (n : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPower n A)ᴴ = tensorPower n Aᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, tensorPower_apply, tensorPower_apply, star_prod]
  rfl

/-- `tensorPower n` preserves Hermiticity. -/
theorem isHermitian_tensorPower {n : ℕ} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (tensorPower n A).IsHermitian := by
  rw [IsHermitian, tensorPower_conjTranspose, hA.eq]

/-- `tensorPower n` preserves trace multiplicatively: `tr(A^{⊗ n}) = (tr A)^n`. -/
theorem trace_tensorPower [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPower n A).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPower_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ι) => A a a)]
  simp

/-- `tensorPower n` preserves positive semidefiniteness. -/
theorem posSemidef_tensorPower [Finite ι] (n : ℕ) {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : (tensorPower n A).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS2 : Sᴴ * S = A := by rw [hS_herm]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hEq : tensorPower n A = (tensorPower n S)ᴴ * tensorPower n S := by
    rw [tensorPower_conjTranspose, ← tensorPower_mul, hS2]
  rw [hEq]
  exact posSemidef_conjTranspose_mul_self (tensorPower n S)

/-- `tensorPower n` preserves density matrices. -/
theorem isDensityMatrix_tensorPower [Fintype ι] (n : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (tensorPower n ρ) :=
  ⟨posSemidef_tensorPower n hρ.posSemidef, by rw [trace_tensorPower, hρ.trace_eq_one, one_pow]⟩

/-- The `n`-fold tensor power of a pure state `|ψ⟩⟨ψ|` is the pure state `|ψ^{⊗ n}⟩⟨ψ^{⊗ n}|`. -/
theorem tensorPower_pureState (n : ℕ) (ψ : EuclideanSpace ℂ ι) :
    tensorPower n (pureState ψ) =
      pureState (WithLp.toLp 2 fun x : Fin n → ι => ∏ i : Fin n, ψ.ofLp (x i)) := by
  ext x y
  simp only [tensorPower_apply, pureState_apply, Finset.prod_mul_distrib, star_prod]

/-- The operator `A ⊗ ρ^{⊗ (n - m)}` on `Fin n → ι` for `m ≤ n`, avoiding index casts. -/
def tensorWithTail {m n : ℕ} (hm : m ≤ n) (A : Matrix (Fin m → ι) (Fin m → ι) ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y =>
    A (fun i => x (Fin.castLE hm i)) (fun i => y (Fin.castLE hm i)) *
      ∏ j : Fin n with m ≤ j.1, ρ (x j) (y j)

@[simp]
theorem tensorWithTail_apply {m n : ℕ} (hm : m ≤ n) (A : Matrix (Fin m → ι) (Fin m → ι) ℂ)
    (ρ : Matrix ι ι ℂ) (x y : Fin n → ι) :
    tensorWithTail hm A ρ x y =
      A (fun i => x (Fin.castLE hm i)) (fun i => y (Fin.castLE hm i)) *
        ∏ j : Fin n with m ≤ j.1, ρ (x j) (y j) := by
  rfl

/-- `tensorWithTail` at `m = n` is the identity on `A`. -/
@[simp]
theorem tensorWithTail_self {n : ℕ} (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    tensorWithTail le_rfl A ρ = A := by
  ext x y
  simp only [tensorWithTail_apply, Fin.castLE_rfl]
  have hempty : (Finset.univ.filter fun j : Fin n => n ≤ j.1) = ∅ := by
    ext j
    simp [Nat.not_le.mpr j.2]
  rw [hempty, Finset.prod_empty, mul_one]
  rfl

/-- `tensorWithTail` is linear in the first matrix: subtraction. -/
theorem tensorWithTail_sub {m n : ℕ} (hm : m ≤ n) (A B : Matrix (Fin m → ι) (Fin m → ι) ℂ)
    (ρ : Matrix ι ι ℂ) :
    tensorWithTail hm (A - B) ρ = tensorWithTail hm A ρ - tensorWithTail hm B ρ := by
  ext x y
  simp [tensorWithTail_apply, sub_mul]

/-- `tensorWithTail` is linear in the first matrix: addition. -/
theorem tensorWithTail_add {m n : ℕ} (hm : m ≤ n) (A B : Matrix (Fin m → ι) (Fin m → ι) ℂ)
    (ρ : Matrix ι ι ℂ) :
    tensorWithTail hm (A + B) ρ = tensorWithTail hm A ρ + tensorWithTail hm B ρ := by
  ext x y
  simp [tensorWithTail_apply, add_mul]

/-- `tensorWithTail` is linear in the first matrix: scalar multiplication. -/
theorem tensorWithTail_smul {m n : ℕ} (hm : m ≤ n) (c : ℂ)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    tensorWithTail hm (c • A) ρ = c • tensorWithTail hm A ρ := by
  ext x y
  simp [tensorWithTail_apply, mul_assoc]

/-- `tensorWithTail` is linear in the first matrix: finite sums. -/
theorem tensorWithTail_sum {α : Type*} {m n : ℕ} (hm : m ≤ n) (s : Finset α)
    (f : α → Matrix (Fin m → ι) (Fin m → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    tensorWithTail hm (∑ a ∈ s, f a) ρ = ∑ a ∈ s, tensorWithTail hm (f a) ρ := by
  ext x y
  simp only [tensorWithTail_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Associativity of appending a tail of copies of `ρ`. -/
theorem tensorWithTail_tensorWithTail {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (A : Matrix (Fin k → ι) (Fin k → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    tensorWithTail hmn (tensorWithTail hkm A ρ) ρ =
      tensorWithTail (hkm.trans hmn) A ρ := by
  ext x y
  simp only [tensorWithTail_apply, Fin.castLE_castLE, mul_assoc]
  congr 1
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => k ≤ j.1 ∧ j.1 < m)
      (Finset.univ.filter fun j : Fin n => m ≤ j.1) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hunion : (Finset.univ.filter fun j : Fin n => k ≤ j.1 ∧ j.1 < m) ∪
      (Finset.univ.filter fun j : Fin n => m ≤ j.1) =
      (Finset.univ.filter fun j : Fin n => k ≤ j.1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [← hunion, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_bij (fun j _ => Fin.castLE hmn j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.castLE_injective hmn h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj.2⟩, by simp [hj.1], rfl⟩
  · intro j _
    rfl

/-- `tensorWithTail` at `m = 1` on `tensorPower 1 ρ` equals `tensorPower n ρ`. -/
theorem tensorWithTail_one_tensorPower {n : ℕ} (hn : 1 ≤ n) (ρ : Matrix ι ι ℂ) :
    tensorWithTail hn (tensorPower 1 ρ) ρ = tensorPower n ρ := by
  ext x y
  rw [tensorWithTail_apply, tensorPower_apply, tensorPower_apply, Fin.prod_univ_one]
  have hmem : (⟨0, hn⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1) := by
    simp
  have hinsert : insert (⟨0, hn⟩ : Fin n) (Finset.univ.filter fun j : Fin n => 1 ≤ j.1) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : j.1 = 0
    · left; exact Fin.ext h0
    · right; omega
  have hcast : Fin.castLE hn 0 = (⟨0, hn⟩ : Fin n) := rfl
  rw [hcast]
  conv_rhs => rw [← hinsert, Finset.prod_insert hmem]

/-- `tensorWithTail` at `m = 0` on `1` equals `tensorPower n ρ`. -/
theorem tensorWithTail_zero_one [DecidableEq ι] (n : ℕ) (ρ : Matrix ι ι ℂ) :
    tensorWithTail (Nat.zero_le n) (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) ρ =
      tensorPower n ρ := by
  ext x y
  rw [tensorWithTail_apply, tensorPower_apply, Matrix.one_apply]
  have hfun : (fun i : Fin 0 => x (Fin.castLE (Nat.zero_le n) i)) =
      (fun i : Fin 0 => y (Fin.castLE (Nat.zero_le n) i)) := Subsingleton.elim _ _
  have hall : (Finset.univ.filter fun j : Fin n => 0 ≤ j.1) = Finset.univ := by
    ext j; simp
  rw [ite_eq_left hfun, one_mul, hall]

/-- Canonical splitting equivalence `(Fin n → ι) ≃ (Fin m → ι) × ({j : Fin n // m ≤ j.1} → ι)`. -/
def splitFinFunEquiv {m n : ℕ} (hm : m ≤ n) :
    (Fin n → ι) ≃ (Fin m → ι) × ({j : Fin n // m ≤ j.1} → ι) where
  toFun x := (fun i => x (Fin.castLE hm i), fun j => x j.1)
  invFun p j :=
    if h : j.1 < m then p.1 ⟨j.1, h⟩ else p.2 ⟨j, Nat.le_of_not_lt h⟩
  left_inv x := by
    funext j
    by_cases h : j.1 < m
    · simp [h, Fin.castLE]
    · simp [h]
  right_inv p := by
    ext i
    · simp [i.2]
    · have : ¬ i.1.1 < m := Nat.not_lt.mpr i.2
      simp [this]

/-- Under `splitFinFunEquiv`, `tensorWithTail hm A ρ` is a Kronecker product. -/
theorem tensorWithTail_eq_reindex_kronecker {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    tensorWithTail hm A ρ =
      Matrix.reindex (splitFinFunEquiv hm).symm (splitFinFunEquiv hm).symm
        (A ⊗ₖ Matrix.of fun (x y : {j : Fin n // m ≤ j.1} → ι) =>
          ∏ j : {j : Fin n // m ≤ j.1}, ρ (x j) (y j)) := by
  ext x y
  simp only [tensorWithTail_apply, reindex_apply, submatrix_apply, Equiv.symm_symm,
    kroneckerMap_apply, splitFinFunEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.filter fun j : Fin n => m ≤ j.1)
    (p := fun j : Fin n => m ≤ j.1) (fun _ => by simp)]

/-- Cardinality of the tail index set `{j : Fin n // m ≤ j.1}`. -/
private theorem card_tail_indices {m n : ℕ} :
    Fintype.card {j : Fin n // m ≤ j.1} = n - m := by
  rw [Fintype.card_subtype]
  have hbij : (Finset.univ.filter fun j : Fin n => m ≤ j.1).card = (Finset.Ico m n).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  rw [hbij, Nat.card_Ico]

/-- The trace of `tensorWithTail hm A ρ` equals `tr(A) * (tr ρ)^(n - m)`. -/
theorem trace_tensorWithTail [Fintype ι] {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    (tensorWithTail hm A ρ).trace = A.trace * ρ.trace ^ (n - m) := by
  classical
  have hcard : Fintype.card {j : Fin n // m ≤ j.1} = n - m := card_tail_indices
  rw [tensorWithTail_eq_reindex_kronecker hm A ρ, trace_reindex, Matrix.trace_kronecker]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (_ : {j : Fin n // m ≤ j.1}) (a : ι) => ρ a a)]
  simp [hcard]

/-- `tensorWithTail` preserves Hermiticity. -/
theorem isHermitian_tensorWithTail {m n : ℕ} (hm : m ≤ n)
    {A : Matrix (Fin m → ι) (Fin m → ι) ℂ} {ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hρ : ρ.IsHermitian) :
    (tensorWithTail hm A ρ).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, tensorWithTail_apply, tensorWithTail_apply,
    star_mul, mul_comm, star_prod]
  have hAxy : star (A (fun i => y (Fin.castLE hm i)) (fun i => x (Fin.castLE hm i))) =
      A (fun i => x (Fin.castLE hm i)) (fun i => y (Fin.castLE hm i)) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq _) _
  rw [hAxy]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ.eq (x j)) (y j)

/-- `tensorWithTail` preserves positive semidefiniteness. -/
theorem posSemidef_tensorWithTail [Finite ι] {m n : ℕ} (hm : m ≤ n)
    {A : Matrix (Fin m → ι) (Fin m → ι) ℂ} {ρ : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) :
    (tensorWithTail hm A ρ).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  rw [tensorWithTail_eq_reindex_kronecker hm A ρ]
  let eFin : {j : Fin n // m ≤ j.1} ≃ Fin (n - m) := Fintype.equivFinOfCardEq card_tail_indices
  let eArrow : ({j : Fin n // m ≤ j.1} → ι) ≃ (Fin (n - m) → ι) :=
    Equiv.arrowCongr eFin (Equiv.refl ι)
  have htail_eq :
      (Matrix.of fun (x y : {j : Fin n // m ≤ j.1} → ι) =>
          ∏ j : {j : Fin n // m ≤ j.1}, ρ (x j) (y j)) =
        Matrix.reindex eArrow.symm eArrow.symm (tensorPower (n - m) ρ) := by
    ext x y
    simp only [Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_symm, tensorPower_apply]
    refine Fintype.prod_equiv eFin _ _ fun j => ?_
    simp [eArrow]
  have htail_psd : (Matrix.of fun (x y : {j : Fin n // m ≤ j.1} → ι) =>
      ∏ j : {j : Fin n // m ≤ j.1}, ρ (x j) (y j)).PosSemidef := by
    rw [htail_eq]
    exact (posSemidef_tensorPower (n - m) hρ).submatrix _
  exact (hA.kronecker htail_psd).submatrix _

/-- The trace norm of `tensorWithTail hm A ρ` equals `‖A‖₁ * ‖ρ‖₁ ^ (n - m)` when `ρ ⪰ 0`. -/
theorem traceNorm_tensorWithTail [Fintype ι] [DecidableEq ι] {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (tensorWithTail hm A ρ).traceNorm = A.traceNorm * ρ.trace.re ^ (n - m) := by
  let eFin : {j : Fin n // m ≤ j.1} ≃ Fin (n - m) := Fintype.equivFinOfCardEq card_tail_indices
  let eArrow : ({j : Fin n // m ≤ j.1} → ι) ≃ (Fin (n - m) → ι) :=
    Equiv.arrowCongr eFin (Equiv.refl ι)
  have htail_eq :
      (Matrix.of fun (x y : {j : Fin n // m ≤ j.1} → ι) =>
          ∏ j : {j : Fin n // m ≤ j.1}, ρ (x j) (y j)) =
        Matrix.reindex eArrow.symm eArrow.symm (tensorPower (n - m) ρ) := by
    ext x y
    simp only [Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_symm, tensorPower_apply]
    refine Fintype.prod_equiv eFin _ _ fun j => ?_
    simp [eArrow]
  have hpow : (ρ.trace ^ (n - m)).re = ρ.trace.re ^ (n - m) := by
    have htr := trace_eq_ofReal_re_of_posSemidef hρ
    conv_lhs => rw [htr, ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  rw [tensorWithTail_eq_reindex_kronecker hm A ρ, traceNorm_reindex, traceNorm_kronecker,
    htail_eq, traceNorm_reindex,
    traceNorm_eq_trace_re_of_posSemidef (posSemidef_tensorPower (n - m) hρ), trace_tensorPower,
    hpow]

/-- If `ρ` is a density matrix, then `‖tensorWithTail hm A ρ‖₁ = ‖A‖₁`. -/
theorem traceNorm_tensorWithTail_of_isDensityMatrix [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (hm : m ≤ n) (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    (tensorWithTail hm A ρ).traceNorm = A.traceNorm := by
  rw [traceNorm_tensorWithTail hm A hρ.posSemidef, hρ.trace_eq_one]
  simp

/-! ### Partial transposition and PPT-BOTH measurements -/

/-- Swap coordinates of `x, y : Fin n → ι` on sites in `S : Finset (Fin n)`. -/
def swapOn {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → ι) : Fin n → ι :=
  fun i => if i ∈ S then y i else x i

@[simp]
theorem swapOn_apply {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → ι) (i : Fin n) :
    swapOn S x y i = if i ∈ S then y i else x i := by
  rfl

/-- Partial transposition `X^{Γ_S}` of an operator on `(ℂ^ι)^{⊗ n}` with respect to the sites
`S ⊆ Fin n` (`main.tex` lines 142, 287). -/
def partialTranspose {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => X (swapOn S x y) (swapOn S y x)

@[simp]
theorem partialTranspose_apply {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x y : Fin n → ι) :
    partialTranspose S X x y = X (swapOn S x y) (swapOn S y x) := by
  rfl

/-- Partial transposition on the empty set is the identity. -/
@[simp]
theorem partialTranspose_empty {n : ℕ} (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose (∅ : Finset (Fin n)) X = X := by
  ext x y
  rw [partialTranspose_apply]
  have h1 : swapOn (∅ : Finset (Fin n)) x y = x := by funext i; simp [swapOn]
  have h2 : swapOn (∅ : Finset (Fin n)) y x = y := by funext i; simp [swapOn]
  rw [h1, h2]

/-- Partial transposition is involutive: `(X^{Γ_S})^{Γ_S} = X`. -/
@[simp]
theorem partialTranspose_involutive {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (partialTranspose S X) = X := by
  ext x y
  have h1 : swapOn S (swapOn S x y) (swapOn S y x) = x := by
    funext i; by_cases hi : i ∈ S <;> simp [swapOn, hi]
  have h2 : swapOn S (swapOn S y x) (swapOn S x y) = y := by
    funext i; by_cases hi : i ∈ S <;> simp [swapOn, hi]
  rw [partialTranspose_apply, partialTranspose_apply, h1, h2]

/-- Partial transposition preserves addition. -/
theorem partialTranspose_add {n : ℕ} (S : Finset (Fin n))
    (X Y : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (X + Y) = partialTranspose S X + partialTranspose S Y := by
  ext x y; rfl

/-- Partial transposition preserves subtraction. -/
theorem partialTranspose_sub {n : ℕ} (S : Finset (Fin n))
    (X Y : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (X - Y) = partialTranspose S X - partialTranspose S Y := by
  ext x y; rfl

/-- Partial transposition preserves negation. -/
theorem partialTranspose_neg {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (-X) = -partialTranspose S X := by
  ext x y; rfl

/-- Partial transposition preserves scalar multiplication. -/
theorem partialTranspose_smul {n : ℕ} (S : Finset (Fin n)) (c : ℂ)
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (c • X) = c • partialTranspose S X := by
  ext x y; rfl

/-- Partial transposition preserves finite sums. -/
theorem partialTranspose_sum {α : Type*} {n : ℕ} (S : Finset (Fin n)) (s : Finset α)
    (f : α → Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (∑ a ∈ s, f a) = ∑ a ∈ s, partialTranspose S (f a) := by
  ext x y
  simp [partialTranspose_apply, Matrix.sum_apply]

/-- Partial transposition fixes the identity matrix. -/
@[simp]
theorem partialTranspose_one [DecidableEq ι] {n : ℕ} (S : Finset (Fin n)) :
    partialTranspose S (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) = 1 := by
  ext x y
  rw [partialTranspose_apply, Matrix.one_apply, Matrix.one_apply]
  have hiff : swapOn S x y = swapOn S y x ↔ x = y := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      by_cases hS : i ∈ S
      · simp only [swapOn, ite_eq_left hS] at hi
        exact hi.symm
      · simp only [swapOn, ite_eq_right hS] at hi
        exact hi
    · intro h; subst h; rfl
  simp [hiff]

/-- Partial transposition commutes with conjugate transpose: `(X^{Γ_S})ᴴ = (Xᴴ)^{Γ_S}`. -/
theorem partialTranspose_conjTranspose {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (partialTranspose S X)ᴴ = partialTranspose S Xᴴ := by
  ext x y; rfl

/-- Partial transposition preserves Hermiticity. -/
theorem isHermitian_partialTranspose {n : ℕ} (S : Finset (Fin n))
    {X : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hX : X.IsHermitian) :
    (partialTranspose S X).IsHermitian := by
  rw [IsHermitian, partialTranspose_conjTranspose, hX.eq]

/-- Partial transposition preserves trace (`main.tex` line 287): `tr(X^{Γ_S}) = tr(X)`. -/
@[simp]
theorem trace_partialTranspose [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (partialTranspose S X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : swapOn S x x = x := by
    funext i; by_cases hi : i ∈ S <;> simp [swapOn, hi]
  rw [hx]

/-- Partial transposition is self-adjoint with respect to the Hilbert–Schmidt trace pairing
(`main.tex` line 192, 287): `tr(X^{Γ_S} Y^{Γ_S}) = tr(X Y)`. -/
theorem trace_partialTranspose_mul [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    (X Y : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (partialTranspose S X * partialTranspose S Y).trace = (X * Y).trace := by
  let e : ((Fin n → ι) × (Fin n → ι)) ≃ ((Fin n → ι) × (Fin n → ι)) :=
    { toFun := fun p => (swapOn S p.1 p.2, swapOn S p.2 p.1)
      invFun := fun p => (swapOn S p.1 p.2, swapOn S p.2 p.1)
      left_inv := fun p => by
        ext i <;> by_cases hi : i ∈ S <;> simp [swapOn, hi]
      right_inv := fun p => by
        ext i <;> by_cases hi : i ∈ S <;> simp [swapOn, hi] }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTranspose_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Partial transposition on a singleton `{j}` with `j < m` acts only on the first `m` sites of
`tensorWithTail hm A ρ`. -/
theorem partialTranspose_singleton_tensorWithTail {m n : ℕ} (hm : m ≤ n) (j : Fin m)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) (ρ : Matrix ι ι ℂ) :
    partialTranspose {Fin.castLE hm j} (tensorWithTail hm A ρ) =
      tensorWithTail hm (partialTranspose {j} A) ρ := by
  ext x y
  simp only [partialTranspose_apply, tensorWithTail_apply]
  have h1 : (fun i : Fin m => swapOn {Fin.castLE hm j} x y (Fin.castLE hm i)) =
      swapOn {j} (fun i => x (Fin.castLE hm i)) (fun i => y (Fin.castLE hm i)) := by
    funext i
    simp [swapOn, Fin.castLE_inj]
  have h2 : (fun i : Fin m => swapOn {Fin.castLE hm j} y x (Fin.castLE hm i)) =
      swapOn {j} (fun i => y (Fin.castLE hm i)) (fun i => x (Fin.castLE hm i)) := by
    funext i
    simp [swapOn, Fin.castLE_inj]
  rw [h1, h2]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hne : k ≠ Fin.castLE hm j := by
    intro h
    have : k.1 = j.1 := by simpa [Fin.castLE] using congrArg Fin.val h
    omega
  simp [swapOn, hne]

/-- Partial transposition of `tensorPower n A` fixes `tensorPower n A` when `Aᵀ = A`. -/
theorem partialTranspose_tensorPower {n : ℕ} (S : Finset (Fin n)) (A : Matrix ι ι ℂ)
    (hAT : Aᵀ = A) : partialTranspose S (tensorPower n A) = tensorPower n A := by
  ext x y
  simp only [partialTranspose_apply, tensorPower_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [swapOn, ite_eq_left hi]
    exact congrFun (congrFun hAT (x i)) (y i)
  · simp [swapOn, hi]

/-- A matrix `M` on `(ℂ^ι)^{⊗ n}` is a **PPT-BOTH effect** if `0 ⪯ M^{Γ_S} ⪯ 1` for every subset
`S ⊆ Fin n` (`main.tex` Eq. (142), Eq. (295)). -/
def IsPPTBothEffect [DecidableEq ι] {n : ℕ}
    (M : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Prop :=
  ∀ S : Finset (Fin n),
    (partialTranspose S M).PosSemidef ∧ (1 - partialTranspose S M).PosSemidef

/-- Characterization of `IsPPTBothEffect`. -/
theorem isPPTBothEffect_iff [DecidableEq ι] {n : ℕ}
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} :
    IsPPTBothEffect M ↔
      ∀ S : Finset (Fin n),
        (partialTranspose S M).PosSemidef ∧ (1 - partialTranspose S M).PosSemidef := by
  rfl

/-- A two-outcome POVM `{M, 1 - M}` on `(ℂ^ι)^{⊗ n}` is **PPT-BOTH** if both effects remain
positive semidefinite after partial transposition of any subset `S ⊆ Fin n` (`main.tex`
lines 140–144, 293–296). -/
def IsPPTBothPOVM [Fintype ι] [DecidableEq ι] {n : ℕ}
    (P : POVM Bool (Fin n → ι)) : Prop :=
  ∀ (S : Finset (Fin n)) (b : Bool), (partialTranspose S (P.effect b)).PosSemidef

/-- A two-outcome POVM `P` is PPT-BOTH if and only if its accepting effect `P.effect true`
satisfies `0 ⪯ (P.effect true)^{Γ_S} ⪯ 1` for all `S ⊆ Fin n`. -/
theorem isPPTBothPOVM_iff [Fintype ι] [DecidableEq ι] {n : ℕ}
    (P : POVM Bool (Fin n → ι)) :
    IsPPTBothPOVM P ↔ IsPPTBothEffect (P.effect true) := by
  have hfalse : P.effect false = 1 - P.effect true := by
    have hsum := P.sum_effect
    rw [Fintype.sum_bool] at hsum
    exact eq_sub_of_add_eq' hsum
  constructor
  · intro h S
    refine ⟨h S true, ?_⟩
    have hpt := h S false
    rw [hfalse, partialTranspose_sub, partialTranspose_one] at hpt
    exact hpt
  · intro h S b
    cases b
    · rw [hfalse, partialTranspose_sub, partialTranspose_one]
      exact (h S).2
    · exact (h S).1

/-- A PPT-BOTH effect is in particular positive semidefinite (take `S = ∅`). -/
theorem IsPPTBothEffect.posSemidef [DecidableEq ι] {n : ℕ}
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsPPTBothEffect M) : M.PosSemidef := by
  simpa using (hM ∅).1

/-- For a PPT-BOTH effect `M`, `1 - M` is positive semidefinite (take `S = ∅`). -/
theorem IsPPTBothEffect.one_sub_posSemidef [DecidableEq ι] {n : ℕ}
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsPPTBothEffect M) : (1 - M).PosSemidef := by
  simpa using (hM ∅).2

end Papers.arxiv_2608_27217
