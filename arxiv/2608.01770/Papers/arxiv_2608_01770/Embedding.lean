module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct-Sum Embedding into Noncommuting States (Section 4.2.1)

This module formalizes the direct-sum embedding `ω_{G,q}` and fixed rank-`r` reference state
`σ = P_T / r` from Section 4.2 of *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic
in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `maxEntangledB`, `embeddedPureVec`, `embeddedState`, `refState`: the fixed maximally entangled
  state `|ϕ⟩_{BE}` (`eq:phi-fixed`), embedded pure state `|Φ_{G,q}⟩` (`eq:Phi-Gq`), embedded mixed
  state `ω_{G,q}`, and rank-`r` reference state `σ = P_T / r` (`eq:sigma-final`).
* `finTwoMulEquivSum`, `embeddedStateFin`, `refStateFin`: `Fin (2 * r)`-indexed versions on
  `ℂ^{2r}`.

## Main results

* `embeddedState_block_formula`: block decomposition (`eq:omega-block`).
* `rootFidelity_embeddedState`, `rootFidelity_embeddedStateFin`: exact fidelity scaling
  `F(ω_{G,q}, σ) = √q T(G)` (`eq:fidelity-embedding`).
* `embeddedState_not_commute_refState`, `embeddedStateFin_not_commute_refStateFin`: noncommutativity
  `[ω_{G,q}, σ] ≠ 0` (`eq:noncommuting`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Direct-sum embedding and noncommuting reference (`eq:phi-fixed`–`eq:noncommuting`) -/

section DirectSumEmbedding

/-- Fixed maximally entangled state `|ϕ⟩_{BE} = r^{-1/2} ∑_j |B_j⟩|E_j⟩` (`eq:phi-fixed`). -/
noncomputable def maxEntangledB (r : ℕ) : EuclideanSpace ℂ (Fin r × Fin r) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt (r : ℝ) : ℂ)⁻¹) else 0

/-- Embedded pure state `|Φ_{G,q}⟩ = √q |ψ_G⟩_{TE} + √(1 - q) |ϕ⟩_{BE}` on `(T ⊕ B) ⊗ E`
(`eq:Phi-Gq`). -/
noncomputable def embeddedPureVec {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) :
    EuclideanSpace ℂ ((Fin r ⊕ Fin r) × Fin r) :=
  WithLp.toLp 2 fun p ↦ match p.1 with
    | Sum.inl i => (Real.sqrt q : ℂ) * (normalizedVec G).ofLp (i, p.2)
    | Sum.inr i => (Real.sqrt (1 - q) : ℂ) * (maxEntangledB r).ofLp (i, p.2)

/-- Embedded mixed state `ω_{G,q} = tr_E |Φ_{G,q}⟩⟨Φ_{G,q}|` on `T ⊕ B` (`eq:Phi-Gq`). -/
noncomputable def embeddedState {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  partialTraceRight (pureState (embeddedPureVec G q))

/-- Fixed rank-`r` reference state `σ = P_T / r` on `T ⊕ B` (`eq:sigma-final`). -/
noncomputable def refState (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  Matrix.fromBlocks (((r : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ)) 0 0 0

/-- Equivalence `Fin (2 * r) ≃ Fin r ⊕ Fin r` for indexing `ℂ^{2r} = T ⊕ B`. -/
def finTwoMulEquivSum (r : ℕ) : Fin (2 * r) ≃ Fin r ⊕ Fin r :=
  (finCongr (two_mul r)).trans finSumFinEquiv.symm

/-- `Fin (2 * r)`-indexed version of `embeddedState G q`. -/
noncomputable def embeddedStateFin {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  (embeddedState G q).submatrix (finTwoMulEquivSum r) (finTwoMulEquivSum r)

/-- `Fin (2 * r)`-indexed version of `refState r`. -/
noncomputable def refStateFin (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  (refState r).submatrix (finTwoMulEquivSum r) (finTwoMulEquivSum r)

/-- Definitional unfolding of `embeddedState`. -/
theorem embeddedState_eq {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) :
    embeddedState G q = partialTraceRight (pureState (embeddedPureVec G q)) := by
  unfold embeddedState; rfl

/-- Definitional unfolding of `embeddedStateFin`. -/
theorem embeddedStateFin_eq {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) :
    embeddedStateFin G q =
      (embeddedState G q).submatrix (finTwoMulEquivSum r) (finTwoMulEquivSum r) := by
  unfold embeddedStateFin; rfl

/-- Uhlmann trace-square-root formula for root fidelity between PSD matrices. -/
theorem rootFidelity_eq_re_trace_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    rootFidelity ρ σ = (CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)).trace.re := by
  unfold rootFidelity Matrix.traceNorm
  have hρs : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hσs : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hmul : (CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ) =
      CFC.sqrt σ * ρ * CFC.sqrt σ := by
    rw [Matrix.conjTranspose_mul, hρs.eq, hσs.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt ρ), CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, ← Matrix.mul_assoc]
  rw [hmul]

theorem maxEntangledB_apply (r : ℕ) (p : Fin r × Fin r) :
    (maxEntangledB r).ofLp p = if p.1 = p.2 then ((Real.sqrt (r : ℝ) : ℂ)⁻¹) else 0 := by
  unfold maxEntangledB; rfl

theorem embeddedPureVec_inl {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) (i j : Fin r) :
    (embeddedPureVec G q).ofLp (Sum.inl i, j) =
      (Real.sqrt q : ℂ) * (normalizedVec G).ofLp (i, j) := by
  unfold embeddedPureVec; rfl

theorem embeddedPureVec_inr {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (q : ℝ) (i j : Fin r) :
    (embeddedPureVec G q).ofLp (Sum.inr i, j) =
      (Real.sqrt (1 - q) : ℂ) * (maxEntangledB r).ofLp (i, j) := by
  unfold embeddedPureVec; rfl

theorem norm_maxEntangledB {r : ℕ} (hr : 0 < r) : ‖maxEntangledB r‖ = 1 := by
  have hsq : ‖maxEntangledB r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [maxEntangledB_apply, Fintype.sum_prod_type]
    have hinner (i : Fin r) :
        ∑ j : Fin r, ‖if i = j then ((Real.sqrt (r : ℝ) : ℂ)⁻¹) else 0‖ ^ 2 = (r : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hr))
  nlinarith [norm_nonneg (maxEntangledB r)]

private lemma fromBlocks_zero_eq_mul {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    let B : Matrix (n ⊕ m) n ℂ :=
      Matrix.of fun x j ↦ Sum.casesOn x (fun i ↦ (1 : Matrix n n ℂ) i j) (fun _ ↦ 0)
    Matrix.fromBlocks A (0 : Matrix n m ℂ) 0 0 = B * A * Bᴴ := by
  intro B
  ext x y
  cases x <;> cases y <;>
    simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

private lemma posSemidef_fromBlocks_zero {n m : Type*} [Finite n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix n m ℂ) 0 0).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  rw [fromBlocks_zero_eq_mul A]
  exact hA.mul_mul_conjTranspose_same _

private lemma trace_fromBlocks_eq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix m n ℂ) (D : Matrix m m ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private lemma cfc_sqrt_submatrix_equiv {r : ℕ}
    (e : Fin (2 * r) ≃ Fin r ⊕ Fin r) (A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)
    (hA : A.PosSemidef) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e := by
  have hsub_mul (X Y : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) :
      X.submatrix e e * Y.submatrix e e = (X * Y).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun x ↦ X (e i) x * Y x (e j))
  have hS : ((CFC.sqrt A).submatrix e e).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).submatrix e
  have hsq : (CFC.sqrt A).submatrix e e * (CFC.sqrt A).submatrix e e = A.submatrix e e := by
    rw [hsub_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact (CFC.sqrt_eq_iff _ _ (hA.submatrix e).nonneg hS.nonneg).mpr hsq

theorem norm_embeddedPureVec {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : G ≠ 0) :
    ‖embeddedPureVec G q‖ = 1 := by
  have hsq : ‖embeddedPureVec G q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hL :
        ∑ i : Fin r, ∑ j : Fin r, ‖(embeddedPureVec G q).ofLp (Sum.inl i, j)‖ ^ 2 = q := by
      simp only [embeddedPureVec_inl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq0, ← Finset.mul_sum]
      have hn : ∑ i : Fin r, ∑ j : Fin r, ‖(normalizedVec G).ofLp (i, j)‖ ^ 2 = 1 := by
        rw [show (∑ i : Fin r, ∑ j : Fin r, ‖(normalizedVec G).ofLp (i, j)‖ ^ 2) =
              ∑ p : Fin r × Fin r, ‖(normalizedVec G).ofLp p‖ ^ 2 from
              (Fintype.sum_prod_type fun p : Fin r × Fin r ↦ ‖(normalizedVec G).ofLp p‖ ^ 2).symm,
          ← EuclideanSpace.norm_sq_eq, norm_normalizedVec hG, one_pow]
      rw [hn, mul_one]
    have hR :
        ∑ i : Fin r, ∑ j : Fin r, ‖(embeddedPureVec G q).ofLp (Sum.inr i, j)‖ ^ 2 = 1 - q := by
      simp only [embeddedPureVec_inr, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith : 0 ≤ 1 - q),
        ← Finset.mul_sum]
      have hn : ∑ i : Fin r, ∑ j : Fin r, ‖(maxEntangledB r).ofLp (i, j)‖ ^ 2 = 1 := by
        rw [show (∑ i : Fin r, ∑ j : Fin r, ‖(maxEntangledB r).ofLp (i, j)‖ ^ 2) =
              ∑ p : Fin r × Fin r, ‖(maxEntangledB r).ofLp p‖ ^ 2 from
              (Fintype.sum_prod_type fun p : Fin r × Fin r ↦ ‖(maxEntangledB r).ofLp p‖ ^ 2).symm,
          ← EuclideanSpace.norm_sq_eq, norm_maxEntangledB hr, one_pow]
      rw [hn, mul_one]
    linarith
  nlinarith [norm_nonneg (embeddedPureVec G q)]

theorem isDensityMatrix_embeddedState {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : G ≠ 0) :
    IsDensityMatrix (embeddedState G q) := by
  unfold embeddedState
  exact (isDensityMatrix_pureState (norm_embeddedPureVec hr hq0 hq1 hG)).partialTraceRight

theorem isDensityMatrix_refState {r : ℕ} (hr : 0 < r) : IsDensityMatrix (refState r) := by
  have hpsd : (refState r).PosSemidef := by
    have h1 : (((r : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef := by
      have hnn : (0 : ℂ) ≤ ((r : ℂ)⁻¹) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg r))
      exact (Matrix.PosSemidef.one (n := Fin r) (R := ℂ)).smul hnn
    simpa [refState] using posSemidef_fromBlocks_zero (m := Fin r) h1
  have htr : (refState r).trace = 1 := by
    rw [refState, trace_fromBlocks_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_zero, add_zero, smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hr) : (r : ℂ) ≠ 0)
  exact ⟨hpsd, htr⟩

theorem rank_refState_eq {r : ℕ} (hr : 0 < r) : (refState r).rank = r := by
  let A : Matrix (Fin r) (Fin r) ℂ := ((r : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ)
  let B : Matrix (Fin r ⊕ Fin r) (Fin r) ℂ :=
    Matrix.of fun x j ↦ Sum.casesOn x (fun i ↦ (1 : Matrix (Fin r) (Fin r) ℂ) i j) (fun _ ↦ 0)
  have href : refState r = B * A * Bᴴ := fromBlocks_zero_eq_mul A
  have hBB : Bᴴ * B = 1 := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Matrix.of_apply, Matrix.one_apply, star_zero, Finset.sum_const_zero, add_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hle : (refState r).rank ≤ r := by
    rw [href]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans
        (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width B))
  have hge : r ≤ (refState r).rank := by
    have hrne : ((r : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hr))
    have hA : A.rank = r := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hrne),
        Matrix.rank_one, Fintype.card_fin]
    have hmul : Bᴴ * refState r * B = A := by
      rw [href, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBB, Matrix.one_mul,
        Matrix.mul_assoc, hBB, Matrix.mul_one]
    calc
      r = A.rank := hA.symm
      _ = (Bᴴ * refState r * B).rank := congrArg Matrix.rank hmul.symm
      _ ≤ (Bᴴ * refState r).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (refState r).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- **Block form of the embedded mixed state (`eq:omega-block`)**. -/
theorem embeddedState_block_formula {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : G ≠ 0) :
    embeddedState G q =
      Matrix.fromBlocks
        (((q / ‖matrixVec G‖ ^ 2 : ℝ) : ℂ) • (G * Gᴴ))
        (((Real.sqrt (q * (1 - q)) / (Real.sqrt (r : ℝ) * ‖matrixVec G‖) : ℝ) : ℂ) • G)
        (((Real.sqrt (q * (1 - q)) / (Real.sqrt (r : ℝ) * ‖matrixVec G‖) : ℝ) : ℂ) • Gᴴ)
        ((((1 - q) / (r : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
  have hnorm_pos : 0 < ‖matrixVec G‖ := norm_pos_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG)
  have hnorm_ne : (‖matrixVec G‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
  have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hsqrt_q1q : Real.sqrt q * Real.sqrt (1 - q) = Real.sqrt (q * (1 - q)) :=
    (Real.sqrt_mul hq0 (1 - q)).symm
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [embeddedState, partialTraceRight_apply, pureState_apply, embeddedPureVec_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, normalizedVec_apply, Complex.ofReal_inv]
      have hterm (e : Fin r) :
          (Real.sqrt q : ℂ) * ((‖matrixVec G‖ : ℂ)⁻¹ * G i e) *
            star ((Real.sqrt q : ℂ) * ((‖matrixVec G‖ : ℂ)⁻¹ * G j e)) =
          ((q / ‖matrixVec G‖ ^ 2 : ℝ) : ℂ) * (G i e * star (G j e)) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div,
          Complex.ofReal_pow, map_inv₀]
        have hq : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
        calc
          (Real.sqrt q : ℂ) * ((‖matrixVec G‖ : ℂ)⁻¹ * G i e) *
              (starRingEnd ℂ (G j e) * (‖matrixVec G‖ : ℂ)⁻¹ * (Real.sqrt q : ℂ))
            = ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) *
                ((‖matrixVec G‖ : ℂ)⁻¹ * (‖matrixVec G‖ : ℂ)⁻¹) *
                (G i e * starRingEnd ℂ (G j e)) := by ring
          _ = (q : ℂ) / (‖matrixVec G‖ : ℂ) ^ 2 * (G i e * starRingEnd ℂ (G j e)) := by
              rw [hq]; field_simp [hnorm_ne]
      simp_rw [hterm, ← Finset.mul_sum]
    | inr j =>
      simp only [embeddedState, partialTraceRight_apply, pureState_apply, embeddedPureVec_inl,
        embeddedPureVec_inr, maxEntangledB_apply, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        smul_eq_mul, normalizedVec_apply, Complex.ofReal_inv]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal, map_inv₀,
          Complex.ofReal_div, Complex.ofReal_mul]
        rw [← hsqrt_q1q, Complex.ofReal_mul]
        ring
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h
  | inr i =>
    cases y with
    | inl j =>
      simp only [embeddedState, partialTraceRight_apply, pureState_apply, embeddedPureVec_inl,
        embeddedPureVec_inr, maxEntangledB_apply, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        smul_eq_mul, Matrix.conjTranspose_apply, normalizedVec_apply, Complex.ofReal_inv]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal, map_inv₀,
          Complex.ofReal_div, Complex.ofReal_mul]
        rw [← hsqrt_q1q, Complex.ofReal_mul]
        ring
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h
    | inr j =>
      simp only [embeddedState, partialTraceRight_apply, pureState_apply, embeddedPureVec_inr,
        maxEntangledB_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal, map_inv₀,
            Complex.ofReal_div, Complex.ofReal_natCast]
          have h1q : (Real.sqrt (1 - q) : ℂ) * (Real.sqrt (1 - q) : ℂ) = ((1 - q : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
          have hr' : (Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) = (r : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r),
              Complex.ofReal_natCast]
          calc
            (Real.sqrt (1 - q) : ℂ) * (Real.sqrt (r : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (r : ℝ) : ℂ)⁻¹ * (Real.sqrt (1 - q) : ℂ))
              = ((Real.sqrt (1 - q) : ℂ) * (Real.sqrt (1 - q) : ℂ)) *
                  ((Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ))⁻¹ := by
                rw [mul_inv]; ring
            _ = ((1 - q : ℝ) : ℂ) / (r : ℂ) * 1 := by rw [h1q, hr', div_eq_mul_inv, mul_one]
        · simp [hij, Ne.symm hij]
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact fidelity scaling under the direct-sum embedding (`eq:fidelity-embedding`)**:
`F(ω_{G,q}, σ) = √q * T(G)`. -/
theorem rootFidelity_embeddedState {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : G ≠ 0) :
    rootFidelity (embeddedState G q) (refState r) = Real.sqrt q * normalizedNuclear G := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnorm_pos : 0 < ‖matrixVec G‖ := norm_pos_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG)
  have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  have hsqrt_ref :
      CFC.sqrt (refState r) =
        Matrix.fromBlocks (((Real.sqrt (r : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ)) 0 0 0 := by
    let S : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
      Matrix.fromBlocks (((Real.sqrt (r : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ)) 0 0 0
    have hS_psd : S.PosSemidef := by
      have h1 : (((Real.sqrt (r : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef := by
        have hnn : (0 : ℂ) ≤ (Real.sqrt (r : ℝ) : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv]
          exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg (r : ℝ)))
        exact (Matrix.PosSemidef.one (n := Fin r) (R := ℂ)).smul hnn
      exact posSemidef_fromBlocks_zero h1
    have hS_sq : S * S = refState r := by
      simp only [S, refState, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_zero]
      refine congrArg (fun x : ℂ ↦
        Matrix.fromBlocks (x • (1 : Matrix (Fin r) (Fin r) ℂ)) 0 0 0) ?_
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r),
        Complex.ofReal_natCast]
    exact (CFC.sqrt_eq_iff (refState r) S
      (isDensityMatrix_refState hr).1.nonneg hS_psd.nonneg).mpr hS_sq
  let c : ℝ := Real.sqrt q / (Real.sqrt (r : ℝ) * ‖matrixVec G‖)
  have hc_nn : 0 ≤ c := by positivity
  have hmid :
      CFC.sqrt (refState r) * embeddedState G q * CFC.sqrt (refState r) =
        Matrix.fromBlocks (((c ^ 2 : ℝ) : ℂ) • (G * Gᴴ)) 0 0 0 := by
    rw [hsqrt_ref, embeddedState_block_formula hr hq0 hq1 hG]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_zero]
    refine congrArg (fun x : ℂ ↦ Matrix.fromBlocks (x • (G * Gᴴ)) 0 0 0) ?_
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt (Nat.cast_nonneg r)]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hsr : (Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
    calc
      (Real.sqrt (r : ℝ) : ℂ)⁻¹ * (((q : ℂ) / (‖matrixVec G‖ : ℂ) ^ 2) *
          (Real.sqrt (r : ℝ) : ℂ)⁻¹)
        = ((Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ))⁻¹ *
            ((q : ℂ) / (‖matrixVec G‖ : ℂ) ^ 2) := by rw [mul_inv]; ring
      _ = (q : ℂ) / ((r : ℂ) * (‖matrixVec G‖ : ℂ) ^ 2) := by rw [hsr]; ring
  have hsqrt_mid :
      CFC.sqrt (CFC.sqrt (refState r) * embeddedState G q * CFC.sqrt (refState r)) =
        Matrix.fromBlocks ((c : ℂ) • CFC.sqrt (G * Gᴴ)) 0 0 0 := by
    rw [hmid]
    let T : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
      Matrix.fromBlocks ((c : ℂ) • CFC.sqrt (G * Gᴴ)) 0 0 0
    have hGG : (G * Gᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose G
    have hGG_nn : (0 : Matrix (Fin r) (Fin r) ℂ) ≤ G * Gᴴ := hGG.nonneg
    have hT_psd : T.PosSemidef := by
      have h1 : ((c : ℂ) • CFC.sqrt (G * Gᴴ)).PosSemidef :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G * Gᴴ))).smul
          (Complex.zero_le_real.mpr hc_nn)
      exact posSemidef_fromBlocks_zero h1
    have hM_psd :
        (Matrix.fromBlocks (((c ^ 2 : ℝ) : ℂ) • (G * Gᴴ))
          (0 : Matrix (Fin r) (Fin r) ℂ) 0 0).PosSemidef :=
      posSemidef_fromBlocks_zero (m := Fin r) (hGG.smul (Complex.zero_le_real.mpr (sq_nonneg c)))
    have hT_sq : T * T = Matrix.fromBlocks (((c ^ 2 : ℝ) : ℂ) • (G * Gᴴ)) 0 0 0 := by
      simp only [T, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, CFC.sqrt_mul_sqrt_self _ hGG_nn]
      refine congrArg (fun x : ℂ ↦ Matrix.fromBlocks (x • (G * Gᴴ)) 0 0 0) ?_
      rw [Complex.ofReal_pow, sq]
    exact (CFC.sqrt_eq_iff _ T hM_psd.nonneg hT_psd.nonneg).mpr hT_sq
  rw [rootFidelity_eq_re_trace_cfc_sqrt (isDensityMatrix_embeddedState hr hq0 hq1 hG).1,
    hsqrt_mid, trace_fromBlocks_eq, Matrix.trace_zero, add_zero, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr_norm : (CFC.sqrt (G * Gᴴ)).trace.re = G.traceNorm := by
    have h1 := traceNorm_eq_sum_sqrt_eigenvalues_mul_conjTranspose G
    have h2 :=
      re_trace_cfc_sqrt_eq_sum_sqrt_eigenvalues (Matrix.posSemidef_self_mul_conjTranspose G)
    linarith
  rw [htr_norm, normalizedNuclear_eq]
  dsimp [c]
  ring

/-- **Noncommutativity of the embedded hard family with the fixed reference (`eq:noncommuting`)**:
for `0 < r`, `0 < q < 1`, and `G ≠ 0`, `ω_{G,q} * σ ≠ σ * ω_{G,q}`. -/
theorem embeddedState_not_commute_refState {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1) (hG : G ≠ 0) :
    embeddedState G q * refState r ≠ refState r * embeddedState G q := by
  intro hcomm
  have hne : ∃ i j : Fin r, G i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hG (Matrix.ext fun i j ↦ hall i j)
  rcases hne with ⟨i, j, hij⟩
  have hentry := congrFun (congrFun hcomm (Sum.inl i)) (Sum.inr j)
  rw [embeddedState_block_formula hr hq0.le hq1.le hG] at hentry
  unfold refState at hentry
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_zero, Matrix.smul_apply, smul_eq_mul] at hentry
  have hrne : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hr))
  have hnorm_pos : 0 < ‖matrixVec G‖ := norm_pos_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG)
  have hcoeff_pos :
      0 < Real.sqrt (q * (1 - q)) / (Real.sqrt (r : ℝ) * ‖matrixVec G‖) := by
    have h1q : 0 < 1 - q := by linarith
    have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    positivity
  have hcoeff_ne :
      ((Real.sqrt (q * (1 - q)) / (Real.sqrt (r : ℝ) * ‖matrixVec G‖) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hcoeff_pos)
  have hprod_ne :
      ((Real.sqrt (q * (1 - q)) / (Real.sqrt (r : ℝ) * ‖matrixVec G‖) : ℝ) : ℂ) *
        ((r : ℂ)⁻¹ * G i j) ≠ 0 :=
    mul_ne_zero hcoeff_ne (mul_ne_zero hrne hij)
  exact hprod_ne hentry.symm

theorem isDensityMatrix_refStateFin {r : ℕ} (hr : 0 < r) : IsDensityMatrix (refStateFin r) := by
  have hdm := isDensityMatrix_refState hr
  refine ⟨hdm.1.submatrix _, ?_⟩
  simpa [refStateFin, Matrix.trace, Matrix.diag] using
    (Equiv.sum_comp (finTwoMulEquivSum r) (fun x ↦ refState r x x)).trans hdm.2

theorem isDensityMatrix_embeddedStateFin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : G ≠ 0) :
    IsDensityMatrix (embeddedStateFin G q) := by
  have hdm := isDensityMatrix_embeddedState hr hq0 hq1 hG
  refine ⟨hdm.1.submatrix _, ?_⟩
  simpa [embeddedStateFin, Matrix.trace, Matrix.diag] using
    (Equiv.sum_comp (finTwoMulEquivSum r) (fun x ↦ embeddedState G q x x)).trans hdm.2

theorem rank_refStateFin_eq {r : ℕ} (hr : 0 < r) : (refStateFin r).rank = r := by
  unfold refStateFin
  have heq : (refState r).submatrix (finTwoMulEquivSum r) (finTwoMulEquivSum r) =
      (Matrix.reindex (finTwoMulEquivSum r).symm (finTwoMulEquivSum r).symm) (refState r) := rfl
  rw [heq, Matrix.rank_reindex, rank_refState_eq hr]

theorem rootFidelity_embeddedStateFin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : G ≠ 0) :
    rootFidelity (embeddedStateFin G q) (refStateFin r) = Real.sqrt q * normalizedNuclear G := by
  rw [← rootFidelity_embeddedState hr hq0 hq1 hG]
  -- Reindexing by `e = finTwoMulEquivSum r` is a unitary similarity preserving `CFC.sqrt` and
  -- `trace`.
  let e := finTwoMulEquivSum r
  have hsub_mul (A B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) :
      A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun x ↦ A (e i) x * B x (e j))
  rw [rootFidelity_eq_re_trace_cfc_sqrt (isDensityMatrix_embeddedStateFin hr hq0 hq1 hG).1,
    rootFidelity_eq_re_trace_cfc_sqrt (isDensityMatrix_embeddedState hr hq0 hq1 hG).1]
  unfold embeddedStateFin refStateFin
  rw [cfc_sqrt_submatrix_equiv e _ (isDensityMatrix_refState hr).1, hsub_mul, hsub_mul]
  have hmid_psd :
      (CFC.sqrt (refState r) * embeddedState G q * CFC.sqrt (refState r)).PosSemidef := by
    have hS : (CFC.sqrt (refState r)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (refState r))).isHermitian
    have h := (isDensityMatrix_embeddedState hr hq0 hq1 hG).1.mul_mul_conjTranspose_same
      (CFC.sqrt (refState r))
    simpa [hS.eq, Matrix.mul_assoc] using h
  rw [cfc_sqrt_submatrix_equiv e _ hmid_psd]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e
    (fun x ↦ (CFC.sqrt (CFC.sqrt (refState r) * embeddedState G q * CFC.sqrt (refState r))) x x)

theorem embeddedStateFin_not_commute_refStateFin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} {q : ℝ}
    (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1) (hG : G ≠ 0) :
    embeddedStateFin G q * refStateFin r ≠ refStateFin r * embeddedStateFin G q := by
  intro hcomm
  apply embeddedState_not_commute_refState hr hq0 hq1 hG
  let e := finTwoMulEquivSum r
  have hsub_mul (A B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) :
      A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun x ↦ A (e i) x * B x (e j))
  unfold embeddedStateFin refStateFin at hcomm
  rw [hsub_mul, hsub_mul] at hcomm
  ext x y
  have := congrFun (congrFun hcomm (e.symm x)) (e.symm y)
  simpa [Matrix.submatrix_apply] using this

end DirectSumEmbedding

end Papers.arxiv_2608_01770
