module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Papers.arxiv_2601_22344.RPCholesky

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Symmetric Rank-2 Randomly Pivoted LU (SRPLU) and PSD Comparison (Proposition 1)

This module formalizes Section 3.2 and Appendix A.2 of Gilles and Wilber, *Low-Rank Approximation
by Randomly Pivoted LU* (`arXiv:2601.22344v1`), proved unconditionally under standard Lean axioms:
1. **Symmetric rank-2 SRPLU update** (`srpluBlock`, `srpluLeftFactor`, `srpluUpdate`, `srpluStep`,
   `srpluResidualSeq`, `srpluApproxSeq`) and its identification with `Matrix.nystromApprox`.
2. **PSD preservation** (`posSemidef_srpluUpdate`, `posSemidef_srpluStep`, `srpluStep_le_self`,
   `posSemidef_srpluResidualSeq`) via `Matrix.PosSemidef.schur_complement₂₂`.
3. **Discrete `PMF` Markov model** (`srpluStateStepPMF`, `srpluStatePMF`, `srpluStepPMF`,
   `srpluResidualPMF`, `srpluApproxPMF`), finite supports, and one-step trace expectations.
4. **Rank-1 vs rank-2 update comparison** (`rankOneUpdate_le_srpluUpdate`,
   `re_trace_rankOneUpdate_le_srpluUpdate`).
5. **Proposition 1** (`prop_srplu_vs_rpcholesky_matrix`, `prop_srplu_vs_rpcholesky`,
   `integral_srpluApproxPMF_trace_sub_one_le`) and a concrete `Fin 2` witness
   (`srplu_vs_rpcholesky_witness_fin_two`).

## Source correspondence

- Section 3.2, `\label{eq:SRPLU}` (`paper.tex`, lines 396–422,
  `arXiv:2601.22344v1`): `srpluBlock`, `srpluLeftFactor`, `srpluUpdate`, `srpluStep`,
  `srpluResidualSeq`, `srpluApproxSeq`, `posSemidef_srpluStep`, `posSemidef_srpluResidualSeq`.
- `\label{prop:SRPLU_vs_RPCholesky}` / `\label{eq:off-diag-2-diag-1}` (lines 427–434) and
  Appendix A.2 (`\label{sec:SRPLU_vs_RPCholesky_proof}`, lines 1231–1268):
  `integral_srpluStepPMF_trace_diff`, `rankOneUpdate_le_srpluUpdate`,
  `prop_srplu_vs_rpcholesky_matrix`, `prop_srplu_vs_rpcholesky`.

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_22344

/-! ### 1. Symmetric rank-2 SRPLU update -/

section SRPLUUpdate

variable {n : Type*}

/-- The `2 × 2` principal submatrix `B_{ij}` of `C` at row/column indices `![i, j]`. -/
def srpluBlock (C : Matrix n n ℂ) (i j : n) : Matrix (Fin 2) (Fin 2) ℂ :=
  C.submatrix ![i, j] ![i, j]

/-- Definitional formula for `srpluBlock`. -/
theorem srpluBlock_def (C : Matrix n n ℂ) (i j : n) :
    srpluBlock C i j = C.submatrix ![i, j] ![i, j] := by rfl

@[simp] theorem srpluBlock_apply (C : Matrix n n ℂ) (i j : n) (a b : Fin 2) :
    srpluBlock C i j a b = C (![i, j] a) (![i, j] b) := by rfl

@[simp] theorem srpluBlock_zero (i j : n) : srpluBlock (0 : Matrix n n ℂ) i j = 0 := by
  ext a b; simp

/-- The `n × 2` two-column matrix `L_{ij} = [C_{:, i}, C_{:, j}]`. -/
def srpluLeftFactor (C : Matrix n n ℂ) (i j : n) : Matrix n (Fin 2) ℂ :=
  C.submatrix id ![i, j]

/-- Definitional formula for `srpluLeftFactor`. -/
theorem srpluLeftFactor_def (C : Matrix n n ℂ) (i j : n) :
    srpluLeftFactor C i j = C.submatrix id ![i, j] := by rfl

@[simp] theorem srpluLeftFactor_apply (C : Matrix n n ℂ) (i j r : n) (b : Fin 2) :
    srpluLeftFactor C i j r b = C r (![i, j] b) := by rfl

@[simp] theorem srpluLeftFactor_zero (i j : n) :
    srpluLeftFactor (0 : Matrix n n ℂ) i j = 0 := by ext r b; simp

/-- The symmetric rank-2 SRPLU update `K_{ij} = L_{ij} B_{ij}⁺ L_{ij}ᴴ` at pivot `(i, j)`. -/
def srpluUpdate (C : Matrix n n ℂ) (i j : n) : Matrix n n ℂ :=
  srpluLeftFactor C i j * (srpluBlock C i j).pinv * (srpluLeftFactor C i j)ᴴ

/-- Definitional formula for `srpluUpdate`. -/
theorem srpluUpdate_def (C : Matrix n n ℂ) (i j : n) :
    srpluUpdate C i j =
      srpluLeftFactor C i j * (srpluBlock C i j).pinv * (srpluLeftFactor C i j)ᴴ := by rfl

@[simp] theorem srpluUpdate_zero (i j : n) : srpluUpdate (0 : Matrix n n ℂ) i j = 0 := by
  simp [srpluUpdate_def]

/-- `srpluUpdate C i j` coincides with the Nyström approximation `C.nystromApprox ![i, j]`. -/
theorem srpluUpdate_eq_nystromApprox (C : Matrix n n ℂ) (i j : n) :
    srpluUpdate C i j = C.nystromApprox ![i, j] := by rfl

/-- When `C` is Hermitian, `srpluUpdate C i j` is Hermitian. -/
theorem srpluUpdate_isHermitian {C : Matrix n n ℂ} (hC : C.IsHermitian) (i j : n) :
    (srpluUpdate C i j).IsHermitian := by
  rw [srpluUpdate_eq_nystromApprox]
  exact Matrix.nystromApprox_isHermitian hC ![i, j]

/-- The symmetric SRPLU update `srpluUpdate C i j` has matrix rank at most `2`. -/
theorem rank_srpluUpdate_le_two [Fintype n] (C : Matrix n n ℂ) (i j : n) :
    (srpluUpdate C i j).rank ≤ 2 := by
  rw [srpluUpdate_def]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 2))

/-- One step of symmetric rank-2 SRPLU residual update:
`srpluStep C i j = C - srpluUpdate C i j`. -/
def srpluStep (C : Matrix n n ℂ) (i j : n) : Matrix n n ℂ := C - srpluUpdate C i j

/-- Definitional formula for `srpluStep`. -/
theorem srpluStep_def (C : Matrix n n ℂ) (i j : n) :
    srpluStep C i j = C - srpluUpdate C i j := by rfl

@[simp] theorem srpluStep_zero (i j : n) : srpluStep (0 : Matrix n n ℂ) i j = 0 := by
  simp [srpluStep_def]

/-- Multi-step deterministic SRPLU residual matrix along a list of pivot pairs. -/
def srpluResidualSeq (C : Matrix n n ℂ) : List (n × n) → Matrix n n ℂ
  | [] => C
  | p :: ps => srpluResidualSeq (srpluStep C p.1 p.2) ps

/-- Definitional recursion formula for `srpluResidualSeq`. -/
theorem srpluResidualSeq_def (C : Matrix n n ℂ) (ps : List (n × n)) :
    srpluResidualSeq C ps = match ps with
      | [] => C
      | p :: ps' => srpluResidualSeq (srpluStep C p.1 p.2) ps' := by
  cases ps <;> rfl

@[simp] theorem srpluResidualSeq_nil (C : Matrix n n ℂ) : srpluResidualSeq C [] = C := by rfl

@[simp] theorem srpluResidualSeq_cons (C : Matrix n n ℂ) (p : n × n) (ps : List (n × n)) :
    srpluResidualSeq C (p :: ps) = srpluResidualSeq (srpluStep C p.1 p.2) ps := by rfl

/-- Concatenating pivot lists composes `srpluResidualSeq`. -/
theorem srpluResidualSeq_append (C : Matrix n n ℂ) (ps qs : List (n × n)) :
    srpluResidualSeq C (ps ++ qs) = srpluResidualSeq (srpluResidualSeq C ps) qs := by
  induction ps generalizing C with
  | nil => rfl
  | cons p ps ih => simpa using ih (srpluStep C p.1 p.2)

/-- Multi-step deterministic SRPLU low-rank approximant along a list of pivot pairs. -/
def srpluApproxSeq (C : Matrix n n ℂ) : List (n × n) → Matrix n n ℂ
  | [] => 0
  | p :: ps => srpluUpdate C p.1 p.2 + srpluApproxSeq (srpluStep C p.1 p.2) ps

/-- Definitional recursion formula for `srpluApproxSeq`. -/
theorem srpluApproxSeq_def (C : Matrix n n ℂ) (ps : List (n × n)) :
    srpluApproxSeq C ps = match ps with
      | [] => 0
      | p :: ps' => srpluUpdate C p.1 p.2 + srpluApproxSeq (srpluStep C p.1 p.2) ps' := by
  cases ps <;> rfl

@[simp] theorem srpluApproxSeq_nil (C : Matrix n n ℂ) : srpluApproxSeq C [] = 0 := by rfl

@[simp] theorem srpluApproxSeq_cons (C : Matrix n n ℂ) (p : n × n) (ps : List (n × n)) :
    srpluApproxSeq C (p :: ps) =
      srpluUpdate C p.1 p.2 + srpluApproxSeq (srpluStep C p.1 p.2) ps := by rfl

/-- Concatenating pivot lists decomposes `srpluApproxSeq` additively via `srpluResidualSeq`. -/
theorem srpluApproxSeq_append (C : Matrix n n ℂ) (ps qs : List (n × n)) :
    srpluApproxSeq C (ps ++ qs) =
      srpluApproxSeq C ps + srpluApproxSeq (srpluResidualSeq C ps) qs := by
  induction ps generalizing C with
  | nil => simp
  | cons p ps ih =>
    simp only [List.cons_append, srpluApproxSeq_cons, srpluResidualSeq_cons, ih, add_assoc]

/-- The SRPLU approximant and residual sequences sum to `C` at every step. -/
theorem srpluApproxSeq_add_srpluResidualSeq (C : Matrix n n ℂ) (ps : List (n × n)) :
    srpluApproxSeq C ps + srpluResidualSeq C ps = C := by
  induction ps generalizing C with
  | nil => simp
  | cons p ps ih =>
    rw [srpluApproxSeq_cons, srpluResidualSeq_cons, add_assoc, ih (srpluStep C p.1 p.2)]
    simp [srpluStep_def]

/-- The SRPLU approximant along `ps` has matrix rank at most `2 * ps.length`. -/
theorem rank_srpluApproxSeq_le [Fintype n] (C : Matrix n n ℂ) (ps : List (n × n)) :
    (srpluApproxSeq C ps).rank ≤ 2 * ps.length := by
  induction ps generalizing C with
  | nil => simp
  | cons p ps ih =>
    rw [srpluApproxSeq_cons, List.length_cons, Nat.mul_succ]
    exact (Matrix.rank_add_le _ _).trans
      ((Nat.add_le_add (rank_srpluUpdate_le_two C p.1 p.2) (ih _)).trans_eq (Nat.add_comm 2 _))

end SRPLUUpdate

/-! ### 2. PSD preservation for SRPLU -/

section SRPLUPosSemidef

variable {n : Type*}

/-- The symmetric rank-2 update `srpluUpdate C i j` of a PSD matrix `C` is positive
semidefinite. -/
theorem posSemidef_srpluUpdate [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef) (i j : n) :
    (srpluUpdate C i j).PosSemidef := by
  have hB : (srpluBlock C i j).PosSemidef := hC.submatrix ![i, j]
  have hP_herm : (srpluBlock C i j).pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hB.isHermitian.eq]
  have hP_psd : (srpluBlock C i j).pinv.PosSemidef := by
    have heq : (srpluBlock C i j).pinv =
        (srpluBlock C i j).pinv * srpluBlock C i j * ((srpluBlock C i j).pinv)ᴴ := by
      rw [hP_herm.eq, Matrix.pinv_mul_self_mul_pinv]
    rw [heq]
    exact hB.mul_mul_conjTranspose_same (srpluBlock C i j).pinv
  rw [srpluUpdate_def]
  exact hP_psd.mul_mul_conjTranspose_same (srpluLeftFactor C i j)

/-- One step of symmetric rank-2 SRPLU preserves positive semidefiniteness
(`\tilde{C}^{(k+1)} \succeq 0`), via the generalized Schur complement theorem. -/
theorem posSemidef_srpluStep {C : Matrix n n ℂ} (hC : C.PosSemidef) (i j : n) :
    (srpluStep C i j).PosSemidef := by
  have hblock : Matrix.fromBlocks C (srpluLeftFactor C i j) (srpluLeftFactor C i j)ᴴ
      (srpluBlock C i j) = C.submatrix (Sum.elim id ![i, j]) (Sum.elim id ![i, j]) := by
    ext (r | a) (c | b)
    · rfl
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, srpluLeftFactor_apply,
        Matrix.submatrix_apply, Sum.elim_inr, Sum.elim_inl, id_eq]
      exact hC.isHermitian.apply (![i, j] a) c
    · rfl
  have hblk_psd : (Matrix.fromBlocks C (srpluLeftFactor C i j) (srpluLeftFactor C i j)ᴴ
      (srpluBlock C i j)).PosSemidef := hblock ▸ hC.submatrix (Sum.elim id ![i, j])
  have hB : (srpluBlock C i j).PosSemidef := hC.submatrix ![i, j]
  have hP_herm : (srpluBlock C i j).pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hB.isHermitian.eq]
  rw [srpluStep_def, srpluUpdate_def]
  exact hblk_psd.schur_complement₂₂ hP_herm (Matrix.pinv_mul_self_mul_pinv (srpluBlock C i j))

/-- For a PSD matrix `C`, `srpluStep C i j ≤ C` in the Loewner order. -/
theorem srpluStep_le_self [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef) (i j : n) :
    srpluStep C i j ≤ C := by
  rw [Matrix.le_iff, srpluStep_def, sub_sub_cancel]
  exact posSemidef_srpluUpdate hC i j

/-- Multi-step deterministic SRPLU preserves positive semidefiniteness for every pivot list. -/
theorem posSemidef_srpluResidualSeq {C : Matrix n n ℂ} (hC : C.PosSemidef)
    (ps : List (n × n)) : (srpluResidualSeq C ps).PosSemidef := by
  induction ps generalizing C with
  | nil => simpa using hC
  | cons p ps ih => exact ih (posSemidef_srpluStep hC p.1 p.2)

end SRPLUPosSemidef

/-! ### 3. Discrete `PMF` Markov model for SRPLU -/

section SrpluPMF

variable {n : Type*} [Fintype n]

private lemma frobNormSq_pos {C : Matrix n n ℂ} (hC : C ≠ 0) : 0 < frobNormSq C :=
  lt_of_le_of_ne (frobNormSq_nonneg C) (Ne.symm ((frobNormSq_eq_zero_iff C).not.mpr hC))

private lemma sum_normSq_div_frobNormSq {C : Matrix n n ℂ} (hC : C ≠ 0) :
    ∑ i : n, ∑ j : n, Complex.normSq (C i j) / frobNormSq C = 1 := by
  simp_rw [← Finset.sum_div]; rw [← frobNormSq_def, div_self (frobNormSq_pos hC).ne']

private lemma integral_pure_pmf {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : α) (f : α → E) :
    ∫ x, f x ∂(PMF.pure a).toMeasure = f a := by
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (PMF.pure a)
    (by rw [PMF.support_pure]; exact Set.finite_singleton _) f),
    tsum_eq_single a (fun b hb ↦ by simp [PMF.pure_apply_of_ne a b hb])]
  simp

private lemma integral_pmf_eq_sum_toFinset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (f : α → E) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ hp.toFinset, (p a).toReal • f a := by
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf p hp f),
    tsum_eq_sum (s := hp.toFinset) fun a ha ↦ by
      rw [p.apply_eq_zero_iff a |>.mpr (by simpa using ha), ENNReal.toReal_zero, zero_smul]]

private lemma integral_bind_pmf {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (hp : p.support.Finite) (q : α → PMF β)
    (hq : ∀ a ∈ p.support, (q a).support.Finite) (f : β → E) :
    ∫ b, f b ∂(p.bind q).toMeasure = ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  have hbind_fin : (p.bind q).support.Finite := by rw [PMF.support_bind]; exact hp.biUnion hq
  rw [integral_pmf_eq_sum_toFinset (p.bind q) hbind_fin f, integral_pmf_eq_sum_toFinset p hp _]
  let S : Finset β := hbind_fin.toFinset; let A : Finset α := hp.toFinset
  have hbind_toReal (b : β) : ((p.bind q) b).toReal = ∑ a ∈ A, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := A) fun a ha ↦ by
        rw [p.apply_eq_zero_iff a |>.mpr (by simpa [A] using ha), zero_mul],
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hbind_toReal, Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_supp : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (q a) (hq a ha_supp) f),
    tsum_eq_sum (s := S) fun b hb ↦ ?_]
  · dsimp only [S]; simp_rw [← smul_smul, ← Finset.smul_sum]
  · have hb' : b ∉ (p.bind q).support := by simpa [S] using hb
    rw [(q a).apply_eq_zero_iff b |>.mpr (fun hmem ↦ hb' ((PMF.mem_support_bind_iff p q b).mpr
      ⟨a, ha_supp, hmem⟩)), ENNReal.toReal_zero, zero_smul]

private lemma integral_map_pmf {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (hp : p.support.Finite) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∫ a, f (g a) ∂p.toMeasure := by
  change ∫ b, f b ∂(p.bind (fun a ↦ PMF.pure (g a))).toMeasure = _
  rw [integral_bind_pmf p hp _ fun a _ ↦ by
    rw [PMF.support_pure]; exact Set.finite_singleton _]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦
    integral_pure_pmf (g a) f)

/-- One-step state transition `(Ahat, R) ↦ (Ahat + srpluUpdate R i j, srpluStep R i j)` for
SRPLU, absorbing at `R = 0`. -/
def srpluStateStepPMF (s : Matrix n n ℂ × Matrix n n ℂ) :
    PMF (Matrix n n ℂ × Matrix n n ℂ) :=
  @dite _ (s.2 = 0) (Classical.propDecidable _)
    (fun _ ↦ PMF.pure s)
    (fun h ↦ (rpluPivotPMF s.2 h).map fun p ↦
      (s.1 + srpluUpdate s.2 p.1 p.2, srpluStep s.2 p.1 p.2))

/-- Definitional formula for `srpluStateStepPMF`. -/
theorem srpluStateStepPMF_def (s : Matrix n n ℂ × Matrix n n ℂ) :
    srpluStateStepPMF s =
      @dite _ (s.2 = 0) (Classical.propDecidable _)
        (fun _ ↦ PMF.pure s)
        (fun h ↦ (rpluPivotPMF s.2 h).map fun p ↦
          (s.1 + srpluUpdate s.2 p.1 p.2, srpluStep s.2 p.1 p.2)) := by rfl

@[simp]
theorem srpluStateStepPMF_of_snd_eq_zero {s : Matrix n n ℂ × Matrix n n ℂ} (hs : s.2 = 0) :
    srpluStateStepPMF s = PMF.pure s := by
  rw [srpluStateStepPMF_def]; split_ifs; rfl

/-- Expansion of `srpluStateStepPMF s` when the residual `s.2` is nonzero. -/
theorem srpluStateStepPMF_of_snd_ne_zero {s : Matrix n n ℂ × Matrix n n ℂ} (hs : s.2 ≠ 0) :
    srpluStateStepPMF s = (rpluPivotPMF s.2 hs).map
      fun p ↦ (s.1 + srpluUpdate s.2 p.1 p.2, srpluStep s.2 p.1 p.2) := by
  rw [srpluStateStepPMF_def]; split_ifs
  · rename_i h; exact absurd h hs
  · rfl

/-- Joint state distribution `(Ahat^{(k)}, \tilde{C}^{(k)})` after `k` steps of SRPLU from
`C`. -/
def srpluStatePMF (C : Matrix n n ℂ) : ℕ → PMF (Matrix n n ℂ × Matrix n n ℂ)
  | 0 => PMF.pure (0, C)
  | k + 1 => (srpluStatePMF C k).bind srpluStateStepPMF

/-- Definitional recursion formula for `srpluStatePMF`. -/
theorem srpluStatePMF_def (C : Matrix n n ℂ) (k : ℕ) :
    srpluStatePMF C k = match k with
      | 0 => PMF.pure (0, C)
      | k' + 1 => (srpluStatePMF C k').bind srpluStateStepPMF := by cases k <;> rfl

@[simp] theorem srpluStatePMF_zero (C : Matrix n n ℂ) :
    srpluStatePMF C 0 = PMF.pure (0, C) := by rfl

@[simp] theorem srpluStatePMF_succ (C : Matrix n n ℂ) (k : ℕ) :
    srpluStatePMF C (k + 1) = (srpluStatePMF C k).bind srpluStateStepPMF := by rfl

/-- One-step residual distribution of SRPLU applied to `C`, absorbing at `C = 0`. -/
def srpluStepPMF (C : Matrix n n ℂ) : PMF (Matrix n n ℂ) :=
  @dite _ (C = 0) (Classical.propDecidable _)
    (fun _ ↦ PMF.pure 0)
    (fun h ↦ (rpluPivotPMF C h).map fun p ↦ srpluStep C p.1 p.2)

/-- Definitional formula for `srpluStepPMF`. -/
theorem srpluStepPMF_def (C : Matrix n n ℂ) :
    srpluStepPMF C =
      @dite _ (C = 0) (Classical.propDecidable _)
        (fun _ ↦ PMF.pure 0)
        (fun h ↦ (rpluPivotPMF C h).map fun p ↦ srpluStep C p.1 p.2) := by rfl

@[simp] theorem srpluStepPMF_zero : srpluStepPMF (0 : Matrix n n ℂ) = PMF.pure 0 := by
  rw [srpluStepPMF_def]; split_ifs
  · rfl
  · rename_i h; exact absurd rfl h

/-- Explicit `PMF.map` formula for `srpluStepPMF C` when `C ≠ 0`. -/
theorem srpluStepPMF_of_ne_zero {C : Matrix n n ℂ} (hC : C ≠ 0) :
    srpluStepPMF C = (rpluPivotPMF C hC).map fun p ↦ srpluStep C p.1 p.2 := by
  rw [srpluStepPMF_def]; split_ifs
  · rename_i h; exact absurd h hC
  · rfl

@[simp] theorem srpluStateStepPMF_map_snd (s : Matrix n n ℂ × Matrix n n ℂ) :
    (srpluStateStepPMF s).map Prod.snd = srpluStepPMF s.2 := by
  by_cases hs : s.2 = 0
  · rw [srpluStateStepPMF_of_snd_eq_zero hs, PMF.pure_map, hs, srpluStepPMF_zero]
  · rw [srpluStateStepPMF_of_snd_ne_zero hs, PMF.map_comp, srpluStepPMF_of_ne_zero hs]; rfl

/-- Marginal distribution of the `k`-step residual matrix `\tilde{C}^{(k)}` of SRPLU. -/
def srpluResidualPMF (C : Matrix n n ℂ) (k : ℕ) : PMF (Matrix n n ℂ) :=
  (srpluStatePMF C k).map Prod.snd

/-- Definitional formula for `srpluResidualPMF`. -/
theorem srpluResidualPMF_def (C : Matrix n n ℂ) (k : ℕ) :
    srpluResidualPMF C k = (srpluStatePMF C k).map Prod.snd := by rfl

@[simp] theorem srpluResidualPMF_zero (C : Matrix n n ℂ) :
    srpluResidualPMF C 0 = PMF.pure C := by
  rw [srpluResidualPMF_def, srpluStatePMF_zero, PMF.pure_map]

/-- One-step residual marginal agrees with `srpluStepPMF`. -/
theorem srpluResidualPMF_one (C : Matrix n n ℂ) : srpluResidualPMF C 1 = srpluStepPMF C := by
  rw [srpluResidualPMF_def, srpluStatePMF_succ, srpluStatePMF_zero, PMF.pure_bind,
    srpluStateStepPMF_map_snd]

/-- Marginal distribution of the `k`-step rank-`2k` approximant `\hat{A}^{(k)}` of SRPLU. -/
def srpluApproxPMF (C : Matrix n n ℂ) (k : ℕ) : PMF (Matrix n n ℂ) :=
  (srpluStatePMF C k).map Prod.fst

/-- Definitional formula for `srpluApproxPMF`. -/
theorem srpluApproxPMF_def (C : Matrix n n ℂ) (k : ℕ) :
    srpluApproxPMF C k = (srpluStatePMF C k).map Prod.fst := by rfl

@[simp] theorem srpluApproxPMF_zero (C : Matrix n n ℂ) :
    srpluApproxPMF C 0 = PMF.pure 0 := by
  rw [srpluApproxPMF_def, srpluStatePMF_zero, PMF.pure_map]

/-- Every state `(Ahat, R)` in the support of `srpluStatePMF C k` satisfies `Ahat + R = C`,
`Ahat.rank ≤ 2 * k`, and `(C.PosSemidef → R.PosSemidef)`. -/
theorem mem_support_srpluStatePMF (C : Matrix n n ℂ) (k : ℕ) :
    ∀ s ∈ (srpluStatePMF C k).support,
      s.1 + s.2 = C ∧ s.1.rank ≤ 2 * k ∧ (C.PosSemidef → s.2.PosSemidef) := by
  induction k with
  | zero =>
    intro s hs; rw [srpluStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs; simp
  | succ k ih =>
    intro s hs; rw [srpluStatePMF_succ, PMF.mem_support_bind_iff] at hs
    obtain ⟨t, ht, hst⟩ := hs; obtain ⟨ht_add, ht_rank, ht_psd⟩ := ih t ht
    by_cases h0 : t.2 = 0
    · rw [srpluStateStepPMF_of_snd_eq_zero h0, PMF.support_pure, Set.mem_singleton_iff] at hst
      subst hst; exact ⟨ht_add, ht_rank.trans (Nat.mul_le_mul_left 2 (Nat.le_succ k)), ht_psd⟩
    · rw [srpluStateStepPMF_of_snd_ne_zero h0, PMF.mem_support_map_iff] at hst
      obtain ⟨p, _, rfl⟩ := hst; rw [Nat.mul_succ]
      exact ⟨by simp only [srpluStep_def, add_assoc, add_sub_cancel, ht_add],
        (Matrix.rank_add_le _ _).trans (Nat.add_le_add ht_rank (rank_srpluUpdate_le_two ..)),
        fun hC ↦ posSemidef_srpluStep (ht_psd hC) p.1 p.2⟩

/-- Every residual `R` in the support of `srpluResidualPMF C k` is positive semidefinite whenever
`C` is positive semidefinite. -/
theorem posSemidef_of_mem_support_srpluResidualPMF {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ)
    {R : Matrix n n ℂ} (hR : R ∈ (srpluResidualPMF C k).support) : R.PosSemidef := by
  rw [srpluResidualPMF_def, PMF.mem_support_map_iff] at hR
  obtain ⟨s, hs, rfl⟩ := hR; exact (mem_support_srpluStatePMF C k s hs).2.2 hC

/-- Every approximant `Ahat` in the support of `srpluApproxPMF C k` has rank at most `2 * k`. -/
theorem rank_le_of_mem_support_srpluApproxPMF (C : Matrix n n ℂ) (k : ℕ)
    {Ahat : Matrix n n ℂ} (hAhat : Ahat ∈ (srpluApproxPMF C k).support) : Ahat.rank ≤ 2 * k := by
  rw [srpluApproxPMF_def, PMF.mem_support_map_iff] at hAhat
  obtain ⟨s, hs, rfl⟩ := hAhat; exact (mem_support_srpluStatePMF C k s hs).2.1

/-- `srpluStepPMF C` has finite support. -/
theorem finite_support_srpluStepPMF (C : Matrix n n ℂ) : (srpluStepPMF C).support.Finite := by
  by_cases hC : C = 0
  · subst hC; simp
  · rw [srpluStepPMF_of_ne_zero hC, PMF.support_map]; exact (Set.toFinite _).image _

/-- `srpluStatePMF C k` has finite support. -/
theorem finite_support_srpluStatePMF (C : Matrix n n ℂ) (k : ℕ) :
    (srpluStatePMF C k).support.Finite := by
  induction k with
  | zero => rw [srpluStatePMF_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ k ih =>
    rw [srpluStatePMF_succ, PMF.support_bind]; refine ih.biUnion fun s _ ↦ ?_
    by_cases hs : s.2 = 0
    · rw [srpluStateStepPMF_of_snd_eq_zero hs, PMF.support_pure]; exact Set.finite_singleton _
    · rw [srpluStateStepPMF_of_snd_ne_zero hs, PMF.support_map]; exact (Set.toFinite _).image _

/-- `srpluResidualPMF C k` has finite support. -/
theorem finite_support_srpluResidualPMF (C : Matrix n n ℂ) (k : ℕ) :
    (srpluResidualPMF C k).support.Finite := by
  rw [srpluResidualPMF_def, PMF.support_map]; exact (finite_support_srpluStatePMF C k).image _

/-- `srpluApproxPMF C k` has finite support. -/
theorem finite_support_srpluApproxPMF (C : Matrix n n ℂ) (k : ℕ) :
    (srpluApproxPMF C k).support.Finite := by
  rw [srpluApproxPMF_def, PMF.support_map]; exact (finite_support_srpluStatePMF C k).image _

/-- Expectation under `srpluStepPMF 0` evaluates at `0`. -/
theorem integral_srpluStepPMF_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Matrix n n ℂ → E) :
    ∫ B, f B ∂(srpluStepPMF (0 : Matrix n n ℂ)).toMeasure = f 0 := by
  rw [srpluStepPMF_zero, integral_pure_pmf]

/-- Exact one-step expectation formula for `srpluStepPMF C` when `C ≠ 0`. -/
theorem integral_srpluStepPMF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Matrix n n ℂ} (hC : C ≠ 0) (f : Matrix n n ℂ → E) :
    ∫ B, f B ∂(srpluStepPMF C).toMeasure =
      ∑ i : n, ∑ j : n, (Complex.normSq (C i j) / frobNormSq C) • f (srpluStep C i j) := by
  let _ : MeasurableSpace (n × n) := ⊤
  have _ : MeasurableSingletonClass (n × n) := ⟨fun _ ↦ trivial⟩
  rw [srpluStepPMF_of_ne_zero hC,
    integral_map_pmf (rpluPivotPMF C hC) (Set.toFinite _) _ f,
    PMF.integral_eq_sum (rpluPivotPMF C hC), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [rpluPivotPMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (Complex.normSq_nonneg _) (frobNormSq_nonneg _))]

/-- Bridge between the expected trace error `𝔼[tr(C - Ahat)]` under `srpluApproxPMF C k` and
`𝔼[tr(R)]` under `srpluResidualPMF C k`. -/
theorem integral_srpluApproxPMF_trace_sub (C : Matrix n n ℂ) (k : ℕ) :
    ∫ Ahat, ((C - Ahat).trace).re ∂(srpluApproxPMF C k).toMeasure =
      ∫ R, (R.trace).re ∂(srpluResidualPMF C k).toMeasure := by
  rw [srpluApproxPMF_def, srpluResidualPMF_def,
    integral_map_pmf _ (finite_support_srpluStatePMF C k),
    integral_map_pmf _ (finite_support_srpluStatePMF C k),
    integral_pmf_eq_sum_toFinset _ (finite_support_srpluStatePMF C k),
    integral_pmf_eq_sum_toFinset _ (finite_support_srpluStatePMF C k)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_supp : s ∈ (srpluStatePMF C k).support :=
    (finite_support_srpluStatePMF C k).mem_toFinset.mp hs
  rw [sub_eq_of_eq_add' (mem_support_srpluStatePMF C k s hs_supp).1.symm]

/-- Exact one-step trace-difference formula: for a nonzero PSD matrix
`C`, `tr(𝔼[C^{(1)}]) - tr(𝔼[\tilde{C}^{(1)}])` equals
`∑_{i,j} (|c_{ij}|² / ‖C‖_F²) tr(K_{ij}) - ‖C‖_F² / tr(C)`. -/
theorem integral_srpluStepPMF_trace_diff {C : Matrix n n ℂ} (hC : C.PosSemidef) (h0 : C ≠ 0) :
    ((∫ B, B ∂(rpcholStepPMF C).toMeasure).trace).re -
        ((∫ B, B ∂(srpluStepPMF C).toMeasure).trace).re =
      ∑ i : n, ∑ j : n,
          (Complex.normSq (C i j) / frobNormSq C) * ((srpluUpdate C i j).trace).re -
        frobNormSq C / (C.trace).re := by
  have htr_ne : C.trace ≠ 0 := fun hzero ↦
    (re_trace_pos_of_posSemidef hC h0).ne' (by simp [hzero])
  have hrp : ((∫ B, B ∂(rpcholStepPMF C).toMeasure).trace).re =
      (C.trace).re - frobNormSq C / (C.trace).re := by
    have hCC : (C * C).trace = (frobNormSq C : ℂ) := by
      nth_rw 1 [← hC.isHermitian.eq]; exact (ofReal_frobNormSq C).symm
    rw [integral_rpcholStepPMF_id hC, phiMap_eq_sub htr_ne, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, hCC, ← trace_eq_ofReal_re_of_isHermitian hC.isHermitian,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      inv_mul_eq_div]
    simp only [Complex.ofReal_re]
  have hsr : ((∫ B, B ∂(srpluStepPMF C).toMeasure).trace).re =
      (C.trace).re - ∑ i : n, ∑ j : n,
        (Complex.normSq (C i j) / frobNormSq C) * ((srpluUpdate C i j).trace).re := by
    rw [integral_srpluStepPMF h0 (fun B ↦ B)]
    simp only [srpluStep_def, smul_sub, Finset.sum_sub_distrib, Matrix.trace_sub,
      Matrix.trace_sum, Matrix.trace_smul, Complex.sub_re, Complex.re_sum, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1; simp_rw [← Finset.sum_mul]; rw [sum_normSq_div_frobNormSq h0, one_mul]
  rw [hrp, hsr]; ring

end SrpluPMF

/-! ### 4. Rank-1 vs rank-2 comparison -/

section RankOneVsRankTwo

variable {n : Type*}

/-- Pointwise Loewner domination of the rank-1 diagonal update by the symmetric rank-2 update:
`rankOneUpdate C i i ≤ srpluUpdate C i j` for any PSD matrix `C` and any `i, j : n`. -/
theorem rankOneUpdate_le_srpluUpdate [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef)
    (i j : n) : rankOneUpdate C i i ≤ srpluUpdate C i j := by
  have := Fintype.ofFinite n
  classical
  by_cases hi : C i i = 0
  · rw [rankOneUpdate_of_entry_eq_zero hi, Matrix.le_iff, sub_zero]
    exact posSemidef_srpluUpdate hC i j
  · obtain ⟨S, hS, hSC⟩ := exists_isHermitian_mul_self_of_posSemidef hC
    have hpos : 0 < (C i i).re := lt_of_le_of_ne (re_diag_nonneg_of_posSemidef hC i) fun h0 ↦
      hi (by rw [← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, ← h0, Complex.ofReal_zero])
    let M : Matrix n (Fin 2) ℂ := S.submatrix id ![i, j]
    have hMM : Mᴴ * M = srpluBlock C i j := by
      ext a b
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
        srpluBlock_apply]
      have hconv (k : n) : star (S k (![i, j] a)) * S k (![i, j] b) =
          S (![i, j] a) k * S k (![i, j] b) := by
        rw [(hS.apply (![i, j] a) k).symm]
      simp_rw [hconv]
      exact congrFun (congrFun hSC (![i, j] a)) (![i, j] b)
    have hSM : S * M = srpluLeftFactor C i j := by
      ext r b
      simp only [M, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, srpluLeftFactor_apply]
      exact congrFun (congrFun hSC r) (![i, j] b)
    let Q : Matrix n n ℂ := M * (Mᴴ * M).pinv * Mᴴ
    have hQ_herm : Q.IsHermitian := by
      have hpinv : (Mᴴ * M).pinv.IsHermitian := by
        rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose,
          (Matrix.isHermitian_conjTranspose_mul_self M).eq]
      exact Matrix.isHermitian_mul_mul_conjTranspose M hpinv
    have hQ2 : Q * Q = Q := by
      calc (M * (Mᴴ * M).pinv * Mᴴ) * (M * (Mᴴ * M).pinv * Mᴴ)
          = M * ((Mᴴ * M).pinv * (Mᴴ * M) * (Mᴴ * M).pinv) * Mᴴ := by
              simp only [Matrix.mul_assoc]
        _ = Q := by rw [Matrix.pinv_mul_self_mul_pinv]
    have hQM : Q * M = M := by
      let E : Matrix n (Fin 2) ℂ := M - Q * M
      have hEE : Eᴴ * E = 0 := by
        have hMQM : Mᴴ * Q * M = Mᴴ * M := by
          calc Mᴴ * (M * (Mᴴ * M).pinv * Mᴴ) * M
              = (Mᴴ * M) * (Mᴴ * M).pinv * (Mᴴ * M) := by simp only [Matrix.mul_assoc]
            _ = Mᴴ * M := Matrix.mul_pinv_mul_self _
        calc (M - Q * M)ᴴ * (M - Q * M)
            = Mᴴ * M - Mᴴ * (Q * M) - (Mᴴ * Q) * M + Mᴴ * (Q * Q) * M := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQ_herm.eq]
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
          _ = Mᴴ * M - Mᴴ * Q * M := by rw [hQ2]; simp only [Matrix.mul_assoc]; abel
          _ = 0 := by rw [hMQM, sub_self]
      have hE0 : E = 0 := by
        ext r b
        have hdiag : ((∑ k : n, Complex.normSq (E k b) : ℝ) : ℂ) = (Eᴴ * E) b b := by
          rw [Matrix.mul_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
        rw [hEE, Matrix.zero_apply] at hdiag
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Complex.normSq_nonneg _).mp (Complex.ofReal_eq_zero.mp hdiag) r (Finset.mem_univ r))
      exact (sub_eq_zero.mp hE0).symm
    let c : ℝ := (Real.sqrt (C i i).re)⁻¹
    let e₀ : Matrix (Fin 2) Unit ℂ := Matrix.of fun a _ ↦ if a = 0 then (c : ℂ) else 0
    let w : Matrix n Unit ℂ := Matrix.of fun k _ ↦ (c : ℂ) * S k i
    have hw_eq : w = M * e₀ := by
      ext k a; rw [Subsingleton.elim a ()]
      simp only [w, M, e₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Fin.isValue]
      norm_num [mul_comm]
    have hQw : Q * w = w := by rw [hw_eq, ← Matrix.mul_assoc, hQM]
    have hwQ : wᴴ * Q = wᴴ := by
      calc wᴴ * Q = (Qᴴ * w)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (Q * w)ᴴ := by rw [hQ_herm.eq]
        _ = wᴴ := by rw [hQw]
    have hww : wᴴ * w = 1 := by
      ext a b; rw [Subsingleton.elim a (), Subsingleton.elim b ()]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, w,
        Matrix.of_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
      have hterm (k : n) : (c : ℂ) * (starRingEnd ℂ) (S k i) * ((c : ℂ) * S k i) =
          ((c ^ 2 : ℝ) : ℂ) * (S i k * S k i) := by
        rw [← Complex.star_def, hS.apply i k]; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hSS : ∑ k : n, S i k * S k i = ((C i i).re : ℂ) := by
        rw [← Matrix.mul_apply, hSC, diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
      have hc2 : c ^ 2 * (C i i).re = 1 := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      rw [hSS, ← Complex.ofReal_mul, hc2, Complex.ofReal_one]
    let P : Matrix n n ℂ := Q - w * wᴴ
    have hP_herm : P.IsHermitian := hQ_herm.sub (Matrix.isHermitian_mul_conjTranspose_self w)
    have hP2 : P * P = P := by
      have hQww : Q * (w * wᴴ) = w * wᴴ := by rw [← Matrix.mul_assoc, hQw]
      have hwwQ : (w * wᴴ) * Q = w * wᴴ := by rw [Matrix.mul_assoc, hwQ]
      have hww2 : (w * wᴴ) * (w * wᴴ) = w * wᴴ := by
        calc (w * wᴴ) * (w * wᴴ) = w * (wᴴ * w) * wᴴ := by simp only [Matrix.mul_assoc]
          _ = w * wᴴ := by rw [hww, Matrix.mul_one]
      calc (Q - w * wᴴ) * (Q - w * wᴴ)
          = Q * Q - Q * (w * wᴴ) - (w * wᴴ) * Q + (w * wᴴ) * (w * wᴴ) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
        _ = Q - w * wᴴ := by rw [hQ2, hQww, hwwQ, hww2]; abel
    have hSQS : S * Q * S = srpluUpdate C i j := by
      rw [srpluUpdate_def, ← hMM, ← hSM, Matrix.conjTranspose_mul, hS.eq]
      simp only [Q, Matrix.mul_assoc]
    have hSwS : S * (w * wᴴ) * S = rankOneUpdate C i i := by
      have hSw (r : n) : (S * w) r () = (c : ℂ) * C r i := by
        simp only [w, Matrix.mul_apply, Matrix.of_apply]
        simp_rw [← mul_assoc, mul_comm (S r _) (c : ℂ), mul_assoc, ← Finset.mul_sum]
        exact congrArg ((c : ℂ) * ·) (congrFun (congrFun hSC r) i)
      have hc_inv : ((c ^ 2 : ℝ) : ℂ) = (C i i)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le, Complex.ofReal_inv,
          diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
      ext r s
      have heq : (S * (w * wᴴ) * S) r s = ((S * w) * (S * w)ᴴ) r s := by
        simp only [Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc]
      rw [heq, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, hSw r, hSw s,
        star_mul', RCLike.star_def, Complex.conj_ofReal,
        show (starRingEnd ℂ) (C s i) = C i s from hC.isHermitian.apply i s,
        rankOneUpdate_apply, ← hc_inv]
      push_cast; ring
    rw [Matrix.le_iff, show srpluUpdate C i j - rankOneUpdate C i i = S * P * S from by
      rw [← hSQS, ← hSwS]; simp only [P, Matrix.mul_sub, Matrix.sub_mul]]
    exact posSemidef_mul_idem_mul hS hP_herm hP2

/-- Trace dominance of the symmetric rank-2 update over the diagonal rank-1 update:
`((rankOneUpdate C i i).trace).re ≤ ((srpluUpdate C i j).trace).re`. -/
theorem re_trace_rankOneUpdate_le_srpluUpdate [Fintype n] {C : Matrix n n ℂ} (hC : C.PosSemidef)
    (i j : n) : ((rankOneUpdate C i i).trace).re ≤ ((srpluUpdate C i j).trace).re := by
  have htr := re_trace_nonneg_of_posSemidef (Matrix.le_iff.mp (rankOneUpdate_le_srpluUpdate hC i j))
  simpa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr

end RankOneVsRankTwo

/-! ### 5. Proposition 1: one-step trace comparison -/

section Proposition1

variable {n : Type*} [Fintype n]

private lemma re_diag_mul_re_trace_rankOneUpdate {C : Matrix n n ℂ} (hC : C.PosSemidef) (i : n) :
    (C i i).re * ((rankOneUpdate C i i).trace).re = ∑ j : n, Complex.normSq (C i j) := by
  by_cases hi : C i i = 0
  · have hzero : ∀ j : n, C i j = 0 := fun j ↦
      (entry_eq_zero_of_posSemidef_diag_eq_zero hC hi j).2
    simp [hi, hzero]
  · have htr : ((rankOneUpdate C i i).trace).re =
        (∑ j : n, Complex.normSq (C i j)) / (C i i).re := by
      have hterm (r : n) : C r i * C i r = (Complex.normSq (C i r) : ℂ) := by
        rw [(hC.isHermitian.apply r i).symm, Complex.star_def, Complex.normSq_eq_conj_mul_self]
      have hsum : (rankOneUpdate C i i).trace =
          (C i i)⁻¹ * ((∑ j : n, Complex.normSq (C i j) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, rankOneUpdate_apply, ← Finset.mul_sum,
          hterm, Complex.ofReal_sum]
      rw [hsum, ← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, inv_mul_eq_div]
    have hre_ne : (C i i).re ≠ 0 := fun h0 ↦ hi (by
      rw [← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, h0, Complex.ofReal_zero])
    rw [htr, mul_div_cancel₀ _ hre_ne]

/-- **Proposition 1** (`\label{prop:SRPLU_vs_RPCholesky}`, matrix expectation form):
for any PSD matrix `C`, `tr(𝔼[\tilde{C}^{(1)}]) ≤ tr(𝔼[C^{(1)}])`. -/
theorem prop_srplu_vs_rpcholesky_matrix {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    ((∫ B, B ∂(srpluStepPMF C).toMeasure).trace).re ≤
      ((∫ B, B ∂(rpcholStepPMF C).toMeasure).trace).re := by
  by_cases h0 : C = 0
  · subst h0; rw [integral_srpluStepPMF_zero, integral_rpcholStepPMF_zero]
  · have hdiff := integral_srpluStepPMF_trace_diff hC h0
    have hfrob_pos : 0 < frobNormSq C := frobNormSq_pos h0
    have htr_pos : 0 < (C.trace).re := re_trace_pos_of_posSemidef hC h0
    let t : n → ℝ := fun i ↦ ((rankOneUpdate C i i).trace).re
    have hstep1 : ∑ i : n, (C i i).re * t i ^ 2 ≤
        ∑ i : n, ∑ j : n, Complex.normSq (C i j) * ((srpluUpdate C i j).trace).re := by
      have hid (i : n) : (C i i).re * t i ^ 2 = ∑ j : n, Complex.normSq (C i j) * t i := by
        rw [← Finset.sum_mul, ← re_diag_mul_re_trace_rankOneUpdate hC i]; ring
      simp_rw [hid]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (re_trace_rankOneUpdate_le_srpluUpdate hC i j)
          (Complex.normSq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : n ↦ Real.sqrt (C i i).re) (fun i : n ↦ Real.sqrt (C i i).re * t i)
    have hfg : ∑ i : n, Real.sqrt (C i i).re * (Real.sqrt (C i i).re * t i) = frobNormSq C := by
      have hterm (i : n) : Real.sqrt (C i i).re * (Real.sqrt (C i i).re * t i) =
          (C i i).re * t i := by
        rw [← mul_assoc, Real.mul_self_sqrt (re_diag_nonneg_of_posSemidef hC i)]
      simp_rw [hterm]
      dsimp only [t]
      simp_rw [re_diag_mul_re_trace_rankOneUpdate hC, frobNormSq_def]
    have hf2 : ∑ i : n, Real.sqrt (C i i).re ^ 2 = (C.trace).re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.sq_sqrt (re_diag_nonneg_of_posSemidef hC i), Matrix.diag_apply]
    have hg2 : ∑ i : n, (Real.sqrt (C i i).re * t i) ^ 2 = ∑ i : n, (C i i).re * t i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (re_diag_nonneg_of_posSemidef hC i)]
    rw [hfg, hf2, hg2] at hcs
    have hdiv : frobNormSq C / (C.trace).re ≤
        ∑ i : n, ∑ j : n,
          (Complex.normSq (C i j) / frobNormSq C) * ((srpluUpdate C i j).trace).re := by
      have hle : frobNormSq C ^ 2 ≤ (C.trace).re *
          ∑ i : n, ∑ j : n, Complex.normSq (C i j) * ((srpluUpdate C i j).trace).re :=
        hcs.trans (mul_le_mul_of_nonneg_left hstep1 htr_pos.le)
      have hsum_eq : ∑ i : n, ∑ j : n,
            (Complex.normSq (C i j) / frobNormSq C) * ((srpluUpdate C i j).trace).re =
          (∑ i : n, ∑ j : n, Complex.normSq (C i j) * ((srpluUpdate C i j).trace).re) /
            frobNormSq C := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hsum_eq, div_le_div_iff₀ htr_pos hfrob_pos]; simpa [sq, mul_comm] using hle
    linarith

/-- **Proposition 1**:
for any PSD matrix `C`, the expected residual trace after one SRPLU step is at most the
expected residual trace after one RPCholesky step:
`𝔼[tr(\tilde{C}^{(1)})] ≤ 𝔼[tr(C^{(1)})]`. -/
theorem prop_srplu_vs_rpcholesky {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    ∫ B, (B.trace).re ∂(srpluStepPMF C).toMeasure ≤
      ∫ B, (B.trace).re ∂(rpcholStepPMF C).toMeasure := by
  rw [← re_trace_integral_pmf (srpluStepPMF C) (finite_support_srpluStepPMF C) (fun B ↦ B),
    ← re_trace_integral_pmf (rpcholStepPMF C) (finite_support_rpcholStepPMF C) (fun B ↦ B)]
  exact prop_srplu_vs_rpcholesky_matrix hC

/-- Equivalent 1-step approximant-error form of Proposition 1:
`𝔼[tr(C - Â_{SRPLU}^{(1)})] ≤ 𝔼[tr(C - Â_{RPCholesky}^{(1)})]`. -/
theorem integral_srpluApproxPMF_trace_sub_one_le {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    ∫ Ahat, ((C - Ahat).trace).re ∂(srpluApproxPMF C 1).toMeasure ≤
      ∫ Ahat, ((C - Ahat).trace).re ∂(rpcholApproxPMF C 1).toMeasure := by
  rw [integral_srpluApproxPMF_trace_sub, srpluResidualPMF_one,
    integral_rpcholApproxPMF_trace_sub, rpcholResidualPMF_one]
  exact prop_srplu_vs_rpcholesky hC

end Proposition1

/-! ### 6. Concrete `Fin 2` non-vacuity witness -/

section Witness

private lemma pinv_fin_two_const_two :
    (Matrix.of ![![(2 : ℂ), 2], ![2, 2]]).pinv =
      Matrix.of ![![(1 / 8 : ℂ), 1 / 8], ![1 / 8, 1 / 8]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pinv_fin_two_of_mul_eq_one {B G : Matrix (Fin 2) (Fin 2) ℂ}
    (hBG : B * G = 1) (hGB : G * B = 1) : B.pinv = G := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, hBG, hGB, Matrix.one_mul, Matrix.one_mul]
  exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩

/-- Concrete `2 × 2` PSD witness `C = ![![2, 1], ![1, 2]]` strictly separating SRPLU and
RPCholesky in one step: `C` and `srpluStep C 0 1` are PSD, the RPCholesky expected residual trace
is `3 / 2`, and the SRPLU expected residual trace is `6 / 5 < 3 / 2`. -/
theorem srplu_vs_rpcholesky_witness_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
    C.PosSemidef ∧ (srpluStep C 0 1).PosSemidef ∧
      ∫ B, (B.trace).re ∂(rpcholStepPMF C).toMeasure = 3 / 2 ∧
      ∫ B, (B.trace).re ∂(srpluStepPMF C).toMeasure = 6 / 5 ∧
      ∫ B, (B.trace).re ∂(srpluStepPMF C).toMeasure <
        ∫ B, (B.trace).re ∂(rpcholStepPMF C).toMeasure := by
  intro C
  have hC : C.PosSemidef := by
    let v : Matrix Unit (Fin 2) ℂ := Matrix.replicateRow Unit ![1, 1]
    have hsplit : C = 1 + vᴴ * v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, v, Matrix.mul_apply] <;> norm_num
    rw [hsplit]
    exact Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self v)
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0; simp [C] at h
  have hrp : ∫ B, (B.trace).re ∂(rpcholStepPMF C).toMeasure = 3 / 2 := by
    rw [← re_trace_integral_pmf (rpcholStepPMF C) (finite_support_rpcholStepPMF C) (fun B ↦ B),
      integral_rpcholStepPMF_id hC]
    have htr : C.trace = 4 := by simp [C, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hCC : (C * C).trace = 10 := by
      simp [C, Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [phiMap_eq_sub (by rw [htr]; norm_num)]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr, hCC]
    norm_num
  have hblock00 : srpluBlock C 0 0 = Matrix.of ![![2, 2], ![2, 2]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [C]
  have hblock11 : srpluBlock C 1 1 = Matrix.of ![![2, 2], ![2, 2]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [C]
  have hpinv01 : (srpluBlock C 0 1).pinv =
      Matrix.of ![![(2 / 3 : ℂ), -(1 / 3)], ![-(1 / 3), 2 / 3]] := by
    refine pinv_fin_two_of_mul_eq_one ?_ ?_
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hpinv10 : (srpluBlock C 1 0).pinv =
      Matrix.of ![![(2 / 3 : ℂ), -(1 / 3)], ![-(1 / 3), 2 / 3]] := by
    refine pinv_fin_two_of_mul_eq_one ?_ ?_
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have htr00 : ((srpluStep C 0 0).trace).re = 3 / 2 := by
    rw [srpluStep_def, srpluUpdate_def, hblock00, pinv_fin_two_const_two]
    simp [C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr11 : ((srpluStep C 1 1).trace).re = 3 / 2 := by
    rw [srpluStep_def, srpluUpdate_def, hblock11, pinv_fin_two_const_two]
    simp [C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr01 : ((srpluStep C 0 1).trace).re = 0 := by
    rw [srpluStep_def, srpluUpdate_def, hpinv01]
    simp [C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr10 : ((srpluStep C 1 0).trace).re = 0 := by
    rw [srpluStep_def, srpluUpdate_def, hpinv10]
    simp [C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hfrob : frobNormSq C = 10 := by
    simp [frobNormSq_def, Fin.sum_univ_two, C]; norm_num
  have hsr : ∫ B, (B.trace).re ∂(srpluStepPMF C).toMeasure = 6 / 5 := by
    rw [integral_srpluStepPMF hC_ne (fun B ↦ (B.trace).re), hfrob]
    simp only [Fin.sum_univ_two, smul_eq_mul, htr00, htr01, htr10, htr11]
    simp [C]; norm_num
  exact ⟨hC, posSemidef_srpluStep hC 0 1, hrp, hsr, by linarith⟩

end Witness

end Papers.arxiv_2601_22344

end
