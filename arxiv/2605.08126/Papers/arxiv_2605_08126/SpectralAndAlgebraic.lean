module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, "Study of Rota-Baxter
   Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures, and Applications to
   Sliding Mode Control", arXiv:2605.08126, https://arxiv.org/abs/2605.08126. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2605_08126.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectral Stability, Algebraic Output Invariance, and Lie Compatibility

Formalizes Section 6 (`lines 1517–1798`) and `Example 3.5(b)` (`lines 802–804`) of Marwa
Ennaceur (`arXiv:2605.08126`) under standard Lean axioms: companion realization and Schur
stability via block lower-bidiagonal inversion (`Proposition 6.1`), unconditional output
invariance, `scalarRBOp` commutation, and Erratum 6 counterexamples and sharp matrix
characterizations (`Proposition 6.3`, `Remark 6.4`), and matrix Lie subalgebra closure,
orbit intertwining, and separation (`Proposition 6.5`, `Remarks 6.6–6.7`).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_08126
open scoped InnerProductSpace Matrix

/-! ### 1. Companion State Augmentation and Spectral Stability (`Proposition 6.1`) -/

section CompanionRealization

/-- Augmented delay history vector $\mathbf{x}(k) = [x(k)^\top, \dots, x(k-\tau)^\top]^\top$. -/
def reducedHistoryVec {n : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    Fin (τ + 1) × n → ℝ := fun p ↦ x (k - (p.1.1 : ℤ)) p.2

theorem reducedHistoryVec_def {n : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    reducedHistoryVec τ x k = fun p ↦ x (k - (p.1.1 : ℤ)) p.2 := by rfl

@[simp] theorem reducedHistoryVec_apply {n : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n)
    (k : ℤ) (r : Fin (τ + 1)) (i : n) :
    reducedHistoryVec τ x k (r, i) = x (k - (r.1 : ℤ)) i := by rfl

private lemma reducedCompanionMatrix_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    (Abar Adbar : Matrix n n ℝ) (τ : ℕ) (v : Fin (τ + 1) × n → ℝ) (i : n) :
    (reducedCompanionMatrix Abar Adbar τ *ᵥ v) (0, i) =
      (Abar *ᵥ (fun j ↦ v (0, j))) i + (Adbar *ᵥ (fun j ↦ v (Fin.last τ, j))) i := by
  rw [reducedCompanionMatrix_def, Matrix.delayCompanionMatrix_mulVec_zero]
  by_cases hτ : τ = 0
  · subst hτ; rw [Fin.sum_univ_one]; simp [reducedLagFamily_def, Matrix.add_mulVec]
  · have hlast_ne : Fin.last τ ≠ (0 : Fin (τ + 1)) :=
      fun h ↦ hτ (by simpa using congrArg Fin.val h)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (τ + 1))),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (τ + 1))) _
        (Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase (0 : Fin (τ + 1))).erase (Fin.last τ),
        (reducedLagFamily Abar Adbar τ r *ᵥ (fun j ↦ v (r, j))) i = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : r.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h0)
      simp [reducedLagFamily_def, hτ, hr0, (Finset.mem_erase.mp hr).1]
    rw [hrest, add_zero, show reducedLagFamily Abar Adbar τ 0 = Abar by
        simp [reducedLagFamily_def, hτ],
      show reducedLagFamily Abar Adbar τ (Fin.last τ) = Adbar by simp [reducedLagFamily_def, hτ]]

/-- One-step equivalence between unforced reduced dynamics (`\eqref{eq:reduced}`, $\delta \equiv 0$)
and multiplication by `reducedCompanionMatrix Abar Adbar τ`. -/
theorem reducedHistoryVec_succ_eq_reducedCompanionMatrix_mulVec {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    x (k + 1) = reducedStep Abar Adbar Dbar (x k) (x (k - τ)) 0 ↔
      reducedHistoryVec τ x (k + 1) =
        reducedCompanionMatrix Abar Adbar τ *ᵥ reducedHistoryVec τ x k := by
  constructor
  · intro hstep; ext ⟨r, i⟩; cases r using Fin.cases with
    | zero =>
      rw [reducedHistoryVec_apply, Fin.val_zero, Nat.cast_zero, sub_zero, hstep,
        reducedStep_def, map_zero, add_zero, reducedCompanionMatrix_mulVec_zero]
      simp [eucMulVec_apply]
    | succ r =>
      rw [reducedCompanionMatrix_def, Matrix.delayCompanionMatrix_mulVec_succ]
      simp only [reducedHistoryVec_apply, Fin.val_succ, Fin.val_castSucc]
      rw [show k + 1 - ((r.1 + 1 : ℕ) : ℤ) = k - (r.1 : ℤ) by push_cast; ring]
  · intro hmul; ext i; have hrow := congrFun hmul (0, i)
    rw [reducedHistoryVec_apply, Fin.val_zero, Nat.cast_zero, sub_zero,
      reducedCompanionMatrix_mulVec_zero] at hrow
    rw [hrow, reducedStep_def, map_zero, add_zero]; simp [eucMulVec_apply]

/-- Equivalence between `IsReducedTrajectory Abar Adbar Dbar τ x 0` and companion evolution. -/
theorem isReducedTrajectory_zero_iff_companion {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (τ : ℕ)
    (x : ℤ → EuclideanSpace ℝ n) : IsReducedTrajectory Abar Adbar Dbar τ x 0 ↔ ∀ k : ℕ,
      reducedHistoryVec τ x ((k : ℤ) + 1) =
        reducedCompanionMatrix Abar Adbar τ *ᵥ reducedHistoryVec τ x k := by
  rw [isReducedTrajectory_iff]
  exact forall_congr' fun k ↦
    reducedHistoryVec_succ_eq_reducedCompanionMatrix_mulVec Abar Adbar Dbar τ x k

/-- Iterated companion formula $\mathbf{x}(k) = \mathcal{F}_\tau^k \mathbf{x}(0)$. -/
theorem reducedHistoryVec_eq_pow_mulVec_of_isReducedTrajectory {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] {Abar Adbar : Matrix n n ℝ} {Dbar : Matrix n p ℝ}
    {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n}
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) (k : ℕ) :
    reducedHistoryVec τ x k =
      (reducedCompanionMatrix Abar Adbar τ ^ k) *ᵥ reducedHistoryVec τ x 0 := by
  have hcomp := (isReducedTrajectory_zero_iff_companion Abar Adbar Dbar τ x).mp hTraj
  induction k with
  | zero => simp
  | succ k ih => push_cast; rw [hcomp k, ih, pow_succ', Matrix.mulVec_mulVec]

end CompanionRealization

section BlockSchurAndDeterminant

/-- Lower-right $\tau \times \tau$ block lower-bidiagonal matrix $B_{22}(z)$ (`lines 1587–1596`).
-/
def companionLowerBlock (n : Type*) [DecidableEq n] (τ : ℕ) (z : ℂ) :
    Matrix (Fin τ × n) (Fin τ × n) ℂ := Matrix.of fun p q ↦
  if p.2 = q.2 then (if p.1 = q.1 then z else if p.1.1 = q.1.1 + 1 then -1 else 0) else 0

theorem companionLowerBlock_def (n : Type*) [DecidableEq n] (τ : ℕ) (z : ℂ) :
    companionLowerBlock n τ z = Matrix.of fun p q ↦ if p.2 = q.2 then
      (if p.1 = q.1 then z else if p.1.1 = q.1.1 + 1 then -1 else 0) else 0 := by rfl

@[simp] theorem companionLowerBlock_apply (n : Type*) [DecidableEq n] (τ : ℕ) (z : ℂ)
    (r s : Fin τ) (i j : n) : companionLowerBlock n τ z (r, i) (s, j) =
      if i = j then (if r = s then z else if r.1 = s.1 + 1 then -1 else 0) else 0 := by rfl

/-- Explicit inverse candidate $B_{22}(z)^{-1}$ (`Proposition 6.1`, lines 1601–1606). -/
def companionLowerBlockInv (n : Type*) [DecidableEq n] (τ : ℕ) (z : ℂ) :
    Matrix (Fin τ × n) (Fin τ × n) ℂ := Matrix.of fun p q ↦
  if p.2 = q.2 ∧ q.1 ≤ p.1 then z ^ (-((p.1.1 - q.1.1 + 1 : ℕ) : ℤ)) else 0

theorem companionLowerBlockInv_def (n : Type*) [DecidableEq n] (τ : ℕ) (z : ℂ) :
    companionLowerBlockInv n τ z = Matrix.of fun p q ↦
      if p.2 = q.2 ∧ q.1 ≤ p.1 then z ^ (-((p.1.1 - q.1.1 + 1 : ℕ) : ℤ)) else 0 := by rfl

@[simp] theorem companionLowerBlockInv_apply (n : Type*) [DecidableEq n] (τ : ℕ) (z : ℂ)
    (r s : Fin τ) (i j : n) : companionLowerBlockInv n τ z (r, i) (s, j) =
      if i = j ∧ s ≤ r then z ^ (-((r.1 - s.1 + 1 : ℕ) : ℤ)) else 0 := by rfl

/-- Right-inverse verification $B_{22}(z) B_{22}(z)^{-1} = I_{n\tau}$ for $z \ne 0$. -/
theorem companionLowerBlock_mul_companionLowerBlockInv {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    companionLowerBlock n τ z * companionLowerBlockInv n τ z = 1 := by
  ext ⟨r, i⟩ ⟨t, k⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hj : ∀ s : Fin τ, (∑ j : n, companionLowerBlock n τ z (r, i) (s, j) *
      companionLowerBlockInv n τ z (s, j) (t, k)) = if i = k then
        (if r = s then z else if r.1 = s.1 + 1 then -1 else 0) *
          (if t ≤ s then z ^ (-((s.1 - t.1 + 1 : ℕ) : ℤ)) else 0) else 0 := fun s ↦ by
    rw [Finset.sum_eq_single i]
    · by_cases hik : i = k <;> simp [hik]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hj, Matrix.one_apply, Prod.mk.injEq]
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte, and_true]; rcases lt_trichotomy r t with hrt | rfl | htr
    · rw [Finset.sum_eq_zero]
      · simp [hrt.ne]
      · intro s _; by_cases hts : t ≤ s
        · simp [ne_of_lt (hrt.trans_le hts), show r.1 ≠ s.1 + 1 by omega, hts]
        · simp [hts]
    · rw [Finset.sum_eq_single r]
      · simp [hz]
      · intro s _ hsr; by_cases hrs1 : r.1 = s.1 + 1
        · simp [show ¬ r ≤ s by omega]
        · simp [hsr.symm, hrs1]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · let r' : Fin τ := ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt (by omega) Nat.one_pos) r.2⟩
      have hrr' : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
      have hsum : (∑ s : Fin τ, (if r = s then z else if r.1 = s.1 + 1 then -1 else 0) *
            (if t ≤ s then z ^ (-((s.1 - t.1 + 1 : ℕ) : ℤ)) else 0)) =
          z * z ^ (-((r.1 - t.1 + 1 : ℕ) : ℤ)) +
            (-1) * z ^ (-((r'.1 - t.1 + 1 : ℕ) : ℤ)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase (Finset.univ.erase r) _
            (Finset.mem_erase.mpr ⟨hrr'.symm, Finset.mem_univ r'⟩)]
        have hrest : ∑ s ∈ (Finset.univ.erase r).erase r',
            (if r = s then z else if r.1 = s.1 + 1 then -1 else 0) *
              (if t ≤ s then z ^ (-((s.1 - t.1 + 1 : ℕ) : ℤ)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hsr : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1.symm
          have hsr' : r.1 ≠ s.1 + 1 := fun heq ↦
            (Finset.mem_erase.mp hs).1 (Fin.ext (by dsimp [r']; omega))
          simp [hsr, hsr']
        rw [hrest, add_zero]; simp [hrr', show r.1 = r'.1 + 1 by dsimp [r']; omega,
          htr.le, Fin.le_def.mpr (by dsimp [r']; omega : t.1 ≤ r'.1)]
      rw [hsum, ← zpow_one_add₀ hz, show (1 : ℤ) + (-((r.1 - t.1 + 1 : ℕ) : ℤ)) =
          -((r.1 - t.1 : ℕ) : ℤ) by omega,
        show (r'.1 - t.1 + 1 : ℕ) = r.1 - t.1 by dsimp [r']; omega, neg_one_mul, add_neg_cancel]
      simp [htr.ne']
  · simp [hik]

/-- Determinant of $B_{22}(z)$: $\det B_{22}(z) = z^{n\tau}$. -/
theorem det_companionLowerBlock {n : Type*} [Fintype n] [DecidableEq n] (τ : ℕ) (z : ℂ) :
    (companionLowerBlock n τ z).det = z ^ (τ * Fintype.card n) := by
  let M : Matrix (Fin τ × n) (Fin τ × n) ℂ := (companionLowerBlock n τ z)ᵀ
  have htri : M.BlockTriangular Prod.fst := fun ⟨r, i⟩ ⟨s, j⟩ hrs ↦ by
    change companionLowerBlock n τ z (s, j) (r, i) = 0
    have hlt : s.1 < r.1 := hrs; simp [hrs.ne, show s.1 ≠ r.1 + 1 by omega]
  rw [← Matrix.det_transpose (companionLowerBlock n τ z)]; change M.det = _; rw [htri.det_fintype]
  have hblk : ∀ r : Fin τ, (M.toSquareBlock Prod.fst r).det = z ^ Fintype.card n := fun r ↦ by
    let e : {p : Fin τ × n // p.1 = r} ≃ n :=
      { toFun := fun p ↦ p.1.2, invFun := fun i ↦ ⟨(r, i), rfl⟩,
        left_inv := fun ⟨⟨_, _⟩, hr'⟩ ↦ by subst hr'; rfl, right_inv := fun _ ↦ rfl }
    have hdiag : (M.toSquareBlock Prod.fst r).reindex e e = z • (1 : Matrix n n ℂ) := by
      ext i j; change companionLowerBlock n τ z (r, j) (r, i) = (z • (1 : Matrix n n ℂ)) i j
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [← Matrix.det_reindex_self e (M.toSquareBlock Prod.fst r), hdiag, Matrix.det_smul,
      Matrix.det_one, mul_one]
  simp_rw [hblk, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Left-inverse verification $B_{22}(z)^{-1} B_{22}(z) = I_{n\tau}$ for $z \ne 0$. -/
theorem companionLowerBlockInv_mul_companionLowerBlock {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    companionLowerBlockInv n τ z * companionLowerBlock n τ z = 1 := by
  have hdet : IsUnit (companionLowerBlock n τ z).det := by
    rw [det_companionLowerBlock]; exact IsUnit.pow _ (Ne.isUnit hz)
  rcases (Matrix.isUnit_iff_isUnit_det _).mpr hdet with ⟨u, hu⟩
  have hmul : (↑u : Matrix (Fin τ × n) (Fin τ × n) ℂ) * companionLowerBlockInv n τ z = 1 :=
    hu.symm ▸ companionLowerBlock_mul_companionLowerBlockInv τ hz
  have hinv : companionLowerBlockInv n τ z = ↑u⁻¹ := by
    simpa [← mul_assoc] using congrArg ((↑u⁻¹ : Matrix (Fin τ × n) (Fin τ × n) ℂ) * ·) hmul
  rw [hinv, ← hu, Units.inv_mul]

private def companionBlockEquiv (n : Type*) (τ : ℕ) : Fin (τ + 1) × n ≃ n ⊕ (Fin τ × n) where
  toFun p := Fin.cases Sum.inl (fun r i ↦ Sum.inr (r, i)) p.1 p.2
  invFun := Sum.elim (fun i ↦ (0, i)) (fun q ↦ (q.1.succ, q.2))
  left_inv p := by rcases p with ⟨r, i⟩; cases r using Fin.cases <;> rfl
  right_inv x := by rcases x with i | ⟨r, i⟩ <;> rfl

private lemma det_z_smul_one_sub_reducedCompanionMatrix_ne_zero {n : Type*} [Fintype n]
    [DecidableEq n] (Abar Adbar : Matrix n n ℝ) {τ : ℕ} (hτ : τ ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix (Fin (τ + 1) × n) (Fin (τ + 1) × n) ℂ) -
        (reducedCompanionMatrix Abar Adbar τ).map Complex.ofRealHom).det =
      (charMatrixPoly Abar Adbar τ z).det := by
  let e := companionBlockEquiv n τ
  let Fℂ := (reducedCompanionMatrix Abar Adbar τ).map Complex.ofRealHom
  let B11 : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - Abar.map Complex.ofRealHom
  let B12 : Matrix n (Fin τ × n) ℂ :=
    Matrix.of fun i q ↦ if q.1.1 + 1 = τ then -(Adbar i q.2 : ℂ) else 0
  let B21 : Matrix (Fin τ × n) n ℂ :=
    Matrix.of fun p j ↦ if p.1.1 = 0 ∧ p.2 = j then (-1 : ℂ) else 0
  let B22 : Matrix (Fin τ × n) (Fin τ × n) ℂ := companionLowerBlock n τ z
  have hre : (z • (1 : Matrix (Fin (τ + 1) × n) (Fin (τ + 1) × n) ℂ) - Fℂ).reindex e e =
      Matrix.fromBlocks B11 B12 B21 B22 := by
    ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases x with i | ⟨r, i⟩ <;> rcases y with j | ⟨s, j⟩ <;>
      dsimp only [e, companionBlockEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
    · simp [B11, Fℂ, reducedCompanionMatrix_def, reducedLagFamily_def, hτ, Matrix.one_apply]
    · have h0s : (0 : Fin (τ + 1)) ≠ s.succ := (Fin.succ_ne_zero s).symm
      have hslast : s.succ = Fin.last τ ↔ s.1 + 1 = τ := by simp [Fin.ext_iff]
      by_cases hs1 : s.1 + 1 = τ <;>
        simp [B12, Fℂ, reducedCompanionMatrix_def, reducedLagFamily_def, hτ, h0s, hslast, hs1]
    · have hr0 : r.succ ≠ (0 : Fin (τ + 1)) := Fin.succ_ne_zero r
      have hrc : r.castSucc = 0 ↔ r.1 = 0 := by simp [Fin.ext_iff]
      by_cases hri : r.1 = 0 ∧ i = j <;> simp [B21, Fℂ, reducedCompanionMatrix_def, hr0, hrc, hri]
    · have hsucc : r.castSucc = s.succ ↔ r.1 = s.1 + 1 := by simp [Fin.ext_iff]
      by_cases hij : i = j
      · by_cases hrs : r = s
        · subst hrs; simp [B22, Fℂ, reducedCompanionMatrix_def, hij, hsucc]
        · by_cases hrs1 : r.1 = s.1 + 1 <;>
            simp [B22, Fℂ, reducedCompanionMatrix_def, hij, hrs, hrs1, hsucc]
      · simp [B22, Fℂ, reducedCompanionMatrix_def, hij]
  let _ : Invertible B22 := ⟨companionLowerBlockInv n τ z,
    companionLowerBlockInv_mul_companionLowerBlock τ hz,
    companionLowerBlock_mul_companionLowerBlockInv τ hz⟩
  have hschur : B12 * ⅟B22 * B21 = z ^ (-(τ : ℤ)) • Adbar.map Complex.ofRealHom := by
    ext i k; change (B12 * companionLowerBlockInv n τ z * B21) i k = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    let rlast : Fin τ := ⟨τ - 1, Nat.sub_lt (Nat.pos_of_ne_zero hτ) Nat.one_pos⟩
    let rzero : Fin τ := ⟨0, Nat.pos_of_ne_zero hτ⟩
    have hmul12 : ∀ r : Fin τ, ∀ l : n, (B12 * companionLowerBlockInv n τ z) i (r, l) =
        -(Adbar i l : ℂ) * z ^ (-((τ - r.1 : ℕ) : ℤ)) := fun r l ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single rlast]
      · rw [Finset.sum_eq_single l]
        · simp [B12, show rlast.1 + 1 = τ by dsimp [rlast]; omega,
            Fin.le_def.mpr (by dsimp [rlast]; omega : r.1 ≤ rlast.1),
            show rlast.1 - r.1 + 1 = τ - r.1 by dsimp [rlast]; omega]
        · intro j _ hjl; simp [hjl]
        · intro hl; exact (hl (Finset.mem_univ l)).elim
      · intro s _ hs; refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [B12, show s.1 + 1 ≠ τ from fun heq ↦ hs (Fin.ext (by dsimp [rlast]; omega))]
      · intro hr; exact (hr (Finset.mem_univ rlast)).elim
    simp_rw [hmul12]; rw [Finset.sum_eq_single rzero]
    · rw [Finset.sum_eq_single k]
      · simp [B21, rzero]; ring
      · intro l _ hlk; simp [B21, hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro r _ hr; refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [B21, show r.1 ≠ 0 from fun h0 ↦ hr (Fin.ext (by simpa [rzero] using h0))]
    · intro hr; exact (hr (Finset.mem_univ rzero)).elim
  rw [← Matrix.det_reindex_self e, hre, Matrix.det_fromBlocks₂₂, det_companionLowerBlock, hschur]
  have hzpow : z ^ τ * z ^ (-(τ : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  rw [show z ^ (τ * Fintype.card n) = (z ^ τ) ^ Fintype.card n by rw [← pow_mul, mul_comm],
    ← Matrix.det_smul]; congr 1; dsimp only [B11]
  rw [smul_sub, smul_sub, smul_smul, ← pow_succ, smul_smul, hzpow, one_smul, charMatrixPoly_def]

/-- Exact characteristic determinant identity (`\label{prop:spectral}`, `\eqref{eq:char_eq}`) for
**all** $\tau \in \mathbb{N}$ and **all** $z \in \mathbb{C}$ (including $z = 0$). -/
theorem det_z_smul_one_sub_reducedCompanionMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (Abar Adbar : Matrix n n ℝ) (τ : ℕ) (z : ℂ) :
    (z • (1 : Matrix (Fin (τ + 1) × n) (Fin (τ + 1) × n) ℂ) -
        (reducedCompanionMatrix Abar Adbar τ).map Complex.ofRealHom).det =
      (charMatrixPoly Abar Adbar τ z).det := by
  by_cases hτ : τ = 0
  · subst hτ
    let e0 : Fin 1 × n ≃ n :=
      { toFun := fun p ↦ p.2, invFun := fun i ↦ (0, i),
        left_inv := fun ⟨r, _⟩ ↦ Prod.ext (Fin.eq_zero r).symm rfl, right_inv := fun _ ↦ rfl }
    have hre : (z • (1 : Matrix (Fin 1 × n) (Fin 1 × n) ℂ) -
          (reducedCompanionMatrix Abar Adbar 0).map Complex.ofRealHom).reindex e0 e0 =
        charMatrixPoly Abar Adbar 0 z := by
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk, e0]
      simp [charMatrixPoly_def, reducedCompanionMatrix_def, reducedLagFamily_def, Matrix.one_apply]
      ring
    rw [← Matrix.det_reindex_self e0, hre]
  · by_cases hz : z = 0
    · subst hz
      have hf_cont : Continuous (fun w : ℂ ↦
          (w • (1 : Matrix (Fin (τ + 1) × n) (Fin (τ + 1) × n) ℂ) -
            (reducedCompanionMatrix Abar Adbar τ).map Complex.ofRealHom).det) :=
        Continuous.matrix_det (continuous_matrix fun p q ↦ by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
      have hg_cont : Continuous (fun w : ℂ ↦ (charMatrixPoly Abar Adbar τ w).det) :=
        Continuous.matrix_det (continuous_matrix fun i j ↦ by
          simp only [charMatrixPoly_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul]; fun_prop)
      let u : ℕ → ℂ := Complex.ofReal ∘ (fun r : ℝ ↦ r⁻¹) ∘ Nat.cast ∘ fun k : ℕ ↦ k + 1
      have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)))
      exact tendsto_nhds_unique ((hf_cont.tendsto 0).comp hu_lim)
        (((hg_cont.tendsto 0).comp hu_lim).congr fun k ↦
          (det_z_smul_one_sub_reducedCompanionMatrix_ne_zero Abar Adbar hτ
            (by simp [u, Nat.cast_add_one_ne_zero])).symm)
    · exact det_z_smul_one_sub_reducedCompanionMatrix_ne_zero Abar Adbar hτ hz

/-- Factorization of `charMatrixPoly` via `Matrix.zTransformPencil` for $z \ne 0$. -/
theorem charMatrixPoly_eq_neg_pow_smul_zTransformPencil {n : Type*} [DecidableEq n]
    (Abar Adbar : Matrix n n ℝ) (τ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    charMatrixPoly Abar Adbar τ z =
      -(z ^ τ) • Matrix.zTransformPencil (reducedLagFamily Abar Adbar τ) z := by
  ext i j
  simp only [charMatrixPoly_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.zTransformPencil_apply, smul_eq_mul,
    neg_mul, mul_sub]
  by_cases hτ : τ = 0
  · subst hτ; rw [Fin.sum_univ_one]; simp [reducedLagFamily_def]
    by_cases hij : i = j <;> simp [hij] <;> ring
  · have hlast_ne : Fin.last τ ≠ (0 : Fin (τ + 1)) :=
      fun h ↦ hτ (by simpa using congrArg Fin.val h)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (τ + 1))),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (τ + 1))) _
        (Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (τ + 1))).erase (Fin.last τ),
        z ^ (-(k.1 : ℤ)) * ((reducedLagFamily Abar Adbar τ k i j : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h0)
      rw [reducedLagFamily_def]; simp [hτ, hk0, (Finset.mem_erase.mp hk).1]
    have hmul_inv : z ^ τ * z ^ (-(τ : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hz, add_neg_cancel, zpow_zero]
    rw [hrest, add_zero, Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul, Fin.val_last,
      show reducedLagFamily Abar Adbar τ 0 = Abar by rw [reducedLagFamily_def]; simp [hτ],
      show reducedLagFamily Abar Adbar τ (Fin.last τ) = Adbar by
        rw [reducedLagFamily_def]; simp [hτ],
      mul_add, ← mul_assoc, hmul_inv, one_mul, pow_succ']
    by_cases hij : i = j <;> simp [hij] <;> ring

end BlockSchurAndDeterminant

section SpectralEquivalences

/-- Complex spectrum membership of `reducedCompanionMatrix` equals vanishing of
`det (charMatrixPoly Abar Adbar τ z)`. -/
theorem mem_spectrum_reducedCompanionMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Abar Adbar : Matrix n n ℝ) (τ : ℕ) (z : ℂ) :
    z ∈ spectrum ℂ ((reducedCompanionMatrix Abar Adbar τ).map Complex.ofRealHom) ↔
      (charMatrixPoly Abar Adbar τ z).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_z_smul_one_sub_reducedCompanionMatrix]

/-- **Proposition 6.1**: `reducedCompanionMatrix Abar Adbar τ` is Schur
stable iff every root $z \in \mathbb{C}$ of $\det(z^{\tau+1} I_n - z^\tau \bar{A} - \bar{A}_d) = 0$
satisfies $\|z\| < 1$. -/
theorem isSchurStable_reducedCompanionMatrix_iff_charMatrixPoly {n : Type*} [Fintype n]
    [DecidableEq n] (Abar Adbar : Matrix n n ℝ) (τ : ℕ) :
    (reducedCompanionMatrix Abar Adbar τ).IsSchurStable ↔
      ∀ z : ℂ, (charMatrixPoly Abar Adbar τ z).det = 0 → ‖z‖ < 1 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  simp_rw [mem_spectrum_reducedCompanionMatrix_iff]

/-- Spectral radius form of `Proposition 6.1` for nonempty state dimension $n$. -/
theorem isSchurStable_reducedCompanionMatrix_iff_spectralRadius_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (Abar Adbar : Matrix n n ℝ) (τ : ℕ) :
    (reducedCompanionMatrix Abar Adbar τ).IsSchurStable ↔
      spectralRadius ℂ ((reducedCompanionMatrix Abar Adbar τ).map Complex.ofRealHom) < 1 :=
  Matrix.isSchurStable_iff_spectralRadius_lt_one

private def trajectoryFromHistory {n : Type*} (τ : ℕ) (Abar Adbar : Matrix n n ℝ)
    [Fintype n] [DecidableEq n] (v₀ : Fin (τ + 1) × n → ℝ) (t : ℤ) : EuclideanSpace ℝ n :=
  if _h : t ≤ 0 then
    WithLp.toLp 2 fun i ↦ if hle : (-t).toNat < τ + 1 then v₀ (⟨(-t).toNat, hle⟩, i) else 0
  else WithLp.toLp 2 fun i ↦ ((reducedCompanionMatrix Abar Adbar τ ^ t.toNat) *ᵥ v₀) (0, i)

private lemma trajectoryFromHistory_succ {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℕ) (Abar Adbar : Matrix n n ℝ) (v₀ : Fin (τ + 1) × n → ℝ) (k : ℕ) :
    reducedHistoryVec τ (trajectoryFromHistory τ Abar Adbar v₀) k =
      (reducedCompanionMatrix Abar Adbar τ ^ k) *ᵥ v₀ := by
  induction k with
  | zero =>
    ext ⟨r, i⟩
    simp [reducedHistoryVec_apply, trajectoryFromHistory, show -(r.1 : ℤ) ≤ 0 by omega, r.2]
  | succ k ih =>
    ext ⟨r, i⟩; cases r using Fin.cases with
    | zero =>
      rw [reducedHistoryVec_apply, Fin.val_zero, Nat.cast_zero, sub_zero, trajectoryFromHistory]
      simp [Int.not_lt.mpr (Int.natCast_nonneg k)]
    | succ r =>
      have hsub : ((k + 1 : ℕ) : ℤ) - ((r.succ.1 : ℕ) : ℤ) = (k : ℤ) - (r.castSucc.1 : ℤ) := by
        simp
      have hih := congrFun ih (r.castSucc, i); rw [reducedHistoryVec_apply] at hih
      rw [reducedHistoryVec_apply, hsub, hih, pow_succ', ← Matrix.mulVec_mulVec,
        reducedCompanionMatrix_def, Matrix.delayCompanionMatrix_mulVec_succ]

private lemma trajectoryFromHistory_isReduced {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (τ : ℕ) (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (v₀ : Fin (τ + 1) × n → ℝ) :
    IsReducedTrajectory Abar Adbar Dbar τ (trajectoryFromHistory τ Abar Adbar v₀) 0 := by
  rw [isReducedTrajectory_zero_iff_companion]
  intro k; rw [← Nat.cast_add_one, trajectoryFromHistory_succ, trajectoryFromHistory_succ,
    pow_succ', ← Matrix.mulVec_mulVec]

/-- Equivalence between Schur stability of `reducedCompanionMatrix Abar Adbar τ` and asymptotic
convergence $x(k) \to 0$ of every unforced reduced trajectory (`Proposition 6.1`). -/
theorem isSchurStable_reducedCompanionMatrix_iff_forall_tendsto_zero {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (τ : ℕ) :
    (reducedCompanionMatrix Abar Adbar τ).IsSchurStable ↔
      ∀ x : ℤ → EuclideanSpace ℝ n, IsReducedTrajectory Abar Adbar Dbar τ x 0 →
        Filter.Tendsto (fun k : ℕ ↦ x k) Filter.atTop (nhds 0) := by
  constructor
  · intro hSchur x hTraj
    have hcont : Continuous (fun M : Matrix (Fin (τ + 1) × n) (Fin (τ + 1) × n) ℝ ↦
        M *ᵥ reducedHistoryVec τ x 0) := by fun_prop
    have hvec : Filter.Tendsto (fun k : ℕ ↦ (reducedCompanionMatrix Abar Adbar τ ^ k) *ᵥ
        reducedHistoryVec τ x 0) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hSchur)
    have hcoord : ∀ i : n, Filter.Tendsto (fun k : ℕ ↦ x k i) Filter.atTop (nhds 0) := fun i ↦ by
      refine ((tendsto_pi_nhds.mp hvec) (0, i)).congr fun k ↦ ?_
      simpa using (congrFun (reducedHistoryVec_eq_pow_mulVec_of_isReducedTrajectory hTraj k)
        (0, i)).symm
    have hsum : ∀ s : Finset n, Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ s, ‖x k i‖ ^ 2)
        Filter.atTop (nhds 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simpa [Finset.sum_insert ha] using ((hcoord a).norm.pow 2).add ih
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hsum Finset.univ)
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by change √(∑ i : n, ‖x k i‖ ^ 2) = ‖x k‖; rw [EuclideanSpace.norm_eq]
  · intro hconv; rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun p1 ↦ tendsto_pi_nhds.mpr fun p2 ↦ ?_
    simp only [Matrix.zero_apply]
    let x := trajectoryFromHistory τ Abar Adbar (Pi.single p2 (1 : ℝ))
    have hxlim := hconv x (trajectoryFromHistory_isReduced τ Abar Adbar Dbar (Pi.single p2 (1 : ℝ)))
    have hcoord : Filter.Tendsto (fun k : ℕ ↦ x k p1.2) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ PiLp.norm_apply_le (x k) p1.2) (tendsto_zero_iff_norm_tendsto_zero.mp hxlim))
    have hp : p1.1.1 ≤ τ := Nat.lt_succ_iff.mp p1.1.2
    have hlag : Filter.Tendsto (fun k : ℕ ↦ x (k + τ - p1.1.1 : ℕ) p1.2) Filter.atTop (nhds 0) :=
      (hcoord.comp (Filter.tendsto_add_atTop_nat (τ - p1.1.1))).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [show k + (τ - p1.1.1) = k + τ - p1.1.1 by omega]
    rw [← Filter.tendsto_add_atTop_iff_nat τ]; refine hlag.congr fun k ↦ ?_
    have hshift_eq : ((k + τ : ℕ) : ℤ) - (p1.1.1 : ℤ) = ((k + τ - p1.1.1 : ℕ) : ℤ) := by omega
    have hentry := congrFun
      (trajectoryFromHistory_succ τ Abar Adbar (Pi.single p2 (1 : ℝ)) (k + τ)) p1
    rw [reducedHistoryVec_apply, hshift_eq] at hentry; rw [hentry, Matrix.mulVec_single]; simp

/-- **Proposition 6.1 (direct equivalence)**: every unforced reduced trajectory satisfies
$x(k) \to 0$ as $k \to \infty$ iff every root $z \in \mathbb{C}$ of
$\det(z^{\tau+1} I_n - z^\tau \bar{A} - \bar{A}_d) = 0$ satisfies $\|z\| < 1$. -/
theorem isReducedTrajectory_zero_tendsto_zero_iff_charMatrixPoly {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (τ : ℕ) :
    (∀ x : ℤ → EuclideanSpace ℝ n, IsReducedTrajectory Abar Adbar Dbar τ x 0 →
        Filter.Tendsto (fun k : ℕ ↦ x k) Filter.atTop (nhds 0)) ↔
      (∀ z : ℂ, (charMatrixPoly Abar Adbar τ z).det = 0 → ‖z‖ < 1) :=
  (isSchurStable_reducedCompanionMatrix_iff_forall_tendsto_zero Abar Adbar Dbar τ).symm.trans
    (isSchurStable_reducedCompanionMatrix_iff_charMatrixPoly Abar Adbar τ)

end SpectralEquivalences

/-! ### 2. Algebraic Invariance of the Output Map (`Proposition 6.3`, `Remark 6.4`, `Erratum 6`) -/

section OutputInvariance

private lemma mul_slidingProj_eq_zero_local {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] {BP : Matrix n m R} {C : Matrix m n R}
    (hAdm : IsAdmissibleDeformation BP C) : C * slidingProj BP C = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hAdm)
  rw [slidingProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- **Proposition 6.3(i) and Remark 6.4**: under `IsAdmissibleDeformation BP C` alone (without
`\eqref{eq:commute}`), $C \bar{A} = 0$, $C \bar{A}_d = 0$, $\mathrm{im}(\bar{A}),
\mathrm{im}(\bar{A}_d) \subseteq \ker(C)$, and $\Pi B_P = 0$. -/
theorem reducedDynamics_output_invariance {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] {BP : Matrix n m R} {C : Matrix m n R}
    (hAdm : IsAdmissibleDeformation BP C) (AP AdP : Matrix n n R) :
    C * reducedA BP C AP = 0 ∧ C * reducedAd BP C AdP = 0 ∧
      LinearMap.range (Matrix.mulVecLin (reducedA BP C AP)) ≤ LinearMap.ker (Matrix.mulVecLin C) ∧
      LinearMap.range (Matrix.mulVecLin (reducedAd BP C AdP)) ≤
        LinearMap.ker (Matrix.mulVecLin C) ∧ slidingProj BP C * BP = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hAdm)
  have hCA : C * reducedA BP C AP = 0 := by
    rw [reducedA_def, ← Matrix.mul_assoc, mul_slidingProj_eq_zero_local hAdm, Matrix.zero_mul]
  have hCAd : C * reducedAd BP C AdP = 0 := by
    rw [reducedAd_def, ← Matrix.mul_assoc, mul_slidingProj_eq_zero_local hAdm, Matrix.zero_mul]
  refine ⟨hCA, hCAd, ?_, ?_, ?_⟩
  · rintro y ⟨v, rfl⟩; change C *ᵥ (reducedA BP C AP *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hCA, Matrix.zero_mulVec]
  · rintro y ⟨v, rfl⟩; change C *ᵥ (reducedAd BP C AdP *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hCAd, Matrix.zero_mulVec]
  · calc slidingProj BP C * BP = BP - BP * ((C * BP)⁻¹ * (C * BP)) := by
            rw [slidingProj_def, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, sub_self]

/-- **Proposition 6.3(ii)(a)**: for scalar scaling $P(X) = -\lambda X$, $C P(M) = P(C M)$ holds
universally for all $C, M \in M_n(R)$ without constraint on $C$. -/
theorem scalarRBOp_mul_comm {n R : Type*} [Fintype n] [CommRing R]
    (lam : R) (C M : Matrix n n R) :
    C * scalarRBOp R (Matrix n n R) lam M = scalarRBOp R (Matrix n n R) lam (C * M) := by
  rw [scalarRBOp_apply, scalarRBOp_apply, Matrix.mul_neg, Matrix.mul_smul]

/-- **Erratum 6 sharp characterization 1**: $C(\mathcal{A}_-) \subseteq \mathcal{A}_-$ iff $C$
is lower triangular (`C.IsLowerTriangular`). -/
theorem mul_mem_ker_upperTriMatrixProj_iff {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]
    (C : Matrix n n R) :
    (∀ M ∈ LinearMap.ker (upperTriMatrixProj n R),
        C * M ∈ LinearMap.ker (upperTriMatrixProj n R)) ↔ C.IsLowerTriangular := by
  classical
  constructor
  · intro hker i k hik
    let M : Matrix n n R := Matrix.single k i 1
    have hM : M ∈ LinearMap.ker (upperTriMatrixProj n R) := by
      rw [LinearMap.mem_ker]; ext a b
      simp only [upperTriMatrixProj_apply, Matrix.zero_apply, ite_eq_right_iff]
      intro hab; dsimp only [M]; rw [Matrix.single_apply]; split_ifs with h
      · exact absurd (h.1 ▸ h.2 ▸ hab) (not_le.mpr hik)
      · rfl
    have h0 := congrArg (fun X : Matrix n n R ↦ X i i) (LinearMap.mem_ker.mp (hker M hM))
    simp only [upperTriMatrixProj_apply, le_refl, ↓reduceIte, Matrix.zero_apply] at h0
    have hentry : (C * M) i i = C i k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [M]
      · intro r _ hr; simp [M, hr.symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rwa [hentry] at h0
  · intro hC M hM; rw [LinearMap.mem_ker] at hM ⊢; ext i j
    simp only [upperTriMatrixProj_apply, Matrix.zero_apply]; split_ifs with hij
    · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i < k
      · rw [hC (OrderDual.toDual_lt_toDual.mpr hik), zero_mul]
      · have hMkj : M k j = 0 := by
          simpa [upperTriMatrixProj_apply, (not_lt.mp hik).trans hij] using
            congrFun (congrFun hM k) j
        rw [hMkj, mul_zero]
    · rfl

/-- **Erratum 6 sharp characterization 2**: $C(\mathcal{A}_+) \subseteq \mathcal{A}_+$ iff $C$
is upper triangular (`C.IsUpperTriangular`). -/
theorem mul_mem_range_upperTriMatrixProj_iff {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]
    (C : Matrix n n R) :
    (∀ M ∈ LinearMap.range (upperTriMatrixProj n R),
        C * M ∈ LinearMap.range (upperTriMatrixProj n R)) ↔ C.IsUpperTriangular := by
  classical
  have mem_range_iff : ∀ X : Matrix n n R,
      X ∈ LinearMap.range (upperTriMatrixProj n R) ↔ X.IsUpperTriangular := fun X ↦
    ⟨fun ⟨Y, hY⟩ i j hij ↦ by
        have hij' : ¬ i ≤ j := not_le.mpr hij
        simpa [upperTriMatrixProj_apply, hij'] using (congrFun (congrFun hY i) j).symm,
      fun hX ↦ ⟨X, by
        ext i j; simp only [upperTriMatrixProj_apply]
        split_ifs with h <;> [rfl; exact (hX (not_le.mp h)).symm]⟩⟩
  constructor
  · intro hrange i j hij; let M : Matrix n n R := Matrix.single j j 1
    have hM_tri : M.IsUpperTriangular := fun a b hab ↦ by
      dsimp only [M]; rw [Matrix.single_apply]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact absurd hab (lt_irrefl _)
      · rfl
    have h0 := ((mem_range_iff _).mp (hrange M ((mem_range_iff M).mpr hM_tri))) hij
    have hentry : (C * M) i j = C i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [M]
      · intro k _ hk; simp [M, hk.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rwa [hentry] at h0
  · intro hC M hM; exact (mem_range_iff _).mpr (hC.mul ((mem_range_iff M).mp hM))

/-- **Erratum 6 sharp characterization 3 (global commutation)**: $C P_+(M) = P_+(C M)$ holds for
all $M \in M_n(R)$ iff $C$ is diagonal (`C.IsDiag`). -/
theorem mul_comm_upperTriMatrixProj_iff_isDiag {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]
    (C : Matrix n n R) :
    (∀ M : Matrix n n R, C * upperTriMatrixProj n R M = upperTriMatrixProj n R (C * M)) ↔
      C.IsDiag := by
  constructor
  · intro hcomm
    have hlow : C.IsLowerTriangular := (mul_mem_ker_upperTriMatrixProj_iff C).mp fun M hM ↦ by
      rw [LinearMap.mem_ker] at hM ⊢; rw [← hcomm M, hM, Matrix.mul_zero]
    have hupp : C.IsUpperTriangular := (mul_mem_range_upperTriMatrixProj_iff C).mp fun M hM ↦ by
      rcases hM with ⟨X, rfl⟩; refine ⟨C * upperTriMatrixProj n R X, ?_⟩
      rw [← hcomm (upperTriMatrixProj n R X)]; congr 1
      ext i j; simp only [upperTriMatrixProj_apply]; split_ifs <;> rfl
    intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlow (OrderDual.toDual_lt_toDual.mpr hlt)
    · exact hupp hgt
  · intro hdiag M; ext i j
    have hrow : ∀ X : Matrix n n R, (C * X) i j = C i i * X i j := fun X ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hk; rw [hdiag hk.symm, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [upperTriMatrixProj_apply, hrow]; split_ifs <;> simp

/-- Entrywise form of `mul_comm_upperTriMatrixProj_iff_isDiag`. -/
theorem mul_comm_upperTriMatrixProj_iff_forall_ne {n R : Type*} [Fintype n] [LinearOrder n]
    [Ring R] (C : Matrix n n R) :
    (∀ M : Matrix n n R, C * upperTriMatrixProj n R M = upperTriMatrixProj n R (C * M)) ↔
      ∀ i j : n, i ≠ j → C i j = 0 :=
  mul_comm_upperTriMatrixProj_iff_isDiag C

/-- **Erratum 6 sharp characterization 4 (subspace commutation)**:
$C P_+(M) = P_+(C M)$ holds for all $M \in \mathrm{span}_R\{A, A_d\}$ iff it holds on $A$ and $A_d$.
-/
theorem mul_comm_span_upperTriMatrixProj_iff {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    (C A Ad : Matrix n n R) :
    (∀ M ∈ Submodule.span R ({A, Ad} : Set (Matrix n n R)),
        C * upperTriMatrixProj n R M = upperTriMatrixProj n R (C * M)) ↔
      C * upperTriMatrixProj n R A = upperTriMatrixProj n R (C * A) ∧
        C * upperTriMatrixProj n R Ad = upperTriMatrixProj n R (C * Ad) := by
  constructor
  · intro h; exact ⟨h A (Submodule.subset_span (Set.mem_insert A _)),
      h Ad (Submodule.subset_span (Set.mem_insert_of_mem A (Set.mem_singleton Ad)))⟩
  · rintro ⟨hA, hAd⟩ M hM
    refine Submodule.span_induction ?_ (by simp) (fun X Y _ _ hX hY ↦ by
        rw [map_add, Matrix.mul_add, Matrix.mul_add, map_add, hX, hY])
      (fun r X _ hX ↦ by rw [map_smul, Matrix.mul_smul, Matrix.mul_smul, map_smul, hX]) hM
    rintro X (rfl | rfl) <;> assumption

private lemma upperTriMatrixProj_one_fin_two : upperTriMatrixProj (Fin 2) ℂ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Erratum 6 Counterexample 6a**: $C = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ is upper
triangular and admissible for $B = I_2$, yet $C(A) \notin \mathcal{A}_-$ and
$C P_+(A) \ne P_+(C A)$ for $A = e_{21} \in \mathcal{A}_-$. -/
theorem erratum6_upperTri_not_sufficient_witness :
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let Ad : Matrix (Fin 2) (Fin 2) ℂ := 0
    C.IsUpperTriangular ∧ IsAdmissibleDeformation (upperTriMatrixProj (Fin 2) ℂ B) C ∧
      A ∈ Submodule.span ℂ ({A, Ad} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A ∈ LinearMap.ker (upperTriMatrixProj (Fin 2) ℂ) ∧
      C * A ∉ LinearMap.ker (upperTriMatrixProj (Fin 2) ℂ) ∧
      C * upperTriMatrixProj (Fin 2) ℂ A ≠ upperTriMatrixProj (Fin 2) ℂ (C * A) := by
  intro C B A Ad
  have hA_ker : A ∈ LinearMap.ker (upperTriMatrixProj (Fin 2) ℂ) := by
    rw [LinearMap.mem_ker]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hCA_00 : upperTriMatrixProj (Fin 2) ℂ (C * A) 0 0 = 1 := by
    simp only [upperTriMatrixProj_apply, le_refl, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]
    simp [C, A]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [C],
    by rw [isAdmissibleDeformation_iff, show B = 1 from rfl, upperTriMatrixProj_one_fin_two,
      Matrix.mul_one, Matrix.isUnit_iff_isUnit_det]; simp [C, Matrix.det_fin_two],
    Submodule.subset_span (Set.mem_insert A _), hA_ker, ?_, ?_⟩
  · intro hmem
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (LinearMap.mem_ker.mp hmem)
    rw [hCA_00, Matrix.zero_apply] at h0; exact one_ne_zero h0
  · intro heq; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    rw [LinearMap.mem_ker.mp hA_ker, Matrix.mul_zero, Matrix.zero_apply, hCA_00] at h0
    exact zero_ne_one h0

/-- **Erratum 6 Counterexample 6b**: $C = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ is
admissible for $B = I_2$ and maps $\mathcal{A}_-$ into $\mathcal{A}_-$, yet for $A = I_2$ we have
$C P_+(A) \ne P_+(C A)$. -/
theorem erratum6_ker_invariance_not_sufficient_witness :
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Ad : Matrix (Fin 2) (Fin 2) ℂ := 0
    IsAdmissibleDeformation (upperTriMatrixProj (Fin 2) ℂ B) C ∧
      (∀ M ∈ LinearMap.ker (upperTriMatrixProj (Fin 2) ℂ),
        C * M ∈ LinearMap.ker (upperTriMatrixProj (Fin 2) ℂ)) ∧
      A ∈ Submodule.span ℂ ({A, Ad} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      C * upperTriMatrixProj (Fin 2) ℂ A ≠ upperTriMatrixProj (Fin 2) ℂ (C * A) := by
  intro C B A Ad
  have hC_low : C.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp_all [C]
  refine ⟨by rw [isAdmissibleDeformation_iff, show B = 1 from rfl, upperTriMatrixProj_one_fin_two,
      Matrix.mul_one, Matrix.isUnit_iff_isUnit_det]; simp [C, Matrix.det_fin_two],
    (mul_mem_ker_upperTriMatrixProj_iff C).mpr hC_low,
    Submodule.subset_span (Set.mem_insert A _), fun heq ↦ ?_⟩
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) heq
  rw [show A = 1 from rfl, upperTriMatrixProj_one_fin_two] at h10; simp [C] at h10

end OutputInvariance

/-! ### 3. Lie Compatibility of Reduced Dynamics (`Proposition 6.5`, `Remarks 6.6–6.7`) -/

section LieCompatibility

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Proposition 6.5 (closure part)**: if $A, A_d \in \mathfrak{g}$,
$P(\mathfrak{g}) \subseteq \mathfrak{g}$, and $\Pi(\mathfrak{g}) \subseteq \mathfrak{g}$, then
$\bar{A}, \bar{A}_d \in \mathfrak{g}$. -/
theorem reduced_mem_lieSubalgebra {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : LieSubalgebra R (Matrix n n R)) (P : Matrix n n R →ₗ[R] Matrix n n R)
    {A Ad B C : Matrix n n R} (hA : A ∈ g) (hAd : Ad ∈ g)
    (hP_g : ∀ X ∈ g, P X ∈ g) (hPi_g : ∀ X ∈ g, slidingProj (P B) C * X ∈ g) :
    reducedA (P B) C (P A) ∈ g ∧ reducedAd (P B) C (P Ad) ∈ g := by
  rw [reducedA_def, reducedAd_def]; exact ⟨hPi_g (P A) (hP_g A hA), hPi_g (P Ad) (hP_g Ad hAd)⟩

/-- **Proposition 6.5 (sufficient condition for $\Pi$-invariance, line 1724)**: if left
multiplication by $B_P$ and $(C B_P)^{-1} C$ both preserve $\mathfrak{g}$, then left
multiplication by $\Pi$ preserves $\mathfrak{g}$. -/
theorem slidingProj_mul_mem_lieSubalgebra_of_mul_mem {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (g : LieSubalgebra R (Matrix n n R)) (BP C : Matrix n n R)
    (hBP : ∀ X ∈ g, BP * X ∈ g) (hCB : ∀ X ∈ g, ((C * BP)⁻¹ * C) * X ∈ g) :
    ∀ X ∈ g, slidingProj BP C * X ∈ g := fun X hX ↦ by
  rw [show slidingProj BP C * X = X - BP * (((C * BP)⁻¹ * C) * X) by
    rw [slidingProj_def, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]]
  exact g.sub_mem hX (hBP _ (hCB X hX))

/-- **Proposition 6.5 (full statement with adjoint orbit intertwining)**: under
$P(\mathfrak{g}) \subseteq \mathfrak{g}$, $\Pi(\mathfrak{g}) \subseteq \mathfrak{g}$, and
`\eqref{eq:lie_hyp}`, both reduced matrices stay in $\mathfrak{g}$ and $P$ intertwines adjoint
orbits of $A$ and $A_d$. -/
theorem lie_compat_and_orbit_intertwining {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : LieSubalgebra R (Matrix n n R)) (P : Matrix n n R →ₗ[R] Matrix n n R)
    {A Ad B C : Matrix n n R} (hA : A ∈ g) (hAd : Ad ∈ g)
    (hP_g : ∀ X ∈ g, P X ∈ g) (hPi_g : ∀ X ∈ g, slidingProj (P B) C * X ∈ g)
    (h_lie : ∀ X ∈ g, ∀ Y ∈ g, P ⁅X, Y⁆ = ⁅X, P Y⁆) :
    (reducedA (P B) C (P A) ∈ g ∧ reducedAd (P B) C (P Ad) ∈ g) ∧
      (∀ X ∈ g, P ⁅X, A⁆ = ⁅X, P A⁆ ∧ P ⁅X, Ad⁆ = ⁅X, P Ad⁆ ∧
        ⁅X, P A⁆ ∈ g ∧ ⁅X, P Ad⁆ ∈ g) :=
  ⟨reduced_mem_lieSubalgebra g P hA hAd hP_g hPi_g,
    fun X hX ↦ ⟨h_lie X hX A hA, h_lie X hX Ad hAd,
      g.lie_mem hX (hP_g A hA), g.lie_mem hX (hP_g Ad hAd)⟩⟩

/-- **Remarks 6.6 and 6.7** for scalar
scaling $P(X) = -\lambda X$. -/
theorem scalarRBOp_lie_compat_and_separation {n : Type*} [Fintype n] [DecidableEq n]
    (g : LieSubalgebra ℂ (Matrix n n ℂ)) (lam : ℂ) :
    let P := scalarRBOp ℂ (Matrix n n ℂ) lam
    (∀ X Y : Matrix n n ℂ, rbBracket lam P X Y = -(lam • ⁅X, Y⁆)) ∧
      (∀ X Y : Matrix n n ℂ, P ⁅X, Y⁆ = ⁅X, P Y⁆) ∧ (∀ X ∈ g, P X ∈ g) ∧
      (∀ B C : Matrix n n ℂ, IsAdmissibleDeformation (P B) C →
        slidingProj (P B) C = 0 ∧ ∀ X ∈ g, slidingProj (P B) C * X ∈ g) := by
  intro P; refine ⟨fun X Y ↦ ?_, fun X Y ↦ ?_, fun X hX ↦ ?_, fun B C hAdm ↦ ?_⟩
  · simp only [P, rbBracket_def, scalarRBOp_apply, Ring.lie_def, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
  · rw [scalarRBOp_apply, scalarRBOp_apply, Ring.lie_def, Ring.lie_def, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, sub_neg_eq_add, neg_sub,
      sub_eq_add_neg, add_comm]
  · rw [scalarRBOp_apply]; exact g.neg_mem (g.smul_mem lam hX)
  · have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hAdm)
    have hCdet : IsUnit C.det := (IsUnit.mul_iff.mp (by rwa [Matrix.det_mul] at hdet)).1
    have hPi : slidingProj (P B) C = 0 := by
      calc slidingProj (P B) C = (C⁻¹ * C) * slidingProj (P B) C := by
            rw [Matrix.nonsing_inv_mul _ hCdet, Matrix.one_mul]
        _ = C⁻¹ * (C * slidingProj (P B) C) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [mul_slidingProj_eq_zero_local hAdm, Matrix.mul_zero]
    exact ⟨hPi, fun X _ ↦ by rw [hPi, Matrix.zero_mul]; exact g.zero_mem⟩

/-- **Remark 6.7** separation counterexample for $P_+$ on
$M_2(\mathbb{C})$: `upperTriMatrixProj (Fin 2) ℂ` is a weight-$-1$ Rota–Baxter operator, yet
right-adjoint commutativity `\eqref{eq:lie_hyp}` fails at $X = e_{12}$, $Y = e_{21}$. -/
theorem upperTriMatrixProj_lie_separation_witness :
    let P := upperTriMatrixProj (Fin 2) ℂ
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    IsRotaBaxterOperator (-1 : ℂ) P ∧
      P ⁅X, Y⁆ = Matrix.single 0 0 1 - Matrix.single 1 1 1 ∧
      ⁅X, P Y⁆ = 0 ∧ P ⁅X, Y⁆ ≠ ⁅X, P Y⁆ := by
  intro P X Y
  have hRB : IsRotaBaxterOperator (-1 : ℂ) P := by
    rw [isRotaBaxterOperator_iff]; intro A B; ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hL : P ⁅X, Y⁆ = Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, X, Y, Ring.lie_def]
  have hR : ⁅X, P Y⁆ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, X, Y, Ring.lie_def]
  refine ⟨hRB, hL, hR, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  rw [hL, hR] at h00; simp at h00

end LieCompatibility

end Papers.arxiv_2605_08126
