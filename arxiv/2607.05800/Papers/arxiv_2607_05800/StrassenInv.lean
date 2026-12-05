module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.Preconditioner
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Padded Matrix Multiplication and Preconditioned Strassen Matrix Inversion

This module provides fast matrix primitives in `FreeM (FieldOpQuery F)` parameterized by
`HasMatMulBound F ω c` (`ω ≥ 2`, `c ≥ 1`):

- `matMulPadFastM`: rectangular `m × k` by `k × n` matrix multiplication padded to
  `d = max m (max k n)` in at most `c * d ^ ω` field operations.
- `schurInvM`: deterministic recursive block-Schur matrix inversion in at most `16 * c * s ^ ω`
  field operations, guaranteed to return `some A⁻¹` whenever all leading principal minors of `A`
  are nonzero, and always sound (`some B → A * B = 1`).
- `strassenInvM`: Las Vegas Beneš-preconditioned fast inversion of any nonsingular `s × s` matrix
  in at most `20 * c * s ^ ω + 12 * s ^ 2 * Nat.clog 2 s` field operations with failure probability
  at most `6 * s * (s + 1) * Nat.clog 2 s / |F|`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Padded rectangular fast matrix multiplication -/

/-- Pad an `m × n` matrix with zeros to a `d × d` matrix (for `m ≤ d`, `n ≤ d`). -/
def padSquare {R : Type*} [Zero R] {m n d : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Extract the top-left `m × n` submatrix from a `d × d` matrix (for `m ≤ d`, `n ≤ d`). -/
def unpadRect {R : Type*} {m n d : ℕ} (hm : m ≤ d) (hn : n ≤ d)
    (M : Matrix (Fin d) (Fin d) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

/-- Multiply rectangular matrices `A ∈ F^{m × k}`, `B ∈ F^{k × n}` by padding to square dimension
`d = max m (max k n)` and invoking `matMulFastM`. -/
noncomputable def matMulPadFastM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F) := do
  let d := max m (max k n)
  let P ← matMulFastM hmm (padSquare (d := d) A) (padSquare (d := d) B)
  pure (unpadRect (le_max_left m _) ((le_max_right k n).trans (le_max_right m _)) P)

/-- `matMulPadFastM` evaluates to `A * B`. -/
theorem eval_matMulPadFastM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    (matMulPadFastM hmm A B).eval fieldOpOracle = A * B := by
  let d := max m (max k n)
  have hk : k ≤ d := (le_max_left k n).trans (le_max_right m _)
  ext i j
  simp only [matMulPadFastM, eval_bind, eval_pure, eval_matMulFastM, unpadRect, Matrix.of_apply,
    Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
    fun l : Fin k => (⟨l.1, by omega⟩ : Fin d)))]
  · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [padSquare, Matrix.of_apply, dite_eq_left i.2, dite_eq_left l.2, dite_eq_left j.2]
  · intro l _ hln
    have hlge : ¬ l.1 < k := fun hlt =>
      hln (Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [padSquare, Matrix.of_apply, dite_eq_left i.2, dite_eq_right hlge, zero_mul]

/-- `matMulPadFastM` uses at most `c * (max m (max k n)) ^ ω` field operations whenever
`1 ≤ max m (max k n)`. -/
theorem countQueries_matMulPadFastM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m k n : ℕ} (hd : 1 ≤ max m (max k n))
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    ((matMulPadFastM hmm A B).countQueries fieldOpOracle : ℝ) ≤
      c * ((max m (max k n) : ℕ) : ℝ) ^ ω := by
  simpa only [matMulPadFastM, countQueries_eq_cost_one, cost_bind, cost_pure, add_zero] using
    countQueries_matMulFastM_le hmm hd (padSquare (d := max m (max k n)) A)
      (padSquare (d := max m (max k n)) B)

/-! ### Deterministic recursive block-Schur matrix inversion -/

private def splitEquiv (s : ℕ) : Fin (s / 2) ⊕ Fin (s - s / 2) ≃ Fin s :=
  finSumFinEquiv.trans (finCongr (by omega : s / 2 + (s - s / 2) = s))

private theorem splitEquiv_inl_val (s : ℕ) (i : Fin (s / 2)) :
    (splitEquiv s (Sum.inl i)).1 = i.1 := by
  simp [splitEquiv]

private theorem splitEquiv_inr_val (s : ℕ) (j : Fin (s - s / 2)) :
    (splitEquiv s (Sum.inr j)).1 = s / 2 + j.1 := by
  simp [splitEquiv]

/-- Deterministic recursive block-Schur inversion in `FreeM (FieldOpQuery F)`. Returns `some B`
with `A * B = 1` whenever every recursively encountered pivot block is invertible (in particular,
whenever all leading principal minors of `A` are nonzero). -/
noncomputable def schurInvM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) :
    (s : ℕ) → Matrix (Fin s) (Fin s) F → FreeM (FieldOpQuery F) (Option (Matrix (Fin s) (Fin s) F))
  | 0, _ => pure (some 1)
  | 1, A => do
      let z ← isZeroM (A 0 0)
      if z then pure none
      else
        let inv ← invM (A 0 0)
        pure (some (Matrix.of fun _ _ => inv))
  | s + 2, A => do
      let n := s + 2
      let k₁ := n / 2
      let k₂ := n - k₁
      let e := splitEquiv n
      let A₁₁ : Matrix (Fin k₁) (Fin k₁) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
      let A₁₂ : Matrix (Fin k₁) (Fin k₂) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
      let A₂₁ : Matrix (Fin k₂) (Fin k₁) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
      let A₂₂ : Matrix (Fin k₂) (Fin k₂) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
      let o₁ ← schurInvM hmm k₁ A₁₁
      match o₁ with
      | none => pure none
      | some B₁₁ =>
          let M₁ ← matMulPadFastM hmm A₂₁ B₁₁
          let M₂ ← matMulPadFastM hmm M₁ A₁₂
          let S ← matSubM A₂₂ M₂
          let o₂ ← schurInvM hmm k₂ S
          match o₂ with
          | none => pure none
          | some B₂₂ =>
              let M₃ ← matMulPadFastM hmm B₁₁ A₁₂
              let C₁₂ ← matMulPadFastM hmm M₃ B₂₂
              let B₁₂ ← matNegM C₁₂
              let C₂₁ ← matMulPadFastM hmm B₂₂ M₁
              let B₂₁ ← matNegM C₂₁
              let M₄ ← matMulPadFastM hmm B₁₂ M₁
              let B₁₁' ← matSubM B₁₁ M₄
              let Bblk := Matrix.fromBlocks B₁₁' B₁₂ B₂₁ B₂₂
              pure (some (Bblk.submatrix e.symm e.symm))
termination_by s => s
decreasing_by
  all_goals omega

/-- Unconditional soundness of `schurInvM`: if it returns `some B`, then `A * B = 1`. -/
theorem schurInvM_sound {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) :
    ∀ (s : ℕ) (A B : Matrix (Fin s) (Fin s) F),
      (schurInvM hmm s A).eval fieldOpOracle = some B → A * B = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      match s with
      | 0 =>
          intro A B _
          ext i; exact Fin.elim0 i
      | 1 =>
          intro A B hB
          unfold schurInvM at hB
          simp only [eval_bind, eval_isZeroM] at hB
          by_cases hz : A 0 0 = 0
          · simp [hz] at hB
          · simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte, eval_bind, eval_invM,
              eval_pure, Option.some.injEq] at hB
            subst hB
            ext i j
            fin_cases i; fin_cases j
            simp [Matrix.mul_apply, mul_inv_cancel₀ hz]
      | s' + 2 =>
          intro A B hB
          let n := s' + 2
          let k₁ := n / 2
          let k₂ := n - k₁
          let e := splitEquiv n
          let A₁₁ : Matrix (Fin k₁) (Fin k₁) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
          let A₁₂ : Matrix (Fin k₁) (Fin k₂) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
          let A₂₁ : Matrix (Fin k₂) (Fin k₁) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
          let A₂₂ : Matrix (Fin k₂) (Fin k₂) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
          rw [schurInvM] at hB
          simp only [eval_bind] at hB
          cases h₁ : (schurInvM hmm k₁ A₁₁).eval fieldOpOracle with
          | none =>
              rw [h₁] at hB; simp at hB
          | some B₁₁ =>
              rw [h₁] at hB
              simp only [eval_bind, eval_matMulPadFastM, eval_matSubM] at hB
              have hAB₁₁ : A₁₁ * B₁₁ = 1 := ih k₁ (by omega) A₁₁ B₁₁ h₁
              set S := A₂₂ - A₂₁ * B₁₁ * A₁₂
              cases h₂ : (schurInvM hmm k₂ S).eval fieldOpOracle with
              | none =>
                  rw [h₂] at hB; simp at hB
              | some B₂₂ =>
                  rw [h₂] at hB
                  simp only [eval_bind, eval_matMulPadFastM, eval_matNegM, eval_matSubM,
                    eval_pure, Option.some.injEq] at hB
                  have hSB₂₂ : S * B₂₂ = 1 := ih k₂ (by omega) S B₂₂ h₂
                  subst hB
                  have hA_eq : A = (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).submatrix e.symm e.symm := by
                    ext r c
                    obtain ⟨x, rfl⟩ := e.surjective r
                    obtain ⟨y, rfl⟩ := e.surjective c
                    rcases x with i | i <;> rcases y with j | j <;>
                      simp [A₁₁, A₁₂, A₂₁, A₂₂]
                  set B₁₂ := -(B₁₁ * A₁₂ * B₂₂)
                  set B₂₁ := -(B₂₂ * (A₂₁ * B₁₁))
                  set B₁₁' := B₁₁ - B₁₂ * (A₂₁ * B₁₁)
                  have hblk : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
                      Matrix.fromBlocks B₁₁' B₁₂ B₂₁ B₂₂ = 1 := by
                    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
                    congr 1
                    · -- `A₁₁ * B₁₁' + A₁₂ * B₂₁ = 1`
                      have h1 : A₁₁ * B₁₁' = 1 + A₁₂ * B₂₂ * (A₂₁ * B₁₁) := by
                        simp only [B₁₁', B₁₂, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_add, hAB₁₁]
                        congr 1
                        calc A₁₁ * (B₁₁ * A₁₂ * B₂₂ * (A₂₁ * B₁₁))
                            = (A₁₁ * B₁₁) * A₁₂ * B₂₂ * (A₂₁ * B₁₁) := by
                                simp only [Matrix.mul_assoc]
                          _ = A₁₂ * B₂₂ * (A₂₁ * B₁₁) := by rw [hAB₁₁, Matrix.one_mul]
                      have h2 : A₁₂ * B₂₁ = -(A₁₂ * B₂₂ * (A₂₁ * B₁₁)) := by
                        simp only [B₂₁, Matrix.mul_neg, Matrix.mul_assoc]
                      rw [h1, h2, add_neg_cancel_right]
                    · -- `A₁₁ * B₁₂ + A₁₂ * B₂₂ = 0`
                      have h1 : A₁₁ * B₁₂ = -(A₁₂ * B₂₂) := by
                        simp only [B₁₂, Matrix.mul_neg]
                        congr 1
                        calc A₁₁ * (B₁₁ * A₁₂ * B₂₂)
                            = (A₁₁ * B₁₁) * (A₁₂ * B₂₂) := by simp only [Matrix.mul_assoc]
                          _ = A₁₂ * B₂₂ := by rw [hAB₁₁, Matrix.one_mul]
                      rw [h1, neg_add_cancel]
                    · -- `A₂₁ * B₁₁' + A₂₂ * B₂₁ = 0`
                      have h1 : A₂₁ * B₁₁' + A₂₂ * B₂₁ =
                          (1 - S * B₂₂) * (A₂₁ * B₁₁) := by
                        simp only [B₁₁', B₁₂, B₂₁, S, Matrix.sub_mul, Matrix.mul_neg,
                          Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_add, Matrix.one_mul,
                          Matrix.mul_assoc]
                        abel
                      rw [h1, hSB₂₂, sub_self, Matrix.zero_mul]
                    · -- `A₂₁ * B₁₂ + A₂₂ * B₂₂ = 1`
                      have h1 : A₂₁ * B₁₂ + A₂₂ * B₂₂ = S * B₂₂ := by
                        simp only [B₁₂, S, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
                        abel
                      rw [h1, hSB₂₂]
                  rw [hA_eq]
                  have hsub_mul : ∀ (P Q : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) F),
                      P.submatrix e.symm e.symm * Q.submatrix e.symm e.symm =
                        (P * Q).submatrix e.symm e.symm := fun P Q => by
                    ext r c
                    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
                    exact e.symm.sum_comp fun w => P (e.symm r) w * Q w (e.symm c)
                  rw [hsub_mul, hblk]
                  ext r c
                  simp [Matrix.one_apply]

/-- Completeness of `schurInvM`: if every leading `r × r` principal minor of `A` is nonzero
(`r ≤ s`), then `schurInvM` succeeds and returns `some A⁻¹`. -/
theorem schurInvM_complete {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) :
    ∀ (s : ℕ) (A : Matrix (Fin s) (Fin s) F),
      (∀ (r : ℕ) (hr : r ≤ s), (leadingBlock r hr A).det ≠ 0) →
      (schurInvM hmm s A).eval fieldOpOracle = some A⁻¹ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro A hall
      have hA_unit : IsUnit A := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        have hfull : leadingBlock s le_rfl A = A := by ext i j; simp
        rw [← hfull]; exact hall s le_rfl
      suffices hex : ∃ B, (schurInvM hmm s A).eval fieldOpOracle = some B by
        obtain ⟨B, hB⟩ := hex
        have hAB : A * B = 1 := schurInvM_sound hmm s A B hB
        have hBeq : B = A⁻¹ := by
          calc B = 1 * B := (Matrix.one_mul B).symm
            _ = (A⁻¹ * A) * B := by
                rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)]
            _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
            _ = A⁻¹ := by rw [hAB, Matrix.mul_one]
        rwa [hBeq] at hB
      match s with
      | 0 => exact ⟨1, by simp [schurInvM]⟩
      | 1 =>
          have h00 : A 0 0 ≠ 0 := by
            have h1 := hall 1 le_rfl
            have hdet : (leadingBlock 1 le_rfl A).det = A 0 0 := by
              simp [Matrix.det_unique]
            rwa [hdet] at h1
          refine ⟨Matrix.of fun _ _ => (A 0 0)⁻¹, ?_⟩
          unfold schurInvM
          simp [decide_eq_false h00]
      | s' + 2 =>
          let n := s' + 2
          let k₁ := n / 2
          let k₂ := n - k₁
          let e := splitEquiv n
          let A₁₁ : Matrix (Fin k₁) (Fin k₁) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
          let A₁₂ : Matrix (Fin k₁) (Fin k₂) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
          let A₂₁ : Matrix (Fin k₂) (Fin k₁) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
          let A₂₂ : Matrix (Fin k₂) (Fin k₂) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
          have hA₁₁_all : ∀ (r : ℕ) (hr : r ≤ k₁), (leadingBlock r hr A₁₁).det ≠ 0 := by
            intro r hr
            have heq : leadingBlock r hr A₁₁ = leadingBlock r (by omega) A := by
              ext i j
              simp only [leadingBlock_apply, A₁₁, Matrix.submatrix_apply, Function.comp_apply]
              congr 1
            rw [heq]; exact hall r (by omega)
          have h₁ : (schurInvM hmm k₁ A₁₁).eval fieldOpOracle = some A₁₁⁻¹ :=
            ih k₁ (by omega) A₁₁ hA₁₁_all
          have hA₁₁_det : A₁₁.det ≠ 0 := by
            have heq : leadingBlock k₁ le_rfl A₁₁ = A₁₁ := by ext i j; simp
            rw [← heq]; exact hA₁₁_all k₁ le_rfl
          set S := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
          have hS_all : ∀ (j : ℕ) (hj : j ≤ k₂), (leadingBlock j hj S).det ≠ 0 := by
            intro j hj
            -- Express `leadingBlock (k₁ + j) _ A` in block form `[[A₁₁, A₁₂'], [A₂₁', A₂₂']]`
            let e_j : Fin k₁ ⊕ Fin j ≃ Fin (k₁ + j) := finSumFinEquiv
            let A₁₂' : Matrix (Fin k₁) (Fin j) F :=
              A₁₂.submatrix id (fun c => ⟨c.1, by omega⟩)
            let A₂₁' : Matrix (Fin j) (Fin k₁) F :=
              A₂₁.submatrix (fun r => ⟨r.1, by omega⟩) id
            let A₂₂' : Matrix (Fin j) (Fin j) F := leadingBlock j hj A₂₂
            have hS_sub : leadingBlock j hj S = A₂₂' - A₂₁' * A₁₁⁻¹ * A₁₂' := by
              ext r c
              simp only [S, leadingBlock_apply, Matrix.sub_apply, A₂₂', A₂₁', A₁₂',
                Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
            have hblk_j : (leadingBlock (k₁ + j) (by omega) A).submatrix e_j e_j =
                Matrix.fromBlocks A₁₁ A₁₂' A₂₁' A₂₂' := by
              ext r c
              rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
              · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, leadingBlock_apply,
                  A₁₁, Function.comp_apply, e_j, finSumFinEquiv_apply_left]
                congr 1
              · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, leadingBlock_apply,
                  A₁₂', A₁₂, id_eq, Function.comp_apply, e_j, finSumFinEquiv_apply_left,
                  finSumFinEquiv_apply_right]
                congr 1
              · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, leadingBlock_apply,
                  A₂₁', A₂₁, id_eq, Function.comp_apply, e_j, finSumFinEquiv_apply_left,
                  finSumFinEquiv_apply_right]
                congr 1
              · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, leadingBlock_apply,
                  A₂₂', A₂₂, Function.comp_apply, e_j, finSumFinEquiv_apply_right]
                congr 1
            have hdet_eq : (leadingBlock (k₁ + j) (by omega) A).det =
                A₁₁.det * (leadingBlock j hj S).det := by
              let _ : Invertible A₁₁ :=
                Matrix.invertibleOfIsUnitDet A₁₁ (isUnit_iff_ne_zero.mpr hA₁₁_det)
              rw [← Matrix.det_submatrix_equiv_self e_j, hblk_j,
                Matrix.det_fromBlocks₁₁ A₁₁ A₁₂' A₂₁' A₂₂', Matrix.invOf_eq_nonsing_inv A₁₁,
                hS_sub]
            intro hS0
            apply hall (k₁ + j) (by omega)
            rw [hdet_eq, hS0, mul_zero]
          have h₂ : (schurInvM hmm k₂ S).eval fieldOpOracle = some S⁻¹ :=
            ih k₂ (by omega) S hS_all
          dsimp only [n, k₁, k₂, e, A₁₁, A₁₂, A₂₁, A₂₂, S] at h₁ h₂
          rw [schurInvM]
          simp only [eval_bind, h₁, eval_matMulPadFastM, eval_matSubM, h₂, eval_matNegM, eval_pure]
          exact ⟨_, rfl⟩

private theorem split_pow_sum_le {ω : ℝ} (hω : 2 ≤ ω) {s : ℕ} (hs : 2 ≤ s) :
    ((s / 2 : ℕ) : ℝ) ^ ω + ((s - s / 2 : ℕ) : ℝ) ^ ω ≤ (5 / 9 : ℝ) * (s : ℝ) ^ ω := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h1_nonneg : (0 : ℝ) ≤ (s / 2 : ℕ) := Nat.cast_nonneg _
  have h2_nonneg : (0 : ℝ) ≤ (s - s / 2 : ℕ) := Nat.cast_nonneg _
  have h1_le : ((s / 2 : ℕ) : ℝ) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]; exact_mod_cast Nat.div_le_self s 2
  have h2_le : ((s - s / 2 : ℕ) : ℝ) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]; exact_mod_cast Nat.sub_le s (s / 2)
  have hr1 : (((s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ ω ≤ (((s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg h1_nonneg hs_pos.le) h1_le (by norm_num) hω
  have hr2 : (((s - s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ ω ≤
      (((s - s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg h2_nonneg hs_pos.le) h2_le (by norm_num) hω
  have hquad : (9 : ℝ) * (((s / 2 : ℕ) : ℝ) ^ 2 + ((s - s / 2 : ℕ) : ℝ) ^ 2) ≤
      5 * (s : ℝ) ^ 2 := by
    have hnat : 9 * ((s / 2) ^ 2 + (s - s / 2) ^ 2) ≤ 5 * s ^ 2 := by
      rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv : s / 2 = m := by omega
        have hsub : s - s / 2 = m := by omega
        rw [hsub, hdiv, hm]; nlinarith
      · have hm1 : 1 ≤ m := by omega
        have hdiv : s / 2 = m := by omega
        have hsub : s - s / 2 = m + 1 := by omega
        rw [hsub, hdiv, hm]; nlinarith
    exact_mod_cast hnat
  have hdiv_sum : (((s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ (2 : ℝ) +
      (((s - s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ (2 : ℝ) ≤ 5 / 9 := by
    rw [Real.rpow_two, Real.rpow_two, div_pow, div_pow, ← add_div,
      div_le_iff₀ (pow_pos hs_pos 2)]
    linarith
  have hpow_pos : (0 : ℝ) < (s : ℝ) ^ ω := Real.rpow_pos_of_pos hs_pos ω
  rw [Real.div_rpow h1_nonneg hs_pos.le] at hr1
  rw [Real.div_rpow h2_nonneg hs_pos.le] at hr2
  have hcomb : (((s / 2 : ℕ) : ℝ) ^ ω + ((s - s / 2 : ℕ) : ℝ) ^ ω) / (s : ℝ) ^ ω ≤ 5 / 9 := by
    rw [add_div]; linarith
  rwa [div_le_iff₀ hpow_pos] at hcomb

private theorem split_right_pow_le {ω : ℝ} (hω : 2 ≤ ω) {s : ℕ} (hs : 2 ≤ s) :
    ((s - s / 2 : ℕ) : ℝ) ^ ω ≤ (4 / 9 : ℝ) * (s : ℝ) ^ ω := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h2_nonneg : (0 : ℝ) ≤ (s - s / 2 : ℕ) := Nat.cast_nonneg _
  have hratio : ((s - s / 2 : ℕ) : ℝ) / (s : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 3)]
    have hnat : (s - s / 2) * 3 ≤ 2 * s := by omega
    exact_mod_cast hnat
  have hle1 : ((s - s / 2 : ℕ) : ℝ) / (s : ℝ) ≤ 1 := hratio.trans (by norm_num)
  have hr : (((s - s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ ω ≤ (((s - s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg h2_nonneg hs_pos.le) hle1 (by norm_num) hω
  have hsq : (((s - s / 2 : ℕ) : ℝ) / (s : ℝ)) ^ (2 : ℝ) ≤ (4 / 9 : ℝ) := by
    rw [Real.rpow_two]
    have hnn : 0 ≤ ((s - s / 2 : ℕ) : ℝ) / (s : ℝ) := div_nonneg h2_nonneg hs_pos.le
    nlinarith
  have hpow_pos : (0 : ℝ) < (s : ℝ) ^ ω := Real.rpow_pos_of_pos hs_pos ω
  rw [Real.div_rpow h2_nonneg hs_pos.le] at hr
  have hle : ((s - s / 2 : ℕ) : ℝ) ^ ω / (s : ℝ) ^ ω ≤ 4 / 9 := hr.trans hsq
  rwa [div_le_iff₀ hpow_pos] at hle

/-- Worst-case field-operation cost of `schurInvM`: at most `16 * c * s ^ ω` for every `s ≥ 1`,
`ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_schurInvM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) :
    ∀ (s : ℕ), 1 ≤ s → ∀ (A : Matrix (Fin s) (Fin s) F),
      ((schurInvM hmm s A).countQueries fieldOpOracle : ℝ) ≤ 16 * c * (s : ℝ) ^ ω := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro hs A
      match s with
      | 0 => omega
      | 1 =>
          have hq : (schurInvM hmm 1 A).countQueries fieldOpOracle ≤ 2 := by
            rw [schurInvM]
            have hz_c : (isZeroM (A 0 0)).cost fieldOpOracle (fun _ => 1) = 1 :=
              countQueries_isZeroM (A 0 0)
            have hi_c : (invM (A 0 0)).cost fieldOpOracle (fun _ => 1) = 1 :=
              countQueries_invM (A 0 0)
            simp only [countQueries_eq_cost_one, cost_bind, eval_isZeroM, hz_c]
            by_cases hz : A 0 0 = 0
            · simp [hz]
            · simp [decide_eq_false hz, hi_c]
          have h1 : (1 : ℝ) ^ ω = 1 := Real.one_rpow ω
          have hcast : ((schurInvM hmm 1 A).countQueries fieldOpOracle : ℝ) ≤ 2 := by
            exact_mod_cast hq
          simp only [Nat.cast_one, h1, mul_one]
          linarith
      | s' + 2 =>
          let n := s' + 2
          let k₁ := n / 2
          let k₂ := n - k₁
          have hk₁_pos : 1 ≤ k₁ := by omega
          have hk₂_pos : 1 ≤ k₂ := by omega
          have hmax1 : max k₂ (max k₁ k₁) = k₂ := by omega
          have hmax2 : max k₂ (max k₁ k₂) = k₂ := by omega
          have hmax3 : max k₁ (max k₁ k₂) = k₂ := by omega
          have hmax4 : max k₁ (max k₂ k₂) = k₂ := by omega
          have hmax5 : max k₂ (max k₂ k₁) = k₂ := by omega
          have hmax6 : max k₁ (max k₂ k₁) = k₂ := by omega
          have ih₁ := ih k₁ (by omega) hk₁_pos
          have ih₂ := ih k₂ (by omega) hk₂_pos
          have hstep : ((schurInvM hmm n A).countQueries fieldOpOracle : ℝ) ≤
              16 * c * (k₁ : ℝ) ^ ω + 16 * c * (k₂ : ℝ) ^ ω +
                6 * (c * (k₂ : ℝ) ^ ω) + 4 * ((n : ℝ) ^ 2) := by
            rw [schurInvM]
            simp only [countQueries_eq_cost_one, cost_bind]
            set e := splitEquiv n
            set A₁₁ : Matrix (Fin k₁) (Fin k₁) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
            set A₁₂ : Matrix (Fin k₁) (Fin k₂) F := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
            set A₂₁ : Matrix (Fin k₂) (Fin k₁) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
            set A₂₂ : Matrix (Fin k₂) (Fin k₂) F := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
            have hq₁ : (((schurInvM hmm ((s' + 2) / 2) A₁₁).cost fieldOpOracle
                (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ 16 * c * (k₁ : ℝ) ^ ω := ih₁ A₁₁
            cases h₁ : (schurInvM hmm k₁ A₁₁).eval fieldOpOracle with
            | none =>
                simp only [cost_pure, add_zero]
                have hnn : 0 ≤ 16 * c * (k₂ : ℝ) ^ ω + 6 * (c * (k₂ : ℝ) ^ ω) + 4 * ((n : ℝ) ^ 2) :=
                  by positivity
                exact hq₁.trans (by linarith)
            | some B₁₁ =>
                simp only [cost_bind, eval_matMulPadFastM, eval_matSubM]
                have hm₁ : (((matMulPadFastM hmm A₂₁ B₁₁).cost fieldOpOracle
                    (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ c * (k₂ : ℝ) ^ ω := by
                  have h := countQueries_matMulPadFastM_le hmm
                    (by omega : 1 ≤ max k₂ (max k₁ k₁)) A₂₁ B₁₁
                  rwa [hmax1] at h
                have hm₂ : (((matMulPadFastM hmm (A₂₁ * B₁₁) A₁₂).cost fieldOpOracle
                    (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ c * (k₂ : ℝ) ^ ω := by
                  have h := countQueries_matMulPadFastM_le hmm
                    (by omega : 1 ≤ max k₂ (max k₁ k₂)) (A₂₁ * B₁₁) A₁₂
                  rwa [hmax2] at h
                have hs₁ : (matSubM A₂₂ (A₂₁ * B₁₁ * A₁₂)).cost fieldOpOracle
                    (fun _ => (1 : ℕ)) = k₂ * k₂ := countQueries_matSubM _ _
                set S := A₂₂ - A₂₁ * B₁₁ * A₁₂
                have hq₂ : (((schurInvM hmm (s' + 2 - (s' + 2) / 2) S).cost fieldOpOracle
                    (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ 16 * c * (k₂ : ℝ) ^ ω := ih₂ S
                cases h₂ : (schurInvM hmm k₂ S).eval fieldOpOracle with
                | none =>
                    simp only [cost_pure, add_zero]
                    have hsub_le : (k₂ * k₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
                      have : k₂ * k₂ ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
                      have : ((k₂ * k₂ : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
                      push_cast at this; nlinarith
                    have hm_nn : 0 ≤ c * (k₂ : ℝ) ^ ω := by positivity
                    have hn_nn : 0 ≤ (n : ℝ) ^ 2 := by positivity
                    have hcast_s : (((matSubM A₂₂ (A₂₁ * B₁₁ * A₁₂)).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) = (k₂ : ℝ) * (k₂ : ℝ) := by
                      rw [hs₁]; push_cast; rfl
                    push_cast
                    linarith
                | some B₂₂ =>
                    simp only [cost_bind, eval_matMulPadFastM, eval_matNegM, eval_matSubM,
                      cost_pure, add_zero]
                    have hm₃ : (((matMulPadFastM hmm B₁₁ A₁₂).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ c * (k₂ : ℝ) ^ ω := by
                      have h := countQueries_matMulPadFastM_le hmm
                        (by omega : 1 ≤ max k₁ (max k₁ k₂)) B₁₁ A₁₂
                      rwa [hmax3] at h
                    have hm₄ : (((matMulPadFastM hmm (B₁₁ * A₁₂) B₂₂).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ c * (k₂ : ℝ) ^ ω := by
                      have h := countQueries_matMulPadFastM_le hmm
                        (by omega : 1 ≤ max k₁ (max k₂ k₂)) (B₁₁ * A₁₂) B₂₂
                      rwa [hmax4] at h
                    have hm₅ : (((matMulPadFastM hmm B₂₂ (A₂₁ * B₁₁)).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ c * (k₂ : ℝ) ^ ω := by
                      have h := countQueries_matMulPadFastM_le hmm
                        (by omega : 1 ≤ max k₂ (max k₂ k₁)) B₂₂ (A₂₁ * B₁₁)
                      rwa [hmax5] at h
                    have hm₆ : (((matMulPadFastM hmm (-(B₁₁ * A₁₂ * B₂₂)) (A₂₁ * B₁₁)).cost
                        fieldOpOracle (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ c * (k₂ : ℝ) ^ ω := by
                      have h := countQueries_matMulPadFastM_le hmm
                        (by omega : 1 ≤ max k₁ (max k₂ k₁)) (-(B₁₁ * A₁₂ * B₂₂)) (A₂₁ * B₁₁)
                      rwa [hmax6] at h
                    have hn₁ : (matNegM (B₁₁ * A₁₂ * B₂₂)).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) = k₁ * k₂ := countQueries_matNegM _
                    have hn₂ : (matNegM (B₂₂ * (A₂₁ * B₁₁))).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) = k₂ * k₁ := countQueries_matNegM _
                    have hs₂ : (matSubM B₁₁ (-(B₁₁ * A₁₂ * B₂₂) * (A₂₁ * B₁₁))).cost
                        fieldOpOracle (fun _ => (1 : ℕ)) = k₁ * k₁ := countQueries_matSubM _ _
                    have hquad_le : (k₂ * k₂ : ℝ) + (k₁ * k₂ : ℝ) + (k₂ * k₁ : ℝ) + (k₁ * k₁ : ℝ) ≤
                        4 * (n : ℝ) ^ 2 := by
                      have h1 : (k₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k₁ ≤ n)
                      have h2 : (k₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k₂ ≤ n)
                      have hk1_nn : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
                      have hk2_nn : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    have hcs₁ : (((matSubM A₂₂ (A₂₁ * B₁₁ * A₁₂)).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) = (k₂ : ℝ) * (k₂ : ℝ) := by
                      rw [hs₁]; push_cast; rfl
                    have hcn₁ : (((matNegM (B₁₁ * A₁₂ * B₂₂)).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) = (k₁ : ℝ) * (k₂ : ℝ) := by
                      rw [hn₁]; push_cast; rfl
                    have hcn₂ : (((matNegM (B₂₂ * (A₂₁ * B₁₁))).cost fieldOpOracle
                        (fun _ => (1 : ℕ)) : ℕ) : ℝ) = (k₂ : ℝ) * (k₁ : ℝ) := by
                      rw [hn₂]; push_cast; rfl
                    have hcs₂ : (((matSubM B₁₁ (-(B₁₁ * A₁₂ * B₂₂) * (A₂₁ * B₁₁))).cost
                        fieldOpOracle (fun _ => (1 : ℕ)) : ℕ) : ℝ) = (k₁ : ℝ) * (k₁ : ℝ) := by
                      rw [hs₂]; push_cast; rfl
                    push_cast
                    linarith
          have hsplit := split_pow_sum_le hω (by omega : 2 ≤ n)
          have hright := split_right_pow_le hω (by omega : 2 ≤ n)
          have hn_sq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ω := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hn1 hω
          have hn_pow_nn : 0 ≤ (n : ℝ) ^ ω := by positivity
          calc ((schurInvM hmm n A).countQueries fieldOpOracle : ℝ)
              ≤ 16 * c * ((k₁ : ℝ) ^ ω + (k₂ : ℝ) ^ ω) + 6 * c * (k₂ : ℝ) ^ ω +
                  4 * ((n : ℝ) ^ 2) := by linarith
            _ ≤ 16 * c * ((5 / 9 : ℝ) * (n : ℝ) ^ ω) + 6 * c * ((4 / 9 : ℝ) * (n : ℝ) ^ ω) +
                  4 * (c * (n : ℝ) ^ ω) := by
                have hc0 : 0 ≤ c := by linarith
                nlinarith
            _ ≤ 16 * c * (n : ℝ) ^ ω := by
                have hc0 : 0 ≤ c := by linarith
                nlinarith

/-! ### Beneš-preconditioned randomized Strassen inversion -/

/-- Randomized Beneš-preconditioned Strassen matrix inversion for `A ∈ F^{s × s}`:
forms `P = benesMat s θ₁`, `Q = benesMat s θ₂`, inverts `P * A * Q` via `schurInvM`, and returns
`some (Q * (P * A * Q)⁻¹ * P)`. -/
noncomputable def strassenInvM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ}
    (θ : (Fin (benesParamCount s) → F) × (Fin (benesParamCount s) → F))
    (A : Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Option (Matrix (Fin s) (Fin s) F)) := do
  let P ← applyBenesBlockM s θ.1 (1 : Matrix (Fin s) (Fin s) F)
  let Q ← applyBenesBlockM s θ.2 (1 : Matrix (Fin s) (Fin s) F)
  let PA ← matMulFastM hmm P A
  let A' ← matMulFastM hmm PA Q
  let oB' ← schurInvM hmm s A'
  match oB' with
  | none => pure none
  | some B' =>
      let QB' ← matMulFastM hmm Q B'
      let B ← matMulFastM hmm QB' P
      pure (some B)

/-- Unconditional soundness of `strassenInvM`: whenever it returns `some B`, `A * B = 1`. -/
theorem strassenInvM_sound {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ}
    (θ : (Fin (benesParamCount s) → F) × (Fin (benesParamCount s) → F))
    (A B : Matrix (Fin s) (Fin s) F)
    (hB : (strassenInvM hmm θ A).eval fieldOpOracle = some B) :
    A * B = 1 := by
  unfold strassenInvM at hB
  simp only [eval_bind, eval_applyBenesBlockM, Matrix.mul_one, eval_matMulFastM] at hB
  set P := benesMat s θ.1
  set Q := benesMat s θ.2
  cases ho : (schurInvM hmm s (P * A * Q)).eval fieldOpOracle with
  | none => rw [ho] at hB; simp at hB
  | some B' =>
      rw [ho] at hB
      simp only [eval_bind, eval_matMulFastM, eval_pure, Option.some.injEq] at hB
      subst hB
      have hAB' : P * A * Q * B' = 1 := schurInvM_sound hmm s (P * A * Q) B' ho
      have hP_unit : IsUnit P := isUnit_benesMat s θ.1
      have hPinv : P⁻¹ * P = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit)
      calc A * (Q * B' * P)
          = (P⁻¹ * P) * (A * (Q * B' * P)) := by rw [hPinv, Matrix.one_mul]
        _ = P⁻¹ * ((P * A * Q * B') * P) := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * P := by rw [hAB', Matrix.one_mul]
        _ = 1 := hPinv

/-- Worst-case field-operation cost of `strassenInvM`: at most
`20 * c * s ^ ω + 12 * s ^ 2 * Nat.clog 2 s` for `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_strassenInvM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {s : ℕ} (hs : 1 ≤ s)
    (θ : (Fin (benesParamCount s) → F) × (Fin (benesParamCount s) → F))
    (A : Matrix (Fin s) (Fin s) F) :
    ((strassenInvM hmm θ A).countQueries fieldOpOracle : ℝ) ≤
      20 * c * (s : ℝ) ^ ω + 12 * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) := by
  unfold strassenInvM
  simp only [countQueries_eq_cost_one, cost_bind, eval_applyBenesBlockM, Matrix.mul_one,
    eval_matMulFastM]
  set P := benesMat s θ.1
  set Q := benesMat s θ.2
  have hb₁ : ((applyBenesBlockM s θ.1 (1 : Matrix (Fin s) (Fin s) F)).countQueries
      fieldOpOracle : ℝ) ≤ 6 * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) := by
    have h := countQueries_applyBenesBlockM_le s θ.1 (1 : Matrix (Fin s) (Fin s) F)
    have hc' : ((applyBenesBlockM s θ.1 (1 : Matrix (Fin s) (Fin s) F)).countQueries
        fieldOpOracle : ℝ) ≤ ((6 * s * s * Nat.clog 2 s : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc'; linarith
  have hb₂ : ((applyBenesBlockM s θ.2 (1 : Matrix (Fin s) (Fin s) F)).countQueries
      fieldOpOracle : ℝ) ≤ 6 * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) := by
    have h := countQueries_applyBenesBlockM_le s θ.2 (1 : Matrix (Fin s) (Fin s) F)
    have hc' : ((applyBenesBlockM s θ.2 (1 : Matrix (Fin s) (Fin s) F)).countQueries
        fieldOpOracle : ℝ) ≤ ((6 * s * s * Nat.clog 2 s : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc'; linarith
  have hm₁ := countQueries_matMulFastM_le hmm hs P A
  have hm₂ := countQueries_matMulFastM_le hmm hs (P * A) Q
  have hsch := countQueries_schurInvM_le hmm hω hc s hs (P * A * Q)
  simp only [countQueries_eq_cost_one] at hb₁ hb₂ hm₁ hm₂ hsch
  cases ho : (schurInvM hmm s (P * A * Q)).eval fieldOpOracle with
  | none =>
      simp only [cost_pure, add_zero]
      have hnn : 0 ≤ c * (s : ℝ) ^ ω := by positivity
      push_cast; linarith
  | some B' =>
      simp only [cost_bind, eval_matMulFastM, cost_pure, add_zero]
      have hm₃ := countQueries_matMulFastM_le hmm hs Q B'
      have hm₄ := countQueries_matMulFastM_le hmm hs (Q * B') P
      simp only [countQueries_eq_cost_one] at hm₃ hm₄
      push_cast; linarith

/-- Failure probability bound for `strassenInvM`: for any invertible `A ∈ F^{s × s}` over a finite
field `F`, `strassenInvM` returns `some A⁻¹` with failure probability at most
`6 * s * (s + 1) * Nat.clog 2 s / |F|`. -/
theorem strassenInvM_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} (A : Matrix (Fin s) (Fin s) F) (hA : IsUnit A) :
    failProb (fun θ : (Fin (benesParamCount s) → F) × (Fin (benesParamCount s) → F) =>
        (strassenInvM hmm θ A).eval fieldOpOracle = some A⁻¹) ≤
      (6 * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) / (Fintype.card F : ℝ) := by
  have hrank : A.rank = s := by
    have hinj : Function.Injective A.mulVecLin := by
      intro x y hxy
      have h1 : A⁻¹ *ᵥ (A *ᵥ x) = A⁻¹ *ᵥ (A *ᵥ y) := congrArg (A⁻¹.mulVec) hxy
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.rank, Module.finrank_fin_fun] using LinearMap.finrank_range_of_inj hinj
  have hgrp := generic_rank_profile_benes_failProb_le A (le_of_eq hrank.symm)
  refine (failProb_mono ?_).trans hgrp
  intro θ hall
  have hcomp : (schurInvM hmm s (benesMat s θ.1 * A * benesMat s θ.2)).eval fieldOpOracle =
      some (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ :=
    schurInvM_complete hmm s _ hall
  have hval : (strassenInvM hmm θ A).eval fieldOpOracle =
      some (benesMat s θ.2 * (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ * benesMat s θ.1) := by
    simp [strassenInvM, eval_applyBenesBlockM, eval_matMulFastM, hcomp]
  have hsound := strassenInvM_sound hmm θ A _ hval
  have heq : benesMat s θ.2 * (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ * benesMat s θ.1 = A⁻¹ := by
    calc benesMat s θ.2 * (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ * benesMat s θ.1
        = 1 * (benesMat s θ.2 * (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ * benesMat s θ.1) :=
          (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * (benesMat s θ.2 * (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ *
            benesMat s θ.1) := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
      _ = A⁻¹ * (A * (benesMat s θ.2 * (benesMat s θ.1 * A * benesMat s θ.2)⁻¹ *
            benesMat s θ.1)) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [hsound, Matrix.mul_one]
  rwa [heq] at hval

end Papers.arxiv_2607_05800
