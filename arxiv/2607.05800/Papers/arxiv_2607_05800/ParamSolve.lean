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

public import Papers.arxiv_2607_05800.BlockHankelSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Sparse-Block Linear System Solver (Theorem 4.2)

This module formalizes the single-sided parameterized EGGSV inverse-times-matrix solver
(`thm:param-solve`, `main.tex:622-668`), requiring only forward products by `M` (never `Mᵀ`):

- `padMatrixId`, `padBlockZero`, `restrictBlockTop`, `applyPadMatrixIdM`: direct-sum padding
  `diag(M, I_{q*s - m})` from dimension `m` to a multiple `q * s` of block size `s`.
- `eggsvSolveTrialM`: one verified single-sided EGGSV sparse-block solve attempt for `M * X = C`
  in `FreeM (FieldBBQuery F m s) (Option (Matrix (Fin m) (Fin s) F))`.
- `eggsvSolveTrialM_sound`: unconditional verification soundness (`some X → M * X = C`, even for
  singular `M`).
- `eggsvSolveTrialM_failProb_le`: exact failure-probability bound on nonsingular `M`.
- `cost_eggsvSolveTrialM_le` / `cost_eggsvSolveTrialVecM_le`: explicit worst-case query cost in
  both block-oracle (`FieldBBQuery`) and vector-oracle (`FieldVecQuery`) models.
- `param_sparse_block_solve` / `param_sparse_block_solve_ext`: **Theorem 4.2 (`thm:param-solve`)**
  with Las Vegas expected cost `softO(m * L + m^2 + m * s^(ω - 1))`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Conditional total-probability helper -/

/-- Total-probability bound on a product sample space `Ω₁ × Ω₂`: if `P ω₁ ω₂` fails with
conditional probability at most `η₂` whenever `Good₁ ω₁` holds, then
`failProb (fun ω => P ω.1 ω.2) ≤ failProb Good₁ + η₂`. -/
theorem failProb_prod_cond_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (Good₁ : Ω₁ → Prop) (P : Ω₁ → Ω₂ → Prop) {η₂ : ℝ} (hη₂ : 0 ≤ η₂)
    (hcond : ∀ ω₁ : Ω₁, Good₁ ω₁ → failProb (fun ω₂ : Ω₂ => P ω₁ ω₂) ≤ η₂) :
    failProb (fun ω : Ω₁ × Ω₂ => P ω.1 ω.2) ≤ failProb Good₁ + η₂ := by
  classical
  have hcard1_pos : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω₁)
  have hcard2_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω₂)
  rw [failProb_eq_card_div, Fintype.card_prod, Nat.cast_mul,
    div_le_iff₀ (mul_pos hcard1_pos hcard2_pos)]
  have hsum_nat : (Finset.univ.filter fun ω : Ω₁ × Ω₂ => ¬ P ω.1 ω.2).card =
      ∑ ω₁ : Ω₁, (Finset.univ.filter fun ω₂ : Ω₂ => ¬ P ω₁ ω₂).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ω _ => ⟨ω.1, ω.2⟩) ?_ ?_ ?_
    · intro ω hω; simp_all
    · intro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hab
      simp only [Sigma.mk.inj_iff] at hab
      rcases hab with ⟨rfl, h2⟩
      rw [heq_eq_eq] at h2; subst h2; rfl
    · intro x hx; exact ⟨(x.1, x.2), by simp_all, rfl⟩
  rw [hsum_nat, Nat.cast_sum]
  have hstep : ∀ ω₁ : Ω₁,
      ((Finset.univ.filter fun ω₂ : Ω₂ => ¬ P ω₁ ω₂).card : ℝ) ≤
        (if ¬ Good₁ ω₁ then (Fintype.card Ω₂ : ℝ) else 0) + (Fintype.card Ω₂ : ℝ) * η₂ := by
    intro ω₁
    by_cases hG : Good₁ ω₁
    · have hnot : ¬ (¬ Good₁ ω₁) := not_not.mpr hG
      simp only [ite_eq_right hnot, zero_add]
      have hc := hcond ω₁ hG
      rw [failProb_eq_card_div, div_le_iff₀ hcard2_pos] at hc
      linarith
    · simp only [ite_eq_left hG]
      have hle : ((Finset.univ.filter fun ω₂ : Ω₂ => ¬ P ω₁ ω₂).card : ℝ) ≤
          (Fintype.card Ω₂ : ℝ) := by exact_mod_cast Finset.card_filter_le Finset.univ _
      nlinarith
  calc ∑ ω₁ : Ω₁, ((Finset.univ.filter fun ω₂ : Ω₂ => ¬ P ω₁ ω₂).card : ℝ)
      ≤ ∑ ω₁ : Ω₁, ((if ¬ Good₁ ω₁ then (Fintype.card Ω₂ : ℝ) else 0) +
          (Fintype.card Ω₂ : ℝ) * η₂) := Finset.sum_le_sum fun ω₁ _ => hstep ω₁
    _ = (∑ ω₁ : Ω₁, if ¬ Good₁ ω₁ then (Fintype.card Ω₂ : ℝ) else 0) +
          ∑ _ω₁ : Ω₁, (Fintype.card Ω₂ : ℝ) * η₂ := Finset.sum_add_distrib
    _ = (failProb Good₁ + η₂) * ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) := by
        have hp1 : (∑ ω₁ : Ω₁, if ¬ Good₁ ω₁ then (Fintype.card Ω₂ : ℝ) else 0) =
            (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) * failProb Good₁ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, failProb_eq_card_div]
          field_simp [hcard1_pos.ne']
        have hp2 : (∑ _ω₁ : Ω₁, (Fintype.card Ω₂ : ℝ) * η₂) =
            (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) * η₂ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        rw [hp1, hp2]; ring

/-! ### Direct-sum padding `diag(M, I_{m' - m})` -/

/-- Direct-sum padding `diag(M, I_{m' - m}) ∈ F^{m' × m'}` for `m ≤ m'`. -/
@[expose] def padMatrixId {F : Type} [Zero F] [One F] {m m' : ℕ} (_hm : m ≤ m')
    (M : Matrix (Fin m) (Fin m) F) : Matrix (Fin m') (Fin m') F :=
  Matrix.of fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Zero-pad an `m × s` block to `m' × s` for `m ≤ m'`. -/
@[expose] def padBlockZero {F : Type} [Zero F] {m m' s : ℕ} (_hm : m ≤ m')
    (X : Matrix (Fin m) (Fin s) F) : Matrix (Fin m') (Fin s) F :=
  Matrix.of fun i j => if hi : i.1 < m then X ⟨i.1, hi⟩ j else 0

/-- Restrict an `m' × s` block to its top `m` rows for `m ≤ m'`. -/
@[expose] def restrictBlockTop {F : Type} {m m' s : ℕ} (hm : m ≤ m')
    (X : Matrix (Fin m') (Fin s) F) : Matrix (Fin m) (Fin s) F :=
  Matrix.of fun i j => X ⟨i.1, lt_of_lt_of_le i.2 hm⟩ j

/-- `padMatrixId hm M` preserves invertibility: `det (padMatrixId hm M) = det M`. -/
theorem det_padMatrixId {F : Type} [CommRing F] {m m' : ℕ} (hm : m ≤ m')
    (M : Matrix (Fin m) (Fin m) F) :
    (padMatrixId hm M).det = M.det := by
  let e : Fin m ⊕ Fin (m' - m) ≃ Fin m' :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hsub : (padMatrixId hm M).submatrix e e =
      Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (m' - m)) (Fin (m' - m)) F) := by
    ext r c
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, padMatrixId, Matrix.of_apply,
        e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, dite_eq_left r₁.2, dite_eq_left c₁.2]
    · have hnot : ¬ m + c₂.1 < m := by omega
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        padMatrixId, Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
        Fin.val_natAdd, dite_eq_left r₁.2, dite_eq_right hnot]
    · have hnot : ¬ m + r₂.1 < m := by omega
      have hne : e (Sum.inr r₂) ≠ e (Sum.inl c₁) := fun h => by
        have := e.injective h; cases this
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        padMatrixId, Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        dite_eq_right hnot]
      have hne' : (Fin.cast (by omega) (Fin.natAdd m r₂) : Fin m') ≠
          Fin.cast (by omega) (Fin.castAdd (m' - m) c₁) := hne
      simp [hne']
    · have hnot : ¬ m + r₂.1 < m := by omega
      have hiff : (Fin.cast (by omega) (Fin.natAdd m r₂) : Fin m') =
          Fin.cast (by omega) (Fin.natAdd m c₂) ↔ r₂ = c₂ := by
        constructor
        · intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_cast, Fin.val_natAdd] at this
          exact Fin.ext (by omega)
        · intro heq; subst heq; rfl
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        padMatrixId, Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd, dite_eq_right hnot, hiff]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one]

/-- `padMatrixId hm M` is invertible whenever `M` is invertible. -/
theorem isUnit_padMatrixId {F : Type} [Field F] {m m' : ℕ} (hm : m ≤ m')
    {M : Matrix (Fin m) (Fin m) F} (hM : IsUnit M) :
    IsUnit (padMatrixId hm M) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rwa [det_padMatrixId]

/-- Action of `padMatrixId hm M` on any `m' × s` block `X`. -/
theorem padMatrixId_mul_apply {F : Type} [Semiring F] {m m' s : ℕ} (hm : m ≤ m')
    (M : Matrix (Fin m) (Fin m) F) (X : Matrix (Fin m') (Fin s) F) (i : Fin m') (j : Fin s) :
    (padMatrixId hm M * X) i j =
      if hi : i.1 < m then (M * restrictBlockTop hm X) ⟨i.1, hi⟩ j else X i j := by
  rw [Matrix.mul_apply]
  by_cases hi : i.1 < m
  · rw [dite_eq_left hi]
    let e : Fin m ⊕ Fin (m' - m) ≃ Fin m' := finSumFinEquiv.trans (finCongr (by omega))
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hbot : (∑ k : Fin (m' - m), padMatrixId hm M i (e (Sum.inr k)) * X (e (Sum.inr k)) j) =
        0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (e (Sum.inr k)).1 < m := by simp [e]
      simp [padMatrixId, hi, hnot]
    rw [hbot, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hek : e (Sum.inl k) = ⟨k.1, lt_of_lt_of_le k.2 hm⟩ := Fin.ext (by simp [e])
    simp only [padMatrixId, Matrix.of_apply, dite_eq_left hi, restrictBlockTop, hek,
      dite_eq_left k.2]
  · rw [dite_eq_right hi, Finset.sum_eq_single i]
    · simp [padMatrixId, hi]
    · intro k _ hki
      simp [padMatrixId, hi, Ne.symm hki]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Restricting a padded solution `padMatrixId hm M * X_pad = padBlockZero hm C` yields
`M * restrictBlockTop hm X_pad = C` (even for singular `M`). -/
theorem restrictBlockTop_mul_of_pad {F : Type} [Semiring F] {m m' s : ℕ} (hm : m ≤ m')
    (M : Matrix (Fin m) (Fin m) F) (X : Matrix (Fin m') (Fin s) F) (C : Matrix (Fin m) (Fin s) F)
    (h : padMatrixId hm M * X = padBlockZero hm C) :
    M * restrictBlockTop hm X = C := by
  ext i j
  have h1 := congrFun (congrFun h ⟨i.1, lt_of_lt_of_le i.2 hm⟩) j
  rw [padMatrixId_mul_apply] at h1
  simpa only [dite_eq_left i.2, padBlockZero, Matrix.of_apply] using h1

/-- For invertible `M`, restricting `(padMatrixId hm M)⁻¹ * padBlockZero hm C` recovers
`M⁻¹ * C`. -/
theorem restrictBlockTop_inv_padBlockZero {F : Type} [Field F] {m m' s : ℕ} (hm : m ≤ m')
    {M : Matrix (Fin m) (Fin m) F} (hM : IsUnit M) (C : Matrix (Fin m) (Fin s) F) :
    restrictBlockTop hm ((padMatrixId hm M)⁻¹ * padBlockZero hm C) = M⁻¹ * C := by
  have hM_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hP_unit : IsUnit (padMatrixId hm M) := isUnit_padMatrixId hm hM
  have hP_inv : (padMatrixId hm M)⁻¹ * padMatrixId hm M = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit)
  have hprod : padMatrixId hm M * padBlockZero hm (M⁻¹ * C) = padBlockZero hm C := by
    ext i j
    rw [padMatrixId_mul_apply]
    by_cases hi : i.1 < m
    · rw [dite_eq_left hi]
      have hres : restrictBlockTop hm (padBlockZero hm (M⁻¹ * C)) = M⁻¹ * C := by
        ext r c; simp [restrictBlockTop, padBlockZero]
      rw [hres, ← Matrix.mul_assoc, hM_mul, Matrix.one_mul]
      simp [padBlockZero, hi]
    · simp [hi, padBlockZero]
  have hsol : (padMatrixId hm M)⁻¹ * padBlockZero hm C = padBlockZero hm (M⁻¹ * C) := by
    calc (padMatrixId hm M)⁻¹ * padBlockZero hm C
        = (padMatrixId hm M)⁻¹ * (padMatrixId hm M * padBlockZero hm (M⁻¹ * C)) := by rw [hprod]
      _ = ((padMatrixId hm M)⁻¹ * padMatrixId hm M) * padBlockZero hm (M⁻¹ * C) := by
            rw [← Matrix.mul_assoc]
      _ = padBlockZero hm (M⁻¹ * C) := by rw [hP_inv, Matrix.one_mul]
  rw [hsol]
  ext i j; simp [restrictBlockTop, padBlockZero]

/-- Implement `X ↦ padMatrixId hm M * X` using exactly 1 `FieldBBQuery F m s` block query and 0
field operations. -/
def applyPadMatrixIdM {F : Type} {m m' s : ℕ} (hm : m ≤ m')
    (X : Matrix (Fin m') (Fin s) F) :
    FreeM (FieldBBQuery F m s) (Matrix (Fin m') (Fin s) F) := do
  let Y_top ← matBlockM (restrictBlockTop hm X)
  pure (Matrix.of fun i j => if hi : i.1 < m then Y_top ⟨i.1, hi⟩ j else X i j)

theorem eval_applyPadMatrixIdM {F : Type} [Field F] [DecidableEq F] {m m' s : ℕ} (hm : m ≤ m')
    (M : Matrix (Fin m) (Fin m) F) (X : Matrix (Fin m') (Fin s) F) :
    (applyPadMatrixIdM hm X).eval (fieldBBOracle M) = padMatrixId hm M * X := by
  ext i j
  simp only [applyPadMatrixIdM, eval_bind, eval_matBlockM, eval_pure, Matrix.of_apply,
    padMatrixId_mul_apply]

theorem cost_applyPadMatrixIdM_fun {F : Type} [Field F] [DecidableEq F] {m m' s : ℕ} (hm : m ≤ m')
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (L_blk : ℕ)
    (X : Matrix (Fin m') (Fin s) F) :
    (applyPadMatrixIdM hm X).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) = L_blk := by
  simp [applyPadMatrixIdM, cost_matBlockM_fun]

theorem cost_applyPadMatrixIdM {F : Type} [Field F] [DecidableEq F] {m m' s : ℕ} (hm : m ≤ m')
    (M : Matrix (Fin m) (Fin m) F) (L_blk : ℕ) (X : Matrix (Fin m') (Fin s) F) :
    (applyPadMatrixIdM hm X).cost (fieldBBOracle M) (fieldBBWeight L_blk) = L_blk := by
  simp [applyPadMatrixIdM]

/-! ### Krylov sequence and Horner evaluation primitives -/

/-- Generate the Krylov sequence `[x, step x, step^2 x, ..., step^(k-1) x]` using `k - 1` calls
to `step`. -/
def krylovSeqM {Q : Type → Type*} {α : Type} (step : α → FreeM Q α) :
    (k : ℕ) → α → FreeM Q (Fin k → α)
  | 0, _ => pure Fin.elim0
  | 1, x => pure fun _ => x
  | k + 2, x => do
      let x1 ← step x
      let rest ← krylovSeqM step (k + 1) x1
      pure (Fin.cons x rest)

private theorem eval_krylovSeqM {Q : Type → Type*} {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (step : α → FreeM Q α) (f : α → α) (hf : ∀ x, (step x).eval oracle = f x) :
    ∀ (k : ℕ) (x : α) (i : Fin k), (krylovSeqM step k x).eval oracle i = (f^[i.1]) x
  | 0, _, i => Fin.elim0 i
  | 1, x, i => by fin_cases i; rfl
  | k + 2, x, i => by
      simp only [krylovSeqM, eval_bind, eval_pure, hf]
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp only [Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]
        exact eval_krylovSeqM oracle step f hf (k + 1) (f x) j

private theorem cost_krylovSeqM_le {Q : Type → Type*} {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (step : α → FreeM Q α) (C : ℕ)
    (hC : ∀ x, (step x).cost oracle weight ≤ C) :
    ∀ (k : ℕ) (x : α), (krylovSeqM step k x).cost oracle weight ≤ (k - 1) * C
  | 0, _ => by simp [krylovSeqM]
  | 1, _ => by simp [krylovSeqM]
  | k + 2, x => by
      simp only [krylovSeqM, cost_bind, cost_pure, add_zero]
      have h1 := hC x
      have h2 := cost_krylovSeqM_le oracle weight step C hC (k + 1) ((step x).eval oracle)
      have hsub : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega

/-- Evaluate `∑ i : Fin k, N^i * V i` via Horner's rule using `k - 1` matrix steps and `k - 1`
additions. -/
def hornerEvalM {Q : Type → Type*} {α : Type} [Zero α]
    (step : α → FreeM Q α) (addM : α → α → FreeM Q α) :
    (k : ℕ) → (Fin k → α) → FreeM Q α
  | 0, _ => pure 0
  | 1, V => pure (V 0)
  | k + 2, V => do
      let acc ← hornerEvalM step addM (k + 1) (Fin.tail V)
      let sacc ← step acc
      addM (V 0) sacc

private theorem eval_hornerEvalM {Q : Type → Type*} {F : Type} [Semiring F] {m s : ℕ}
    (oracle : {ι : Type} → Q ι → ι)
    (N : Matrix (Fin m) (Fin m) F)
    (step : Matrix (Fin m) (Fin s) F → FreeM Q (Matrix (Fin m) (Fin s) F))
    (addM : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F →
      FreeM Q (Matrix (Fin m) (Fin s) F))
    (hstep : ∀ X, (step X).eval oracle = N * X)
    (hadd : ∀ X Y, (addM X Y).eval oracle = X + Y) :
    ∀ (k : ℕ) (V : Fin k → Matrix (Fin m) (Fin s) F),
      (hornerEvalM step addM k V).eval oracle = ∑ i : Fin k, N ^ i.1 * V i
  | 0, _ => by simp [hornerEvalM]
  | 1, V => by simp [hornerEvalM]
  | k + 2, V => by
      simp only [hornerEvalM, eval_bind, hstep, hadd]
      rw [eval_hornerEvalM oracle N step addM hstep hadd (k + 1) (Fin.tail V)]
      conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Matrix.one_mul]
      rw [Matrix.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.tail, Fin.val_succ, pow_succ', Matrix.mul_assoc]

private theorem cost_hornerEvalM_le {Q : Type → Type*} {α : Type} [Zero α]
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (step : α → FreeM Q α) (addM : α → α → FreeM Q α) (C_step C_add : ℕ)
    (hstep : ∀ X, (step X).cost oracle weight ≤ C_step)
    (hadd : ∀ X Y, (addM X Y).cost oracle weight ≤ C_add) :
    ∀ (k : ℕ) (V : Fin k → α),
      (hornerEvalM step addM k V).cost oracle weight ≤ (k - 1) * (C_step + C_add)
  | 0, _ => by simp [hornerEvalM]
  | 1, _ => by simp [hornerEvalM]
  | k + 2, V => by
      simp only [hornerEvalM, cost_bind]
      have h1 := cost_hornerEvalM_le oracle weight step addM C_step C_add hstep hadd (k + 1)
        (Fin.tail V)
      have h2 := hstep ((hornerEvalM step addM (k + 1) (Fin.tail V)).eval oracle)
      have h3 := hadd (V 0)
        ((step ((hornerEvalM step addM (k + 1) (Fin.tail V)).eval oracle)).eval oracle)
      have hsub : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega

/-! ### Single-sided EGGSV verified solve trial -/

/-- Randomness space for one verified EGGSV sparse-block solve trial of block dimensions `(q, s)`:
Beneš conditioners `(θ₁, θ₂)`, block-diagonal scaling `d`, and MBA Strassen conditioners `θ_mba`. -/
abbrev EggsvSolveRand (q s : ℕ) (F : Type) :=
  (((Fin (benesParamCount (q * s)) → F) × (Fin (benesParamCount (q * s)) → F)) × (Fin q → F)) ×
  (Fin q → BenesPair s F)

/-- Failure-probability numerator for one verified EGGSV sparse-block solve trial. -/
@[expose] def eggsvSolveFailNum (q s : ℕ) : ℕ :=
  eggsvFailNum q s + 6 * q * s * (s + 1) * Nat.clog 2 s

/-- Monotonicity of `eggsvSolveFailNum` in both `q` and `s`. -/
theorem eggsvSolveFailNum_mono {q₁ q₂ s₁ s₂ : ℕ} (hq : q₁ ≤ q₂) (hs : s₁ ≤ s₂) :
    eggsvSolveFailNum q₁ s₁ ≤ eggsvSolveFailNum q₂ s₂ := by
  have h1 := eggsvFailNum_mono hq hs
  have hlog := Nat.clog_mono_right 2 hs
  unfold eggsvSolveFailNum
  gcongr

/-- Apply the EGGSV-conditioned operator `Nhat = D(d) * P * N * Q * D(d)` to a `(q*s) × s` block
using 1 black-box product by `N` (never `Nᵀ`). -/
def applyEggsvPrecondM {F : Type} {q s : ℕ}
    (θ₁ θ₂ : Fin (benesParamCount (q * s)) → F) (d : Fin q → F)
    (X : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldBBQuery F (q * s) s) (Matrix (Fin (q * s)) (Fin s) F) := do
  let x1 ← liftFieldOp (applyBlockDiagBlockM d X)
  let x2 ← liftFieldOp (applyBenesBlockM (q * s) θ₂ x1)
  let x3 ← matBlockM x2
  let x4 ← liftFieldOp (applyBenesBlockM (q * s) θ₁ x3)
  liftFieldOp (applyBlockDiagBlockM d x4)

private theorem eval_applyEggsvPrecondM {F : Type} [Field F] [DecidableEq F] {q s : ℕ}
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F)
    (θ₁ θ₂ : Fin (benesParamCount (q * s)) → F) (d : Fin q → F)
    (X : Matrix (Fin (q * s)) (Fin s) F) :
    (applyEggsvPrecondM θ₁ θ₂ d X).eval (fieldBBOracle N) =
      eggsvPreconditioned N θ₁ θ₂ d * X := by
  simp only [applyEggsvPrecondM, eval_bind, eval_liftFieldOp, eval_matBlockM,
    eval_applyBlockDiagBlockM, eval_applyBenesBlockM, eggsvPreconditioned_eq, Matrix.mul_assoc]

private theorem cost_applyEggsvPrecondM_fun_le {F : Type} [Field F] [DecidableEq F] {q s : ℕ}
    (f : Matrix (Fin (q * s)) (Fin s) F → Matrix (Fin (q * s)) (Fin s) F) (L_blk : ℕ)
    (θ₁ θ₂ : Fin (benesParamCount (q * s)) → F) (d : Fin q → F)
    (X : Matrix (Fin (q * s)) (Fin s) F) :
    (applyEggsvPrecondM θ₁ θ₂ d X).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) ≤
      L_blk + 12 * (q * s) * s * Nat.clog 2 (q * s) + 2 * (q * s) * s := by
  simp only [applyEggsvPrecondM, cost_bind, cost_liftFieldOp_fun, cost_matBlockM_fun,
    eval_liftFieldOp_fun, eval_matBlockM_fun, countQueries_applyBlockDiagBlockM]
  have h1 := countQueries_applyBenesBlockM_le (q * s) θ₂
    ((applyBlockDiagBlockM d X).eval fieldOpOracle)
  have h2 := countQueries_applyBenesBlockM_le (q * s) θ₁
    (f ((applyBenesBlockM (q * s) θ₂ ((applyBlockDiagBlockM d X).eval fieldOpOracle)).eval
      fieldOpOracle))
  have h6 : 6 * (q * s) * s * Nat.clog 2 (q * s) + 6 * (q * s) * s * Nat.clog 2 (q * s) =
      12 * (q * s) * s * Nat.clog 2 (q * s) := by ring
  have h2s : q * s * s + q * s * s = 2 * (q * s) * s := by ring
  omega

/-- One verified single-sided EGGSV sparse-block solve trial on a padded `(q * s) × (q * s)` system
`N * X = C`, using only forward products by `N`. -/
noncomputable def eggsvSolveTrialPadM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (C : Matrix (Fin (q * s)) (Fin s) F) (rand : EggsvSolveRand q s F) :
    FreeM (FieldBBQuery F (q * s) s) (Option (Matrix (Fin (q * s)) (Fin s) F)) := do
  let θ₁ := rand.1.1.1
  let θ₂ := rand.1.1.2
  let d := rand.1.2
  let θ_mba := rand.2
  let step := applyEggsvPrecondM θ₁ θ₂ d
  let u1 ← step (sparseProj q s)
  let U_seq ← krylovSeqM step (2 * q - 1) u1
  let H_blk ← seqFinM fun k : Fin (2 * q - 1) =>
    liftFieldOp (applySparseProjTBlockM (U_seq k))
  let C1 ← liftFieldOp (applyBenesBlockM (q * s) θ₁ C)
  let C_cond ← liftFieldOp (applyBlockDiagBlockM d C1)
  let C_seq ← krylovSeqM step q C_cond
  let Y_blocks ← seqFinM fun i : Fin q =>
    liftFieldOp (applySparseProjTBlockM (C_seq i))
  let Y := blockColOf Y_blocks
  let oZ ← liftFieldOp (mbaBlockHankelSolveM hmm hq H_blk Y θ_mba)
  match oZ with
  | none => pure none
  | some Z =>
      let W ← hornerEvalM step (fun A B => liftFieldOp (matAddM A B)) q
        (fun i => blockColOf fun _ => toBlockCol Z i)
      let W1 ← liftFieldOp (applyBlockDiagBlockM d W)
      let X ← liftFieldOp (applyBenesBlockM (q * s) θ₂ W1)
      let NX ← matBlockM X
      let ok ← liftFieldOp (matEqM NX C)
      if ok then pure (some X) else pure none

private theorem sparseProj_mul_eq_blockColOf {F : Type} [CommRing F] {q s : ℕ}
    (B : Matrix (Fin s) (Fin s) F) :
    sparseProj q s * B = blockColOf (fun _ : Fin q => B) := by
  ext r c
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv q s).surjective r
  simp only [Matrix.mul_apply, sparseProj_block, blockColOf_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [Ne.symm hxa]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem leftBlockKrylov_mul_eq_blockColOf {F : Type} [CommRing F] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (u C : Matrix (Fin (q * s)) (Fin s) F) :
    blockColOf (fun i : Fin q => uᵀ * (A ^ i.1 * C)) = leftBlockKrylov A u * C := by
  ext r c
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv q s).surjective r
  simp only [blockColOf_apply]
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [leftBlockKrylov_block]

private theorem rightBlockKrylov_mul_eq_sum {F : Type} [CommRing F] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (u Z : Matrix (Fin (q * s)) (Fin s) F) :
    (∑ i : Fin q, A ^ i.1 * (u * toBlockCol Z i)) = rightBlockKrylov A u * Z := by
  ext r c
  simp only [Matrix.sum_apply]
  rw [Matrix.mul_apply, ← (blockIdxEquiv q s).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rightBlockKrylov_block, toBlockCol_apply]

/-- Unconditional verification soundness of `eggsvSolveTrialPadM`: even for singular `N`, any
returned `some X` satisfies `N * X = C`. -/
theorem eggsvSolveTrialPadM_sound {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F) (C : Matrix (Fin (q * s)) (Fin s) F)
    (rand : EggsvSolveRand q s F) (X : Matrix (Fin (q * s)) (Fin s) F)
    (h : (eggsvSolveTrialPadM hmm hq C rand).eval (fieldBBOracle N) = some X) :
    N * X = C := by
  simp only [eggsvSolveTrialPadM, eval_bind, eval_liftFieldOp] at h
  cases ho : (mbaBlockHankelSolveM hmm hq _ _ rand.2).eval fieldOpOracle with
  | none =>
      rw [ho] at h; simp at h
  | some Z =>
      rw [ho] at h
      simp only [eval_bind, eval_liftFieldOp, eval_matBlockM, eval_matEqM] at h
      split_ifs at h with hdec
      · simp only [eval_pure, Option.some.injEq] at h
        rw [decide_eq_true_eq] at hdec
        rwa [h] at hdec
      · simp only [eval_pure] at h
        cases h

/-- Simultaneous-RHS failure-probability bound of `eggsvSolveTrialPadM` on any nonsingular `N`:
a single random `rand` makes `eggsvSolveTrialPadM` return `some (N⁻¹ * C)` for EVERY `C`
simultaneously with failure probability at most `eggsvSolveFailNum q s / |F|`. -/
theorem eggsvSolveTrialPadM_forall_rhs_failProb_le {F : Type} [Field F] [DecidableEq F]
    [Fintype F] {ω c : ℝ} (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F) (hN : IsUnit N) :
    failProb (fun rand : EggsvSolveRand q s F =>
        ∀ C : Matrix (Fin (q * s)) (Fin s) F,
          (eggsvSolveTrialPadM hmm hq C rand).eval (fieldBBOracle N) = some (N⁻¹ * C)) ≤
      (eggsvSolveFailNum q s : ℝ) / (Fintype.card F : ℝ) := by
  let Ω₁ := ((Fin (benesParamCount (q * s)) → F) × (Fin (benesParamCount (q * s)) → F)) ×
    (Fin q → F)
  let Good₁ : Ω₁ → Prop := fun ω₁ => IsGoodEggsvCond N ω₁.1.1 ω₁.1.2 ω₁.2
  let η₂ : ℝ := (6 * (q : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) /
    (Fintype.card F : ℝ)
  have hcond : ∀ ω₁ : Ω₁, Good₁ ω₁ →
      failProb (fun θ_mba : Fin q → BenesPair s F =>
        ∀ C : Matrix (Fin (q * s)) (Fin s) F,
          (eggsvSolveTrialPadM hmm hq C (ω₁, θ_mba)).eval (fieldBBOracle N) = some (N⁻¹ * C)) ≤
      η₂ := by
    intro ⟨⟨θ₁, θ₂⟩, d⟩ hgood
    set Nhat := eggsvPreconditioned N θ₁ θ₂ d
    set H := blockHankel Nhat (sparseProj q s)
    have hfac := eggsv_factorization_of_good hN hgood
    rcases hgood with ⟨hd_ne, _, _, hT_units⟩
    have hregT : IsStronglyBlockRegular (blockRevMat q s * H) := by
      intro k hk
      have hu := hT_units k hk
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
      exact hu
    let H_blk : Fin (2 * q - 1) → Matrix (Fin s) (Fin s) F :=
      fun k => (sparseProj q s)ᵀ * (Nhat ^ (k.1 + 1) * sparseProj q s)
    have hH_blk : ∀ i j : Fin q,
        blockEntry H i j = H_blk ⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩ := by
      intro i j; ext a b
      simp only [blockEntry_apply, H, blockHankel_block, H_blk, Matrix.mul_assoc]
    have hmba := mbaBlockHankelSolveM_forall_rhs_failProb_le hmm hq H H_blk hH_blk hregT
    refine (failProb_mono ?_).trans hmba
    intro θ_mba hsol_all C
    let C_cond := blockDiagScalar (s := s) d * (benesMat (q * s) θ₁ * C)
    let Y := leftBlockKrylov Nhat (sparseProj q s) * C_cond
    have hsol := hsol_all Y
    have hU : ∀ k : Fin (2 * q - 1),
        (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) (2 * q - 1)
          ((applyEggsvPrecondM θ₁ θ₂ d (sparseProj q s)).eval (fieldBBOracle N))).eval
            (fieldBBOracle N) k = Nhat ^ (k.1 + 1) * sparseProj q s := by
      intro k
      rw [eval_krylovSeqM (fieldBBOracle N) (applyEggsvPrecondM θ₁ θ₂ d) (Nhat * ·)
        (eval_applyEggsvPrecondM N θ₁ θ₂ d), eval_applyEggsvPrecondM]
      have hiter : ∀ (t : ℕ) (X : Matrix (Fin (q * s)) (Fin s) F),
          ((Nhat * ·)^[t]) X = Nhat ^ t * X := fun t => by
        induction t with
        | zero => intro X; simp
        | succ t ih => intro X; rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.mul_assoc]
      rw [hiter, pow_succ, Matrix.mul_assoc]
    have hCseq : ∀ i : Fin q,
        (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) q C_cond).eval (fieldBBOracle N) i =
          Nhat ^ i.1 * C_cond := by
      intro i
      rw [eval_krylovSeqM (fieldBBOracle N) (applyEggsvPrecondM θ₁ θ₂ d) (Nhat * ·)
        (eval_applyEggsvPrecondM N θ₁ θ₂ d)]
      have hiter : ∀ (t : ℕ) (X : Matrix (Fin (q * s)) (Fin s) F),
          ((Nhat * ·)^[t]) X = Nhat ^ t * X := fun t => by
        induction t with
        | zero => intro X; simp
        | succ t ih => intro X; rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.mul_assoc]
      exact hiter i.1 C_cond
    have hH_eq : (fun k : Fin (2 * q - 1) =>
        (sparseProj q s)ᵀ * (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) (2 * q - 1)
          ((applyEggsvPrecondM θ₁ θ₂ d (sparseProj q s)).eval (fieldBBOracle N))).eval
            (fieldBBOracle N) k) = H_blk := funext fun k => by rw [hU k]
    have hY_eq : blockColOf (fun i : Fin q => (sparseProj q s)ᵀ *
        (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) q C_cond).eval (fieldBBOracle N) i) = Y := by
      have : (fun i : Fin q => (sparseProj q s)ᵀ *
          (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) q C_cond).eval (fieldBBOracle N) i) =
          fun i : Fin q => (sparseProj q s)ᵀ * (Nhat ^ i.1 * C_cond) :=
        funext fun i => by rw [hCseq i]
      rw [this]
      exact leftBlockKrylov_mul_eq_blockColOf Nhat (sparseProj q s) C_cond
    have hW_eq : (∑ i : Fin q, Nhat ^ i.1 * blockColOf fun _ => toBlockCol (H⁻¹ * Y) i) =
        Nhat⁻¹ * C_cond := by
      have hsp : ∀ i : Fin q, blockColOf (fun _ : Fin q => toBlockCol (H⁻¹ * Y) i) =
          sparseProj q s * toBlockCol (H⁻¹ * Y) i :=
        fun i => (sparseProj_mul_eq_blockColOf _).symm
      simp_rw [hsp]
      rw [rightBlockKrylov_mul_eq_sum]
      have hinv_eq : Nhat⁻¹ = rightBlockKrylov Nhat (sparseProj q s) * H⁻¹ *
          leftBlockKrylov Nhat (sparseProj q s) := hfac.2.2.2.2
      rw [hinv_eq]
      simp only [Y, Matrix.mul_assoc]
    have hX_eq : benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond)) =
        N⁻¹ * C := by
      have hD_unit : IsUnit (blockDiagScalar (s := s) d) := by
        rw [Matrix.isUnit_iff_isUnit_det, det_blockDiagScalar, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero s (hd_ne i)
      have hP_unit : IsUnit (benesMat (q * s) θ₁) := isUnit_benesMat _ θ₁
      have hNhat_mul : Nhat * Nhat⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Nhat ((Matrix.isUnit_iff_isUnit_det Nhat).mp hfac.1)
      have hNN : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).mp hN)
      have hDP_inv : (blockDiagScalar (s := s) d * benesMat (q * s) θ₁)⁻¹ *
          (blockDiagScalar (s := s) d * benesMat (q * s) θ₁) = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hD_unit.mul hP_unit))
      have hmul : N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond))) =
          C := by
        have hDP : (blockDiagScalar (s := s) d * benesMat (q * s) θ₁) *
            (N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond)))) =
            (blockDiagScalar (s := s) d * benesMat (q * s) θ₁) * C := by
          calc (blockDiagScalar (s := s) d * benesMat (q * s) θ₁) *
                (N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond))))
              = (Nhat * Nhat⁻¹) * C_cond := by
                  simp only [Nhat, eggsvPreconditioned_eq, Matrix.mul_assoc]
            _ = C_cond := by rw [hNhat_mul, Matrix.one_mul]
            _ = (blockDiagScalar (s := s) d * benesMat (q * s) θ₁) * C := by
                  simp only [C_cond, Matrix.mul_assoc]
        calc N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond)))
            = ((blockDiagScalar (s := s) d * benesMat (q * s) θ₁)⁻¹ *
                (blockDiagScalar (s := s) d * benesMat (q * s) θ₁)) *
                (N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond)))) := by
                rw [hDP_inv, Matrix.one_mul]
          _ = (blockDiagScalar (s := s) d * benesMat (q * s) θ₁)⁻¹ *
                ((blockDiagScalar (s := s) d * benesMat (q * s) θ₁) *
                  (N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond))))) :=
                Matrix.mul_assoc _ _ _
          _ = (blockDiagScalar (s := s) d * benesMat (q * s) θ₁)⁻¹ *
                ((blockDiagScalar (s := s) d * benesMat (q * s) θ₁) * C) := by rw [hDP]
          _ = ((blockDiagScalar (s := s) d * benesMat (q * s) θ₁)⁻¹ *
                (blockDiagScalar (s := s) d * benesMat (q * s) θ₁)) * C :=
                (Matrix.mul_assoc _ _ _).symm
          _ = C := by rw [hDP_inv, Matrix.one_mul]
      calc benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond))
          = (N⁻¹ * N) * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond))) :=
              by rw [hNN, Matrix.one_mul]
        _ = N⁻¹ * (N * (benesMat (q * s) θ₂ * (blockDiagScalar (s := s) d * (Nhat⁻¹ * C_cond)))) :=
              Matrix.mul_assoc _ _ _
        _ = N⁻¹ * C := by rw [hmul]
    have hNN' : N * (N⁻¹ * C) = C := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det N).mp hN),
        Matrix.one_mul]
    simp only [eggsvSolveTrialPadM, eval_bind, eval_liftFieldOp, eval_seqFinM,
      eval_applySparseProjTBlockM, eval_applyBenesBlockM, eval_applyBlockDiagBlockM]
    change (match (mbaBlockHankelSolveM hmm hq
      (fun k : Fin (2 * q - 1) => (sparseProj q s)ᵀ *
        (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) (2 * q - 1)
          ((applyEggsvPrecondM θ₁ θ₂ d (sparseProj q s)).eval (fieldBBOracle N))).eval
            (fieldBBOracle N) k)
      (blockColOf fun i : Fin q => (sparseProj q s)ᵀ *
        (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) q C_cond).eval (fieldBBOracle N) i)
      θ_mba).eval fieldOpOracle with
      | none => pure none
      | some Z => do
          let W ← hornerEvalM (applyEggsvPrecondM θ₁ θ₂ d)
            (fun A B => liftFieldOp (matAddM A B)) q
            (fun i => blockColOf fun _ => toBlockCol Z i)
          let W1 ← liftFieldOp (applyBlockDiagBlockM d W)
          let X ← liftFieldOp (applyBenesBlockM (q * s) θ₂ W1)
          let NX ← matBlockM X
          let ok ← liftFieldOp (matEqM NX C)
          if ok then pure (some X) else pure none).eval (fieldBBOracle N) = some (N⁻¹ * C)
    rw [hH_eq, hY_eq, hsol]
    simp only [eval_bind, eval_liftFieldOp, eval_matBlockM, eval_applyBlockDiagBlockM,
      eval_applyBenesBlockM, eval_matEqM]
    rw [eval_hornerEvalM (fieldBBOracle N) Nhat (applyEggsvPrecondM θ₁ θ₂ d)
      (fun A B => liftFieldOp (matAddM A B)) (eval_applyEggsvPrecondM N θ₁ θ₂ d)
      (fun A B => by simp [eval_liftFieldOp, eval_matAddM])]
    simp only [hW_eq, hX_eq, hNN', decide_true, ↓reduceIte, eval_pure]
  have htot := failProb_prod_cond_le Good₁
    (fun ω₁ θ_mba => ∀ C : Matrix (Fin (q * s)) (Fin s) F,
      (eggsvSolveTrialPadM hmm hq C (ω₁, θ_mba)).eval (fieldBBOracle N) = some (N⁻¹ * C))
    (by positivity) hcond
  have hfp1 := eggsv_block_projections_failProb_le N hN
  refine htot.trans ?_
  have hsum_eq : (eggsvFailNum q s : ℝ) / (Fintype.card F : ℝ) + η₂ =
      (eggsvSolveFailNum q s : ℝ) / (Fintype.card F : ℝ) := by
    simp only [η₂, eggsvSolveFailNum]; push_cast; ring
  linarith

/-- Failure-probability bound of `eggsvSolveTrialPadM` on any nonsingular `N`. -/
theorem eggsvSolveTrialPadM_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F) (hN : IsUnit N)
    (C : Matrix (Fin (q * s)) (Fin s) F) :
    failProb (fun rand : EggsvSolveRand q s F =>
        (eggsvSolveTrialPadM hmm hq C rand).eval (fieldBBOracle N) = some (N⁻¹ * C)) ≤
      (eggsvSolveFailNum q s : ℝ) / (Fintype.card F : ℝ) :=
  (failProb_mono fun _ h => h C).trans
    (eggsvSolveTrialPadM_forall_rhs_failProb_le hmm hq N hN)

/-- Worst-case block-oracle cost envelope of a single padded EGGSV solve trial with `q` blocks
of size `s` and block-product weight `L_blk`. -/
@[expose] noncomputable def eggsvPadCostBound (ω c : ℝ) (q s L_blk : ℕ) : ℝ :=
  4 * (q : ℝ) * (L_blk : ℝ) +
  72 * ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) +
  120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
    ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
    (c * (s : ℝ) ^ ω)

/-- Explicit sum expansion of `eggsvPadCostBound`. -/
theorem eggsvPadCostBound_eq (ω c : ℝ) (q s L_blk : ℕ) :
    eggsvPadCostBound ω c q s L_blk =
      4 * (q : ℝ) * (L_blk : ℝ) +
      72 * ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) +
      120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
        (c * (s : ℝ) ^ ω) :=
  rfl

/-- Unconditional worst-case weighted query cost of `eggsvSolveTrialPadM` against an arbitrary
(possibly nonlinear) block oracle `fieldBBOracleFun f`. -/
theorem cost_eggsvSolveTrialPadM_fun_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (f : Matrix (Fin (q * s)) (Fin s) F → Matrix (Fin (q * s)) (Fin s) F) (L_blk : ℕ)
    (C : Matrix (Fin (q * s)) (Fin s) F) (rand : EggsvSolveRand q s F) :
    (((eggsvSolveTrialPadM hmm hq C rand).cost (fieldBBOracleFun f)
      (fieldBBWeight L_blk) : ℕ) : ℝ) ≤ eggsvPadCostBound ω c q s L_blk := by
  rw [eggsvPadCostBound_eq]
  rcases rand with ⟨⟨⟨θ₁, θ₂⟩, d⟩, θ_mba⟩
  let C_pre : ℕ := L_blk + 12 * (q * s) * s * Nat.clog 2 (q * s) + 2 * (q * s) * s
  have hstep : ∀ X, (applyEggsvPrecondM θ₁ θ₂ d X).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) ≤
      C_pre := fun X => cost_applyEggsvPrecondM_fun_le f L_blk θ₁ θ₂ d X
  have hqs_clog : Nat.clog 2 s ≤ Nat.clog 2 (q * s) :=
    Nat.clog_mono_right 2 (Nat.le_mul_of_pos_left s (by omega))
  have hqs_sq : (q : ℝ) * (s : ℝ) ^ 2 ≤ ((q * s : ℕ) : ℝ) ^ 2 := by
    have : q * (s * s) ≤ (q * s) * (q * s) := by
      have : s ≤ q * s := Nat.le_mul_of_pos_left s (by omega)
      nlinarith
    have hcast : ((q * (s * s) : ℕ) : ℝ) ≤ (((q * s) * (q * s) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith
  have hqs_clog_le : (q : ℝ) * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) ≤
      ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) := by
    have h1 : (Nat.clog 2 s : ℝ) ≤ ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.clog 2 s ≤ Nat.clog 2 (q * s) + 1)
    exact mul_le_mul hqs_sq h1 (by positivity) (by positivity)
  have hnat_bound : ∀ (mba_cost : ℕ) (tail_cost : ℕ),
      (mba_cost : ℝ) ≤ 120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
          (c * (s : ℝ) ^ ω) +
        12 * (q : ℝ) * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) →
      tail_cost ≤ (q - 1) * (C_pre + q * s * s) +
        (q * s * s + 6 * (q * s) * s * Nat.clog 2 (q * s) + L_blk + 2 * (q * s * s)) →
      ((C_pre + (2 * q - 2) * C_pre + (2 * q - 1) * (q * s * s) +
        6 * (q * s) * s * Nat.clog 2 (q * s) + q * s * s +
        (q - 1) * C_pre + q * (q * s * s) + mba_cost + tail_cost : ℕ) : ℝ) ≤
        4 * (q : ℝ) * (L_blk : ℝ) +
        72 * ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) +
        120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
          (c * (s : ℝ) ^ ω) := by
    intro mba_cost tail_cost hmba htail
    have hnon_mba : (C_pre + (2 * q - 2) * C_pre + (2 * q - 1) * (q * s * s) +
        6 * (q * s) * s * Nat.clog 2 (q * s) + q * s * s +
        (q - 1) * C_pre + q * (q * s * s) + tail_cost : ℕ) ≤
        4 * q * L_blk + 60 * (q * s) * (q * s) * (Nat.clog 2 (q * s) + 1) := by
      have h1 : C_pre + (2 * q - 2) * C_pre + (q - 1) * C_pre + (q - 1) * C_pre =
          (4 * q - 3) * C_pre := by
        have hq1 : 1 + (2 * q - 2) + (q - 1) + (q - 1) = 4 * q - 3 := by omega
        calc C_pre + (2 * q - 2) * C_pre + (q - 1) * C_pre + (q - 1) * C_pre
            = (1 + (2 * q - 2) + (q - 1) + (q - 1)) * C_pre := by ring
          _ = (4 * q - 3) * C_pre := by rw [hq1]
      have h2 : (4 * q - 3) * C_pre + L_blk ≤ 4 * q * C_pre := by
        have : (4 * q - 3) + 1 ≤ 4 * q := by omega
        have hL : L_blk ≤ C_pre := by dsimp only [C_pre]; omega
        calc (4 * q - 3) * C_pre + L_blk
            ≤ (4 * q - 3) * C_pre + C_pre := by omega
          _ = ((4 * q - 3) + 1) * C_pre := by ring
          _ ≤ 4 * q * C_pre := Nat.mul_le_mul_right C_pre this
      have h3 : 4 * q * C_pre =
          4 * q * L_blk + 48 * (q * s) * (q * s) * Nat.clog 2 (q * s) + 8 * (q * s) * (q * s) := by
        dsimp only [C_pre]; ring
      have h4 : (2 * q - 1) * (q * s * s) + q * (q * s * s) + (q - 1) * (q * s * s) ≤
          4 * (q * s) * (q * s) := by
        have : (2 * q - 1) + q + (q - 1) ≤ 4 * q := by omega
        calc (2 * q - 1) * (q * s * s) + q * (q * s * s) + (q - 1) * (q * s * s)
            = ((2 * q - 1) + q + (q - 1)) * (q * s * s) := by ring
          _ ≤ (4 * q) * (q * s * s) := Nat.mul_le_mul_right _ this
          _ = 4 * (q * s) * (q * s) := by ring
      have h5 : 12 * (q * s) * s * Nat.clog 2 (q * s) ≤
          12 * (q * s) * (q * s) * Nat.clog 2 (q * s) := by
        have : s ≤ q * s := Nat.le_mul_of_pos_left s (by omega)
        have h1' : (q * s) * s ≤ (q * s) * (q * s) := Nat.mul_le_mul_left _ this
        have h2' : 12 * ((q * s) * s) ≤ 12 * ((q * s) * (q * s)) := Nat.mul_le_mul_left _ h1'
        have h3' := Nat.mul_le_mul_right (Nat.clog 2 (q * s)) h2'
        simpa [Nat.mul_assoc] using h3'
      have h6 : 4 * (q * s * s) ≤ 4 * (q * s) * (q * s) := by
        have : s ≤ q * s := Nat.le_mul_of_pos_left s (by omega)
        nlinarith
      have hsplit_tail : (q - 1) * (C_pre + q * s * s) =
          (q - 1) * C_pre + (q - 1) * (q * s * s) := by ring
      rw [hsplit_tail] at htail
      have hsum_clog : 6 * (q * s) * s * Nat.clog 2 (q * s) +
          6 * (q * s) * s * Nat.clog 2 (q * s) = 12 * (q * s) * s * Nat.clog 2 (q * s) := by ring
      have hadd_sq : 48 * (q * s) * (q * s) * Nat.clog 2 (q * s) +
          12 * (q * s) * (q * s) * Nat.clog 2 (q * s) =
          60 * (q * s) * (q * s) * Nat.clog 2 (q * s) := by ring
      have hadd_c : 8 * (q * s) * (q * s) + 4 * (q * s) * (q * s) + 4 * (q * s) * (q * s) ≤
          60 * (q * s) * (q * s) := by
        have h16 : 8 * (q * s) * (q * s) + 4 * (q * s) * (q * s) + 4 * (q * s) * (q * s) =
            16 * ((q * s) * (q * s)) := by ring
        have h60 : 60 * (q * s) * (q * s) = 60 * ((q * s) * (q * s)) := by ring
        rw [h16, h60]
        exact Nat.mul_le_mul_right _ (by omega)
      have h4s : q * s * s + q * s * s + 2 * (q * s * s) = 4 * (q * s * s) := by ring
      have hgoal_expand : 4 * q * L_blk + 60 * (q * s) * (q * s) * (Nat.clog 2 (q * s) + 1) =
          4 * q * L_blk + 60 * (q * s) * (q * s) * Nat.clog 2 (q * s) +
          60 * (q * s) * (q * s) := by ring
      omega
    have hnonR : ((C_pre + (2 * q - 2) * C_pre + (2 * q - 1) * (q * s * s) +
        6 * (q * s) * s * Nat.clog 2 (q * s) + q * s * s +
        (q - 1) * C_pre + q * (q * s * s) + tail_cost : ℕ) : ℝ) ≤
        4 * (q : ℝ) * (L_blk : ℝ) +
        60 * ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) := by
      have hcast : ((4 * q * L_blk + 60 * (q * s) * (q * s) * (Nat.clog 2 (q * s) + 1) : ℕ) : ℝ) =
          4 * (q : ℝ) * (L_blk : ℝ) +
          60 * ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [← hcast]; exact_mod_cast hnon_mba
    push_cast at hmba hqs_clog_le hnonR ⊢
    linarith
  simp only [eggsvSolveTrialPadM, cost_bind, cost_liftFieldOp_fun, cost_seqFinM,
    eval_liftFieldOp_fun]
  set u1 := (applyEggsvPrecondM θ₁ θ₂ d (sparseProj q s)).eval (fieldBBOracleFun f)
  set U_seq := (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) (2 * q - 1) u1).eval (fieldBBOracleFun f)
  set H_blk := (seqFinM fun k : Fin (2 * q - 1) =>
    liftFieldOp (applySparseProjTBlockM (U_seq k))).eval (fieldBBOracleFun f)
  set C1 := (applyBenesBlockM (q * s) θ₁ C).eval fieldOpOracle
  set C_cond := (applyBlockDiagBlockM d C1).eval fieldOpOracle
  set C_seq := (krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) q C_cond).eval (fieldBBOracleFun f)
  set Y := blockColOf ((seqFinM fun i : Fin q =>
    liftFieldOp (applySparseProjTBlockM (C_seq i))).eval (fieldBBOracleFun f))
  have hc_u1 := hstep (sparseProj q s)
  have hc_Useq := cost_krylovSeqM_le (fieldBBOracleFun f) (fieldBBWeight L_blk)
    (applyEggsvPrecondM θ₁ θ₂ d) C_pre hstep (2 * q - 1) u1
  have hc_Hblk : (∑ k : Fin (2 * q - 1),
      (applySparseProjTBlockM (U_seq k)).countQueries fieldOpOracle) ≤
      (2 * q - 1) * (q * s * s) := by
    calc _ ≤ ∑ _k : Fin (2 * q - 1), (q * s * s) :=
          Finset.sum_le_sum fun k _ => countQueries_applySparseProjTBlockM_le _
      _ = (2 * q - 1) * (q * s * s) := by simp
  have hc_C1 := countQueries_applyBenesBlockM_le (q * s) θ₁ C
  have hc_Cc := countQueries_applyBlockDiagBlockM d C1
  have hc_Cseq := cost_krylovSeqM_le (fieldBBOracleFun f) (fieldBBWeight L_blk)
    (applyEggsvPrecondM θ₁ θ₂ d) C_pre hstep q C_cond
  have hc_Yblk : (∑ i : Fin q,
      (applySparseProjTBlockM (C_seq i)).countQueries fieldOpOracle) ≤ q * (q * s * s) := by
    calc _ ≤ ∑ _i : Fin q, (q * s * s) :=
          Finset.sum_le_sum fun i _ => countQueries_applySparseProjTBlockM_le _
      _ = q * (q * s * s) := by simp
  have hc_mba := countQueries_mbaBlockHankelSolveM_le hmm hω hc hq hs H_blk Y θ_mba
  have hc_tail : ∀ oZ : Option (Matrix (Fin (q * s)) (Fin s) F),
      (match oZ with
        | none => (pure none : FreeM (FieldBBQuery F (q * s) s)
            (Option (Matrix (Fin (q * s)) (Fin s) F)))
        | some Z => do
            let W ← hornerEvalM (applyEggsvPrecondM θ₁ θ₂ d)
              (fun A B => liftFieldOp (matAddM A B)) q
              (fun i => blockColOf fun _ => toBlockCol Z i)
            let W1 ← liftFieldOp (applyBlockDiagBlockM d W)
            let X ← liftFieldOp (applyBenesBlockM (q * s) θ₂ W1)
            let NX ← matBlockM X
            let ok ← liftFieldOp (matEqM NX C)
            if ok then pure (some X) else pure none).cost
        (fieldBBOracleFun f) (fieldBBWeight L_blk) ≤
      (q - 1) * (C_pre + q * s * s) + (q * s * s + 6 * (q * s) * s * Nat.clog 2 (q * s) +
        L_blk + 2 * (q * s * s)) := by
    intro oZ
    cases oZ with
    | none => simp
    | some Z =>
        simp only [cost_bind, cost_liftFieldOp_fun, cost_matBlockM_fun, eval_liftFieldOp_fun,
          eval_matBlockM_fun, countQueries_applyBlockDiagBlockM]
        set W := (hornerEvalM (applyEggsvPrecondM θ₁ θ₂ d)
          (fun A B => liftFieldOp (matAddM A B)) q
          (fun i => blockColOf fun _ => toBlockCol Z i)).eval (fieldBBOracleFun f)
        set W1 := (applyBlockDiagBlockM d W).eval fieldOpOracle
        set X := (applyBenesBlockM (q * s) θ₂ W1).eval fieldOpOracle
        have hh := cost_hornerEvalM_le (fieldBBOracleFun f) (fieldBBWeight L_blk)
          (applyEggsvPrecondM θ₁ θ₂ d) (fun A B => liftFieldOp (matAddM A B))
          C_pre (q * s * s) hstep
          (fun A B => by rw [cost_liftFieldOp_fun, countQueries_matAddM])
          q (fun i => blockColOf fun _ => toBlockCol Z i)
        have hb := countQueries_applyBenesBlockM_le (q * s) θ₂ W1
        have heq := countQueries_matEqM (f X) C
        have hif : (if ((matEqM (f X) C).eval fieldOpOracle) then
            (pure (some X) : FreeM (FieldBBQuery F (q * s) s)
              (Option (Matrix (Fin (q * s)) (Fin s) F)))
            else pure none).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) = 0 := by
          split_ifs <;> rfl
        rw [hif, add_zero]
        omega
  have hsub2 : 2 * q - 1 - 1 = 2 * q - 2 := by omega
  rw [hsub2] at hc_Useq
  have ht := hc_tail ((mbaBlockHankelSolveM hmm hq H_blk Y θ_mba).eval fieldOpOracle)
  have hle_nat :
      (applyEggsvPrecondM θ₁ θ₂ d (sparseProj q s)).cost (fieldBBOracleFun f)
          (fieldBBWeight L_blk) +
      ((krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) (2 * q - 1) u1).cost (fieldBBOracleFun f)
          (fieldBBWeight L_blk) +
        ((∑ x : Fin (2 * q - 1), (applySparseProjTBlockM (U_seq x)).countQueries fieldOpOracle) +
          ((applyBenesBlockM (q * s) θ₁ C).countQueries fieldOpOracle +
            ((applyBlockDiagBlockM d C1).countQueries fieldOpOracle +
              ((krylovSeqM (applyEggsvPrecondM θ₁ θ₂ d) q C_cond).cost (fieldBBOracleFun f)
                  (fieldBBWeight L_blk) +
                ((∑ x : Fin q, (applySparseProjTBlockM (C_seq x)).countQueries fieldOpOracle) +
                  ((mbaBlockHankelSolveM hmm hq H_blk Y θ_mba).countQueries fieldOpOracle +
                    (match (mbaBlockHankelSolveM hmm hq H_blk Y θ_mba).eval fieldOpOracle with
                      | none => (pure none : FreeM (FieldBBQuery F (q * s) s)
                          (Option (Matrix (Fin (q * s)) (Fin s) F)))
                      | some Z => do
                          let W ← hornerEvalM (applyEggsvPrecondM θ₁ θ₂ d)
                            (fun A B => liftFieldOp (matAddM A B)) q
                            (fun i => blockColOf fun _ => toBlockCol Z i)
                          let W1 ← liftFieldOp (applyBlockDiagBlockM d W)
                          let X ← liftFieldOp (applyBenesBlockM (q * s) θ₂ W1)
                          let NX ← matBlockM X
                          let ok ← liftFieldOp (matEqM NX C)
                          if ok then pure (some X) else pure none).cost
                      (fieldBBOracleFun f) (fieldBBWeight L_blk)))))))) ≤
      C_pre + (2 * q - 2) * C_pre + (2 * q - 1) * (q * s * s) +
        6 * (q * s) * s * Nat.clog 2 (q * s) + q * s * s +
        (q - 1) * C_pre + q * (q * s * s) +
        (mbaBlockHankelSolveM hmm hq H_blk Y θ_mba).countQueries fieldOpOracle +
        ((q - 1) * (C_pre + q * s * s) + (q * s * s + 6 * (q * s) * s * Nat.clog 2 (q * s) +
          L_blk + 2 * (q * s * s))) := by
    omega
  refine (show (_ : ℝ) ≤ ((C_pre + (2 * q - 2) * C_pre + (2 * q - 1) * (q * s * s) +
        6 * (q * s) * s * Nat.clog 2 (q * s) + q * s * s +
        (q - 1) * C_pre + q * (q * s * s) +
        (mbaBlockHankelSolveM hmm hq H_blk Y θ_mba).countQueries fieldOpOracle +
        ((q - 1) * (C_pre + q * s * s) + (q * s * s + 6 * (q * s) * s * Nat.clog 2 (q * s) +
          L_blk + 2 * (q * s * s))) : ℕ) : ℝ) by exact_mod_cast hle_nat).trans ?_
  exact hnat_bound _ _ hc_mba le_rfl

/-- Unconditional worst-case weighted query cost of `eggsvSolveTrialPadM` in `FieldBBQuery`. -/
theorem cost_eggsvSolveTrialPadM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F) (L_blk : ℕ)
    (C : Matrix (Fin (q * s)) (Fin s) F) (rand : EggsvSolveRand q s F) :
    (((eggsvSolveTrialPadM hmm hq C rand).cost (fieldBBOracle N) (fieldBBWeight L_blk) : ℕ) : ℝ) ≤
      eggsvPadCostBound ω c q s L_blk := by
  rw [fieldBBOracle_eq_fun N]
  exact cost_eggsvSolveTrialPadM_fun_le hmm hω hc hq hs (N * ·) L_blk C rand

/-! ### Unpadded `m × m` verified sparse-block solve trial & Theorem 4.2 (`thm:param-solve`) -/

/-- Padded block count `q = (m + s - 1) / s` for dimension `m` and block size `s`. -/
@[expose] def paddedBlockCount (m s : ℕ) : ℕ :=
  (m + s - 1) / s

theorem paddedBlockCount_spec {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    1 ≤ paddedBlockCount m s ∧ m ≤ paddedBlockCount m s * s ∧
      paddedBlockCount m s * s ≤ m + s - 1 := by
  unfold paddedBlockCount
  have h1 : 1 ≤ (m + s - 1) / s := Nat.div_pos (by omega) (by omega)
  have hmod := Nat.div_add_mod (m + s - 1) s
  have hlt : (m + s - 1) % s < s := Nat.mod_lt _ (by omega)
  refine ⟨h1, ?_, ?_⟩
  · have : (m + s - 1) / s * s = s * ((m + s - 1) / s) := Nat.mul_comm _ _
    omega
  · have : (m + s - 1) / s * s = s * ((m + s - 1) / s) := Nat.mul_comm _ _
    omega

/-- `paddedBlockCount m 1 = m`. -/
theorem paddedBlockCount_one (m : ℕ) : paddedBlockCount m 1 = m := by
  unfold paddedBlockCount; simp

/-- `paddedBlockCount m s ≤ m` for `m ≥ 1` and `s ≥ 1`. -/
theorem paddedBlockCount_le_self {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    paddedBlockCount m s ≤ m := by
  unfold paddedBlockCount
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < s)]
  have hle : m ≤ m * s := Nat.le_mul_of_pos_right m (by omega)
  have hcomm : m * s = s * m := Nat.mul_comm m s
  omega

/-- Monotonicity of `paddedBlockCount r (min r s) ≤ paddedBlockCount m s` for `1 ≤ r ≤ m` and
`1 ≤ s ≤ m`. -/
theorem paddedBlockCount_min_le {m s r : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 1 ≤ r) (hrm : r ≤ m) :
    paddedBlockCount r (min r s) ≤ paddedBlockCount m s := by
  by_cases hrs : r ≤ s
  · rw [min_eq_left hrs]
    have h1 : paddedBlockCount r r = 1 := by
      unfold paddedBlockCount
      have : r + r - 1 = r + (r - 1) := by omega
      rw [this, Nat.add_div_left _ (by omega : 0 < r), Nat.div_eq_of_lt (by omega)]
    rw [h1]
    exact (paddedBlockCount_spec hm hs).1
  · rw [min_eq_right (by omega : s ≤ r)]
    unfold paddedBlockCount
    exact Nat.div_le_div_right (by omega)

/-- One verified single-sided EGGSV sparse-block solve trial for an arbitrary `m × m` system
`M * X = C` (`1 ≤ m`, `1 ≤ s`, `C ∈ F^{m × s}`), using ONLY forward products by `M`. -/
noncomputable def eggsvSolveTrialM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (C : Matrix (Fin m) (Fin s) F) (rand : EggsvSolveRand (paddedBlockCount m s) s F) :
    FreeM (FieldBBQuery F m s) (Option (Matrix (Fin m) (Fin s) F)) := do
  have hspec := paddedBlockCount_spec hm hs
  let oX ← compileBlockSub (applyPadMatrixIdM hspec.2.1)
    (eggsvSolveTrialPadM hmm hspec.1 (padBlockZero hspec.2.1 C) rand)
  pure (oX.map (restrictBlockTop hspec.2.1))

/-- Unconditional verification soundness of `eggsvSolveTrialM`: for ANY `M ∈ F^{m × m}` (even
singular), returning `some X` guarantees `M * X = C`. -/
theorem eggsvSolveTrialM_sound {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (M : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin m) (Fin s) F)
    (rand : EggsvSolveRand (paddedBlockCount m s) s F) (X : Matrix (Fin m) (Fin s) F)
    (h : (eggsvSolveTrialM hmm hm hs C rand).eval (fieldBBOracle M) = some X) :
    M * X = C := by
  have hspec := paddedBlockCount_spec hm hs
  simp only [eggsvSolveTrialM, eval_bind, eval_pure,
    eval_compileBlockSub (padMatrixId hspec.2.1 M) M (applyPadMatrixIdM hspec.2.1)
      (eval_applyPadMatrixIdM hspec.2.1 M)] at h
  cases ho : (eggsvSolveTrialPadM hmm hspec.1 (padBlockZero hspec.2.1 C) rand).eval
      (fieldBBOracle (padMatrixId hspec.2.1 M)) with
  | none => rw [ho] at h; simp at h
  | some Xpad =>
      rw [ho] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact restrictBlockTop_mul_of_pad hspec.2.1 M Xpad C
        (eggsvSolveTrialPadM_sound hmm hspec.1 (padMatrixId hspec.2.1 M)
          (padBlockZero hspec.2.1 C) rand Xpad ho)

/-- Simultaneous-RHS failure-probability bound of `eggsvSolveTrialM` on nonsingular
`M ∈ F^{m × m}`: a single random `rand` makes `eggsvSolveTrialM` return `some (M⁻¹ * C)` for
EVERY `C ∈ F^{m × s}` simultaneously with failure probability at most
`eggsvSolveFailNum (paddedBlockCount m s) s / |F|`. -/
theorem eggsvSolveTrialM_forall_rhs_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (M : Matrix (Fin m) (Fin m) F) (hM : IsUnit M) :
    failProb (fun rand : EggsvSolveRand (paddedBlockCount m s) s F =>
        ∀ C : Matrix (Fin m) (Fin s) F,
          (eggsvSolveTrialM hmm hm hs C rand).eval (fieldBBOracle M) = some (M⁻¹ * C)) ≤
      (eggsvSolveFailNum (paddedBlockCount m s) s : ℝ) / (Fintype.card F : ℝ) := by
  have hspec := paddedBlockCount_spec hm hs
  have hP_unit := isUnit_padMatrixId hspec.2.1 hM
  refine (failProb_mono ?_).trans
    (eggsvSolveTrialPadM_forall_rhs_failProb_le hmm hspec.1 (padMatrixId hspec.2.1 M) hP_unit)
  intro rand hok C
  simp only [eggsvSolveTrialM, eval_bind, eval_pure,
    eval_compileBlockSub (padMatrixId hspec.2.1 M) M (applyPadMatrixIdM hspec.2.1)
      (eval_applyPadMatrixIdM hspec.2.1 M), hok (padBlockZero hspec.2.1 C), Option.map_some,
    restrictBlockTop_inv_padBlockZero hspec.2.1 hM C]

/-- Exact failure-probability bound of `eggsvSolveTrialM` on nonsingular `M ∈ F^{m × m}`. -/
theorem eggsvSolveTrialM_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (M : Matrix (Fin m) (Fin m) F) (hM : IsUnit M) (C : Matrix (Fin m) (Fin s) F) :
    failProb (fun rand : EggsvSolveRand (paddedBlockCount m s) s F =>
        (eggsvSolveTrialM hmm hm hs C rand).eval (fieldBBOracle M) = some (M⁻¹ * C)) ≤
      (eggsvSolveFailNum (paddedBlockCount m s) s : ℝ) / (Fintype.card F : ℝ) :=
  (failProb_mono fun _ h => h C).trans
    (eggsvSolveTrialM_forall_rhs_failProb_le hmm hm hs M hM)

/-- Unconditional worst-case query cost of `eggsvSolveTrialM` against an arbitrary (possibly
nonlinear) block oracle `fieldBBOracleFun f`. -/
theorem cost_eggsvSolveTrialM_fun_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (L_blk : ℕ)
    (C : Matrix (Fin m) (Fin s) F) (rand : EggsvSolveRand (paddedBlockCount m s) s F) :
    (((eggsvSolveTrialM hmm hm hs C rand).cost (fieldBBOracleFun f)
      (fieldBBWeight L_blk) : ℕ) : ℝ) ≤
      eggsvPadCostBound ω c (paddedBlockCount m s) s L_blk := by
  have hspec := paddedBlockCount_spec hm hs
  simp only [eggsvSolveTrialM, cost_bind, cost_pure, add_zero]
  have hcomp := cost_compileBlockSub_fun_le f L_blk L_blk
    (applyPadMatrixIdM hspec.2.1)
    (fun X => le_of_eq (cost_applyPadMatrixIdM_fun hspec.2.1 f L_blk X))
    (eggsvSolveTrialPadM hmm hspec.1 (padBlockZero hspec.2.1 C) rand)
  exact (show (_ : ℝ) ≤ _ by exact_mod_cast hcomp).trans
    (cost_eggsvSolveTrialPadM_fun_le hmm hω hc hspec.1 hs _ L_blk
      (padBlockZero hspec.2.1 C) rand)

/-- Unconditional worst-case query cost of `eggsvSolveTrialM` in the block-oracle model
`FieldBBQuery F m s` (valid for ALL `M`, singular or nonsingular). -/
theorem cost_eggsvSolveTrialM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (M : Matrix (Fin m) (Fin m) F) (L_blk : ℕ) (C : Matrix (Fin m) (Fin s) F)
    (rand : EggsvSolveRand (paddedBlockCount m s) s F) :
    (((eggsvSolveTrialM hmm hm hs C rand).cost (fieldBBOracle M) (fieldBBWeight L_blk) : ℕ) : ℝ) ≤
      eggsvPadCostBound ω c (paddedBlockCount m s) s L_blk := by
  rw [fieldBBOracle_eq_fun M]
  exact cost_eggsvSolveTrialM_fun_le hmm hω hc hm hs (M * ·) L_blk C rand

/-- Explicit soft-O cost envelope for one verified sparse-block solve trial in the vector-product
model (`L_blk = s * L_vec`) for `1 ≤ s ≤ m`:
`O(m * L_vec + m^2 * log m + m * (log m)^6 * c * s^(ω - 1))`. -/
@[expose] noncomputable def paramSolveTrialCost (ω c : ℝ) (m s L_vec : ℕ) : ℝ :=
  8 * (m : ℝ) * (L_vec : ℝ) +
  288 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) +
  240000 * (m : ℝ) * ((4 + Nat.clog 2 (2 * m) : ℕ) : ℝ) ^ 2 *
    ((Nat.clog 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) *
    (c * (s : ℝ) ^ (ω - 1))

/-- Unconditional worst-case query cost of `compileBlockFromVec (eggsvSolveTrialM ...)` in the
vector-oracle model `FieldVecQuery F m` (`1 ≤ s ≤ m`). -/
theorem cost_eggsvSolveTrialVecM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {m s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (M : Matrix (Fin m) (Fin m) F) (L_vec : ℕ) (C : Matrix (Fin m) (Fin s) F)
    (rand : EggsvSolveRand (paddedBlockCount m s) s F) :
    (((compileBlockFromVec (eggsvSolveTrialM hmm hm hs C rand)).cost (fieldVecOracle M)
        (fieldVecWeight L_vec) : ℕ) : ℝ) ≤
      paramSolveTrialCost ω c m s L_vec := by
  rw [cost_compileBlockFromVec]
  have hbb := cost_eggsvSolveTrialM_le hmm hω hc hm hs M (s * L_vec) C rand
  rw [eggsvPadCostBound_eq] at hbb
  refine hbb.trans ?_
  set q := paddedBlockCount m s
  have hspec := paddedBlockCount_spec hm hs
  have hqs_le : q * s ≤ 2 * m := by
    have h2 : q * s ≤ m + s - 1 := hspec.2.2
    omega
  have hq_le : q ≤ 2 * m := by
    have : q ≤ q * s := Nat.le_mul_of_pos_right q (by omega)
    omega
  have hqs_R : ((q * s : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hqs_le
  have hterm1 : 4 * (q : ℝ) * ((s * L_vec : ℕ) : ℝ) ≤ 8 * (m : ℝ) * (L_vec : ℝ) := by
    have : 4 * (q : ℝ) * ((s * L_vec : ℕ) : ℝ) = 4 * ((q * s : ℕ) : ℝ) * (L_vec : ℝ) := by
      push_cast; ring
    rw [this]; nlinarith [show (0 : ℝ) ≤ (L_vec : ℝ) by positivity]
  have hterm2 : 72 * ((q * s : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) ≤
      288 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
    have hsq : ((q * s : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hqs_R 2
    have hlog : ((Nat.clog 2 (q * s) + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hqs_le) 1
    have hmul := mul_le_mul hsq hlog (by positivity) (by positivity)
    linarith
  have hterm3 : 120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
      (c * (s : ℝ) ^ ω) ≤
      240000 * (m : ℝ) * ((4 + Nat.clog 2 (2 * m) : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) *
        (c * (s : ℝ) ^ (ω - 1)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ ω = (s : ℝ) * (s : ℝ) ^ (ω - 1) := by
      conv_lhs => rw [show ω = 1 + (ω - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    have hqs_mul : (q : ℝ) * (c * (s : ℝ) ^ ω) ≤ 2 * (m : ℝ) * (c * (s : ℝ) ^ (ω - 1)) := by
      rw [hpow]
      have h1 : (q : ℝ) * (c * ((s : ℝ) * (s : ℝ) ^ (ω - 1))) =
          ((q * s : ℕ) : ℝ) * (c * (s : ℝ) ^ (ω - 1)) := by push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hqs_R (by positivity)
    have hl1 : ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 ≤ ((4 + Nat.clog 2 (2 * m) : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_left (Nat.clog_mono_right 2 hq_le) 4) 2
    have hl2 : ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
        ((Nat.clog 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) 3
    have hl3 : ((Nat.clog 2 q + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hq_le) 1
    have h12 := mul_le_mul hl1 hl2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hl3 (by positivity) (by positivity)
    have hall := mul_le_mul h123 hqs_mul (by positivity) (by positivity)
    linarith
  unfold paramSolveTrialCost
  linarith

/-- **Theorem 4.2 (`thm:param-solve`, `main.tex:622-631`)**:
For any finite field `F` with `|F| ≥ 2 * eggsvSolveFailNum (paddedBlockCount m s) s`, any
nonsingular `M ∈ F^{m × m}` (`1 ≤ s ≤ m`) with vector product cost `L_vec`, any `C ∈ F^{m × s}`,
and any fast matrix multiplication bound `HasMatMulBound F ω c` (`ω ≥ 2`, `c ≥ 1`), the
single-sided verified EGGSV sparse-block solve trial `compileBlockFromVec (eggsvSolveTrialM ...)`
(using ONLY products by `M`, never `Mᵀ`) is a Las Vegas algorithm computing `M⁻¹ * C` with:
1. unconditional soundness (`eval = some X → X = M⁻¹ * C`);
2. single-trial failure probability at most `1 / 2` (so geometric resampling succeeds with
   probability `1`, and `R`-capped resampling fails with probability `≤ (1 / 2) ^ R`);
3. unbounded Las Vegas expected cost at most `2 * paramSolveTrialCost ω c m s L_vec =
   softO(m * L_vec + m^2 + m * s^(ω - 1))`. -/
theorem param_sparse_block_solve {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (hF : 2 * eggsvSolveFailNum (paddedBlockCount m s) s ≤ Fintype.card F)
    (M : Matrix (Fin m) (Fin m) F) (hM : IsUnit M) (L_vec : ℕ)
    (C : Matrix (Fin m) (Fin s) F) :
    let trial := fun rand => compileBlockFromVec (eggsvSolveTrialM hmm hm hs C rand)
    (∀ rand X, (trial rand).eval (fieldVecOracle M) = some X → X = M⁻¹ * C) ∧
    failProb (fun rand => ((trial rand).eval (fieldVecOracle M)).isSome) ≤ 1 / 2 ∧
    lasVegasExpectedCost trial (fieldVecOracle M) (fieldVecWeight L_vec) ≤
      2 * paramSolveTrialCost ω c m s L_vec := by
  intro trial
  have hsound : ∀ rand X, (trial rand).eval (fieldVecOracle M) = some X → X = M⁻¹ * C := by
    intro rand X h
    rw [eval_compileBlockFromVec] at h
    have hMX := eggsvSolveTrialM_sound hmm hm hs M C rand X h
    have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    calc X = (M⁻¹ * M) * X := by rw [hMM, Matrix.one_mul]
      _ = M⁻¹ * (M * X) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ * C := by rw [hMX]
  have hfp_half : failProb (fun rand => ((trial rand).eval (fieldVecOracle M)).isSome) ≤ 1 / 2 := by
    have hmono : failProb (fun rand => ((trial rand).eval (fieldVecOracle M)).isSome) ≤
        failProb (fun rand => (eggsvSolveTrialM hmm hm hs C rand).eval (fieldBBOracle M) =
          some (M⁻¹ * C)) := by
      apply failProb_mono; intro rand h; rw [eval_compileBlockFromVec, h]; rfl
    refine hmono.trans ((eggsvSolveTrialM_failProb_le hmm hm hs M hM C).trans ?_)
    have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    rw [div_le_div_iff₀ hcard_pos (by norm_num : (0 : ℝ) < 2)]
    have hFR : 2 * (eggsvSolveFailNum (paddedBlockCount m s) s : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast hF
    linarith
  have hexp_trial : expectedCost trial (fieldVecOracle M) (fieldVecWeight L_vec) ≤
      paramSolveTrialCost ω c m s L_vec :=
    expectedCost_le trial (fieldVecOracle M) (fieldVecWeight L_vec) _
      (fun rand => cost_eggsvSolveTrialVecM_le hmm hω hc hm hs hsm M L_vec C rand)
  have hlv := lasVegasExpectedCost_le trial (fieldVecOracle M) (fieldVecWeight L_vec)
    hexp_trial hfp_half (by norm_num)
  refine ⟨hsound, hfp_half, hlv.trans (le_of_eq ?_)⟩
  ring

/-- **Theorem 4.2 (`thm:param-solve`, extension-field form)**:
Given any prime `p`, nonsingular `M ∈ (ZMod p)^{m × m}`, `1 ≤ s ≤ m`, and a uniform matrix
multiplication bound `HasUniformMatMulBound p ω c`, over an explicit extension `ResField p f` of
degree `d = Nat.log p (2 * eggsvSolveFailNum q s + 1) + 1 = O(log m)`, the verified single-sided
EGGSV Las Vegas solver computes `M_ext⁻¹ * C` with expected cost
`≤ 2 * paramSolveTrialCost ω c m s L_vec = softO(m * L_vec + m^2 + m * s^(ω - 1))`. -/
theorem param_sparse_block_solve_ext {p m s : ℕ} [Fact p.Prime]
    {ω c : ℝ} (humm : HasUniformMatMulBound p ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (M : Matrix (Fin m) (Fin m) (ZMod p)) (hM : IsUnit M) (L_vec : ℕ) :
    let q := paddedBlockCount m s
    let d := Nat.log p (2 * eggsvSolveFailNum q s + 1) + 1
    ∃ (f : Polynomial ℤ) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))),
      f.natDegree = d ∧
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      have : Finite (ResField p f) := finite_resField p f hf
      let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
      let Mext : Matrix (Fin m) (Fin m) (ResField p f) := M.map (AdjoinRoot.of _)
      ∀ C : Matrix (Fin m) (Fin s) (ResField p f),
        let trial := fun rand =>
          compileBlockFromVec (eggsvSolveTrialM (humm.2 f hf hirr) hm hs C rand)
        (∀ rand X, (trial rand).eval (fieldVecOracle Mext) = some X → X = Mext⁻¹ * C) ∧
        failProb (fun rand => ((trial rand).eval (fieldVecOracle Mext)).isSome) ≤ 1 / 2 ∧
        lasVegasExpectedCost trial (fieldVecOracle Mext) (fieldVecWeight L_vec) ≤
          2 * paramSolveTrialCost ω c m s L_vec := by
  intro q d
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨f, hf, hdeg, hirr⟩ := exists_monic_irreducible_mod_p p d hd
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  set Mext : Matrix (Fin m) (Fin m) (ResField p f) := M.map (AdjoinRoot.of _)
  have hMext : IsUnit Mext := by
    rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
    rw [show Mext.det = (AdjoinRoot.of _) M.det from (RingHom.map_det _ M).symm]
    exact hM.map _
  have hcard : Fintype.card (ResField p f) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, ← hdeg]
    exact GaloisRing.natCard_adjoinRoot hf
  have hF : 2 * eggsvSolveFailNum q s ≤ Fintype.card (ResField p f) := by
    rw [hcard]
    have hlt : 2 * eggsvSolveFailNum q s + 1 < p ^ d :=
      Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt (2 * eggsvSolveFailNum q s + 1)
    omega
  exact ⟨f, hf, hirr, hdeg, fun C =>
    param_sparse_block_solve (humm.2 f hf hirr) hω hc hm hs hsm hF Mext hMext L_vec C⟩

end Papers.arxiv_2607_05800
