module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07336.VariableElimination

/-!
# Reduced Dual Assembly and Game-Theoretic Linear MPC (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of the linear-system assembly identities closing
Section 5.1 (lines 603–606) and Section 6 (Game-Theoretic MPC, lines 613–666) of Alberto Bemporad
and Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via
Quadratic Programming* (`arXiv:2608.07336v1`, `main.tex`).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Reduced dual QP linear-system assembly identities:
  `schurEqMat_and_reducedProjMat_of_linear_solves`,
  `isSymm_and_posDef_add_transpose_iff_posDef`,
  `schurEqMat_and_reducedProjMat_of_posDef_solves`.
- Discrete-time LTI plant and multi-agent prediction dynamics:
  `ltiNextState`, `ltiOutput`, `mpcInputAt`, `mpcInputAt_zero`, `mpcInputAt_succ_sub`,
  `mpcStateRollout`, `mpcPredOutput`, `IsMPCDynConsistent`,
  `isMPCDynConsistent_iff_eq_mpcStateRollout`.
- Finite-horizon tracking cost and softened/local constraints:
  `mpcStageTrackingCost`, `mpcHorizonCost`, `mpcConstOffset`, `IsMPCOutputFeasible`,
  `IsMPCLocalFeasible`.

## Source correspondence

Anchored to `main.tex` (lines 603–666):
- Linear-system assembly of $M$, $C$, and $P$ and symmetric positive-definite specialization
  (lines 603–606): `schurEqMat_and_reducedProjMat_of_linear_solves`,
  `isSymm_and_posDef_add_transpose_iff_posDef`,
  `schurEqMat_and_reducedProjMat_of_posDef_solves`.
- `\label{sec:mpc}`,
  `\label{eq:mpc_dyn-process}` (lines 613–632): `ltiNextState`, `ltiOutput`, `mpcInputAt`,
  `mpcInputAt_zero`, `mpcInputAt_succ_sub`, `mpcStateRollout`, `mpcPredOutput`,
  `IsMPCDynConsistent`, `isMPCDynConsistent_iff_eq_mpcStateRollout`.
- `\label{eq:mpc_cost}`, `\label{eq:mpc_local}`
  (lines 635–655): `mpcStageTrackingCost`, `mpcHorizonCost`, `mpcConstOffset`,
  `IsMPCOutputFeasible`, `IsMPCLocalFeasible`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2608_07336

open GameTheory

/-! ### 1. Linear-System Assembly Identities for Reduced Dual QP -/

section ReducedAssembly

private lemma inv_mul_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma inv_congr_decEq {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α)
    (M : Matrix α α ℝ) :
    @Inv.inv (Matrix α α ℝ) (@Matrix.inv α ℝ _ d₁ _) M =
      @Inv.inv (Matrix α α ℝ) (@Matrix.inv α ℝ _ d₂ _) M := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma schurEqMat_eq_dec {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
    {κ : Type*} [DecidableEq (Σ k, ν k)] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) :
    schurEqMat F E = E * F⁻¹ * Eᵀ := by
  rw [schurEqMat_def]; congr 2; exact inv_congr_decEq _ _ F

private lemma reducedProjMat_eq_dec {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedProjMat F E = F⁻¹ - F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹ * E * F⁻¹ := by
  rw [reducedProjMat_def]
  have h1 := inv_congr_decEq (fun a b ↦ @Sigma.instDecidableEqSigma _ _
    (Classical.decEq ι) (fun k ↦ Classical.decEq (ν k)) a b) inferInstance F
  have h2 := inv_congr_decEq (Classical.decEq κ) inferInstance (schurEqMat F E)
  exact congrArg₂ (· - ·) h1
    (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 rfl) h2) rfl) h1)

/-- Linear-system assembly identities for the reduced dual QP matrices: if `F` and `M` are units
and `Y, V, C, P` solve $F Y = E^\top$, $M = E Y$, $F^\top V = E^\top$, $M C = V^\top$, and
$F P = I - E^\top C$, then $Y = F^{-1} E^\top$, $M = E F^{-1} E^\top$, $V^\top = E F^{-1}$,
$C = M^{-1} E F^{-1}$, and $P = F^{-1} - F^{-1} E^\top M^{-1} E F^{-1}$. -/
theorem schurEqMat_and_reducedProjMat_of_linear_solves
    {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
    {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F P : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E C : Matrix κ (Σ k, ν k) ℝ}
    {Y V : Matrix (Σ k, ν k) κ ℝ} {M : Matrix κ κ ℝ}
    (hF : IsUnit F) (hFY : F * Y = Eᵀ) (hM_eq : M = E * Y)
    (hFTV : Fᵀ * V = Eᵀ) (hM : IsUnit M) (hMC : M * C = Vᵀ)
    (hFP : F * P = 1 - Eᵀ * C) :
    Y = F⁻¹ * Eᵀ ∧ M = schurEqMat F E ∧ Vᵀ = E * F⁻¹ ∧
      C = (schurEqMat F E)⁻¹ * E * F⁻¹ ∧ P = reducedProjMat F E := by
  have hY : Y = F⁻¹ * Eᵀ := by
    calc Y = (F⁻¹ * F) * Y := by rw [inv_mul_of_isUnit hF, Matrix.one_mul]
      _ = F⁻¹ * (F * Y) := Matrix.mul_assoc _ _ _
      _ = F⁻¹ * Eᵀ := by rw [hFY]
  have hM_schur : M = schurEqMat F E := by
    rw [hM_eq, hY, schurEqMat_eq_dec, Matrix.mul_assoc]
  have hVF : Vᵀ * F = E := by
    have htr := congrArg Matrix.transpose hFTV
    rwa [transpose_mul, transpose_transpose, transpose_transpose] at htr
  have hVT : Vᵀ = E * F⁻¹ := by
    calc Vᵀ = Vᵀ * (F * F⁻¹) := by rw [mul_inv_of_isUnit hF, Matrix.mul_one]
      _ = (Vᵀ * F) * F⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = E * F⁻¹ := by rw [hVF]
  have hC : C = (schurEqMat F E)⁻¹ * E * F⁻¹ := by
    have hC' : C = M⁻¹ * Vᵀ := by
      calc C = (M⁻¹ * M) * C := by rw [inv_mul_of_isUnit hM, Matrix.one_mul]
        _ = M⁻¹ * (M * C) := Matrix.mul_assoc _ _ _
        _ = M⁻¹ * Vᵀ := by rw [hMC]
    rw [hC', hM_schur, hVT, Matrix.mul_assoc]
  have hP : P = reducedProjMat F E := by
    have hP' : P = F⁻¹ * (1 - Eᵀ * C) := by
      calc P = (F⁻¹ * F) * P := by rw [inv_mul_of_isUnit hF, Matrix.one_mul]
        _ = F⁻¹ * (F * P) := Matrix.mul_assoc _ _ _
        _ = F⁻¹ * (1 - Eᵀ * C) := by rw [hFP]
    rw [hP', Matrix.mul_sub, Matrix.mul_one, hC, reducedProjMat_eq_dec]
    simp only [Matrix.mul_assoc]
  exact ⟨hY, hM_schur, hVT, hC, hP⟩

/-- A real square matrix `F` is symmetric and satisfies `(F + Fᵀ).PosDef` if and only if
`F.PosDef` holds. -/
theorem isSymm_and_posDef_add_transpose_iff_posDef {α : Type*} (F : Matrix α α ℝ) :
    (F.IsSymm ∧ (F + Fᵀ).PosDef) ↔ F.PosDef := by
  constructor
  · rintro ⟨hsymm, hadd⟩
    have hFs := (posDef_add_transpose_iff F).mp hadd
    have hsymPart : Matrix.symPart F = F := by
      ext i j; rw [symPart_apply, hsymm.apply i j]; ring
    rwa [hsymPart] at hFs
  · intro hF
    have hsymm : F.IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
      exact hF.isHermitian.eq
    refine ⟨hsymm, (posDef_add_transpose_iff F).mpr ?_⟩
    have hsymPart : Matrix.symPart F = F := by
      ext i j; rw [symPart_apply, hsymm.apply i j]; ring
    rwa [hsymPart]

/-- Symmetric positive-definite specialization of the reduced dual assembly: when `F.PosDef` and
`E` has full row rank (`Function.Injective E.vecMul`), $V = Y$ solves $F^\top Y = E^\top$,
$M = E Y$ is symmetric positive definite (`M.PosDef`), and solving $M C = Y^\top$ and
$F P = I - E^\top C$ yields $C = M^{-1} E F^{-1}$ and $P = \mathrm{reducedProjMat}\ F\ E$. -/
theorem schurEqMat_and_reducedProjMat_of_posDef_solves
    {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
    {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F P : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E C : Matrix κ (Σ k, ν k) ℝ}
    {Y : Matrix (Σ k, ν k) κ ℝ} {M : Matrix κ κ ℝ}
    (hFpos : F.PosDef) (hE : Function.Injective E.vecMul)
    (hFY : F * Y = Eᵀ) (hM_eq : M = E * Y)
    (hMC : M * C = Yᵀ) (hFP : F * P = 1 - Eᵀ * C) :
    Fᵀ * Y = Eᵀ ∧ M = schurEqMat F E ∧ M.PosDef ∧
      C = (schurEqMat F E)⁻¹ * E * F⁻¹ ∧ P = reducedProjMat F E := by
  obtain ⟨hFsymm, hFadd⟩ := (isSymm_and_posDef_add_transpose_iff_posDef F).mpr hFpos
  obtain ⟨hFunit, hMs_pos, hMunit_schur⟩ := isUnit_and_isUnit_schurEqMat_of_posDef hFadd hE
  have hFTY : Fᵀ * Y = Eᵀ := by rwa [hFsymm.eq]
  have hY : Y = F⁻¹ * Eᵀ := by
    calc Y = (F⁻¹ * F) * Y := by rw [inv_mul_of_isUnit hFunit, Matrix.one_mul]
      _ = F⁻¹ * (F * Y) := Matrix.mul_assoc _ _ _
      _ = F⁻¹ * Eᵀ := by rw [hFY]
  have hM_schur : M = schurEqMat F E := by
    rw [hM_eq, hY, schurEqMat_eq_dec, Matrix.mul_assoc]
  have hMunit : IsUnit M := hM_schur ▸ hMunit_schur
  have hFinv_symm : (F⁻¹).IsSymm := by
    have h1 : (F⁻¹)ᵀ * F = 1 := by
      have htr := congrArg Matrix.transpose (mul_inv_of_isUnit hFunit)
      rwa [transpose_mul, hFsymm.eq, transpose_one] at htr
    calc (F⁻¹)ᵀ = ((F⁻¹)ᵀ * F) * F⁻¹ := by rw [Matrix.mul_assoc, mul_inv_of_isUnit hFunit,
            Matrix.mul_one]
      _ = F⁻¹ := by rw [h1, Matrix.one_mul]
  have hM_symm : (schurEqMat F E).IsSymm := by
    rw [Matrix.IsSymm, schurEqMat_eq_dec, transpose_mul, transpose_mul, transpose_transpose,
      hFinv_symm.eq, Matrix.mul_assoc]
  have hsymPart_M : Matrix.symPart (schurEqMat F E) = schurEqMat F E := by
    ext r s; rw [symPart_apply, hM_symm.apply r s]; ring
  have hMpos : M.PosDef := by
    rw [hM_schur]; rwa [hsymPart_M] at hMs_pos
  obtain ⟨-, -, -, hC, hP⟩ :=
    schurEqMat_and_reducedProjMat_of_linear_solves hFunit hFY hM_eq hFTY hMunit hMC hFP
  exact ⟨hFTY, hM_schur, hMpos, hC, hP⟩

end ReducedAssembly

/-! ### 2. Process and Agent Prediction Dynamics -/

section PredictionDynamics

/-- Single-step discrete-time LTI state transition
$x(t+1) = \mathcal{A} x(t) + \mathcal{B} u(t)$. -/
def ltiNextState {σx αu : Type*} [Fintype σx] [Fintype αu]
    (A : Matrix σx σx ℝ) (B : Matrix σx αu ℝ) (x : σx → ℝ) (u : αu → ℝ) : σx → ℝ :=
  A *ᵥ x + B *ᵥ u
theorem ltiNextState_def {σx αu : Type*} [Fintype σx] [Fintype αu]
    (A : Matrix σx σx ℝ) (B : Matrix σx αu ℝ) (x : σx → ℝ) (u : αu → ℝ) :
    ltiNextState A B x u = A *ᵥ x + B *ᵥ u := by rfl
@[simp, grind =] theorem ltiNextState_apply {σx αu : Type*} [Fintype σx] [Fintype αu]
    (A : Matrix σx σx ℝ) (B : Matrix σx αu ℝ) (x : σx → ℝ) (u : αu → ℝ) (s : σx) :
    ltiNextState A B x u s = (A *ᵥ x) s + (B *ᵥ u) s := by rfl

/-- Discrete-time LTI output map $y(t) = \mathcal{C} x(t)$. -/
def ltiOutput {σx σy : Type*} [Fintype σx]
    (C : Matrix σy σx ℝ) (x : σx → ℝ) : σy → ℝ :=
  C *ᵥ x
theorem ltiOutput_def {σx σy : Type*} [Fintype σx]
    (C : Matrix σy σx ℝ) (x : σx → ℝ) :
    ltiOutput C x = C *ᵥ x := by rfl
@[simp, grind =] theorem ltiOutput_apply {σx σy : Type*} [Fintype σx]
    (C : Matrix σy σx ℝ) (x : σx → ℝ) (l : σy) :
    ltiOutput C x l = (C *ᵥ x) l := by rfl

/-- Cumulative joint input $u_k = u_{\mathrm{prev}} + \sum_{s \le k} \Delta u_s$ reconstructed
from previous input `uPrev` and input-increment trajectory `du` at prediction step `k : Fin T`. -/
def mpcInputAt {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uPrev : (Σ i, νu i) → ℝ) (du : Fin T → (Σ i, νu i) → ℝ)
    (k : Fin T) : (Σ i, νu i) → ℝ :=
  uPrev + ∑ s : Fin T, if s ≤ k then du s else 0
theorem mpcInputAt_def {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uPrev : (Σ i, νu i) → ℝ) (du : Fin T → (Σ i, νu i) → ℝ) (k : Fin T) :
    mpcInputAt uPrev du k = uPrev + ∑ s : Fin T, if s ≤ k then du s else 0 := by rfl
@[simp, grind =] theorem mpcInputAt_apply {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uPrev : (Σ i, νu i) → ℝ) (du : Fin T → (Σ i, νu i) → ℝ)
    (k : Fin T) (p : Σ i, νu i) :
    mpcInputAt uPrev du k p = uPrev p + ∑ s : Fin T, if s ≤ k then du s p else 0 := by
  rw [mpcInputAt_def, Pi.add_apply, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s ≤ k <;> simp [h]

/-- Initial-step input reconstruction $u_0 = u_{\mathrm{prev}} + \Delta u_0$ on horizon `T + 1`. -/
theorem mpcInputAt_zero {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uPrev : (Σ i, νu i) → ℝ) (du : Fin (T + 1) → (Σ i, νu i) → ℝ) :
    mpcInputAt uPrev du 0 = uPrev + du 0 := by
  ext p
  rw [mpcInputAt_apply, Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    have hnot : ¬ (s ≤ (0 : Fin (T + 1))) := fun hle ↦ hs (Fin.le_zero_iff.mp hle)
    simp [hnot]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin (T + 1))) h0

/-- Step-increment recovery $u_{k+1} - u_k = \Delta u_{k+1}$ for all `k : Fin T`. -/
theorem mpcInputAt_succ_sub {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uPrev : (Σ i, νu i) → ℝ) (du : Fin (T + 1) → (Σ i, νu i) → ℝ) (k : Fin T) :
    mpcInputAt uPrev du k.succ - mpcInputAt uPrev du k.castSucc = du k.succ := by
  ext p
  simp only [Pi.sub_apply, mpcInputAt_apply]
  have hdiff : (∑ s : Fin (T + 1), if s ≤ k.succ then du s p else 0) -
      (∑ s : Fin (T + 1), if s ≤ k.castSucc then du s p else 0) =
      ∑ s : Fin (T + 1),
        ((if s ≤ k.succ then du s p else 0) - (if s ≤ k.castSucc then du s p else 0)) := by
    rw [Finset.sum_sub_distrib]
  have hterm : (∑ s : Fin (T + 1),
        ((if s ≤ k.succ then du s p else 0) - (if s ≤ k.castSucc then du s p else 0))) =
      du k.succ p := by
    rw [Finset.sum_eq_single k.succ]
    · have hnot : ¬ (k.succ ≤ k.castSucc) := by simp [Fin.le_def]
      simp [hnot]
    · intro s _ hs
      by_cases h1 : s ≤ k.castSucc
      · have h2 : s ≤ k.succ := h1.trans k.castSucc_le_succ
        simp [h1, h2]
      · have h2 : ¬ (s ≤ k.succ) := by
          intro hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact h1 (Fin.le_castSucc_iff.mpr hlt)
          · exact hs heq
        simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ k.succ) hm
  linarith

/-- Agent `i`'s finite-horizon state rollout $x^i_0, x^i_1, \dots, x^i_T$ generated from initial
state `x0i` and joint input trajectory `u : Fin T → (Σ j, νu j) → ℝ`. -/
def mpcStateRollout {ι σx : Type*} [Fintype ι] {νu : ι → Type*} [∀ j, Fintype (νu j)]
    [Fintype σx] (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ) (x0i : σx → ℝ) :
    {T : ℕ} → (Fin T → (Σ j, νu j) → ℝ) → Fin (T + 1) → σx → ℝ
  | 0, _ => fun _ ↦ x0i
  | T + 1, u =>
    let prev := mpcStateRollout Ai Bi x0i (fun s : Fin T ↦ u s.castSucc)
    Fin.lastCases (Ai *ᵥ prev (Fin.last T) + Bi *ᵥ u (Fin.last T)) prev

@[simp, grind =] theorem mpcStateRollout_zero {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ) (x0i : σx → ℝ)
    (u : Fin T → (Σ j, νu j) → ℝ) :
    mpcStateRollout Ai Bi x0i u 0 = x0i := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change Fin.lastCases _ _ ((0 : Fin (T + 1)).castSucc) = x0i
    rw [Fin.lastCases_castSucc]
    exact ih (fun s ↦ u s.castSucc)

@[simp, grind =] theorem mpcStateRollout_succ {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ) (x0i : σx → ℝ)
    (u : Fin T → (Σ j, νu j) → ℝ) (k : Fin T) :
    mpcStateRollout Ai Bi x0i u k.succ =
      Ai *ᵥ mpcStateRollout Ai Bi x0i u k.castSucc + Bi *ᵥ u k := by
  induction T with
  | zero => exact Fin.elim0 k
  | succ T ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · change Fin.lastCases _ _ (Fin.last (T + 1)) =
        Ai *ᵥ Fin.lastCases _ _ (Fin.last T).castSucc + Bi *ᵥ u (Fin.last T)
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
    · change Fin.lastCases _ _ j.succ.castSucc =
        Ai *ᵥ Fin.lastCases _ _ j.castSucc.castSucc + Bi *ᵥ u j.castSucc
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact ih (fun s ↦ u s.castSucc) j

/-- Agent `i`'s predicted output $y^i_k = \mathcal{C}^i x^i_k$ at state `xk`. -/
def mpcPredOutput {σx σy : Type*} [Fintype σx]
    (Ci : Matrix σy σx ℝ) (xk : σx → ℝ) : σy → ℝ :=
  Ci *ᵥ xk
theorem mpcPredOutput_def {σx σy : Type*} [Fintype σx]
    (Ci : Matrix σy σx ℝ) (xk : σx → ℝ) :
    mpcPredOutput Ci xk = Ci *ᵥ xk := by rfl
@[simp, grind =] theorem mpcPredOutput_apply {σx σy : Type*} [Fintype σx]
    (Ci : Matrix σy σx ℝ) (xk : σx → ℝ) (l : σy) :
    mpcPredOutput Ci xk l = (Ci *ᵥ xk) l := by rfl

/-- Step-by-step affine dynamic equality constraints $x^i_{k+1} = \mathcal{A}^i x^i_k +
\mathcal{B}^i u_k$ for $k \in \{0, \dots, T - 1\}$ with initial state $x^i_0 = x_{0,i}$, where
`xi : Fin T → σx → ℝ` stores $x^i_1, \dots, x^i_T$. -/
def IsMPCDynConsistent {ι σx : Type*} [Fintype ι] {νu : ι → Type*} [∀ j, Fintype (νu j)]
    [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x0i : σx → ℝ) (u : Fin T → (Σ j, νu j) → ℝ) (xi : Fin T → σx → ℝ) : Prop :=
  ∀ k : Fin T, xi k = Ai *ᵥ (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) k.castSucc + Bi *ᵥ u k
theorem isMPCDynConsistent_def {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x0i : σx → ℝ) (u : Fin T → (Σ j, νu j) → ℝ) (xi : Fin T → σx → ℝ) :
    IsMPCDynConsistent Ai Bi x0i u xi =
      (∀ k : Fin T,
        xi k = Ai *ᵥ (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) k.castSucc + Bi *ᵥ u k) := by
  rfl
@[simp, grind =] theorem isMPCDynConsistent_iff {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    {Ai : Matrix σx σx ℝ} {Bi : Matrix σx (Σ j, νu j) ℝ}
    {x0i : σx → ℝ} {u : Fin T → (Σ j, νu j) → ℝ} {xi : Fin T → σx → ℝ} :
    IsMPCDynConsistent Ai Bi x0i u xi ↔
      ∀ k : Fin T,
        xi k = Ai *ᵥ (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) k.castSucc + Bi *ᵥ u k := by
  rfl

/-- A predicted state trajectory `xi : Fin T → σx → ℝ` satisfies the step-by-step affine
dynamics `IsMPCDynConsistent` if and only if `xi k = mpcStateRollout Ai Bi x0i u k.succ` for
every step `k : Fin T`. -/
theorem isMPCDynConsistent_iff_eq_mpcStateRollout {ι σx : Type*} [Fintype ι]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x0i : σx → ℝ) (u : Fin T → (Σ j, νu j) → ℝ) (xi : Fin T → σx → ℝ) :
    IsMPCDynConsistent Ai Bi x0i u xi ↔
      ∀ k : Fin T, xi k = mpcStateRollout Ai Bi x0i u k.succ := by
  rw [isMPCDynConsistent_iff]
  constructor
  · intro hdyn
    have hall : ∀ (n : ℕ) (hn : n < T + 1),
        (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) ⟨n, hn⟩ =
          mpcStateRollout Ai Bi x0i u ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        change (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) 0 = mpcStateRollout Ai Bi x0i u 0
        rw [Fin.cons_zero, mpcStateRollout_zero]
      | succ m ih =>
        intro hm
        let k : Fin T := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        have hsucc : (⟨m + 1, hm⟩ : Fin (T + 1)) = k.succ := rfl
        have hcast : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (T + 1)) = k.castSucc := rfl
        rw [hsucc, Fin.cons_succ, hdyn k, ← hcast, ih (Nat.lt_of_succ_lt hm),
          hcast, mpcStateRollout_succ]
    intro k
    have hk := hall (k.1 + 1) (Nat.succ_lt_succ k.2)
    change (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) k.succ = mpcStateRollout Ai Bi x0i u k.succ
      at hk
    rwa [Fin.cons_succ] at hk
  · intro hroll k
    have hcons : (Fin.cons x0i xi : Fin (T + 1) → σx → ℝ) = mpcStateRollout Ai Bi x0i u := by
      ext t
      refine Fin.cases ?_ (fun j ↦ ?_) t
      · simp
      · simp [hroll j]
    rw [hroll k, mpcStateRollout_succ, hcons]

end PredictionDynamics

/-! ### 3. Finite-Horizon Tracking Cost and Constraints -/

section CostAndConstraints

/-- Single-stage output-tracking and input-increment quadratic cost
$(\mathcal{C}^i x^i_{k+1} - r^i)^\top Q_y^{(i)} (\mathcal{C}^i x^i_{k+1} - r^i) +
(\Delta u^i_k)^\top Q_{\Delta u}^{(i)} \Delta u^i_k$. -/
def mpcStageTrackingCost {νui σx σy : Type*} [Fintype νui] [Fintype σx] [Fintype σy]
    (Ci : Matrix σy σx ℝ) (Qyi : Matrix σy σy ℝ) (Qdui : Matrix νui νui ℝ)
    (ri : σy → ℝ) (xik : σx → ℝ) (duik : νui → ℝ) : ℝ :=
  (mpcPredOutput Ci xik - ri) ⬝ᵥ (Qyi *ᵥ (mpcPredOutput Ci xik - ri)) +
    duik ⬝ᵥ (Qdui *ᵥ duik)
theorem mpcStageTrackingCost_def {νui σx σy : Type*} [Fintype νui] [Fintype σx] [Fintype σy]
    (Ci : Matrix σy σx ℝ) (Qyi : Matrix σy σy ℝ) (Qdui : Matrix νui νui ℝ)
    (ri : σy → ℝ) (xik : σx → ℝ) (duik : νui → ℝ) :
    mpcStageTrackingCost Ci Qyi Qdui ri xik duik =
      (mpcPredOutput Ci xik - ri) ⬝ᵥ (Qyi *ᵥ (mpcPredOutput Ci xik - ri)) +
        duik ⬝ᵥ (Qdui *ᵥ duik) := by rfl

/-- Agent `i`'s finite-horizon GT-MPC cost summing stage tracking costs over `k : Fin T` plus
linear and quadratic slack penalties $q_{\varepsilon_1} \varepsilon_i +
q_{\varepsilon_2} \varepsilon_i^2$. -/
def mpcHorizonCost {ι σx σy : Type*} [Fintype σx] [Fintype σy] {νu : ι → Type*}
    [∀ i, Fintype (νu i)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (i : ι) (dui : Fin T → νu i → ℝ) (xi : Fin T → σx → ℝ) (epsi : ℝ) : ℝ :=
  (∑ k : Fin T, mpcStageTrackingCost (C i) (Qy i) (Qdu i) (r i) (xi k) (dui k)) +
    qEps1 * epsi + qEps2 * epsi ^ 2
theorem mpcHorizonCost_def {ι σx σy : Type*} [Fintype σx] [Fintype σy] {νu : ι → Type*}
    [∀ i, Fintype (νu i)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (i : ι) (dui : Fin T → νu i → ℝ) (xi : Fin T → σx → ℝ) (epsi : ℝ) :
    mpcHorizonCost C Qy Qdu qEps1 qEps2 r i dui xi epsi =
      (∑ k : Fin T, mpcStageTrackingCost (C i) (Qy i) (Qdu i) (r i) (xi k) (dui k)) +
        qEps1 * epsi + qEps2 * epsi ^ 2 := by rfl

/-- Constant set-point offset $\sum_{k : \mathrm{Fin}\ T} (r^i)^\top Q_y^{(i)} r^i$ independent of
all decision variables. -/
def mpcConstOffset {ι σy : Type*} [Fintype σy]
    (Qy : ∀ _ : ι, Matrix σy σy ℝ) (r : ∀ _ : ι, σy → ℝ) (T : ℕ) (i : ι) : ℝ :=
  ∑ _ : Fin T, r i ⬝ᵥ (Qy i *ᵥ r i)
theorem mpcConstOffset_def {ι σy : Type*} [Fintype σy]
    (Qy : ∀ _ : ι, Matrix σy σy ℝ) (r : ∀ _ : ι, σy → ℝ) (T : ℕ) (i : ι) :
    mpcConstOffset Qy r T i = ∑ _ : Fin T, r i ⬝ᵥ (Qy i *ᵥ r i) := by rfl

/-- Shared softened output constraints $y_{\min}^i - \sum_j \varepsilon_j \mathbf{1} \le
\mathcal{C}^i x^i_{k+1} \le y_{\max}^i + \sum_j \varepsilon_j \mathbf{1}$. -/
def IsMPCOutputFeasible {ι σx σy : Type*} [Fintype ι] [Fintype σx] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (x : ∀ _ : ι, Fin T → σx → ℝ) (eps : ι → ℝ) : Prop :=
  ∀ (i : ι) (k : Fin T) (l : σy),
    yMin i l - (∑ j : ι, eps j) ≤ mpcPredOutput (C i) (x i k) l ∧
      mpcPredOutput (C i) (x i k) l ≤ yMax i l + ∑ j : ι, eps j
theorem isMPCOutputFeasible_def {ι σx σy : Type*} [Fintype ι] [Fintype σx] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (x : ∀ _ : ι, Fin T → σx → ℝ) (eps : ι → ℝ) :
    IsMPCOutputFeasible C yMin yMax x eps =
      (∀ (i : ι) (k : Fin T) (l : σy),
        yMin i l - (∑ j : ι, eps j) ≤ mpcPredOutput (C i) (x i k) l ∧
          mpcPredOutput (C i) (x i k) l ≤ yMax i l + ∑ j : ι, eps j) := by rfl
@[simp, grind =] theorem isMPCOutputFeasible_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {T : ℕ} {C : ∀ _ : ι, Matrix σy σx ℝ} {yMin yMax : ∀ _ : ι, σy → ℝ}
    {x : ∀ _ : ι, Fin T → σx → ℝ} {eps : ι → ℝ} :
    IsMPCOutputFeasible C yMin yMax x eps ↔
      ∀ (i : ι) (k : Fin T) (l : σy),
        yMin i l - (∑ j : ι, eps j) ≤ mpcPredOutput (C i) (x i k) l ∧
          mpcPredOutput (C i) (x i k) l ≤ yMax i l + ∑ j : ι, eps j := by rfl

/-- Local input, input-increment, and slack nonnegativity constraints
$u_{\min}^i \le u^i_k \le u_{\max}^i$, $\Delta u_{\min}^i \le \Delta u^i_k \le \Delta u_{\max}^i$,
and $\varepsilon_i \ge 0$. -/
def IsMPCLocalFeasible {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (du : Fin T → (Σ i, νu i) → ℝ) (eps : ι → ℝ) : Prop :=
  (∀ (i : ι) (k : Fin T) (j : νu i),
    uMin i j ≤ mpcInputAt uPrev du k ⟨i, j⟩ ∧
      mpcInputAt uPrev du k ⟨i, j⟩ ≤ uMax i j) ∧
  (∀ (i : ι) (k : Fin T) (j : νu i),
    duMin i j ≤ du k ⟨i, j⟩ ∧ du k ⟨i, j⟩ ≤ duMax i j) ∧
  (∀ i : ι, 0 ≤ eps i)
theorem isMPCLocalFeasible_def {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (du : Fin T → (Σ i, νu i) → ℝ) (eps : ι → ℝ) :
    IsMPCLocalFeasible uMin uMax duMin duMax uPrev du eps =
      ((∀ (i : ι) (k : Fin T) (j : νu i),
        uMin i j ≤ mpcInputAt uPrev du k ⟨i, j⟩ ∧
          mpcInputAt uPrev du k ⟨i, j⟩ ≤ uMax i j) ∧
      (∀ (i : ι) (k : Fin T) (j : νu i),
        duMin i j ≤ du k ⟨i, j⟩ ∧ du k ⟨i, j⟩ ≤ duMax i j) ∧
      (∀ i : ι, 0 ≤ eps i)) := by rfl
@[simp, grind =] theorem isMPCLocalFeasible_iff {ι : Type*} {νu : ι → Type*} {T : ℕ}
    {uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ} {uPrev : (Σ i, νu i) → ℝ}
    {du : Fin T → (Σ i, νu i) → ℝ} {eps : ι → ℝ} :
    IsMPCLocalFeasible uMin uMax duMin duMax uPrev du eps ↔
      (∀ (i : ι) (k : Fin T) (j : νu i),
        uMin i j ≤ mpcInputAt uPrev du k ⟨i, j⟩ ∧
          mpcInputAt uPrev du k ⟨i, j⟩ ≤ uMax i j) ∧
      (∀ (i : ι) (k : Fin T) (j : νu i),
        duMin i j ≤ du k ⟨i, j⟩ ∧ du k ⟨i, j⟩ ≤ duMax i j) ∧
      (∀ i : ι, 0 ≤ eps i) := by rfl

end CostAndConstraints

/-! ### 4. Sparse LQ-GNEP Casting -/

section SparseCasting

/-- Agent `i`'s sparse decision variable index $(\Delta u^i_0, \dots, \Delta u^i_{T-1},
x^i_1, \dots, x^i_T, \varepsilon_i)$. -/
abbrev MPCSparseVar {ι : Type*} (νu : ι → Type*) (σx : Type*) (T : ℕ) (i : ι) :
    Type _ :=
  (Fin T × νu i) ⊕ (Fin T × σx) ⊕ Unit

/-- Joint input-increment trajectory $\Delta u_k$ extracted from a sparse profile `z`. -/
def mpcSparseDu {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i))
    (k : Fin T) : (Σ i, νu i) → ℝ :=
  fun p ↦ z.ofLp ⟨p.1, Sum.inl (k, p.2)⟩
theorem mpcSparseDu_def {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (k : Fin T) :
    mpcSparseDu z k = fun p ↦ z.ofLp ⟨p.1, Sum.inl (k, p.2)⟩ := by rfl
@[simp, grind =] theorem mpcSparseDu_apply {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (k : Fin T) (p : Σ i, νu i) :
    mpcSparseDu z k p = z.ofLp ⟨p.1, Sum.inl (k, p.2)⟩ := by rfl

/-- Agent `i`'s input-increment trajectory $\Delta u^i_k$ extracted from a sparse profile `z`. -/
def mpcSparsePlayerDu {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i))
    (i : ι) (k : Fin T) : νu i → ℝ :=
  fun j ↦ z.ofLp ⟨i, Sum.inl (k, j)⟩
theorem mpcSparsePlayerDu_def {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (i : ι) (k : Fin T) :
    mpcSparsePlayerDu z i k = fun j ↦ z.ofLp ⟨i, Sum.inl (k, j)⟩ := by rfl
@[simp, grind =] theorem mpcSparsePlayerDu_apply {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (i : ι) (k : Fin T) (j : νu i) :
    mpcSparsePlayerDu z i k j = z.ofLp ⟨i, Sum.inl (k, j)⟩ := by rfl

/-- Agent `i`'s state trajectory $x^i_1, \dots, x^i_T$ extracted from a sparse profile `z`. -/
def mpcSparseState {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i))
    (i : ι) (k : Fin T) : σx → ℝ :=
  fun s ↦ z.ofLp ⟨i, Sum.inr (Sum.inl (k, s))⟩
theorem mpcSparseState_def {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (i : ι) (k : Fin T) :
    mpcSparseState z i k = fun s ↦ z.ofLp ⟨i, Sum.inr (Sum.inl (k, s))⟩ := by rfl
@[simp, grind =] theorem mpcSparseState_apply {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (i : ι) (k : Fin T) (s : σx) :
    mpcSparseState z i k s = z.ofLp ⟨i, Sum.inr (Sum.inl (k, s))⟩ := by rfl

/-- Per-agent output-softening slack vector $\varepsilon$ extracted from a sparse profile `z`. -/
def mpcSparseSlack {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) : ι → ℝ :=
  fun i ↦ z.ofLp ⟨i, Sum.inr (Sum.inr ())⟩
theorem mpcSparseSlack_def {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) :
    mpcSparseSlack z = fun i ↦ z.ofLp ⟨i, Sum.inr (Sum.inr ())⟩ := by rfl
@[simp, grind =] theorem mpcSparseSlack_apply {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ i, MPCSparseVar νu σx T i)) (i : ι) :
    mpcSparseSlack z i = z.ofLp ⟨i, Sum.inr (Sum.inr ())⟩ := by rfl

private noncomputable def embedPlayerMat {ι : Type*} {α : ι → Type*} (i : ι)
    (M : Matrix (α i) (α i) ℝ) : Matrix (Σ j, α j) (Σ j, α j) ℝ := by
  classical
  exact Matrix.of fun p q ↦
    if hp : p.1 = i then if hq : q.1 = i then M (hp ▸ p.2) (hq ▸ q.2) else 0 else 0

private lemma embedPlayerMat_same {ι : Type*} {α : ι → Type*} (i : ι)
    (M : Matrix (α i) (α i) ℝ) (u v : α i) :
    embedPlayerMat i M ⟨i, u⟩ ⟨i, v⟩ = M u v := by
  classical simp [embedPlayerMat]

private lemma embedPlayerMat_of_ne_left {ι : Type*} {α : ι → Type*} {i : ι}
    (M : Matrix (α i) (α i) ℝ) {p q : Σ j, α j} (hp : p.1 ≠ i) :
    embedPlayerMat i M p q = 0 := by
  classical simp [embedPlayerMat, hp]

private lemma embedPlayerMat_of_ne_right {ι : Type*} {α : ι → Type*} {i : ι}
    (M : Matrix (α i) (α i) ℝ) {p q : Σ j, α j} (hq : q.1 ≠ i) :
    embedPlayerMat i M p q = 0 := by
  classical
  by_cases hp : p.1 = i <;> simp [embedPlayerMat, hp, hq]

private lemma isSymm_embedPlayerMat {ι : Type*} {α : ι → Type*} {i : ι}
    {M : Matrix (α i) (α i) ℝ} (hM : M.IsSymm) : (embedPlayerMat i M).IsSymm := by
  ext ⟨jp, u⟩ ⟨jq, v⟩
  classical
  by_cases hp : jp = i
  · rcases hp with rfl
    by_cases hq : jq = jp
    · rcases hq with rfl
      rw [transpose_apply, embedPlayerMat_same, embedPlayerMat_same]
      exact hM.apply u v
    · rw [transpose_apply, embedPlayerMat_of_ne_left M hq, embedPlayerMat_of_ne_right M hq]
  · rw [transpose_apply, embedPlayerMat_of_ne_right M hp, embedPlayerMat_of_ne_left M hp]

private lemma dotProduct_embedPlayerMat_mulVec {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι) (M : Matrix (α i) (α i) ℝ)
    (x : (Σ j, α j) → ℝ) :
    x ⬝ᵥ (embedPlayerMat i M *ᵥ x) =
      (fun u ↦ x ⟨i, u⟩) ⬝ᵥ (M *ᵥ fun u ↦ x ⟨i, u⟩) := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun v _ ↦ by rw [embedPlayerMat_same]
    · intro j _ hj
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [embedPlayerMat_of_ne_right M (q := ⟨j, v⟩) hj, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h0 : (∑ k : ι, ∑ v : α k, embedPlayerMat i M ⟨j, u⟩ ⟨k, v⟩ * x ⟨k, v⟩) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [embedPlayerMat_of_ne_left M (p := ⟨j, u⟩) hj, zero_mul]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def embedPlayerVec {ι : Type*} {α : ι → Type*} (i : ι)
    (v : α i → ℝ) : (Σ j, α j) → ℝ := by
  classical exact fun p ↦ if hp : p.1 = i then v (hp ▸ p.2) else 0

private lemma embedPlayerVec_same {ι : Type*} {α : ι → Type*} (i : ι)
    (v : α i → ℝ) (u : α i) : embedPlayerVec i v ⟨i, u⟩ = v u := by
  classical simp [embedPlayerVec]

private lemma embedPlayerVec_of_ne {ι : Type*} {α : ι → Type*} {i : ι}
    (v : α i → ℝ) {p : Σ j, α j} (hp : p.1 ≠ i) : embedPlayerVec i v p = 0 := by
  classical simp [embedPlayerVec, hp]

private lemma dotProduct_embedPlayerVec {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι) (v : α i → ℝ) (x : (Σ j, α j) → ℝ) :
    embedPlayerVec i v ⬝ᵥ x = v ⬝ᵥ (fun u ↦ x ⟨i, u⟩) := by
  simp only [dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun u _ ↦ by rw [embedPlayerVec_same]
  · intro j _ hj
    exact Finset.sum_eq_zero fun u _ ↦ by rw [embedPlayerVec_of_ne v (p := ⟨j, u⟩) hj, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def mpcSparseLocalMat {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ} {i : ι} (Ci : Matrix σy σx ℝ) (Qyi : Matrix σy σy ℝ)
    (Qdui : Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ) :
    Matrix (MPCSparseVar νu σx T i) (MPCSparseVar νu σx T i) ℝ := by
  classical
  exact Matrix.of fun u v ↦
    match u, v with
    | Sum.inl (k₁, j₁), Sum.inl (k₂, j₂) => if k₁ = k₂ then 2 * Qdui j₁ j₂ else 0
    | Sum.inr (Sum.inl (k₁, s₁)), Sum.inr (Sum.inl (k₂, s₂)) =>
      if k₁ = k₂ then 2 * (Ciᵀ * Qyi * Ci) s₁ s₂ else 0
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 2 * qEps2
    | _, _ => 0

private def mpcSparseLocalVec {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ} {i : ι} (Ci : Matrix σy σx ℝ) (Qyi : Matrix σy σy ℝ)
    (qEps1 : ℝ) (ri : σy → ℝ) : MPCSparseVar νu σx T i → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (_, s)) => -2 * ((Ciᵀ * Qyi) *ᵥ ri) s
  | Sum.inr (Sum.inr ()) => qEps1

/-- Agent `i`'s quadratic Hessian matrix $Q^{(i)}$ in the sparse LQ-GNEP formulation. -/
noncomputable def mpcSparseQ {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ) (i : ι) :
    Matrix (Σ j, MPCSparseVar νu σx T j) (Σ j, MPCSparseVar νu σx T j) ℝ :=
  embedPlayerMat i (mpcSparseLocalMat (C i) (Qy i) (Qdu i) qEps2)
theorem mpcSparseQ_def {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ) (i : ι) :
    mpcSparseQ (T := T) C Qy Qdu qEps2 i = by
      classical
      exact Matrix.of fun p q ↦
        if hp : p.1 = i then
          if hq : q.1 = i then
            match hp ▸ p.2, hq ▸ q.2 with
            | Sum.inl (k₁, j₁), Sum.inl (k₂, j₂) =>
              if k₁ = k₂ then 2 * Qdu i j₁ j₂ else 0
            | Sum.inr (Sum.inl (k₁, s₁)), Sum.inr (Sum.inl (k₂, s₂)) =>
              if k₁ = k₂ then 2 * ((C i)ᵀ * Qy i * C i) s₁ s₂ else 0
            | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 2 * qEps2
            | _, _ => 0
          else 0
        else 0 := by
  classical
  ext p q
  simp only [mpcSparseQ, embedPlayerMat, mpcSparseLocalMat, of_apply]
  split_ifs <;> rfl

/-- Agent `i`'s linear cost vector $c^{(i)}$ in the sparse LQ-GNEP formulation. -/
noncomputable def mpcSparseC {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (qEps1 : ℝ) (r : ∀ _ : ι, σy → ℝ) (i : ι) :
    (Σ j, MPCSparseVar νu σx T j) → ℝ :=
  embedPlayerVec i (mpcSparseLocalVec (C i) (Qy i) qEps1 (r i))
theorem mpcSparseC_def {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (qEps1 : ℝ) (r : ∀ _ : ι, σy → ℝ) (i : ι) :
    mpcSparseC (νu := νu) (T := T) C Qy qEps1 r i = by
      classical
      exact fun p ↦
        if hp : p.1 = i then
          match hp ▸ p.2 with
          | Sum.inl _ => 0
          | Sum.inr (Sum.inl (_, s)) => -2 * (((C i)ᵀ * Qy i) *ᵥ r i) s
          | Sum.inr (Sum.inr ()) => qEps1
        else 0 := by
  classical
  ext p
  simp only [mpcSparseC, embedPlayerVec, mpcSparseLocalVec]
  split_ifs <;> rfl

private lemma isSymm_mpcSparseLocalMat {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ} {i : ι} {Ci : Matrix σy σx ℝ}
    {Qyi : Matrix σy σy ℝ} {Qdui : Matrix (νu i) (νu i) ℝ} {qEps2 : ℝ}
    (hQy : Qyi.IsSymm) (hQdu : Qdui.IsSymm) :
    (mpcSparseLocalMat (T := T) Ci Qyi Qdui qEps2).IsSymm := by
  classical
  have hCQC : (Ciᵀ * Qyi * Ci).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hQy.eq, Matrix.mul_assoc]
  ext u v
  rcases u with ⟨k₁, j₁⟩ | ⟨k₁, s₁⟩ | ⟨⟨⟩⟩ <;>
    rcases v with ⟨k₂, j₂⟩ | ⟨k₂, s₂⟩ | ⟨⟨⟩⟩ <;>
    simp only [transpose_apply, mpcSparseLocalMat, of_apply]
  · by_cases hk : k₁ = k₂
    · subst hk; simp [hQdu.apply j₂ j₁]
    · have hk' : k₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']
  · by_cases hk : k₁ = k₂
    · subst hk; simp [hCQC.apply s₂ s₁]
    · have hk' : k₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']

/-- Symmetry of `mpcSparseQ C Qy Qdu qEps2 i` under `(Qy i).IsSymm` and `(Qdu i).IsSymm`. -/
theorem isSymm_mpcSparseQ {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps2 : ℝ} {i : ι}
    (hQy : (Qy i).IsSymm) (hQdu : (Qdu i).IsSymm) :
    (mpcSparseQ (T := T) C Qy Qdu qEps2 i).IsSymm :=
  isSymm_embedPlayerMat (isSymm_mpcSparseLocalMat hQy hQdu)

private lemma dotProduct_mpcSparseLocalMat_mulVec {ι σx σy : Type*} [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ} {i : ι}
    (Ci : Matrix σy σx ℝ) (Qyi : Matrix σy σy ℝ) (Qdui : Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ)
    (w : MPCSparseVar νu σx T i → ℝ) :
    w ⬝ᵥ (mpcSparseLocalMat Ci Qyi Qdui qEps2 *ᵥ w) =
      2 * (∑ k : Fin T,
        ((Ci *ᵥ fun s ↦ w (Sum.inr (Sum.inl (k, s)))) ⬝ᵥ
          (Qyi *ᵥ (Ci *ᵥ fun s ↦ w (Sum.inr (Sum.inl (k, s))))) +
        (fun j ↦ w (Sum.inl (k, j))) ⬝ᵥ (Qdui *ᵥ fun j ↦ w (Sum.inl (k, j))))) +
      2 * qEps2 * w (Sum.inr (Sum.inr ())) ^ 2 := by
  classical
  have hCQC : ∀ x : σx → ℝ, x ⬝ᵥ ((Ciᵀ * Qyi * Ci) *ᵥ x) =
      (Ci *ᵥ x) ⬝ᵥ (Qyi *ᵥ (Ci *ᵥ x)) := fun x ↦ by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  conv_lhs =>
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      mpcSparseLocalMat, of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hdu : (∑ k₁ : Fin T, ∑ j₁ : νu i, w (Sum.inl (k₁, j₁)) *
        ∑ k₂ : Fin T, ∑ j₂ : νu i,
          (if k₁ = k₂ then 2 * Qdui j₁ j₂ else 0) * w (Sum.inl (k₂, j₂))) =
      2 * ∑ k : Fin T, (fun j ↦ w (Sum.inl (k, j))) ⬝ᵥ
        (Qdui *ᵥ fun j ↦ w (Sum.inl (k, j))) := by
    simp only [dotProduct, mulVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte, mul_assoc]; rw [← Finset.mul_sum]; ring
    · intro k₂ _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk]
    · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
  have hx : (∑ k₁ : Fin T, ∑ s₁ : σx, w (Sum.inr (Sum.inl (k₁, s₁))) *
        ∑ k₂ : Fin T, ∑ s₂ : σx,
          (if k₁ = k₂ then 2 * (Ciᵀ * Qyi * Ci) s₁ s₂ else 0) *
            w (Sum.inr (Sum.inl (k₂, s₂)))) =
      2 * ∑ k : Fin T, (Ci *ᵥ fun s ↦ w (Sum.inr (Sum.inl (k, s)))) ⬝ᵥ
        (Qyi *ᵥ (Ci *ᵥ fun s ↦ w (Sum.inr (Sum.inl (k, s))))) := by
    have hx₁ : (∑ k₁ : Fin T, ∑ s₁ : σx, w (Sum.inr (Sum.inl (k₁, s₁))) *
          ∑ k₂ : Fin T, ∑ s₂ : σx,
            (if k₁ = k₂ then 2 * (Ciᵀ * Qyi * Ci) s₁ s₂ else 0) *
              w (Sum.inr (Sum.inl (k₂, s₂)))) =
        2 * ∑ k : Fin T, (fun s ↦ w (Sum.inr (Sum.inl (k, s)))) ⬝ᵥ
          ((Ciᵀ * Qyi * Ci) *ᵥ fun s ↦ w (Sum.inr (Sum.inl (k, s)))) := by
      simp only [dotProduct, mulVec]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte, mul_assoc]; rw [← Finset.mul_sum]; ring
      · intro k₂ _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk]
      · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
    rw [hx₁]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ hCQC _
  have hunit : w (Sum.inr (Sum.inr default)) = w (Sum.inr (Sum.inr ())) := rfl
  rw [hdu, hx, hunit, Finset.sum_add_distrib, mul_add]
  ring

/-- Monotonicity of the assembled sparse GT-MPC pseudogradient and positive semidefiniteness of
every player's diagonal Hessian block under positive semidefinite weights $Q_y^{(i)} \succeq 0$,
$Q_{\Delta u}^{(i)} \succeq 0$, and $q_{\varepsilon_2} \ge 0$. -/
theorem isMonotonePseudograd_mpcSparse {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps1 qEps2 : ℝ} {r : ∀ _ : ι, σy → ℝ}
    (hQy : ∀ i, (Qy i).PosSemidef) (hQdu : ∀ i, (Qdu i).PosSemidef) (hq2 : 0 ≤ qEps2) :
    IsMonotonePseudograd (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
        (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) ∧
      ∀ i, (playerDiagBlock (mpcSparseQ (T := T) C Qy Qdu qEps2) i).PosSemidef := by
  have hQsymm : ∀ i, (mpcSparseQ (T := T) C Qy Qdu qEps2 i).IsSymm := fun i ↦ by
    have h1 : (Qy i).IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQy i).isHermitian.eq
    have h2 : (Qdu i).IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQdu i).isHermitian.eq
    exact isSymm_mpcSparseQ h1 h2
  have hmon : IsMonotonePseudograd (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
      (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) := by
    rw [isMonotonePseudograd_iff_dotProduct_nonneg]
    intro v
    have hsum : v ⬝ᵥ (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2) *ᵥ v) =
        ∑ i : ι, (fun u ↦ v ⟨i, u⟩) ⬝ᵥ
          (mpcSparseLocalMat (C i) (Qy i) (Qdu i) qEps2 *ᵥ fun u ↦ v ⟨i, u⟩) := by
      simp only [dotProduct, mulVec, Fintype.sum_sigma, pseudogradMat_apply, mpcSparseQ]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun u' _ ↦ by rw [embedPlayerMat_same]
      · intro j _ hj; exact Finset.sum_eq_zero fun u' _ ↦ by
          rw [embedPlayerMat_of_ne_right _ (q := ⟨j, u'⟩) hj, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [dotProduct_mpcSparseLocalMat_mulVec]
    have hstage : 0 ≤ ∑ k : Fin T,
        (((C i) *ᵥ fun s ↦ v ⟨i, Sum.inr (Sum.inl (k, s))⟩) ⬝ᵥ
          (Qy i *ᵥ ((C i) *ᵥ fun s ↦ v ⟨i, Sum.inr (Sum.inl (k, s))⟩)) +
        (fun j ↦ v ⟨i, Sum.inl (k, j)⟩) ⬝ᵥ (Qdu i *ᵥ fun j ↦ v ⟨i, Sum.inl (k, j)⟩)) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg
        (by simpa [star_trivial] using
          (hQy i).dotProduct_mulVec_nonneg (C i *ᵥ fun s ↦ v ⟨i, Sum.inr (Sum.inl (k, s))⟩))
        (by simpa [star_trivial] using
          (hQdu i).dotProduct_mulVec_nonneg (fun j ↦ v ⟨i, Sum.inl (k, j)⟩))
    have hslack : 0 ≤ 2 * qEps2 * v ⟨i, Sum.inr (Sum.inr ())⟩ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hq2) (sq_nonneg _)
    linarith
  exact ⟨hmon, fun i ↦ posSemidef_playerDiagBlock hQsymm hmon i⟩

/-- Exact sparse LQ-GNEP cost identity: under `(Qy i).IsSymm`, `lqPlayerCost` plus the constant
set-point offset `mpcConstOffset` equals agent `i`'s GT-MPC cost `mpcHorizonCost`. -/
theorem lqPlayerCost_mpcSparse_add_offset {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    {i : ι} (hQy : (Qy i).IsSymm)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    lqPlayerCost (mpcSparseQ C Qy Qdu qEps2) (mpcSparseC C Qy qEps1 r) i z +
        mpcConstOffset Qy r T i =
      mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
        (mpcSparsePlayerDu z i) (mpcSparseState z i) (mpcSparseSlack z i) := by
  rw [lqPlayerCost_def, mpcSparseQ, dotProduct_embedPlayerMat_mulVec,
    dotProduct_mpcSparseLocalMat_mulVec, mpcSparseC, dotProduct_embedPlayerVec,
    mpcConstOffset_def, mpcHorizonCost_def]
  have hlin : mpcSparseLocalVec (C i) (Qy i) qEps1 (r i) ⬝ᵥ (fun u ↦ z.ofLp ⟨i, u⟩) =
      (∑ k : Fin T, -2 * ((Qy i *ᵥ r i) ⬝ᵥ (C i *ᵥ mpcSparseState z i k))) +
        qEps1 * mpcSparseSlack z i := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      mpcSparseLocalVec, zero_mul, Finset.sum_const_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htr : (((C i)ᵀ * Qy i) *ᵥ r i) ⬝ᵥ mpcSparseState z i k =
        (Qy i *ᵥ r i) ⬝ᵥ (C i *ᵥ mpcSparseState z i k) := by
      rw [← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    simp only [dotProduct] at htr
    rw [← htr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [mpcSparseState_apply]; ring
  rw [hlin]
  have hstages : (∑ k : Fin T,
        (((C i *ᵥ mpcSparseState z i k) ⬝ᵥ (Qy i *ᵥ (C i *ᵥ mpcSparseState z i k)) +
          mpcSparsePlayerDu z i k ⬝ᵥ (Qdu i *ᵥ mpcSparsePlayerDu z i k)) +
          -2 * ((Qy i *ᵥ r i) ⬝ᵥ (C i *ᵥ mpcSparseState z i k)) +
          r i ⬝ᵥ (Qy i *ᵥ r i))) =
      ∑ k : Fin T, mpcStageTrackingCost (C i) (Qy i) (Qdu i) (r i)
        (mpcSparseState z i k) (mpcSparsePlayerDu z i k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mpcStageTrackingCost_def, mpcPredOutput_def]
    set y := C i *ᵥ mpcSparseState z i k
    have hsym : r i ⬝ᵥ (Qy i *ᵥ y) = (Qy i *ᵥ r i) ⬝ᵥ y := by
      calc r i ⬝ᵥ (Qy i *ᵥ y) = (r i ᵥ* Qy i) ⬝ᵥ y := dotProduct_mulVec (r i) (Qy i) y
        _ = ((Qy i)ᵀ *ᵥ r i) ⬝ᵥ y := by rw [mulVec_transpose]
        _ = (Qy i *ᵥ r i) ⬝ᵥ y := by rw [hQy.eq]
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    linarith [dotProduct_comm y (Qy i *ᵥ r i), hsym]
  have hsum_split : (∑ k : Fin T,
        (((C i *ᵥ mpcSparseState z i k) ⬝ᵥ (Qy i *ᵥ (C i *ᵥ mpcSparseState z i k)) +
          mpcSparsePlayerDu z i k ⬝ᵥ (Qdu i *ᵥ mpcSparsePlayerDu z i k)) +
          -2 * ((Qy i *ᵥ r i) ⬝ᵥ (C i *ᵥ mpcSparseState z i k)) +
          r i ⬝ᵥ (Qy i *ᵥ r i))) =
      (∑ k : Fin T,
        ((C i *ᵥ mpcSparseState z i k) ⬝ᵥ (Qy i *ᵥ (C i *ᵥ mpcSparseState z i k)) +
          mpcSparsePlayerDu z i k ⬝ᵥ (Qdu i *ᵥ mpcSparsePlayerDu z i k))) +
      (∑ k : Fin T, -2 * ((Qy i *ᵥ r i) ⬝ᵥ (C i *ᵥ mpcSparseState z i k))) +
      (∑ _ : Fin T, r i ⬝ᵥ (Qy i *ᵥ r i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  change (1 / 2 : ℝ) *
      (2 * (∑ k : Fin T,
        ((C i *ᵥ mpcSparseState z i k) ⬝ᵥ (Qy i *ᵥ (C i *ᵥ mpcSparseState z i k)) +
          mpcSparsePlayerDu z i k ⬝ᵥ (Qdu i *ᵥ mpcSparsePlayerDu z i k))) +
        2 * qEps2 * mpcSparseSlack z i ^ 2) +
      ((∑ k : Fin T, -2 * ((Qy i *ᵥ r i) ⬝ᵥ (C i *ᵥ mpcSparseState z i k))) +
        qEps1 * mpcSparseSlack z i) +
      (∑ _ : Fin T, r i ⬝ᵥ (Qy i *ᵥ r i)) = _
  linarith [hstages, hsum_split]

/-- Unilateral cost differences in the sparse LQ-GNEP coincide identically with unilateral
GT-MPC horizon cost differences. -/
theorem lqPlayerCost_mpcSparse_updatePlayer_sub
    {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    {i : ι} (hQy : (Qy i).IsSymm)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j))
    (zi' : EuclideanSpace ℝ (MPCSparseVar νu σx T i)) :
    lqPlayerCost (mpcSparseQ C Qy Qdu qEps2) (mpcSparseC C Qy qEps1 r) i (updatePlayer z i zi') -
        lqPlayerCost (mpcSparseQ C Qy Qdu qEps2) (mpcSparseC C Qy qEps1 r) i z =
      mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
          (mpcSparsePlayerDu (updatePlayer z i zi') i)
          (mpcSparseState (updatePlayer z i zi') i)
          (mpcSparseSlack (updatePlayer z i zi') i) -
        mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
          (mpcSparsePlayerDu z i) (mpcSparseState z i) (mpcSparseSlack z i) := by
  linarith [lqPlayerCost_mpcSparse_add_offset (C := C) Qdu qEps1 qEps2 r hQy (updatePlayer z i zi'),
    lqPlayerCost_mpcSparse_add_offset (C := C) Qdu qEps1 qEps2 r hQy z]

/-- Equality-constraint row index `ι × Fin T × σx` for the sparse GT-MPC dynamics. -/
abbrev MPCSparseEqIdx (ι σx : Type*) (T : ℕ) : Type _ := ι × Fin T × σx

/-- Shared equality-constraint matrix `mpcSparseE` encoding
$x^i_{k+1} - \mathcal{A}^i x^i_k - \mathcal{B}^i \sum_{m \le k} \Delta u_m$. -/
noncomputable def mpcSparseE {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) :
    Matrix (MPCSparseEqIdx ι σx T) (Σ j, MPCSparseVar νu σx T j) ℝ := by
  classical
  exact Matrix.of fun ⟨i, k, s⟩ ⟨j, v⟩ ↦
    match v with
    | Sum.inl (m, l) => if m ≤ k then -B i s ⟨j, l⟩ else 0
    | Sum.inr (Sum.inl (m, s')) =>
      (if j = i ∧ m = k ∧ s' = s then (1 : ℝ) else 0) -
        (if j = i ∧ m.1 + 1 = k.1 then A i s s' else 0)
    | Sum.inr (Sum.inr ()) => 0
theorem mpcSparseE_def {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) :
    mpcSparseE (T := T) A B = by
      classical
      exact Matrix.of fun ⟨i, k, s⟩ ⟨j, v⟩ ↦
        match v with
        | Sum.inl (m, l) => if m ≤ k then -B i s ⟨j, l⟩ else 0
        | Sum.inr (Sum.inl (m, s')) =>
          (if j = i ∧ m = k ∧ s' = s then (1 : ℝ) else 0) -
            (if j = i ∧ m.1 + 1 = k.1 then A i s s' else 0)
        | Sum.inr (Sum.inr ()) => 0 := by rfl

/-- Right-hand side vector `mpcSparseE_rhs` of the sparse dynamic equality constraints. -/
def mpcSparseE_rhs {ι σx : Type*} [Fintype ι] [Fintype σx] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ) :
    MPCSparseEqIdx ι σx T → ℝ :=
  fun ⟨i, k, s⟩ ↦ (if k.1 = 0 then (A i *ᵥ x0 i) s else 0) + (B i *ᵥ uPrev) s
theorem mpcSparseE_rhs_def {ι σx : Type*} [Fintype ι] [Fintype σx] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ) :
    mpcSparseE_rhs (T := T) A B x0 uPrev =
      fun ⟨i, k, s⟩ ↦ (if k.1 = 0 then (A i *ᵥ x0 i) s else 0) + (B i *ᵥ uPrev) s := by rfl

private lemma mpcSparseE_mulVec_eq_iff {ι σx : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    mpcSparseE A B *ᵥ z.ofLp = mpcSparseE_rhs A B x0 uPrev ↔
      ∀ i : ι, IsMPCDynConsistent (A i) (B i) (x0 i)
        (mpcInputAt uPrev (mpcSparseDu z)) (mpcSparseState z i) := by
  classical
  have hrow : ∀ (i : ι) (k : Fin T) (s : σx),
      (mpcSparseE A B *ᵥ z.ofLp) ⟨i, k, s⟩ =
        mpcSparseState z i k s -
          (if k.1 = 0 then 0 else
            (A i *ᵥ (Fin.cons (x0 i) (mpcSparseState z i) : Fin (T + 1) → σx → ℝ) k.castSucc) s) -
          (B i *ᵥ (mpcInputAt uPrev (mpcSparseDu z) k - uPrev)) s := by
    intro i k s
    conv_lhs =>
      simp only [mpcSparseE, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_unique, of_apply, zero_mul, add_zero]
    rw [Finset.sum_add_distrib]
    have hdu : (∑ j : ι, ∑ m : Fin T, ∑ l : νu j,
          (if m ≤ k then -B i s ⟨j, l⟩ else 0) * z.ofLp ⟨j, Sum.inl (m, l)⟩) =
        -(B i *ᵥ (mpcInputAt uPrev (mpcSparseDu z) k - uPrev)) s := by
      simp only [mulVec, dotProduct, Fintype.sum_sigma, Pi.sub_apply, mpcInputAt_apply,
        add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m ≤ k <;> simp [hm, mpcSparseDu_apply]
    have hx_split : (∑ j : ι, ∑ m : Fin T, ∑ s' : σx,
          ((if j = i ∧ m = k ∧ s' = s then (1 : ℝ) else 0) -
            (if j = i ∧ m.1 + 1 = k.1 then A i s s' else 0)) *
            z.ofLp ⟨j, Sum.inr (Sum.inl (m, s'))⟩) =
        (∑ j : ι, ∑ m : Fin T, ∑ s' : σx,
          (if j = i ∧ m = k ∧ s' = s then (1 : ℝ) else 0) *
            z.ofLp ⟨j, Sum.inr (Sum.inl (m, s'))⟩) -
        (∑ j : ι, ∑ m : Fin T, ∑ s' : σx,
          (if j = i ∧ m.1 + 1 = k.1 then A i s s' else 0) *
            z.ofLp ⟨j, Sum.inr (Sum.inl (m, s'))⟩) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have hx₁ : (∑ j : ι, ∑ m : Fin T, ∑ s' : σx,
          (if j = i ∧ m = k ∧ s' = s then (1 : ℝ) else 0) *
            z.ofLp ⟨j, Sum.inr (Sum.inl (m, s'))⟩) = mpcSparseState z i k s := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single s]
          · simp [mpcSparseState_apply]
          · intro s' _ hs'; simp [hs']
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hx₂ : (∑ j : ι, ∑ m : Fin T, ∑ s' : σx,
          (if j = i ∧ m.1 + 1 = k.1 then A i s s' else 0) *
            z.ofLp ⟨j, Sum.inr (Sum.inl (m, s'))⟩) =
        if k.1 = 0 then 0 else
          (A i *ᵥ (Fin.cons (x0 i) (mpcSparseState z i) : Fin (T + 1) → σx → ℝ) k.castSucc) s := by
      rw [Finset.sum_eq_single i]
      · rcases k with ⟨kval, hklt⟩
        cases kval with
        | zero =>
          simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
        | succ kval' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          let m₀ : Fin T := ⟨kval', Nat.lt_of_succ_lt hklt⟩
          rw [Finset.sum_eq_single m₀]
          · have hcast : (⟨kval' + 1, hklt⟩ : Fin T).castSucc = m₀.succ := rfl
            rw [hcast, Fin.cons_succ]
            simp [m₀, mulVec, dotProduct, mpcSparseState_apply]
          · intro m _ hm
            refine Finset.sum_eq_zero fun s' _ ↦ ?_
            have hne : m.1 + 1 ≠ kval' + 1 := fun heq ↦ hm (Fin.ext (Nat.succ.inj heq))
            simp only [true_and, hne, ↓reduceIte, zero_mul]
          · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀
      · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdu, hx_split, hx₁, hx₂]; ring
  simp only [funext_iff, Prod.forall, isMPCDynConsistent_iff, hrow, mpcSparseE_rhs_def,
    mulVec_sub, Pi.sub_apply, Pi.add_apply]
  refine forall_congr' fun i ↦ forall_congr' fun k ↦ forall_congr' fun s ↦ ?_
  rcases k with ⟨kval, hklt⟩
  cases kval with
  | zero =>
    have h0 : (⟨0, hklt⟩ : Fin T).castSucc = 0 := rfl
    simp only [h0, Fin.cons_zero, ↓reduceIte]
    constructor <;> intro h <;> linarith
  | succ kval' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    constructor <;> intro h <;> linarith

/-- Shared and local inequality row index covering softened output bounds, cumulative input bounds,
input-increment bounds, and slack nonnegativity. -/
abbrev MPCIneqIdx (ι : Type*) (νu : ι → Type*) (σy : Type*) (T : ℕ) : Type _ :=
  ((ι × Fin T × σy) ⊕ (ι × Fin T × σy)) ⊕
    ((((Σ i, νu i) × Fin T) ⊕ ((Σ i, νu i) × Fin T)) ⊕
      ((((Σ i, νu i) × Fin T) ⊕ ((Σ i, νu i) × Fin T)) ⊕ ι))

/-- Inequality constraint matrix `mpcSparseA` for the sparse GT-MPC LQ-GNEP. -/
noncomputable def mpcSparseA {ι σx σy : Type*} {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) :
    Matrix (MPCIneqIdx ι νu σy T) (Σ j, MPCSparseVar νu σx T j) ℝ := by
  classical
  exact Matrix.of fun idx ⟨j, v⟩ ↦
    match idx with
    | Sum.inl (Sum.inl (i, k, l)) =>
      match v with
      | Sum.inr (Sum.inl (m, s)) => if j = i ∧ m = k then -C i l s else 0
      | Sum.inr (Sum.inr ()) => -1
      | _ => 0
    | Sum.inl (Sum.inr (i, k, l)) =>
      match v with
      | Sum.inr (Sum.inl (m, s)) => if j = i ∧ m = k then C i l s else 0
      | Sum.inr (Sum.inr ()) => -1
      | _ => 0
    | Sum.inr (Sum.inl (Sum.inl (p, k))) =>
      match v with
      | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then -1 else 0
      | _ => 0
    | Sum.inr (Sum.inl (Sum.inr (p, k))) =>
      match v with
      | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then 1 else 0
      | _ => 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, k)))) =>
      match v with
      | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then -1 else 0
      | _ => 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, k)))) =>
      match v with
      | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then 1 else 0
      | _ => 0
    | Sum.inr (Sum.inr (Sum.inr i)) =>
      match v with
      | Sum.inr (Sum.inr ()) => if j = i then -1 else 0
      | _ => 0
theorem mpcSparseA_def {ι σx σy : Type*} {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) :
    mpcSparseA (νu := νu) (T := T) C = by
      classical
      exact Matrix.of fun idx ⟨j, v⟩ ↦
        match idx with
        | Sum.inl (Sum.inl (i, k, l)) =>
          match v with
          | Sum.inr (Sum.inl (m, s)) => if j = i ∧ m = k then -C i l s else 0
          | Sum.inr (Sum.inr ()) => -1
          | _ => 0
        | Sum.inl (Sum.inr (i, k, l)) =>
          match v with
          | Sum.inr (Sum.inl (m, s)) => if j = i ∧ m = k then C i l s else 0
          | Sum.inr (Sum.inr ()) => -1
          | _ => 0
        | Sum.inr (Sum.inl (Sum.inl (p, k))) =>
          match v with
          | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then -1 else 0
          | _ => 0
        | Sum.inr (Sum.inl (Sum.inr (p, k))) =>
          match v with
          | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then 1 else 0
          | _ => 0
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, k)))) =>
          match v with
          | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then -1 else 0
          | _ => 0
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, k)))) =>
          match v with
          | Sum.inl (m, l) => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then 1 else 0
          | _ => 0
        | Sum.inr (Sum.inr (Sum.inr i)) =>
          match v with
          | Sum.inr (Sum.inr ()) => if j = i then -1 else 0
          | _ => 0 := by rfl

/-- Right-hand side bound vector `mpcSparseB` for the sparse GT-MPC inequality constraints. -/
def mpcSparseB {ι σy : Type*} {νu : ι → Type*} {T : ℕ}
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ) : MPCIneqIdx ι νu σy T → ℝ
  | Sum.inl (Sum.inl (i, _, l)) => -yMin i l
  | Sum.inl (Sum.inr (i, _, l)) => yMax i l
  | Sum.inr (Sum.inl (Sum.inl (p, _))) => uPrev p - uMin p.1 p.2
  | Sum.inr (Sum.inl (Sum.inr (p, _))) => uMax p.1 p.2 - uPrev p
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, _)))) => -duMin p.1 p.2
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, _)))) => duMax p.1 p.2
  | Sum.inr (Sum.inr (Sum.inr _)) => 0
theorem mpcSparseB_def {ι σy : Type*} {νu : ι → Type*} {T : ℕ}
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ) :
    mpcSparseB (T := T) yMin yMax uMin uMax duMin duMax uPrev = fun idx ↦
      match idx with
      | Sum.inl (Sum.inl (i, _, l)) => -yMin i l
      | Sum.inl (Sum.inr (i, _, l)) => yMax i l
      | Sum.inr (Sum.inl (Sum.inl (p, _))) => uPrev p - uMin p.1 p.2
      | Sum.inr (Sum.inl (Sum.inr (p, _))) => uMax p.1 p.2 - uPrev p
      | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, _)))) => -duMin p.1 p.2
      | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, _)))) => duMax p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr _)) => 0 := by rfl

private lemma mpcSparseA_le_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ)
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    (∀ idx, (mpcSparseA C *ᵥ z.ofLp) idx ≤
        mpcSparseB yMin yMax uMin uMax duMin duMax uPrev idx) ↔
      IsMPCOutputFeasible C yMin yMax (mpcSparseState z) (mpcSparseSlack z) ∧
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcSparseDu z) (mpcSparseSlack z) := by
  classical
  have hout_lo : ∀ (i : ι) (k : Fin T) (l : σy),
      (mpcSparseA C *ᵥ z.ofLp) (Sum.inl (Sum.inl (i, k, l))) =
        -mpcPredOutput (C i) (mpcSparseState z i k) l - ∑ j : ι, mpcSparseSlack z j := by
    intro i k l
    simp only [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique, default, of_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
    have hx : (∑ j : ι, ∑ m : Fin T, ∑ s : σx,
          (if j = i ∧ m = k then -C i l s else 0) * z.ofLp ⟨j, Sum.inr (Sum.inl (m, s))⟩) =
        -mpcPredOutput (C i) (mpcSparseState z i k) l := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp [mpcPredOutput_apply, mulVec, dotProduct, mpcSparseState_apply,
            ← Finset.sum_neg_distrib]
        · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hx]; simp [mpcSparseSlack_apply, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  have hout_hi : ∀ (i : ι) (k : Fin T) (l : σy),
      (mpcSparseA C *ᵥ z.ofLp) (Sum.inl (Sum.inr (i, k, l))) =
        mpcPredOutput (C i) (mpcSparseState z i k) l - ∑ j : ι, mpcSparseSlack z j := by
    intro i k l
    simp only [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique, default, of_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
    have hx : (∑ j : ι, ∑ m : Fin T, ∑ s : σx,
          (if j = i ∧ m = k then C i l s else 0) * z.ofLp ⟨j, Sum.inr (Sum.inl (m, s))⟩) =
        mpcPredOutput (C i) (mpcSparseState z i k) l := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp [mpcPredOutput_apply, mulVec, dotProduct, mpcSparseState_apply]
        · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hx]; simp [mpcSparseSlack_apply, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  have hu_sum : ∀ (p : Σ i, νu i) (k : Fin T) (sgn : ℝ),
      (∑ j : ι, ∑ m : Fin T, ∑ l : νu j,
          (if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then sgn else 0) *
            z.ofLp ⟨j, Sum.inl (m, l)⟩) =
        sgn * (mpcInputAt uPrev (mpcSparseDu z) k p - uPrev p) := by
    rintro ⟨i, l₀⟩ k sgn
    rw [Finset.sum_eq_single i]
    · simp only [mpcInputAt_apply, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single l₀]
      · by_cases hm : m ≤ k <;> simp [hm, mpcSparseDu_apply]
      · intro l _ hl
        have hne : (⟨i, l⟩ : Σ a, νu a) ≠ ⟨i, l₀⟩ :=
          fun h ↦ hl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [hne]
      · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
    · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        have hne : (⟨j, l⟩ : Σ a, νu a) ≠ ⟨i, l₀⟩ := fun h ↦ hj (congrArg Sigma.fst h)
        simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdu_single : ∀ (p : Σ i, νu i) (k : Fin T) (sgn : ℝ),
      (∑ j : ι, ∑ m : Fin T, ∑ l : νu j,
          (if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then sgn else 0) *
            z.ofLp ⟨j, Sum.inl (m, l)⟩) = sgn * mpcSparseDu z k p := by
    rintro ⟨i, l₀⟩ k sgn
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l₀]
        · simp [mpcSparseDu_apply]
        · intro l _ hl
          have hne : (⟨i, l⟩ : Σ a, νu a) ≠ ⟨i, l₀⟩ :=
            fun h ↦ hl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp [hne]
        · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
      · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        have hne : (⟨j, l⟩ : Σ a, νu a) ≠ ⟨i, l₀⟩ := fun h ↦ hj (congrArg Sigma.fst h)
        simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hslack : ∀ i : ι, (mpcSparseA C *ᵥ z.ofLp) (Sum.inr (Sum.inr (Sum.inr i))) =
      -mpcSparseSlack z i := by
    intro i
    simp only [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_unique, default, of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp [mpcSparseSlack_apply]
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu_lo : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcSparseA C *ᵥ z.ofLp) (Sum.inr (Sum.inl (Sum.inl (p, k)))) =
        -(mpcInputAt uPrev (mpcSparseDu z) k p - uPrev p) := fun p k ↦ by
    simpa [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hu_sum p k (-1)
  have hu_hi : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcSparseA C *ᵥ z.ofLp) (Sum.inr (Sum.inl (Sum.inr (p, k)))) =
        mpcInputAt uPrev (mpcSparseDu z) k p - uPrev p := fun p k ↦ by
    simpa [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hu_sum p k 1
  have hdu_lo : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcSparseA C *ᵥ z.ofLp) (Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, k))))) =
        -mpcSparseDu z k p := fun p k ↦ by
    simpa [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hdu_single p k (-1)
  have hdu_hi : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcSparseA C *ᵥ z.ofLp) (Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, k))))) =
        mpcSparseDu z k p := fun p k ↦ by
    simpa [mpcSparseA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hdu_single p k 1
  simp only [Sum.forall, Prod.forall, Sigma.forall, hout_lo, hout_hi, hu_lo, hu_hi,
    hdu_lo, hdu_hi, hslack, mpcSparseB, isMPCOutputFeasible_iff, isMPCLocalFeasible_iff]
  constructor
  · rintro ⟨⟨hylo, hyhi⟩, ⟨hulo, huhi⟩, ⟨hdulo, hduhi⟩, heps⟩
    refine ⟨fun i k l ↦ ⟨by linarith [hylo i k l], by linarith [hyhi i k l]⟩,
      fun i k j ↦ ⟨by linarith [hulo i j k], by linarith [huhi i j k]⟩,
      fun i k j ↦ ⟨by linarith [hdulo i j k], by linarith [hduhi i j k]⟩,
      fun i ↦ by linarith [heps i]⟩
  · rintro ⟨hy, hu, hdu, heps⟩
    refine ⟨⟨fun i k l ↦ by linarith [(hy i k l).1], fun i k l ↦ by linarith [(hy i k l).2]⟩,
      ⟨fun i j k ↦ by linarith [(hu i k j).1], fun i j k ↦ by linarith [(hu i k j).2]⟩,
      ⟨fun i j k ↦ by linarith [(hdu i k j).1], fun i j k ↦ by linarith [(hdu i k j).2]⟩,
      fun i ↦ by linarith [heps i]⟩

/-- Exact sparse constraint-set characterization: `z` belongs to `sharedConstraintSet` of the
sparse LQ-GNEP if and only if `z` satisfies all GT-MPC dynamic, softened output, and local
input/increment/slack constraints. -/
theorem mem_mpcSparseConstraintSet_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    z ∈ sharedConstraintSet (mpcSparseA C)
        (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) ↔
      (∀ i : ι, IsMPCDynConsistent (A i) (B i) (x0 i)
        (mpcInputAt uPrev (mpcSparseDu z)) (mpcSparseState z i)) ∧
      IsMPCOutputFeasible C yMin yMax (mpcSparseState z) (mpcSparseSlack z) ∧
      IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcSparseDu z) (mpcSparseSlack z) := by
  rw [mem_sharedConstraintSet_iff, mpcSparseA_le_iff, mpcSparseE_mulVec_eq_iff, and_comm]

end SparseCasting

end Papers.arxiv_2608_07336
