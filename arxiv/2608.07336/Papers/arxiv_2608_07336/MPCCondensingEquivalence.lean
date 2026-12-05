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

public import Papers.arxiv_2608_07336.MPCCondensing

/-!
# GT-MPC Condensing Equivalence Under Decoupled Inputs and Coupled Counterexamples

Formalization in Lean under standard Lean axioms of the sparse-vs-condensed GT-MPC equivalence
theory and coupled-input counterexamples clarifying `\label{sec:mpc}` of Alberto Bemporad and
Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via
Quadratic Programming* (`arXiv:2608.07336v1`, `main.tex`,
lines 665–666).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Decoupled-input predicate and zero-coupling identities: `IsMPCDecoupledInput`,
  `mpcCondStateMat_eq_zero_of_ne`, `mpcCondQ_eq_zero_of_ne`, `mpcCondC_eq_zero_of_ne`,
  `isSymm_pseudogradMat_mpcCondQ_of_decoupled`, `isMonotonePseudograd_mpcCond_of_decoupled`.
- Unconditional sparse-vs-condensed equivalence under `IsMPCDecoupledInput B`:
  `mpcCondLift_updatePlayer_of_decoupled`,
  `inner_pseudogradient_mpcCond_eq_mpcSparse_lift_of_decoupled`,
  `isAppGNE_mpcCond_iff_isAppGNE_mpcSparse_lift_of_decoupled`,
  `isGNE_mpcCond_iff_isGNE_mpcSparse_lift_of_decoupled`,
  `isVGNE_mpcCond_iff_isVGNE_mpcSparse_lift_of_decoupled`,
  `mpcCond_qp_reformulation_of_decoupled`.
- Coupled-input counterexamples (`B^i_j ≠ 0` for `j ≠ i`):
  `exists_coupled_B_mpcCond_nonMonotone`,
  `exists_coupled_B_mpcCond_equilibrium_mismatch`.

## Source correspondence

Anchored to `main.tex` (lines 665–666):
- Condensing equivalence under decoupled agent-input matrices $B^i_j = 0$ ($j \ne i$):
  `IsMPCDecoupledInput`..`mpcCond_qp_reformulation_of_decoupled`.
- Coupled-input failure of condensed monotonicity and sparse-vs-condensed equilibrium equivalence:
  `exists_coupled_B_mpcCond_nonMonotone`, `exists_coupled_B_mpcCond_equilibrium_mismatch`.

## Formalization Notes

At `main.tex`, lines 665–666, the paper states
that eliminating the state variables $x^i_k$ yields a condensed LQ-GNEP with shared inequality
constraints solvable by the paper's methods (without stating a cross-player input-decoupling
assumption or verifying positive semidefiniteness of the condensed symmetric pseudogradient
matrix). Under general coupled input matrices $B^i_j \ne 0$ ($j \ne i$) with strictly positive
definite weights $Q_y^{(i)}, Q_{\Delta u}^{(i)} \succ 0$ and $q_{\varepsilon,2} > 0$, the
symmetric part `Matrix.symPart F_cond` fails positive semidefiniteness
(`exists_coupled_B_mpcCond_nonMonotone`), and even when `(Matrix.symPart F_cond).PosDef` holds,
condensed `IsVGNE`/`IsGNE` and sparse `IsVGNE`/`IsGNE` do not coincide under
`mpcCondLift` / `mpcCondProj` (`exists_coupled_B_mpcCond_equilibrium_mismatch`). Both monotonicity
(`isMonotonePseudograd_mpcCond_of_decoupled`, `mpcCond_qp_reformulation_of_decoupled`) and full
`IsGNE`/`IsAppGNE`/`IsVGNE` equivalence hold unconditionally when `IsMPCDecoupledInput B`.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2608_07336

open GameTheory

/-! ### 1. Decoupled Input Matrices, Block Sparsity, and Monotonicity -/

section DecoupledCondensing

/-- Player-decoupled input-matrix predicate: agent `i`'s prediction state dynamics `B i` depend
only on agent `i`'s own control block (`B i r ⟨j, s⟩ = 0` whenever `i ≠ j`). -/
def IsMPCDecoupledInput {ι σx : Type*} {νu : ι → Type*}
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) : Prop :=
  ∀ i j : ι, i ≠ j → ∀ (r : σx) (s : νu j), B i r ⟨j, s⟩ = 0

theorem isMPCDecoupledInput_def {ι σx : Type*} {νu : ι → Type*}
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) :
    IsMPCDecoupledInput B =
      (∀ i j : ι, i ≠ j → ∀ (r : σx) (s : νu j), B i r ⟨j, s⟩ = 0) := by rfl

@[simp, grind =] theorem isMPCDecoupledInput_iff {ι σx : Type*} {νu : ι → Type*}
    {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ} :
    IsMPCDecoupledInput B ↔
      ∀ i j : ι, i ≠ j → ∀ (r : σx) (s : νu j), B i r ⟨j, s⟩ = 0 := by exact Iff.rfl

private lemma mpcStateRollout_zero_of_mulVec_zero {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (u : Fin T → (Σ j, νu j) → ℝ) (hu : ∀ k, Bi *ᵥ u k = 0) (t : Fin (T + 1)) :
    mpcStateRollout Ai Bi 0 u t = 0 := by
  induction t using Fin.induction with
  | zero => simp
  | succ k ih => simp [mpcStateRollout_succ, ih, hu k]

/-- Under `IsMPCDecoupledInput B`, agent `i`'s state-rollout matrix `mpcCondStateMat (A i) (B i) k`
has zero entries in all columns belonging to other players `col.1 ≠ i`. -/
theorem mpcCondStateMat_eq_zero_of_ne {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    (hB : IsMPCDecoupledInput B) {i : ι} (k : Fin T) (s : σx)
    {col : Σ j, MPCCondVar νu T j} (hcol : col.1 ≠ i) :
    mpcCondStateMat (A i) (B i) k s col = 0 := by
  classical
  rw [mpcCondStateMat_apply]
  let du : Fin T → (Σ j, νu j) → ℝ :=
    fun m p ↦ (Pi.single col (1 : ℝ) : (Σ j, MPCCondVar νu T j) → ℝ) ⟨p.1, Sum.inl (m, p.2)⟩
  have hu : ∀ m, B i *ᵥ mpcInputAt 0 du m = 0 := fun m ↦ by
    ext r
    simp only [mulVec, dotProduct, Fintype.sum_sigma, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      have hdu : mpcInputAt 0 du m ⟨j, l⟩ = 0 := by
        simp only [mpcInputAt_apply, Pi.zero_apply, zero_add]
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        split_ifs with hm'
        · have hne : (⟨j, Sum.inl (m', l)⟩ : Σ a, MPCCondVar νu T a) ≠ col :=
            fun h ↦ hcol (congrArg Sigma.fst h).symm
          dsimp only [du]; rw [Pi.single_eq_of_ne hne]
        · rfl
      rw [hdu, mul_zero]
    · rw [hB i j (Ne.symm hj) r l, zero_mul]
  rw [mpcStateRollout_zero_of_mulVec_zero (A i) (B i) (mpcInputAt 0 du) hu k.succ, Pi.zero_apply]

/-- Under `IsMPCDecoupledInput B`, agent `i`'s condensed Hessian `mpcCondQ ... i` vanishes outside
the `(i, i)` diagonal player block. -/
theorem mpcCondQ_eq_zero_of_ne {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps2 : ℝ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    (hB : IsMPCDecoupledInput B) {i : ι} {p q : Σ j, MPCCondVar νu T j}
    (hpq : p.1 ≠ i ∨ q.1 ≠ i) :
    mpcCondQ (T := T) C Qy Qdu qEps2 A B i p q = 0 := by
  classical
  rw [mpcCondQ_def]
  have hS : ∀ (k : Fin T) (l : σy),
      p.1 ≠ i → (C i * mpcCondStateMat (A i) (B i) k) l p = 0 := fun k l hp ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [mpcCondStateMat_eq_zero_of_ne hB k s hp, mul_zero]
  have hSq : ∀ (k : Fin T) (l : σy),
      q.1 ≠ i → (C i * mpcCondStateMat (A i) (B i) k) l q = 0 := fun k l hq ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [mpcCondStateMat_eq_zero_of_ne hB k s hq, mul_zero]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.of_apply]
  have hterm_k : ∀ k : Fin T,
      ((C i * mpcCondStateMat (A i) (B i) k)ᵀ * Qy i *
        (C i * mpcCondStateMat (A i) (B i) k)) p q = 0 := fun k ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases hpq with hp | hq
    · rw [Matrix.mul_apply]
      have h0 : (∑ x_1 : σy,
          (C i * mpcCondStateMat (A i) (B i) k)ᵀ p x_1 * Qy i x_1 x) = 0 :=
        Finset.sum_eq_zero fun x_1 _ ↦ by rw [Matrix.transpose_apply, hS k x_1 hp, zero_mul]
      rw [h0, zero_mul]
    · rw [hSq k x hq, mul_zero]
  simp only [hterm_k, Finset.sum_const_zero, mul_zero, zero_add]
  rcases hpq with hp | hq
  · simp [hp]
  · split_ifs <;> simp_all

/-- Under `IsMPCDecoupledInput B`, agent `i`'s condensed linear vector `mpcCondC ... i` vanishes
at every coordinate `p` with `p.1 ≠ i`. -/
theorem mpcCondC_eq_zero_of_ne {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ} {qEps1 : ℝ}
    {r : ∀ _ : ι, σy → ℝ} {A : ∀ _ : ι, Matrix σx σx ℝ}
    {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ} {x0 : ∀ _ : ι, σx → ℝ}
    {uPrev : (Σ j, νu j) → ℝ}
    (hB : IsMPCDecoupledInput B) {i : ι} {p : Σ j, MPCCondVar νu T j} (hp : p.1 ≠ i) :
    mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev i p = 0 := by
  classical
  rw [mpcCondC_def]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm_k : ∀ k : Fin T,
      ((C i * mpcCondStateMat (A i) (B i) k)ᵀ *ᵥ
        (Qy i *ᵥ (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i))) p = 0 :=
    fun k ↦ by
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h0 : (C i * mpcCondStateMat (A i) (B i) k) l p = 0 := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by rw [mpcCondStateMat_eq_zero_of_ne hB k s hp, mul_zero]
      rw [Matrix.transpose_apply, h0, zero_mul]
  simp only [hterm_k, Finset.sum_const_zero, mul_zero, zero_add]
  simp [hp]

/-- Under `IsMPCDecoupledInput B`, `(Qy i).IsSymm`, and `(Qdu i).IsSymm`, the assembled
condensed pseudogradient matrix `pseudogradMat (mpcCondQ ...)` is symmetric (so the decoupled
condensed game is a potential game). -/
theorem isSymm_pseudogradMat_mpcCondQ_of_decoupled {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps2 : ℝ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).IsSymm) (hQdu : ∀ i, (Qdu i).IsSymm) :
    (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B)).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply, pseudogradMat_apply, pseudogradMat_apply]
  by_cases hpq : p.1 = q.1
  · have hsymm := isSymm_mpcCondQ (T := T) (C := C) (qEps2 := qEps2) (A := A) (B := B)
      (hQy p.1) (hQdu p.1)
    rw [← hpq]
    exact hsymm.apply p q
  · rw [mpcCondQ_eq_zero_of_ne (C := C) (Qy := Qy) (Qdu := Qdu) (qEps2 := qEps2) (A := A)
        hB (Or.inr hpq),
      mpcCondQ_eq_zero_of_ne (C := C) (Qy := Qy) (Qdu := Qdu) (qEps2 := qEps2) (A := A)
        hB (Or.inr (Ne.symm hpq))]

private noncomputable def mpcCondLiftLin {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (d : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j) :=
  WithLp.toLp 2 fun ⟨i, v⟩ ↦
    match v with
    | Sum.inl (k, j) => mpcCondPlayerDu d i k j
    | Sum.inr (Sum.inl (k, s)) => (mpcCondStateMat (A i) (B i) k *ᵥ d.ofLp) s
    | Sum.inr (Sum.inr ()) => mpcCondSlack d i

private lemma mpcCondLift_add {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w d : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcCondLift A B x0 uPrev (w + d) = mpcCondLift A B x0 uPrev w + mpcCondLiftLin A B d := by
  ext ⟨i, v⟩
  rcases v with ⟨k, j⟩ | ⟨k, s⟩ | ⟨⟨⟩⟩
  · simp [mpcCondLiftLin]
  · simp [mpcCondLiftLin, mulVec_add]; ring
  · simp [mpcCondLiftLin]

private lemma mpcCondLift_sub {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w d : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcCondLift A B x0 uPrev (w - d) = mpcCondLift A B x0 uPrev w - mpcCondLiftLin A B d := by
  ext ⟨i, v⟩
  rcases v with ⟨k, j⟩ | ⟨k, s⟩ | ⟨⟨⟩⟩
  · simp [mpcCondLiftLin]
  · simp [mpcCondLiftLin, mulVec_sub]; ring
  · simp [mpcCondLiftLin]

private lemma mpcCondLift_sub_mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w₁ w₀ : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcCondLift A B x0 uPrev w₁ - mpcCondLift A B x0 uPrev w₀ =
      mpcCondLiftLin A B (w₁ - w₀) := by
  have h := mpcCondLift_add A B x0 uPrev w₀ (w₁ - w₀)
  rw [add_sub_cancel] at h
  exact sub_eq_of_eq_add' h

private lemma lqPlayerCost_add_sub_sub {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) {i : ι} (hQi : (Q i).IsSymm)
    (x d : EuclideanSpace ℝ (Σ k, ν k)) :
    lqPlayerCost Q c i (x + d) - lqPlayerCost Q c i (x - d) =
      2 * ((Q i *ᵥ x.ofLp + c i) ⬝ᵥ d.ofLp) := by
  have hsymm : x.ofLp ⬝ᵥ (Q i *ᵥ d.ofLp) = d.ofLp ⬝ᵥ (Q i *ᵥ x.ofLp) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, hQi.eq, ← dotProduct_mulVec,
      dotProduct_comm]
  simp only [lqPlayerCost_def, WithLp.ofLp_add, WithLp.ofLp_sub, mulVec_add, mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  linarith [hsymm, dotProduct_comm (Q i *ᵥ x.ofLp) d.ofLp, dotProduct_comm (c i) d.ofLp]

private lemma mpcSparseQ_eq_zero_of_ne {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ) {i : ι}
    {p q : Σ j, MPCSparseVar νu σx T j} (hpq : p.1 ≠ i ∨ q.1 ≠ i) :
    mpcSparseQ (T := T) C Qy Qdu qEps2 i p q = 0 := by
  classical
  rw [mpcSparseQ_def, Matrix.of_apply]
  rcases hpq with hp | hq
  · simp [hp]
  · split_ifs <;> simp_all

private lemma mpcSparseC_eq_zero_of_ne {ι σx σy : Type*} [Fintype σy]
    {νu : ι → Type*} {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ) (qEps1 : ℝ)
    (r : ∀ _ : ι, σy → ℝ) {i : ι} {p : Σ j, MPCSparseVar νu σx T j} (hp : p.1 ≠ i) :
    mpcSparseC (T := T) C Qy qEps1 r i p = 0 := by
  classical
  rw [mpcSparseC_def]; simp [hp]

private lemma sum_dotProduct_of_blockDiag {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (Q : ∀ _ : ι, Matrix (Σ k, α k) (Σ k, α k) ℝ)
    (c : ∀ _ : ι, (Σ k, α k) → ℝ)
    (hQzero : ∀ i {p q : Σ k, α k}, p.1 ≠ i ∨ q.1 ≠ i → Q i p q = 0)
    (hczero : ∀ i {p : Σ k, α k}, p.1 ≠ i → c i p = 0)
    (x d : (Σ k, α k) → ℝ) :
    (∑ i : ι, (Q i *ᵥ x + c i) ⬝ᵥ d) = (pseudogradMat Q *ᵥ x + pseudogradVec c) ⬝ᵥ d := by
  have hrow : ∀ i : ι, (Q i *ᵥ x + c i) ⬝ᵥ d =
      ∑ u : α i, (pseudogradMat Q *ᵥ x + pseudogradVec c) ⟨i, u⟩ * d ⟨i, u⟩ := fun i ↦ by
    simp only [dotProduct, Fintype.sum_sigma, Pi.add_apply]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmv : (Q i *ᵥ x) ⟨i, u⟩ = (pseudogradMat Q *ᵥ x) ⟨i, u⟩ := by
        simp only [mulVec, dotProduct, pseudogradMat_apply]
      rw [hmv, ← pseudogradVec_apply c ⟨i, u⟩]
    · intro j _ hj
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hmv : (Q i *ᵥ x) ⟨j, u⟩ = 0 := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_eq_zero fun q _ ↦ by rw [hQzero i (Or.inl hj), zero_mul]
      rw [hmv, hczero i hj, zero_add, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow]; rw [dotProduct, Fintype.sum_sigma]

private lemma mpcCond_player_directional_eq_mpcSparse {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (hQy : ∀ i, (Qy i).IsSymm) (hQdu : ∀ i, (Qdu i).IsSymm)
    (w d : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) (i : ι) :
    (mpcCondQ (T := T) C Qy Qdu qEps2 A B i *ᵥ w.ofLp +
        mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev i) ⬝ᵥ d.ofLp =
      (mpcSparseQ (T := T) C Qy Qdu qEps2 i *ᵥ (mpcCondLift A B x0 uPrev w).ofLp +
        mpcSparseC (T := T) C Qy qEps1 r i) ⬝ᵥ (mpcCondLiftLin A B d).ofLp := by
  have h1 := lqPlayerCost_add_sub_sub (mpcCondQ (T := T) C Qy Qdu qEps2 A B)
    (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev) (isSymm_mpcCondQ (hQy i) (hQdu i)) w d
  have h2 := lqPlayerCost_add_sub_sub (mpcSparseQ (T := T) C Qy Qdu qEps2)
    (mpcSparseC (T := T) C Qy qEps1 r) (isSymm_mpcSparseQ (hQy i) (hQdu i))
    (mpcCondLift A B x0 uPrev w) (mpcCondLiftLin A B d)
  have heq1 := lqPlayerCost_mpcCond_eq_mpcSparse_lift C Qy Qdu qEps1 qEps2 r A B x0 uPrev
    (hQy i) (w + d)
  have heq2 := lqPlayerCost_mpcCond_eq_mpcSparse_lift C Qy Qdu qEps1 qEps2 r A B x0 uPrev
    (hQy i) (w - d)
  rw [mpcCondLift_add] at heq1; rw [mpcCondLift_sub] at heq2
  linarith

/-- Under `IsMPCDecoupledInput B`, `(Qy i).IsSymm`, and `(Qdu i).IsSymm`, the condensed
pseudogradient pairing `⟪pseudogradient Fcd fcd w, w' - w⟫` matches the sparse pseudogradient
pairing `⟪pseudogradient Fsp fsp (mpcCondLift w), mpcCondLift w' - mpcCondLift w⟫`. -/
theorem inner_pseudogradient_mpcCond_eq_mpcSparse_lift_of_decoupled {ι σx σy : Type*} [Fintype ι]
    [Fintype σx] [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).IsSymm) (hQdu : ∀ i, (Qdu i).IsSymm)
    (w w' : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    inner ℝ (pseudogradient (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
        (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) w) (w' - w) =
      inner ℝ (pseudogradient (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
          (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) (mpcCondLift A B x0 uPrev w))
        (mpcCondLift A B x0 uPrev w' - mpcCondLift A B x0 uPrev w) := by
  have hQcd0 : ∀ i {p q : Σ j, MPCCondVar νu T j}, p.1 ≠ i ∨ q.1 ≠ i →
      mpcCondQ (T := T) C Qy Qdu qEps2 A B i p q = 0 :=
    fun _ _ _ hpq ↦ mpcCondQ_eq_zero_of_ne hB hpq
  have hccd0 : ∀ i {p : Σ j, MPCCondVar νu T j}, p.1 ≠ i →
      mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev i p = 0 :=
    fun _ _ hp ↦ mpcCondC_eq_zero_of_ne hB hp
  have hQsp0 : ∀ i {p q : Σ j, MPCSparseVar νu σx T j}, p.1 ≠ i ∨ q.1 ≠ i →
      mpcSparseQ (T := T) C Qy Qdu qEps2 i p q = 0 :=
    fun _ _ _ hpq ↦ mpcSparseQ_eq_zero_of_ne C Qy Qdu qEps2 hpq
  have hcsp0 : ∀ i {p : Σ j, MPCSparseVar νu σx T j}, p.1 ≠ i →
      mpcSparseC (T := T) C Qy qEps1 r i p = 0 :=
    fun _ _ hp ↦ mpcSparseC_eq_zero_of_ne C Qy qEps1 r hp
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, ofLp_pseudogradient]
  rw [dotProduct_comm (w' - w).ofLp, dotProduct_comm (mpcCondLift A B x0 uPrev w' - _).ofLp,
    mpcCondLift_sub_mpcCondLift,
    ← sum_dotProduct_of_blockDiag (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev)
      hQcd0 hccd0,
    ← sum_dotProduct_of_blockDiag (mpcSparseQ C Qy Qdu qEps2) (mpcSparseC C Qy qEps1 r)
      hQsp0 hcsp0]
  exact Finset.sum_congr rfl fun i _ ↦
    mpcCond_player_directional_eq_mpcSparse C Qy Qdu qEps1 qEps2 r A B x0 uPrev hQy hQdu w
      (w' - w) i

/-- **Unconditional monotonicity of condensed GT-MPC under decoupled inputs**: when
`IsMPCDecoupledInput B`, `(Qy i).PosSemidef`, `(Qdu i).PosSemidef`, and `0 ≤ qEps2`, the
condensed pseudogradient is automatically monotone (`IsMonotonePseudograd`). -/
theorem isMonotonePseudograd_mpcCond_of_decoupled {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps1 qEps2 : ℝ} {r : ∀ _ : ι, σy → ℝ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    {x0 : ∀ _ : ι, σx → ℝ} {uPrev : (Σ j, νu j) → ℝ}
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).PosSemidef)
    (hQdu : ∀ i, (Qdu i).PosSemidef) (hq2 : 0 ≤ qEps2) :
    IsMonotonePseudograd
      (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
      (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) := by
  have hQys : ∀ i, (Qy i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQy i).isHermitian.eq
  have hQdus : ∀ i, (Qdu i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQdu i).isHermitian.eq
  have hsp_mon := (isMonotonePseudograd_mpcSparse (T := T) (C := C) (qEps1 := qEps1) (r := r)
    hQy hQdu hq2).1
  rw [isMonotonePseudograd_iff_isMonotoneOperatorOn, isMonotoneOperatorOn_iff] at hsp_mon ⊢
  intro w₁ _ w₀ _
  have hdiff_cd : inner ℝ (pseudogradient (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
        (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) w₁ -
      pseudogradient (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
        (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) w₀) (w₁ - w₀) =
      inner ℝ (pseudogradient (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
          (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) w₁) (w₁ - w₀) -
        inner ℝ (pseudogradient (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
          (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) w₀) (w₁ - w₀) :=
    inner_sub_left _ _ _
  have hdiff_sp : inner ℝ
      (pseudogradient (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
          (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) (mpcCondLift A B x0 uPrev w₁) -
        pseudogradient (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
          (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) (mpcCondLift A B x0 uPrev w₀))
      (mpcCondLift A B x0 uPrev w₁ - mpcCondLift A B x0 uPrev w₀) =
      inner ℝ (pseudogradient (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
            (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) (mpcCondLift A B x0 uPrev w₁))
          (mpcCondLift A B x0 uPrev w₁ - mpcCondLift A B x0 uPrev w₀) -
        inner ℝ (pseudogradient (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
            (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) (mpcCondLift A B x0 uPrev w₀))
          (mpcCondLift A B x0 uPrev w₁ - mpcCondLift A B x0 uPrev w₀) :=
    inner_sub_left _ _ _
  have hw1 : inner ℝ (pseudogradient (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
        (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) w₁) (w₁ - w₀) =
      inner ℝ (pseudogradient (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
          (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r)) (mpcCondLift A B x0 uPrev w₁))
        (mpcCondLift A B x0 uPrev w₁ - mpcCondLift A B x0 uPrev w₀) := by
    rw [show w₁ - w₀ = -(w₀ - w₁) by abel, inner_neg_right,
      inner_pseudogradient_mpcCond_eq_mpcSparse_lift_of_decoupled C Qy Qdu qEps1 qEps2 r A B x0
        uPrev hB hQys hQdus w₁ w₀,
      show mpcCondLift A B x0 uPrev w₀ - mpcCondLift A B x0 uPrev w₁ =
        -(mpcCondLift A B x0 uPrev w₁ - mpcCondLift A B x0 uPrev w₀) by abel,
      inner_neg_right, neg_neg]
  have hw0 := inner_pseudogradient_mpcCond_eq_mpcSparse_lift_of_decoupled C Qy Qdu qEps1 qEps2 r A B
    x0 uPrev hB hQys hQdus w₀ w₁
  rw [hdiff_cd, hw1, hw0, ← hdiff_sp]
  exact hsp_mon (mpcCondLift A B x0 uPrev w₁) (Set.mem_univ _)
    (mpcCondLift A B x0 uPrev w₀) (Set.mem_univ _)

end DecoupledCondensing

/-! ### 2. Exact `IsGNE`, `IsAppGNE`, and `IsVGNE` Equivalence Under Decoupled Inputs -/

section EquilibriumEquivalence

/-- Under `IsMPCDecoupledInput B`, a unilateral condensed deviation `updatePlayer w i wi'` lifts
to a unilateral sparse deviation of `mpcCondLift A B x0 uPrev w` for player `i` only. -/
theorem mpcCondLift_updatePlayer_of_decoupled {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (hB : IsMPCDecoupledInput B) (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j))
    (i : ι) (wi' : EuclideanSpace ℝ (MPCCondVar νu T i)) :
    mpcCondLift A B x0 uPrev (updatePlayer w i wi') =
      updatePlayer (mpcCondLift A B x0 uPrev w) i
        (playerSlice (mpcCondLift A B x0 uPrev (updatePlayer w i wi')) i) := by
  ext ⟨j, v⟩
  by_cases hj : j = i
  · subst hj; rw [ofLp_updatePlayer_same, ofLp_playerSlice]
  · rw [ofLp_updatePlayer_of_ne _ _ (p := ⟨j, v⟩) hj]
    rcases v with ⟨k, s⟩ | ⟨k, s⟩ | ⟨⟨⟩⟩
    · simp only [ofLp_mpcCondLift_inl, mpcCondPlayerDu_apply]
      exact ofLp_updatePlayer_of_ne w wi' (p := ⟨j, Sum.inl (k, s)⟩) hj
    · simp only [ofLp_mpcCondLift_inr_inl, Pi.add_apply]
      congr 1; simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      by_cases hcol : col.1 = j
      · have hci : col.1 ≠ i := hcol ▸ hj
        rw [ofLp_updatePlayer_of_ne w wi' hci]
      · rw [mpcCondStateMat_eq_zero_of_ne hB k s hcol, zero_mul, zero_mul]
    · simp only [ofLp_mpcCondLift_inr_inr, mpcCondSlack_apply]
      exact ofLp_updatePlayer_of_ne w wi' (p := ⟨j, Sum.inr ()⟩) hj

private lemma mpcCondProj_updatePlayer_sparse {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) (i : ι)
    (zi' : EuclideanSpace ℝ (MPCSparseVar νu σx T i)) :
    mpcCondProj (updatePlayer z i zi') =
      updatePlayer (mpcCondProj z) i (playerSlice (mpcCondProj (updatePlayer z i zi')) i) := by
  ext ⟨j, v⟩
  by_cases hj : j = i
  · subst hj; rw [ofLp_updatePlayer_same, ofLp_playerSlice]
  · rw [ofLp_updatePlayer_of_ne _ _ (p := ⟨j, v⟩) hj]
    rcases v with ⟨k, s⟩ | ⟨⟨⟩⟩
    · rw [ofLp_mpcCondProj_inl, ofLp_mpcCondProj_inl, mpcSparsePlayerDu_apply,
        mpcSparsePlayerDu_apply]
      exact ofLp_updatePlayer_of_ne z zi' (p := ⟨j, Sum.inl (k, s)⟩) hj
    · rw [ofLp_mpcCondProj_inr, ofLp_mpcCondProj_inr, mpcSparseSlack_apply, mpcSparseSlack_apply]
      exact ofLp_updatePlayer_of_ne z zi' (p := ⟨j, Sum.inr (Sum.inr ())⟩) hj

/-- **Exact `IsAppGNE` equivalence under `IsMPCDecoupledInput B`**: `w` is an `ε`-appGNE of the
condensed GT-MPC game if and only if `mpcCondLift A B x0 uPrev w` is an `ε`-appGNE of the
sparse GT-MPC game. -/
theorem isAppGNE_mpcCond_iff_isAppGNE_mpcSparse_lift_of_decoupled {ι σx σy : Type*} [Fintype ι]
    [Fintype σx] [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).IsSymm) (ε : ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    IsAppGNE (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev)
        (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
        mpcCondE Fin.elim0 ε w ↔
      IsAppGNE (mpcSparseQ (T := T) C Qy Qdu qEps2) (mpcSparseC (T := T) C Qy qEps1 r)
        (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) ε (mpcCondLift A B x0 uPrev w) := by
  rw [isAppGNE_iff, isAppGNE_iff, mem_mpcSparseConstraintSet_mpcCondLift_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcd i zi' hz' ↦ ?_, fun hsp i wi' hw' ↦ ?_⟩
  · have hdyn : ∀ j : ι, IsMPCDynConsistent (A j) (B j) (x0 j)
        (mpcInputAt uPrev (mpcSparseDu (updatePlayer (mpcCondLift A B x0 uPrev w) i zi')))
        (mpcSparseState (updatePlayer (mpcCondLift A B x0 uPrev w) i zi') j) :=
      ((mem_mpcSparseConstraintSet_iff A B C x0 yMin yMax uMin uMax duMin duMax uPrev _).mp hz').1
    have hlift_z' : updatePlayer (mpcCondLift A B x0 uPrev w) i zi' =
        mpcCondLift A B x0 uPrev (mpcCondProj (updatePlayer (mpcCondLift A B x0 uPrev w) i zi')) :=
      eq_mpcCondLift_of_isMPCDynConsistent hdyn
    have hproj : mpcCondProj (updatePlayer (mpcCondLift A B x0 uPrev w) i zi') =
        updatePlayer w i (playerSlice (mpcCondProj
          (updatePlayer (mpcCondLift A B x0 uPrev w) i zi')) i) := by
      rw [mpcCondProj_updatePlayer_sparse, mpcCondProj_mpcCondLift, playerSlice_updatePlayer_same]
    have hw_dev_mem : updatePlayer w i (playerSlice (mpcCondProj
          (updatePlayer (mpcCondLift A B x0 uPrev w) i zi')) i) ∈
        sharedConstraintSet (mpcCondA C A B)
          (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0 := by
      rw [← hproj, ← mem_mpcSparseConstraintSet_mpcCondLift_iff, ← hlift_z']; exact hz'
    have hcost := hcd i _ hw_dev_mem
    rw [← hproj] at hcost
    have h1 := lqPlayerCost_mpcCond_eq_mpcSparse_lift C Qy Qdu qEps1 qEps2 r A B x0 uPrev
      (hQy i) w
    have h2 := lqPlayerCost_mpcCond_eq_mpcSparse_lift C Qy Qdu qEps1 qEps2 r A B x0 uPrev
      (hQy i) (mpcCondProj (updatePlayer (mpcCondLift A B x0 uPrev w) i zi'))
    rw [← hlift_z'] at h2
    linarith
  · have hz_mem : mpcCondLift A B x0 uPrev (updatePlayer w i wi') ∈
        sharedConstraintSet (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
          (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) :=
      (mem_mpcSparseConstraintSet_mpcCondLift_iff A B C x0 yMin yMax uMin uMax duMin duMax uPrev
        _).mpr hw'
    rw [mpcCondLift_updatePlayer_of_decoupled x0 uPrev hB] at hz_mem
    have hcost := hsp i _ hz_mem
    rw [← mpcCondLift_updatePlayer_of_decoupled x0 uPrev hB] at hcost
    have h1 := lqPlayerCost_mpcCond_eq_mpcSparse_lift C Qy Qdu qEps1 qEps2 r A B x0 uPrev
      (hQy i) w
    have h2 := lqPlayerCost_mpcCond_eq_mpcSparse_lift C Qy Qdu qEps1 qEps2 r A B x0 uPrev
      (hQy i) (updatePlayer w i wi')
    linarith

/-- **Exact `IsGNE` equivalence under `IsMPCDecoupledInput B`**: `w` is a GNE of the condensed
GT-MPC game if and only if `mpcCondLift A B x0 uPrev w` is a GNE of the sparse GT-MPC game. -/
theorem isGNE_mpcCond_iff_isGNE_mpcSparse_lift_of_decoupled {ι σx σy : Type*} [Fintype ι]
    [Fintype σx] [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).IsSymm)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    IsGNE (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev)
        (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
        mpcCondE Fin.elim0 w ↔
      IsGNE (mpcSparseQ (T := T) C Qy Qdu qEps2) (mpcSparseC (T := T) C Qy qEps1 r)
        (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) (mpcCondLift A B x0 uPrev w) := by
  rw [← isAppGNE_zero_iff_isGNE, ← isAppGNE_zero_iff_isGNE]
  exact isAppGNE_mpcCond_iff_isAppGNE_mpcSparse_lift_of_decoupled A B C Qy Qdu qEps1 qEps2 r x0
    yMin yMax uMin uMax duMin duMax uPrev hB hQy 0 w

/-- **Exact `IsVGNE` equivalence under `IsMPCDecoupledInput B`**: when `IsMPCDecoupledInput B`,
`(Qy i).IsSymm`, and `(Qdu i).IsSymm`, `w` is a variational GNE of the condensed GT-MPC game if
and only if `mpcCondLift A B x0 uPrev w` is a variational GNE of the sparse GT-MPC game. -/
theorem isVGNE_mpcCond_iff_isVGNE_mpcSparse_lift_of_decoupled {ι σx σy : Type*} [Fintype ι]
    [Fintype σx] [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).IsSymm) (hQdu : ∀ i, (Qdu i).IsSymm)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    IsVGNE (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
        (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev))
        (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
        mpcCondE Fin.elim0 w ↔
      IsVGNE (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
        (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r))
        (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) (mpcCondLift A B x0 uPrev w) := by
  rw [isVGNE_iff, isVGNE_iff, mem_mpcSparseConstraintSet_mpcCondLift_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcd z' hz' ↦ ?_, fun hsp w' hw' ↦ ?_⟩
  · have hdyn : ∀ i : ι, IsMPCDynConsistent (A i) (B i) (x0 i)
        (mpcInputAt uPrev (mpcSparseDu z')) (mpcSparseState z' i) :=
      ((mem_mpcSparseConstraintSet_iff A B C x0 yMin yMax uMin uMax duMin duMax uPrev z').mp hz').1
    have hlift_z' : z' = mpcCondLift A B x0 uPrev (mpcCondProj z') :=
      eq_mpcCondLift_of_isMPCDynConsistent hdyn
    have hproj_mem : mpcCondProj z' ∈ sharedConstraintSet (mpcCondA C A B)
        (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0 := by
      rw [← mem_mpcSparseConstraintSet_mpcCondLift_iff, ← hlift_z']; exact hz'
    have hvi := hcd (mpcCondProj z') hproj_mem
    rw [inner_pseudogradient_mpcCond_eq_mpcSparse_lift_of_decoupled C Qy Qdu qEps1 qEps2 r A B x0
      uPrev hB hQy hQdu w (mpcCondProj z'), ← hlift_z'] at hvi
    exact hvi
  · have hvi := hsp (mpcCondLift A B x0 uPrev w')
      ((mem_mpcSparseConstraintSet_mpcCondLift_iff A B C x0 yMin yMax uMin uMax duMin duMax uPrev
        w').mpr hw')
    rwa [← inner_pseudogradient_mpcCond_eq_mpcSparse_lift_of_decoupled C Qy Qdu qEps1 qEps2 r A B
      x0 uPrev hB hQy hQdu w w'] at hvi

/-- **Unconditional decoupled-input condensed GT-MPC QP reformulation**: under
`IsMPCDecoupledInput B`, `(Qy i).PosSemidef`, `(Qdu i).PosSemidef`, and `0 ≤ qEps2`, all
condensed QP reformulation, $\varepsilon$-appGNE, and sparse-equilibrium equivalences hold with no
assumed monotonicity hypothesis on `mpcCondQ`. -/
theorem mpcCond_qp_reformulation_of_decoupled {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps1 qEps2 : ℝ} (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hB : IsMPCDecoupledInput B) (hQy : ∀ i, (Qy i).PosSemidef)
    (hQdu : ∀ i, (Qdu i).PosSemidef) (hq2 : 0 ≤ qEps2) :
    let Q := mpcCondQ (T := T) C Qy Qdu qEps2 A B
    let c := mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev
    let Amat := mpcCondA C A B
    let bvec := mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev
    let F := pseudogradMat Q
    let f := pseudogradVec c
    (∀ i, (Q i).IsSymm) ∧ F.IsSymm ∧ IsMonotonePseudograd F f ∧
    ((primalDualQPFeasibleSet F f Amat bvec mpcCondE Fin.elim0).Nonempty →
      sInf (primalDualQPPackedObj F f bvec Fin.elim0 ''
        primalDualQPFeasibleSet F f Amat bvec mpcCondE Fin.elim0) = 0 ∧
      ∃ wStar lamStar nuStar,
        IsJointKKT F f Amat bvec mpcCondE Fin.elim0 wStar lamStar nuStar ∧
        IsVGNE F f Amat bvec mpcCondE Fin.elim0 wStar ∧
        IsGNE Q c Amat bvec mpcCondE Fin.elim0 wStar ∧
        IsVGNE (pseudogradMat (mpcSparseQ (T := T) C Qy Qdu qEps2))
          (pseudogradVec (mpcSparseC (T := T) C Qy qEps1 r))
          (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
          (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) (mpcCondLift A B x0 uPrev wStar) ∧
        IsGNE (mpcSparseQ (T := T) C Qy Qdu qEps2) (mpcSparseC (T := T) C Qy qEps1 r)
          (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
          (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) (mpcCondLift A B x0 uPrev wStar) ∧
        primalDualQPObj F f bvec Fin.elim0 wStar lamStar nuStar = 0) ∧
    (∀ tw tlam tnu ε,
      IsPrimalDualQPFeasible F f Amat bvec mpcCondE Fin.elim0 tw tlam tnu →
      primalDualQPObj F f bvec Fin.elim0 tw tlam tnu ≤ ε →
      IsAppGNE Q c Amat bvec mpcCondE Fin.elim0 ε tw ∧
      IsAppGNE (mpcSparseQ (T := T) C Qy Qdu qEps2) (mpcSparseC (T := T) C Qy qEps1 r)
        (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) ε (mpcCondLift A B x0 uPrev tw)) := by
  have hQys : ∀ i, (Qy i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQy i).isHermitian.eq
  have hQdus : ∀ i, (Qdu i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQdu i).isHermitian.eq
  have hmon : IsMonotonePseudograd
      (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
      (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) :=
    isMonotonePseudograd_mpcCond_of_decoupled (T := T) (C := C) (qEps1 := qEps1) (r := r)
      (A := A) (x0 := x0) (uPrev := uPrev) hB hQy hQdu hq2
  have hFs : (Matrix.symPart (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))).PosSemidef :=
    (isMonotonePseudograd_iff_posSemidef_symPart _ _).mp hmon
  have href := mpcCond_qp_reformulation (qEps1 := qEps1) r x0 yMin yMax uMin uMax duMin duMax uPrev
    hQys hQdus hFs
  refine ⟨href.1, isSymm_pseudogradMat_mpcCondQ_of_decoupled hB hQys hQdus, hmon,
    fun hne ↦ ?_, fun tw tlam tnu ε hfeas hle ↦ ?_⟩
  · obtain ⟨hsInf, wStar, lamStar, nuStar, hkkt, hvgne, hgne, hzero⟩ := href.2.2.1 hne
    have hvgne_sp := (isVGNE_mpcCond_iff_isVGNE_mpcSparse_lift_of_decoupled A B C Qy Qdu qEps1 qEps2
      r x0 yMin yMax uMin uMax duMin duMax uPrev hB hQys hQdus wStar).mp hvgne
    have hgne_sp := (isGNE_mpcCond_iff_isGNE_mpcSparse_lift_of_decoupled A B C Qy Qdu qEps1 qEps2
      r x0 yMin yMax uMin uMax duMin duMax uPrev hB hQys wStar).mp hgne
    exact ⟨hsInf, wStar, lamStar, nuStar, hkkt, hvgne, hgne, hvgne_sp, hgne_sp, hzero⟩
  · have happ := href.2.2.2 tw tlam tnu ε hfeas hle
    exact ⟨happ, (isAppGNE_mpcCond_iff_isAppGNE_mpcSparse_lift_of_decoupled A B C Qy Qdu qEps1 qEps2
      r x0 yMin yMax uMin uMax duMin duMax uPrev hB hQys ε tw).mp happ⟩

end EquilibriumEquivalence

/-! ### 3. Coupled-Input Counterexamples to Condensed Monotonicity and Equilibrium Equivalence -/

section CoupledCounterexamples

private def ceP0 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨0, Sum.inl (0, 0)⟩
private def ceE0 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨0, Sum.inr ()⟩
private def ceP1 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨1, Sum.inl (0, 0)⟩
private def ceE1 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨1, Sum.inr ()⟩

private lemma ceCond_sum (g : (Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i) → ℝ) :
    (∑ col : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i, g col) =
      g ceP0 + g ceE0 + g ceP1 + g ceE1 := by
  simp only [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Fin.sum_univ_two]
  change g ⟨0, Sum.inl (0, 0)⟩ + g ⟨0, Sum.inr ()⟩ +
      (g ⟨1, Sum.inl (0, 0)⟩ + g ⟨1, Sum.inr ()⟩) =
    g ceP0 + g ceE0 + g ceP1 + g ceE1
  rw [ceP0, ceE0, ceP1, ceE1]; ring

private def cesP0 : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i :=
  ⟨0, Sum.inl (0, 0)⟩
private def cesX0 : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i :=
  ⟨0, Sum.inr (Sum.inl (0, 0))⟩
private def cesE0 : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i :=
  ⟨0, Sum.inr (Sum.inr ())⟩
private def cesP1 : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i :=
  ⟨1, Sum.inl (0, 0)⟩
private def cesX1 : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i :=
  ⟨1, Sum.inr (Sum.inl (0, 0))⟩
private def cesE1 : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i :=
  ⟨1, Sum.inr (Sum.inr ())⟩

private lemma ceSparse_sum
    (g : (Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i) → ℝ) :
    (∑ col : Σ i : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 i, g col) =
      g cesP0 + g cesX0 + g cesE0 + g cesP1 + g cesX1 + g cesE1 := by
  simp only [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Fin.sum_univ_two]
  change g ⟨0, Sum.inl (0, 0)⟩ +
        (g ⟨0, Sum.inr (Sum.inl (0, 0))⟩ + g ⟨0, Sum.inr (Sum.inr ())⟩) +
      (g ⟨1, Sum.inl (0, 0)⟩ +
        (g ⟨1, Sum.inr (Sum.inl (0, 0))⟩ + g ⟨1, Sum.inr (Sum.inr ())⟩)) =
    g cesP0 + g cesX0 + g cesE0 + g cesP1 + g cesX1 + g cesE1
  rw [cesP0, cesX0, cesE0, cesP1, cesX1, cesE1]; ring

private lemma ceStateMat_apply {b₀ b₁ : ℝ}
    (B : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
    (hB0 : B 0 ⟨0, 0⟩ = b₀) (hB1 : B 0 ⟨1, 0⟩ = b₁)
    (col : Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j) :
    mpcCondStateMat (0 : Matrix (Fin 1) (Fin 1) ℝ) B (0 : Fin 1) 0 col =
      match col with
      | ⟨j, Sum.inl _⟩ => if j = 0 then b₀ else b₁
      | ⟨_, Sum.inr ()⟩ => 0 := by
  classical
  have hrow : mpcCondStateMat (0 : Matrix (Fin 1) (Fin 1) ℝ) B (0 : Fin 1) 0 col =
      (B *ᵥ fun p ↦ (Pi.single col (1 : ℝ) :
        (Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j) → ℝ)
        ⟨p.1, Sum.inl (0, p.2)⟩) 0 := by
    rw [mpcCondStateMat_apply, mpcStateRollout_succ, Fin.castSucc_zero, mpcStateRollout_zero,
      mpcInputAt_zero, zero_add, zero_mulVec, zero_add]
  rw [hrow, mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_one]
  rcases col with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
  · fin_cases j <;> fin_cases k <;> fin_cases s <;> simp [hB0, hB1]
  · simp

private lemma ce_rollout1 (Bi : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
    (u : Fin 1 → (Σ _ : Fin 2, Fin 1) → ℝ) :
    mpcStateRollout (0 : Matrix (Fin 1) (Fin 1) ℝ) Bi (fun _ ↦ 0) u 1 = Bi *ᵥ u 0 := by
  rw [← Fin.succ_zero_eq_one, mpcStateRollout_succ, Fin.castSucc_zero, mpcStateRollout_zero,
    zero_mulVec, zero_add]

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_one]
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun r ↦ by fin_cases r; exact h)
  exact mul_self_pos.mpr hv0

/-- **Counterexample to condensed monotonicity under coupled input matrices (`main.tex:665-666`)**:
on a genuine 2-player `T = 1` GT-MPC instance with strictly positive definite cost weights
`Qy _ = 1`, `Qdu _ = 1`, `qEps1 = qEps2 = 1`, `A _ = 0`, `C _ = 1`, `B 0 = [1, 10]`, and
`B 1 = [0, 1]`, the sparse game is monotone (`IsMonotonePseudograd`), yet the condensed
symmetric part `Matrix.symPart F_cond` fails positive semidefiniteness
(`vᵀ (symPart F_cond) v = -12` on `(1, -1, 0, 0)`) and the condensed pseudogradient fails
`IsMonotonePseudograd`. -/
theorem exists_coupled_B_mpcCond_nonMonotone :
    ∃ (A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (B : ∀ _ : Fin 2, Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (C : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (Qy : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (Qdu : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (qEps1 qEps2 : ℝ) (r : ∀ _ : Fin 2, Fin 1 → ℝ) (x0 : ∀ _ : Fin 2, Fin 1 → ℝ)
      (uPrev : (Σ _ : Fin 2, Fin 1) → ℝ)
      (v : (Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i) → ℝ),
      let Fsp := pseudogradMat (mpcSparseQ (T := 1) C Qy Qdu qEps2)
      let fsp := pseudogradVec (mpcSparseC (T := 1) C Qy qEps1 r)
      let Fcd := pseudogradMat (mpcCondQ (T := 1) C Qy Qdu qEps2 A B)
      let fcd := pseudogradVec (mpcCondC (T := 1) C Qy qEps1 r A B x0 uPrev)
      (∀ i, (Qy i).PosDef) ∧ (∀ i, (Qdu i).PosDef) ∧ 0 < qEps2 ∧
      IsMonotonePseudograd Fsp fsp ∧
      v ⬝ᵥ (Matrix.symPart Fcd *ᵥ v) = -12 ∧
      ¬ (Matrix.symPart Fcd).PosSemidef ∧ ¬ IsMonotonePseudograd Fcd fcd := by
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let B : Fin 2 → Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ
    | 0 => Matrix.of fun _ p ↦ if p.1 = 0 then (1 : ℝ) else 10
    | 1 => Matrix.of fun _ p ↦ if p.1 = 0 then (0 : ℝ) else 1
  let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Qy : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Qdu : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let r : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let x0 : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let uPrev : (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 0
  let v : (Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i) → ℝ
    | ⟨j, Sum.inl _⟩ => if j = 0 then 1 else -1
    | ⟨_, Sum.inr ()⟩ => 0
  have hS0 : ∀ col, mpcCondStateMat (A 0) (B 0) (0 : Fin 1) 0 col =
      match col with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 1 else 10
      | ⟨_, Sum.inr ()⟩ => 0 :=
    ceStateMat_apply (B 0) (by simp [B]) (by simp [B])
  have hS1 : ∀ col, mpcCondStateMat (A 1) (B 1) (0 : Fin 1) 0 col =
      match col with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 0 else 1
      | ⟨_, Sum.inr ()⟩ => 0 :=
    ceStateMat_apply (B 1) (by simp [B]) (by simp [B])
  have hF0 : ∀ q, pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) ceP0 q =
      match q with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 4 else 20
      | ⟨_, Sum.inr ()⟩ => 0 := fun q ↦ by
    classical
    rcases q with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
    · fin_cases j <;> fin_cases k <;> fin_cases s <;>
        (simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu];
         simp [Matrix.mul_apply, ceP0, hS0]; norm_num)
    · fin_cases j <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu, Matrix.mul_apply, ceP0, hS0]
  have hF1 : ∀ q, pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) ceP1 q =
      match q with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 0 else 4
      | ⟨_, Sum.inr ()⟩ => 0 := fun q ↦ by
    classical
    rcases q with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
    · fin_cases j
      · fin_cases k; fin_cases s
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu]
        simp [Matrix.mul_apply, ceP1, hS1]
      · fin_cases k; fin_cases s
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu]
        simp [Matrix.mul_apply, ceP1, hS1]
        norm_num
    · fin_cases j <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu, Matrix.mul_apply, ceP1, hS1]
  have hquad : v ⬝ᵥ (Matrix.symPart (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B)) *ᵥ v) =
      -12 := by
    rw [dotProduct_symPart_mulVec]
    simp only [dotProduct, mulVec, ceCond_sum]
    rw [hF0 ceP0, hF0 ceE0, hF0 ceP1, hF0 ceE1, hF1 ceP0, hF1 ceE0, hF1 ceP1, hF1 ceE1]
    simp [ceP0, ceE0, ceP1, ceE1, v]; norm_num
  have hnot_psd :
      ¬ (Matrix.symPart (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))).PosSemidef :=
    fun hpsd ↦ by
      have hnn : 0 ≤ v ⬝ᵥ
          (Matrix.symPart (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B)) *ᵥ v) := by
        simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
      linarith [hquad]
  have hnot_mon : ¬ IsMonotonePseudograd (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))
      (pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev)) := by
    rw [isMonotonePseudograd_iff_posSemidef_symPart]; exact hnot_psd
  have hsp_mon := (isMonotonePseudograd_mpcSparse (T := 1) (C := C) (qEps1 := 1) (r := r)
    (fun _ ↦ posDef_one_fin1.posSemidef) (fun _ ↦ posDef_one_fin1.posSemidef) zero_le_one).1
  exact ⟨A, B, C, Qy, Qdu, 1, 1, r, x0, uPrev, v, fun _ ↦ posDef_one_fin1,
    fun _ ↦ posDef_one_fin1, zero_lt_one, hsp_mon, hquad, hnot_psd, hnot_mon⟩

/-- **Counterexample to sparse-vs-condensed equilibrium equivalence under coupled `B` even when the
condensed game is strongly monotone (`main.tex:665-666`)**: on a genuine 2-player `T = 1` GT-MPC
instance with `Qy _ = 1`, `Qdu _ = 1`, `qEps1 = qEps2 = 1`, `A _ = 0`, `C _ = 1`, `B 0 = [1, 1]`,
`B 1 = [0, 1]`, `r 0 = 1`, `r 1 = 0`, and nonbinding bounds `[-100, 100]`:
1. `(Matrix.symPart F_cond).PosDef` (so condensed monotonicity holds strongly);
2. the condensed game has unique v-GNE (and GNE) `w_cd` with `(Δu₀, Δu₁) = (1/2, 0)`, whose lift
   `mpcCondLift A B x0 uPrev w_cd` is **not** a sparse v-GNE; and
3. the sparse game admits a sparse v-GNE (and GNE) `z_sp` with `(Δu₀, Δu₁) = (2/5, 1/5)`, whose
   condensed projection `mpcCondProj z_sp` is **neither** a condensed GNE **nor** a condensed v-GNE.
-/
theorem exists_coupled_B_mpcCond_equilibrium_mismatch :
    ∃ (A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (B : ∀ _ : Fin 2, Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (C : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (Qy : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (Qdu : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (qEps1 qEps2 : ℝ) (r : ∀ _ : Fin 2, Fin 1 → ℝ) (x0 : ∀ _ : Fin 2, Fin 1 → ℝ)
      (yMin yMax : ∀ _ : Fin 2, Fin 1 → ℝ) (uMin uMax duMin duMax : ∀ _ : Fin 2, Fin 1 → ℝ)
      (uPrev : (Σ _ : Fin 2, Fin 1) → ℝ)
      (w_cd : EuclideanSpace ℝ (Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j))
      (z_sp : EuclideanSpace ℝ (Σ j : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 j)),
      let Qsp := mpcSparseQ (T := 1) C Qy Qdu qEps2
      let csp := mpcSparseC (T := 1) C Qy qEps1 r
      let Fsp := pseudogradMat Qsp
      let fsp := pseudogradVec csp
      let Qcd := mpcCondQ (T := 1) C Qy Qdu qEps2 A B
      let ccd := mpcCondC (T := 1) C Qy qEps1 r A B x0 uPrev
      let Fcd := pseudogradMat Qcd
      let fcd := pseudogradVec ccd
      let bcd := mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev
      let bsp := mpcSparseB yMin yMax uMin uMax duMin duMax uPrev
      (∀ i, (Qy i).PosDef) ∧ (∀ i, (Qdu i).PosDef) ∧ 0 < qEps2 ∧
      (Matrix.symPart Fcd).PosDef ∧ IsMonotonePseudograd Fcd fcd ∧
      (∃! wStar, IsVGNE Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0 wStar) ∧
      IsVGNE Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0 w_cd ∧
      IsGNE Qcd ccd (mpcCondA C A B) bcd mpcCondE Fin.elim0 w_cd ∧
      ¬ IsVGNE Fsp fsp (mpcSparseA C) bsp (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev)
          (mpcCondLift A B x0 uPrev w_cd) ∧
      IsVGNE Fsp fsp (mpcSparseA C) bsp (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) z_sp ∧
      IsGNE Qsp csp (mpcSparseA C) bsp (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) z_sp ∧
      ¬ IsGNE Qcd ccd (mpcCondA C A B) bcd mpcCondE Fin.elim0 (mpcCondProj z_sp) ∧
      ¬ IsVGNE Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0 (mpcCondProj z_sp) := by
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let B : Fin 2 → Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ
    | 0 => Matrix.of fun _ _ ↦ 1
    | 1 => Matrix.of fun _ p ↦ if p.1 = 0 then (0 : ℝ) else 1
  let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Qy : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Qdu : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let r : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let x0 : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let yMin : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ -100
  let yMax : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 100
  let uMin : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ -100
  let uMax : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 100
  let duMin : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ -100
  let duMax : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 100
  let uPrev : (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 0
  have hS0 : ∀ col, mpcCondStateMat (A 0) (B 0) (0 : Fin 1) 0 col =
      match col with | ⟨_, Sum.inl _⟩ => 1 | ⟨_, Sum.inr ()⟩ => 0 := fun col ↦ by
    have h := ceStateMat_apply (b₀ := 1) (b₁ := 1) (B 0) (by simp [B]) (by simp [B]) col
    rcases col with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩ <;> simp_all [A]
  have hS1 : ∀ col, mpcCondStateMat (A 1) (B 1) (0 : Fin 1) 0 col =
      match col with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 0 else 1
      | ⟨_, Sum.inr ()⟩ => 0 :=
    ceStateMat_apply (B 1) (by simp [B]) (by simp [B])
  have hF0 : ∀ q, pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) ceP0 q =
      match q with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 4 else 2
      | ⟨_, Sum.inr ()⟩ => 0 := fun q ↦ by
    classical
    rcases q with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
    · fin_cases j
      · fin_cases k; fin_cases s
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu]
        simp [Matrix.mul_apply, ceP0, hS0]
        norm_num
      · fin_cases k; fin_cases s
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu]
        simp [Matrix.mul_apply, ceP0, hS0]
    · fin_cases j <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu, Matrix.mul_apply, ceP0, hS0]
  have hF1 : ∀ q, pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) ceP1 q =
      match q with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 0 else 4
      | ⟨_, Sum.inr ()⟩ => 0 := fun q ↦ by
    classical
    rcases q with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
    · fin_cases j
      · fin_cases k; fin_cases s
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu]
        simp [Matrix.mul_apply, ceP1, hS1]
      · fin_cases k; fin_cases s
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu]
        simp [Matrix.mul_apply, ceP1, hS1]
        norm_num
    · fin_cases j <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Qdu, Matrix.mul_apply, ceP1, hS1]
  have hFe0 : ∀ q, pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) ceE0 q =
      match q with | ⟨j, Sum.inr ()⟩ => if j = 0 then 2 else 0 | _ => 0 := fun q ↦ by
    classical
    rcases q with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
    · fin_cases j <;> fin_cases k <;> fin_cases s <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Matrix.mul_apply, ceE0, hS0]
    · fin_cases j <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Matrix.mul_apply, ceE0, hS0]
  have hFe1 : ∀ q, pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) ceE1 q =
      match q with | ⟨j, Sum.inr ()⟩ => if j = 0 then 0 else 2 | _ => 0 := fun q ↦ by
    classical
    rcases q with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
    · fin_cases j <;> fin_cases k <;> fin_cases s <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Matrix.mul_apply, ceE1, hS1]
    · fin_cases j <;>
        simp [pseudogradMat_apply, mpcCondQ_def, C, Qy, Matrix.mul_apply, ceE1, hS1]
  have hFs_pd :
      (Matrix.symPart (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_symPart _, fun v hv ↦ ?_⟩
    simp only [star_trivial, dotProduct_symPart_mulVec]
    have hsum : v ⬝ᵥ (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B) *ᵥ v) =
        3 * v ceP0 ^ 2 + (v ceP0 + v ceP1) ^ 2 + 3 * v ceP1 ^ 2 +
          2 * v ceE0 ^ 2 + 2 * v ceE1 ^ 2 := by
      simp only [dotProduct, mulVec, ceCond_sum]
      rw [hF0 ceP0, hF0 ceE0, hF0 ceP1, hF0 ceE1, hF1 ceP0, hF1 ceE0, hF1 ceP1, hF1 ceE1,
        hFe0 ceP0, hFe0 ceE0, hFe0 ceP1, hFe0 ceE1, hFe1 ceP0, hFe1 ceE0, hFe1 ceP1, hFe1 ceE1]
      simp only [ceP0, ceE0, ceP1, ceE1]
      norm_num; ring
    have hne : v ceP0 ≠ 0 ∨ v ceP1 ≠ 0 ∨ v ceE0 ≠ 0 ∨ v ceE1 ≠ 0 := by
      by_contra h; push Not at h; rcases h with ⟨hp0, hp1, he0, he1⟩
      apply hv; ext ⟨i, u⟩
      fin_cases i
      · rcases u with ⟨k, s⟩ | ⟨⟨⟩⟩
        · fin_cases k; fin_cases s; exact hp0
        · exact he0
      · rcases u with ⟨k, s⟩ | ⟨⟨⟩⟩
        · fin_cases k; fin_cases s; exact hp1
        · exact he1
    rw [hsum]
    rcases hne with h | h | h | h
    · have : 0 < 3 * v ceP0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h)
      linarith [sq_nonneg (v ceP0 + v ceP1), sq_nonneg (v ceP1), sq_nonneg (v ceE0),
        sq_nonneg (v ceE1)]
    · have : 0 < 3 * v ceP1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h)
      linarith [sq_nonneg (v ceP0), sq_nonneg (v ceP0 + v ceP1), sq_nonneg (v ceE0),
        sq_nonneg (v ceE1)]
    · have : 0 < 2 * v ceE0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h)
      linarith [sq_nonneg (v ceP0), sq_nonneg (v ceP0 + v ceP1), sq_nonneg (v ceP1),
        sq_nonneg (v ceE1)]
    · have : 0 < 2 * v ceE1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h)
      linarith [sq_nonneg (v ceP0), sq_nonneg (v ceP0 + v ceP1), sq_nonneg (v ceP1),
        sq_nonneg (v ceE0)]
  have hcd_mon : IsMonotonePseudograd (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))
      (pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev)) :=
    (isMonotonePseudograd_iff_posSemidef_symPart _ _).mpr hFs_pd.posSemidef
  have hQcd_symm : ∀ i, (mpcCondQ (T := 1) C Qy Qdu 1 A B i).IsSymm := fun i ↦
    isSymm_mpcCondQ posDef_one_fin1.isHermitian.isSymm posDef_one_fin1.isHermitian.isSymm
  have hQsp_symm : ∀ i, (mpcSparseQ (T := 1) C Qy Qdu 1 i).IsSymm := fun i ↦
    isSymm_mpcSparseQ posDef_one_fin1.isHermitian.isSymm posDef_one_fin1.isHermitian.isSymm
  have hsp_mon := (isMonotonePseudograd_mpcSparse (T := 1) (C := C) (qEps1 := 1) (r := r)
    (fun _ ↦ posDef_one_fin1.posSemidef) (fun _ ↦ posDef_one_fin1.posSemidef) zero_le_one).1
  have hcd_const0 : ∀ (i : Fin 2) (k : Fin 1),
      mpcCondStateConst (A i) (B i) (x0 i) uPrev k = 0 := fun i k ↦ by
    rw [Subsingleton.elim k 0, mpcCondStateConst_def, mpcStateRollout_succ, Fin.castSucc_zero,
      mpcStateRollout_zero]
    have hu0 : (fun _ : (Σ _ : Fin 2, Fin 1) ↦ (0 : ℝ)) = 0 := rfl
    simp [A, uPrev, hu0]
  have hfcd_vals :
      pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev) ceP0 = -2 ∧
      pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev) ceE0 = 1 ∧
      pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev) ceP1 = 0 ∧
      pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev) ceE1 = 1 := by
    classical
    simp [pseudogradVec_apply, mpcCondC_def, mulVec, dotProduct, hS0, hcd_const0,
      ceP0, ceE0, ceP1, ceE1, C, Qy, r]
  let w_cd : EuclideanSpace ℝ (Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j) :=
    WithLp.toLp 2 fun p ↦ match p with | ⟨j, Sum.inl _⟩ => if j = 0 then 1 / 2 else 0 | _ => 0
  have hwcd_mem : w_cd ∈ sharedConstraintSet (mpcCondA C A B)
      (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0 := by
    rw [mem_mpcCondConstraintSet_iff, isMPCOutputFeasible_iff, isMPCLocalFeasible_iff]
    refine ⟨fun i k l ↦ ?_, fun i k s ↦ ?_, fun i k s ↦ ?_, fun i ↦ ?_⟩ <;>
      (fin_cases i; try fin_cases k; try fin_cases l; try fin_cases s) <;>
      simp [ce_rollout1, mulVec, dotProduct, Fintype.sum_sigma,
        mpcInputAt_apply, mpcCondDu_apply, mpcCondSlack_apply, C, A, B, x0,
        uPrev, yMin, yMax, uMin, uMax, duMin, duMax, w_cd] <;>
      norm_num
  have hwcd_vgne : IsVGNE (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))
      (pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev))
      (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
      mpcCondE Fin.elim0 w_cd := by
    rw [isVGNE_iff]
    refine ⟨hwcd_mem, fun y hy ↦ ?_⟩
    rw [mem_mpcCondConstraintSet_iff, isMPCLocalFeasible_iff] at hy
    have he0 : 0 ≤ y.ofLp ⟨0, Sum.inr ()⟩ := by simpa [mpcCondSlack_apply] using hy.2.2.2 0
    have he1 : 0 ≤ y.ofLp ⟨1, Sum.inr ()⟩ := by simpa [mpcCondSlack_apply] using hy.2.2.2 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_pseudogradient, dotProduct_comm]
    simp only [dotProduct, ceCond_sum, Pi.add_apply, mulVec]
    rw [hF0 ceP0, hF0 ceE0, hF0 ceP1, hF0 ceE1, hF1 ceP0, hF1 ceE0, hF1 ceP1, hF1 ceE1,
      hFe0 ceP0, hFe0 ceE0, hFe0 ceP1, hFe0 ceE1, hFe1 ceP0, hFe1 ceE0, hFe1 ceP1, hFe1 ceE1,
      hfcd_vals.1, hfcd_vals.2.1, hfcd_vals.2.2.1, hfcd_vals.2.2.2]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, ceP0, ceE0, ceP1, ceE1, w_cd]
    norm_num
    nlinarith
  have hwcd_uniq : ∃! wStar, IsVGNE (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))
      (pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev))
      (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
      mpcCondE Fin.elim0 wStar :=
    (existsUnique_isVGNE_and_qp_zero_of_posDef hFs_pd
      (pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev)) ⟨w_cd, hwcd_mem⟩).1
  let z_dev : EuclideanSpace ℝ (Σ j : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 j) :=
    WithLp.toLp 2 fun p ↦ match p with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 1 / 2 else 1
      | ⟨j, Sum.inr (Sum.inl _)⟩ => if j = 0 then 3 / 2 else 1
      | ⟨_, Sum.inr (Sum.inr ())⟩ => 0
  have hzdev_mem : z_dev ∈ sharedConstraintSet (mpcSparseA C)
      (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev) (mpcSparseE A B)
      (mpcSparseE_rhs A B x0 uPrev) := by
    rw [mem_mpcSparseConstraintSet_iff, isMPCOutputFeasible_iff, isMPCLocalFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i k l ↦ ?_, fun i k s ↦ ?_, fun i k s ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp [isMPCDynConsistent_iff, funext_iff, mulVec, dotProduct, Fintype.sum_sigma, A, B, x0,
          uPrev, z_dev]
        norm_num
      · simp [isMPCDynConsistent_iff, funext_iff, mulVec, dotProduct, Fintype.sum_sigma, A, B, x0,
          uPrev, z_dev]
    all_goals
      (fin_cases i; try fin_cases k; try fin_cases l; try fin_cases s) <;>
      simp [uPrev, z_dev] <;> norm_num
  have hnot_sp_vgne : ¬ IsVGNE (pseudogradMat (mpcSparseQ (T := 1) C Qy Qdu 1))
      (pseudogradVec (mpcSparseC (T := 1) C Qy 1 r)) (mpcSparseA C)
      (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev) (mpcSparseE A B)
      (mpcSparseE_rhs A B x0 uPrev) (mpcCondLift A B x0 uPrev w_cd) := by
    intro hvg
    have hvi := (isVGNE_iff.mp hvg).2 z_dev hzdev_mem
    have hst0 : (mpcCondLift A B x0 uPrev w_cd).ofLp cesX0 = 1 / 2 := by
      rw [cesX0, ofLp_mpcCondLift_inr_inl, Pi.add_apply, hcd_const0 0 0, Pi.zero_apply, add_zero,
        mulVec, dotProduct, ceCond_sum, hS0 ceP0, hS0 ceE0, hS0 ceP1, hS0 ceE1]
      simp [ceP0, ceE0, ceP1, ceE1, w_cd]
    have hst1 : (mpcCondLift A B x0 uPrev w_cd).ofLp cesX1 = 0 := by
      rw [cesX1, ofLp_mpcCondLift_inr_inl, Pi.add_apply, hcd_const0 1 0, Pi.zero_apply, add_zero,
        mulVec, dotProduct, ceCond_sum, hS1 ceP0, hS1 ceE0, hS1 ceP1, hS1 ceE1]
      simp [ceP0, ceE0, ceP1, ceE1, w_cd]
    have hneg : inner ℝ (pseudogradient (pseudogradMat (mpcSparseQ (T := 1) C Qy Qdu 1))
          (pseudogradVec (mpcSparseC (T := 1) C Qy 1 r)) (mpcCondLift A B x0 uPrev w_cd))
        (z_dev - mpcCondLift A B x0 uPrev w_cd) = -1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_pseudogradient,
        dotProduct_comm]
      simp only [dotProduct, mulVec, ceSparse_sum, Pi.add_apply, Pi.sub_apply, WithLp.ofLp_sub]
      rw [hst0, hst1]
      simp [pseudogradMat_apply, pseudogradVec_apply, mpcSparseQ_def, mpcSparseC_def,
        C, Qy, Qdu, r, w_cd, z_dev, cesP0, cesX0, cesE0, cesP1, cesX1, cesE1]
      norm_num
    linarith
  let z_sp : EuclideanSpace ℝ (Σ j : Fin 2, MPCSparseVar (fun _ : Fin 2 ↦ Fin 1) (Fin 1) 1 j) :=
    WithLp.toLp 2 fun p ↦ match p with
      | ⟨j, Sum.inl _⟩ => if j = 0 then 2 / 5 else 1 / 5
      | ⟨j, Sum.inr (Sum.inl _)⟩ => if j = 0 then 3 / 5 else 1 / 5
      | ⟨_, Sum.inr (Sum.inr ())⟩ => 0
  have hzsp_mem : z_sp ∈ sharedConstraintSet (mpcSparseA C)
      (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev) (mpcSparseE A B)
      (mpcSparseE_rhs A B x0 uPrev) := by
    rw [mem_mpcSparseConstraintSet_iff, isMPCOutputFeasible_iff, isMPCLocalFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i k l ↦ ?_, fun i k s ↦ ?_, fun i k s ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp [isMPCDynConsistent_iff, funext_iff, mulVec, dotProduct, Fintype.sum_sigma, A, B, x0,
          uPrev, z_sp]
        norm_num
      · simp [isMPCDynConsistent_iff, funext_iff, mulVec, dotProduct, Fintype.sum_sigma, A, B, x0,
          uPrev, z_sp]
    all_goals
      (fin_cases i; try fin_cases k; try fin_cases l; try fin_cases s) <;>
      simp [uPrev, z_sp] <;> norm_num
  have hzsp_vgne : IsVGNE (pseudogradMat (mpcSparseQ (T := 1) C Qy Qdu 1))
      (pseudogradVec (mpcSparseC (T := 1) C Qy 1 r)) (mpcSparseA C)
      (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev) (mpcSparseE A B)
      (mpcSparseE_rhs A B x0 uPrev) z_sp := by
    rw [isVGNE_iff]
    refine ⟨hzsp_mem, fun z' hz' ↦ ?_⟩
    rw [mem_mpcSparseConstraintSet_iff, isMPCLocalFeasible_iff] at hz'
    have hd0 := congrFun ((isMPCDynConsistent_iff.mp (hz'.1 0)) 0) 0
    have hd1 := congrFun ((isMPCDynConsistent_iff.mp (hz'.1 1)) 0) 0
    simp [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, mpcInputAt_apply,
      mpcSparseDu_apply, mpcSparseState_apply, A, B, x0, uPrev] at hd0 hd1
    have he0 : 0 ≤ z'.ofLp ⟨0, Sum.inr (Sum.inr ())⟩ :=
      (mpcSparseSlack_apply z' 0) ▸ hz'.2.2.2.2 0
    have he1 : 0 ≤ z'.ofLp ⟨1, Sum.inr (Sum.inr ())⟩ :=
      (mpcSparseSlack_apply z' 1) ▸ hz'.2.2.2.2 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_pseudogradient,
      dotProduct_comm]
    classical
    simp [dotProduct, mulVec, ceSparse_sum, pseudogradMat_apply, pseudogradVec_apply,
      mpcSparseQ_def, mpcSparseC_def, C, Qy, Qdu, r, z_sp,
      cesP0, cesX0, cesE0, cesP1, cesX1, cesE1]
    linarith
  let w_zero : EuclideanSpace ℝ (Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j) :=
    WithLp.toLp 2 fun p ↦ match p with | ⟨j, Sum.inl _⟩ => if j = 0 then 2 / 5 else 0 | _ => 0
  have hproj_eq : mpcCondProj z_sp =
      WithLp.toLp 2 fun p ↦ match p with
        | ⟨j, Sum.inl _⟩ => if j = 0 then 2 / 5 else 1 / 5
        | ⟨_, Sum.inr ()⟩ => 0 := by
    ext ⟨j, v⟩; fin_cases j <;> rcases v with ⟨k, s⟩ | ⟨⟨⟩⟩ <;>
      simp [z_sp]
  have hw0_dev : w_zero = updatePlayer (mpcCondProj z_sp) 1 (playerSlice w_zero 1) := by
    ext ⟨j, v⟩; fin_cases j <;> rcases v with ⟨k, s⟩ | ⟨⟨⟩⟩ <;>
      simp [hproj_eq, w_zero]
  have hw0_mem : w_zero ∈ sharedConstraintSet (mpcCondA C A B)
      (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0 := by
    rw [mem_mpcCondConstraintSet_iff, isMPCOutputFeasible_iff, isMPCLocalFeasible_iff]
    refine ⟨fun i k l ↦ ?_, fun i k s ↦ ?_, fun i k s ↦ ?_, fun i ↦ ?_⟩ <;>
      (fin_cases i; try fin_cases k; try fin_cases l; try fin_cases s) <;>
      simp [ce_rollout1, mulVec, dotProduct, Fintype.sum_sigma,
        mpcInputAt_apply, mpcCondDu_apply, mpcCondSlack_apply, C, A, B, x0,
        uPrev, yMin, yMax, uMin, uMax, duMin, duMax, w_zero] <;>
      norm_num
  have hnot_cd_gne : ¬ IsGNE (mpcCondQ (T := 1) C Qy Qdu 1 A B)
      (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev) (mpcCondA C A B)
      (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0
      (mpcCondProj z_sp) := by
    intro hgne
    have hc := (isGNE_iff.mp hgne).2 1 (playerSlice w_zero 1) (hw0_dev ▸ hw0_mem)
    rw [← hw0_dev] at hc
    have hc_sp := lqPlayerCost_mpcCond_add_offset C Qy Qdu 1 1 r A B x0 uPrev (i := 1)
      posDef_one_fin1.isHermitian.isSymm (mpcCondProj z_sp)
    have hc_0 := lqPlayerCost_mpcCond_add_offset C Qy Qdu 1 1 r A B x0 uPrev (i := 1)
      posDef_one_fin1.isHermitian.isSymm w_zero
    have hval1 : mpcHorizonCost C Qy Qdu 1 1 r 1 (mpcCondPlayerDu (mpcCondProj z_sp) 1)
        (fun k ↦ mpcStateRollout (A 1) (B 1) (x0 1)
          (mpcInputAt uPrev (mpcCondDu (mpcCondProj z_sp))) k.succ)
        (mpcCondSlack (mpcCondProj z_sp) 1) = 2 / 25 := by
      simp [mpcHorizonCost_def, mpcStageTrackingCost_def, mpcPredOutput_def,
        mpcStateRollout_succ, mulVec, dotProduct, Fintype.sum_sigma,
        Fin.sum_univ_two, mpcInputAt_apply, mpcCondDu_apply,
        mpcCondPlayerDu_apply, mpcCondSlack_apply, hproj_eq, C, A, B, Qy, Qdu, r, x0, uPrev]
      norm_num
    have hval0 : mpcHorizonCost C Qy Qdu 1 1 r 1 (mpcCondPlayerDu w_zero 1)
        (fun k ↦ mpcStateRollout (A 1) (B 1) (x0 1)
          (mpcInputAt uPrev (mpcCondDu w_zero)) k.succ)
        (mpcCondSlack w_zero 1) = 0 := by
      simp [mpcHorizonCost_def, mpcStageTrackingCost_def, mpcPredOutput_def,
        mpcStateRollout_succ, mulVec, dotProduct, Fintype.sum_sigma,
        mpcInputAt_apply, mpcCondDu_apply,
        mpcCondPlayerDu_apply, mpcCondSlack_apply, w_zero, C, A, B, Qy, Qdu, r, x0, uPrev]
    linarith
  have hnot_cd_vgne : ¬ IsVGNE (pseudogradMat (mpcCondQ (T := 1) C Qy Qdu 1 A B))
      (pseudogradVec (mpcCondC (T := 1) C Qy 1 r A B x0 uPrev)) (mpcCondA C A B)
      (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0
      (mpcCondProj z_sp) :=
    fun hvg ↦ hnot_cd_gne (hvg.isGNE hQcd_symm hcd_mon)
  exact ⟨A, B, C, Qy, Qdu, 1, 1, r, x0, yMin, yMax, uMin, uMax, duMin, duMax, uPrev, w_cd, z_sp,
    fun _ ↦ posDef_one_fin1, fun _ ↦ posDef_one_fin1, zero_lt_one, hFs_pd, hcd_mon, hwcd_uniq,
    hwcd_vgne, hwcd_vgne.isGNE hQcd_symm hcd_mon, hnot_sp_vgne, hzsp_vgne,
    hzsp_vgne.isGNE hQsp_symm hsp_mon, hnot_cd_gne, hnot_cd_vgne⟩

end CoupledCounterexamples

end Papers.arxiv_2608_07336
