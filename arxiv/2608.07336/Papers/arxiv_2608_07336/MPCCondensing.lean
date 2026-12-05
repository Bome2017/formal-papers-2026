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

public import Papers.arxiv_2608_07336.AcceleratedGradient
public import Papers.arxiv_2608_07336.GameTheoreticMPC
public import Papers.arxiv_2608_07336.RegularizationAndProximal

/-!
# Sparse Equilibrium Characterization and GT-MPC Condensing (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of the sparse GT-MPC equilibrium/QP
reformulation and condensed state-elimination LQ-GNEP in Section 6 of Alberto Bemporad and Tatiana
Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
Programming* (`arXiv:2608.07336v1`, `main.tex`, lines 659–666).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Sparse GT-MPC equilibrium and QP reformulation: `isGNE_mpcSparse_iff`, `isAppGNE_mpcSparse_iff`,
  `mpcSparse_qp_reformulation`.
- Linear state rollout decomposition and condensed variables: `MPCCondVar`, `mpcCondDu`,
  `mpcCondPlayerDu`, `mpcCondSlack`, `mpcCondStateMat`, `mpcCondStateConst`,
  `mpcCondStateMat_mulVec_add_const`, `mpcCondStateMat_apply`, `mpcCondLift`, `mpcCondProj`,
  `mpcCondDu_mpcCondProj`, `mpcCondProj_mpcCondLift`, `eq_mpcCondLift_of_isMPCDynConsistent`.
- Condensed GT-MPC LQ-GNEP casting and equivalence: `mpcCondQ`, `mpcCondC`, `mpcCondOffset`,
  `mpcCondE`, `mpcCondA`, `mpcCondB`, `isSymm_mpcCondQ`, `lqPlayerCost_mpcCond_add_offset`,
  `lqPlayerCost_mpcCond_eq_mpcSparse_lift`, `mem_mpcCondConstraintSet_iff`,
  `mem_mpcSparseConstraintSet_mpcCondLift_iff`, `isGNE_mpcCond_iff`, `isAppGNE_mpcCond_iff`,
  `mpcCond_qp_reformulation`.

## Source correspondence

Anchored to `main.tex` (lines 659–666):
- Sparse GT-MPC LQ-GNEP equilibrium and QP reformulation (lines 659–665): `isGNE_mpcSparse_iff`,
  `isAppGNE_mpcSparse_iff`, `mpcSparse_qp_reformulation`.
- Condensed GT-MPC eliminating $x^i_k$ and shared equality constraints (lines 665–666):
  `MPCCondVar`, `mpcCondDu`, `mpcCondPlayerDu`, `mpcCondSlack`, `mpcCondStateMat`,
  `mpcCondStateConst`, `mpcCondStateMat_mulVec_add_const`, `mpcCondStateMat_apply`, `mpcCondLift`,
  `mpcCondProj`, `mpcCondQ`, `mpcCondC`, `mpcCondOffset`, `mpcCondE`, `mpcCondA`, `mpcCondB`,
  `isSymm_mpcCondQ`, `lqPlayerCost_mpcCond_add_offset`, `mem_mpcCondConstraintSet_iff`,
  `mem_mpcSparseConstraintSet_mpcCondLift_iff`, `isGNE_mpcCond_iff`, `isAppGNE_mpcCond_iff`,
  `mpcCond_qp_reformulation`.

## Formalization Notes

Under general cross-player input coupling $B^i_j \ne 0$ ($j \ne i$) in `\label{sec:mpc}`
(`main.tex`, lines 665–666), the condensed GT-MPC game need not
remain monotone or share variational/Nash equilibria with the sparse GT-MPC game even when
$Q_y^{(i)}, Q_{\Delta u}^{(i)} \succ 0$ and $q_{\varepsilon,2} > 0$: see
`MPCCondensingEquivalence.lean` for counterexamples (`exists_coupled_B_mpcCond_nonMonotone`,
`exists_coupled_B_mpcCond_equilibrium_mismatch`) and the decoupled-input restoration
(`isMonotonePseudograd_mpcCond_of_decoupled`, `isGNE_mpcCond_iff_isGNE_mpcSparse_lift_of_decoupled`,
`isVGNE_mpcCond_iff_isVGNE_mpcSparse_lift_of_decoupled`). Accordingly, `mpcCond_qp_reformulation`
takes explicit symmetric-part positive semidefiniteness `(Matrix.symPart F_cond).PosSemidef`.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2608_07336

open GameTheory

/-! ### 1. Sparse GT-MPC Equilibrium Characterization and QP Reformulation -/

section SparseMPCEquilibrium

/-- Exact GT-MPC unilateral equilibrium characterization of `IsGNE` in the sparse LQ-GNEP. -/
theorem isGNE_mpcSparse_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ)
    (Qy : ∀ _ : ι, Matrix σy σy ℝ) (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ)
    (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hQy : ∀ i, (Qy i).IsSymm)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    IsGNE (mpcSparseQ (T := T) C Qy Qdu qEps2) (mpcSparseC (T := T) C Qy qEps1 r)
        (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) z ↔
      ((∀ i : ι, IsMPCDynConsistent (A i) (B i) (x0 i)
          (mpcInputAt uPrev (mpcSparseDu z)) (mpcSparseState z i)) ∧
        IsMPCOutputFeasible C yMin yMax (mpcSparseState z) (mpcSparseSlack z) ∧
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcSparseDu z) (mpcSparseSlack z)) ∧
      ∀ (i : ι) (zi' : EuclideanSpace ℝ (MPCSparseVar νu σx T i)),
        let z' := updatePlayer z i zi'
        (∀ j : ι, IsMPCDynConsistent (A j) (B j) (x0 j)
            (mpcInputAt uPrev (mpcSparseDu z')) (mpcSparseState z' j)) →
        IsMPCOutputFeasible C yMin yMax (mpcSparseState z') (mpcSparseSlack z') →
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcSparseDu z') (mpcSparseSlack z') →
        mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
            (mpcSparsePlayerDu z i) (mpcSparseState z i) (mpcSparseSlack z i) ≤
          mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
            (mpcSparsePlayerDu z' i) (mpcSparseState z' i) (mpcSparseSlack z' i) := by
  rw [isGNE_iff, mem_mpcSparseConstraintSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i zi' ↦ ?_
  rw [mem_mpcSparseConstraintSet_iff, and_imp, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hdiff := lqPlayerCost_mpcSparse_updatePlayer_sub (C := C) Qdu qEps1 qEps2 r (hQy i) z zi'
  constructor <;> intro h <;> linarith

/-- Exact GT-MPC unilateral approximate equilibrium characterization of `IsAppGNE` in the sparse
LQ-GNEP. -/
theorem isAppGNE_mpcSparse_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ)
    (Qy : ∀ _ : ι, Matrix σy σy ℝ) (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ)
    (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hQy : ∀ i, (Qy i).IsSymm) (ε : ℝ)
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    IsAppGNE (mpcSparseQ (T := T) C Qy Qdu qEps2) (mpcSparseC (T := T) C Qy qEps1 r)
        (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) ε z ↔
      ((∀ i : ι, IsMPCDynConsistent (A i) (B i) (x0 i)
          (mpcInputAt uPrev (mpcSparseDu z)) (mpcSparseState z i)) ∧
        IsMPCOutputFeasible C yMin yMax (mpcSparseState z) (mpcSparseSlack z) ∧
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcSparseDu z) (mpcSparseSlack z)) ∧
      ∀ (i : ι) (zi' : EuclideanSpace ℝ (MPCSparseVar νu σx T i)),
        let z' := updatePlayer z i zi'
        (∀ j : ι, IsMPCDynConsistent (A j) (B j) (x0 j)
            (mpcInputAt uPrev (mpcSparseDu z')) (mpcSparseState z' j)) →
        IsMPCOutputFeasible C yMin yMax (mpcSparseState z') (mpcSparseSlack z') →
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcSparseDu z') (mpcSparseSlack z') →
        mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
            (mpcSparsePlayerDu z i) (mpcSparseState z i) (mpcSparseSlack z i) ≤
          mpcHorizonCost C Qy Qdu qEps1 qEps2 r i
            (mpcSparsePlayerDu z' i) (mpcSparseState z' i) (mpcSparseSlack z' i) + ε := by
  rw [isAppGNE_iff, mem_mpcSparseConstraintSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i zi' ↦ ?_
  rw [mem_mpcSparseConstraintSet_iff, and_imp, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hdiff := lqPlayerCost_mpcSparse_updatePlayer_sub (C := C) Qdu qEps1 qEps2 r (hQy i) z zi'
  constructor <;> intro h <;> linarith

/-- **Sparse GT-MPC primal-dual QP reformulation**: under `Qy i ≥ 0`, `Qdu i ≥ 0`, and
`0 ≤ qEps2`, the sparse GT-MPC LQ-GNEP has symmetric player Hessians and a monotone pseudogradient;
if its primal-dual QP is feasible, its `sInf` equals `0` and is attained at some joint KKT triple
`(zStar, lamStar, nuStar)` with `IsVGNE` and `IsGNE`, and any feasible `(tz, tlam, tnu)` with
objective `≤ ε` certifies `IsAppGNE`. -/
theorem mpcSparse_qp_reformulation {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    {C : ∀ _ : ι, Matrix σy σx ℝ}
    {Qy : ∀ _ : ι, Matrix σy σy ℝ} {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ}
    {qEps1 qEps2 : ℝ} (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hQy : ∀ i, (Qy i).PosSemidef) (hQdu : ∀ i, (Qdu i).PosSemidef) (hq2 : 0 ≤ qEps2) :
    let Q := mpcSparseQ (T := T) C Qy Qdu qEps2
    let c := mpcSparseC (T := T) C Qy qEps1 r
    let Amat := mpcSparseA C
    let bvec := mpcSparseB yMin yMax uMin uMax duMin duMax uPrev
    let Emat := mpcSparseE A B
    let evec := mpcSparseE_rhs A B x0 uPrev
    let F := pseudogradMat Q
    let f := pseudogradVec c
    (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd F f ∧
    ((primalDualQPFeasibleSet F f Amat bvec Emat evec).Nonempty →
      sInf (primalDualQPPackedObj F f bvec evec ''
        primalDualQPFeasibleSet F f Amat bvec Emat evec) = 0 ∧
      ∃ zStar lamStar nuStar,
        IsJointKKT F f Amat bvec Emat evec zStar lamStar nuStar ∧
        IsVGNE F f Amat bvec Emat evec zStar ∧
        IsGNE Q c Amat bvec Emat evec zStar ∧
        primalDualQPObj F f bvec evec zStar lamStar nuStar = 0) ∧
    (∀ tz tlam tnu ε,
      IsPrimalDualQPFeasible F f Amat bvec Emat evec tz tlam tnu →
      primalDualQPObj F f bvec evec tz tlam tnu ≤ ε →
      IsAppGNE Q c Amat bvec Emat evec ε tz) := by
  have hQsymm : ∀ i, (mpcSparseQ (T := T) C Qy Qdu qEps2 i).IsSymm := fun i ↦ by
    have h1 : (Qy i).IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQy i).isHermitian.eq
    have h2 : (Qdu i).IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQdu i).isHermitian.eq
    exact isSymm_mpcSparseQ h1 h2
  have hmon := (isMonotonePseudograd_mpcSparse (T := T) (C := C) (qEps1 := qEps1) (r := r)
    hQy hQdu hq2).1
  refine ⟨hQsymm, hmon, fun hne ↦ ?_, fun tz tlam tnu ε hfeas hle ↦
    isAppGNE_of_primalDualQP_le hQsymm hmon hfeas hle⟩
  refine ⟨sInf_primalDualQPPackedObj_eq_zero hmon hne, ?_⟩
  obtain ⟨zStar, lamStar, nuStar, hfeas, hmin⟩ := exists_isMinOn_primalDualQP hne
  have hkkt := (isMinOn_primalDualQP_iff_isJointKKT hmon _ _ _ _ zStar lamStar nuStar).mp
    ⟨hfeas, hmin⟩
  have hzero := primalDualQPObj_eq_zero_of_isMinOn hmon hfeas hmin
  have hvgne := (isVGNE_iff_primalDualQPObj_eq_zero_of_isMinOn hfeas hmin).mpr hzero
  exact ⟨zStar, lamStar, nuStar, hkkt, hvgne, hvgne.isGNE hQsymm hmon, hzero⟩

end SparseMPCEquilibrium

/-! ### 2. Linear State Rollout Elimination and Condensed GT-MPC Variables -/

section CondensedRollout

/-- Agent `i`'s condensed decision variable index $(\Delta u^i_0, \dots, \Delta u^i_{T-1},
\varepsilon_i)$ after eliminating state variables $x^i_1, \dots, x^i_T$. -/
abbrev MPCCondVar {ι : Type*} (νu : ι → Type*) (T : ℕ) (i : ι) : Type _ :=
  (Fin T × νu i) ⊕ Unit

/-- Joint input-increment trajectory $\Delta u_k$ extracted from a condensed profile `w`. -/
def mpcCondDu {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (k : Fin T) : (Σ i, νu i) → ℝ :=
  fun p ↦ w.ofLp ⟨p.1, Sum.inl (k, p.2)⟩
theorem mpcCondDu_def {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (k : Fin T) :
    mpcCondDu w k = fun p ↦ w.ofLp ⟨p.1, Sum.inl (k, p.2)⟩ := by rfl
@[simp, grind =] theorem mpcCondDu_apply {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (k : Fin T) (p : Σ i, νu i) :
    mpcCondDu w k p = w.ofLp ⟨p.1, Sum.inl (k, p.2)⟩ := by rfl

/-- Agent `i`'s input-increment trajectory $\Delta u^i_k$ extracted from a condensed profile `w`. -/
def mpcCondPlayerDu {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (i : ι) (k : Fin T) : νu i → ℝ :=
  fun j ↦ w.ofLp ⟨i, Sum.inl (k, j)⟩
theorem mpcCondPlayerDu_def {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (i : ι) (k : Fin T) :
    mpcCondPlayerDu w i k = fun j ↦ w.ofLp ⟨i, Sum.inl (k, j)⟩ := by rfl
@[simp, grind =] theorem mpcCondPlayerDu_apply {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (i : ι) (k : Fin T) (j : νu i) :
    mpcCondPlayerDu w i k j = w.ofLp ⟨i, Sum.inl (k, j)⟩ := by rfl

/-- Per-agent output-softening slack vector $\varepsilon$ extracted from a condensed profile `w`. -/
def mpcCondSlack {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) : ι → ℝ :=
  fun i ↦ w.ofLp ⟨i, Sum.inr ()⟩
theorem mpcCondSlack_def {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) :
    mpcCondSlack w = fun i ↦ w.ofLp ⟨i, Sum.inr ()⟩ := by rfl
@[simp, grind =] theorem mpcCondSlack_apply {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (w : EuclideanSpace ℝ (Σ i, MPCCondVar νu T i)) (i : ι) :
    mpcCondSlack w i = w.ofLp ⟨i, Sum.inr ()⟩ := by rfl

private lemma mpcInputAt_zero_du {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (uPrev : (Σ i, νu i) → ℝ) (k : Fin T) :
    mpcInputAt uPrev (fun _ _ ↦ 0) k = uPrev := by
  ext p; simp

private lemma mpcInputAt_add {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (u₁ u₂ : (Σ i, νu i) → ℝ) (d₁ d₂ : Fin T → (Σ i, νu i) → ℝ) (k : Fin T) :
    mpcInputAt (u₁ + u₂) (d₁ + d₂) k = mpcInputAt u₁ d₁ k + mpcInputAt u₂ d₂ k := by
  ext p
  simp only [mpcInputAt_apply, Pi.add_apply]
  have hsum : (∑ s : Fin T, if s ≤ k then d₁ s p + d₂ s p else 0) =
      (∑ s : Fin T, if s ≤ k then d₁ s p else 0) +
        (∑ s : Fin T, if s ≤ k then d₂ s p else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s ≤ k <;> simp [h]
  linarith

private lemma mpcInputAt_smul {ι : Type*} {νu : ι → Type*} {T : ℕ}
    (r : ℝ) (u : (Σ i, νu i) → ℝ) (d : Fin T → (Σ i, νu i) → ℝ) (k : Fin T) :
    mpcInputAt (r • u) (r • d) k = r • mpcInputAt u d k := by
  ext p
  simp only [mpcInputAt_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s ≤ k <;> simp [h]

private lemma mpcStateRollout_add {ι σx : Type*} [Fintype ι] {νu : ι → Type*} [∀ j, Fintype (νu j)]
    [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x₁ x₂ : σx → ℝ) (u₁ u₂ : Fin T → (Σ j, νu j) → ℝ) (t : Fin (T + 1)) :
    mpcStateRollout Ai Bi (x₁ + x₂) (u₁ + u₂) t =
      mpcStateRollout Ai Bi x₁ u₁ t + mpcStateRollout Ai Bi x₂ u₂ t := by
  induction t using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [mpcStateRollout_succ, Pi.add_apply]
    rw [ih, mulVec_add, mulVec_add]
    abel

private lemma mpcStateRollout_smul {ι σx : Type*} [Fintype ι] {νu : ι → Type*} [∀ j, Fintype (νu j)]
    [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (a : ℝ) (x : σx → ℝ) (u : Fin T → (Σ j, νu j) → ℝ) (t : Fin (T + 1)) :
    mpcStateRollout Ai Bi (a • x) (a • u) t = a • mpcStateRollout Ai Bi x u t := by
  induction t using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [mpcStateRollout_succ, Pi.smul_apply]
    rw [ih, mulVec_smul, mulVec_smul, smul_add]

private lemma mpcStateRollout_mpcInputAt_eq_add {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x0i : σx → ℝ) (uPrev : (Σ j, νu j) → ℝ) (du : Fin T → (Σ j, νu j) → ℝ) (t : Fin (T + 1)) :
    mpcStateRollout Ai Bi x0i (mpcInputAt uPrev du) t =
      mpcStateRollout Ai Bi 0 (mpcInputAt 0 du) t +
        mpcStateRollout Ai Bi x0i (fun _ ↦ uPrev) t := by
  have hu : mpcInputAt uPrev du = mpcInputAt 0 du + fun _ ↦ uPrev := by
    ext k p
    rw [Pi.add_apply, ← mpcInputAt_zero_du uPrev k]
    have hadd := congrFun (mpcInputAt_add 0 uPrev du (fun _ _ ↦ 0) k) p
    simpa using hadd
  have hx : x0i = 0 + x0i := (zero_add x0i).symm
  conv_lhs => rw [hx, hu, mpcStateRollout_add]

private def mpcCondStateLin {ι σx : Type*} [Fintype ι] {νu : ι → Type*} [∀ j, Fintype (νu j)]
    [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T)
    (w : (Σ j, MPCCondVar νu T j) → ℝ) : σx → ℝ :=
  mpcStateRollout Ai Bi 0 (mpcInputAt 0 fun m p ↦ w ⟨p.1, Sum.inl (m, p.2)⟩) k.succ

private lemma mpcCondStateLin_add {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ)
    (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T) (w₁ w₂ : (Σ j, MPCCondVar νu T j) → ℝ) :
    mpcCondStateLin Ai Bi k (w₁ + w₂) =
      mpcCondStateLin Ai Bi k w₁ + mpcCondStateLin Ai Bi k w₂ := by
  have h := mpcStateRollout_add Ai Bi 0 0
    (mpcInputAt 0 fun m p ↦ w₁ ⟨p.1, Sum.inl (m, p.2)⟩)
    (mpcInputAt 0 fun m p ↦ w₂ ⟨p.1, Sum.inl (m, p.2)⟩) k.succ
  have hz : (0 : σx → ℝ) + 0 = 0 := zero_add 0
  have hu : mpcInputAt 0 (fun m p ↦ (w₁ + w₂) ⟨p.1, Sum.inl (m, p.2)⟩) =
      mpcInputAt 0 (fun m p ↦ w₁ ⟨p.1, Sum.inl (m, p.2)⟩) +
        mpcInputAt 0 (fun m p ↦ w₂ ⟨p.1, Sum.inl (m, p.2)⟩) := by
    ext m p
    have hm := congrFun (mpcInputAt_add 0 0 (fun m p ↦ w₁ ⟨p.1, Sum.inl (m, p.2)⟩)
      (fun m p ↦ w₂ ⟨p.1, Sum.inl (m, p.2)⟩) m) p
    simpa using hm
  rw [mpcCondStateLin, hu, ← hz, h]; rfl

private lemma mpcCondStateLin_smul {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ)
    (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T) (a : ℝ) (w : (Σ j, MPCCondVar νu T j) → ℝ) :
    mpcCondStateLin Ai Bi k (a • w) = a • mpcCondStateLin Ai Bi k w := by
  have h := mpcStateRollout_smul Ai Bi a 0
    (mpcInputAt 0 fun m p ↦ w ⟨p.1, Sum.inl (m, p.2)⟩) k.succ
  have hz : a • (0 : σx → ℝ) = 0 := smul_zero a
  have hu : mpcInputAt 0 (fun m p ↦ (a • w) ⟨p.1, Sum.inl (m, p.2)⟩) =
      a • mpcInputAt 0 (fun m p ↦ w ⟨p.1, Sum.inl (m, p.2)⟩) := by
    ext m p
    have hm := congrFun (mpcInputAt_smul a 0 (fun m p ↦ w ⟨p.1, Sum.inl (m, p.2)⟩) m) p
    simpa using hm
  rw [mpcCondStateLin, hu, ← hz, h]; rfl

private lemma mpcCondStateLin_zero {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ)
    (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T) :
    mpcCondStateLin (νu := νu) Ai Bi k 0 = 0 := by
  have h := mpcCondStateLin_smul (νu := νu) Ai Bi k 0 0
  simpa using h

private lemma mpcCondStateLin_sum {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ)
    (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T) {α : Type*} (s : Finset α)
    (f : α → (Σ j, MPCCondVar νu T j) → ℝ) :
    mpcCondStateLin Ai Bi k (∑ a ∈ s, f a) = ∑ a ∈ s, mpcCondStateLin Ai Bi k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mpcCondStateLin_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mpcCondStateLin_add, ih]

/-- Linear rollout matrix $S_{i,k}$ mapping the condensed decision vector $w$ to the linear part
of $x^i_{k+1}$ (`mpcStateRollout Ai Bi 0 (mpcInputAt 0 (mpcCondDu w)) k.succ`). -/
noncomputable def mpcCondStateMat {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T) :
    Matrix σx (Σ j, MPCCondVar νu T j) ℝ := by
  classical
  exact Matrix.of fun s col ↦ mpcCondStateLin Ai Bi k (Pi.single col 1) s

/-- Constant affine offset of agent `i`'s rollout $x^i_{k+1}$ arising from initial state `x0i`
and previous input `uPrev` at zero increments $\Delta u = 0$. -/
def mpcCondStateConst {ι σx : Type*} [Fintype ι] {νu : ι → Type*} [∀ j, Fintype (νu j)]
    [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x0i : σx → ℝ) (uPrev : (Σ j, νu j) → ℝ) (k : Fin T) : σx → ℝ :=
  mpcStateRollout Ai Bi x0i (fun _ ↦ uPrev) k.succ
theorem mpcCondStateConst_def {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ)
    (Bi : Matrix σx (Σ j, νu j) ℝ) (x0i : σx → ℝ) (uPrev : (Σ j, νu j) → ℝ) (k : Fin T) :
    mpcCondStateConst Ai Bi x0i uPrev k = mpcStateRollout Ai Bi x0i (fun _ ↦ uPrev) k.succ := by
  rfl

private lemma mpcCondStateMat_mulVec_eq {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} (Ai : Matrix σx σx ℝ)
    (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T) (w : (Σ j, MPCCondVar νu T j) → ℝ) :
    mpcCondStateMat Ai Bi k *ᵥ w = mpcCondStateLin Ai Bi k w := by
  classical
  have hw : w = ∑ col : Σ j, MPCCondVar νu T j, w col • Pi.single col (1 : ℝ) := by
    ext col₀
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single col₀]
    · simp
    · intro col _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hmem; exact absurd (Finset.mem_univ col₀) hmem
  ext s
  have hlin : mpcCondStateLin Ai Bi k w s =
      ∑ col : Σ j, MPCCondVar νu T j,
        w col * mpcCondStateLin Ai Bi k (Pi.single col 1) s := by
    conv_lhs => rw [hw, mpcCondStateLin_sum]
    simp only [mpcCondStateLin_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  simp only [mpcCondStateMat, Matrix.of_apply, mul_comm]

/-- Exact affine state-rollout identity: `mpcCondStateMat Ai Bi k *ᵥ w + mpcCondStateConst ...`
equals `mpcStateRollout Ai Bi x0i (mpcInputAt uPrev (fun m p ↦ w ⟨p.1, Sum.inl (m, p.2)⟩))
k.succ`. -/
theorem mpcCondStateMat_mulVec_add_const {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ)
    (x0i : σx → ℝ) (uPrev : (Σ j, νu j) → ℝ) (k : Fin T)
    (w : (Σ j, MPCCondVar νu T j) → ℝ) :
    mpcCondStateMat Ai Bi k *ᵥ w + mpcCondStateConst Ai Bi x0i uPrev k =
      mpcStateRollout Ai Bi x0i
        (mpcInputAt uPrev (fun m p ↦ w ⟨p.1, Sum.inl (m, p.2)⟩)) k.succ := by
  rw [mpcCondStateMat_mulVec_eq, mpcCondStateLin, mpcCondStateConst_def,
    ← mpcStateRollout_mpcInputAt_eq_add]

/-- Entrywise evaluation of `mpcCondStateMat` via linear rollout from unit perturbation. -/
theorem mpcCondStateMat_apply {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ} [DecidableEq (Σ j, MPCCondVar νu T j)]
    (Ai : Matrix σx σx ℝ) (Bi : Matrix σx (Σ j, νu j) ℝ) (k : Fin T)
    (s : σx) (col : Σ j, MPCCondVar νu T j) :
    mpcCondStateMat Ai Bi k s col =
      mpcStateRollout Ai Bi 0
        (mpcInputAt 0 fun m p ↦ (Pi.single col (1 : ℝ) :
          (Σ j, MPCCondVar νu T j) → ℝ) ⟨p.1, Sum.inl (m, p.2)⟩) k.succ s := by
  have heq : (mpcCondStateMat Ai Bi k *ᵥ Pi.single col (1 : ℝ)) s =
      mpcCondStateMat Ai Bi k s col := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [← heq, mpcCondStateMat_mulVec_eq, mpcCondStateLin]

/-- Canonical lifting from a condensed decision vector `w` to the unique dynamically consistent
sparse decision vector `z` with matching input increments and slacks. -/
noncomputable def mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j) :=
  WithLp.toLp 2 fun ⟨i, v⟩ ↦
    match v with
    | Sum.inl (k, j) => mpcCondPlayerDu w i k j
    | Sum.inr (Sum.inl (k, s)) =>
      (mpcCondStateMat (A i) (B i) k *ᵥ w.ofLp +
        mpcCondStateConst (A i) (B i) (x0 i) uPrev k) s
    | Sum.inr (Sum.inr ()) => mpcCondSlack w i

theorem mpcCondLift_def {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcCondLift A B x0 uPrev w = WithLp.toLp 2 fun ⟨i, v⟩ ↦
      match v with
      | Sum.inl (k, j) => mpcCondPlayerDu w i k j
      | Sum.inr (Sum.inl (k, s)) =>
        (mpcCondStateMat (A i) (B i) k *ᵥ w.ofLp +
          mpcCondStateConst (A i) (B i) (x0 i) uPrev k) s
      | Sum.inr (Sum.inr ()) => mpcCondSlack w i := by rfl

@[simp, grind =] theorem ofLp_mpcCondLift_inl {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) (i : ι) (k : Fin T) (j : νu i) :
    (mpcCondLift A B x0 uPrev w).ofLp ⟨i, Sum.inl (k, j)⟩ = mpcCondPlayerDu w i k j := by rfl

@[simp, grind =] theorem ofLp_mpcCondLift_inr_inl {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) (i : ι) (k : Fin T) (s : σx) :
    (mpcCondLift A B x0 uPrev w).ofLp ⟨i, Sum.inr (Sum.inl (k, s))⟩ =
      (mpcCondStateMat (A i) (B i) k *ᵥ w.ofLp +
        mpcCondStateConst (A i) (B i) (x0 i) uPrev k) s := by rfl

@[simp, grind =] theorem ofLp_mpcCondLift_inr_inr {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) (i : ι) :
    (mpcCondLift A B x0 uPrev w).ofLp ⟨i, Sum.inr (Sum.inr ())⟩ = mpcCondSlack w i := by rfl

/-- Projection from a sparse decision vector `z` to its condensed input-increment and slack
components `w`. -/
def mpcCondProj {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    EuclideanSpace ℝ (Σ j, MPCCondVar νu T j) :=
  WithLp.toLp 2 fun ⟨i, v⟩ ↦
    match v with
    | Sum.inl (k, j) => mpcSparsePlayerDu z i k j
    | Sum.inr () => mpcSparseSlack z i

theorem mpcCondProj_def {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    mpcCondProj z = WithLp.toLp 2 fun ⟨i, v⟩ ↦
      match v with
      | Sum.inl (k, j) => mpcSparsePlayerDu z i k j
      | Sum.inr () => mpcSparseSlack z i := by rfl

@[simp, grind =] theorem ofLp_mpcCondProj_inl {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) (i : ι) (k : Fin T) (j : νu i) :
    (mpcCondProj z).ofLp ⟨i, Sum.inl (k, j)⟩ = mpcSparsePlayerDu z i k j := by rfl

@[simp, grind =] theorem ofLp_mpcCondProj_inr {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) (i : ι) :
    (mpcCondProj z).ofLp ⟨i, Sum.inr ()⟩ = mpcSparseSlack z i := by rfl

@[simp, grind =] theorem mpcCondDu_mpcCondProj {ι σx : Type*} {νu : ι → Type*} {T : ℕ}
    (z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)) :
    mpcCondDu (mpcCondProj z) = mpcSparseDu z := by
  ext k p
  rw [mpcCondDu_apply]
  change mpcSparsePlayerDu z p.1 k p.2 = mpcSparseDu z k p
  rw [mpcSparsePlayerDu_apply, mpcSparseDu_apply]

@[simp, grind =] theorem mpcSparseDu_mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcSparseDu (mpcCondLift A B x0 uPrev w) = mpcCondDu w := by
  ext k p; rw [mpcSparseDu_apply, mpcCondDu_apply]; rfl

@[simp, grind =] theorem mpcSparsePlayerDu_mpcCondLift {ι σx : Type*} [Fintype ι]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) (i : ι) :
    mpcSparsePlayerDu (mpcCondLift A B x0 uPrev w) i = mpcCondPlayerDu w i := by
  ext k j; rw [mpcSparsePlayerDu_apply, mpcCondPlayerDu_apply]; rfl

@[simp, grind =] theorem mpcSparseSlack_mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcSparseSlack (mpcCondLift A B x0 uPrev w) = mpcCondSlack w := by
  ext i; rw [mpcSparseSlack_apply, mpcCondSlack_apply]; rfl

@[simp, grind =] theorem mpcSparseState_mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcSparseState (mpcCondLift A B x0 uPrev w) = fun i k ↦
      mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ := by
  ext i k s
  rw [mpcSparseState_apply]
  change (mpcCondStateMat (A i) (B i) k *ᵥ w.ofLp +
    mpcCondStateConst (A i) (B i) (x0 i) uPrev k) s = _
  rw [mpcCondStateMat_mulVec_add_const]; rfl

@[simp, grind =] theorem mpcCondProj_mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcCondProj (mpcCondLift A B x0 uPrev w) = w := by
  ext ⟨i, v⟩
  rcases v with ⟨k, j⟩ | ⟨⟨⟩⟩
  · change mpcSparsePlayerDu (mpcCondLift A B x0 uPrev w) i k j = w.ofLp ⟨i, Sum.inl (k, j)⟩
    rw [mpcSparsePlayerDu_mpcCondLift, mpcCondPlayerDu_apply]
  · change mpcSparseSlack (mpcCondLift A B x0 uPrev w) i = w.ofLp ⟨i, Sum.inr ()⟩
    rw [mpcSparseSlack_mpcCondLift, mpcCondSlack_apply]

/-- Any dynamically consistent sparse trajectory `z` is uniquely recovered by `mpcCondLift` from
its condensed projection `mpcCondProj z`. -/
theorem eq_mpcCondLift_of_isMPCDynConsistent {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    {x0 : ∀ _ : ι, σx → ℝ} {uPrev : (Σ j, νu j) → ℝ}
    {z : EuclideanSpace ℝ (Σ j, MPCSparseVar νu σx T j)}
    (hdyn : ∀ i : ι, IsMPCDynConsistent (A i) (B i) (x0 i)
      (mpcInputAt uPrev (mpcSparseDu z)) (mpcSparseState z i)) :
    z = mpcCondLift A B x0 uPrev (mpcCondProj z) := by
  ext ⟨i, v⟩
  rcases v with ⟨k, j⟩ | ⟨k, s⟩ | ⟨⟨⟩⟩
  · change z.ofLp ⟨i, Sum.inl (k, j)⟩ = mpcSparsePlayerDu z i k j
    rw [mpcSparsePlayerDu_apply]
  · have hroll := (isMPCDynConsistent_iff_eq_mpcStateRollout (A i) (B i) (x0 i)
      (mpcInputAt uPrev (mpcSparseDu z)) (mpcSparseState z i)).mp (hdyn i) k
    have hst : mpcSparseState (mpcCondLift A B x0 uPrev (mpcCondProj z)) i k s =
        mpcSparseState z i k s := by
      simp only [mpcSparseState_mpcCondLift, mpcCondDu_mpcCondProj, ← hroll]
    rw [mpcSparseState_apply, mpcSparseState_apply] at hst
    exact hst.symm
  · change z.ofLp ⟨i, Sum.inr (Sum.inr ())⟩ = mpcSparseSlack z i
    rw [mpcSparseSlack_apply]

private lemma isMPCDynConsistent_mpcCondLift {ι σx : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ j, Fintype (νu j)] [Fintype σx] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) (i : ι) :
    IsMPCDynConsistent (A i) (B i) (x0 i)
      (mpcInputAt uPrev (mpcSparseDu (mpcCondLift A B x0 uPrev w)))
      (mpcSparseState (mpcCondLift A B x0 uPrev w) i) := by
  rw [isMPCDynConsistent_iff_eq_mpcStateRollout]
  intro k; simp only [mpcSparseDu_mpcCondLift, mpcSparseState_mpcCondLift]

end CondensedRollout

/-! ### 3. Condensed GT-MPC LQ-GNEP Casting and Equivalence -/

section CondensedCasting

private noncomputable def condEmbedMat {ι : Type*} {α : ι → Type*} (i : ι)
    (M : Matrix (α i) (α i) ℝ) : Matrix (Σ j, α j) (Σ j, α j) ℝ := by
  classical
  exact Matrix.of fun p q ↦
    if hp : p.1 = i then if hq : q.1 = i then M (hp ▸ p.2) (hq ▸ q.2) else 0 else 0

private lemma condEmbedMat_same {ι : Type*} {α : ι → Type*} (i : ι)
    (M : Matrix (α i) (α i) ℝ) (u v : α i) :
    condEmbedMat i M ⟨i, u⟩ ⟨i, v⟩ = M u v := by
  classical simp [condEmbedMat]

private lemma condEmbedMat_of_ne_left {ι : Type*} {α : ι → Type*} {i : ι}
    (M : Matrix (α i) (α i) ℝ) {p q : Σ j, α j} (hp : p.1 ≠ i) :
    condEmbedMat i M p q = 0 := by
  classical simp [condEmbedMat, hp]

private lemma condEmbedMat_of_ne_right {ι : Type*} {α : ι → Type*} {i : ι}
    (M : Matrix (α i) (α i) ℝ) {p q : Σ j, α j} (hq : q.1 ≠ i) :
    condEmbedMat i M p q = 0 := by
  classical by_cases hp : p.1 = i <;> simp [condEmbedMat, hp, hq]

private lemma isSymm_condEmbedMat {ι : Type*} {α : ι → Type*} {i : ι}
    {M : Matrix (α i) (α i) ℝ} (hM : M.IsSymm) : (condEmbedMat i M).IsSymm := by
  ext ⟨jp, u⟩ ⟨jq, v⟩
  classical
  by_cases hp : jp = i
  · rcases hp with rfl
    by_cases hq : jq = jp
    · rcases hq with rfl
      rw [transpose_apply, condEmbedMat_same, condEmbedMat_same]; exact hM.apply u v
    · rw [transpose_apply, condEmbedMat_of_ne_left M hq, condEmbedMat_of_ne_right M hq]
  · rw [transpose_apply, condEmbedMat_of_ne_right M hp, condEmbedMat_of_ne_left M hp]

private lemma dotProduct_condEmbedMat_mulVec {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι) (M : Matrix (α i) (α i) ℝ)
    (x : (Σ j, α j) → ℝ) :
    x ⬝ᵥ (condEmbedMat i M *ᵥ x) =
      (fun u ↦ x ⟨i, u⟩) ⬝ᵥ (M *ᵥ fun u ↦ x ⟨i, u⟩) := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun v _ ↦ by rw [condEmbedMat_same]
    · intro j _ hj; exact Finset.sum_eq_zero fun v _ ↦ by
        rw [condEmbedMat_of_ne_right M (q := ⟨j, v⟩) hj, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h0 : (∑ k : ι, ∑ v : α k, condEmbedMat i M ⟨j, u⟩ ⟨k, v⟩ * x ⟨k, v⟩) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [condEmbedMat_of_ne_left M (p := ⟨j, u⟩) hj, zero_mul]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def condEmbedVec {ι : Type*} {α : ι → Type*} (i : ι)
    (v : α i → ℝ) : (Σ j, α j) → ℝ := by
  classical exact fun p ↦ if hp : p.1 = i then v (hp ▸ p.2) else 0

private lemma condEmbedVec_same {ι : Type*} {α : ι → Type*} (i : ι)
    (v : α i → ℝ) (u : α i) : condEmbedVec i v ⟨i, u⟩ = v u := by
  classical simp [condEmbedVec]

private lemma condEmbedVec_of_ne {ι : Type*} {α : ι → Type*} {i : ι}
    (v : α i → ℝ) {p : Σ j, α j} (hp : p.1 ≠ i) : condEmbedVec i v p = 0 := by
  classical simp [condEmbedVec, hp]

private lemma dotProduct_condEmbedVec {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι) (v : α i → ℝ) (x : (Σ j, α j) → ℝ) :
    condEmbedVec i v ⬝ᵥ x = v ⬝ᵥ (fun u ↦ x ⟨i, u⟩) := by
  simp only [dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun u _ ↦ by rw [condEmbedVec_same]
  · intro j _ hj
    exact Finset.sum_eq_zero fun u _ ↦ by rw [condEmbedVec_of_ne v (p := ⟨j, u⟩) hj, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def mpcCondLocalMat {ι : Type*} {νu : ι → Type*} {T : ℕ} {i : ι}
    (Qdui : Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ) :
    Matrix (MPCCondVar νu T i) (MPCCondVar νu T i) ℝ := by
  classical
  exact Matrix.of fun u v ↦
    match u, v with
    | Sum.inl (k₁, j₁), Sum.inl (k₂, j₂) => if k₁ = k₂ then 2 * Qdui j₁ j₂ else 0
    | Sum.inr (), Sum.inr () => 2 * qEps2
    | _, _ => 0

private def mpcCondLocalVec {ι : Type*} {νu : ι → Type*} {T : ℕ} {i : ι} (qEps1 : ℝ) :
    MPCCondVar νu T i → ℝ
  | Sum.inl _ => 0
  | Sum.inr () => qEps1

private lemma isSymm_mpcCondLocalMat {ι : Type*} {νu : ι → Type*} {T : ℕ} {i : ι}
    {Qdui : Matrix (νu i) (νu i) ℝ} {qEps2 : ℝ} (hQdu : Qdui.IsSymm) :
    (mpcCondLocalMat (T := T) Qdui qEps2).IsSymm := by
  classical
  ext u v
  rcases u with ⟨k₁, j₁⟩ | ⟨⟨⟩⟩ <;> rcases v with ⟨k₂, j₂⟩ | ⟨⟨⟩⟩ <;>
    simp only [transpose_apply, mpcCondLocalMat, of_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp [hQdu.apply j₂ j₁]
  · have hk' : k₂ ≠ k₁ := Ne.symm hk; simp [hk, hk']

private lemma dotProduct_mpcCondLocalMat_mulVec {ι : Type*} {νu : ι → Type*}
    [∀ i, Fintype (νu i)] {T : ℕ} {i : ι}
    (Qdui : Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ) (w : MPCCondVar νu T i → ℝ) :
    w ⬝ᵥ (mpcCondLocalMat Qdui qEps2 *ᵥ w) =
      2 * (∑ k : Fin T, (fun j ↦ w (Sum.inl (k, j))) ⬝ᵥ
          (Qdui *ᵥ fun j ↦ w (Sum.inl (k, j)))) +
        2 * qEps2 * w (Sum.inr ()) ^ 2 := by
  classical
  conv_lhs =>
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      mpcCondLocalMat, of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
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
  have hunit : w (Sum.inr default) = w (Sum.inr ()) := rfl
  rw [hdu, hunit]
  ring

/-- Condensed player `i` Hessian matrix $Q_{\mathrm{cond}}^{(i)}$ obtained after substituting the
linear rollout $x^i_{k+1} = S_{i,k} w + d_{i,k}$ into `mpcHorizonCost`. -/
noncomputable def mpcCondQ {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (i : ι) :
    Matrix (Σ j, MPCCondVar νu T j) (Σ j, MPCCondVar νu T j) ℝ :=
  (2 : ℝ) • (∑ k : Fin T,
    (C i * mpcCondStateMat (A i) (B i) k)ᵀ * Qy i * (C i * mpcCondStateMat (A i) (B i) k)) +
    condEmbedMat i (mpcCondLocalMat (Qdu i) qEps2)
private lemma mpcCondQ_eq {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (i : ι) :
    mpcCondQ (T := T) C Qy Qdu qEps2 A B i =
      (2 : ℝ) • (∑ k : Fin T,
        (C i * mpcCondStateMat (A i) (B i) k)ᵀ * Qy i *
          (C i * mpcCondStateMat (A i) (B i) k)) +
        condEmbedMat i (mpcCondLocalMat (Qdu i) qEps2) := by rfl
theorem mpcCondQ_def {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps2 : ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (i : ι) :
    mpcCondQ (T := T) C Qy Qdu qEps2 A B i =
      (2 : ℝ) • (∑ k : Fin T,
        (C i * mpcCondStateMat (A i) (B i) k)ᵀ * Qy i *
          (C i * mpcCondStateMat (A i) (B i) k)) +
        by
          classical
          exact Matrix.of fun p q ↦
            if hp : p.1 = i then
              if hq : q.1 = i then
                match hp ▸ p.2, hq ▸ q.2 with
                | Sum.inl (k₁, j₁), Sum.inl (k₂, j₂) =>
                  if k₁ = k₂ then 2 * Qdu i j₁ j₂ else 0
                | Sum.inr (), Sum.inr () => 2 * qEps2
                | _, _ => 0
              else 0
            else 0 := by congr 1

/-- Condensed player `i` linear cost vector $c_{\mathrm{cond}}^{(i)}$. -/
noncomputable def mpcCondC {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ) (qEps1 : ℝ)
    (r : ∀ _ : ι, σy → ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (uPrev : (Σ j, νu j) → ℝ) (i : ι) : (Σ j, MPCCondVar νu T j) → ℝ :=
  (2 : ℝ) • (∑ k : Fin T, (C i * mpcCondStateMat (A i) (B i) k)ᵀ *ᵥ
    (Qy i *ᵥ (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i))) +
    condEmbedVec i (mpcCondLocalVec qEps1)
private lemma mpcCondC_eq {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ) (qEps1 : ℝ)
    (r : ∀ _ : ι, σy → ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (uPrev : (Σ j, νu j) → ℝ) (i : ι) :
    mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev i =
      (2 : ℝ) • (∑ k : Fin T, (C i * mpcCondStateMat (A i) (B i) k)ᵀ *ᵥ
        (Qy i *ᵥ (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i))) +
        condEmbedVec i (mpcCondLocalVec qEps1) := by rfl
theorem mpcCondC_def {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ) (qEps1 : ℝ)
    (r : ∀ _ : ι, σy → ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (uPrev : (Σ j, νu j) → ℝ) (i : ι) :
    mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev i =
      (2 : ℝ) • (∑ k : Fin T, (C i * mpcCondStateMat (A i) (B i) k)ᵀ *ᵥ
        (Qy i *ᵥ (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i))) +
        by
          classical
          exact fun p ↦
            if hp : p.1 = i then
              match hp ▸ p.2 with
              | Sum.inl _ => 0
              | Sum.inr () => qEps1
            else 0 := by congr 1

/-- Constant tracking offset of player `i`'s condensed cost independent of all decision
variables. -/
noncomputable def mpcCondOffset {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (r : ∀ _ : ι, σy → ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (uPrev : (Σ j, νu j) → ℝ) (i : ι) : ℝ :=
  ∑ k : Fin T,
    (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i) ⬝ᵥ
      (Qy i *ᵥ (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i))
theorem mpcCondOffset_def {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (r : ∀ _ : ι, σy → ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (uPrev : (Σ j, νu j) → ℝ) (i : ι) :
    mpcCondOffset (T := T) C Qy r A B x0 uPrev i =
      ∑ k : Fin T,
        (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i) ⬝ᵥ
          (Qy i *ᵥ (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k - r i)) := by rfl

/-- Symmetry of the condensed Hessian `mpcCondQ` under `(Qy i).IsSymm` and `(Qdu i).IsSymm`. -/
theorem isSymm_mpcCondQ {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps2 : ℝ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ} {i : ι}
    (hQy : (Qy i).IsSymm) (hQdu : (Qdu i).IsSymm) :
    (mpcCondQ (T := T) C Qy Qdu qEps2 A B i).IsSymm := by
  rw [mpcCondQ_eq]
  have hsum : (∑ k : Fin T, (C i * mpcCondStateMat (A i) (B i) k)ᵀ * Qy i *
      (C i * mpcCondStateMat (A i) (B i) k)).IsSymm := by
    rw [Matrix.IsSymm, transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [transpose_mul, transpose_transpose, hQy.eq, Matrix.mul_assoc]
  exact (hsum.smul (2 : ℝ)).add (isSymm_condEmbedMat (isSymm_mpcCondLocalMat hQdu))

/-- **Exact condensed cost identity**: under `(Qy i).IsSymm`, `lqPlayerCost` for the condensed
LQ-GNEP plus `mpcCondOffset` equals agent `i`'s GT-MPC horizon cost on the rolled-out states. -/
theorem lqPlayerCost_mpcCond_add_offset {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    {i : ι} (hQy : (Qy i).IsSymm)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    lqPlayerCost (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev) i w +
        mpcCondOffset (T := T) C Qy r A B x0 uPrev i =
      mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu w i)
        (fun k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
        (mpcCondSlack w i) := by
  let P : Fin T → Matrix σy (Σ j, MPCCondVar νu T j) ℝ := fun k ↦
    C i * mpcCondStateMat (A i) (B i) k
  let d : Fin T → σx → ℝ := fun k ↦ mpcCondStateConst (A i) (B i) (x0 i) uPrev k
  let g : Fin T → σy → ℝ := fun k ↦ C i *ᵥ d k - r i
  have hP_mul : ∀ k, P k *ᵥ w.ofLp + g k =
      C i *ᵥ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ -
        r i := fun k ↦ by
    have hroll := mpcCondStateMat_mulVec_add_const (A i) (B i) (x0 i) uPrev k w.ofLp
    have hdu : (fun m p ↦ w.ofLp ⟨p.1, Sum.inl (m, p.2)⟩) = mpcCondDu w := rfl
    rw [hdu] at hroll
    dsimp only [P, g, d]
    rw [← hroll, mulVec_add, ← mulVec_mulVec]
    abel
  have hquad : w.ofLp ⬝ᵥ (mpcCondQ C Qy Qdu qEps2 A B i *ᵥ w.ofLp) =
      2 * (∑ k : Fin T, (P k *ᵥ w.ofLp) ⬝ᵥ (Qy i *ᵥ (P k *ᵥ w.ofLp))) +
        2 * (∑ k : Fin T, mpcCondPlayerDu w i k ⬝ᵥ (Qdu i *ᵥ mpcCondPlayerDu w i k)) +
        2 * qEps2 * mpcCondSlack w i ^ 2 := by
    rw [mpcCondQ_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_condEmbedMat_mulVec, dotProduct_mpcCondLocalMat_mulVec, sum_mulVec]
    have hsum_q : w.ofLp ⬝ᵥ (∑ k : Fin T, ((P k)ᵀ * Qy i * P k) *ᵥ w.ofLp) =
        ∑ k : Fin T, (P k *ᵥ w.ofLp) ⬝ᵥ (Qy i *ᵥ (P k *ᵥ w.ofLp)) := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    change 2 * (w.ofLp ⬝ᵥ (∑ k : Fin T, ((P k)ᵀ * Qy i * P k) *ᵥ w.ofLp)) + _ = _
    rw [hsum_q]
    simp only [mpcCondPlayerDu_def, mpcCondSlack_apply]
    ring
  have hlin : mpcCondC C Qy qEps1 r A B x0 uPrev i ⬝ᵥ w.ofLp =
      2 * (∑ k : Fin T, (Qy i *ᵥ g k) ⬝ᵥ (P k *ᵥ w.ofLp)) + qEps1 * mpcCondSlack w i := by
    rw [mpcCondC_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_condEmbedVec]
    have hsum_l : (∑ k : Fin T, (P k)ᵀ *ᵥ (Qy i *ᵥ g k)) ⬝ᵥ w.ofLp =
        ∑ k : Fin T, (Qy i *ᵥ g k) ⬝ᵥ (P k *ᵥ w.ofLp) := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    have hloc : mpcCondLocalVec qEps1 ⬝ᵥ (fun u ↦ w.ofLp ⟨i, u⟩) = qEps1 * mpcCondSlack w i := by
      simp [dotProduct, Fintype.sum_sum_type, mpcCondLocalVec, mpcCondSlack_apply]
    change 2 * ((∑ k : Fin T, (P k)ᵀ *ᵥ (Qy i *ᵥ g k)) ⬝ᵥ w.ofLp) +
      mpcCondLocalVec qEps1 ⬝ᵥ (fun u ↦ w.ofLp ⟨i, u⟩) = _
    rw [hsum_l, hloc]
  have hstages : (∑ k : Fin T,
        ((P k *ᵥ w.ofLp) ⬝ᵥ (Qy i *ᵥ (P k *ᵥ w.ofLp)) +
          2 * ((Qy i *ᵥ g k) ⬝ᵥ (P k *ᵥ w.ofLp)) + g k ⬝ᵥ (Qy i *ᵥ g k))) =
      ∑ k : Fin T, (mpcPredOutput (C i)
          (mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ) - r i) ⬝ᵥ
        (Qy i *ᵥ (mpcPredOutput (C i)
          (mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ) -
            r i)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mpcPredOutput_def, ← hP_mul k]
    set u := P k *ᵥ w.ofLp; set v := g k
    have hsym : u ⬝ᵥ (Qy i *ᵥ v) = (Qy i *ᵥ v) ⬝ᵥ u := dotProduct_comm _ _
    have hsym2 : v ⬝ᵥ (Qy i *ᵥ u) = (Qy i *ᵥ v) ⬝ᵥ u := by
      calc v ⬝ᵥ (Qy i *ᵥ u) = (v ᵥ* Qy i) ⬝ᵥ u := dotProduct_mulVec v (Qy i) u
        _ = ((Qy i)ᵀ *ᵥ v) ⬝ᵥ u := by rw [mulVec_transpose]
        _ = (Qy i *ᵥ v) ⬝ᵥ u := by rw [hQy.eq]
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    linarith [hsym, hsym2]
  rw [lqPlayerCost_def, hquad, hlin, mpcCondOffset_def, mpcHorizonCost_def]
  simp only [mpcStageTrackingCost_def]
  change (1 / 2 : ℝ) * _ + _ + ∑ k : Fin T, g k ⬝ᵥ (Qy i *ᵥ g k) = _
  rw [Finset.sum_add_distrib, ← hstages, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Equality between the condensed player cost (with `mpcCondOffset`) and the sparse player cost
(with `mpcConstOffset`) evaluated at the lifted trajectory `mpcCondLift A B x0 uPrev w`. -/
theorem lqPlayerCost_mpcCond_eq_mpcSparse_lift {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    {i : ι} (hQy : (Qy i).IsSymm)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    lqPlayerCost (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev) i w +
        mpcCondOffset (T := T) C Qy r A B x0 uPrev i =
      lqPlayerCost (mpcSparseQ C Qy Qdu qEps2) (mpcSparseC C Qy qEps1 r) i
          (mpcCondLift A B x0 uPrev w) +
        mpcConstOffset Qy r T i := by
  rw [lqPlayerCost_mpcCond_add_offset C Qy Qdu qEps1 qEps2 r A B x0 uPrev hQy w,
    lqPlayerCost_mpcSparse_add_offset Qdu qEps1 qEps2 r hQy (mpcCondLift A B x0 uPrev w)]
  simp only [mpcSparsePlayerDu_mpcCondLift, mpcSparseState_mpcCondLift, mpcSparseSlack_mpcCondLift]

/-- Empty equality-constraint matrix (`Fin 0`) of the condensed GT-MPC LQ-GNEP after eliminating
state variables. -/
def mpcCondE {ι : Type*} {νu : ι → Type*} {T : ℕ} :
    Matrix (Fin 0) (Σ j, MPCCondVar νu T j) ℝ :=
  Matrix.of fun r _ ↦ Fin.elim0 r
theorem mpcCondE_def {ι : Type*} {νu : ι → Type*} {T : ℕ} :
    (mpcCondE : Matrix (Fin 0) (Σ j, MPCCondVar νu T j) ℝ) =
      Matrix.of fun r _ ↦ Fin.elim0 r := by rfl

/-- Shared inequality-constraint matrix `mpcCondA` for the condensed GT-MPC LQ-GNEP. -/
noncomputable def mpcCondA {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) :
    Matrix (MPCIneqIdx ι νu σy T) (Σ j, MPCCondVar νu T j) ℝ := by
  classical
  exact Matrix.of fun idx col ↦
    match idx with
    | Sum.inl (Sum.inl (i, k, l)) =>
      (-(C i * mpcCondStateMat (A i) (B i) k) l col) +
        match col with | ⟨_, Sum.inr ()⟩ => (-1 : ℝ) | _ => 0
    | Sum.inl (Sum.inr (i, k, l)) =>
      ((C i * mpcCondStateMat (A i) (B i) k) l col) +
        match col with | ⟨_, Sum.inr ()⟩ => (-1 : ℝ) | _ => 0
    | Sum.inr (Sum.inl (Sum.inl (p, k))) =>
      match col with
      | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then -1 else 0
      | _ => 0
    | Sum.inr (Sum.inl (Sum.inr (p, k))) =>
      match col with
      | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then 1 else 0
      | _ => 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, k)))) =>
      match col with
      | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then -1 else 0
      | _ => 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, k)))) =>
      match col with
      | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then 1 else 0
      | _ => 0
    | Sum.inr (Sum.inr (Sum.inr i)) =>
      match col with
      | ⟨j, Sum.inr ()⟩ => if j = i then -1 else 0
      | _ => 0
theorem mpcCondA_def {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (A : ∀ _ : ι, Matrix σx σx ℝ)
    (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ) :
    mpcCondA (T := T) C A B = by
      classical
      exact Matrix.of fun idx col ↦
        match idx with
        | Sum.inl (Sum.inl (i, k, l)) =>
          (-(C i * mpcCondStateMat (A i) (B i) k) l col) +
            match col with | ⟨_, Sum.inr ()⟩ => (-1 : ℝ) | _ => 0
        | Sum.inl (Sum.inr (i, k, l)) =>
          ((C i * mpcCondStateMat (A i) (B i) k) l col) +
            match col with | ⟨_, Sum.inr ()⟩ => (-1 : ℝ) | _ => 0
        | Sum.inr (Sum.inl (Sum.inl (p, k))) =>
          match col with
          | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then -1 else 0
          | _ => 0
        | Sum.inr (Sum.inl (Sum.inr (p, k))) =>
          match col with
          | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then 1 else 0
          | _ => 0
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, k)))) =>
          match col with
          | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then -1 else 0
          | _ => 0
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, k)))) =>
          match col with
          | ⟨j, Sum.inl (m, l)⟩ => if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then 1 else 0
          | _ => 0
        | Sum.inr (Sum.inr (Sum.inr i)) =>
          match col with
          | ⟨j, Sum.inr ()⟩ => if j = i then -1 else 0
          | _ => 0 := by rfl

/-- Right-hand side bound vector `mpcCondB` for the condensed GT-MPC inequality constraints. -/
def mpcCondB {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ) : MPCIneqIdx ι νu σy T → ℝ
  | Sum.inl (Sum.inl (i, k, l)) =>
    -yMin i l + (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k) l
  | Sum.inl (Sum.inr (i, k, l)) =>
    yMax i l - (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k) l
  | Sum.inr (Sum.inl (Sum.inl (p, _))) => uPrev p - uMin p.1 p.2
  | Sum.inr (Sum.inl (Sum.inr (p, _))) => uMax p.1 p.2 - uPrev p
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, _)))) => -duMin p.1 p.2
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, _)))) => duMax p.1 p.2
  | Sum.inr (Sum.inr (Sum.inr _)) => 0
theorem mpcCondB_def {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ) :
    mpcCondB (T := T) A B C x0 yMin yMax uMin uMax duMin duMax uPrev = fun idx ↦
      match idx with
      | Sum.inl (Sum.inl (i, k, l)) =>
        -yMin i l + (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k) l
      | Sum.inl (Sum.inr (i, k, l)) =>
        yMax i l - (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k) l
      | Sum.inr (Sum.inl (Sum.inl (p, _))) => uPrev p - uMin p.1 p.2
      | Sum.inr (Sum.inl (Sum.inr (p, _))) => uMax p.1 p.2 - uPrev p
      | Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, _)))) => -duMin p.1 p.2
      | Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, _)))) => duMax p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr _)) => 0 := by rfl

private lemma mpcCond_slack_sum {ι : Type*} [Fintype ι] {νu : ι → Type*}
    [∀ i, Fintype (νu i)] {T : ℕ} (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    (∑ col : Σ j, MPCCondVar νu T j,
        (match col with | ⟨_, Sum.inr ()⟩ => (-1 : ℝ) | _ => 0) * w.ofLp col) =
      -∑ j : ι, mpcCondSlack w j := by
  simp only [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_unique,
    default, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul, Finset.sum_neg_distrib,
    mpcCondSlack_apply]

/-- Exact condensed constraint-set characterization: `w` belongs to `sharedConstraintSet` of the
condensed LQ-GNEP if and only if the rolled-out states and inputs satisfy `IsMPCOutputFeasible`
and `IsMPCLocalFeasible`. -/
theorem mem_mpcCondConstraintSet_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ) (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    w ∈ sharedConstraintSet (mpcCondA C A B)
        (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0 ↔
      IsMPCOutputFeasible C yMin yMax
          (fun i k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
          (mpcCondSlack w) ∧
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcCondDu w) (mpcCondSlack w) := by
  classical
  rw [mem_sharedConstraintSet_iff]
  have heq_taut : mpcCondE *ᵥ w.ofLp = (Fin.elim0 : Fin 0 → ℝ) := funext fun r ↦ Fin.elim0 r
  rw [and_iff_left heq_taut]
  have hout_lo : ∀ (i : ι) (k : Fin T) (l : σy),
      (mpcCondA C A B *ᵥ w.ofLp) (Sum.inl (Sum.inl (i, k, l))) =
        -((C i * mpcCondStateMat (A i) (B i) k) *ᵥ w.ofLp) l - ∑ j : ι, mpcCondSlack w j := by
    intro i k l
    simp only [mpcCondA, mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib,
      neg_mul, Finset.sum_neg_distrib, mpcCond_slack_sum]
    rfl
  have hout_hi : ∀ (i : ι) (k : Fin T) (l : σy),
      (mpcCondA C A B *ᵥ w.ofLp) (Sum.inl (Sum.inr (i, k, l))) =
        ((C i * mpcCondStateMat (A i) (B i) k) *ᵥ w.ofLp) l - ∑ j : ι, mpcCondSlack w j := by
    intro i k l
    simp only [mpcCondA, mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib,
      mpcCond_slack_sum]
    rfl
  have hu_sum : ∀ (p : Σ i, νu i) (k : Fin T) (sgn : ℝ),
      (∑ j : ι, ∑ m : Fin T, ∑ l : νu j,
          (if (⟨j, l⟩ : Σ i, νu i) = p ∧ m ≤ k then sgn else 0) * w.ofLp ⟨j, Sum.inl (m, l)⟩) =
        sgn * (mpcInputAt uPrev (mpcCondDu w) k p - uPrev p) := by
    rintro ⟨i, l₀⟩ k sgn
    rw [Finset.sum_eq_single i]
    · simp only [mpcInputAt_apply, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single l₀]
      · by_cases hm : m ≤ k <;> simp [hm, mpcCondDu_apply]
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
          (if (⟨j, l⟩ : Σ i, νu i) = p ∧ m = k then sgn else 0) * w.ofLp ⟨j, Sum.inl (m, l)⟩) =
        sgn * mpcCondDu w k p := by
    rintro ⟨i, l₀⟩ k sgn
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l₀]
        · simp [mpcCondDu_apply]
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
  have hslack : ∀ i : ι, (mpcCondA C A B *ᵥ w.ofLp) (Sum.inr (Sum.inr (Sum.inr i))) =
      -mpcCondSlack w i := by
    intro i
    simp only [mpcCondA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_unique, default, of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp [mpcCondSlack_apply]
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu_lo : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcCondA C A B *ᵥ w.ofLp) (Sum.inr (Sum.inl (Sum.inl (p, k)))) =
        -(mpcInputAt uPrev (mpcCondDu w) k p - uPrev p) := fun p k ↦ by
    simpa [mpcCondA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hu_sum p k (-1)
  have hu_hi : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcCondA C A B *ᵥ w.ofLp) (Sum.inr (Sum.inl (Sum.inr (p, k)))) =
        mpcInputAt uPrev (mpcCondDu w) k p - uPrev p := fun p k ↦ by
    simpa [mpcCondA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hu_sum p k 1
  have hdu_lo : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcCondA C A B *ᵥ w.ofLp) (Sum.inr (Sum.inr (Sum.inl (Sum.inl (p, k))))) =
        -mpcCondDu w k p := fun p k ↦ by
    simpa [mpcCondA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hdu_single p k (-1)
  have hdu_hi : ∀ (p : Σ i, νu i) (k : Fin T),
      (mpcCondA C A B *ᵥ w.ofLp) (Sum.inr (Sum.inr (Sum.inl (Sum.inr (p, k))))) =
        mpcCondDu w k p := fun p k ↦ by
    simpa [mpcCondA, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique] using hdu_single p k 1
  have hy_roll : ∀ (i : ι) (k : Fin T) (l : σy),
      ((C i * mpcCondStateMat (A i) (B i) k) *ᵥ w.ofLp) l +
          (C i *ᵥ mpcCondStateConst (A i) (B i) (x0 i) uPrev k) l =
        mpcPredOutput (C i)
          (mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ) l := by
    intro i k l
    have hdu : (fun m p ↦ w.ofLp ⟨p.1, Sum.inl (m, p.2)⟩) = mpcCondDu w := rfl
    have hroll := mpcCondStateMat_mulVec_add_const (A i) (B i) (x0 i) uPrev k w.ofLp
    rw [hdu] at hroll
    rw [mpcPredOutput_apply, ← hroll, mulVec_add, Pi.add_apply, mulVec_mulVec]
  simp only [Sum.forall, Prod.forall, Sigma.forall, hout_lo, hout_hi, hu_lo, hu_hi,
    hdu_lo, hdu_hi, hslack, mpcCondB, isMPCOutputFeasible_iff, isMPCLocalFeasible_iff]
  constructor
  · rintro ⟨⟨hylo, hyhi⟩, ⟨hulo, huhi⟩, ⟨hdulo, hduhi⟩, heps⟩
    refine ⟨fun i k l ↦ ?_,
      fun i k j ↦ ⟨by linarith [hulo i j k], by linarith [huhi i j k]⟩,
      fun i k j ↦ ⟨by linarith [hdulo i j k], by linarith [hduhi i j k]⟩,
      fun i ↦ by linarith [heps i]⟩
    have h1 := hylo i k l; have h2 := hyhi i k l; have hr := hy_roll i k l
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy, hu, hdu, heps⟩
    refine ⟨⟨fun i k l ↦ by linarith [(hy i k l).1, hy_roll i k l],
        fun i k l ↦ by linarith [(hy i k l).2, hy_roll i k l]⟩,
      ⟨fun i j k ↦ by linarith [(hu i k j).1], fun i j k ↦ by linarith [(hu i k j).2]⟩,
      ⟨fun i j k ↦ by linarith [(hdu i k j).1], fun i j k ↦ by linarith [(hdu i k j).2]⟩,
      fun i ↦ by linarith [heps i]⟩

/-- **Exact feasible-set isomorphism under condensing**: `mpcCondLift A B x0 uPrev w` satisfies all
sparse GT-MPC constraints if and only if `w` belongs to the condensed `sharedConstraintSet`. -/
theorem mem_mpcSparseConstraintSet_mpcCondLift_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    {νu : ι → Type*} [∀ i, Fintype (νu i)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (x0 : ∀ _ : ι, σx → ℝ)
    (yMin yMax : ∀ _ : ι, σy → ℝ) (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ)
    (uPrev : (Σ i, νu i) → ℝ) (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    mpcCondLift A B x0 uPrev w ∈ sharedConstraintSet (mpcSparseA C)
        (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) ↔
      w ∈ sharedConstraintSet (mpcCondA C A B)
        (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev) mpcCondE Fin.elim0 := by
  rw [mem_mpcSparseConstraintSet_iff, mem_mpcCondConstraintSet_iff]
  simp only [isMPCDynConsistent_mpcCondLift, implies_true, true_and]
  simp only [mpcSparseDu_mpcCondLift, mpcSparseState_mpcCondLift, mpcSparseSlack_mpcCondLift]

/-- Unilateral cost difference in the condensed LQ-GNEP equals the corresponding difference of
rolled-out GT-MPC horizon costs. -/
theorem lqPlayerCost_mpcCond_updatePlayer_sub {ι σx σy : Type*} [Fintype ι] [Fintype σx]
    [Fintype σy] {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (uPrev : (Σ j, νu j) → ℝ)
    {i : ι} (hQy : (Qy i).IsSymm)
    (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j))
    (wi' : EuclideanSpace ℝ (MPCCondVar νu T i)) :
    lqPlayerCost (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev) i
          (updatePlayer w i wi') -
        lqPlayerCost (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev) i w =
      mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu (updatePlayer w i wi') i)
          (fun k ↦ mpcStateRollout (A i) (B i) (x0 i)
            (mpcInputAt uPrev (mpcCondDu (updatePlayer w i wi'))) k.succ)
          (mpcCondSlack (updatePlayer w i wi') i) -
        mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu w i)
          (fun k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
          (mpcCondSlack w i) := by
  linarith [lqPlayerCost_mpcCond_add_offset C Qy Qdu qEps1 qEps2 r A B x0 uPrev hQy
      (updatePlayer w i wi'),
    lqPlayerCost_mpcCond_add_offset C Qy Qdu qEps1 qEps2 r A B x0 uPrev hQy w]

/-- Exact equilibrium characterization of `IsGNE` in the condensed GT-MPC LQ-GNEP. -/
theorem isGNE_mpcCond_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hQy : ∀ i, (Qy i).IsSymm) (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    IsGNE (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev)
        (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
        mpcCondE Fin.elim0 w ↔
      (IsMPCOutputFeasible C yMin yMax
          (fun i k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
          (mpcCondSlack w) ∧
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcCondDu w) (mpcCondSlack w)) ∧
      ∀ (i : ι) (wi' : EuclideanSpace ℝ (MPCCondVar νu T i)),
        let w' := updatePlayer w i wi'
        IsMPCOutputFeasible C yMin yMax
            (fun j k ↦ mpcStateRollout (A j) (B j) (x0 j)
              (mpcInputAt uPrev (mpcCondDu w')) k.succ)
            (mpcCondSlack w') →
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcCondDu w') (mpcCondSlack w') →
        mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu w i)
            (fun k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
            (mpcCondSlack w i) ≤
          mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu w' i)
            (fun k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w')) k.succ)
            (mpcCondSlack w' i) := by
  rw [isGNE_iff, mem_mpcCondConstraintSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i wi' ↦ ?_
  rw [mem_mpcCondConstraintSet_iff, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hdiff := lqPlayerCost_mpcCond_updatePlayer_sub C Qy Qdu qEps1 qEps2 r A B x0 uPrev
    (hQy i) w wi'
  constructor <;> intro h <;> linarith

/-- Exact approximate equilibrium characterization of `IsAppGNE` in the condensed GT-MPC LQ-GNEP. -/
theorem isAppGNE_mpcCond_iff {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    (A : ∀ _ : ι, Matrix σx σx ℝ) (B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ)
    (C : ∀ _ : ι, Matrix σy σx ℝ) (Qy : ∀ _ : ι, Matrix σy σy ℝ)
    (Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ) (qEps1 qEps2 : ℝ) (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hQy : ∀ i, (Qy i).IsSymm) (ε : ℝ) (w : EuclideanSpace ℝ (Σ j, MPCCondVar νu T j)) :
    IsAppGNE (mpcCondQ C Qy Qdu qEps2 A B) (mpcCondC C Qy qEps1 r A B x0 uPrev)
        (mpcCondA C A B) (mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev)
        mpcCondE Fin.elim0 ε w ↔
      (IsMPCOutputFeasible C yMin yMax
          (fun i k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
          (mpcCondSlack w) ∧
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcCondDu w) (mpcCondSlack w)) ∧
      ∀ (i : ι) (wi' : EuclideanSpace ℝ (MPCCondVar νu T i)),
        let w' := updatePlayer w i wi'
        IsMPCOutputFeasible C yMin yMax
            (fun j k ↦ mpcStateRollout (A j) (B j) (x0 j)
              (mpcInputAt uPrev (mpcCondDu w')) k.succ)
            (mpcCondSlack w') →
        IsMPCLocalFeasible uMin uMax duMin duMax uPrev (mpcCondDu w') (mpcCondSlack w') →
        mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu w i)
            (fun k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w)) k.succ)
            (mpcCondSlack w i) ≤
          mpcHorizonCost C Qy Qdu qEps1 qEps2 r i (mpcCondPlayerDu w' i)
            (fun k ↦ mpcStateRollout (A i) (B i) (x0 i) (mpcInputAt uPrev (mpcCondDu w')) k.succ)
            (mpcCondSlack w' i) + ε := by
  rw [isAppGNE_iff, mem_mpcCondConstraintSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i wi' ↦ ?_
  rw [mem_mpcCondConstraintSet_iff, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hdiff := lqPlayerCost_mpcCond_updatePlayer_sub C Qy Qdu qEps1 qEps2 r A B x0 uPrev
    (hQy i) w wi'
  constructor <;> intro h <;> linarith

/-- **Condensed GT-MPC equality-free primal-dual QP reformulation**: when `Qy i` and `Qdu i`
are symmetric and the symmetric part of the condensed pseudogradient matrix is positive semidefinite
(`(Matrix.symPart F_cond).PosSemidef`), the condensed LQ-GNEP eliminates all shared equality
constraints (`Fin 0` equalities) while preserving shared output-softening inequality constraints,
and satisfies the QP reformulation and $\varepsilon$-appGNE certification. For general coupled
$B^i$, `(Matrix.symPart F_cond).PosSemidef` must be verified directly (see
`exists_coupled_B_mpcCond_nonMonotone` and `mpcCond_qp_reformulation_of_decoupled` in
`MPCCondensingEquivalence.lean`). -/
theorem mpcCond_qp_reformulation {ι σx σy : Type*} [Fintype ι] [Fintype σx] [Fintype σy]
    {νu : ι → Type*} [∀ j, Fintype (νu j)] {T : ℕ}
    {A : ∀ _ : ι, Matrix σx σx ℝ} {B : ∀ _ : ι, Matrix σx (Σ j, νu j) ℝ}
    {C : ∀ _ : ι, Matrix σy σx ℝ} {Qy : ∀ _ : ι, Matrix σy σy ℝ}
    {Qdu : ∀ i : ι, Matrix (νu i) (νu i) ℝ} {qEps1 qEps2 : ℝ} (r : ∀ _ : ι, σy → ℝ)
    (x0 : ∀ _ : ι, σx → ℝ) (yMin yMax : ∀ _ : ι, σy → ℝ)
    (uMin uMax duMin duMax : ∀ i : ι, νu i → ℝ) (uPrev : (Σ i, νu i) → ℝ)
    (hQy : ∀ i, (Qy i).IsSymm) (hQdu : ∀ i, (Qdu i).IsSymm)
    (hFs : (Matrix.symPart (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))).PosSemidef) :
    let Q := mpcCondQ (T := T) C Qy Qdu qEps2 A B
    let c := mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev
    let Amat := mpcCondA C A B
    let bvec := mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev
    let F := pseudogradMat Q
    let f := pseudogradVec c
    (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd F f ∧
    ((primalDualQPFeasibleSet F f Amat bvec mpcCondE Fin.elim0).Nonempty →
      sInf (primalDualQPPackedObj F f bvec Fin.elim0 ''
        primalDualQPFeasibleSet F f Amat bvec mpcCondE Fin.elim0) = 0 ∧
      ∃ wStar lamStar nuStar,
        IsJointKKT F f Amat bvec mpcCondE Fin.elim0 wStar lamStar nuStar ∧
        IsVGNE F f Amat bvec mpcCondE Fin.elim0 wStar ∧
        IsGNE Q c Amat bvec mpcCondE Fin.elim0 wStar ∧
        primalDualQPObj F f bvec Fin.elim0 wStar lamStar nuStar = 0) ∧
    (∀ tw tlam tnu ε,
      IsPrimalDualQPFeasible F f Amat bvec mpcCondE Fin.elim0 tw tlam tnu →
      primalDualQPObj F f bvec Fin.elim0 tw tlam tnu ≤ ε →
      IsAppGNE Q c Amat bvec mpcCondE Fin.elim0 ε tw) := by
  have hQsymm : ∀ i, (mpcCondQ (T := T) C Qy Qdu qEps2 A B i).IsSymm :=
    fun i ↦ isSymm_mpcCondQ (hQy i) (hQdu i)
  have hmon : IsMonotonePseudograd (pseudogradMat (mpcCondQ (T := T) C Qy Qdu qEps2 A B))
      (pseudogradVec (mpcCondC (T := T) C Qy qEps1 r A B x0 uPrev)) :=
    (isMonotonePseudograd_iff_posSemidef_symPart _ _).mpr hFs
  refine ⟨hQsymm, hmon, fun hne ↦ ?_, fun tw tlam tnu ε hfeas hle ↦
    isAppGNE_of_primalDualQP_le hQsymm hmon hfeas hle⟩
  refine ⟨sInf_primalDualQPPackedObj_eq_zero hmon hne, ?_⟩
  obtain ⟨wStar, lamStar, nuStar, hfeas, hmin⟩ := exists_isMinOn_primalDualQP hne
  have hkkt := (isMinOn_primalDualQP_iff_isJointKKT hmon _ _ _ _ wStar lamStar nuStar).mp
    ⟨hfeas, hmin⟩
  have hzero := primalDualQPObj_eq_zero_of_isMinOn hmon hfeas hmin
  have hvgne := (isVGNE_iff_primalDualQPObj_eq_zero_of_isMinOn hfeas hmin).mpr hzero
  exact ⟨wStar, lamStar, nuStar, hkkt, hvgne, hvgne.isGNE hQsymm hmon, hzero⟩

end CondensedCasting

end Papers.arxiv_2608_07336
