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
# Strongly Monotone Two-Agent GT-MPC Benchmark Witness (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of a concrete two-agent strongly monotone
non-potential GT-MPC witness structured after Section 7.2 of Alberto Bemporad and Tatiana
Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
Programming* (`arXiv:2608.07336v1`, `main.tex`, lines 741–758).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- `exists_stronglyMonotone_mpc_benchmark`: explicit 2-agent (`T = 1`, `σx = σy = Fin 2`,
  `νu _ = Fin 1`) witness exhibiting monotone sparse GT-MPC and strongly monotone non-potential
  condensed GT-MPC, with zero primal-dual QP optimum (`IsVGNE` and `IsGNE`) at `0`, invertible
  `F` and Schur complement, and reduced dual QP optimality.

## Source correspondence

Anchored to `main.tex` (lines 741–758):
- Section 7.2 strongly monotone 2-agent GT-MPC structure (lines 741–758):
  `exists_stronglyMonotone_mpc_benchmark`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2608_07336

open GameTheory

section MPCBenchmark

private def bmA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
private noncomputable def bmB : Fin 2 → Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ := fun _ ↦
  Matrix.of fun r p ↦ if r = p.1 then 1 else 1 / 2
private def bmC : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
private def bmQy : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r s ↦ if r = s then (if r = 0 then 2 else 1) else 0
  | 1 => Matrix.of fun r s ↦ if r = s then (if r = 0 then 1 else 3) else 0
private noncomputable def bmQdu : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 20 : ℝ) • 1
private def bmR : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
private def bmX0 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
private def bmUPrev : (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 0
private def bmYMin : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
private def bmYMax : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
private def bmUMin : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ -3
private def bmUMax : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 3
private def bmDuMin : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ -10
private def bmDuMax : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 10

private def bmP0 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨0, Sum.inl (0, 0)⟩
private def bmE0 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨0, Sum.inr ()⟩
private def bmP1 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨1, Sum.inl (0, 0)⟩
private def bmE1 : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i := ⟨1, Sum.inr ()⟩

private lemma sum_cond_bm (g : (Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i) → ℝ) :
    (∑ col : Σ i : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 i, g col) =
      g bmP0 + g bmE0 + g bmP1 + g bmE1 := by
  simp only [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Fin.sum_univ_two]
  change g ⟨0, Sum.inl (0, 0)⟩ + g ⟨0, Sum.inr ()⟩ +
      (g ⟨1, Sum.inl (0, 0)⟩ + g ⟨1, Sum.inr ()⟩) =
    g bmP0 + g bmE0 + g bmP1 + g bmE1
  rw [bmP0, bmE0, bmP1, bmE1]; ring

private lemma bmStateMat_apply (i : Fin 2) (r : Fin 2)
    (col : Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j) :
    mpcCondStateMat (bmA i) (bmB i) (0 : Fin 1) r col =
      match col with
      | ⟨j, Sum.inl _⟩ => if r = j then 1 else 1 / 2
      | ⟨_, Sum.inr ()⟩ => 0 := by
  classical
  have hrow : mpcCondStateMat (bmA i) (bmB i) (0 : Fin 1) r col =
      (bmB i *ᵥ fun p ↦ (Pi.single col (1 : ℝ) :
        (Σ j : Fin 2, MPCCondVar (fun _ : Fin 2 ↦ Fin 1) 1 j) → ℝ)
        ⟨p.1, Sum.inl (0, p.2)⟩) r := by
    rw [mpcCondStateMat_apply, mpcStateRollout_succ, Fin.castSucc_zero, mpcStateRollout_zero,
      mpcInputAt_zero, zero_add, bmA, zero_mulVec, zero_add]
  rw [hrow, mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_one]
  rcases col with ⟨j, ⟨k, s⟩ | ⟨⟨⟩⟩⟩
  · fin_cases j <;> fin_cases k <;> fin_cases s <;> simp [bmB]
  · simp [bmB]

private lemma bmStateConst_eq_zero (i : Fin 2) (k : Fin 1) :
    mpcCondStateConst (bmA i) (bmB i) (bmX0 i) bmUPrev k = 0 := by
  rw [Subsingleton.elim k 0, mpcCondStateConst_def, mpcStateRollout_succ, Fin.castSucc_zero,
    mpcStateRollout_zero]
  simp [bmA, show bmUPrev = 0 from rfl]

private lemma bmCondF_entries :
    let F := pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB)
    (F bmP0 bmP0 = 23 / 5 ∧ F bmP0 bmP1 = 3 ∧ F bmP0 bmE0 = 0 ∧ F bmP0 bmE1 = 0) ∧
    (F bmP1 bmP0 = 4 ∧ F bmP1 bmP1 = 33 / 5 ∧ F bmP1 bmE0 = 0 ∧ F bmP1 bmE1 = 0) ∧
    (F bmE0 bmP0 = 0 ∧ F bmE0 bmP1 = 0 ∧ F bmE0 bmE0 = 2000 ∧ F bmE0 bmE1 = 0) ∧
    (F bmE1 bmP0 = 0 ∧ F bmE1 bmP1 = 0 ∧ F bmE1 bmE0 = 0 ∧ F bmE1 bmE1 = 2000) := by
  classical
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [pseudogradMat_apply, mpcCondQ_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, bmC, Matrix.one_mul,
    bmStateMat_apply, bmQy, bmQdu, Matrix.of_apply, Matrix.one_apply, bmP0, bmP1, bmE0, bmE1,
    Fin.sum_univ_one, Fin.sum_univ_two, h10, h01, smul_eq_mul, ↓reduceDIte, ↓reduceIte]
  norm_num

/-- **Two-agent strongly monotone non-potential GT-MPC witness (after Section 7.2)**:
for the 2-agent GT-MPC instance (`T = 1`, `σx = σy = Fin 2`, `νu _ = Fin 1`, coupled plant `bmB`,
distinct agent output weights `bmQy 0 ≠ bmQy 1`, `bmQdu _ = 0.05 I`, `qEps1 = qEps2 = 1000`,
input bounds `[-3, 3]`, softened output bounds `[0, 2]`):
1. the sparse GT-MPC game is monotone and attains zero primal-dual QP optimum (`IsVGNE` and
   `IsGNE`) at `0`;
2. the condensed GT-MPC game (eliminating `x^i_1` to `Fin 0` equalities) has symmetric player
   Hessians `mpcCondQ`, a non-symmetric pseudogradient matrix (`F ≠ Matrix.symPart F`), is strongly
   monotone (`(F + Fᵀ).PosDef`), satisfies `IsUnit F` and `IsUnit (schurEqMat F mpcCondE)`, and
   admits `0` as its unique condensed v-GNE (hence condensed GNE) and reduced dual QP solution. -/
theorem exists_stronglyMonotone_mpc_benchmark :
    ∃ (A : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
      (B : ∀ _ : Fin 2, Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ)
      (C : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
      (Qy : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
      (Qdu : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (qEps1 qEps2 : ℝ) (r : ∀ _ : Fin 2, Fin 2 → ℝ) (x0 : ∀ _ : Fin 2, Fin 2 → ℝ)
      (yMin yMax : ∀ _ : Fin 2, Fin 2 → ℝ)
      (uMin uMax duMin duMax : ∀ _ : Fin 2, Fin 1 → ℝ)
      (uPrev : (Σ _ : Fin 2, Fin 1) → ℝ),
      let Qsp := mpcSparseQ (T := 1) C Qy Qdu qEps2
      let csp := mpcSparseC (T := 1) C Qy qEps1 r
      let Fsp := pseudogradMat Qsp
      let fsp := pseudogradVec csp
      let Qcd := mpcCondQ (T := 1) C Qy Qdu qEps2 A B
      let ccd := mpcCondC (T := 1) C Qy qEps1 r A B x0 uPrev
      let Fcd := pseudogradMat Qcd
      let fcd := pseudogradVec ccd
      let bcd := mpcCondB A B C x0 yMin yMax uMin uMax duMin duMax uPrev
      IsMonotonePseudograd Fsp fsp ∧
      IsVGNE Fsp fsp (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) 0 ∧
      IsGNE Qsp csp (mpcSparseA C) (mpcSparseB yMin yMax uMin uMax duMin duMax uPrev)
        (mpcSparseE A B) (mpcSparseE_rhs A B x0 uPrev) 0 ∧
      (∀ i, (Qcd i).IsSymm) ∧ Fcd ≠ Matrix.symPart Fcd ∧ (Fcd + Fcdᵀ).PosDef ∧
      IsUnit Fcd ∧ IsUnit (schurEqMat Fcd mpcCondE) ∧
      (∃! wStar, IsVGNE Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0 wStar) ∧
      IsVGNE Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0 0 ∧
      IsGNE Qcd ccd (mpcCondA C A B) bcd mpcCondE Fin.elim0 0 ∧
      (∀ lamStar ∈ reducedDualQPFeasibleSet Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0,
        IsMinOn (reducedDualQPEuclObj Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0)
          (reducedDualQPFeasibleSet Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0) lamStar →
          recoverPrimalX Fcd fcd (mpcCondA C A B) mpcCondE Fin.elim0 lamStar.ofLp = 0 ∧
          reducedDualQPObj Fcd fcd (mpcCondA C A B) bcd mpcCondE Fin.elim0 lamStar.ofLp = 0) := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hQy_pos : ∀ i, (bmQy i).PosSemidef := fun i ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [bmQy]
    · fin_cases i
      · simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_two, bmQy, Matrix.of_apply,
          h10, h01, ↓reduceIte]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      · simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_two, bmQy, Matrix.of_apply,
          h10, h01, ↓reduceIte]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hQy_symm : ∀ i, (bmQy i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQy_pos i).isHermitian.eq
  have hQdu_pos : ∀ i, (bmQdu i).PosSemidef := fun i ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext r s; fin_cases r; fin_cases s; simp [bmQdu]
    · simp only [dotProduct, mulVec, Fin.sum_univ_one]
      simp only [star_trivial, bmQdu, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg (v 0)]
  have hQdu_symm : ∀ i, (bmQdu i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hQdu_pos i).isHermitian.eq
  have hsp_mon := (isMonotonePseudograd_mpcSparse (T := 1) (C := bmC) (qEps1 := 1000) (r := bmR)
    hQy_pos hQdu_pos (by norm_num : (0 : ℝ) ≤ 1000)).1
  have hQsp_symm : ∀ i, (mpcSparseQ (T := 1) bmC bmQy bmQdu 1000 i).IsSymm :=
    fun i ↦ isSymm_mpcSparseQ (hQy_symm i) (hQdu_symm i)
  let lamSp0 : MPCIneqIdx (Fin 2) (fun _ ↦ Fin 1) (Fin 2) 1 → ℝ := fun idx ↦
    match idx with
    | Sum.inr (Sum.inr (Sum.inr _)) => 1000
    | _ => 0
  let nuSp0 : MPCSparseEqIdx (Fin 2) (Fin 2) 1 → ℝ := fun _ ↦ 0
  have hnu0 : (mpcSparseE bmA bmB)ᵀ *ᵥ nuSp0 = 0 :=
    funext fun _ ↦ by simp [mulVec, dotProduct, nuSp0]
  have hR0 : ∀ i, bmR i = 0 := fun _ ↦ rfl
  have hUPrev0 : bmUPrev = 0 := rfl
  have hsp_kkt : IsJointKKT (pseudogradMat (mpcSparseQ (T := 1) bmC bmQy bmQdu 1000))
      (pseudogradVec (mpcSparseC (T := 1) bmC bmQy 1000 bmR))
      (mpcSparseA bmC) (mpcSparseB bmYMin bmYMax bmUMin bmUMax bmDuMin bmDuMax bmUPrev)
      (mpcSparseE bmA bmB) (mpcSparseE_rhs bmA bmB bmX0 bmUPrev) 0 lamSp0 nuSp0 := by
    classical
    rw [isJointKKT_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext ⟨i, v⟩
      simp only [WithLp.ofLp_zero, mulVec_zero, zero_add, hnu0, add_zero]
      have hlam_tr : (mpcSparseA bmC)ᵀ *ᵥ lamSp0 =
          fun col : Σ j : Fin 2, MPCSparseVar (fun _ ↦ Fin 1) (Fin 2) 1 j ↦
            match col.2 with
            | Sum.inr (Sum.inr ()) => -1000
            | _ => 0 := by
        ext ⟨j, u⟩
        simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fintype.sum_unique, Fin.sum_univ_two, mpcSparseA_def, Matrix.of_apply, lamSp0]
        rcases u with ⟨m, s⟩ | ⟨m, s⟩ | ⟨⟨⟩⟩
        · simp
        · simp
        · fin_cases j <;> simp
      rw [hlam_tr]
      rcases v with ⟨k, j⟩ | ⟨k, s⟩ | ⟨⟨⟩⟩
      · simp [pseudogradVec_apply, mpcSparseC_def]
      · simp [pseudogradVec_apply, mpcSparseC_def, hR0]
      · simp [pseudogradVec_apply, mpcSparseC_def]
    · ext ⟨i, k, l⟩
      simp [WithLp.ofLp_zero, mulVec_zero, mpcSparseE_rhs_def, bmA, hUPrev0]
    · intro idx
      rcases idx with (⟨i, k, l⟩ | ⟨i, k, l⟩) |
          (⟨p, k⟩ | ⟨p, k⟩) | (⟨p, k⟩ | ⟨p, k⟩) | i <;>
        simp [WithLp.ofLp_zero, mulVec_zero, mpcSparseB_def, bmYMin, bmYMax, bmUMin, bmUMax,
          bmDuMin, bmDuMax, bmUPrev]
    · intro idx
      rcases idx with (⟨i, k, l⟩ | ⟨i, k, l⟩) |
          (⟨p, k⟩ | ⟨p, k⟩) | (⟨p, k⟩ | ⟨p, k⟩) | i <;> simp [lamSp0]
    · simp only [dotProduct, WithLp.ofLp_zero, mulVec_zero, Fintype.sum_sum_type,
        Fin.sum_univ_two, mpcSparseB_def, lamSp0, zero_mul, Finset.sum_const_zero, zero_add]
      norm_num
  have hsp_vgne : IsVGNE (pseudogradMat (mpcSparseQ (T := 1) bmC bmQy bmQdu 1000))
      (pseudogradVec (mpcSparseC (T := 1) bmC bmQy 1000 bmR))
      (mpcSparseA bmC) (mpcSparseB bmYMin bmYMax bmUMin bmUMax bmDuMin bmDuMax bmUPrev)
      (mpcSparseE bmA bmB) (mpcSparseE_rhs bmA bmB bmX0 bmUPrev) 0 :=
    (isVGNE_iff_exists_isJointKKT _ _ _ _ _ _ 0).mpr ⟨lamSp0, nuSp0, hsp_kkt⟩
  have hQcd_symm : ∀ i, (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB i).IsSymm :=
    fun i ↦ isSymm_mpcCondQ (hQy_symm i) (hQdu_symm i)
  obtain ⟨⟨h00, h01e, h0e0, h0e1⟩, ⟨h10e, h11, h1e0, h1e1⟩, ⟨he00, he01, hee0, hee01⟩,
      ⟨he10, he11, hee10, hee11⟩⟩ := bmCondF_entries
  have hnonpot : pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB) ≠
      Matrix.symPart (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB)) :=
    fun heq ↦ by
      have h01 := congrFun (congrFun heq bmP0) bmP1
      rw [symPart_apply, h01e, h10e] at h01
      norm_num at h01
  have hFcd_pos :
      (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB) +
        (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB))ᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext r s; simp [add_comm]
    · have hsum : v ⬝ᵥ ((pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB) +
            (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB))ᵀ) *ᵥ v) =
          (26 / 5 : ℝ) * v bmP0 ^ 2 + (2 * v bmP0 + (7 / 2 : ℝ) * v bmP1) ^ 2 +
            (19 / 20 : ℝ) * v bmP1 ^ 2 + 4000 * v bmE0 ^ 2 + 4000 * v bmE1 ^ 2 := by
        simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.transpose_apply, sum_cond_bm]
        rw [h00, h01e, h0e0, h0e1, h10e, h11, h1e0, h1e1, he00, he01, hee0, hee01,
          he10, he11, hee10, hee11]
        ring
      have hne0 : v bmP0 ≠ 0 ∨ v bmP1 ≠ 0 ∨ v bmE0 ≠ 0 ∨ v bmE1 ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨hp0, hp1, he0, he1⟩
        apply hv
        ext ⟨i, u⟩
        fin_cases i
        · rcases u with ⟨k, s⟩ | ⟨⟨⟩⟩
          · fin_cases k; fin_cases s; exact hp0
          · exact he0
        · rcases u with ⟨k, s⟩ | ⟨⟨⟩⟩
          · fin_cases k; fin_cases s; exact hp1
          · exact he1
      simp only [star_trivial]; rw [hsum]
      rcases hne0 with hp0 | hp1 | he0 | he1
      · have : 0 < (26 / 5 : ℝ) * v bmP0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hp0)
        linarith [sq_nonneg (2 * v bmP0 + (7 / 2 : ℝ) * v bmP1), sq_nonneg (v bmP1),
          sq_nonneg (v bmE0), sq_nonneg (v bmE1)]
      · have : 0 < (19 / 20 : ℝ) * v bmP1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hp1)
        linarith [sq_nonneg (v bmP0), sq_nonneg (2 * v bmP0 + (7 / 2 : ℝ) * v bmP1),
          sq_nonneg (v bmE0), sq_nonneg (v bmE1)]
      · have : 0 < 4000 * v bmE0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero he0)
        linarith [sq_nonneg (v bmP0), sq_nonneg (2 * v bmP0 + (7 / 2 : ℝ) * v bmP1),
          sq_nonneg (v bmP1), sq_nonneg (v bmE1)]
      · have : 0 < 4000 * v bmE1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero he1)
        linarith [sq_nonneg (v bmP0), sq_nonneg (2 * v bmP0 + (7 / 2 : ℝ) * v bmP1),
          sq_nonneg (v bmP1), sq_nonneg (v bmE0)]
  have hFs_pos :
      (Matrix.symPart (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB))).PosDef :=
    (posDef_add_transpose_iff _).mp hFcd_pos
  have hcd_mon : IsMonotonePseudograd
      (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB))
      (pseudogradVec (mpcCondC (T := 1) bmC bmQy 1000 bmR bmA bmB bmX0 bmUPrev)) :=
    (isMonotonePseudograd_iff_posSemidef_symPart _ _).mpr hFs_pos.posSemidef
  have hFcd_unit : IsUnit (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB)) :=
    (isUnit_and_isUnit_schurEqMat_of_posDef (E := mpcCondE)
      hFcd_pos (fun u v _ ↦ Subsingleton.elim u v)).1
  have hMcd_unit : IsUnit (schurEqMat (pseudogradMat
      (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB)) mpcCondE) :=
    isUnit_schurEqMat_of_isEmpty _ mpcCondE
  have hcd_kkt : IsJointKKT
      (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB))
      (pseudogradVec (mpcCondC (T := 1) bmC bmQy 1000 bmR bmA bmB bmX0 bmUPrev))
      (mpcCondA bmC bmA bmB)
      (mpcCondB bmA bmB bmC bmX0 bmYMin bmYMax bmUMin bmUMax bmDuMin bmDuMax bmUPrev)
      mpcCondE Fin.elim0 0 lamSp0 Fin.elim0 := by
    classical
    rw [isJointKKT_iff]
    refine ⟨?_, funext fun r ↦ Fin.elim0 r, ?_, ?_, ?_⟩
    · ext ⟨i, u⟩
      simp only [WithLp.ofLp_zero, mulVec_zero, zero_add]
      have hlam_tr : (mpcCondA bmC bmA bmB)ᵀ *ᵥ lamSp0 =
          fun col : Σ j : Fin 2, MPCCondVar (fun _ ↦ Fin 1) 1 j ↦
            match col.2 with
            | Sum.inr () => -1000
            | _ => 0 := by
        ext ⟨j, v⟩
        simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fintype.sum_unique, Fin.sum_univ_two, mpcCondA_def, Matrix.of_apply, lamSp0]
        rcases v with ⟨m, s⟩ | ⟨⟨⟩⟩
        · simp
        · fin_cases j <;> simp
      have he0 : (mpcCondE (ι := Fin 2) (νu := fun _ : Fin 2 ↦ Fin 1) (T := 1))ᵀ *ᵥ
          (Fin.elim0 : Fin 0 → ℝ) = 0 :=
        funext fun _ ↦ by simp [mulVec, dotProduct]
      rw [hlam_tr, he0, add_zero]
      rcases u with ⟨k, s⟩ | ⟨⟨⟩⟩
      · simp [pseudogradVec_apply, mpcCondC_def, bmStateConst_eq_zero, hR0]
      · simp [pseudogradVec_apply, mpcCondC_def, bmStateConst_eq_zero, hR0]
    · intro idx
      rcases idx with (⟨i, k, l⟩ | ⟨i, k, l⟩) |
          (⟨p, k⟩ | ⟨p, k⟩) | (⟨p, k⟩ | ⟨p, k⟩) | i <;>
        simp [WithLp.ofLp_zero, mulVec_zero, mpcCondB_def, bmStateConst_eq_zero,
          bmYMin, bmYMax, bmUMin, bmUMax, bmDuMin, bmDuMax, bmUPrev]
    · intro idx
      rcases idx with (⟨i, k, l⟩ | ⟨i, k, l⟩) |
          (⟨p, k⟩ | ⟨p, k⟩) | (⟨p, k⟩ | ⟨p, k⟩) | i <;> simp [lamSp0]
    · simp only [dotProduct, WithLp.ofLp_zero, mulVec_zero, Fintype.sum_sum_type,
        Fin.sum_univ_two, mpcCondB_def, lamSp0, zero_mul, Finset.sum_const_zero, zero_add]
      norm_num
  have hcd_vgne0 : IsVGNE
      (pseudogradMat (mpcCondQ (T := 1) bmC bmQy bmQdu 1000 bmA bmB))
      (pseudogradVec (mpcCondC (T := 1) bmC bmQy 1000 bmR bmA bmB bmX0 bmUPrev))
      (mpcCondA bmC bmA bmB)
      (mpcCondB bmA bmB bmC bmX0 bmYMin bmYMax bmUMin bmUMax bmDuMin bmDuMax bmUPrev)
      mpcCondE Fin.elim0 0 :=
    (isVGNE_iff_exists_isJointKKT _ _ _ _ _ _ 0).mpr ⟨lamSp0, Fin.elim0, hcd_kkt⟩
  obtain ⟨huniq, -⟩ := existsUnique_isVGNE_and_qp_zero_of_posDef hFs_pos
    (pseudogradVec (mpcCondC (T := 1) bmC bmQy 1000 bmR bmA bmB bmX0 bmUPrev))
    ⟨0, (isVGNE_iff.mp hcd_vgne0).1⟩
  refine ⟨bmA, bmB, bmC, bmQy, bmQdu, 1000, 1000, bmR, bmX0, bmYMin, bmYMax, bmUMin, bmUMax,
    bmDuMin, bmDuMax, bmUPrev, hsp_mon, hsp_vgne, hsp_vgne.isGNE hQsp_symm hsp_mon,
    hQcd_symm, hnonpot, hFcd_pos, hFcd_unit, hMcd_unit, huniq, hcd_vgne0,
    hcd_vgne0.isGNE hQcd_symm hcd_mon, fun lamStar hlam_feas hlam_min ↦ ?_⟩
  obtain ⟨hvgne_rec, -, hzero⟩ :=
    (lem_qp_dual_of_isEmpty (A := mpcCondA bmC bmA bmB)
      (b := mpcCondB bmA bmB bmC bmX0 bmYMin bmYMax bmUMin bmUMax bmDuMin bmDuMax bmUPrev)
      (E := mpcCondE) (e := Fin.elim0)
      (f := pseudogradVec (mpcCondC (T := 1) bmC bmQy 1000 bmR bmA bmB bmX0 bmUPrev))
      hFcd_pos.posSemidef hFcd_unit).2.2.2.1 lamStar hlam_feas hlam_min
  exact ⟨huniq.unique hvgne_rec hcd_vgne0, hzero⟩

end MPCBenchmark

end Papers.arxiv_2608_07336
