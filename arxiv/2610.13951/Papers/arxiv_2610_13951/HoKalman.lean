module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2610_13951.MinimalCompletion

import Mathlib.Data.Finsupp.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Finite Tomography and Ho–Kalman Realization

Formalization in Lean under standard Lean axioms of Corollary `cor:finite-tomography`, Equation
`eq:hokalman`, and Appendix A (stabilized Hankel factorization and Ho–Kalman minimal completion) of
Maxim V. Churilov, *Predictive Holonomy and Minimal Completion of Coarse Dynamics*
(`arXiv:2610.13951v1`).

## Main declarations

* `CoarseMarkovChain.exists_stabilized_blockHankel`,
  `CoarseMarkovChain.rank_blockHankel_closureRank_self`,
  `CoarseMarkovChain.blockHankel_eq_of_responseMoment_eq_le`: finite tomography stabilization and
  recovery from `S_0, ..., S_{2r+1}`.
* `CoarseMarkovChain.rank_eq_closureRank_of_blockHankel_eq_mul`,
  `CoarseMarkovChain.hoKalmanCompletion`, `CoarseMarkovChain.hoKalmanCompletion_H`,
  `CoarseMarkovChain.hoKalmanCompletion_A`, `CoarseMarkovChain.hoKalmanCompletion_B`,
  `CoarseMarkovChain.hoKalmanCompletion_isControllable`,
  `CoarseMarkovChain.hoKalmanCompletion_isObservable`,
  `CoarseMarkovChain.exists_hoKalman_factorization`: Ho–Kalman realization via Moore–Penrose
  pseudoinverses.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`):
* Sec. 5.2:
  `exists_stabilized_blockHankel`, `blockHankel_eq_of_responseMoment_eq_le`,
  `hoKalmanCompletion`.
* App. A (lines 986–1011): stabilized factorization, controllability, and observability of
  `hoKalmanCompletion`.

## Formalization Notes

None.
-/

open scoped BigOperators Matrix

public section

namespace Papers.arxiv_2610_13951
noncomputable section

attribute [local instance] RCLike.toStarOrderedRing

namespace CoarseMarkovChain
section FiniteTomography
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

private def blockProj {α : Type*} (p : ℕ) : (ℕ → (α → ℝ)) →ₗ[ℝ] (Fin p × α → ℝ) where
  toFun f x := f x.1.1 x.2; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def blockIncl {α : Type*} (q : ℕ) : (Fin q × α → ℝ) →ₗ[ℝ] (ℕ →₀ (α → ℝ)) :=
  ∑ j : Fin q, (Finsupp.lsingle (j : ℕ)).comp
    ({ toFun := fun v b ↦ v (j, b), map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin q × α → ℝ) →ₗ[ℝ] (α → ℝ))

private lemma blockIncl_apply {α : Type*} (q : ℕ) (v : Fin q × α → ℝ) :
    blockIncl q v = ∑ j : Fin q, Finsupp.single (j : ℕ) (fun b ↦ v (j, b)) := by simp [blockIncl]

private lemma blockHankel_mulVecLin_eq' (p q : ℕ) :
    (M.blockHankel p q).mulVecLin =
      (blockProj (α := α) p).comp (M.hankelOp.comp (blockIncl (α := α) q)) := by
  refine LinearMap.ext fun v ↦ funext fun ⟨i, a⟩ ↦ ?_
  simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, blockProj, blockIncl_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, hankelOp_single, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, blockHankel_apply]
  simp

private def shiftLin : (ℕ → (α → ℝ)) →ₗ[ℝ] (ℕ → (α → ℝ)) where
  toFun f i := f (i + 1); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma shiftLin_hankelOp (u : ℕ →₀ (α → ℝ)) :
    shiftLin (M.hankelOp u) = M.hankelOp (u.mapDomain Nat.succ) := by
  ext i a
  have hsum := Finsupp.sum_mapDomain_index (f := Nat.succ) (s := u)
    (h := fun j w ↦ M.memoryMoment (i + j) *ᵥ w)
    (fun _ ↦ Matrix.mulVec_zero _) (fun _ _ _ ↦ Matrix.mulVec_add _ _ _)
  simp only [shiftLin, LinearMap.coe_mk, AddHom.coe_mk, M.hankelOp_apply]
  change (∑ j ∈ u.support, M.memoryMoment (i + 1 + j) *ᵥ u j) a =
    ((u.mapDomain Nat.succ).sum fun j w ↦ M.memoryMoment (i + j) *ᵥ w) a
  rw [hsum]
  exact congrFun (Finset.sum_congr rfl fun j _ ↦ by rw [show i + 1 + j = i + (j + 1) by omega]) a

private def rangeShift : LinearMap.range M.hankelOp →ₗ[ℝ] LinearMap.range M.hankelOp :=
  (shiftLin (α := α)).restrict fun _ ⟨u, hu⟩ ↦
    ⟨u.mapDomain Nat.succ, by rw [← hu, M.shiftLin_hankelOp]⟩

private lemma rangeShift_pow_apply (x : LinearMap.range M.hankelOp) (k i : ℕ) :
    (((M.rangeShift ^ k) x : LinearMap.range M.hankelOp) : ℕ → (α → ℝ)) i =
      (x : ℕ → (α → ℝ)) (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    change (((M.rangeShift ^ k) x : LinearMap.range M.hankelOp) : ℕ → (α → ℝ)) (i + 1) = _
    rw [ih (i + 1), show i + 1 + k = i + (k + 1) by omega]

private noncomputable def ctrlSubmodule (q : ℕ) : Submodule ℝ (ℕ → (α → ℝ)) :=
  LinearMap.range (M.hankelOp.comp (blockIncl (α := α) q))

private noncomputable def obsKerSubmodule (p : ℕ) : Submodule ℝ (LinearMap.range M.hankelOp) :=
  LinearMap.ker ((blockProj (α := α) p).comp (LinearMap.range M.hankelOp).subtype)

private lemma ctrlSubmodule_eq_iSup (q : ℕ) : M.ctrlSubmodule q =
    ⨆ j : Fin q, LinearMap.range (M.hankelOp.comp (Finsupp.lsingle (j : ℕ))) := by
  refine le_antisymm ?_ (iSup_le fun j ↦ ?_)
  · rintro _ ⟨v, rfl⟩; simp only [LinearMap.comp_apply, blockIncl_apply, map_sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ⟨fun b ↦ v (j, b), rfl⟩
  · rintro _ ⟨w, rfl⟩; refine ⟨fun (y : Fin q × α) ↦ if y.1 = j then w y.2 else 0, ?_⟩
    simp only [LinearMap.comp_apply, blockIncl_apply, map_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; have h0 : (fun b ↦ if k = j then w b else 0) = 0 := by ext b; simp [hk]
      simp [h0]
    · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma ctrlSubmodule_mono : Monotone M.ctrlSubmodule := fun p q hpq ↦ by
  rw [M.ctrlSubmodule_eq_iSup p, M.ctrlSubmodule_eq_iSup q]
  exact iSup_le fun j ↦ le_iSup_of_le ⟨j.1, j.2.trans_le hpq⟩ le_rfl

private lemma shiftLin_hankelOp_single (j : ℕ) (w : α → ℝ) :
    shiftLin (M.hankelOp (Finsupp.single j w)) = M.hankelOp (Finsupp.single (j + 1) w) := by
  ext i a; change M.hankelOp (Finsupp.single j w) (i + 1) a = _
  rw [M.hankelOp_single, M.hankelOp_single, show i + 1 + j = i + (j + 1) by omega]

private lemma ctrlSubmodule_succ (k : ℕ) : M.ctrlSubmodule (k + 1) =
    M.ctrlSubmodule 1 ⊔ Submodule.map shiftLin (M.ctrlSubmodule k) := by
  rw [M.ctrlSubmodule_eq_iSup (k + 1), M.ctrlSubmodule_eq_iSup 1, M.ctrlSubmodule_eq_iSup k,
    Submodule.map_iSup]
  refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le (iSup_le fun j ↦ ?_) (iSup_le fun j ↦ ?_))
  · refine Fin.cases (le_sup_of_le_left (le_iSup_of_le 0 le_rfl)) (fun j' ↦ ?_) j
    refine le_sup_of_le_right (le_iSup_of_le j' ?_)
    rintro _ ⟨w, rfl⟩; exact ⟨_, ⟨w, rfl⟩, M.shiftLin_hankelOp_single j'.1 w⟩
  · exact le_iSup_of_le (0 : Fin (k + 1)) (by simp [Fin.eq_zero j])
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem j.succ ⟨w, (M.shiftLin_hankelOp_single j.1 w).symm⟩

private lemma ctrlSubmodule_eq_range_of_eq_succ {k : ℕ}
    (hk : M.ctrlSubmodule (k + 1) = M.ctrlSubmodule k) :
    M.ctrlSubmodule k = LinearMap.range M.hankelOp := by
  have hle : ∀ m : ℕ, M.ctrlSubmodule m ≤ M.ctrlSubmodule k := fun m ↦ by
    induction m with
    | zero => rw [M.ctrlSubmodule_eq_iSup 0, iSup_of_empty]; exact bot_le
    | succ m ih =>
      rw [M.ctrlSubmodule_succ m]
      have h1 : M.ctrlSubmodule 1 ≤ M.ctrlSubmodule k :=
        (M.ctrlSubmodule_mono (Nat.succ_pos k)).trans_eq hk
      have hshift : Submodule.map shiftLin (M.ctrlSubmodule k) ≤ M.ctrlSubmodule k :=
        (le_sup_right (a := M.ctrlSubmodule 1)
          (b := Submodule.map shiftLin (M.ctrlSubmodule k))).trans_eq
          (by rw [← M.ctrlSubmodule_succ k, hk])
      exact sup_le h1 ((Submodule.map_mono ih).trans hshift)
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨u, rfl⟩; let m : ℕ := u.support.sup (fun n : ℕ ↦ n) + 1
  refine hle m ?_; rw [M.ctrlSubmodule_eq_iSup m]
  have hu_eq : M.hankelOp u = ∑ j ∈ u.support, M.hankelOp (Finsupp.single j (u j)) := by
    conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
  rw [hu_eq]; refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hj_lt : j < m := Nat.lt_succ_of_le (@Finset.le_sup ℕ ℕ _ _ u.support (fun n : ℕ ↦ n) j hj)
  exact Submodule.mem_iSup_of_mem ⟨j, hj_lt⟩ ⟨u j, rfl⟩

private lemma ctrlSubmodule_closureRank_eq_range :
    M.ctrlSubmodule M.closureRank = LinearMap.range M.hankelOp := by
  have := M.finiteDimensional_range_hankelOp
  have hfin_ctrl : ∀ q : ℕ, FiniteDimensional ℝ ↥(M.ctrlSubmodule q) := fun q ↦
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hstep : ∀ k : ℕ, k ≤ M.closureRank → k ≤ Module.finrank ℝ (M.ctrlSubmodule k) ∨
      M.ctrlSubmodule k = LinearMap.range M.hankelOp := fun k hk ↦ by
    induction k with
    | zero => left; simp
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hk_le | hk_eq
      · by_cases heq : M.ctrlSubmodule (k + 1) = M.ctrlSubmodule k
        · right; rw [heq]; exact M.ctrlSubmodule_eq_range_of_eq_succ heq
        · left; have := hfin_ctrl (k + 1)
          have hfin := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (M.ctrlSubmodule_mono (Nat.le_add_right k 1)) (Ne.symm heq))
          omega
      · right; exact le_antisymm (LinearMap.range_comp_le_range _ _)
          (hk_eq ▸ M.ctrlSubmodule_mono (Nat.le_add_right k 1))
  rcases hstep M.closureRank le_rfl with hr_le | hr_eq
  · have hle_V : M.ctrlSubmodule M.closureRank ≤ LinearMap.range M.hankelOp :=
      LinearMap.range_comp_le_range _ _
    exact Submodule.eq_of_le_of_finrank_eq hle_V
      (le_antisymm (Submodule.finrank_mono hle_V) (M.closureRank_def ▸ hr_le))
  · exact hr_eq

private lemma obsKerSubmodule_antitone : Antitone M.obsKerSubmodule := fun _ _ hpq x hx ↦ by
  rw [obsKerSubmodule, LinearMap.mem_ker] at hx ⊢
  ext ⟨i, a⟩; exact congrFun hx (⟨i.1, i.2.trans_le hpq⟩, a)

private lemma obsKerSubmodule_eq_bot_of_eq_succ {p : ℕ}
    (hp : M.obsKerSubmodule (p + 1) = M.obsKerSubmodule p) : M.obsKerSubmodule p = ⊥ := by
  have hshift_mem : ∀ x ∈ M.obsKerSubmodule p, M.rangeShift x ∈ M.obsKerSubmodule p := by
    intro x hx; have hx1 : x ∈ M.obsKerSubmodule (p + 1) := hp ▸ hx
    rw [obsKerSubmodule, LinearMap.mem_ker] at hx1 ⊢; ext ⟨i, a⟩; exact congrFun hx1 (i.succ, a)
  rw [eq_bot_iff]; intro x hx; apply Subtype.ext; ext m a
  have hm0 : ((M.rangeShift ^ m) x : ℕ → (α → ℝ)) 0 a = 0 := by
    have hm_iter : ∀ q : ℕ,
        (∀ y ∈ M.obsKerSubmodule q, M.rangeShift y ∈ M.obsKerSubmodule q) →
        ∀ y ∈ M.obsKerSubmodule q, (M.rangeShift ^ m) y ∈ M.obsKerSubmodule q := by
      intro q hq y hy; induction m with
      | zero => simpa using hy
      | succ m ih => rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]; exact hq _ ih
    have hm1 : (M.rangeShift ^ m) x ∈ M.obsKerSubmodule 1 := by
      cases p with
      | zero => exact hm_iter 1 (fun y hy ↦ hp ▸ hshift_mem y (hp ▸ hy)) x (hp ▸ hx)
      | succ p' => exact M.obsKerSubmodule_antitone (Nat.succ_pos p') (hm_iter _ hshift_mem x hx)
    rw [obsKerSubmodule, LinearMap.mem_ker] at hm1; exact congrFun hm1 (0, a)
  simpa [M.rangeShift_pow_apply] using hm0

private lemma obsKerSubmodule_closureRank_eq_bot : M.obsKerSubmodule M.closureRank = ⊥ := by
  have := M.finiteDimensional_range_hankelOp
  have hstep : ∀ p : ℕ, p ≤ M.closureRank →
      Module.finrank ℝ (M.obsKerSubmodule p) ≤ M.closureRank - p ∨
        M.obsKerSubmodule p = ⊥ := fun p hp ↦ by
    induction p with
    | zero =>
      left; have hz : M.obsKerSubmodule 0 = ⊤ := by
        rw [obsKerSubmodule, eq_top_iff]; intro x _; rw [LinearMap.mem_ker]
        ext ⟨i, _⟩; exact Fin.elim0 i
      rw [hz, finrank_top, Nat.sub_zero, M.closureRank_def]
    | succ p ih =>
      rcases ih (Nat.le_of_succ_le hp) with hp_le | hp_eq
      · by_cases heq : M.obsKerSubmodule (p + 1) = M.obsKerSubmodule p
        · right; rw [heq]; exact M.obsKerSubmodule_eq_bot_of_eq_succ heq
        · left; have hfin := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (M.obsKerSubmodule_antitone (Nat.le_add_right p 1)) heq)
          omega
      · right; exact eq_bot_iff.mpr (hp_eq ▸ M.obsKerSubmodule_antitone (Nat.le_add_right p 1))
  rcases hstep M.closureRank le_rfl with hr_le | hr_eq
  · rw [Nat.sub_self] at hr_le; exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hr_le)
  · exact hr_eq

private lemma rank_blockHankel_eq_closureRank_of_ctrl_obs {p q : ℕ}
    (hq : M.ctrlSubmodule q = LinearMap.range M.hankelOp) (hp : M.obsKerSubmodule p = ⊥) :
    (M.blockHankel p q).rank = M.closureRank := by
  have := M.finiteDimensional_range_hankelOp
  let cMap : (Fin q × α → ℝ) →ₗ[ℝ] LinearMap.range M.hankelOp :=
    (M.hankelOp.rangeRestrict).comp (blockIncl (α := α) q)
  let oMap : LinearMap.range M.hankelOp →ₗ[ℝ] (Fin p × α → ℝ) :=
    (blockProj (α := α) p).comp (LinearMap.range M.hankelOp).subtype
  have hcomp : (M.blockHankel p q).mulVecLin = oMap.comp cMap :=
    LinearMap.ext fun v ↦ funext fun x ↦ by
      change ((M.blockHankel p q).mulVecLin v) x =
        ((blockProj (α := α) p) (M.hankelOp ((blockIncl (α := α) q) v))) x
      rw [M.blockHankel_mulVecLin_eq' p q]; rfl
  have hc_surj : LinearMap.range cMap = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ _
    obtain ⟨v, hv⟩ := show y ∈ M.ctrlSubmodule q from hq ▸ hy; exact ⟨v, Subtype.ext hv⟩
  rw [Matrix.rank, hcomp, LinearMap.range_comp, hc_surj, Submodule.map_top, closureRank_def]
  have hker := oMap.finrank_range_add_finrank_ker
  have hker_bot : LinearMap.ker oMap = ⊥ := hp
  rw [hker_bot, finrank_bot, add_zero] at hker; exact hker

/-- Existence of stabilized finite Hankel dimensions `p, q ≤ M.closureRank`. -/
theorem exists_stabilized_blockHankel :
    ∃ p q : ℕ, p ≤ M.closureRank ∧ q ≤ M.closureRank ∧
      (M.blockHankel p q).rank = M.closureRank ∧
      (M.blockHankel (p + 1) q).rank = M.closureRank ∧
      (M.blockHankel p (q + 1)).rank = M.closureRank := by
  let r := M.closureRank
  have hqr := M.ctrlSubmodule_closureRank_eq_range
  have hqr1 : M.ctrlSubmodule (r + 1) = LinearMap.range M.hankelOp :=
    le_antisymm (LinearMap.range_comp_le_range _ _) (hqr ▸ M.ctrlSubmodule_mono (Nat.le_succ r))
  have hpr := M.obsKerSubmodule_closureRank_eq_bot
  have hpr1 : M.obsKerSubmodule (r + 1) = ⊥ :=
    eq_bot_iff.mpr (hpr ▸ M.obsKerSubmodule_antitone (Nat.le_succ r))
  exact ⟨r, r, le_rfl, le_rfl, M.rank_blockHankel_eq_closureRank_of_ctrl_obs hqr hpr,
    M.rank_blockHankel_eq_closureRank_of_ctrl_obs hqr hpr1,
    M.rank_blockHankel_eq_closureRank_of_ctrl_obs hqr1 hpr⟩

/-- The square finite block Hankel matrix of size `r = M.closureRank` attains rank `r`. -/
theorem rank_blockHankel_closureRank_self :
    (M.blockHankel M.closureRank M.closureRank).rank = M.closureRank :=
  M.rank_blockHankel_eq_closureRank_of_ctrl_obs
    M.ctrlSubmodule_closureRank_eq_range M.obsKerSubmodule_closureRank_eq_bot

/-- Finite tomography recovery: matching `responseMoment n` for `n ≤ 2 * r + 1` determines
`memoryMoment k` for all `k < 2 * r`, and hence `blockHankel r r` and `blockHankelShift r r`. -/
theorem blockHankel_eq_of_responseMoment_eq_le {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (M' : CoarseMarkovChain ι' α) (r : ℕ)
    (hS : ∀ n : ℕ, n ≤ 2 * r + 1 → M'.responseMoment n = M.responseMoment n) :
    (∀ k : ℕ, k < 2 * r → M'.memoryMoment k = M.memoryMoment k) ∧
      M'.blockHankel r r = M.blockHankel r r ∧
      M'.blockHankelShift r r = M.blockHankelShift r r := by
  have hmom : ∀ k : ℕ, k < 2 * r → M'.memoryMoment k = M.memoryMoment k := fun k hk ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hK : M'.effGenK = M.effGenK := by
        rw [← M'.responseMoment_one, ← M.responseMoment_one]; exact hS 1 (by omega)
      have h1 := M'.memoryMoment_eq_tomography (n := k + 1) (Nat.succ_pos k)
      have h2 := M.memoryMoment_eq_tomography (n := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [h1, h2, hK, hS (k + 2) (by omega), hS (k + 1) (by omega)]
      have hsum : ∑ j ∈ Finset.range k, M'.memoryMoment j * M'.responseMoment (k - j) =
          ∑ j ∈ Finset.range k, M.memoryMoment j * M.responseMoment (k - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [ih j hjk (hjk.trans hk), hS (k - j) (by omega)]
      rw [hsum]
  refine ⟨hmom, ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [CoarseMarkovChain.blockHankel_apply]
    exact congrFun (congrFun (hmom ((i : ℕ) + (j : ℕ)) (by omega)) a) b
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [CoarseMarkovChain.blockHankelShift_apply]
    exact congrFun (congrFun (hmom ((i : ℕ) + (j : ℕ) + 1) (by omega)) a) b

/-- Full-column and full-row rank of any rank-`M.closureRank` factorization `H_{p,q} = O * C`. -/
theorem rank_eq_closureRank_of_blockHankel_eq_mul {p q : ℕ}
    {O : Matrix (Fin p × α) (Fin M.closureRank) ℝ}
    {C : Matrix (Fin M.closureRank) (Fin q × α) ℝ}
    (hpq : (M.blockHankel p q).rank = M.closureRank) (hOC : M.blockHankel p q = O * C) :
    O.rank = M.closureRank ∧ C.rank = M.closureRank := by
  have hO : O.rank = M.closureRank := by
    simpa [Fintype.card_fin] using
      Matrix.rank_left_factor_eq (by simpa [Fintype.card_fin] using hpq) hOC
  have hCT : Cᵀ.rank = M.closureRank := by
    simpa [Fintype.card_fin] using Matrix.rank_left_factor_eq
      (by rw [Matrix.rank_transpose, hpq, Fintype.card_fin])
      (by rw [hOC, Matrix.transpose_mul] : (M.blockHankel p q)ᵀ = Cᵀ * Oᵀ)
  exact ⟨hO, by simpa [Matrix.rank_transpose] using hCT⟩

private lemma pinv_mul_self_of_rank_eq_card {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {O : Matrix m k ℝ} (hO : O.rank = Fintype.card k) : O.pinv * O = 1 := by
  have hinj : Function.Injective O.mulVec := O.rank_eq_card_iff_mulVec_injective.mp hO
  have hunit := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective O).mpr hinj
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private lemma mul_pinv_self_of_rank_eq_card {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    {C : Matrix k n ℝ} (hC : C.rank = Fintype.card k) : C * C.pinv = 1 := by
  have hinj : Function.Injective C.vecMul := C.rank_eq_card_iff_vecMul_injective.mp hC
  have hunit := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective C).mpr hinj
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private lemma mul_pinv_mul_of_range_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    {O : Matrix m k ℝ} {X : Matrix m n ℝ}
    (h : LinearMap.range X.mulVecLin ≤ LinearMap.range O.mulVecLin) : O * O.pinv * X = X := by
  classical
  ext i j; obtain ⟨w, hw⟩ := h ⟨Pi.single j (1 : ℝ), rfl⟩
  have hmul : (O * O.pinv * X) *ᵥ Pi.single j (1 : ℝ) = X *ᵥ Pi.single j (1 : ℝ) := by
    calc (O * O.pinv * X) *ᵥ Pi.single j (1 : ℝ)
        = (O * O.pinv) *ᵥ (X *ᵥ Pi.single j (1 : ℝ)) := by rw [← Matrix.mulVec_mulVec]
      _ = (O * O.pinv) *ᵥ (O *ᵥ w) := by rw [← Matrix.mulVecLin_apply X, ← hw]; rfl
      _ = (O * O.pinv * O) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = O *ᵥ w := by rw [Matrix.mul_pinv_mul_self]
      _ = X *ᵥ Pi.single j (1 : ℝ) := hw
  have hi := congrFun hmul i; simpa [Matrix.mulVec_single, Matrix.col_apply] using hi

private lemma hoKalman_pos_dims {p q : ℕ} (hr : M.closureRank ≠ 0)
    (hpq : (M.blockHankel p q).rank = M.closureRank) : 0 < p ∧ 0 < q := by
  refine ⟨?_, ?_⟩
  · by_contra hn; have h0 := Nat.eq_zero_of_not_pos hn; subst h0
    have := Nat.eq_zero_of_le_zero (by simpa using (M.blockHankel 0 q).rank_le_card_height); omega
  · by_contra hn; have h0 := Nat.eq_zero_of_not_pos hn; subst h0
    have := Nat.eq_zero_of_le_zero (by simpa using (M.blockHankel p 0).rank_le_card_width); omega

private lemma hoKalman_intertwiner {p q : ℕ}
    {O : Matrix (Fin p × α) (Fin M.closureRank) ℝ}
    {C : Matrix (Fin M.closureRank) (Fin q × α) ℝ}
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    let S := M.minimalCompletion; let OS := S.obsMatrix p; let CS := S.ctrlMatrix q
    let T := OS.pinv * O; let Tinv := O.pinv * OS
    let H_star := O.pinv * M.blockHankelShift p q * C.pinv
    Tinv * T = 1 ∧ T * Tinv = 1 ∧ OS * T = O ∧ T * C = CS ∧ T * H_star = S.H * T := by
  intro S OS CS T Tinv H_star
  obtain ⟨hO, hC⟩ := M.rank_eq_closureRank_of_blockHankel_eq_mul hpq hOC
  have hOC_S : M.blockHankel p q = OS * CS := (S.obsMatrix_mul_ctrlMatrix p q).symm
  obtain ⟨hOS, _⟩ := M.rank_eq_closureRank_of_blockHankel_eq_mul hpq hOC_S
  have hO_left : O.pinv * O = 1 := pinv_mul_self_of_rank_eq_card (by simpa using hO)
  have hC_right : C * C.pinv = 1 := mul_pinv_self_of_rank_eq_card (by simpa using hC)
  have hOS_left : OS.pinv * OS = 1 := pinv_mul_self_of_rank_eq_card (by simpa using hOS)
  have hrange_O := Matrix.range_left_factor_eq (by simpa using hpq) hOC
  have hrange_OS := Matrix.range_left_factor_eq (by simpa using hpq) hOC_S
  have hOS_O : OS * OS.pinv * O = O := mul_pinv_mul_of_range_le (by rw [hrange_OS, hrange_O])
  have hO_OS : O * O.pinv * OS = OS := mul_pinv_mul_of_range_le (by rw [hrange_O, hrange_OS])
  have hTinvT : Tinv * T = 1 := by
    calc Tinv * T = O.pinv * (OS * OS.pinv * O) := by simp only [T, Tinv, Matrix.mul_assoc]
      _ = 1 := by rw [hOS_O, hO_left]
  have hTTinv : T * Tinv = 1 := by
    calc T * Tinv = OS.pinv * (O * O.pinv * OS) := by simp only [T, Tinv, Matrix.mul_assoc]
      _ = 1 := by rw [hO_OS, hOS_left]
  have hTC : T * C = CS := by
    calc T * C = OS.pinv * (O * C) := by simp only [T, Matrix.mul_assoc]
      _ = (OS.pinv * OS) * CS := by rw [← hOC, hOC_S]; simp only [Matrix.mul_assoc]
      _ = CS := by rw [hOS_left, Matrix.one_mul]
  have hO_shift : O * O.pinv * M.blockHankelShift p q = M.blockHankelShift p q := by
    refine mul_pinv_mul_of_range_le ?_
    have hrange_pq1 : LinearMap.range (M.blockHankel p (q + 1)).mulVecLin =
        LinearMap.range (M.blockHankel p q).mulVecLin := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_
        (by rw [← Matrix.rank, ← Matrix.rank, hpq, hpq1])).symm
      rintro _ ⟨v, rfl⟩; refine ⟨fun y ↦ if h : (y.1 : ℕ) < q then v (⟨y.1, h⟩, y.2) else 0, ?_⟩
      ext ⟨i, a⟩; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, blockHankel_apply]; rw [Fin.sum_univ_castSucc]; simp
    rw [hrange_O, ← hrange_pq1]; rintro _ ⟨v, rfl⟩
    refine ⟨fun y ↦ Fin.cases (fun _ ↦ 0) (fun j b ↦ v (j, b)) y.1 y.2, ?_⟩
    ext ⟨i, a⟩; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      blockHankelShift_apply, blockHankel_apply]
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, mul_zero, Finset.sum_const_zero, zero_add,
      Fin.cases_succ, Fin.val_succ]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (i : ℕ) + ((j : ℕ) + 1) = (i : ℕ) + (j : ℕ) + 1 by omega]
  have hshift_C : M.blockHankelShift p q * C.pinv * C = M.blockHankelShift p q := by
    have hrange_p1qT : LinearMap.range (M.blockHankel (p + 1) q)ᵀ.mulVecLin =
        LinearMap.range (M.blockHankel p q)ᵀ.mulVecLin := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ (by
        rw [← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose, Matrix.rank_transpose,
          hpq, hp1q])).symm
      rintro _ ⟨v, rfl⟩; refine ⟨fun x ↦ if h : (x.1 : ℕ) < p then v (⟨x.1, h⟩, x.2) else 0, ?_⟩
      ext ⟨j, b⟩; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fintype.sum_prod_type, blockHankel_apply]
      rw [Fin.sum_univ_castSucc]; simp
    have hCT_range := Matrix.range_left_factor_eq
      (by rw [Matrix.rank_transpose, hpq, Fintype.card_fin])
      (by rw [hOC, Matrix.transpose_mul] : (M.blockHankel p q)ᵀ = Cᵀ * Oᵀ)
    have hshiftT : LinearMap.range (M.blockHankelShift p q)ᵀ.mulVecLin ≤
        LinearMap.range Cᵀ.mulVecLin := by
      rw [hCT_range, ← hrange_p1qT]; rintro _ ⟨v, rfl⟩
      refine ⟨fun x ↦ Fin.cases (fun _ ↦ 0) (fun i a ↦ v (i, a)) x.1 x.2, ?_⟩
      ext ⟨j, b⟩; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fintype.sum_prod_type, blockHankelShift_apply, blockHankel_apply]
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_add, Fin.cases_zero, mul_zero,
        Finset.sum_const_zero, Fin.cases_succ, Fin.val_succ]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show (i : ℕ) + 1 + (j : ℕ) = (i : ℕ) + (j : ℕ) + 1 by omega]
    have hT' := congrArg Matrix.transpose (mul_pinv_mul_of_range_le hshiftT)
    simpa [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.pinv_conjTranspose, Matrix.mul_assoc] using hT'
  have hOHC : O * H_star * C = M.blockHankelShift p q := by
    calc O * H_star * C = (O * O.pinv * M.blockHankelShift p q) * C.pinv * C := by
          simp only [H_star, Matrix.mul_assoc]
      _ = M.blockHankelShift p q := by rw [hO_shift, hshift_C]
  have hTH : T * H_star = S.H * T := by
    calc T * H_star = (OS.pinv * (O * H_star * C)) * C.pinv := by
          simp only [T, Matrix.mul_assoc]; rw [hC_right, Matrix.mul_one]
      _ = (OS.pinv * (OS * S.H * CS)) * C.pinv := by
          rw [hOHC, S.obsMatrix_mul_H_mul_ctrlMatrix p q]
      _ = ((OS.pinv * OS) * S.H * T) * (C * C.pinv) := by
          rw [← hTC]; simp only [Matrix.mul_assoc]
      _ = S.H * T := by rw [hOS_left, Matrix.one_mul, hC_right, Matrix.mul_one]
  exact ⟨hTinvT, hTTinv, by simpa [T, Matrix.mul_assoc] using hOS_O, hTC, hTH⟩

private lemma similarity_pow {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] {T : Matrix κ₂ κ₁ ℝ} {H₁ : Matrix κ₁ κ₁ ℝ}
    {H₂ : Matrix κ₂ κ₂ ℝ} (hTH : T * H₁ = H₂ * T) (k : ℕ) : T * H₁ ^ k = H₂ ^ k * T := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc T * H₁ ^ (k + 1) = (T * H₁ ^ k) * H₁ := by rw [pow_succ, Matrix.mul_assoc]
      _ = H₂ ^ k * (T * H₁) := by rw [ih, Matrix.mul_assoc]
      _ = H₂ ^ (k + 1) * T := by rw [hTH, pow_succ, Matrix.mul_assoc]

private lemma hoKalman_similarity {p q : ℕ} (hr : M.closureRank ≠ 0)
    {O : Matrix (Fin p × α) (Fin M.closureRank) ℝ}
    {C : Matrix (Fin M.closureRank) (Fin q × α) ℝ}
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    let hp := (M.hoKalman_pos_dims hr hpq).1; let hq := (M.hoKalman_pos_dims hr hpq).2
    let A_star : Matrix α (Fin M.closureRank) ℝ := Matrix.of fun a k ↦ O (⟨0, hp⟩, a) k
    let H_star := O.pinv * M.blockHankelShift p q * C.pinv
    let B_star : Matrix (Fin M.closureRank) α ℝ := Matrix.of fun k b ↦ C k (⟨0, hq⟩, b)
    let S := M.minimalCompletion
    let T := (S.obsMatrix p).pinv * O; let Tinv := O.pinv * S.obsMatrix p
    Tinv * T = 1 ∧ T * Tinv = 1 ∧ S.A * T = A_star ∧ T * B_star = S.B ∧ T * H_star = S.H * T := by
  intro hp hq A_star H_star B_star S T Tinv
  obtain ⟨hTinvT, hTTinv, hOST, hTC, hTH⟩ := M.hoKalman_intertwiner hpq hp1q hpq1 hOC
  refine ⟨hTinvT, hTTinv, ?_, ?_, hTH⟩
  · ext a l; have h := congrFun (congrFun hOST (⟨0, hp⟩, a)) l
    rw [Matrix.mul_apply] at h; simp only [LinearCompletion.obsMatrix_apply, pow_zero,
      Matrix.mul_one] at h; exact h
  · ext l b; have h := congrFun (congrFun hTC l) (⟨0, hq⟩, b)
    rw [Matrix.mul_apply] at h; simp only [LinearCompletion.ctrlMatrix_apply, pow_zero,
      Matrix.one_mul] at h; exact h

private lemma hoKalman_eq_mem {p q : ℕ}
    {O : Matrix (Fin p × α) (Fin M.closureRank) ℝ}
    {C : Matrix (Fin M.closureRank) (Fin q × α) ℝ}
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    let A_star : Matrix α (Fin M.closureRank) ℝ :=
      if hp : 0 < p then Matrix.of fun a k ↦ O (⟨0, hp⟩, a) k else 0
    let H_star := O.pinv * M.blockHankelShift p q * C.pinv
    let B_star : Matrix (Fin M.closureRank) α ℝ :=
      if hq : 0 < q then Matrix.of fun k b ↦ C k (⟨0, hq⟩, b) else 0
    ∀ k : ℕ, A_star * H_star ^ k * B_star = M.memoryMoment k := by
  intro A_star H_star B_star k
  by_cases hr : M.closureRank = 0
  · have hA0 : A_star = 0 := by ext a i; exact absurd (i.isLt.trans_eq hr) (Nat.not_lt_zero _)
    have hAS0 : M.minimalCompletion.A = 0 := by
      ext a i; exact absurd (i.isLt.trans_eq hr) (Nat.not_lt_zero _)
    rw [hA0, Matrix.zero_mul, Matrix.zero_mul, ← M.minimalCompletion.memoryMoment_eq k, hAS0,
      Matrix.zero_mul, Matrix.zero_mul]
  · obtain ⟨hp, hq⟩ := M.hoKalman_pos_dims hr hpq
    obtain ⟨_, _, hSA, hSB, hTH⟩ := M.hoKalman_similarity hr hpq hp1q hpq1 hOC
    let S := M.minimalCompletion; let T := (S.obsMatrix p).pinv * O
    have hA_eq : A_star = S.A * T := by simpa [A_star, hp] using hSA.symm
    have hB_eq : T * B_star = S.B := by simpa [B_star, hq] using hSB
    calc A_star * H_star ^ k * B_star
        = S.A * (T * H_star ^ k) * B_star := by rw [hA_eq]; simp only [S, T, Matrix.mul_assoc]
      _ = S.A * S.H ^ k * (T * B_star) := by
          rw [similarity_pow hTH k]; simp only [S, T, Matrix.mul_assoc]
      _ = M.memoryMoment k := by rw [hB_eq, S.memoryMoment_eq k]

/-- **Ho–Kalman minimal completion** constructed from any stabilized block Hankel factorization
`H_{p,q} = O * C`. -/
def hoKalmanCompletion {p q : ℕ}
    (O : Matrix (Fin p × α) (Fin M.closureRank) ℝ)
    (C : Matrix (Fin M.closureRank) (Fin q × α) ℝ)
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    LinearCompletion M (Fin M.closureRank) where
  A := if hp : 0 < p then Matrix.of fun a k ↦ O (⟨0, hp⟩, a) k else 0
  H := O.pinv * M.blockHankelShift p q * C.pinv
  B := if hq : 0 < q then Matrix.of fun k b ↦ C k (⟨0, hq⟩, b) else 0
  reproduces :=
    (LinearCompletion.reproduces_iff_memoryMoment_eq _ _ _).mpr
      (M.hoKalman_eq_mem hpq hp1q hpq1 hOC)

/-- Hidden generator of `hoKalmanCompletion`. -/
@[simp] theorem hoKalmanCompletion_H {p q : ℕ}
    (O : Matrix (Fin p × α) (Fin M.closureRank) ℝ)
    (C : Matrix (Fin M.closureRank) (Fin q × α) ℝ)
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    (M.hoKalmanCompletion O C hpq hp1q hpq1 hOC).H =
      O.pinv * M.blockHankelShift p q * C.pinv := by rfl

/-- When `0 < p`, the readout matrix `A` of `hoKalmanCompletion` is the first block row of `O`. -/
theorem hoKalmanCompletion_A {p q : ℕ} (hp : 0 < p)
    (O : Matrix (Fin p × α) (Fin M.closureRank) ℝ)
    (C : Matrix (Fin M.closureRank) (Fin q × α) ℝ)
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    (M.hoKalmanCompletion O C hpq hp1q hpq1 hOC).A =
      Matrix.of fun a k ↦ O (⟨0, hp⟩, a) k := by simp [hoKalmanCompletion, hp]

/-- When `0 < q`, the input matrix `B` of `hoKalmanCompletion` is the first block column of `C`. -/
theorem hoKalmanCompletion_B {p q : ℕ} (hq : 0 < q)
    (O : Matrix (Fin p × α) (Fin M.closureRank) ℝ)
    (C : Matrix (Fin M.closureRank) (Fin q × α) ℝ)
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    (M.hoKalmanCompletion O C hpq hp1q hpq1 hOC).B =
      Matrix.of fun k b ↦ C k (⟨0, hq⟩, b) := by simp [hoKalmanCompletion, hq]

/-- The Ho–Kalman completion is controllable. -/
theorem hoKalmanCompletion_isControllable {p q : ℕ}
    (O : Matrix (Fin p × α) (Fin M.closureRank) ℝ)
    (C : Matrix (Fin M.closureRank) (Fin q × α) ℝ)
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    (M.hoKalmanCompletion O C hpq hp1q hpq1 hOC).IsControllable := by
  let HK := M.hoKalmanCompletion O C hpq hp1q hpq1 hOC
  rw [LinearCompletion.isControllable_iff, eq_top_iff]; intro x _
  by_cases hr : M.closureRank = 0
  · have : x = 0 := by ext i; exact absurd (i.isLt.trans_eq hr) (Nat.not_lt_zero _)
    subst this; exact Submodule.zero_mem _
  · obtain ⟨_, hq⟩ := M.hoKalman_pos_dims hr hpq
    obtain ⟨hTinvT, _, _, hSB, hTH⟩ := M.hoKalman_similarity hr hpq hp1q hpq1 hOC
    let S := M.minimalCompletion; let T := (S.obsMatrix p).pinv * O
    let Tinv := O.pinv * S.obsMatrix p
    have hSB' : T * HK.B = S.B := by simpa [HK, hoKalmanCompletion, hq] using hSB
    have hTH_pow : ∀ k : ℕ, T * HK.H ^ k * HK.B = S.H ^ k * S.B := fun k ↦ by
      have hTH' : T * HK.H = S.H * T := hTH; rw [similarity_pow hTH' k, Matrix.mul_assoc, hSB']
    have hTx : T *ᵥ x ∈ ⨆ k : ℕ, LinearMap.range (S.H ^ k * S.B).mulVecLin := by
      have hcont := M.minimalCompletion_isControllable
      rw [LinearCompletion.isControllable_iff] at hcont
      rw [hcont]; exact Submodule.mem_top
    rw [show x = Tinv *ᵥ (T *ᵥ x) by rw [Matrix.mulVec_mulVec, hTinvT, Matrix.one_mulVec]]
    exact Submodule.iSup_induction (p := fun k : ℕ ↦ LinearMap.range (S.H ^ k * S.B).mulVecLin)
      (motive := fun y ↦ Tinv *ᵥ y ∈ ⨆ k : ℕ, LinearMap.range (HK.H ^ k * HK.B).mulVecLin) hTx
      (fun k _ ⟨v, hv⟩ ↦ Submodule.mem_iSup_of_mem k ⟨v, by
        rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hTH_pow k,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul]⟩)
      (by rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _)
      (fun _ _ hy₁ hy₂ ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hy₁ hy₂)

/-- The Ho–Kalman completion is observable. -/
theorem hoKalmanCompletion_isObservable {p q : ℕ}
    (O : Matrix (Fin p × α) (Fin M.closureRank) ℝ)
    (C : Matrix (Fin M.closureRank) (Fin q × α) ℝ)
    (hpq : (M.blockHankel p q).rank = M.closureRank)
    (hp1q : (M.blockHankel (p + 1) q).rank = M.closureRank)
    (hpq1 : (M.blockHankel p (q + 1)).rank = M.closureRank)
    (hOC : M.blockHankel p q = O * C) :
    (M.hoKalmanCompletion O C hpq hp1q hpq1 hOC).IsObservable := by
  let HK := M.hoKalmanCompletion O C hpq hp1q hpq1 hOC
  rw [LinearCompletion.isObservable_iff, eq_bot_iff]; intro x hx
  by_cases hr : M.closureRank = 0
  · ext i; exact absurd (i.isLt.trans_eq hr) (Nat.not_lt_zero _)
  · obtain ⟨hp, _⟩ := M.hoKalman_pos_dims hr hpq
    obtain ⟨hTinvT, _, hSA, _, hTH⟩ := M.hoKalman_similarity hr hpq hp1q hpq1 hOC
    let S := M.minimalCompletion; let T := (S.obsMatrix p).pinv * O
    have hSA' : S.A * T = HK.A := by simpa [HK, hoKalmanCompletion, hp] using hSA
    have hTx_ker : T *ᵥ x ∈ ⨅ k : ℕ, LinearMap.ker (S.A * S.H ^ k).mulVecLin := by
      rw [Submodule.mem_iInf] at hx ⊢; intro k
      have hTH' : T * HK.H = S.H * T := hTH
      have hmul : (S.A * S.H ^ k) * T = HK.A * HK.H ^ k := by
        rw [Matrix.mul_assoc, ← similarity_pow hTH' k, ← Matrix.mul_assoc, hSA']
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul]; exact hx k
    have hobs := M.minimalCompletion_isObservable
    rw [LinearCompletion.isObservable_iff] at hobs
    rw [hobs, Submodule.mem_bot] at hTx_ker
    calc x = (O.pinv * S.obsMatrix p) *ᵥ (T *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, hTinvT, Matrix.one_mulVec]
      _ = 0 := by rw [hTx_ker, Matrix.mulVec_zero]

/-- Existence of a full-rank factorization at the square stabilized size `p = q = M.closureRank`. -/
theorem exists_hoKalman_factorization :
    ∃ (O : Matrix (Fin M.closureRank × α) (Fin M.closureRank) ℝ)
      (C : Matrix (Fin M.closureRank) (Fin M.closureRank × α) ℝ),
      M.blockHankel M.closureRank M.closureRank = O * C := by
  obtain ⟨O₀, C₀, hOC₀⟩ := (M.blockHankel M.closureRank M.closureRank).exists_eq_mul_fin_rank
  let e : Fin (M.blockHankel M.closureRank M.closureRank).rank ≃ Fin M.closureRank :=
    finCongr M.rank_blockHankel_closureRank_self
  exact ⟨O₀.submatrix id e.symm, C₀.submatrix e.symm id,
    by simpa [Matrix.submatrix_mul_equiv] using hOC₀⟩

end FiniteTomography
end CoarseMarkovChain

end
end Papers.arxiv_2610_13951
