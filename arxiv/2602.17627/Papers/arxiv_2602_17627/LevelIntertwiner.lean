module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17627.Branching
public import Papers.arxiv_2602_17627.LevelMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Isometric Level-Lifting Matrix and Intertwiner $\|W_N^{\mathrm{opt}}\| = \|M_N\|$

Formalization of the level-matrix intertwiner and norm asymptotics (Section 4.1) of Lakey
(`arXiv:2602.17627v1`):
1. The isometric level-lifting matrix $J_N \in \mathbb{R}^{2^N \times (N + 1)}$ (`levelLiftMatrix`),
   column orthonormality $J_N^T J_N = I_{N+1}$, the intertwiner $W_N^{\mathrm{opt}} J_N = J_N M_N$,
   orthogonal kernel containment $\ker(J_N^T) \subseteq \ker(W_N^{\mathrm{opt}})$, and the exact
   operator-norm equality $\|W_N^{\mathrm{opt}}\| = \|M_N\|$.
2. Universal bound $\|W_N^{\mathrm{opt}}\| < 1 + \sqrt{2}/2$, asymptotic convergence
   $\|W_N^{\mathrm{opt}}\| \to 1 + \sqrt{2}/2$, strict monotonicity in $N$, and eigenvector
   $\ell^1$ correspondence.

## Main declarations

* `Papers.arxiv_2602_17627.dyadicLevelOfIdx`, `Papers.arxiv_2602_17627.levelLiftMatrix`,
  `Papers.arxiv_2602_17627.transpose_levelLiftMatrix_mul_self`,
  `Papers.arxiv_2602_17627.norm_levelLiftMatrix_mulVec`,
  `Papers.arxiv_2602_17627.standardTruncatedWH_mul_levelLiftMatrix`,
  `Papers.arxiv_2602_17627.standardTruncatedWH_mulVec_levelLiftMatrix`,
  `Papers.arxiv_2602_17627.standardTruncatedWH_mulVec_eq_zero_of_transpose_mulVec_eq_zero`,
  `Papers.arxiv_2602_17627.opNorm_standardTruncatedWH_eq_opNorm_levelMatrix`
* `Papers.arxiv_2602_17627.opNorm_standardTruncatedWH_lt`,
  `Papers.arxiv_2602_17627.tendsto_opNorm_standardTruncatedWH`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_strictMono`,
  `Papers.arxiv_2602_17627.opNorm_standardTruncatedWH_strictMono`,
  `Papers.arxiv_2602_17627.sum_levelLiftMatrix_mulVec`,
  `Papers.arxiv_2602_17627.standardTruncatedWH_eigenvector_l1Norm`

## Source correspondence

* `\label{eq:level_matrix}`, `\label{fig:optnorms}`: `dyadicLevelOfIdx`, `levelLiftMatrix`,
  `transpose_levelLiftMatrix_mul_self`, `standardTruncatedWH_mul_levelLiftMatrix`,
  `opNorm_standardTruncatedWH_eq_opNorm_levelMatrix`, `opNorm_standardTruncatedWH_lt`,
  `tendsto_opNorm_standardTruncatedWH`, `opNorm_levelMatrix_strictMono`,
  `opNorm_standardTruncatedWH_strictMono`.
* `\label{eq:level_correspondence}`: `sum_levelLiftMatrix_mulVec`,
  `standardTruncatedWH_eigenvector_l1Norm`.
-/

public section

open Filter MeasureTheory Topology WithLp
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2602_17627

private theorem two_pow_eq_add_self {N : ℕ} (hN : 1 ≤ N) :
    2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
  conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
  omega

private theorem mulVec_dotProduct_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) (y : Fin m → ℝ) : (A *ᵥ c) ⬝ᵥ y = c ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem real_mul_inv_sqrt_self {x : ℝ} (hx : 0 ≤ x) : x * (x.sqrt)⁻¹ = x.sqrt := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hs : 0 < x.sqrt := Real.sqrt_pos.mpr hpos
    apply mul_left_cancel₀ hs.ne'
    calc x.sqrt * (x * (x.sqrt)⁻¹) = x * (x.sqrt * (x.sqrt)⁻¹) := by ring
      _ = x.sqrt * x.sqrt := by rw [mul_inv_cancel₀ hs.ne', mul_one, Real.mul_self_sqrt hx]

private theorem sq_sqrt_two_inv : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

private theorem sum_fin_ite_const {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c : ℝ) :
    (∑ j : Fin n, if P j then c else 0) = ((Finset.univ.filter P).card : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private theorem toLp2_norm_sq_eq {n : ℕ} (v : Fin n → ℝ) :
    ‖toLp 2 v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private theorem opNorm_mulVec_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖toLp 2 (A *ᵥ v)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖toLp 2 v‖ ^ 2 := by
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (A.l2_opNorm_mulVec (toLp 2 v))

/-! ### Section 1: Isometric Level-Lifting Matrix and Exact Intertwiner `‖W_N^{opt}‖ = ‖M_N‖` -/

/-- Dyadic level index in `Fin (N + 1)` of a coordinate `m : Fin (2 ^ N)`:
`0 ↦ 0`, and `m ↦ ⌊log₂ m⌋ + 1` for `0 < m < 2^N`. -/
def dyadicLevelOfIdx (N : ℕ) (m : Fin (2 ^ N)) : Fin (N + 1) :=
  if hm0 : m.val = 0 then 0
  else ⟨Nat.log 2 m.val + 1, by
    have : Nat.log 2 m.val < N := by
      by_contra hge
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : N ≤ Nat.log 2 m.val)
      have := Nat.pow_log_le_self 2 hm0; omega
    omega⟩

/-- Unfolding lemma for `dyadicLevelOfIdx`. -/
theorem dyadicLevelOfIdx_def (N : ℕ) (m : Fin (2 ^ N)) :
    dyadicLevelOfIdx N m =
      if hm0 : m.val = 0 then 0
      else ⟨Nat.log 2 m.val + 1, by
        have : Nat.log 2 m.val < N := by
          by_contra hge
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : N ≤ Nat.log 2 m.val)
          have := Nat.pow_log_le_self 2 hm0; omega
        omega⟩ := by
  rw [dyadicLevelOfIdx]

/-- Index `0` lies at dyadic level `0`. -/
@[simp, grind =]
theorem dyadicLevelOfIdx_zero (N : ℕ) :
    dyadicLevelOfIdx N 0 = 0 := by
  rw [dyadicLevelOfIdx_def]; simp

/-- `dyadicLevelOfIdx N m = 0` if and only if `m.val = 0`. -/
theorem dyadicLevelOfIdx_eq_zero_iff (N : ℕ) (m : Fin (2 ^ N)) :
    dyadicLevelOfIdx N m = 0 ↔ m.val = 0 := by
  rw [dyadicLevelOfIdx_def]; split_ifs with hm0 <;> simp [hm0]

/-- For `1 ≤ k.val`, `dyadicLevelOfIdx N m = k` iff `2 ^ (k.val - 1) ≤ m.val < 2 ^ k.val`. -/
theorem dyadicLevelOfIdx_eq_iff_of_pos (N : ℕ) (m : Fin (2 ^ N)) {k : Fin (N + 1)}
    (hk : 1 ≤ k.val) :
    dyadicLevelOfIdx N m = k ↔ 2 ^ (k.val - 1) ≤ m.val ∧ m.val < 2 ^ k.val := by
  rw [dyadicLevelOfIdx_def]
  split_ifs with hm0
  · constructor
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · rintro ⟨hlo, _⟩; have := Nat.two_pow_pos (k.val - 1); omega
  · constructor
    · intro h
      have hlog : Nat.log 2 m.val = k.val - 1 := by
        have := congrArg Fin.val h; dsimp only at this; omega
      refine ⟨hlog ▸ Nat.pow_log_le_self 2 hm0, ?_⟩
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m.val
      rwa [hlog, Nat.succ_eq_add_one, Nat.sub_add_cancel hk] at hlt
    · rintro ⟨hlo, hhi⟩
      have := Nat.two_pow_pos (k.val - 1)
      have hhi' : m.val < 2 ^ (k.val - 1 + 1) := by rwa [Nat.sub_add_cancel hk]
      have hlog : Nat.log 2 m.val = k.val - 1 :=
        (Nat.log_eq_iff (by omega)).mpr ⟨hlo, hhi'⟩
      ext; dsimp only; omega

private theorem card_dyadicLevelOfIdx_eq (N : ℕ) (k : Fin (N + 1)) :
    (Finset.univ.filter fun m : Fin (2 ^ N) ↦ dyadicLevelOfIdx N m = k).card =
      levelWeight k.val := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k = 0 := Fin.ext hk0; subst hk_eq
    have hfilt : (Finset.univ.filter fun m : Fin (2 ^ N) ↦ dyadicLevelOfIdx N m = 0) =
        {⟨0, Nat.two_pow_pos N⟩} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [dyadicLevelOfIdx_eq_zero_iff, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton, Fin.val_zero, levelWeight_zero]
  · have hpow_le : 2 ^ k.val ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp k.isLt)
    have hbij : (Finset.univ.filter fun m : Fin (2 ^ N) ↦ dyadicLevelOfIdx N m = k).card =
        (Finset.Ico (2 ^ (k.val - 1)) (2 ^ k.val)).card :=
      Finset.card_bij (fun m _ ↦ m.val)
        (fun m hm ↦ Finset.mem_Ico.mpr ((dyadicLevelOfIdx_eq_iff_of_pos N m hkpos).mp
          (Finset.mem_filter.mp hm).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hpow_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (dyadicLevelOfIdx_eq_iff_of_pos N _ hkpos).mpr (Finset.mem_Ico.mp hn)⟩, rfl⟩)
    have hsub := two_pow_eq_add_self hkpos
    rw [hbij, Nat.card_Ico, levelWeight_def,
      ite_eq_right_iff.mpr (fun hk0 ↦ False.elim (Nat.ne_of_gt hkpos hk0))]
    exact Nat.sub_eq_of_eq_add hsub

/-- Isometric level-lifting matrix `J_N : Fin (2^N) × Fin (N + 1) → ℝ` with entries
`((levelWeight k.val : ℝ).sqrt)⁻¹` when `dyadicLevelOfIdx N m = k` and `0` otherwise. -/
noncomputable def levelLiftMatrix (N : ℕ) : Matrix (Fin (2 ^ N)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m k ↦
    if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0

/-- Unfolding lemma for `levelLiftMatrix`. -/
theorem levelLiftMatrix_def (N : ℕ) :
    levelLiftMatrix N = Matrix.of fun m k ↦
      if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0 := by
  rw [levelLiftMatrix]

/-- Entrywise evaluation of `levelLiftMatrix`. -/
@[simp, grind =]
theorem levelLiftMatrix_apply (N : ℕ) (m : Fin (2 ^ N)) (k : Fin (N + 1)) :
    levelLiftMatrix N m k =
      if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0 := by
  rw [levelLiftMatrix, Matrix.of_apply]

/-- Column orthonormality `J_Nᵀ * J_N = I` of the level-lifting matrix. -/
theorem transpose_levelLiftMatrix_mul_self (N : ℕ) :
    (levelLiftMatrix N)ᵀ * levelLiftMatrix N = 1 := by
  ext k l; simp only [Matrix.mul_apply, Matrix.transpose_apply, levelLiftMatrix_apply]
  by_cases hkl : k = l
  · subst hkl
    have hterm : ∀ m : Fin (2 ^ N),
        (if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0) *
          (if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0) =
          if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ))⁻¹ else 0 := fun m ↦ by
      split_ifs <;> [rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring]
    simp_rw [hterm, sum_fin_ite_const, card_dyadicLevelOfIdx_eq, Matrix.one_apply_eq]
    have hpos : (0 : ℝ) < (levelWeight k.val : ℝ) := by exact_mod_cast levelWeight_pos k.val
    exact mul_inv_cancel₀ hpos.ne'
  · rw [Matrix.one_apply_ne hkl]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with h1 h2 <;> [exact False.elim (hkl (h1.symm.trans h2)); ring; ring; ring]

/-- The level-lifting map `c ↦ J_N *ᵥ c` preserves the Euclidean `ℓ²` norm. -/
theorem norm_levelLiftMatrix_mulVec (N : ℕ) (c : Fin (N + 1) → ℝ) :
    ‖toLp 2 (levelLiftMatrix N *ᵥ c)‖ = ‖toLp 2 c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq]
  have hdot : ∑ m : Fin (2 ^ N), (levelLiftMatrix N *ᵥ c) m ^ 2 =
      (levelLiftMatrix N *ᵥ c) ⬝ᵥ (levelLiftMatrix N *ᵥ c) := Finset.sum_congr rfl fun _ _ ↦ sq _
  have hdot_c : ∑ k : Fin (N + 1), c k ^ 2 = c ⬝ᵥ c := Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [hdot, hdot_c, mulVec_dotProduct_eq, Matrix.mulVec_mulVec,
    transpose_levelLiftMatrix_mul_self, Matrix.one_mulVec]

private theorem standardTruncatedWH_eq_levelKernel (N : ℕ) (n m : Fin (2 ^ N)) :
    standardTruncatedWH N n m =
      if (dyadicLevelOfIdx N n).val + (dyadicLevelOfIdx N m).val ≤ N then
        ((2 : ℝ) ^ N)⁻¹.sqrt
      else 0 := by
  let i := (dyadicLevelOfIdx N n).val; let k := (dyadicLevelOfIdx N m).val
  have hn_lt : n.val < 2 ^ i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · simp [(dyadicLevelOfIdx_eq_zero_iff N n).mp (Fin.ext hi0)]
    · exact ((dyadicLevelOfIdx_eq_iff_of_pos N n hipos).mp rfl).2
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hm_eq : m = (0 : Fin (2 ^ N)) :=
      Fin.ext (by simp [(dyadicLevelOfIdx_eq_zero_iff N m).mp (Fin.ext hk0)])
    have hik :
        (dyadicLevelOfIdx N n).val + (dyadicLevelOfIdx N 0).val ≤ N := by
      have hiN : (dyadicLevelOfIdx N n).val ≤ N := Nat.lt_succ_iff.mp (dyadicLevelOfIdx N n).isLt
      rw [dyadicLevelOfIdx_zero, Fin.val_zero, add_zero]; exact hiN
    rw [standardTruncatedWH_apply, hm_eq, standardTruncatedExp_zero,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h n.isLt)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hik)),
      walshHadamard_apply, walshSign_def, Finset.prod_eq_one (fun _ _ ↦ by simp), mul_one]
  · obtain ⟨hm_lo, hm_hi⟩ := (dyadicLevelOfIdx_eq_iff_of_pos N m hkpos).mp rfl
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (dyadicLevelOfIdx N m).isLt
    have hexp : (standardTruncatedExp N m).val = N - k := by
      rw [standardTruncatedExp_of_pow_le hm_lo (by rwa [Nat.sub_add_cancel hkpos])]; omega
    rw [standardTruncatedWH_apply, hexp]
    by_cases hik : i + k ≤ N
    · have hn_trunc : n.val < 2 ^ (N - k) :=
        lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have hsign : walshSign N n.val m.val = 1 := by
        rw [walshSign_def]; refine Finset.prod_eq_one fun r _ ↦ ?_
        by_cases hrk : r < k
        · have hdiv : n.val / 2 ^ (N - 1 - r) = 0 := Nat.div_eq_of_lt
            (lt_of_lt_of_le hn_trunc (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hdiv]; simp
        · have hdiv : m.val / 2 ^ r = 0 := Nat.div_eq_of_lt
            (lt_of_lt_of_le hm_hi (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hdiv]; simp
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn_trunc)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hik)), walshHadamard_apply, hsign, mul_one]
    · have hipos : 1 ≤ i := by omega
      have hn_ge := ((dyadicLevelOfIdx_eq_iff_of_pos N n hipos).mp rfl).1
      have hpow : 2 ^ (N - k) ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [i] at hpow
      have hn_not : ¬ (n.val < 2 ^ (N - k)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn_not h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hik h))]

/-- Exact intertwining relation `W_N^{opt} * J_N = J_N * M_N`. -/
theorem standardTruncatedWH_mul_levelLiftMatrix (N : ℕ) :
    standardTruncatedWH N * levelLiftMatrix N = levelLiftMatrix N * levelMatrix N := by
  ext n k; let i := dyadicLevelOfIdx N n
  simp only [Matrix.mul_apply, levelLiftMatrix_apply]
  have hterm : ∀ m : Fin (2 ^ N),
      standardTruncatedWH N n m *
        (if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0) =
      if dyadicLevelOfIdx N m = k then
        (if i.val + k.val ≤ N then ((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0)
      else 0 := fun m ↦ by
    split_ifs with hmk hik
    · rw [standardTruncatedWH_eq_levelKernel, hmk, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hik))]
    · rw [standardTruncatedWH_eq_levelKernel, hmk,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hik h)), zero_mul]
    · ring
  simp_rw [hterm, sum_fin_ite_const, card_dyadicLevelOfIdx_eq]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), levelMatrix_apply]
    have hwi_nn : (0 : ℝ) ≤ levelWeight i.val := Nat.cast_nonneg _
    have hwk_nn : (0 : ℝ) ≤ levelWeight k.val := Nat.cast_nonneg _
    have hwi_pos : (0 : ℝ) < (levelWeight i.val : ℝ).sqrt := by
      have : (0 : ℝ) < (levelWeight i.val : ℝ) := by exact_mod_cast levelWeight_pos _
      positivity
    split_ifs with hik
    · calc (levelWeight k.val : ℝ) * (((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight k.val : ℝ).sqrt)⁻¹)
          = ((2 : ℝ) ^ N)⁻¹.sqrt *
              ((levelWeight k.val : ℝ) * ((levelWeight k.val : ℝ).sqrt)⁻¹) := by ring
        _ = ((2 : ℝ) ^ N)⁻¹.sqrt * (levelWeight k.val : ℝ).sqrt := by
            rw [real_mul_inv_sqrt_self hwk_nn]
        _ = (((levelWeight i.val : ℝ).sqrt)⁻¹ * (levelWeight i.val : ℝ).sqrt) *
              (((2 : ℝ) ^ N)⁻¹.sqrt * (levelWeight k.val : ℝ).sqrt) := by
            rw [inv_mul_cancel₀ hwi_pos.ne', one_mul]
        _ = ((levelWeight i.val : ℝ).sqrt)⁻¹ *
              (((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight i.val * levelWeight k.val : ℕ) : ℝ).sqrt) := by
            rw [Nat.cast_mul, Real.sqrt_mul hwi_nn]; ring
    · ring
  · intro l _ hli
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hli h.symm)), zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Vector form of the intertwiner `W_N^{opt} (J_N c) = J_N (M_N c)`. -/
theorem standardTruncatedWH_mulVec_levelLiftMatrix (N : ℕ) (c : Fin (N + 1) → ℝ) :
    standardTruncatedWH N *ᵥ (levelLiftMatrix N *ᵥ c) =
      levelLiftMatrix N *ᵥ (levelMatrix N *ᵥ c) := by
  rw [Matrix.mulVec_mulVec, standardTruncatedWH_mul_levelLiftMatrix, ← Matrix.mulVec_mulVec]

/-- Any vector orthogonal to the column space of `J_N` (`J_Nᵀ x = 0`) lies in the kernel of
`W_N^{opt}`. -/
theorem standardTruncatedWH_mulVec_eq_zero_of_transpose_mulVec_eq_zero {N : ℕ}
    {x : Fin (2 ^ N) → ℝ} (hx : (levelLiftMatrix N)ᵀ *ᵥ x = 0) :
    standardTruncatedWH N *ᵥ x = 0 := by
  ext n; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← Finset.sum_fiberwise Finset.univ (dyadicLevelOfIdx N)
    (fun m ↦ standardTruncatedWH N n m * x m)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hconst : ∀ m ∈ Finset.univ.filter (fun m : Fin (2 ^ N) ↦ dyadicLevelOfIdx N m = k),
      standardTruncatedWH N n m * x m =
        (if (dyadicLevelOfIdx N n).val + k.val ≤ N then ((2 : ℝ) ^ N)⁻¹.sqrt else 0) * x m := by
    intro m hm; rw [standardTruncatedWH_eq_levelKernel, (Finset.mem_filter.mp hm).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  have hfiber :
      ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ N) ↦ dyadicLevelOfIdx N m = k), x m = 0 := by
    have hk := congrFun hx k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, levelLiftMatrix_apply,
      Pi.zero_apply] at hk
    have hterm : ∀ m : Fin (2 ^ N),
        (if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0) * x m =
          if dyadicLevelOfIdx N m = k then
            ((levelWeight k.val : ℝ).sqrt)⁻¹ * x m else 0 := fun m ↦ by split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum] at hk
    have hwk_pos : (0 : ℝ) < (levelWeight k.val : ℝ).sqrt := by
      have : (0 : ℝ) < (levelWeight k.val : ℝ) := by exact_mod_cast levelWeight_pos _
      positivity
    exact (mul_eq_zero.mp hk).resolve_left (inv_ne_zero hwk_pos.ne')
  rw [hfiber, mul_zero]

/-- Exact Euclidean operator-norm identity `‖W_N^{opt}‖ = ‖M_N‖`. -/
theorem opNorm_standardTruncatedWH_eq_opNorm_levelMatrix (N : ℕ) :
    ‖standardTruncatedWH N‖ = ‖levelMatrix N‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (levelMatrix N)) fun x ↦ ?_
    let c : Fin (N + 1) → ℝ := (levelLiftMatrix N)ᵀ *ᵥ x.ofLp
    let y : Fin (2 ^ N) → ℝ := x.ofLp - levelLiftMatrix N *ᵥ c
    have hJy : (levelLiftMatrix N)ᵀ *ᵥ y = 0 := by
      dsimp only [y, c]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, transpose_levelLiftMatrix_mul_self,
        Matrix.one_mulVec, sub_self]
    have hWy : standardTruncatedWH N *ᵥ y = 0 :=
      standardTruncatedWH_mulVec_eq_zero_of_transpose_mulVec_eq_zero hJy
    have hWx : standardTruncatedWH N *ᵥ x.ofLp = levelLiftMatrix N *ᵥ (levelMatrix N *ᵥ c) := by
      rw [show x.ofLp = levelLiftMatrix N *ᵥ c + y from (add_sub_cancel _ _).symm,
        Matrix.mulVec_add, hWy, add_zero, standardTruncatedWH_mulVec_levelLiftMatrix]
    have hc_le : ‖toLp 2 c‖ ≤ ‖x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hx_norm_sq : ‖x‖ ^ 2 = ∑ m : Fin (2 ^ N), x.ofLp m ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [← norm_levelLiftMatrix_mulVec N c, toLp2_norm_sq_eq, hx_norm_sq]
      have hstep : ∀ m : Fin (2 ^ N),
          x.ofLp m ^ 2 = (levelLiftMatrix N *ᵥ c) m ^ 2 + y m ^ 2 +
            2 * ((levelLiftMatrix N *ᵥ c) m * y m) := fun m ↦ by
        have hm : x.ofLp m = (levelLiftMatrix N *ᵥ c) m + y m := by
          simp only [y, Pi.sub_apply, add_sub_cancel]
        rw [hm]; ring
      have hd : ∑ m : Fin (2 ^ N), (levelLiftMatrix N *ᵥ c) m * y m = 0 := by
        rw [← dotProduct, mulVec_dotProduct_eq, hJy, dotProduct_zero]
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun m : Fin (2 ^ N) ↦ y m ^ 2) (fun _ _ ↦ sq_nonneg _)]
    change ‖toLp 2 (standardTruncatedWH N *ᵥ x.ofLp)‖ ≤ ‖levelMatrix N‖ * ‖x‖
    rw [hWx, norm_levelLiftMatrix_mulVec]
    exact ((levelMatrix N).l2_opNorm_mulVec (toLp 2 c)).trans
      (mul_le_mul_of_nonneg_left hc_le (norm_nonneg (levelMatrix N)))
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (standardTruncatedWH N)) fun c ↦ ?_
    change ‖toLp 2 (levelMatrix N *ᵥ c.ofLp)‖ ≤ ‖standardTruncatedWH N‖ * ‖c‖
    rw [← norm_levelLiftMatrix_mulVec N (levelMatrix N *ᵥ c.ofLp),
      ← standardTruncatedWH_mulVec_levelLiftMatrix, ← norm_levelLiftMatrix_mulVec N c.ofLp]
    exact (standardTruncatedWH N).l2_opNorm_mulVec (toLp 2 (levelLiftMatrix N *ᵥ c.ofLp))

/-! ### Section 2: Universal Dyadic Bound, Asymptotics, Monotonicity, and Conjecture 1 -/

/-- Universal strict upper bound `‖W_N^{opt}‖ < 1 + √2 / 2` for every `N : ℕ`. -/
theorem opNorm_standardTruncatedWH_lt (N : ℕ) :
    ‖standardTruncatedWH N‖ < 1 + Real.sqrt 2 / 2 := by
  rw [opNorm_standardTruncatedWH_eq_opNorm_levelMatrix]; exact opNorm_levelMatrix_lt N

/-- Asymptotic limit `‖W_N^{opt}‖ → 1 + √2 / 2` as `N → ∞`. -/
theorem tendsto_opNorm_standardTruncatedWH :
    Filter.Tendsto (fun N ↦ ‖standardTruncatedWH N‖) Filter.atTop (nhds (1 + Real.sqrt 2 / 2)) := by
  simp_rw [opNorm_standardTruncatedWH_eq_opNorm_levelMatrix]; exact tendsto_opNorm_levelMatrix

private theorem exists_nonneg_unit_maximizer_levelMatrix (N : ℕ) :
    ∃ v : Fin (N + 1) → ℝ,
      (∀ i, 0 ≤ v i) ∧ ∑ i : Fin (N + 1), v i ^ 2 = 1 ∧
        ‖toLp 2 (levelMatrix N *ᵥ v)‖ = ‖levelMatrix N‖ := by
  let S : Set (EuclideanSpace ℝ (Fin (N + 1))) := Metric.sphere 0 1
  let T : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    ((WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin (levelMatrix N)).comp
        (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).toLinearMap)).toContinuousLinearMap
  have hT_apply : ∀ u : EuclideanSpace ℝ (Fin (N + 1)),
      T u = toLp 2 (levelMatrix N *ᵥ u.ofLp) := fun _ ↦ rfl
  have hT_norm : ‖T‖ = ‖levelMatrix N‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (levelMatrix N)) fun u ↦ ?_
      rw [hT_apply]; exact (levelMatrix N).l2_opNorm_mulVec u
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
      change ‖T u‖ ≤ ‖T‖ * ‖u‖; exact T.le_opNorm u
  obtain ⟨u₀, hu₀S, hu₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
  have hmax_eq : ‖T u₀‖ = ‖levelMatrix N‖ := by
    rw [← hT_norm]
    refine le_antisymm ((T.le_opNorm u₀).trans (by rw [hu₀_norm, mul_one])) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmem : (‖x‖⁻¹ • x) ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T u₀‖ := hu₀_max hmem
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_le_iff₀ hx_pos, mul_comm] at hle; exact hle
  let v : Fin (N + 1) → ℝ := fun i ↦ |u₀.ofLp i|
  have hv_sq : ∑ i : Fin (N + 1), v i ^ 2 = 1 := by
    have h1 := (sq_eq_sq₀ (norm_nonneg u₀) zero_le_one).mpr hu₀_norm
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [v, Real.norm_eq_abs, sq_abs] using h1
  have hv_norm : ‖toLp 2 v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [toLp2_norm_sq_eq]; simpa using hv_sq
  have hle_v : ‖T u₀‖ ≤ ‖toLp 2 (levelMatrix N *ᵥ v)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hT_apply, toLp2_norm_sq_eq, toLp2_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow_abs : |(levelMatrix N *ᵥ u₀.ofLp) i| ≤ (levelMatrix N *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, v]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (levelMatrix_nonneg N i j)])
    have hrow_nn : 0 ≤ (levelMatrix N *ᵥ v) i := by
      dsimp only [Matrix.mulVec, dotProduct, v]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (levelMatrix_nonneg N i j) (abs_nonneg _)
    nlinarith [abs_nonneg ((levelMatrix N *ᵥ u₀.ofLp) i), sq_abs ((levelMatrix N *ᵥ u₀.ofLp) i)]
  refine ⟨v, fun i ↦ abs_nonneg _, hv_sq, le_antisymm ?_ (hmax_eq ▸ hle_v)⟩
  calc ‖toLp 2 (levelMatrix N *ᵥ v)‖
      ≤ ‖levelMatrix N‖ * ‖toLp 2 v‖ := (levelMatrix N).l2_opNorm_mulVec (toLp 2 v)
    _ = ‖levelMatrix N‖ := by rw [hv_norm, mul_one]

private def padLastZero (N : ℕ) (v : Fin (N + 1) → ℝ) : Fin (N + 2) → ℝ :=
  fun m ↦ if hm : m.val < N + 1 then v ⟨m.val, hm⟩ else 0

private theorem opNorm_levelMatrix_lt_succ (N : ℕ) :
    ‖levelMatrix N‖ < ‖levelMatrix (N + 1)‖ := by
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have h1_lt : (1 : ℝ) < Real.sqrt 5 :=
      (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 5)).mp (by linarith)
    have hsq : (2 * Real.sqrt 2) ^ 2 < (1 + Real.sqrt 5) ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
    have hnum : 2 * Real.sqrt 2 < 1 + Real.sqrt 5 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
    rw [opNorm_levelMatrix_zero, opNorm_levelMatrix_one, one_lt_div (by positivity)]
    exact hnum
  · obtain ⟨v, hv_nn, hv_sq, hv_norm⟩ := exists_nonneg_unit_maximizer_levelMatrix N
    let w₀ := padLastZero N v
    have hw₀_cast : ∀ i : Fin (N + 1), w₀ i.castSucc = v i :=
      fun i ↦ by simp [w₀, padLastZero, i.isLt]
    have hw₀_last : w₀ (Fin.last (N + 1)) = 0 := by simp [w₀, padLastZero]
    have hscale : ((2 : ℝ) ^ (N + 1))⁻¹.sqrt = (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ N)⁻¹.sqrt := by
      rw [pow_succ', mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    let y₀ := levelMatrix (N + 1) *ᵥ w₀
    have hy₀_head : ∀ r : Fin 2,
        y₀ ⟨r.val, by omega⟩ = (Real.sqrt 2)⁻¹ * (levelMatrix N *ᵥ v) 0 := by
      intro r; simp only [y₀, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc, hw₀_last, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hr_le : (⟨r.val, by omega⟩ : Fin (N + 2)).val + (j.castSucc).val ≤ N + 1 := by
        have := r.isLt; have := j.isLt; simp; omega
      have hr_w : levelWeight r.val = 1 := by fin_cases r <;> simp
      have h0_le : (0 : Fin (N + 1)).val + j.val ≤ N := by
        rw [Fin.val_zero, zero_add]; exact Nat.lt_succ_iff.mp j.isLt
      rw [hw₀_cast, levelMatrix_apply, levelMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr_le)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0_le)),
        Fin.val_castSucc]
      dsimp only
      rw [hr_w, Fin.val_zero, levelWeight_zero, hscale]; ring
    have hy₀_tail :
        ∀ k : Fin N, y₀ (Fin.succ (Fin.succ k)) = (levelMatrix N *ᵥ v) (Fin.succ k) := by
      intro k; simp only [y₀, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc, hw₀_last, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw₀_cast, levelMatrix_apply, levelMatrix_apply]; congr 1
      have hiff : (Fin.succ (Fin.succ k)).val + (j.castSucc).val ≤ N + 1 ↔
          (Fin.succ k).val + j.val ≤ N := by simp; omega
      by_cases hcond : (Fin.succ k).val + j.val ≤ N
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hiff.mpr hcond))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), hscale]
        simp only [Fin.val_succ, Fin.val_castSucc, levelWeight_succ, pow_succ',
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        calc ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ N)⁻¹.sqrt) *
              (Real.sqrt 2 * ((2 : ℝ) ^ k.val).sqrt * (levelWeight j.val : ℝ).sqrt)
            = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) *
                (((2 : ℝ) ^ N)⁻¹.sqrt *
                  (((2 : ℝ) ^ k.val).sqrt * (levelWeight j.val : ℝ).sqrt)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ h2_ne, one_mul, ← Real.sqrt_mul (by positivity)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond (hiff.mp h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
    have hy₀_norm_sq : ‖toLp 2 y₀‖ ^ 2 = ‖levelMatrix N‖ ^ 2 := by
      rw [← hv_norm, toLp2_norm_sq_eq, toLp2_norm_sq_eq,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      change y₀ ⟨0, by omega⟩ ^ 2 + (y₀ ⟨1, by omega⟩ ^ 2 + ∑ x : Fin N, y₀ x.succ.succ ^ 2) = _
      rw [hy₀_head ⟨0, by omega⟩, hy₀_head ⟨1, by omega⟩]; simp only [hy₀_tail]
      calc ((Real.sqrt 2)⁻¹ * (levelMatrix N *ᵥ v) 0) ^ 2 +
            (((Real.sqrt 2)⁻¹ * (levelMatrix N *ᵥ v) 0) ^ 2 +
              ∑ x : Fin N, ((levelMatrix N *ᵥ v) x.succ) ^ 2)
          = 2 * ((Real.sqrt 2)⁻¹) ^ 2 * ((levelMatrix N *ᵥ v) 0) ^ 2 +
              ∑ x : Fin N, ((levelMatrix N *ᵥ v) x.succ) ^ 2 := by ring
        _ = ((levelMatrix N *ᵥ v) 0) ^ 2 +
              ∑ x : Fin N, ((levelMatrix N *ᵥ v) x.succ) ^ 2 := by rw [sq_sqrt_two_inv]; ring
    have hy₀_nn : ∀ m : Fin (N + 2), 0 ≤ y₀ m := fun m ↦ by
      dsimp only [y₀, Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (levelMatrix_nonneg (N + 1) _ _) ?_
      dsimp only [w₀, padLastZero]; split_ifs with hj <;> [exact hv_nn _; exact le_refl 0]
    have hy₀0_pos : 0 < y₀ 0 := by
      change 0 < y₀ ⟨0, by omega⟩; rw [hy₀_head ⟨0, by omega⟩]; refine mul_pos (by positivity) ?_
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (N + 1), v i₀ ≠ 0 := by by_contra! hall; simp [hall] at hv_sq
      have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv_nn i₀) hi₀.symm
      have hMi₀ : 0 < levelMatrix N 0 i₀ := by
        rw [levelMatrix_apply, Fin.val_zero, zero_add,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.lt_succ_iff.mp i₀.isLt)))]
        have : (0 : ℝ) < (levelWeight 0 * levelWeight i₀.val : ℕ) := by
          exact_mod_cast Nat.mul_pos (levelWeight_pos 0) (levelWeight_pos _)
        positivity
      exact lt_of_lt_of_le (mul_pos hMi₀ hvi₀)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (levelMatrix_nonneg N 0 j) (hv_nn j))
          (Finset.mem_univ i₀))
    let c : Fin (N + 2) → ℝ := fun m ↦ levelMatrix (N + 1) m (Fin.last (N + 1))
    have hc_nn : ∀ m : Fin (N + 2), 0 ≤ c m := fun m ↦ levelMatrix_nonneg (N + 1) m _
    have hc0_pos : 0 < c 0 := by
      dsimp only [c]; rw [levelMatrix_apply, Fin.val_zero, Fin.val_last, zero_add,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (le_refl _)))]
      have : (0 : ℝ) < (levelWeight 0 * levelWeight (N + 1) : ℕ) := by
        exact_mod_cast Nat.mul_pos (levelWeight_pos 0) (levelWeight_pos _)
      positivity
    have hdot_pos : 0 < y₀ ⬝ᵥ c := lt_of_lt_of_le (mul_pos hy₀0_pos hc0_pos)
      (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hy₀_nn m) (hc_nn m)) (Finset.mem_univ 0))
    let ε : ℝ := (y₀ ⬝ᵥ c) / (‖levelMatrix N‖ ^ 2 + 1)
    have hε_pos : 0 < ε := div_pos hdot_pos (by positivity)
    let w : Fin (N + 2) → ℝ := fun m ↦ w₀ m + if m = Fin.last (N + 1) then ε else 0
    have hw_norm_sq : ‖toLp 2 w‖ ^ 2 = 1 + ε ^ 2 := by
      rw [toLp2_norm_sq_eq, Fin.sum_univ_castSucc]
      have hfst : ∀ i : Fin (N + 1), w i.castSucc ^ 2 = v i ^ 2 := fun i ↦ by
        simp [w, Fin.castSucc_ne_last, hw₀_cast]
      have hlast : w (Fin.last (N + 1)) ^ 2 = ε ^ 2 := by simp [w, hw₀_last]
      simp_rw [hfst, hlast, hv_sq]
    have hMw_eq : ∀ m : Fin (N + 2), (levelMatrix (N + 1) *ᵥ w) m = y₀ m + ε * c m := fun m ↦ by
      simp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_castSucc]
      have hfst : ∑ i : Fin (N + 1), levelMatrix (N + 1) m i.castSucc * w i.castSucc = y₀ m := by
        have hy₀m : y₀ m = ∑ i : Fin (N + 1), levelMatrix (N + 1) m i.castSucc * w₀ i.castSucc := by
          simp only [y₀, Matrix.mulVec, dotProduct]
          rw [Fin.sum_univ_castSucc, hw₀_last, mul_zero, add_zero]
        rw [hy₀m]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [w, Fin.castSucc_ne_last]
      have hlast : w (Fin.last (N + 1)) = ε := by simp [w, hw₀_last]
      rw [hfst, hlast]; dsimp only [c]; ring
    have hMw_norm_sq : ‖levelMatrix N‖ ^ 2 * ‖toLp 2 w‖ ^ 2 <
        ‖toLp 2 (levelMatrix (N + 1) *ᵥ w)‖ ^ 2 := by
      rw [toLp2_norm_sq_eq (levelMatrix (N + 1) *ᵥ w)]
      simp_rw [hMw_eq]
      have hexp : ∑ m : Fin (N + 2), (y₀ m + ε * c m) ^ 2 =
          ‖toLp 2 y₀‖ ^ 2 + 2 * ε * (y₀ ⬝ᵥ c) + ε ^ 2 * ∑ m : Fin (N + 2), c m ^ 2 := by
        rw [toLp2_norm_sq_eq, dotProduct]
        have hstep : ∀ m : Fin (N + 2), (y₀ m + ε * c m) ^ 2 =
            y₀ m ^ 2 + (2 * ε) * (y₀ m * c m) + ε ^ 2 * c m ^ 2 := fun _ ↦ by ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hε_mul : ε * (‖levelMatrix N‖ ^ 2 + 1) = y₀ ⬝ᵥ c := div_mul_cancel₀ _ (by positivity)
      have hc_sq_nn : 0 ≤ ∑ m : Fin (N + 2), c m ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hexp, hy₀_norm_sq, hw_norm_sq]; nlinarith [sq_nonneg ε]
    have hsq_lt : ‖levelMatrix N‖ ^ 2 < ‖levelMatrix (N + 1)‖ ^ 2 := by
      have hw_pos : 0 < ‖toLp 2 w‖ ^ 2 := by rw [hw_norm_sq]; positivity
      have hup := opNorm_mulVec_sq_le (levelMatrix (N + 1)) w; nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- Strict monotonicity `‖M_N‖ < ‖M_{N+1}‖` of the level matrix operator norms. -/
theorem opNorm_levelMatrix_strictMono : StrictMono fun N ↦ ‖levelMatrix N‖ :=
  strictMono_nat_of_lt_succ opNorm_levelMatrix_lt_succ

/-- Strict monotonicity `‖W_N^{opt}‖ < ‖W_{N+1}^{opt}‖` of the standard truncated Walsh–Hadamard
operator norms. -/
theorem opNorm_standardTruncatedWH_strictMono : StrictMono fun N ↦ ‖standardTruncatedWH N‖ := by
  simpa only [opNorm_standardTruncatedWH_eq_opNorm_levelMatrix] using opNorm_levelMatrix_strictMono

/-- Coordinate sum of `J_N *ᵥ c` equals the weighted `ℓ¹` functional `levelVectorL1Norm N c`. -/
theorem sum_levelLiftMatrix_mulVec (N : ℕ) (c : Fin (N + 1) → ℝ) :
    ∑ m : Fin (2 ^ N), (levelLiftMatrix N *ᵥ c) m = levelVectorL1Norm N c := by
  simp only [Matrix.mulVec, dotProduct, levelLiftMatrix_apply]; rw [Finset.sum_comm]
  have hcol : ∀ k : Fin (N + 1),
      (∑ m : Fin (2 ^ N),
        (if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0) * c k) =
      (levelWeight k.val : ℝ).sqrt * c k := fun k ↦ by
    have hterm : ∀ m : Fin (2 ^ N),
        (if dyadicLevelOfIdx N m = k then ((levelWeight k.val : ℝ).sqrt)⁻¹ else 0) * c k =
          if dyadicLevelOfIdx N m = k then
            ((levelWeight k.val : ℝ).sqrt)⁻¹ * c k else 0 := fun m ↦ by split_ifs <;> ring
    simp_rw [hterm, sum_fin_ite_const, card_dyadicLevelOfIdx_eq,
      ← mul_assoc, real_mul_inv_sqrt_self (Nat.cast_nonneg _)]
  simp_rw [hcol, Fin.sum_univ_succ, Fin.val_zero, levelWeight_zero, Nat.cast_one, Real.sqrt_one,
    one_mul, levelVectorL1Norm_def]
  congr 1
  have hicc : ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) =
      ∑ i : Fin N,
        (2 : ℝ) ^ ((((i.val + 1 : ℕ) : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) (i.val + 1)) := by
    change ∑ j ∈ Finset.Ico 1 (N + 1), _ = _
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm 1 i.val]
  rw [hicc]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfin : (Fin.succ i : Fin (N + 1)) = Fin.ofNat (N + 1) (i.val + 1) :=
    Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; omega)).symm
  rw [Fin.val_succ, levelWeight_succ, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hfin]
  push_cast; ring_nf

/-- Eigenvector `ℓ¹`-norm correspondence: if `c` is an
entrywise nonnegative eigenvector of `M_N` with eigenvalue `lam`, then `J_N *ᵥ c` is an
eigenvector of `W_N^{opt}` with `ℓ¹` norm `2^{N/2} * lam * c 0`. -/
theorem standardTruncatedWH_eigenvector_l1Norm {N : ℕ} {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) (hc_nonneg : ∀ k, 0 ≤ c k) :
    ∑ m : Fin (2 ^ N), |(levelLiftMatrix N *ᵥ c) m| = (2 : ℝ) ^ ((N : ℝ) / 2) * lam * c 0 := by
  have hnonneg : ∀ m : Fin (2 ^ N), 0 ≤ (levelLiftMatrix N *ᵥ c) m := fun m ↦ by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hc_nonneg k)
    rw [levelLiftMatrix_apply]; split_ifs <;> positivity
  simp_rw [fun m ↦ abs_of_nonneg (hnonneg m)]
  rw [sum_levelLiftMatrix_mulVec, levelVectorL1Norm_eq_of_eigenvector hc]

end Papers.arxiv_2602_17627
