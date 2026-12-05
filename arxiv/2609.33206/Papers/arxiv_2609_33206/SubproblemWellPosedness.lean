module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.InverseNormBound
public import Papers.arxiv_2609_33206.JacobianConditioning

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Subproblem Well-Posedness and Uniform Global/Local KKT Bounds

Establishes local reduced-Hessian coercivity for $\mu \ge \bar{\mu}$ and uniform Euclidean
operator-norm and inverse operator-norm bounds for the global and local saddle-point KKT matrices
for Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive, Parallel, and Inexact Newton Method
for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`), Section 4.1, proved under
standard Lean axioms.

## Main declarations

- `local_reducedHessianLowerBound`
- `psiUpperBound`, `upsilonUpperBound`, `globalKKTInvBound`, `localKKTInvBound`
- `isUnit_globalKKT`, `l2_opNorm_globalKKT_le`, `l2_opNorm_globalKKT_pos`,
  `l2_opNorm_inv_globalKKT_le_seven_twentieths_psi`, `psiConst_le_psiUpperBound`,
  `upsilonConst_le_upsilonUpperBound`, `l2_opNorm_inv_globalKKT_le`
- `isUnit_localKKT`, `l2_opNorm_localKKT_le`, `l2_opNorm_inv_localKKT_le`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) : ‖M.transpose‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-! ### 2. Local Reduced-Hessian Coercivity for `μ ≥ muBar` (naFOTD Lemma 4.2 & Corollary 4.1) -/

section LocalCoercivity

private lemma sum_geom_even_pow_le {Υ_U : ℝ} (hΥ : 2 ≤ Υ_U) (d : ℕ) :
    ∑ j : Fin d, Υ_U ^ (2 * (j.val + 1)) ≤ (4 / 3 : ℝ) * Υ_U ^ (2 * d) := by
  induction d with
  | zero => simp; norm_num
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have h4 : (4 : ℝ) ≤ Υ_U ^ 2 := by nlinarith
    have hpow : Υ_U ^ (2 * (d + 1)) = Υ_U ^ (2 * d) * Υ_U ^ 2 := by rw [mul_add, mul_one, pow_add]
    have hnn : 0 ≤ Υ_U ^ (2 * d) := by positivity
    simp only [Fin.val_castSucc, Fin.val_last]; nlinarith

private lemma stage_quad_zero_ctrl {n_x n_u : ℕ}
    (S : Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) (x : EuclideanSpace ℝ (Fin n_x)) :
    let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
    let Q : Matrix (Fin n_x) (Fin n_x) ℝ := Matrix.of fun r c ↦ S (Sum.inl r) (Sum.inl c)
    ⟪zu, S.toEuclideanLin zu⟫_ℝ = ⟪x, Q.toEuclideanLin x⟫_ℝ := by
  intro zu Q
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type]
  have h2 : ∑ j : Fin n_u,
      (S.toEuclideanLin zu).ofLp (Sum.inr j) * zu.ofLp (Sum.inr j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [zu]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (· * x.ofLp r) ?_
  change (S.mulVec zu.ofLp) (Sum.inl r) = (Q.mulVec x.ofLp) r
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zu, Q]

private lemma stage_quad_excess_le {n_x n_u : ℕ}
    {S : Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ} {Υ_U : ℝ}
    (hS : ‖S‖ ≤ Υ_U) (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) := WithLp.toLp 2 (Sum.elim x.ofLp u.ofLp)
    let Q : Matrix (Fin n_x) (Fin n_x) ℝ := Matrix.of fun r c ↦ S (Sum.inl r) (Sum.inl c)
    ⟪zu, S.toEuclideanLin zu⟫_ℝ ≤ ⟪x, Q.toEuclideanLin x⟫_ℝ + Υ_U * (‖x‖ ^ 2 + 2 * ‖u‖ ^ 2) := by
  intro zu Q
  let z₁ : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  let z₂ : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) := WithLp.toLp 2 (Sum.elim 0 u.ofLp)
  have hzu : zu = z₁ + z₂ := by ext c; rcases c with j | j <;> simp [zu, z₁, z₂]
  have hz₁ : ‖z₁‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [z₁, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  have hz₂ : ‖z₂‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [z₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  have hbil : ∀ a b, ⟪a, S.toEuclideanLin b⟫_ℝ ≤ Υ_U * (‖a‖ * ‖b‖) := fun a b ↦
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le S b).trans
        (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
  have h12 := hbil z₁ z₂; rw [hz₁, hz₂] at h12
  have h21 := hbil z₂ z₁; rw [hz₁, hz₂] at h21
  have h22 := hbil z₂ z₂; rw [hz₂] at h22
  have hΥ_nn : 0 ≤ Υ_U := (norm_nonneg S).trans hS
  rw [hzu, map_add, inner_add_left, inner_add_right, inner_add_right, stage_quad_zero_ctrl S x]
  nlinarith [sq_nonneg (‖x‖ - ‖u‖)]

private lemma local_quad_eq_sum_stages {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u)
    (v : EuclideanSpace ℝ (PrimalIdx (P.windowLen i b) n_x n_u)) :
    ⟪v, (localModifiedHessian P i b μ B).toEuclideanLin v⟫_ℝ =
      (∑ k : Fin (P.windowLen i b), ⟪stagePrimal v k,
        (B.stage ⟨P.windowStart i b + k.val, by
          have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b
          omega⟩).toEuclideanLin
          (stagePrimal v k)⟫_ℝ) +
      if hlt : P.windowEnd i b < N then
        ⟪primalState v (Fin.last (P.windowLen i b)),
          (Matrix.of fun r c : Fin n_x ↦
            B.stage ⟨P.windowEnd i b, hlt⟩ (Sum.inl r) (Sum.inl c)).toEuclideanLin
              (primalState v (Fin.last (P.windowLen i b)))⟫_ℝ +
          μ * ‖primalState v (Fin.last (P.windowLen i b))‖ ^ 2
      else
        ⟪primalState v (Fin.last (P.windowLen i b)),
          B.term.toEuclideanLin (primalState v (Fin.last (P.windowLen i b)))⟫_ℝ := by
  rw [localModifiedHessian_def, inner_blockDiagHessian_eq]
  congr 1
  · simp [localStageHessianBlocks_stage]
  · rw [localStageHessianBlocks_term]
    split_ifs with hlt
    · rw [Matrix.toEuclideanLin, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
    · rfl

private lemma extend_local_ker_tail {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (Aglob : Fin N → Matrix (Fin n_x) (Fin n_x) ℝ)
    (Bglob : Fin N → Matrix (Fin n_x) (Fin n_u) ℝ)
    (B : StageHessianBlocks N n_x n_u)
    (vLoc : EuclideanSpace ℝ (PrimalIdx (P.windowLen i b) n_x n_u))
    (hloc0 : primalState vLoc 0 = 0)
    (hloc_step : ∀ k : Fin (P.windowLen i b),
      have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b
      primalState vLoc k.succ =
        (Aglob ⟨P.windowStart i b + k.val, by omega⟩).toEuclideanLin (primalState vLoc k.castSucc) +
        (Bglob ⟨P.windowStart i b + k.val, by omega⟩).toEuclideanLin (primalCtrl vLoc k))
    (xTail : Fin (N - P.windowEnd i b + 1) → EuclideanSpace ℝ (Fin n_x))
    (uTail : Fin (N - P.windowEnd i b) → EuclideanSpace ℝ (Fin n_u))
    (hx0 : xTail 0 = primalState vLoc (Fin.last (P.windowLen i b)))
    (hstep : ∀ d : Fin (N - P.windowEnd i b),
      xTail d.succ =
        (Aglob ⟨P.windowEnd i b + d.val, by have := P.windowEnd_le i b; omega⟩).toEuclideanLin
          (xTail d.castSucc) +
        (Bglob ⟨P.windowEnd i b + d.val, by have := P.windowEnd_le i b; omega⟩).toEuclideanLin
          (uTail d)) :
    ∃ vGlob : EuclideanSpace ℝ (PrimalIdx N n_x n_u),
      (dynamicsJacobian Aglob Bglob).toEuclideanLin vGlob = 0 ∧ ‖vLoc‖ ^ 2 ≤ ‖vGlob‖ ^ 2 ∧
      ⟪vGlob, (blockDiagHessian B).toEuclideanLin vGlob⟫_ℝ =
        (∑ k : Fin (P.windowLen i b), ⟪stagePrimal vLoc k,
            (B.stage ⟨P.windowStart i b + k.val, by
              have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b
              omega⟩).toEuclideanLin (stagePrimal vLoc k)⟫_ℝ) +
        (∑ d : Fin (N - P.windowEnd i b),
            let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
              WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
            ⟪zu, (B.stage ⟨P.windowEnd i b + d.val, by
              have := P.windowEnd_le i b; omega⟩).toEuclideanLin zu⟫_ℝ) +
        ⟪xTail (Fin.last (N - P.windowEnd i b)),
          B.term.toEuclideanLin (xTail (Fin.last (N - P.windowEnd i b)))⟫_ℝ := by
  have hlen := P.windowStart_add_windowLen i b; have hm₂_le := P.windowEnd_le i b
  let m₁ := P.windowStart i b; let m₂ := P.windowEnd i b; let L := P.windowLen i b
  let vGlob : EuclideanSpace ℝ (PrimalIdx N n_x n_u) := primalOf
    (fun k : Fin (N + 1) ↦ if h1 : k.val < m₁ then 0
      else if h2 : k.val ≤ m₂ then primalState vLoc ⟨k.val - m₁, by omega⟩
      else xTail ⟨k.val - m₂, by omega⟩)
    (fun k : Fin N ↦ if h1 : k.val < m₁ then 0
      else if h2 : k.val < m₂ then primalCtrl vLoc ⟨k.val - m₁, by omega⟩
      else uTail ⟨k.val - m₂, by omega⟩)
  refine ⟨vGlob, ?_, ?_, ?_⟩
  · ext ⟨k, jr⟩; rw [← dualStage_ofLp]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [dualStage_dynamicsJacobian_zero]
      by_cases h1 : 0 < m₁ <;> simp [vGlob, h1, hloc0]
    · rw [dualStage_dynamicsJacobian_succ]
      suffices hEq : primalState vGlob j.succ =
          (Aglob j).toEuclideanLin (primalState vGlob j.castSucc) +
          (Bglob j).toEuclideanLin (primalCtrl vGlob j) by
        rw [hEq, add_sub_cancel_left, sub_self]; simp
      simp only [vGlob, primalState_primalOf, primalCtrl_primalOf, Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : j.val < m₁
      · by_cases h1s : j.val + 1 < m₁
        · simp [h1, h1s]
        · have hle2 : j.val + 1 ≤ m₂ := by omega
          simp only [h1, h1s, hle2, ↓reduceDIte, map_zero, add_zero]
          rw [show (⟨j.val + 1 - m₁, by omega⟩ : Fin (L + 1)) = 0 from Fin.ext (by simp; omega),
            hloc0]
      · by_cases h2 : j.val < m₂
        · have h1s : ¬ (j.val + 1 < m₁) := by omega
          have hle2 : j.val + 1 ≤ m₂ := by omega
          have hjle : j.val ≤ m₂ := by omega
          simp only [h1, h1s, h2, hle2, hjle, ↓reduceDIte]
          let kl : Fin L := ⟨j.val - m₁, by omega⟩
          rw [show (⟨j.val + 1 - m₁, by omega⟩ : Fin (L + 1)) = kl.succ from
                Fin.ext (by simp [kl]; omega),
              show (⟨j.val - m₁, by omega⟩ : Fin (L + 1)) = kl.castSucc from Fin.ext rfl,
              show (⟨j.val - m₁, by omega⟩ : Fin L) = kl from rfl,
              show j = ⟨m₁ + kl.val, by omega⟩ from Fin.ext (by simp [kl]; omega)]
          exact hloc_step kl
        · have h1s : ¬ (j.val + 1 < m₁) := by omega
          have hle2 : ¬ (j.val + 1 ≤ m₂) := by omega
          let dt : Fin (N - m₂) := ⟨j.val - m₂, by omega⟩
          have hcur : (if h : j.val ≤ m₂ then primalState vLoc ⟨j.val - m₁, by omega⟩
              else xTail ⟨j.val - m₂, by omega⟩) = xTail dt.castSucc := by
            split_ifs with hjeq
            · rw [show dt.castSucc = 0 from Fin.ext (by simp [dt]; omega), hx0,
                show (⟨j.val - m₁, by omega⟩ : Fin (L + 1)) = Fin.last L from
                  Fin.ext (by simp; omega)]
            · rfl
          simp only [h1, h1s, h2, hle2, ↓reduceDIte]
          rw [show (⟨j.val + 1 - m₂, by omega⟩ : Fin (N - m₂ + 1)) = dt.succ from
                Fin.ext (by simp [dt]; omega), hcur,
              show (⟨j.val - m₂, by omega⟩ : Fin (N - m₂)) = dt from rfl,
              show j = ⟨m₂ + dt.val, by omega⟩ from Fin.ext (by simp [dt]; omega)]
          exact hstep dt
  · rw [norm_sq_primal, norm_sq_primal]
    refine add_le_add ?_ ?_
    · let emb : Fin (L + 1) → Fin (N + 1) := fun k ↦ ⟨m₁ + k.val, by omega⟩
      rw [show ∑ k : Fin (L + 1), ‖primalState vLoc k‖ ^ 2 =
          ∑ k ∈ Finset.univ.image emb, ‖primalState vGlob k‖ ^ 2 by
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp [emb] at this; omega))]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have h1 : ¬ (m₁ + k.val < m₁) := by omega
          have h2 : m₁ + k.val ≤ m₂ := by omega
          simp [vGlob, emb, h1, h2]]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    · let emb : Fin L → Fin N := fun k ↦ ⟨m₁ + k.val, by omega⟩
      rw [show ∑ k : Fin L, ‖primalCtrl vLoc k‖ ^ 2 =
          ∑ k ∈ Finset.univ.image emb, ‖primalCtrl vGlob k‖ ^ 2 by
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp [emb] at this; omega))]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have h1 : ¬ (m₁ + k.val < m₁) := by omega
          have h2 : m₁ + k.val < m₂ := by omega
          simp [vGlob, emb, h1, h2]]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  · rw [inner_blockDiagHessian_eq]
    have hterm : primalState vGlob (Fin.last N) = xTail (Fin.last (N - m₂)) := by
      have h1 : ¬ (N < m₁) := by omega
      simp only [vGlob, primalState_primalOf, Fin.val_last, h1, ↓reduceDIte]
      split_ifs with h2
      · rw [show (⟨N - m₁, by omega⟩ : Fin (L + 1)) = Fin.last L from Fin.ext (by simp; omega),
          show Fin.last (N - m₂) = 0 from Fin.ext (by simp; omega), hx0]
      · rfl
    rw [hterm]; congr 1
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin N ↦ m₁ ≤ k.val ∧ k.val < m₂)
        (Finset.univ.filter fun k : Fin N ↦ m₂ ≤ k.val) :=
      Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
    have hsplit : (∑ k : Fin N,
        ⟪stagePrimal vGlob k, (B.stage k).toEuclideanLin (stagePrimal vGlob k)⟫_ℝ) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m₁ ≤ k.val ∧ k.val < m₂),
          ⟪stagePrimal vGlob k, (B.stage k).toEuclideanLin (stagePrimal vGlob k)⟫_ℝ) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m₂ ≤ k.val),
          ⟪stagePrimal vGlob k, (B.stage k).toEuclideanLin (stagePrimal vGlob k)⟫_ℝ) := by
      rw [← Finset.sum_union hdisj]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
      have hlt1 : k.val < m₁ := by omega
      have h0 : stagePrimal vGlob k = 0 := by ext c; rcases c with j | j <;> simp [vGlob, hlt1]
      rw [h0, map_zero, inner_zero_left]
    rw [hsplit]; congr 1
    · symm
      refine Finset.sum_nbij (fun l : Fin L ↦ (⟨m₁ + l.val, by omega⟩ : Fin N))
        (fun l _ ↦ by simp; omega)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.val - m₁, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp; omega)⟩)
        fun l _ ↦ ?_
      have hsp : stagePrimal vGlob ⟨m₁ + l.val, by omega⟩ = stagePrimal vLoc l := by
        ext c; have h1 : ¬ (m₁ + l.val < m₁) := by omega
        have h2 : m₁ + l.val ≤ m₂ := by omega
        have h3 : m₁ + l.val < m₂ := by omega
        rcases c with j | j
        · simp only [stagePrimal_ofLp_inl, vGlob, primalState_primalOf, Fin.val_castSucc, h1, h2,
            ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
        · simp [vGlob, h1, h3]
      rw [hsp]
    · symm
      refine Finset.sum_nbij (fun d : Fin (N - m₂) ↦ (⟨m₂ + d.val, by omega⟩ : Fin N))
        (fun _ _ ↦ by simp)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.val - m₂, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp; omega)⟩)
        fun d _ ↦ ?_
      have hsp : stagePrimal vGlob ⟨m₂ + d.val, by omega⟩ = WithLp.toLp 2
          (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp) := by
        ext c
        have h1 : ¬ (m₂ + d.val < m₁) := by omega
        have h3 : ¬ (m₂ + d.val < m₂) := by omega
        rcases c with j | j
        · simp only [stagePrimal_ofLp_inl, vGlob, primalState_primalOf, Fin.val_castSucc, h1,
            ↓reduceDIte, Sum.elim_inl]
          split_ifs with h2
          · rw [show (⟨m₂ + d.val - m₁, by omega⟩ : Fin (L + 1)) = Fin.last L from
                  Fin.ext (by simp; omega),
                show d.castSucc = 0 from Fin.ext (by simp; omega), hx0]
          · simp only [Nat.add_sub_cancel_left]; rfl
        · simp [vGlob, h1, h3]
      rw [hsp]

private lemma local_tail_ctrl_bound {N n_x n_u : ℕ}
    (Aglob : Fin N → Matrix (Fin n_x) (Fin n_x) ℝ)
    (Bglob : Fin N → Matrix (Fin n_x) (Fin n_u) ℝ)
    (B : StageHessianBlocks N n_x n_u) {γ_C Υ_U : ℝ} {t_C m₂ t : ℕ}
    (hγ0 : 0 < γ_C) (hγ1 : γ_C ≤ 1) (hΥ : 2 ≤ Υ_U)
    (hB : ∀ k : Fin N, ‖B.stage k‖ ≤ Υ_U ∧ ‖Aglob k‖ ≤ Υ_U ∧ ‖Bglob k‖ ≤ Υ_U)
    (hm₂_lt : m₂ < N) (ht_ge : 1 ≤ t) (ht_le : t ≤ t_C) (hmt : m₂ + t ≤ N)
    (hctrl : ∀ y : EuclideanSpace ℝ (Fin n_x), γ_C * ‖y‖ ^ 2 ≤
      ⟪y, (controllabilityMatrix Aglob Bglob m₂ t hmt *
        (controllabilityMatrix Aglob Bglob m₂ t hmt).transpose).toEuclideanLin y⟫_ℝ)
    (p : EuclideanSpace ℝ (Fin n_x)) :
    ∃ (xTail : Fin (N - m₂ + 1) → EuclideanSpace ℝ (Fin n_x))
      (uTail : Fin (N - m₂) → EuclideanSpace ℝ (Fin n_u)),
      xTail 0 = p ∧
      (∀ d : Fin (N - m₂), xTail d.succ =
        (Aglob ⟨m₂ + d.val, by omega⟩).toEuclideanLin (xTail d.castSucc) +
        (Bglob ⟨m₂ + d.val, by omega⟩).toEuclideanLin (uTail d)) ∧
      (∑ d : Fin (N - m₂),
        let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
        ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) +
      ⟪xTail (Fin.last (N - m₂)), B.term.toEuclideanLin (xTail (Fin.last (N - m₂)))⟫_ℝ ≤
      ⟪p, (Matrix.of fun r c : Fin n_x ↦
        B.stage ⟨m₂, hm₂_lt⟩ (Sum.inl r) (Sum.inl c)).toEuclideanLin p⟫_ℝ +
      muBar γ_C t_C Υ_U * ‖p‖ ^ 2 := by
  have hΥ1 : 1 ≤ Υ_U := by linarith
  have hΥ_pos : 0 < Υ_U := by linarith
  have ht0 : 0 < t := by omega
  let Ξ := controllabilityMatrix Aglob Bglob m₂ t hmt
  have hGram : Optimization.HasGramBounds Ξ γ_C (‖Ξ‖ ^ 2 + 1) := by
    rw [Optimization.hasGramBounds_iff]; refine ⟨hγ0, by positivity, fun u ↦ ?_⟩
    let y : EuclideanSpace ℝ (Fin n_x) := WithLp.toLp 2 u
    have hy_dot : ‖y‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, Real.norm_eq_abs, sq]
    have hin : ⟪y, (Ξ * Ξ.transpose).toEuclideanLin y⟫_ℝ =
        u ⬝ᵥ ((Ξ * Ξ.transpose).mulVec u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [← hy_dot, ← hin]; refine ⟨hctrl y, ?_⟩
    have hnq : ⟪y, (Ξ * Ξ.transpose).toEuclideanLin y⟫_ℝ =
        ‖Ξ.transpose.toEuclideanLin y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hin]
      have h1 : ∑ i, ‖(Ξ.transpose.toEuclideanLin y).ofLp i‖ ^ 2 =
          (Ξ.transpose.mulVec u) ⬝ᵥ (Ξ.transpose.mulVec u) := by
        simp [y, dotProduct, Real.norm_eq_abs, sq]
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hnq]
    have hup : ‖Ξ.transpose.toEuclideanLin y‖ ≤ ‖Ξ‖ * ‖y‖ := by
      rw [← l2_opNorm_transpose_eq]; exact norm_toEuclideanLin_le Ξ.transpose y
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hup
    rw [mul_pow] at hsq; nlinarith [sq_nonneg ‖y‖]
  let target : EuclideanSpace ℝ (Fin n_x) := (stateTrans Aglob m₂ t).toEuclideanLin p
  let q : EuclideanSpace ℝ (Fin t × Fin n_u) :=
    -WithLp.toLp 2 ((Ξ.transpose * (Ξ * Ξ.transpose)⁻¹).mulVec target.ofLp)
  have hq_sq : ‖q‖ ^ 2 ≤ (Υ_U ^ (2 * t) / γ_C) * ‖p‖ ^ 2 := by
    have hqn : ‖q‖ ≤ (Real.sqrt γ_C)⁻¹ * (Υ_U ^ t * ‖p‖) := by
      rw [norm_neg]
      exact (Optimization.norm_transpose_mul_inv_mul_toLp_le hGram target).trans
        (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_stateTrans_le Aglob hΥ1
            (fun k ↦ (hB k).2.1) hmt) (norm_nonneg _))) (by positivity))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hqn
    rw [mul_pow, inv_pow, Real.sq_sqrt hγ0.le, mul_pow, ← pow_mul, mul_comm t 2] at hsq
    linarith [show γ_C⁻¹ * (Υ_U ^ (2 * t) * ‖p‖ ^ 2) = (Υ_U ^ (2 * t) / γ_C) * ‖p‖ ^ 2 by ring]
  have hΞq : Ξ.toEuclideanLin q = -target := by
    have hu : IsUnit (Ξ * Ξ.transpose) := (Optimization.posDef_mul_transpose_of_injective
      (Optimization.injective_transpose_mulVec_of_hasGramBounds hGram)).isUnit
    apply WithLp.ofLp_injective 2
    change Ξ.mulVec (-(Ξ.transpose * (Ξ * Ξ.transpose)⁻¹).mulVec target.ofLp) = -target.ofLp
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  let uSteer : Fin t → EuclideanSpace ℝ (Fin n_u) := fun r ↦
    WithLp.toLp 2 fun c ↦ q.ofLp (⟨t - 1 - r.val, by omega⟩, c)
  let xSteer : ∀ d : ℕ, d ≤ t → EuclideanSpace ℝ (Fin n_x) := fun d hd ↦
    (stateTrans Aglob m₂ d).toEuclideanLin p + ∑ r : Fin d,
      (stateTrans Aglob (m₂ + r.val + 1) (d - 1 - r.val)).toEuclideanLin
        ((Bglob ⟨m₂ + r.val, by omega⟩).toEuclideanLin (uSteer ⟨r.val, by omega⟩))
  have hxSteer_succ : ∀ (d : ℕ) (hd : d < t), xSteer (d + 1) (by omega) =
      (Aglob ⟨m₂ + d, by omega⟩).toEuclideanLin (xSteer d (by omega)) +
      (Bglob ⟨m₂ + d, by omega⟩).toEuclideanLin (uSteer ⟨d, hd⟩) := fun d hd ↦ by
    dsimp only [xSteer]
    rw [Fin.sum_univ_castSucc, map_add, map_sum, stateTrans_succ_of_lt Aglob (by omega)]
    have h1 : (Aglob ⟨m₂ + d, by omega⟩ * stateTrans Aglob m₂ d).toEuclideanLin p =
        (Aglob ⟨m₂ + d, by omega⟩).toEuclideanLin ((stateTrans Aglob m₂ d).toEuclideanLin p) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hlast : (stateTrans Aglob (m₂ + (Fin.last d).val + 1)
          (d + 1 - 1 - (Fin.last d).val)).toEuclideanLin
        ((Bglob ⟨m₂ + (Fin.last d).val, by omega⟩).toEuclideanLin
          (uSteer ⟨(Fin.last d).val, by omega⟩)) =
        (Bglob ⟨m₂ + d, by omega⟩).toEuclideanLin (uSteer ⟨d, hd⟩) := by
      rw [show d + 1 - 1 - (Fin.last d).val = 0 by simp, stateTrans_zero]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hmid : (∑ r : Fin d, (stateTrans Aglob (m₂ + r.castSucc.val + 1)
          (d + 1 - 1 - r.castSucc.val)).toEuclideanLin
        ((Bglob ⟨m₂ + r.castSucc.val, by omega⟩).toEuclideanLin
          (uSteer ⟨r.castSucc.val, by omega⟩))) =
        ∑ r : Fin d, (Aglob ⟨m₂ + d, by omega⟩).toEuclideanLin
          ((stateTrans Aglob (m₂ + r.val + 1) (d - 1 - r.val)).toEuclideanLin
            ((Bglob ⟨m₂ + r.val, by omega⟩).toEuclideanLin (uSteer ⟨r.val, by omega⟩))) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [show d + 1 - 1 - r.castSucc.val = (d - 1 - r.val) + 1 by simp; omega,
          stateTrans_succ_of_lt Aglob (by simp; omega),
          show (⟨m₂ + r.castSucc.val + 1 + (d - 1 - r.val), by simp; omega⟩ : Fin N) =
            ⟨m₂ + d, by omega⟩ from Fin.ext (by simp; omega)]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [h1, hlast, hmid]; abel
  have hxSteer_end : xSteer t le_rfl = 0 := by
    have hsum : (∑ r : Fin t, (stateTrans Aglob (m₂ + r.val + 1) (t - 1 - r.val)).toEuclideanLin
        ((Bglob ⟨m₂ + r.val, by omega⟩).toEuclideanLin (uSteer ⟨r.val, r.isLt⟩))) =
        Ξ.toEuclideanLin q := by
      ext row; rw [WithLp.ofLp_sum, Finset.sum_apply]
      change _ = (Ξ.mulVec q.ofLp) row; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_nbij (fun r : Fin t ↦ (⟨t - 1 - r.val, by omega⟩ : Fin t))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j _ ↦ ⟨⟨t - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        fun r _ ↦ ?_
      have hmv : ((stateTrans Aglob (m₂ + r.val + 1) (t - 1 - r.val)).toEuclideanLin
          ((Bglob ⟨m₂ + r.val, by omega⟩).toEuclideanLin (uSteer ⟨r.val, r.isLt⟩))).ofLp row =
          ((stateTrans Aglob (m₂ + r.val + 1) (t - 1 - r.val) *
            Bglob ⟨m₂ + r.val, by omega⟩).mulVec (uSteer r).ofLp) row := by
        change ((stateTrans Aglob (m₂ + r.val + 1) (t - 1 - r.val)).mulVec
          ((Bglob ⟨m₂ + r.val, by omega⟩).mulVec (uSteer r).ofLp)) row = _
        rw [Matrix.mulVec_mulVec]
      rw [hmv]
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Ξ, controllabilityMatrix_apply, uSteer]
      rw [show m₂ + t - (t - 1 - r.val) = m₂ + r.val + 1 by omega,
        show (⟨m₂ + t - 1 - (t - 1 - r.val), by omega⟩ : Fin N) = ⟨m₂ + r.val, by omega⟩ from
          Fin.ext (by dsimp; omega)]
    dsimp only [xSteer]; rw [hsum, hΞq, add_neg_cancel]
  let xTail : Fin (N - m₂ + 1) → EuclideanSpace ℝ (Fin n_x) :=
    fun d ↦ if hd : d.val < t then xSteer d.val (by omega) else 0
  let uTail : Fin (N - m₂) → EuclideanSpace ℝ (Fin n_u) :=
    fun d ↦ if hd : d.val < t then uSteer ⟨d.val, hd⟩ else 0
  refine ⟨xTail, uTail, ?_, ?_, ?_⟩
  · simp only [xTail, xSteer, Fin.val_zero, ht0, ↓reduceDIte, stateTrans_zero,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [Finset.sum_eq_zero (fun r _ ↦ Fin.elim0 r), add_zero]
  · intro d
    by_cases hdt : d.val + 1 < t
    · have hdt0 : d.val < t := by omega
      simp only [xTail, uTail, Fin.val_succ, Fin.val_castSucc, hdt, hdt0, ↓reduceDIte]
      exact hxSteer_succ d.val hdt0
    · by_cases hdt0 : d.val < t
      · simp only [xTail, uTail, Fin.val_succ, Fin.val_castSucc, hdt, hdt0, ↓reduceDIte]
        rw [← hxSteer_succ d.val hdt0]
        have hdeq : d.val + 1 = t := by omega
        have htr : ∀ (k : ℕ) (hk : k ≤ t), k = t → xSteer k hk = 0 := by
          rintro _ _ rfl; exact hxSteer_end
        exact (htr (d.val + 1) (by omega) hdeq).symm
      · simp [xTail, uTail, hdt, hdt0]
  · have hterm0 : xTail (Fin.last (N - m₂)) = 0 := by
      have : ¬ (N - m₂ < t) := by omega
      simp [xTail, this]
    rw [hterm0, map_zero, inner_zero_left, add_zero]
    have hu_sum : ∑ r : Fin t, ‖uSteer r‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_nbij (fun r : Fin t ↦ (⟨t - 1 - r.val, by omega⟩ : Fin t))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j _ ↦ ⟨⟨t - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun r _ ↦ by simp [uSteer, EuclideanSpace.norm_sq_eq])
    have hx_norm_sq : ∀ d : Fin t, ‖xSteer d.val (by omega)‖ ^ 2 ≤
        2 * Υ_U ^ (2 * d.val) * ‖p‖ ^ 2 + (8 / 3 : ℝ) * Υ_U ^ (2 * d.val) * ‖q‖ ^ 2 := fun d ↦ by
      have hnl : ‖xSteer d.val (by omega)‖ ≤ Υ_U ^ d.val * ‖p‖ +
          ∑ r : Fin d.val, Υ_U ^ (d.val - r.val) * ‖uSteer ⟨r.val, by omega⟩‖ := by
        dsimp only [xSteer]
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_stateTrans_le Aglob hΥ1 (fun k ↦ (hB k).2.1) (by omega)) (norm_nonneg _)))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)))
        calc _ ≤ ‖stateTrans Aglob (m₂ + r.val + 1) (d.val - 1 - r.val)‖ *
              (‖Bglob ⟨m₂ + r.val, by omega⟩‖ * ‖uSteer ⟨r.val, by omega⟩‖) :=
            (norm_toEuclideanLin_le _ _).trans
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _))
          _ ≤ Υ_U ^ (d.val - 1 - r.val) * (Υ_U * ‖uSteer ⟨r.val, by omega⟩‖) :=
            mul_le_mul (norm_stateTrans_le Aglob hΥ1 (fun k ↦ (hB k).2.1) (by omega))
              (mul_le_mul_of_nonneg_right (hB _).2.2 (norm_nonneg _))
              (by positivity) (by positivity)
          _ = Υ_U ^ (d.val - r.val) * ‖uSteer ⟨r.val, by omega⟩‖ := by
            rw [← mul_assoc, ← pow_succ]; congr 2; omega
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r : Fin d.val ↦ Υ_U ^ (d.val - r.val)) (fun r : Fin d.val ↦ ‖uSteer ⟨r.val, by omega⟩‖)
      have hgeom : ∑ r : Fin d.val, (Υ_U ^ (d.val - r.val)) ^ 2 ≤ (4 / 3 : ℝ) * Υ_U ^ (2 * d.val) :=
        (Finset.sum_nbij (fun r : Fin d.val ↦ (⟨d.val - 1 - r.val, by omega⟩ : Fin d.val))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ ↦ ⟨⟨d.val - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun r _ ↦ by rw [← pow_mul]; congr 1; dsimp; omega)).trans_le
            (sum_geom_even_pow_le hΥ d.val)
      have hu_le : ∑ r : Fin d.val, ‖uSteer ⟨r.val, by omega⟩‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [← hu_sum]
        let emb : Fin d.val → Fin t := fun r ↦ ⟨r.val, by omega⟩
        rw [← Finset.sum_image (f := fun r ↦ ‖uSteer r‖ ^ 2) (g := emb)
          (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; exact this))]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hsum_sq := hcs.trans
        (mul_le_mul hgeom hu_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnl
      have hp2 : (Υ_U ^ d.val) ^ 2 = Υ_U ^ (2 * d.val) := by rw [← pow_mul, mul_comm]
      have h2 : (Υ_U ^ d.val * ‖p‖ +
          ∑ r : Fin d.val, Υ_U ^ (d.val - r.val) * ‖uSteer ⟨r.val, by omega⟩‖) ^ 2 ≤
          2 * Υ_U ^ (2 * d.val) * ‖p‖ ^ 2 +
          2 * (∑ r : Fin d.val, Υ_U ^ (d.val - r.val) * ‖uSteer ⟨r.val, by omega⟩‖) ^ 2 := by
        rw [← hp2]; nlinarith [sq_nonneg (Υ_U ^ d.val * ‖p‖ -
          ∑ r : Fin d.val, Υ_U ^ (d.val - r.val) * ‖uSteer ⟨r.val, by omega⟩‖)]
      linarith
    let d0 : Fin (N - m₂) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0)]
    have hd0_le : (let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d0.castSucc).ofLp (uTail d0).ofLp)
        ⟪zu, (B.stage ⟨m₂ + d0.val, by omega⟩).toEuclideanLin zu⟫_ℝ) ≤
        ⟪p, (Matrix.of fun r c : Fin n_x ↦
          B.stage ⟨m₂, hm₂_lt⟩ (Sum.inl r) (Sum.inl c)).toEuclideanLin p⟫_ℝ +
        Υ_U * (‖p‖ ^ 2 + 2 * ‖q‖ ^ 2) := by
      have hx0' : xTail d0.castSucc = p := by
        simp only [xTail, xSteer, d0, Fin.val_castSucc, ht0, ↓reduceDIte, stateTrans_zero,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
        rw [Finset.sum_eq_zero (fun r _ ↦ Fin.elim0 r), add_zero]
      have hu0' : uTail d0 = uSteer ⟨0, ht0⟩ := by simp [uTail, d0, ht0]
      have hu0_le : ‖uSteer ⟨0, ht0⟩‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [← hu_sum]
        exact Finset.single_le_sum (f := fun r ↦ ‖uSteer r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
      rw [hx0', hu0', show (⟨m₂ + d0.val, by omega⟩ : Fin N) = ⟨m₂, hm₂_lt⟩ from
        Fin.ext (by simp [d0])]
      exact (stage_quad_excess_le (hB _).1 p (uSteer ⟨0, ht0⟩)).trans (by nlinarith)
    have hrest_le : (∑ d ∈ Finset.univ.erase d0,
        let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
        ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) ≤
        Υ_U * ((∑ r : Fin t, ‖xSteer r.val (by omega)‖ ^ 2) + ‖q‖ ^ 2) := by
      have hle_all : (∑ d ∈ Finset.univ.erase d0,
          let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
            WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
          ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) ≤
          ∑ d ∈ Finset.univ.erase d0,
            if hd : d.val < t then Υ_U * (‖xSteer d.val (by omega)‖ ^ 2 + ‖uSteer ⟨d.val, hd⟩‖ ^ 2)
            else 0 := Finset.sum_le_sum fun d _ ↦ by
        by_cases hd : d.val < t
        · simp only [hd, ↓reduceDIte]
          let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
            WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
          have hzu : ‖zu‖ ^ 2 = ‖xSteer d.val (by omega)‖ ^ 2 + ‖uSteer ⟨d.val, hd⟩‖ ^ 2 := by
            simp [zu, xTail, uTail, hd, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          rw [← hzu]; exact (real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
              (mul_le_mul_of_nonneg_right (hB _).1 (norm_nonneg _))) (norm_nonneg _)).trans_eq
              (by ring)
        · simp only [hd, ↓reduceDIte]
          have h0 : (WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp) :
              EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) = 0 := by
            ext c; rcases c with j | j <;> simp [xTail, uTail, hd]
          change ⟪WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp), _⟫_ℝ ≤ 0
          rw [h0, map_zero, inner_zero_left]
      refine hle_all.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ ↦ by split_ifs <;> positivity).trans ?_)
      let emb : Fin t → Fin (N - m₂) := fun r ↦ ⟨r.val, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun d _ hnot ↦ by
          have hd : ¬ (d.val < t) := fun hlt ↦ hnot (Finset.mem_image.mpr
            ⟨⟨d.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hd]),
        Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; exact this))]
      have hsimp : (∑ r : Fin t,
          if hd : (emb r).val < t then
            Υ_U * (‖xSteer (emb r).val (by omega)‖ ^ 2 + ‖uSteer ⟨(emb r).val, hd⟩‖ ^ 2)
          else 0) =
          ∑ r : Fin t, Υ_U * (‖xSteer r.val (by omega)‖ ^ 2 + ‖uSteer r‖ ^ 2) :=
        Finset.sum_congr rfl fun r _ ↦ by simp [emb, r.isLt]
      rw [hsimp, ← Finset.mul_sum, Finset.sum_add_distrib, hu_sum]
    have hx_sum_le : ∑ r : Fin t, ‖xSteer r.val (by omega)‖ ^ 2 ≤
        (8 / 3 : ℝ) * Υ_U ^ (2 * t) * ‖p‖ ^ 2 + (32 / 9 : ℝ) * Υ_U ^ (2 * t) * ‖q‖ ^ 2 := by
      have hgeo : ∑ r : Fin t, Υ_U ^ (2 * r.val) ≤ (4 / 3 : ℝ) * Υ_U ^ (2 * t) :=
        (Finset.sum_le_sum fun r _ ↦ pow_le_pow_right₀ hΥ1 (by omega)).trans
          (sum_geom_even_pow_le hΥ t)
      calc _ ≤ (∑ r : Fin t, Υ_U ^ (2 * r.val)) * (2 * ‖p‖ ^ 2 + (8 / 3 : ℝ) * ‖q‖ ^ 2) :=
            (Finset.sum_le_sum fun r _ ↦ hx_norm_sq r).trans_eq (by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ ≤ ((4 / 3 : ℝ) * Υ_U ^ (2 * t)) * (2 * ‖p‖ ^ 2 + (8 / 3 : ℝ) * ‖q‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hgeo (by positivity)
        _ = _ := by ring
    have h1 : (1 : ℝ) ≤ Υ_U ^ (2 * t) := one_le_pow₀ hΥ1
    have h2 : Υ_U ^ (2 * t) ≤ Υ_U ^ (4 * t) := pow_le_pow_right₀ hΥ1 (by omega)
    have h3 : Υ_U ^ (2 * t) * Υ_U ^ (2 * t) = Υ_U ^ (4 * t) := by rw [← pow_add]; congr 1; omega
    have h4 : Υ_U * Υ_U ^ (4 * t) = Υ_U ^ (4 * t + 1) := by rw [pow_succ']
    have hcomb : ‖p‖ ^ 2 + 3 * ‖q‖ ^ 2 + ∑ r : Fin t, ‖xSteer r.val (by omega)‖ ^ 2 ≤
        (32 * Υ_U ^ (4 * t) / γ_C) * ‖p‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hq_sq
        (show 0 ≤ 3 + (32 / 9 : ℝ) * Υ_U ^ (2 * t) by positivity)
      have hcoeff : (1 + (8 / 3 : ℝ) * Υ_U ^ (2 * t)) +
          (3 + (32 / 9 : ℝ) * Υ_U ^ (2 * t)) * (Υ_U ^ (2 * t) / γ_C) ≤
          32 * Υ_U ^ (4 * t) / γ_C := by
        rw [show (3 + (32 / 9 : ℝ) * Υ_U ^ (2 * t)) * (Υ_U ^ (2 * t) / γ_C) =
          (3 * Υ_U ^ (2 * t) + (32 / 9 : ℝ) * Υ_U ^ (4 * t)) / γ_C by
          rw [← mul_div_assoc]; congr 1; rw [← h3]; ring]
        have hle_d : 1 + (8 / 3 : ℝ) * Υ_U ^ (2 * t) ≤ (1 + (8 / 3 : ℝ) * Υ_U ^ (2 * t)) / γ_C := by
          rw [le_div_iff₀ hγ0]; nlinarith [show 0 ≤ 1 + (8 / 3 : ℝ) * Υ_U ^ (2 * t) by positivity]
        have hadd := div_le_div_of_nonneg_right
          (show (1 + (8 / 3 : ℝ) * Υ_U ^ (2 * t)) +
            (3 * Υ_U ^ (2 * t) + (32 / 9 : ℝ) * Υ_U ^ (4 * t)) ≤ 32 * Υ_U ^ (4 * t) by linarith)
          hγ0.le
        rw [add_div] at hadd; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖p‖); linarith
    have hmu : Υ_U * ((32 * Υ_U ^ (4 * t) / γ_C) * ‖p‖ ^ 2) ≤ muBar γ_C t_C Υ_U * ‖p‖ ^ 2 := by
      rw [show Υ_U * ((32 * Υ_U ^ (4 * t) / γ_C) * ‖p‖ ^ 2) =
        (32 * Υ_U ^ (4 * t + 1) / γ_C) * ‖p‖ ^ 2 by rw [← h4]; ring, muBar_def]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΥ1 (by omega)) (by norm_num)) hγ0.le)
        (sq_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hcomb hΥ_pos.le; linarith

private lemma local_tail_short_bound {N n_x n_u : ℕ}
    (Aglob : Fin N → Matrix (Fin n_x) (Fin n_x) ℝ)
    (Bglob : Fin N → Matrix (Fin n_x) (Fin n_u) ℝ)
    (B : StageHessianBlocks N n_x n_u) {γ_C Υ_U : ℝ} {t_C m₂ : ℕ}
    (hγ0 : 0 < γ_C) (hγ1 : γ_C ≤ 1) (hΥ : 2 ≤ Υ_U)
    (hB : ∀ k : Fin N, ‖B.stage k‖ ≤ Υ_U ∧ ‖Aglob k‖ ≤ Υ_U ∧ ‖Bglob k‖ ≤ Υ_U)
    (hBT : ‖B.term‖ ≤ Υ_U) (hm₂_lt : m₂ < N) (hshort : N < m₂ + t_C)
    (p : EuclideanSpace ℝ (Fin n_x)) :
    ∃ (xTail : Fin (N - m₂ + 1) → EuclideanSpace ℝ (Fin n_x))
      (uTail : Fin (N - m₂) → EuclideanSpace ℝ (Fin n_u)),
      xTail 0 = p ∧
      (∀ d : Fin (N - m₂), xTail d.succ =
        (Aglob ⟨m₂ + d.val, by omega⟩).toEuclideanLin (xTail d.castSucc) +
        (Bglob ⟨m₂ + d.val, by omega⟩).toEuclideanLin (uTail d)) ∧
      (∑ d : Fin (N - m₂),
        let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
        ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) +
      ⟪xTail (Fin.last (N - m₂)), B.term.toEuclideanLin (xTail (Fin.last (N - m₂)))⟫_ℝ ≤
      ⟪p, (Matrix.of fun r c : Fin n_x ↦
        B.stage ⟨m₂, hm₂_lt⟩ (Sum.inl r) (Sum.inl c)).toEuclideanLin p⟫_ℝ +
      muBar γ_C t_C Υ_U * ‖p‖ ^ 2 := by
  have hΥ1 : 1 ≤ Υ_U := by linarith
  have hΥ_pos : 0 < Υ_U := by linarith
  let xTail : Fin (N - m₂ + 1) → EuclideanSpace ℝ (Fin n_x) := fun d ↦
    (stateTrans Aglob m₂ d.val).toEuclideanLin p
  let uTail : Fin (N - m₂) → EuclideanSpace ℝ (Fin n_u) := fun _ ↦ 0
  refine ⟨xTail, uTail, by simp [xTail, Matrix.toEuclideanLin, Matrix.toLpLin_one], fun d ↦ ?_, ?_⟩
  · simp only [xTail, uTail, map_zero, add_zero, Fin.val_succ, Fin.val_castSucc]
    rw [stateTrans_succ_of_lt Aglob (by omega)]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  · have hx_le : ∀ d : Fin (N - m₂ + 1), ‖xTail d‖ ^ 2 ≤ Υ_U ^ (2 * d.val) * ‖p‖ ^ 2 := fun d ↦ by
      dsimp only [xTail]
      have hst := norm_stateTrans_le Aglob hΥ1 (fun k ↦ (hB k).2.1)
        (a := m₂) (d := d.val) (by omega)
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        ((norm_toEuclideanLin_le (stateTrans Aglob m₂ d.val) p).trans
          (mul_le_mul_of_nonneg_right hst (norm_nonneg p)))
      rwa [mul_pow, ← pow_mul, mul_comm d.val 2] at hsq
    let d0 : Fin (N - m₂) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0)]
    have hd0_eq : (let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d0.castSucc).ofLp (uTail d0).ofLp)
        ⟪zu, (B.stage ⟨m₂ + d0.val, by omega⟩).toEuclideanLin zu⟫_ℝ) =
        ⟪p, (Matrix.of fun r c : Fin n_x ↦
          B.stage ⟨m₂, hm₂_lt⟩ (Sum.inl r) (Sum.inl c)).toEuclideanLin p⟫_ℝ := by
      rw [show xTail d0.castSucc = p by simp [xTail, d0, Matrix.toEuclideanLin, Matrix.toLpLin_one],
        show (⟨m₂ + d0.val, by omega⟩ : Fin N) = ⟨m₂, hm₂_lt⟩ from Fin.ext (by simp [d0])]
      exact stage_quad_zero_ctrl (B.stage ⟨m₂, hm₂_lt⟩) p
    have hterm_le : ⟪xTail (Fin.last (N - m₂)),
        B.term.toEuclideanLin (xTail (Fin.last (N - m₂)))⟫_ℝ ≤
        Υ_U * Υ_U ^ (2 * (N - m₂)) * ‖p‖ ^ 2 := by
      have h1 : ⟪xTail (Fin.last (N - m₂)),
          B.term.toEuclideanLin (xTail (Fin.last (N - m₂)))⟫_ℝ ≤
          Υ_U * ‖xTail (Fin.last (N - m₂))‖ ^ 2 :=
        (real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
            (mul_le_mul_of_nonneg_right hBT (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_left (hx_le (Fin.last (N - m₂))) hΥ_pos.le
      simp only [Fin.val_last] at h2; linarith
    have hmid_le : (∑ d ∈ Finset.univ.erase d0,
        let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
        ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) ≤
        Υ_U * ((4 / 3 : ℝ) * Υ_U ^ (2 * (N - m₂)) * ‖p‖ ^ 2) := by
      have hstep1 : (∑ d ∈ Finset.univ.erase d0,
          let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
            WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
          ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) ≤
          ∑ d ∈ Finset.univ.erase d0, Υ_U * (Υ_U ^ (2 * d.castSucc.val) * ‖p‖ ^ 2) :=
        Finset.sum_le_sum fun d _ ↦ by
          let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
            WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
          have h1 : ⟪zu, (B.stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ ≤
              Υ_U * ‖xTail d.castSucc‖ ^ 2 := by
            rw [show ‖xTail d.castSucc‖ ^ 2 = ‖zu‖ ^ 2 by
              simp [zu, uTail, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]]
            exact (real_inner_le_norm _ _).trans <|
              (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
                (mul_le_mul_of_nonneg_right (hB _).1 (norm_nonneg _))) (norm_nonneg _)).trans_eq
                (by ring)
          exact h1.trans (mul_le_mul_of_nonneg_left (hx_le d.castSucc) hΥ_pos.le)
      refine hstep1.trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset d0 Finset.univ) fun _ _ _ ↦ by positivity).trans ?_)
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hgeo : ∑ d : Fin (N - m₂), Υ_U ^ (2 * d.castSucc.val) ≤
          (4 / 3 : ℝ) * Υ_U ^ (2 * (N - m₂)) :=
        (Finset.sum_le_sum fun d _ ↦ pow_le_pow_right₀ hΥ1 (by simp)).trans
          (sum_geom_even_pow_le hΥ (N - m₂))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeo (sq_nonneg _)) hΥ_pos.le
    have hp : Υ_U ^ (2 * (N - m₂)) ≤ Υ_U ^ (4 * t_C) := pow_le_pow_right₀ hΥ1 (by omega)
    have hps : Υ_U * Υ_U ^ (4 * t_C) = Υ_U ^ (4 * t_C + 1) := by rw [pow_succ']
    have ha : Υ_U * ((7 / 3 : ℝ) * Υ_U ^ (4 * t_C)) ≤ muBar γ_C t_C Υ_U := by
      rw [show Υ_U * ((7 / 3 : ℝ) * Υ_U ^ (4 * t_C)) = (7 / 3 : ℝ) * Υ_U ^ (4 * t_C + 1) by
        rw [← hps]; ring, muBar_def, le_div_iff₀ hγ0]
      nlinarith [show 0 ≤ Υ_U ^ (4 * t_C + 1) by positivity]
    have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖p‖)
    have hp' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ Υ_U * (7 / 3 : ℝ) by positivity)) (sq_nonneg ‖p‖)
    rw [hd0_eq]; linarith

/-- Local reduced-Hessian coercivity for $\mu \ge \bar{\mu}$
(naFOTD Lemma 4.2 and Corollary 4.1). -/
theorem local_reducedHessianLowerBound {N M n_x n_u : ℕ}
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u}
    {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ) :
    ReducedHessianLowerBound (localModifiedHessian P i b μ (B τ))
      (localConstraintJac ocp P i b (kktPrimal (w τ))) γ_RH := by
  obtain ⟨hγRH, hRH_all⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγ0, hγ1, _, _, hC⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  rw [reducedHessianLowerBound_iff]; intro vLoc hvLoc
  have hlen := P.windowStart_add_windowLen i b
  have hm₂_le := P.windowEnd_le i b
  let m₁ := P.windowStart i b; let m₂ := P.windowEnd i b; let L := P.windowLen i b
  let Aglob : Fin N → Matrix (Fin n_x) (Fin n_x) ℝ := fun k ↦
    ocp.stageA k (primalState (kktPrimal (w τ)) k.castSucc) (primalCtrl (kktPrimal (w τ)) k)
  let Bglob : Fin N → Matrix (Fin n_x) (Fin n_u) ℝ := fun k ↦
    ocp.stageB k (primalState (kktPrimal (w τ)) k.castSucc) (primalCtrl (kktPrimal (w τ)) k)
  have hloc0 : primalState vLoc 0 = 0 := by
    have h0 := congrArg (fun d ↦ dualStage d 0) hvLoc
    rwa [localConstraintJac_def, dualStage_dynamicsJacobian_zero, dualStage_zero] at h0
  have hloc_step : ∀ k : Fin L, primalState vLoc k.succ =
      (Aglob ⟨m₁ + k.val, by omega⟩).toEuclideanLin (primalState vLoc k.castSucc) +
      (Bglob ⟨m₁ + k.val, by omega⟩).toEuclideanLin (primalCtrl vLoc k) := fun k ↦ by
    have hk := congrArg (fun d ↦ dualStage d k.succ) hvLoc
    rw [localConstraintJac_def, dualStage_dynamicsJacobian_succ, dualStage_zero] at hk
    exact sub_eq_zero.mp (by rw [← hk]; abel)
  have hRH_glob := (reducedHessianLowerBound_iff _ _ _).mp (hRH_all τ)
  rw [ocp.constraintJac_eq_dynamicsJacobian hDyn] at hRH_glob
  suffices hExt : ∃ vGlob : EuclideanSpace ℝ (PrimalIdx N n_x n_u),
      (dynamicsJacobian Aglob Bglob).toEuclideanLin vGlob = 0 ∧ ‖vLoc‖ ^ 2 ≤ ‖vGlob‖ ^ 2 ∧
      ⟪vGlob, (blockDiagHessian (B τ)).toEuclideanLin vGlob⟫_ℝ ≤
        ⟪vLoc, (localModifiedHessian P i b μ (B τ)).toEuclideanLin vLoc⟫_ℝ by
    rcases hExt with ⟨vGlob, hker, hnorm, hquad⟩
    exact (mul_le_mul_of_nonneg_left hnorm hγRH.le).trans ((hRH_glob vGlob hker).trans hquad)
  let p := primalState vLoc (Fin.last L)
  by_cases hm₂_lt : P.windowEnd i b < N
  · have htail : ∃ (xTail : Fin (N - m₂ + 1) → EuclideanSpace ℝ (Fin n_x))
        (uTail : Fin (N - m₂) → EuclideanSpace ℝ (Fin n_u)),
        xTail 0 = p ∧
        (∀ d : Fin (N - m₂), xTail d.succ =
          (Aglob ⟨m₂ + d.val, by omega⟩).toEuclideanLin (xTail d.castSucc) +
          (Bglob ⟨m₂ + d.val, by omega⟩).toEuclideanLin (uTail d)) ∧
        (∑ d : Fin (N - m₂),
          let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
            WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
          ⟪zu, ((B τ).stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) +
        ⟪xTail (Fin.last (N - m₂)), (B τ).term.toEuclideanLin (xTail (Fin.last (N - m₂)))⟫_ℝ ≤
        ⟪p, (Matrix.of fun r c : Fin n_x ↦
          (B τ).stage ⟨m₂, hm₂_lt⟩ (Sum.inl r) (Sum.inl c)).toEuclideanLin p⟫_ℝ +
        muBar γ_C t_C Υ_U * ‖p‖ ^ 2 := by
      by_cases hctrl_win : m₂ + t_C ≤ N
      · obtain ⟨t, ht_ge, ht_le, hctrl_m₂⟩ := hC τ m₂ hctrl_win
        exact local_tail_ctrl_bound Aglob Bglob (B τ) hγ0 hγ1 hΥ (hB τ).1 hm₂_lt ht_ge ht_le
          (by omega) hctrl_m₂ p
      · exact local_tail_short_bound Aglob Bglob (B τ) hγ0 hγ1 hΥ (hB τ).1 (hB τ).2 hm₂_lt
          (by omega) p
    rcases htail with ⟨xTail, uTail, hx0, hx_step, hle⟩
    obtain ⟨vGlob, hker, hnorm, hquad⟩ :=
      extend_local_ker_tail P i b Aglob Bglob (B τ) vLoc hloc0 hloc_step xTail uTail hx0 hx_step
    refine ⟨vGlob, hker, hnorm, ?_⟩
    rw [hquad, local_quad_eq_sum_stages]; simp only [hm₂_lt, ↓reduceDIte]
    nlinarith [sq_nonneg ‖p‖]
  · have hm₂_eq : m₂ = N := by omega
    let xTail : Fin (N - m₂ + 1) → EuclideanSpace ℝ (Fin n_x) := fun _ ↦ p
    let uTail : Fin (N - m₂) → EuclideanSpace ℝ (Fin n_u) :=
      fun d ↦ (by have := d.isLt; omega : False).elim
    obtain ⟨vGlob, hker, hnorm, hquad⟩ := extend_local_ker_tail P i b Aglob Bglob (B τ) vLoc hloc0
      hloc_step xTail uTail rfl (fun d ↦ (by have := d.isLt; omega : False).elim)
    refine ⟨vGlob, hker, hnorm, ?_⟩
    rw [hquad, local_quad_eq_sum_stages]; simp only [hm₂_lt, ↓reduceDIte]
    have htail0 : (∑ d : Fin (N - m₂),
        let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          WithLp.toLp 2 (Sum.elim (xTail d.castSucc).ofLp (uTail d).ofLp)
        ⟪zu, ((B τ).stage ⟨m₂ + d.val, by omega⟩).toEuclideanLin zu⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ (by have := d.isLt; omega : False).elim
    rw [htail0, add_zero]

end LocalCoercivity

/-! ### 3. Uniform Global and Local KKT Norm & Inverse Norm Bounds (naFOTD Lemma 5.1) -/

section UniformKKTBounds

/-- Uniform upper bound on `psiConst` independent of iteration `τ`. -/
noncomputable def psiUpperBound (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) : ℝ :=
  20 * Υ_U ^ 2 / (min γ_RH 1 * min (sigmaMinLower γ_C t_C Υ_U ^ 2) 1)

theorem psiUpperBound_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) :
    psiUpperBound γ_RH γ_C t_C Υ_U =
      20 * Υ_U ^ 2 / (min γ_RH 1 * min (sigmaMinLower γ_C t_C Υ_U ^ 2) 1) := by rfl

theorem psiUpperBound_pos {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) :
    0 < psiUpperBound γ_RH γ_C t_C Υ_U := by
  rw [psiUpperBound_def]
  have h1 : 0 < min γ_RH 1 := lt_min hγRH zero_lt_one
  have h2 : 0 < min (sigmaMinLower γ_C t_C Υ_U ^ 2) 1 :=
    lt_min (sq_pos_of_pos (sigmaMinLower_pos hγC ht hΥ)) zero_lt_one
  have hΥ_pos : 0 < Υ_U := by linarith
  positivity

/-- Uniform upper bound on `upsilonConst` independent of iteration `τ`. -/
noncomputable def upsilonUpperBound (Υ_U : ℝ) : ℝ := 1 + 2 * Υ_U

theorem upsilonUpperBound_def (Υ_U : ℝ) : upsilonUpperBound Υ_U = 1 + 2 * Υ_U := by rfl

theorem upsilonUpperBound_pos {Υ_U : ℝ} (hΥ : 2 ≤ Υ_U) : 0 < upsilonUpperBound Υ_U := by
  rw [upsilonUpperBound_def]; linarith

/-- Uniform upper bound on `‖(globalKKT ...)⁻¹‖` independent of iteration `τ`. -/
noncomputable def globalKKTInvBound (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) : ℝ :=
  (7 / 20 : ℝ) * psiUpperBound γ_RH γ_C t_C Υ_U

theorem globalKKTInvBound_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) :
    globalKKTInvBound γ_RH γ_C t_C Υ_U = (7 / 20 : ℝ) * psiUpperBound γ_RH γ_C t_C Υ_U := by rfl

theorem globalKKTInvBound_pos {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) :
    0 < globalKKTInvBound γ_RH γ_C t_C Υ_U := by
  rw [globalKKTInvBound_def]; exact mul_pos (by norm_num) (psiUpperBound_pos hγRH hγC ht hΥ)

/-- Uniform upper bound on `‖(localKKT ...)⁻¹‖` independent of `i`, `b`, and `τ`. -/
noncomputable def localKKTInvBound (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) : ℝ :=
  (7 / 20 : ℝ) * (20 * (Υ_U + μ) ^ 2 / (min γ_RH 1 * min (sigmaMinLower γ_C t_C Υ_U ^ 2) 1))

theorem localKKTInvBound_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) :
    localKKTInvBound γ_RH γ_C t_C Υ_U μ = (7 / 20 : ℝ) *
      (20 * (Υ_U + μ) ^ 2 / (min γ_RH 1 * min (sigmaMinLower γ_C t_C Υ_U ^ 2) 1)) := by rfl

theorem localKKTInvBound_pos {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    0 < localKKTInvBound γ_RH γ_C t_C Υ_U μ := by
  rw [localKKTInvBound_def]
  have h1 : 0 < min γ_RH 1 := lt_min hγRH zero_lt_one
  have h2 : 0 < min (sigmaMinLower γ_C t_C Υ_U ^ 2) 1 :=
    lt_min (sq_pos_of_pos (sigmaMinLower_pos hγC ht hΥ)) zero_lt_one
  have hsum : 0 < Υ_U + μ := by linarith
  positivity

private lemma psi_ratio_mono {h H γ σ σ₀ : ℝ} (hh : 0 ≤ h) (hH1 : 1 ≤ H) (hhH : h ≤ H)
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) :
    20 * max (h ^ 2) 1 / (min γ 1 * min (σ ^ 2) 1) ≤
      20 * H ^ 2 / (min γ 1 * min (σ₀ ^ 2) 1) := by
  have hnum : 20 * max (h ^ 2) 1 ≤ 20 * H ^ 2 := by
    have h1 : h ^ 2 ≤ H ^ 2 := (sq_le_sq₀ hh (by linarith)).mpr hhH
    have h2 : (1 : ℝ) ≤ H ^ 2 := by nlinarith
    linarith [max_le h1 h2]
  have hden_pos : 0 < min γ 1 * min (σ₀ ^ 2) 1 :=
    mul_pos (lt_min hγ zero_lt_one) (lt_min (sq_pos_of_pos hσ₀) zero_lt_one)
  have hden_le : min γ 1 * min (σ₀ ^ 2) 1 ≤ min γ 1 * min (σ ^ 2) 1 :=
    mul_le_mul_of_nonneg_left (min_le_min_right 1
      ((sq_le_sq₀ hσ₀.le (hσ₀.le.trans hσ)).mpr hσ)) (le_of_lt (lt_min hγ zero_lt_one))
  exact div_le_div₀ (by positivity) hnum hden_pos hden_le

/-- The global saddle-point KKT matrix is invertible at every iteration `τ`. -/
theorem isUnit_globalKKT {N n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    IsUnit (globalKKT (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))) := by
  obtain ⟨hγRH, hRH_all⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hσ := lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
    (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  rw [globalKKT_def]
  exact Matrix.isUnit_saddleKKT hγRH ((reducedHessianLowerBound_iff _ _ _).mp (hRH_all τ))
    (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp
      (Matrix.hasFullRowRank_of_minRowSingularValue_pos hσ))

/-- Uniform Euclidean operator-norm upper bound `‖globalKKT ...‖ ≤ 1 + 3 * Υ_U`. -/
theorem l2_opNorm_globalKKT_le {N n_x n_u : ℕ}
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {Υ_U : ℝ} (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    ‖globalKKT (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))‖ ≤ 1 + 3 * Υ_U := by
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hH := l2_opNorm_blockDiagHessian_le (B τ) (by linarith) (fun k ↦ ((hB τ).1 k).1) (hB τ).2
  have hG : ‖ocp.constraintJac (kktPrimal (w τ))‖ ≤ 1 + 2 * Υ_U := by
    rw [ocp.constraintJac_eq_dynamicsJacobian hDyn]
    exact l2_opNorm_dynamicsJacobian_le _ _ (by linarith)
      (fun k ↦ ⟨((hB τ).1 k).2.1, ((hB τ).1 k).2.2⟩)
  rw [globalKKT_def]; exact (Matrix.l2_opNorm_saddleKKT_le _ _).trans (by linarith)

/-- Strictly positive lower bound `0 < ‖globalKKT ...‖`. -/
theorem l2_opNorm_globalKKT_pos {N n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_C Υ_U : ℝ} {t_C : ℕ}
    (hCtrl : UniformControllability ocp w γ_C t_C) (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    0 < ‖globalKKT (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))‖ := by
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  rw [globalKKT_def]
  exact lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
    ((sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ).trans
      (Matrix.minRowSingularValue_le_l2_opNorm_saddleKKT _ _))

/-- Inverse operator-norm bound `‖(globalKKT ...)⁻¹‖ ≤ (7 / 20) * psiConst ...`
(naFOTD Lemma 5.1). -/
theorem l2_opNorm_inv_globalKKT_le_seven_twentieths_psi {N n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    ‖(globalKKT (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))))⁻¹‖ ≤
      (7 / 20 : ℝ) *
        psiConst (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))) γ_RH := by
  obtain ⟨hγRH, hRH_all⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hσ := lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
    (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  rw [globalKKT_def, psiConst_def]
  exact (Matrix.l2_opNorm_inv_saddleKKT_le hγRH
    ((reducedHessianLowerBound_iff _ _ _).mp (hRH_all τ)) hσ
    (Matrix.minRowSingularValue_mul_norm_le_norm_transpose_mulVec _)).trans
    (Matrix.saddleKKT_inv_bound_le_seven_twentieths_psi (norm_nonneg _) hγRH hσ)

/-- Uniform upper bound `psiConst ... ≤ psiUpperBound ...`. -/
theorem psiConst_le_psiUpperBound {N n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    psiConst (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))) γ_RH ≤
      psiUpperBound γ_RH γ_C t_C Υ_U := by
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  rw [psiConst_def, psiUpperBound_def]
  exact psi_ratio_mono (norm_nonneg _) (by linarith)
    (l2_opNorm_blockDiagHessian_le (B τ) (by linarith) (fun k ↦ ((hB τ).1 k).1) (hB τ).2)
    hγRH (sigmaMinLower_pos hγC ht1 hΥ) (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)

/-- Uniform upper bound `upsilonConst ... ≤ upsilonUpperBound Υ_U`. -/
theorem upsilonConst_le_upsilonUpperBound {N n_x n_u : ℕ}
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {Υ_U : ℝ} (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    upsilonConst (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))) ≤
      upsilonUpperBound Υ_U := by
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hH := l2_opNorm_blockDiagHessian_le (B τ) (by linarith) (fun k ↦ ((hB τ).1 k).1) (hB τ).2
  have hG : ‖ocp.constraintJac (kktPrimal (w τ))‖ ≤ 1 + 2 * Υ_U := by
    rw [ocp.constraintJac_eq_dynamicsJacobian hDyn]
    exact l2_opNorm_dynamicsJacobian_le _ _ (by linarith)
      (fun k ↦ ⟨((hB τ).1 k).2.1, ((hB τ).1 k).2.2⟩)
  rw [upsilonConst_def, upsilonUpperBound_def]
  exact max_le hG (max_le (by linarith) (by linarith))

/-- Uniform inverse operator-norm bound `‖(globalKKT ...)⁻¹‖ ≤ globalKKTInvBound ...`. -/
theorem l2_opNorm_inv_globalKKT_le {N n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    ‖(globalKKT (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))))⁻¹‖ ≤
      globalKKTInvBound γ_RH γ_C t_C Υ_U := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  rw [globalKKTInvBound_def]
  exact (l2_opNorm_inv_globalKKT_le_seven_twentieths_psi hRH hCtrl hBdd hDyn τ).trans
    (mul_le_mul_of_nonneg_left (psiConst_le_psiUpperBound hγRH hCtrl hBdd hDyn τ) (by norm_num))

/-- Every local saddle-point KKT matrix is invertible for `μ ≥ muBar`. -/
theorem isUnit_localKKT {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ) :
    IsUnit (localKKT ocp P i b μ (B τ) (kktPrimal (w τ))) := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hσ := lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
    (sigmaMinLower_le_localConstraintJac P hCtrl hBdd τ i b)
  rw [localKKT_def, globalKKT_def]
  exact Matrix.isUnit_saddleKKT hγRH
    ((reducedHessianLowerBound_iff _ _ _).mp
      (local_reducedHessianLowerBound P hRH hCtrl hBdd hDyn hμ τ i b))
    (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp
      (Matrix.hasFullRowRank_of_minRowSingularValue_pos hσ))

private lemma l2_opNorm_localModifiedHessian_le {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) {Υ_U μ : ℝ}
    (hΥ : 0 ≤ Υ_U) (hμ : 0 ≤ μ) (B : StageHessianBlocks N n_x n_u)
    (hS : ∀ k : Fin N, ‖B.stage k‖ ≤ Υ_U) (hT : ‖B.term‖ ≤ Υ_U) :
    ‖localModifiedHessian P i b μ B‖ ≤ Υ_U + μ := by
  rw [localModifiedHessian_def]
  exact l2_opNorm_blockDiagHessian_le _ (by linarith)
    (fun k ↦ by rw [localStageHessianBlocks_stage]; exact (hS _).trans (by linarith))
    (l2_opNorm_localStageTerm_le P i b hμ B hS hT)

/-- Uniform Euclidean operator-norm upper bound `‖localKKT ...‖ ≤ 1 + 3 * Υ_U + μ`. -/
theorem l2_opNorm_localKKT_le {N M n_x n_u : ℕ}
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {Υ_U μ : ℝ}
    (hBdd : UniformBoundedness ocp w B Υ_U) (hμ : 0 ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ) :
    ‖localKKT ocp P i b μ (B τ) (kktPrimal (w τ))‖ ≤ 1 + 3 * Υ_U + μ := by
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hH := l2_opNorm_localModifiedHessian_le P i b (by linarith) hμ (B τ)
    (fun k ↦ ((hB τ).1 k).1) (hB τ).2
  have hG : ‖localConstraintJac ocp P i b (kktPrimal (w τ))‖ ≤ 1 + 2 * Υ_U := by
    rw [localConstraintJac_def]
    exact l2_opNorm_dynamicsJacobian_le _ _ (by linarith)
      (fun k ↦ ⟨((hB τ).1 _).2.1, ((hB τ).1 _).2.2⟩)
  rw [localKKT_def, globalKKT_def]; exact (Matrix.l2_opNorm_saddleKKT_le _ _).trans (by linarith)

/-- Uniform inverse operator-norm bound `‖(localKKT ...)⁻¹‖ ≤ localKKTInvBound ...`. -/
theorem l2_opNorm_inv_localKKT_le {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ) :
    ‖(localKKT ocp P i b μ (B τ) (kktPrimal (w τ)))⁻¹‖ ≤
      localKKTInvBound γ_RH γ_C t_C Υ_U μ := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  have hH := l2_opNorm_localModifiedHessian_le P i b (by linarith) hμ0 (B τ)
    (fun k ↦ ((hB τ).1 k).1) (hB τ).2
  have hσ_lo := sigmaMinLower_le_localConstraintJac P hCtrl hBdd τ i b
  have hσ_pos := sigmaMinLower_pos hγC ht1 hΥ
  have hσ := lt_of_lt_of_le hσ_pos hσ_lo
  rw [localKKT_def, globalKKT_def, localKKTInvBound_def]
  exact ((Matrix.l2_opNorm_inv_saddleKKT_le hγRH ((reducedHessianLowerBound_iff _ _ _).mp
      (local_reducedHessianLowerBound P hRH hCtrl hBdd hDyn hμ τ i b)) hσ
      (Matrix.minRowSingularValue_mul_norm_le_norm_transpose_mulVec _)).trans
    (Matrix.saddleKKT_inv_bound_le_seven_twentieths_psi (norm_nonneg _) hγRH hσ)).trans
    (mul_le_mul_of_nonneg_left (psi_ratio_mono (norm_nonneg _) (by linarith) hH hγRH hσ_pos hσ_lo)
      (by norm_num))

end UniformKKTBounds

end Papers.arxiv_2609_33206
