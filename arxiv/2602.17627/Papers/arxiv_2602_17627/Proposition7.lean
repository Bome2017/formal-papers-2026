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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sound Partial Cases of Proposition 7: $L = 0$ Case and Unconditional $N \le 2$ Bound

Formalization of the sound special cases of Section 3.2 (Proposition 7)
of Lakey (`arXiv:2602.17627v1`):
1. The `L = 0` implication `oneNodeReduction_at_zero_of_oneNodeConjecture` from
   `OneNodeConjecture N`, together with its joint non-vacuity witness
   `oneNodeReduction_at_zero_nonvacuous`.
2. The unconditional proof of optimality of `standardTruncatedWH N` for `N ≤ 2`
   (`opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two`).

See `NodeReductionRefutation.lean` and `BlockOptimizerRefutation.lean` for the faithful Case-2
refutations of the general-`N` single-block node-reduction proof step
(`jdl_gabardo_plain.tex:410-418`). General-`N` Proposition 7 depends strictly on that refuted step
and is omitted.

## Main declarations

* `Papers.arxiv_2602_17627.oneNodeReduction_at_zero_of_oneNodeConjecture`,
  `Papers.arxiv_2602_17627.oneNodeReduction_at_zero_nonvacuous`
* `Papers.arxiv_2602_17627.three_div_two_le_opNorm_standardTruncatedWH_two_sq`,
  `Papers.arxiv_2602_17627.opNorm_dyadicTruncatedWH_le_standardTruncatedWH_zero`,
  `Papers.arxiv_2602_17627.opNorm_dyadicTruncatedWH_le_standardTruncatedWH_one`,
  `Papers.arxiv_2602_17627.opNorm_dyadicTruncatedWH_le_standardTruncatedWH_two`,
  `Papers.arxiv_2602_17627.opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two`

## Source correspondence

* `\label{prop:strong_dyad}` (Section 3.2): `oneNodeReduction_at_zero_of_oneNodeConjecture`,
  `oneNodeReduction_at_zero_nonvacuous`,
  `opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two`.
-/

public section

open MeasureTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2602_17627

private theorem walshHadamard_two_entry (n j : Fin (2 ^ 2)) :
    walshHadamard 2 n j =
      (1 / 2 : ℝ) * (((-1 : ℝ) ^ (n.val / 2)) ^ (j.val % 2) *
        ((-1 : ℝ) ^ n.val) ^ (j.val / 2 % 2)) := by
  have h4 : ((2 : ℝ) ^ 2)⁻¹.sqrt = 1 / 2 := by
    rw [Real.sqrt_inv, show ((2 : ℝ) ^ 2) = (2 : ℝ) ^ 2 by rfl, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [walshHadamard_apply, h4, walshSign_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp

/-- At nodal level `L = 0`, `OneNodeConjecture N` directly implies full-matrix norm dominance
`‖dyadicTruncatedWH N r‖ ≤ ‖standardTruncatedWH N‖`. -/
theorem oneNodeReduction_at_zero_of_oneNodeConjecture {N : ℕ}
    (hconj : OneNodeConjecture N) {r : Fin (2 ^ N) → Fin (N + 1)}
    (hnode0 : HasNodeAtLevel N r 0)
    (huniq : ∀ L', HasNodeAtLevel N r L' → L' = 0)
    (hcomp : IsCompleteAboveNodeOn N r Finset.univ 0) :
    ‖dyadicTruncatedWH N r‖ ≤ ‖standardTruncatedWH N‖ := by
  have hsub_eq : ∀ s : Fin (2 ^ N) → Fin (N + 1),
      ‖(dyadicTruncatedWH N s).submatrix id
        (fun j : (Finset.univ : Finset (Fin (2 ^ N))) ↦ j.1)‖ =
      ‖dyadicTruncatedWH N s‖ := by
    intro s
    let A := dyadicTruncatedWH N s
    let B := A.submatrix id (fun j : (Finset.univ : Finset (Fin (2 ^ N))) ↦ j.1)
    let e : {j : Fin (2 ^ N) // j ∈ (Finset.univ : Finset (Fin (2 ^ N)))} ≃ Fin (2 ^ N) :=
      Equiv.subtypeUnivEquiv Finset.mem_univ
    have hle1 : ‖B‖ ≤ ‖A‖ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      let y : EuclideanSpace ℝ (Fin (2 ^ N)) := WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm j))
      have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e.symm (fun j ↦ ‖x.ofLp j‖ ^ 2)
      have hvec : WithLp.toLp 2 (B *ᵥ x.ofLp) = WithLp.toLp 2 (A *ᵥ y.ofLp) := by
        ext n
        simp only [Matrix.mulVec, dotProduct, B, Matrix.submatrix_apply, id_eq, y]
        exact (Equiv.sum_comp e.symm (fun j ↦ A n j.1 * x.ofLp j)).symm
      change ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖
      rw [hvec, ← hy_norm]; exact A.l2_opNorm_mulVec y
    have hle2 : ‖A‖ ≤ ‖B‖ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun y ↦ ?_
      let x : EuclideanSpace ℝ (Finset.univ : Finset (Fin (2 ^ N))) :=
        WithLp.toLp 2 (fun j ↦ y.ofLp (e j))
      have hx_norm : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e (fun j ↦ ‖y.ofLp j‖ ^ 2)
      have hvec : WithLp.toLp 2 (A *ᵥ y.ofLp) = WithLp.toLp 2 (B *ᵥ x.ofLp) := by
        ext n
        simp only [Matrix.mulVec, dotProduct, B, Matrix.submatrix_apply, id_eq, x]
        exact (Equiv.sum_comp e (fun j ↦ A n j * y.ofLp j)).symm
      change ‖WithLp.toLp 2 (A *ᵥ y.ofLp)‖ ≤ ‖B‖ * ‖y‖
      rw [hvec, ← hx_norm]; exact B.l2_opNorm_mulVec x
    exact le_antisymm hle1 hle2
  have h0N : 0 < N := ((hasNodeAtLevel_iff N r 0).mp hnode0).1
  rw [oneNodeConjecture_def] at hconj
  obtain ⟨_, _, _, _, r', _, _, _, hcomp', hnorm⟩ :=
    hconj r Finset.univ 0 h0N ((hasNodeAtLevelOn_univ_iff N r 0).mpr hnode0)
      (fun L' hL' ↦ huniq L' ((hasNodeAtLevelOn_univ_iff N r L').mp hL')) hcomp
  have hfilt : (Finset.univ.filter fun j : Fin (2 ^ N) ↦ 0 ≤ (r j).val) = Finset.univ := by
    ext j; simp
  rw [hfilt] at hcomp'
  rw [hsub_eq r, hsub_eq r'] at hnorm
  exact hnorm.trans_eq
    (opNorm_dyadicTruncatedWH_eq_standardTruncatedWH_of_isCompleteBranch_univ hcomp')

/-- Non-vacuity witness for `oneNodeReduction_at_zero_of_oneNodeConjecture`: the `N = 3, K = 0`
two-branch exponent map `![3, 2, 1, 1, 3, 0, 0, 0]` (`B_{2, 0}`) has a unique node at level `0`
and satisfies `IsCompleteAboveNodeOn 3 r Finset.univ 0`. -/
theorem oneNodeReduction_at_zero_nonvacuous :
    let r : Fin (2 ^ 3) → Fin 4 := ![3, 2, 1, 1, 3, 0, 0, 0]
    HasNodeAtLevel 3 r 0 ∧
    (∀ L', HasNodeAtLevel 3 r L' → L' = 0) ∧
    IsCompleteAboveNodeOn 3 r Finset.univ 0 := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · exact (hasNodeAtLevel_iff 3 r 0).mpr
      ⟨by omega, 0, 4, by decide, by decide, by decide, by decide⟩
  · intro L' hL'
    obtain ⟨hL'3, j, k, hrj, hrk, hdiv, hne⟩ := (hasNodeAtLevel_iff 3 r L').mp hL'
    interval_cases L'
    · rfl
    · fin_cases j <;> fin_cases k <;> simp [r] at hrj hrk hdiv hne
    · fin_cases j <;> fin_cases k <;> simp [r] at hrj hrk hdiv hne
  · rw [isCompleteAboveNodeOn_def]
    intro Cabove B hB_sub hB_br hB_max
    have hCab_eq : Cabove = ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by
      ext j; simp only [Cabove, Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases j <;> decide
    have h4_orth : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 8)),
        (fun n ↦ dyadicTruncatedWH 3 r n 4) ⬝ᵥ (fun n ↦ dyadicTruncatedWH 3 r n j) = 0 := by
      intro j hj
      by_contra hdot
      have hdiv := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff 3 r 4 j).mp hdot
      fin_cases j
      · exact (by decide : ¬ _) hdiv
      · exact (by decide : ¬ _) hdiv
      · exact (by decide : ¬ _) hdiv
      · exact (by decide : ¬ _) hdiv
      · simp at hj
      · simp at hj
      · simp at hj
      · simp at hj
    have h0123_br : IsBranch 3 r {0, 1, 2, 3} := by
      rw [isBranch_iff_div]
      intro j hj k hk
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
      rcases hj' with rfl | rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl | rfl <;> decide
    have h4_br : IsBranch 3 r {4} := by
      rw [isBranch_iff_div]; intro j hj k hk
      simp only [Finset.mem_singleton] at hj hk; subst hj hk; rfl
    have hB_cases : B = {4} ∨ B = {0, 1, 2, 3} := by
      by_cases h4 : (4 : Fin 8) ∈ B
      · refine Or.inl (Finset.Subset.antisymm (fun j hj ↦ ?_) (Finset.singleton_subset_iff.mpr h4))
        have hjC : j ∈ Cabove := hB_sub hj
        rw [hCab_eq] at hjC
        rcases Finset.mem_insert.mp hjC with rfl | hjC
        · exfalso; exact (isBranch_def 3 r B).mp hB_br 4 h4 0 hj (h4_orth 0 (by decide))
        · rcases Finset.mem_insert.mp hjC with rfl | hjC
          · exfalso; exact (isBranch_def 3 r B).mp hB_br 4 h4 1 hj (h4_orth 1 (by decide))
          · rcases Finset.mem_insert.mp hjC with rfl | hjC
            · exfalso; exact (isBranch_def 3 r B).mp hB_br 4 h4 2 hj (h4_orth 2 (by decide))
            · rcases Finset.mem_insert.mp hjC with rfl | hjC
              · exfalso; exact (isBranch_def 3 r B).mp hB_br 4 h4 3 hj (h4_orth 3 (by decide))
              · exact hjC
      · have hsub0123 : B ⊆ {0, 1, 2, 3} := by
          intro j hj
          have hjC := hB_sub hj
          rw [hCab_eq] at hjC
          fin_cases j <;> simp_all
        refine Or.inr (Finset.Subset.antisymm hsub0123 fun x hx ↦ ?_)
        by_contra hxB
        have hxCab : x ∈ Cabove := by rw [hCab_eq]; fin_cases x <;> simp_all
        have hbr_ins : IsBranch 3 r (insert x B) := by
          rw [isBranch_iff_div]
          intro j hj k hk
          have hj' : j ∈ ({0, 1, 2, 3} : Finset (Fin 8)) := by
            rcases Finset.mem_insert.mp hj with rfl | hjB <;> [exact hx; exact hsub0123 hjB]
          have hk' : k ∈ ({0, 1, 2, 3} : Finset (Fin 8)) := by
            rcases Finset.mem_insert.mp hk with rfl | hkB <;> [exact hx; exact hsub0123 hkB]
          exact (isBranch_iff_div 3 r {0, 1, 2, 3}).mp h0123_br j hj' k hk'
        exact hB_max x hxCab hxB hbr_ins
    rcases hB_cases with rfl | rfl
    · refine (isCompleteBranch_def 3 r {4}).mpr ⟨h4_br, fun j hj r'' hr'' ↦ ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      have h4 : (r 4).val = 3 := rfl
      rw [h4] at hr''; have := r''.isLt; omega
    · refine (isCompleteBranch_def 3 r {0, 1, 2, 3}).mpr ⟨h0123_br, fun j hj r'' hr'' ↦ ?_⟩
      refine ⟨0, by decide, ?_⟩
      by_contra hdot
      have hdiv := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff 3
        (Function.update r j r'') j 0).mp hdot
      have hj0 : j ≠ 0 := by
        rintro rfl
        have h0 : (r 0).val = 3 := rfl
        rw [h0] at hr''; have := r''.isLt; omega
      simp only [Function.update_self, Function.update_of_ne hj0.symm] at hdiv
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by
        have hj'' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
        rcases hj'' with rfl | h1 | h2 | h3
        · exact False.elim (hj0 rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      rcases hj' with rfl | rfl | rfl
      · have h1 : (r 1).val = 2 := rfl
        rw [h1] at hr''
        have hr''3 : r'' = 3 := Fin.ext (by change r''.val = 3; have := r''.isLt; omega)
        subst hr''3; exact absurd hdiv (by decide)
      · have h2 : (r 2).val = 1 := rfl
        rw [h2] at hr''
        have hr''23 : r'' = 2 ∨ r'' = 3 := by
          rcases (by have := r''.isLt; omega : r''.val = 2 ∨ r''.val = 3) with h | h <;>
            [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
        rcases hr''23 with rfl | rfl <;> exact absurd hdiv (by decide)
      · have h3 : (r 3).val = 1 := rfl
        rw [h3] at hr''
        have hr''23 : r'' = 2 ∨ r'' = 3 := by
          rcases (by have := r''.isLt; omega : r''.val = 2 ∨ r''.val = 3) with h | h <;>
            [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
        rcases hr''23 with rfl | rfl <;> exact absurd hdiv (by decide)

/-! ### Unconditional Optimality of $W_N^{\mathrm{opt}}$ for $N \le 2$ -/

private theorem opNorm_sq_le_of_mulVec_sq_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Fin n → ℝ, ∑ i : Fin m, (∑ j : Fin n, A i j * x j) ^ 2 ≤
      c * ∑ j : Fin n, x j ^ 2) : ‖A‖ ^ 2 ≤ c := by
  have hnorm : ‖A‖ ≤ Real.sqrt c := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt hc, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]; exact h x.ofLp
  calc ‖A‖ ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hnorm 2
    _ = c := Real.sq_sqrt hc

private theorem le_opNorm_sq_of_witness {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) {c : ℝ} (hv : 0 < ∑ j : Fin n, v j ^ 2)
    (h : c * ∑ j : Fin n, v j ^ 2 ≤ ∑ i : Fin m, (∑ j : Fin n, A i j * v j) ^ 2) :
    c ≤ ‖A‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin n, v j ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [x]
  have hAx_sq : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 =
      ∑ i : Fin m, (∑ j : Fin n, A i j * v j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, x]
  have hle : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
  rw [hAx_sq, mul_pow, hx_sq] at hle; nlinarith

/-- Unconditional optimality of `standardTruncatedWH 0` (`N = 0`). -/
theorem opNorm_dyadicTruncatedWH_le_standardTruncatedWH_zero (r : Fin (2 ^ 0) → Fin 1) :
    ‖dyadicTruncatedWH 0 r‖ ≤ ‖standardTruncatedWH 0‖ := by
  have heq : r = standardTruncatedExp 0 := by
    ext j; fin_cases j
    have hr0 : (r 0).val = 0 := by have := (r 0).isLt; omega
    have hs0 : (standardTruncatedExp 0 0).val = 0 := by simp
    exact hr0.trans hs0.symm
  rw [heq, standardTruncatedWH_def]

/-- Unconditional optimality of `standardTruncatedWH 1` (`N = 1`). -/
theorem opNorm_dyadicTruncatedWH_le_standardTruncatedWH_one (r : Fin (2 ^ 1) → Fin 2) :
    ‖dyadicTruncatedWH 1 r‖ ≤ ‖standardTruncatedWH 1‖ := by
  obtain ⟨v0, hv0⟩ : ∃ v0, r 0 = v0 := ⟨r 0, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1, r 1 = v1 := ⟨r 1, rfl⟩
  fin_cases v0 <;> fin_cases v1
  · have hr : r = ![0, 0] := by ext i; fin_cases i <;> simp [hv0, hv1]
    rw [hr]; exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_isBranch (by
      rw [isBranch_iff_div]; decide)
  · have hr : r = ![0, 1] := by ext i; fin_cases i <;> simp [hv0, hv1]
    rw [← opNorm_dyadicTruncatedWH_comp_xorFin 1 r 1, hr]
    have hx0 : xorFin 1 1 0 = 1 := Fin.ext (by simp [val_xorFin])
    have hx1 : xorFin 1 1 1 = 0 := Fin.ext (by simp [val_xorFin])
    have hinv : (fun j ↦ (![0, 1] : Fin 2 → Fin 2) (xorFin 1 1 j)) = ![1, 0] := by
      funext i; fin_cases i <;> simp [hx0, hx1]
    rw [hinv]; exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_isBranch (by
      rw [isBranch_iff_div]; decide)
  · have hr : r = ![1, 0] := by ext i; fin_cases i <;> simp [hv0, hv1]
    rw [hr]; exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_isBranch (by
      rw [isBranch_iff_div]; decide)
  · have hr : r = ![1, 1] := by ext i; fin_cases i <;> simp [hv0, hv1]
    have hwh : dyadicTruncatedWH 1 r = walshHadamard 1 := by
      ext n j
      fin_cases n <;> fin_cases j <;> simp [hr, dyadicTruncatedWH_apply]
    rw [hwh, opNorm_walshHadamard]; exact one_le_opNorm_standardTruncatedWH 1

/-- Lower bound `3/2 ≤ ‖W_2^{opt}‖²` witnessed by `(2, 1, 1, 1)ᵀ`. -/
theorem three_div_two_le_opNorm_standardTruncatedWH_two_sq :
    (3 / 2 : ℝ) ≤ ‖standardTruncatedWH 2‖ ^ 2 := by
  let W : Matrix (Fin 4) (Fin 4) ℝ := standardTruncatedWH 2
  change (3 / 2 : ℝ) ≤ ‖W‖ ^ 2
  have he0 : standardTruncatedExp 2 0 = 2 := by
    rw [Fin.ext_iff, standardTruncatedExp_zero]; rfl
  have he1 : standardTruncatedExp 2 1 = 1 := by
    rw [Fin.ext_iff, show (1 : Fin (2 ^ 2)) = ⟨1, by omega⟩ from rfl,
      standardTruncatedExp_one (N := 2) (by omega)]; rfl
  have he2 : standardTruncatedExp 2 2 = 0 := by
    rw [Fin.ext_iff, standardTruncatedExp_of_pow_le (N := 2) (k := 1) (j := (2 : Fin 4))
      (by norm_num) (by norm_num)]; rfl
  have he3 : standardTruncatedExp 2 3 = 0 := by
    rw [Fin.ext_iff, standardTruncatedExp_of_pow_le (N := 2) (k := 1) (j := (3 : Fin 4))
      (by norm_num) (by norm_num)]; rfl
  refine le_opNorm_sq_of_witness W ![2, 1, 1, 1] ?_ ?_
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]; norm_num
  · simp only [W, standardTruncatedWH_apply, Fin.sum_univ_four, walshHadamard_two_entry,
      he0, he1, he2, he3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]; norm_num

private theorem dyadicTruncatedWH_two_row0_sum (r : Fin 4 → Fin 3) (x : Fin 4 → ℝ) :
    (∑ j : Fin 4, dyadicTruncatedWH 2 r 0 j * x j) = (x 0 + x 1 + x 2 + x 3) / 2 := by
  rw [Fin.sum_univ_four]
  have hj : ∀ j : Fin 4, dyadicTruncatedWH 2 r 0 j = 1 / 2 := fun j ↦ by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]; fin_cases j <;> simp
  simp_rw [hj]; ring

private theorem dyadicTruncatedWH_two_row1_sum (r : Fin 4 → Fin 3) (x : Fin 4 → ℝ) :
    (∑ j : Fin 4, dyadicTruncatedWH 2 r 1 j * x j) =
      ((if 1 ≤ (r 0).val then (1 : ℝ) else 0) * x 0 +
       (if 1 ≤ (r 1).val then (1 : ℝ) else 0) * x 1 -
       (if 1 ≤ (r 2).val then (1 : ℝ) else 0) * x 2 -
       (if 1 ≤ (r 3).val then (1 : ℝ) else 0) * x 3) / 2 := by
  rw [Fin.sum_univ_four]
  have hj : ∀ j : Fin 4, dyadicTruncatedWH 2 r 1 j =
      (if j.val < 2 then 1 / 2 else -(1 / 2)) * (if 1 ≤ (r j).val then 1 else 0) := fun j ↦ by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    fin_cases j <;> (dsimp only; generalize r _ = v; fin_cases v <;> simp)
  simp_rw [hj]
  generalize (if 1 ≤ (r 0).val then (1 : ℝ) else 0) = d0
  generalize (if 1 ≤ (r 1).val then (1 : ℝ) else 0) = d1
  generalize (if 1 ≤ (r 2).val then (1 : ℝ) else 0) = d2
  generalize (if 1 ≤ (r 3).val then (1 : ℝ) else 0) = d3
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  ring

private theorem dyadicTruncatedWH_two_row2_sum {r : Fin 4 → Fin 3} (hr0 : r 0 = 2)
    (x : Fin 4 → ℝ) :
    (∑ j : Fin 4, dyadicTruncatedWH 2 r 2 j * x j) =
      (x 0 - (if r 1 = 2 then (1 : ℝ) else 0) * x 1 +
       (if r 2 = 2 then (1 : ℝ) else 0) * x 2 -
       (if r 3 = 2 then (1 : ℝ) else 0) * x 3) / 2 := by
  rw [Fin.sum_univ_four]
  have h0 : dyadicTruncatedWH 2 r 2 0 = 1 / 2 := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]; simp [hr0]
  have h1 : dyadicTruncatedWH 2 r 2 1 = -(1 / 2) * (if r 1 = 2 then (1 : ℝ) else 0) := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    obtain ⟨v, hv⟩ : ∃ v, r 1 = v := ⟨r 1, rfl⟩; fin_cases v <;> simp [hv]
  have h2 : dyadicTruncatedWH 2 r 2 2 = (1 / 2) * (if r 2 = 2 then (1 : ℝ) else 0) := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    obtain ⟨v, hv⟩ : ∃ v, r 2 = v := ⟨r 2, rfl⟩; fin_cases v <;> simp [hv]
  have h3 : dyadicTruncatedWH 2 r 2 3 = -(1 / 2) * (if r 3 = 2 then (1 : ℝ) else 0) := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    obtain ⟨v, hv⟩ : ∃ v, r 3 = v := ⟨r 3, rfl⟩; fin_cases v <;> simp [hv]
  rw [h0, h1, h2, h3]; ring

private theorem dyadicTruncatedWH_two_row3_sum {r : Fin 4 → Fin 3} (hr0 : r 0 = 2)
    (x : Fin 4 → ℝ) :
    (∑ j : Fin 4, dyadicTruncatedWH 2 r 3 j * x j) =
      (x 0 - (if r 1 = 2 then (1 : ℝ) else 0) * x 1 -
       (if r 2 = 2 then (1 : ℝ) else 0) * x 2 +
       (if r 3 = 2 then (1 : ℝ) else 0) * x 3) / 2 := by
  rw [Fin.sum_univ_four]
  have h0 : dyadicTruncatedWH 2 r 3 0 = 1 / 2 := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]; simp [hr0]
  have h1 : dyadicTruncatedWH 2 r 3 1 = -(1 / 2) * (if r 1 = 2 then (1 : ℝ) else 0) := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    obtain ⟨v, hv⟩ : ∃ v, r 1 = v := ⟨r 1, rfl⟩
    fin_cases v <;> simp [hv]
  have h2 : dyadicTruncatedWH 2 r 3 2 = -(1 / 2) * (if r 2 = 2 then (1 : ℝ) else 0) := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    by_cases hr2 : r 2 = 2
    · rw [ite_eq_left (by simp [hr2]), ite_eq_left hr2]; norm_num
    · have hle1 : (r 2).val ≤ 1 := by have := (r 2).isLt; omega
      have hnot : ¬ ((3 : Fin 4).val < 2 ^ (r 2).val) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle1; norm_num at this; omega
      rw [ite_eq_right (fun h ↦ False.elim (hnot h)), ite_eq_right (fun h ↦ False.elim (hr2 h)),
        mul_zero]
  have h3 : dyadicTruncatedWH 2 r 3 3 = (1 / 2) * (if r 3 = 2 then (1 : ℝ) else 0) := by
    rw [dyadicTruncatedWH_apply, walshHadamard_two_entry]
    by_cases hr3 : r 3 = 2
    · rw [ite_eq_left (by simp [hr3]), ite_eq_left hr3]; norm_num
    · have hle1 : (r 3).val ≤ 1 := by have := (r 3).isLt; omega
      have hnot : ¬ ((3 : Fin 4).val < 2 ^ (r 3).val) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle1; norm_num at this; omega
      rw [ite_eq_right (fun h ↦ False.elim (hnot h)), ite_eq_right (fun h ↦ False.elim (hr3 h)),
        mul_zero]
  rw [h0, h1, h2, h3]; ring

private theorem quad_bound_le_one {d0 d1 d2 d3 : ℝ}
    (hd0 : d0 = 0 ∨ d0 = 1) (hd1 : d1 = 0 ∨ d1 = 1)
    (hd2 : d2 = 0 ∨ d2 = 1) (hd3 : d3 = 0 ∨ d3 = 1) (x0 x1 x2 x3 : ℝ) :
    (x0 + x1 + x2 + x3) ^ 2 + (d0 * x0 + d1 * x1 - d2 * x2 - d3 * x3) ^ 2 ≤
      6 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  have h01 : (d0 = 1 ∧ d1 = 1) ∨
      ((x0 + x1) ^ 2 + (d0 * x0 + d1 * x1) ^ 2 ≤ 3 * (x0 ^ 2 + x1 ^ 2)) := by
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl
    · right; linarith [sq_nonneg (x0 - x1), sq_nonneg x0, sq_nonneg x1]
    · right; linarith [sq_nonneg (x0 - x1), sq_nonneg x0, sq_nonneg x1]
    · right; linarith [sq_nonneg (x0 - x1), sq_nonneg x0, sq_nonneg x1]
    · left; exact ⟨rfl, rfl⟩
  have h23 : (d2 = 1 ∧ d3 = 1) ∨
      ((x2 + x3) ^ 2 + (d2 * x2 + d3 * x3) ^ 2 ≤ 3 * (x2 ^ 2 + x3 ^ 2)) := by
    rcases hd2 with rfl | rfl <;> rcases hd3 with rfl | rfl
    · right; linarith [sq_nonneg (x2 - x3), sq_nonneg x2, sq_nonneg x3]
    · right; linarith [sq_nonneg (x2 - x3), sq_nonneg x2, sq_nonneg x3]
    · right; linarith [sq_nonneg (x2 - x3), sq_nonneg x2, sq_nonneg x3]
    · left; exact ⟨rfl, rfl⟩
  rcases h01 with ⟨rfl, rfl⟩ | hb01 <;> rcases h23 with ⟨rfl, rfl⟩ | hb23
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x2 - x3), sq_nonneg x0, sq_nonneg x1,
      sq_nonneg x2, sq_nonneg x3]
  · rcases hd2 with rfl | rfl <;> rcases hd3 with rfl | rfl <;>
      linarith [sq_nonneg (x0 - x1), sq_nonneg (x2 - x3), sq_nonneg x0, sq_nonneg x1,
        sq_nonneg x2, sq_nonneg x3, sq_nonneg (x0 + x1 - x2 - x3),
        sq_nonneg (x0 + x1 - x2), sq_nonneg (x0 + x1 - x3)]
  · rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;>
      linarith [sq_nonneg (x2 - x3), sq_nonneg (x0 - x1), sq_nonneg x0, sq_nonneg x1,
        sq_nonneg x2, sq_nonneg x3, sq_nonneg (x2 + x3 - x0 - x1),
        sq_nonneg (x2 + x3 - x0), sq_nonneg (x2 + x3 - x1)]
  · linarith [sq_nonneg ((x0 + x1) - (x2 + x3)),
      sq_nonneg ((d0 * x0 + d1 * x1) + (d2 * x2 + d3 * x3))]

private theorem opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_le_one
    {r : Fin 4 → Fin 3} (hle : ∀ j, (r j).val ≤ 1) :
    ‖dyadicTruncatedWH 2 r‖ ^ 2 ≤ 3 / 2 := by
  refine opNorm_sq_le_of_mulVec_sq_le (m := 4) (n := 4)
    (dyadicTruncatedWH 2 r) (by norm_num) fun x ↦ ?_
  let d : Fin 4 → ℝ := fun j ↦ if 1 ≤ (r j).val then 1 else 0
  have hd : ∀ j, d j = 0 ∨ d j = 1 := fun j ↦ by dsimp only [d]; split_ifs <;> simp
  have hd_def : ∀ j, (if 1 ≤ (r j).val then (1 : ℝ) else 0) = d j := fun _ ↦ rfl
  have hrow2 : (∑ j : Fin 4, dyadicTruncatedWH 2 r 2 j * x j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hnot : ¬ (2 < 2 ^ (r j).val) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hle j); norm_num at this; omega
      rw [dyadicTruncatedWH_apply, ite_eq_right (by simpa using hnot), zero_mul]
  have hrow3 : (∑ j : Fin 4, dyadicTruncatedWH 2 r 3 j * x j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hnot : ¬ (3 < 2 ^ (r j).val) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hle j); norm_num at this; omega
      rw [dyadicTruncatedWH_apply, ite_eq_right (by simpa using hnot), zero_mul]
  rw [Fin.sum_univ_four, Fin.sum_univ_four (f := fun j ↦ x j ^ 2),
    dyadicTruncatedWH_two_row0_sum, dyadicTruncatedWH_two_row1_sum,
    hrow2, hrow3, hd_def 0, hd_def 1, hd_def 2, hd_def 3]
  have hid : ((x 0 + x 1 + x 2 + x 3) / 2) ^ 2 +
      ((d 0 * x 0 + d 1 * x 1 - d 2 * x 2 - d 3 * x 3) / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 =
      ((x 0 + x 1 + x 2 + x 3) ^ 2 +
        (d 0 * x 0 + d 1 * x 1 - d 2 * x 2 - d 3 * x 3) ^ 2) / 4 := by ring
  rw [hid]
  linarith [quad_bound_le_one (hd 0) (hd 1) (hd 2) (hd 3) (x 0) (x 1) (x 2) (x 3)]

private theorem opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_top_branch
    {r : Fin 4 → Fin 3} (hr0 : r 0 = 2) (hr1 : r 1 = 2) :
    ‖dyadicTruncatedWH 2 r‖ ^ 2 ≤ 3 / 2 := by
  refine opNorm_sq_le_of_mulVec_sq_le (m := 4) (n := 4)
    (dyadicTruncatedWH 2 r) (by norm_num) fun x ↦ ?_
  let d : Fin 4 → ℝ := fun j ↦ if 1 ≤ (r j).val then 1 else 0
  let e : Fin 4 → ℝ := fun j ↦ if r j = 2 then 1 else 0
  have hde : ∀ j, (d j = 0 ∧ e j = 0) ∨ (d j = 1 ∧ e j = 0) ∨ (d j = 1 ∧ e j = 1) := by
    intro j
    have hv : r j = 0 ∨ r j = 1 ∨ r j = 2 := by
      obtain ⟨v, hv⟩ : ∃ v, r j = v := ⟨r j, rfl⟩; fin_cases v <;> simp [hv]
    rcases hv with h | h | h <;> simp [d, e, h]
  have hd_def : ∀ j, (if 1 ≤ (r j).val then (1 : ℝ) else 0) = d j := fun _ ↦ rfl
  have he_def : ∀ j, (if r j = 2 then (1 : ℝ) else 0) = e j := fun _ ↦ rfl
  have hd0 : d 0 = 1 := by simp [d, hr0]
  have hd1 : d 1 = 1 := by simp [d, hr1]
  have he1 : e 1 = 1 := by simp [e, hr1]
  rw [Fin.sum_univ_four, Fin.sum_univ_four (f := fun j ↦ x j ^ 2),
    dyadicTruncatedWH_two_row0_sum, dyadicTruncatedWH_two_row1_sum,
    dyadicTruncatedWH_two_row2_sum hr0, dyadicTruncatedWH_two_row3_sum hr0,
    hd_def 0, hd_def 1, hd_def 2, hd_def 3, he_def 1, he_def 2, he_def 3, hd0, hd1, he1]
  rcases hde 2 with ⟨hd2, he2⟩ | ⟨hd2, he2⟩ | ⟨hd2, he2⟩ <;>
    rcases hde 3 with ⟨hd3, he3⟩ | ⟨hd3, he3⟩ | ⟨hd3, he3⟩ <;>
    rw [hd2, he2, hd3, he3] <;>
    linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1),
      sq_nonneg (x 0 + x 1 - x 2 - x 3), sq_nonneg (x 0 + x 1 - x 2),
      sq_nonneg (x 0 + x 1 - x 3), sq_nonneg (x 2 - x 3),
      sq_nonneg (x 2), sq_nonneg (x 3)]

private theorem quad_bound_root_mid_zero {d1 d2 d3 : ℝ}
    (hd1 : d1 = 0 ∨ d1 = 1) (hd2 : d2 = 0 ∨ d2 = 1) (hd3 : d3 = 0 ∨ d3 = 1)
    (hne : ¬ (d2 = 0 ∧ d3 = 0)) (x0 x1 x2 x3 : ℝ) :
    ((x0 + x1 + x2 + x3) / 2) ^ 2 + ((x0 + d1 * x1 - d2 * x2 - d3 * x3) / 2) ^ 2 +
      x0 ^ 2 / 2 ≤ (3 / 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;> rcases hd3 with rfl | rfl
  · exact False.elim (hne ⟨rfl, rfl⟩)
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x1 - x2),
      sq_nonneg (x1 - x3), sq_nonneg (x2 - x3), sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x3), sq_nonneg (x1 - x2),
      sq_nonneg (x1 - x3), sq_nonneg (x2 - x3), sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x1 - x2 - x3), sq_nonneg (x2 - x3),
      sq_nonneg x0, sq_nonneg x1]
  · exact False.elim (hne ⟨rfl, rfl⟩)
  · linarith [sq_nonneg (2 * x0 - 2 * x1 - x2), sq_nonneg (x1 - x2),
      sq_nonneg (2 * x2 - x3), sq_nonneg x2, sq_nonneg x3]
  · linarith [sq_nonneg (2 * x0 - 2 * x1 - x3), sq_nonneg (x1 - x3),
      sq_nonneg (2 * x3 - x2), sq_nonneg x2, sq_nonneg x3]
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x2 - x3), sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]

private theorem quad_bound_root_mid_one {d1 d3 : ℝ}
    (hd1 : d1 = 0 ∨ d1 = 1) (hd3 : d3 = 0 ∨ d3 = 1) (x0 x1 x2 x3 : ℝ) :
    ((x0 + x1 + x2 + x3) / 2) ^ 2 + ((x0 + d1 * x1 - x2 - d3 * x3) / 2) ^ 2 +
      (x0 ^ 2 + x2 ^ 2) / 2 ≤ (3 / 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  rcases hd1 with rfl | rfl <;> rcases hd3 with rfl | rfl
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x3), sq_nonneg (x1 - x2),
      sq_nonneg (x1 - x3), sq_nonneg (x2 - x3), sq_nonneg x1, sq_nonneg x3]
  · linarith [sq_nonneg (2 * x2 - 2 * x3 - x1), sq_nonneg (x3 - x1), sq_nonneg (x0 - x1),
      sq_nonneg x0, sq_nonneg x1]
  · linarith [sq_nonneg (2 * x0 - 2 * x1 - x3), sq_nonneg (x1 - x3), sq_nonneg (2 * x2 - x3),
      sq_nonneg x3]
  · linarith [sq_nonneg (x0 - x1), sq_nonneg (x2 - x3), sq_nonneg x1, sq_nonneg x3]

private theorem opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_root_node
    {r : Fin 4 → Fin 3} (hr0 : r 0 = 2) (hr1 : (r 1).val ≤ 1)
    (h23 : ¬ (r 2 = 2 ∧ r 3 = 2)) (h23_pos : 1 ≤ (r 2).val ∨ 1 ≤ (r 3).val) :
    ‖dyadicTruncatedWH 2 r‖ ^ 2 ≤ 3 / 2 := by
  refine opNorm_sq_le_of_mulVec_sq_le (m := 4) (n := 4)
    (dyadicTruncatedWH 2 r) (by norm_num) fun x ↦ ?_
  let d : Fin 4 → ℝ := fun j ↦ if 1 ≤ (r j).val then 1 else 0
  let e : Fin 4 → ℝ := fun j ↦ if r j = 2 then 1 else 0
  have hd : ∀ j, d j = 0 ∨ d j = 1 := fun j ↦ by dsimp only [d]; split_ifs <;> simp
  have he : ∀ j, e j = 0 ∨ e j = 1 := fun j ↦ by dsimp only [e]; split_ifs <;> simp
  have hd23 : ¬ (d 2 = 0 ∧ d 3 = 0) := by
    rintro ⟨h2, h3⟩; dsimp only [d] at h2 h3
    rcases h23_pos with h | h <;> [simp [h] at h2; simp [h] at h3]
  have he23 : ¬ (e 2 = 1 ∧ e 3 = 1) := by
    rintro ⟨h2, h3⟩; dsimp only [e] at h2 h3
    by_cases h2' : r 2 = 2
    · by_cases h3' : r 3 = 2
      · exact h23 ⟨h2', h3'⟩
      · simp [h3'] at h3
    · simp [h2'] at h2
  have hed : ∀ j, e j = 1 → d j = 1 := fun j hj ↦ by
    dsimp only [e, d] at hj ⊢
    by_cases hrj : r j = 2
    · simp [hrj]
    · simp [hrj] at hj
  have hr1_ne2 : r 1 ≠ 2 := by intro h; rw [h] at hr1; omega
  have hd_def : ∀ j, (if 1 ≤ (r j).val then (1 : ℝ) else 0) = d j := fun _ ↦ rfl
  have he_def : ∀ j, (if r j = 2 then (1 : ℝ) else 0) = e j := fun _ ↦ rfl
  have hd0 : d 0 = 1 := by simp [d, hr0]
  have he1 : e 1 = 0 := by simp [e, hr1_ne2]
  rw [Fin.sum_univ_four, Fin.sum_univ_four (f := fun j ↦ x j ^ 2),
    dyadicTruncatedWH_two_row0_sum, dyadicTruncatedWH_two_row1_sum,
    dyadicTruncatedWH_two_row2_sum hr0, dyadicTruncatedWH_two_row3_sum hr0,
    hd_def 0, hd_def 1, hd_def 2, hd_def 3, he_def 1, he_def 2, he_def 3, hd0, he1]
  have hid : ((x 0 + x 1 + x 2 + x 3) / 2) ^ 2 +
      ((1 * x 0 + d 1 * x 1 - d 2 * x 2 - d 3 * x 3) / 2) ^ 2 +
      ((x 0 - 0 * x 1 + e 2 * x 2 - e 3 * x 3) / 2) ^ 2 +
      ((x 0 - 0 * x 1 - e 2 * x 2 + e 3 * x 3) / 2) ^ 2 =
      ((x 0 + x 1 + x 2 + x 3) / 2) ^ 2 +
      ((x 0 + d 1 * x 1 - d 2 * x 2 - d 3 * x 3) / 2) ^ 2 +
      (x 0 ^ 2 + (e 2 * x 2 - e 3 * x 3) ^ 2) / 2 := by
    ring
  rw [hid]
  rcases he 2 with he2v | he2v <;> rcases he 3 with he3v | he3v
  · rw [he2v, he3v]
    have hq : (x 0 ^ 2 + (0 * x 2 - 0 * x 3) ^ 2) / 2 = x 0 ^ 2 / 2 := by ring
    rw [hq]; linarith [quad_bound_root_mid_zero (hd 1) (hd 2) (hd 3) hd23 (x 0) (x 1) (x 2) (x 3)]
  · have hd3 := hed 3 he3v; rw [he2v, he3v, hd3]
    have hq : (x 0 ^ 2 + (0 * x 2 - 1 * x 3) ^ 2) / 2 = (x 0 ^ 2 + x 3 ^ 2) / 2 := by ring
    have hq2 : ((x 0 + x 1 + x 2 + x 3) / 2) ^ 2 +
        ((x 0 + d 1 * x 1 - d 2 * x 2 - 1 * x 3) / 2) ^ 2 =
        ((x 0 + x 1 + x 3 + x 2) / 2) ^ 2 +
        ((x 0 + d 1 * x 1 - x 3 - d 2 * x 2) / 2) ^ 2 := by ring
    have hq3 : (3 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) =
        (3 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 + x 2 ^ 2) := by ring
    rw [hq, hq2, hq3]; linarith [quad_bound_root_mid_one (hd 1) (hd 2) (x 0) (x 1) (x 3) (x 2)]
  · have hd2 := hed 2 he2v; rw [he2v, he3v, hd2]
    have hq : (x 0 ^ 2 + (1 * x 2 - 0 * x 3) ^ 2) / 2 = (x 0 ^ 2 + x 2 ^ 2) / 2 := by ring
    have hq2 : ((x 0 + d 1 * x 1 - 1 * x 2 - d 3 * x 3) / 2) ^ 2 =
        ((x 0 + d 1 * x 1 - x 2 - d 3 * x 3) / 2) ^ 2 := by ring
    rw [hq, hq2]; linarith [quad_bound_root_mid_one (hd 1) (hd 3) (x 0) (x 1) (x 2) (x 3)]
  · exact False.elim (he23 ⟨he2v, he3v⟩)

private theorem xor_fin4_div2_eq (m j k : Fin 4) :
    (j.val ^^^ m.val) / 2 = (k.val ^^^ m.val) / 2 ↔ j.val / 2 = k.val / 2 := by
  fin_cases m <;> fin_cases j <;> fin_cases k <;> decide

private theorem xor_fin4_val_eq (m j k : Fin 4) :
    j.val ^^^ m.val = k.val ^^^ m.val ↔ j.val = k.val := by
  fin_cases m <;> fin_cases j <;> fin_cases k <;> decide

private theorem hasNodeAtLevel_two_xor_iff (r : Fin (2 ^ 2) → Fin 3) (m : Fin (2 ^ 2)) (L : ℕ) :
    HasNodeAtLevel 2 (fun j ↦ r (xorFin 2 m j)) L ↔ HasNodeAtLevel 2 r L := by
  have hfwd : ∀ (s : Fin (2 ^ 2) → Fin 3),
      HasNodeAtLevel 2 (fun j ↦ s (xorFin 2 m j)) L → HasNodeAtLevel 2 s L := by
    intro s hL
    obtain ⟨hL2, j, k, hrj, hrk, hdiv, hne⟩ := (hasNodeAtLevel_iff 2 _ L).mp hL
    refine (hasNodeAtLevel_iff 2 s L).mpr ⟨hL2, xorFin 2 m j, xorFin 2 m k, hrj, hrk, ?_, ?_⟩
    · interval_cases L
      · rw [Nat.div_eq_of_lt (xorFin 2 m j).isLt, Nat.div_eq_of_lt (xorFin 2 m k).isLt]
      · rw [show 2 - 1 = 1 by rfl, pow_one, val_xorFin, val_xorFin, xor_fin4_div2_eq]; exact hdiv
    · interval_cases L
      · rw [show 2 - (0 + 1) = 1 by rfl, pow_one, val_xorFin, val_xorFin, ne_eq,
          xor_fin4_div2_eq]; exact hne
      · rw [show 2 - (1 + 1) = 0 by rfl, pow_zero, Nat.div_one, Nat.div_one,
          val_xorFin, val_xorFin, ne_eq, xor_fin4_val_eq]; simpa using hne
  refine ⟨hfwd r, fun hL ↦ hfwd (fun j ↦ r (xorFin 2 m j)) ?_⟩
  have hinv : (fun j ↦ r (xorFin 2 m (xorFin 2 m j))) = r :=
    funext fun j ↦ congrArg r (xorFin_xorFin 2 m j)
  rwa [hinv]

/-- Unconditional optimality of `standardTruncatedWH 2` (`N = 2`). -/
theorem opNorm_dyadicTruncatedWH_le_standardTruncatedWH_two (r : Fin (2 ^ 2) → Fin 3) :
    ‖dyadicTruncatedWH 2 r‖ ≤ ‖standardTruncatedWH 2‖ := by
  by_cases hno_node : ∀ L, ¬ HasNodeAtLevel 2 r L
  · exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_not_hasNode hno_node
  · have hbound_sq : ∀ s : Fin (2 ^ 2) → Fin 3, ‖dyadicTruncatedWH 2 s‖ ^ 2 ≤ 3 / 2 →
        ‖dyadicTruncatedWH 2 s‖ ≤ ‖standardTruncatedWH 2‖ := fun s hsq ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (hsq.trans three_div_two_le_opNorm_standardTruncatedWH_two_sq)
    by_cases hnode1 : HasNodeAtLevel 2 r 1
    · obtain ⟨_, j, k, hrj, hrk, hdiv1, hne2⟩ := (hasNodeAtLevel_iff 2 r 1).mp hnode1
      have hj2 : r j = 2 := by ext; omega
      have hk2 : r k = 2 := by ext; omega
      rcases (by omega : j.val / 2 = 0 ∨ j.val / 2 = 1) with hblk0 | hblk1
      · have h01 : r 0 = 2 ∧ r 1 = 2 := by fin_cases j <;> fin_cases k <;> simp_all
        exact hbound_sq r
          (opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_top_branch h01.1 h01.2)
      · have h23 : r 2 = 2 ∧ r 3 = 2 := by fin_cases j <;> fin_cases k <;> simp_all
        rw [← opNorm_dyadicTruncatedWH_comp_xorFin 2 r 2]
        refine hbound_sq _ (opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_top_branch ?_ ?_)
        · have hx0 : xorFin 2 2 0 = 2 := by ext; simp [val_xorFin]
          rw [hx0]; exact h23.1
        · have hx1 : xorFin 2 2 1 = 3 := by ext; simp [val_xorFin]
          rw [hx1]; exact h23.2
    · obtain ⟨m, _, hm_max⟩ :=
        Finset.exists_max_image Finset.univ (fun j ↦ (r j).val) Finset.univ_nonempty
      let rXor : Fin (2 ^ 2) → Fin 3 := fun j ↦ r (xorFin 2 m j)
      rw [← opNorm_dyadicTruncatedWH_comp_xorFin 2 r m]
      by_cases hm_le1 : (r m).val ≤ 1
      · exact hbound_sq rXor (opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_le_one
          fun j ↦ le_trans (hm_max (xorFin 2 m j) (Finset.mem_univ _)) hm_le1)
      · have hm2 : rXor 0 = 2 := by
          have hm_val : (r m).val = 2 := by omega
          have h0 : xorFin 2 m 0 = m := by ext; simp [val_xorFin]
          dsimp only [rXor]; rw [h0]; exact Fin.ext hm_val
        have hno_node1_xor : ¬ HasNodeAtLevel 2 rXor 1 := by rwa [hasNodeAtLevel_two_xor_iff]
        have hr1_le1 : (rXor 1).val ≤ 1 := by
          by_contra hgt; exact hno_node1_xor ((hasNodeAtLevel_iff 2 rXor 1).mpr
            ⟨by omega, 0, 1, by simp [hm2], by omega, by simp, by simp⟩)
        have h23_not_both : ¬ (rXor 2 = 2 ∧ rXor 3 = 2) := by
          rintro ⟨h2, h3⟩; exact hno_node1_xor ((hasNodeAtLevel_iff 2 rXor 1).mpr
            ⟨by omega, 2, 3, by simp [h2], by simp [h3], by simp, by simp⟩)
        have h23_pos : 1 ≤ (rXor 2).val ∨ 1 ≤ (rXor 3).val := by
          have hnode0_xor : HasNodeAtLevel 2 rXor 0 := by
            rw [hasNodeAtLevel_two_xor_iff]
            simp only [not_forall, Classical.not_not] at hno_node
            obtain ⟨L, hL⟩ := hno_node
            have hL2 := ((hasNodeAtLevel_iff 2 r L).mp hL).1
            interval_cases L
            · exact hL
            · exact False.elim (hnode1 hL)
          obtain ⟨_, j, k, hrj, hrk, _, hne1⟩ := (hasNodeAtLevel_iff 2 rXor 0).mp hnode0_xor
          have hjv : 0 < (rXor j).val := hrj
          have hkv : 0 < (rXor k).val := hrk
          fin_cases j <;> fin_cases k <;> simp_all <;> omega
        exact hbound_sq rXor
          (opNorm_dyadicTruncatedWH_two_sq_le_three_div_two_of_root_node
            hm2 hr1_le1 h23_not_both h23_pos)

/-- Unconditional Proposition 7 for `N ≤ 2`: `standardTruncatedWH N`
has maximal Euclidean operator norm among all `2^N × 2^N` DTWH matrices. -/
theorem opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two {N : ℕ}
    (hN : N ≤ 2) (r : Fin (2 ^ N) → Fin (N + 1)) :
    ‖dyadicTruncatedWH N r‖ ≤ ‖standardTruncatedWH N‖ := by
  interval_cases N <;> first
    | exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_zero r
    | exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_one r
    | exact opNorm_dyadicTruncatedWH_le_standardTruncatedWH_two r

end Papers.arxiv_2602_17627
