module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2609_07671.LemniscateProjection
public import Papers.arxiv_2609_07671.LemniscateScalar
public import Papers.arxiv_2609_07671.LemniscateTC

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2609_07671.DualPeps
import Papers.arxiv_2609_07671.MMatrixInverseBound
import Papers.arxiv_2609_07671.PrimalPep
import Papers.arxiv_2609_07671.StrongDuality
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Minimax Optimality and Uniqueness of Lemniscate Acceleration

Sequential stability of optimal triangular factors (Proposition 5.7, Appendix D.3), algebraic
rediscovery of `lemniMatrix` (Appendix E.3), and minimax optimality and uniqueness of Lemniscate
acceleration for distance-to-gradient guarantees (Theorem 1.3, `thm:disttograd`) in
`arXiv:2609.07671` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.tendsto_lemniFactors_of_tendsto_rate`: Proposition 5.7
  (`prop:lemni-limiting-factors`, Appendix D.3).
* `Papers.arxiv_2609_07671.isLemniAdmissibleFactors_lemniFactorStar`,
  `Papers.arxiv_2609_07671.lemniMatrix_tc_feasible`: Appendix E.3 (`subsec:discovering-lemni`).
* `Papers.arxiv_2609_07671.lemniDualPEPVal_lemniMatrix_le`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad_lemniMatrix_le`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad_lemniMatrix`,
  `Papers.arxiv_2609_07671.lemniRate_le_worstCaseDistToGrad`,
  `Papers.arxiv_2609_07671.minimaxDistToGrad_eq_lemniRate`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad_eq_minimax_iff_eq_lemniMatrix`,
  `Papers.arxiv_2609_07671.minimaxDistToGrad_isTheta_of_ge`,
  `Papers.arxiv_2609_07671.minimaxDistToGrad_isTheta`: Theorem 1.3 (`thm:disttograd`).

## Source correspondence

Formalizes Subsection 5.4, Appendix D.3, Appendix E.3, and Theorem 1.3 from
`arXiv:2609.07671`:
* `contents/lemniscate.tex` and
  `appendix/limiting_factors.tex` (Section D.3): `tendsto_lemniFactors_of_tendsto_rate`.
* `appendix/optimal_method_discovery.tex`:
  `isLemniAdmissibleFactors_lemniFactorStar` and `lemniMatrix_tc_feasible`.
* `contents/introduction.tex`: `worstCaseDistToGrad_lemniMatrix`,
  `lemniRate_le_worstCaseDistToGrad`, `minimaxDistToGrad_eq_lemniRate`,
  `worstCaseDistToGrad_eq_minimax_iff_eq_lemniMatrix`, and `minimaxDistToGrad_isTheta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Filter Matrix Set Topology

/-! ### 1. Limiting optimal factors (Proposition 5.7, Appendix D.3) -/

section LimitingFactors

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma isLemniTCFeasible_of_tendsto {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {Tlim Clim : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {rlim : ℝ} (hW : W.IsUnitLowerTriangular) (hrlim : 0 < rlim)
    {Tseq Cseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {rseq : ℕ → ℝ}
    (hfeas : ∀ k, IsLemniTCFeasible W (Tseq k) (Cseq k) (rseq k))
    (hT : Tendsto Tseq atTop (𝓝 Tlim)) (hC : Tendsto Cseq atTop (𝓝 Clim))
    (hr : Tendsto rseq atTop (𝓝 rlim)) :
    IsLemniTCFeasible W Tlim Clim rlim := by
  have hTe : ∀ i j, Tendsto (fun k ↦ Tseq k i j) atTop (𝓝 (Tlim i j)) := fun i j ↦
    (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hT)
  have hCe : ∀ i j, Tendsto (fun k ↦ Cseq k i j) atTop (𝓝 (Clim i j)) := fun i j ↦
    (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hC)
  have hTCm : Tendsto (fun k ↦ Tseq k * Cseq k) atTop (𝓝 (Tlim * Clim)) := hT.mul hC
  have hTCe : ∀ i j, Tendsto (fun k ↦ (Tseq k * Cseq k) i j) atTop (𝓝 ((Tlim * Clim) i j)) :=
    fun i j ↦ (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hTCm)
  have hrow_sum : ∀ i, 0 ≤ ((Tlim * Clim).mulVec (onesVec (Fin (N + 1)))) i := fun i ↦ by
    rw [mulVec_onesVec]
    exact ge_of_tendsto (tendsto_sum_finset Finset.univ fun j _ ↦ hTCe i j)
      (Eventually.of_forall fun k ↦ by
        simpa only [mulVec_onesVec] using (hfeas k).admissibleFactors.rowSum_nonneg i)
  have hcol_sum : ∀ j, 0 ≤ ((Climᵀ * Tlimᵀ).mulVec (onesVec (Fin (N + 1)))) j := fun j ↦ by
    rw [← transpose_mul, transpose_mulVec_onesVec]
    exact ge_of_tendsto (tendsto_sum_finset Finset.univ fun i _ ↦ hTCe i j)
      (Eventually.of_forall fun k ↦ by
        have h := (hfeas k).admissibleFactors.colSum_nonneg j
        rwa [← transpose_mul, transpose_mulVec_onesVec] at h)
  have hAd : IsLemniAdmissibleFactors Tlim Clim :=
    (isLemniAdmissibleFactors_def Tlim Clim).mpr
      ⟨fun i j hij ↦ tendsto_nhds_unique (hTe i j)
          (tendsto_const_nhds.congr fun k ↦
            ((hfeas k).admissibleFactors.isUpperTriangular hij).symm),
       fun i ↦ ge_of_tendsto (hTe i i)
         (Eventually.of_forall fun k ↦ (hfeas k).admissibleFactors.diag_nonneg i),
       fun i j hij ↦ le_of_tendsto (hTe i j)
         (Eventually.of_forall fun k ↦ (hfeas k).admissibleFactors.strictUpper_nonpos hij),
       ⟨fun i j hij ↦ tendsto_nhds_unique (hCe i j)
          (tendsto_const_nhds.congr fun k ↦
            ((hfeas k).admissibleFactors.isUnitLowerTriangular_C.apply_of_lt hij).symm),
        fun i ↦ tendsto_nhds_unique (hCe i i)
          (tendsto_const_nhds.congr fun k ↦
            ((hfeas k).admissibleFactors.isUnitLowerTriangular_C.apply_diag i).symm)⟩,
       fun i j hij ↦ le_of_tendsto (hCe i j)
         (Eventually.of_forall fun k ↦ (hfeas k).admissibleFactors.strictLower_C_nonpos hij),
       hasNonposOffDiag_iff.mpr fun i j hij ↦ le_of_tendsto (hTCe i j)
         (Eventually.of_forall fun k ↦
           hasNonposOffDiag_iff.mp (hfeas k).admissibleFactors.hasNonposOffDiag i j hij),
       hrow_sum, hcol_sum⟩
  rw [isLemniTCFeasible_def]
  refine ⟨hW, hAd, ?_, hrlim⟩
  rw [posSemidef_iff_dotProduct_mulVec]
  let Z : ℕ → Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ := fun k ↦
    scalarTopLeftBlock (Real.sqrt (rseq k) / 2)
      (-(1 / 2 : ℝ) • (((Cseq k)ᵀ * (Tseq k)ᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (Tseq k * Cseq k)) - (1 / (2 * Real.sqrt (rseq k))) •
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))
  let Zlim := scalarTopLeftBlock (Real.sqrt rlim / 2)
    (-(1 / 2 : ℝ) • ((Climᵀ * Tlimᵀ).mulVec (onesVec (Fin (N + 1)))))
    (symMatrix (Wᵀ * (Tlim * Clim)) - (1 / (2 * Real.sqrt rlim)) •
      vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))
  have hZe : ∀ a b, Tendsto (fun k ↦ Z k a b) atTop (𝓝 (Zlim a b)) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (rseq k)) atTop (𝓝 (Real.sqrt rlim)) :=
      hr.sqrt
    have hinv_sqrt : Tendsto (fun k ↦ 1 / (2 * Real.sqrt (rseq k))) atTop
        (𝓝 (1 / (2 * Real.sqrt rlim))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hsqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hrlim).ne')
    have hct : ∀ j, Tendsto (fun k ↦ (((Cseq k)ᵀ * (Tseq k)ᵀ).mulVec (onesVec (Fin (N + 1)))) j)
        atTop (𝓝 (((Climᵀ * Tlimᵀ).mulVec (onesVec (Fin (N + 1)))) j)) := fun j ↦ by
      simp_rw [← transpose_mul, transpose_mulVec_onesVec]
      exact tendsto_sum_finset Finset.univ fun i _ ↦ hTCe i j
    intro a b
    rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
    · simpa only [Z, Zlim, scalarTopLeftBlock_inl_inl] using hsqrt.div_const 2
    · simpa only [Z, Zlim, scalarTopLeftBlock_inl_inr, Pi.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.mul (hct j)
    · simpa only [Z, Zlim, scalarTopLeftBlock_inr_inl, Pi.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.mul (hct i)
    · simp only [Z, Zlim, scalarTopLeftBlock_inr_inr, Matrix.sub_apply, Matrix.smul_apply,
        symMatrix_apply, smul_eq_mul, vecMulVec_apply, Matrix.mul_apply, transpose_apply]
      have hWTC : ∀ x y, Tendsto (fun k ↦ (Wᵀ * (Tseq k * Cseq k)) x y) atTop
          (𝓝 ((Wᵀ * (Tlim * Clim)) x y)) := fun x y ↦ by
        simp only [Matrix.mul_apply]
        exact tendsto_sum_finset Finset.univ fun m _ ↦ tendsto_const_nhds.mul (hTCe m y)
      exact (((hWTC i j).add (hWTC j i)).div_const 2).sub
        (hinv_sqrt.mul tendsto_const_nhds)
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_scalarTopLeftBlock_iff.mpr ?_), fun z ↦ ?_⟩
  · exact ((symMatrix_isSymm _).sub (by ext i j; simp [vecMulVec_apply, mul_comm]))
  · exact ge_of_tendsto (tendsto_sum_finset Finset.univ fun a _ ↦
      tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun b _ ↦
        (hZe a b).mul tendsto_const_nhds))
      (Eventually.of_forall fun k ↦
        (posSemidef_iff_dotProduct_mulVec.mp (hfeas k).posSemidef).2 z)

/-- Uniqueness of limiting optimal factors (Proposition 5.7, Section D.3): for fixed `W`, any
sequence `(T^{(k)}, C^{(k)}, r^{(k)})` feasible in `IsLemniTCFeasible` with `r^{(k)} → lemniRate N`
satisfies `T^{(k)} → lemniFactorTStar N` and `C^{(k)} → lemniFactorCStar N`. -/
theorem tendsto_lemniFactors_of_tendsto_rate {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {Tseq Cseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {rseq : ℕ → ℝ}
    (hfeas : ∀ k, IsLemniTCFeasible W (Tseq k) (Cseq k) (rseq k))
    (hr : Tendsto rseq atTop (𝓝 (lemniRate N))) :
    Tendsto Tseq atTop (𝓝 (lemniFactorTStar N)) ∧
    Tendsto Cseq atTop (𝓝 (lemniFactorCStar N)) := by
  have hm_lim : 1 / lemniOmega N = Real.sqrt (lemniRate N) := by
    rw [lemniRate_def, one_div, one_div, Real.sqrt_inv, Real.sqrt_sq (lemniOmega_pos N).le]
  have hm_tend : Tendsto (fun k ↦ lemniProjObj (Tseq k) (Cseq k)) atTop (𝓝 (1 / lemniOmega N)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hm_lim ▸ hr.sqrt) (fun k ↦ (inv_lemniOmega_le_lemniChainObj
        (lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.1).trans
        (lemniChainObj_le_iff.mpr fun i ↦ ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.2 i).1))
      fun k ↦ (lemniProj_chain_and_step (hfeas k)).1
  have hobj_tend : Tendsto (fun k ↦ lemniChainObj (lemniProjRho (hfeas k))) atTop
      (𝓝 (1 / lemniOmega N)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm_tend
      (fun k ↦ inv_lemniOmega_le_lemniChainObj (lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.1)
      fun k ↦ lemniChainObj_le_iff.mpr fun i ↦
        ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.2 i).1
  have hρ_tend : Tendsto (fun k ↦ lemniProjRho (hfeas k)) atTop (𝓝 (lemniRho N)) :=
    tendsto_lemniRho_of_tendsto_lemniChainObj
      (fun k ↦ (lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.1) hobj_tend
  have hX_pos_ev : ∀ i : Fin (N + 1), ∀ᶠ k in atTop, 0 < lemniProjX (hfeas k) i.succ := by
    intro i
    have hρi : Tendsto (fun k ↦ lemniProjRho (hfeas k) i.succ) atTop (𝓝 (lemniRho N i.succ)) :=
      (continuous_apply i.succ).continuousAt.tendsto.comp hρ_tend
    filter_upwards [hρi.eventually (Iio_mem_nhds (lemniRho_succ_lt_one N i))] with k hk
    have hXY := (lemniProj_chain_and_step (hfeas k)).2.2.2.1 i.succ
    obtain ⟨_, _, hx_eq, _⟩ := halfAngle_coords hXY.1 hXY.2.2
    have hR_pos : 0 < lemniProjR (hfeas k) i.succ := by
      rw [lemniProjR_def]; exact Real.sqrt_pos.mpr hXY.2.2
    have hρ_nn : 0 ≤ lemniProjRho (hfeas k) i.succ :=
      (mem_Icc_of_mem_lemniChainSet (lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.1 i.succ).1
    have hx_eq' : lemniProjX (hfeas k) i.succ =
        lemniProjR (hfeas k) i.succ * (1 - lemniProjRho (hfeas k) i.succ ^ 2) /
          (1 + lemniProjRho (hfeas k) i.succ ^ 2) := by
      simpa only [← lemniProjR_def, ← lemniProjRho_def] using hx_eq
    rw [hx_eq']
    exact div_pos (mul_pos hR_pos (by nlinarith)) (by positivity)
  have hR_tend : ∀ k_idx : Fin (N + 2),
      Tendsto (fun k ↦ lemniProjR (hfeas k) k_idx) atTop (𝓝 1) := by
    suffices ∀ d : ℕ, (hd : d ≤ N + 1) →
        Tendsto (fun k ↦ lemniProjR (hfeas k) ⟨N + 1 - d, by omega⟩) atTop (𝓝 1) from fun j ↦ by
      simpa [show (⟨N + 1 - (N + 1 - j.1), by omega⟩ : Fin (N + 2)) = j by ext; simp; omega] using
        this (N + 1 - j.1) (by omega)
    intro d hd; induction d with
    | zero =>
      have hl : (⟨N + 1 - 0, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
      rw [hl]
      exact tendsto_const_nhds.congr fun k ↦ ((lemniProj_chain_and_step (hfeas k)).2.2.1).symm
    | succ d ih =>
      let i : Fin (N + 1) := ⟨N - d, by omega⟩
      have hcs : i.castSucc = ⟨N + 1 - (d + 1), by omega⟩ := by
        ext; simp only [Fin.val_castSucc, i]; omega
      have hsu : i.succ = ⟨N + 1 - d, by omega⟩ := by ext; simp only [Fin.val_succ, i]; omega
      rw [← hcs]
      have hRs : Tendsto (fun k ↦ lemniProjR (hfeas k) i.succ) atTop (𝓝 1) := hsu ▸ ih (by omega)
      have hψ : Tendsto (fun k ↦ lemniPsi (lemniProjRho (hfeas k) i.castSucc)
          (lemniProjRho (hfeas k) i.succ)) atTop (𝓝 (1 / lemniOmega N)) := by
        have h1 : Tendsto (fun k ↦ lemniProjRho (hfeas k) i.castSucc) atTop
            (𝓝 (lemniRho N i.castSucc)) :=
          (continuous_apply i.castSucc).continuousAt.tendsto.comp hρ_tend
        have h2 : Tendsto (fun k ↦ lemniProjRho (hfeas k) i.succ) atTop (𝓝 (lemniRho N i.succ)) :=
          (continuous_apply i.succ).continuousAt.tendsto.comp hρ_tend
        have hden : lemniRho N i.castSucc * (1 - lemniRho N i.succ ^ 2) ≠ 0 :=
          mul_ne_zero (lemniRho_castSucc_pos N i).ne'
            (by nlinarith [lemniRho_succ_lt_one N i, (lemniRho_mem_Icc N i.succ).1])
        have hdiv := ((h1.sub h2).pow 2).div (h1.mul (tendsto_const_nhds.sub (h2.pow 2))) hden
        rw [← lemniPsi_def, lemniPsi_lemniRho N i] at hdiv
        exact hdiv.congr fun k ↦ (lemniPsi_def _ _).symm
      let C : ℕ → ℝ := fun k ↦ 2 * lemniProjX (hfeas k) i.succ *
        (lemniProjObj (Tseq k) (Cseq k) -
          lemniPsi (lemniProjRho (hfeas k) i.castSucc) (lemniProjRho (hfeas k) i.succ))
      have hX_bd : ∀ k, lemniProjX (hfeas k) i.succ ≤ lemniProjR (hfeas k) i.succ := fun k ↦ by
        have hXY := (lemniProj_chain_and_step (hfeas k)).2.2.2.1 i.succ
        rw [lemniProjR_def]
        calc lemniProjX (hfeas k) i.succ = Real.sqrt (lemniProjX (hfeas k) i.succ ^ 2) :=
            (Real.sqrt_sq hXY.1).symm
          _ ≤ Real.sqrt (lemniProjX (hfeas k) i.succ ^ 2 + lemniProjY (hfeas k) i.succ ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have hC_tend : Tendsto C atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (g := fun k ↦ 2 * lemniProjR (hfeas k) i.succ *
            (lemniProjObj (Tseq k) (Cseq k) -
              lemniPsi (lemniProjRho (hfeas k) i.castSucc) (lemniProjRho (hfeas k) i.succ)))
          (fun k ↦ ?_) ?_)
        · have hmψ : 0 ≤ lemniProjObj (Tseq k) (Cseq k) -
              lemniPsi (lemniProjRho (hfeas k) i.castSucc) (lemniProjRho (hfeas k) i.succ) :=
            sub_nonneg.mpr ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.2 i).1
          have hXnn := ((lemniProj_chain_and_step (hfeas k)).2.2.2.1 i.succ).1
          rw [Real.norm_of_nonneg (by dsimp [C]; positivity)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX_bd k) zero_le_two) hmψ
        · simpa using (tendsto_const_nhds.mul hRs).mul (hm_tend.sub hψ)
      have hR_bound : ∀ᶠ k in atTop,
          (lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ) ^ 2 ≤
            C k ^ 2 + 2 * C k * lemniProjR (hfeas k) i.succ := by
        filter_upwards [hX_pos_ev i] with k hXi
        have hP := lemniProj_chain_and_step (hfeas k)
        have hYi := (hP.2.2.2.2.1 i).1
        have hineq := (hP.2.2.2.2.2.2 i).2 hXi
        have hα : Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ ≤ 1 :=
          (div_le_one hXi).mpr (hP.2.2.2.2.1 i).2
        have hβ : lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc ≤ 1 :=
          (div_le_one hYi).mpr (lemniProj_reverse_cut (hfeas k) i)
        have hprod : lemniProjObj (Tseq k) (Cseq k) *
            (Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ) *
            (lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc) ≤
              lemniProjObj (Tseq k) (Cseq k) := by
          have h1 := mul_le_mul_of_nonneg_left hα hP.2.1
          have h2 := mul_le_mul h1 hβ
            (div_nonneg ((lemniProjB_spec (hfeas k)).2.2 i) hYi.le)
            (mul_nonneg hP.2.1 zero_le_one)
          linarith
        have hdiff_le : (lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ) ^ 2 /
            (2 * lemniProjX (hfeas k) i.succ * lemniProjY (hfeas k) i.castSucc) ≤
            lemniProjObj (Tseq k) (Cseq k) -
              lemniPsi (lemniProjRho (hfeas k) i.castSucc) (lemniProjRho (hfeas k) i.succ) := by
          linarith
        have hsq_le : (lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ) ^ 2 ≤
            C k * lemniProjY (hfeas k) i.castSucc := by
          rw [div_le_iff₀ (by positivity)] at hdiff_le
          dsimp [C]; linarith
        have hYR : lemniProjY (hfeas k) i.castSucc ≤ lemniProjR (hfeas k) i.castSucc := by
          rw [lemniProjR_def]
          calc lemniProjY (hfeas k) i.castSucc =
              Real.sqrt (lemniProjY (hfeas k) i.castSucc ^ 2) :=
                (Real.sqrt_sq (hP.2.2.2.1 i.castSucc).2.1).symm
            _ ≤ Real.sqrt (lemniProjX (hfeas k) i.castSucc ^ 2 +
                lemniProjY (hfeas k) i.castSucc ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        have hCnn : 0 ≤ C k := by
          dsimp [C]
          exact mul_nonneg (mul_nonneg zero_le_two (hP.2.2.2.1 i.succ).1)
            (sub_nonneg.mpr ((hP.2.2.2.2.2.2 i).1))
        nlinarith [sq_nonneg (lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ - C k)]
      have hsq_tend : Tendsto (fun k ↦
          (lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ) ^ 2) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hR_bound
          (by simpa using (hC_tend.pow 2).add ((tendsto_const_nhds.mul hC_tend).mul hRs))
      have hdiff0 : Tendsto (fun k ↦
          lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsq_tend.sqrt
      simpa using hdiff0.add hRs
  have hX_tend : ∀ j : Fin (N + 2), Tendsto (fun k ↦ lemniProjX (hfeas k) j) atTop
      (𝓝 ((1 - lemniRho N j ^ 2) / (1 + lemniRho N j ^ 2))) := fun j ↦ by
    have hρj := (continuous_apply j).continuousAt.tendsto.comp hρ_tend
    have hlim : Tendsto (fun k ↦ lemniProjR (hfeas k) j * (1 - lemniProjRho (hfeas k) j ^ 2) /
        (1 + lemniProjRho (hfeas k) j ^ 2)) atTop
        (𝓝 (1 * (1 - lemniRho N j ^ 2) / (1 + lemniRho N j ^ 2))) :=
      ((hR_tend j).mul (tendsto_const_nhds.sub (hρj.pow 2))).div
        (tendsto_const_nhds.add (hρj.pow 2)) (by positivity)
    rw [one_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    have hXY := (lemniProj_chain_and_step (hfeas k)).2.2.2.1 j
    have h := (halfAngle_coords hXY.1 hXY.2.2).2.2.1.symm
    simpa only [← lemniProjR_def, ← lemniProjRho_def] using h
  have hY_tend : ∀ j : Fin (N + 2), Tendsto (fun k ↦ lemniProjY (hfeas k) j) atTop
      (𝓝 (2 * lemniRho N j / (1 + lemniRho N j ^ 2))) := fun j ↦ by
    have hρj := (continuous_apply j).continuousAt.tendsto.comp hρ_tend
    have hlim : Tendsto (fun k ↦ lemniProjR (hfeas k) j * (2 * lemniProjRho (hfeas k) j) /
        (1 + lemniProjRho (hfeas k) j ^ 2)) atTop
        (𝓝 (1 * (2 * lemniRho N j) / (1 + lemniRho N j ^ 2))) :=
      ((hR_tend j).mul (tendsto_const_nhds.mul hρj)).div
        (tendsto_const_nhds.add (hρj.pow 2)) (by positivity)
    rw [one_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    have hXY := (lemniProj_chain_and_step (hfeas k)).2.2.2.1 j
    have h := (halfAngle_coords hXY.1 hXY.2.2).2.2.2.symm
    simpa only [← lemniProjR_def, ← lemniProjRho_def] using h
  have hfac_tend : ∀ i : Fin (N + 1),
      Tendsto (fun k ↦ (Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ) *
        (lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc)) atTop (𝓝 1) := fun i ↦ by
    have hψ : Tendsto (fun k ↦ lemniPsi (lemniProjRho (hfeas k) i.castSucc)
        (lemniProjRho (hfeas k) i.succ)) atTop (𝓝 (1 / lemniOmega N)) := by
      have h1 := (continuous_apply i.castSucc).continuousAt.tendsto.comp hρ_tend
      have h2 := (continuous_apply i.succ).continuousAt.tendsto.comp hρ_tend
      have hden : lemniRho N i.castSucc * (1 - lemniRho N i.succ ^ 2) ≠ 0 :=
        mul_ne_zero (lemniRho_castSucc_pos N i).ne'
          (by nlinarith [lemniRho_succ_lt_one N i, (lemniRho_mem_Icc N i.succ).1])
      have hdiv := ((h1.sub h2).pow 2).div (h1.mul (tendsto_const_nhds.sub (h2.pow 2))) hden
      rw [← lemniPsi_def, lemniPsi_lemniRho N i] at hdiv
      exact hdiv.congr fun k ↦ (lemniPsi_def _ _).symm
    have hdiv : Tendsto (fun k ↦ lemniPsi (lemniProjRho (hfeas k) i.castSucc)
        (lemniProjRho (hfeas k) i.succ) / lemniProjObj (Tseq k) (Cseq k)) atTop (𝓝 1) := by
      have h := hψ.div hm_tend (one_div_pos.mpr (lemniOmega_pos N)).ne'
      rwa [div_self (one_div_pos.mpr (lemniOmega_pos N)).ne'] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv tendsto_const_nhds ?_ ?_
    · filter_upwards [hX_pos_ev i, hm_tend.eventually (Ioi_mem_nhds
        (half_lt_self (one_div_pos.mpr (lemniOmega_pos N))))] with k hXi hm_pos
      have hm_pos' : 0 < lemniProjObj (Tseq k) (Cseq k) :=
        lt_trans (half_pos (one_div_pos.mpr (lemniOmega_pos N))) hm_pos
      have hineq := ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.2.2 i).2 hXi
      have hYi := ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.1 i).1
      have hrad : 0 ≤ (lemniProjR (hfeas k) i.castSucc - lemniProjR (hfeas k) i.succ) ^ 2 /
          (2 * lemniProjX (hfeas k) i.succ * lemniProjY (hfeas k) i.castSucc) := by positivity
      have hle : lemniPsi (lemniProjRho (hfeas k) i.castSucc) (lemniProjRho (hfeas k) i.succ) ≤
          lemniProjObj (Tseq k) (Cseq k) *
            ((Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ) *
              (lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc)) := by linarith
      rwa [div_le_iff₀ hm_pos', mul_comm _ (lemniProjObj (Tseq k) (Cseq k))]
    · filter_upwards [hX_pos_ev i] with k hXi
      have hP := lemniProj_chain_and_step (hfeas k)
      have hYi := (hP.2.2.2.2.1 i).1
      have hα : Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ ≤ 1 :=
        (div_le_one hXi).mpr (hP.2.2.2.2.1 i).2
      have hβ : lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc ≤ 1 :=
        (div_le_one hYi).mpr (lemniProj_reverse_cut (hfeas k) i)
      have hβ_nn : 0 ≤ lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc :=
        div_nonneg ((lemniProjB_spec (hfeas k)).2.2 i) hYi.le
      exact (mul_le_mul_of_nonneg_right hα hβ_nn).trans (by linarith)
  have hb_tend : ∀ i : Fin (N + 1),
      Tendsto (fun k ↦ lemniProjB (hfeas k) i) atTop (𝓝 (1 / lemniPhi N i)) := fun i ↦ by
    have hβ_tend : Tendsto (fun k ↦ lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc)
        atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hfac_tend i) tendsto_const_nhds ?_ ?_
      · filter_upwards [hX_pos_ev i] with k hXi
        have hP := lemniProj_chain_and_step (hfeas k)
        have hα : Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ ≤ 1 :=
          (div_le_one hXi).mpr (hP.2.2.2.2.1 i).2
        have hβnn : 0 ≤ lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc :=
          div_nonneg ((lemniProjB_spec (hfeas k)).2.2 i) (hP.2.2.2.2.1 i).1.le
        nlinarith
      · exact Eventually.of_forall fun k ↦
          (div_le_one ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.1 i).1).mpr
            (lemniProj_reverse_cut (hfeas k) i)
    have heq := hβ_tend.mul (hY_tend i.castSucc)
    have heq' : Tendsto (fun k ↦ lemniProjB (hfeas k) i) atTop
        (𝓝 (1 * (2 * lemniRho N i.castSucc / (1 + lemniRho N i.castSucc ^ 2)))) :=
      heq.congr' (by filter_upwards with k; exact
        div_mul_cancel₀ _ ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.1 i).1.ne')
    simpa [lemniPhi_def, one_div_div] using heq'
  have hTdiag_tend : ∀ i : Fin (N + 1),
      Tendsto (fun k ↦ Tseq k i i) atTop (𝓝 (lemniFactorTStar N i i)) := fun i ↦ by
    have hα_tend : Tendsto (fun k ↦ Tseq k i i * lemniProjB (hfeas k) i /
        lemniProjX (hfeas k) i.succ) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hfac_tend i) tendsto_const_nhds ?_ ?_
      · filter_upwards with k
        have hP := lemniProj_chain_and_step (hfeas k)
        have hβ : lemniProjB (hfeas k) i / lemniProjY (hfeas k) i.castSucc ≤ 1 :=
          (div_le_one (hP.2.2.2.2.1 i).1).mpr (lemniProj_reverse_cut (hfeas k) i)
        have hαnn : 0 ≤ Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ :=
          div_nonneg (mul_nonneg ((hfeas k).admissibleFactors.diag_nonneg i)
              ((lemniProjB_spec (hfeas k)).2.2 i))
            (hP.2.2.2.1 i.succ).1
        nlinarith
      · filter_upwards [hX_pos_ev i] with k hXi
        exact (div_le_one hXi).mpr ((lemniProj_chain_and_step (hfeas k)).2.2.2.2.1 i).2
    have hprod := (hα_tend.mul (hX_tend i.succ)).div (hb_tend i)
      (one_div_pos.mpr (lemniPhi_pos N i)).ne'
    have hprod' : Tendsto (fun k ↦ Tseq k i i) atTop
        (𝓝 (1 * ((1 - lemniRho N i.succ ^ 2) / (1 + lemniRho N i.succ ^ 2)) /
          (1 / lemniPhi N i))) := by
      refine hprod.congr' ?_
      filter_upwards [hX_pos_ev i, (hb_tend i).eventually (Ioi_mem_nhds
        (half_lt_self (one_div_pos.mpr (lemniPhi_pos N i))))] with k hXi hbk
      have hbk_pos : 0 < lemniProjB (hfeas k) i :=
        lt_trans (half_pos (one_div_pos.mpr (lemniPhi_pos N i))) hbk
      change (Tseq k i i * lemniProjB (hfeas k) i / lemniProjX (hfeas k) i.succ *
          lemniProjX (hfeas k) i.succ) / lemniProjB (hfeas k) i = Tseq k i i
      rw [div_mul_cancel₀ _ hXi.ne', mul_div_cancel_right₀ _ hbk_pos.ne']
    convert hprod' using 2
    by_cases hi : i < Fin.last N
    · have hi1 : (⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ : Fin (N + 1)).castSucc =
          i.succ := by ext; rfl
      rw [lemniFactorTStar_diag_lt hi, lemniPhi_def, lemniPhi_def, hi1]
      have hρ := (lemniRho_succ_pos_of_lt_last hi).ne'
      field_simp
    · have hi_eq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
      subst hi_eq
      rw [lemniFactorTStar_diag_last, show (Fin.last N).succ = Fin.last (N + 1) from rfl,
        lemniRho_last]
      field_simp; ring
  have hT_bdd : ∃ K B : ℝ, 0 < B ∧ ∃ k₀, ∀ k ≥ k₀, ∀ i j, Tseq k i j ∈ Icc (-B) B := by
    let B : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i ↦ lemniFactorTStar N i i) + 1
    have hB_pos : 0 < B := by
      have h0 := Finset.le_sup' (f := fun i ↦ lemniFactorTStar N i i) (Finset.mem_univ (0 : Fin _))
      linarith [lemniFactorTStar_diag_pos N 0]
    have hev : ∀ᶠ k in atTop, ∀ i : Fin (N + 1), Tseq k i i ≤ B := by
      rw [eventually_all]
      intro i
      filter_upwards [(hTdiag_tend i).eventually (Iio_mem_nhds (by
        have hle := Finset.le_sup' (f := fun j ↦ lemniFactorTStar N j j) (Finset.mem_univ i)
        change lemniFactorTStar N i i <
          (Finset.univ.sup' Finset.univ_nonempty fun j ↦ lemniFactorTStar N j j) + 1
        linarith))] with k hk
      exact hk.le
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    refine ⟨0, B, hB_pos, k₀, fun k hk i j ↦ ?_⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [(hfeas k).admissibleFactors.isUpperTriangular hji]; exact ⟨by linarith, hB_pos.le⟩
    · exact ⟨by linarith [(hfeas k).admissibleFactors.diag_nonneg j], hk₀ k hk j⟩
    · have hp := (hfeas k).admissibleFactors.colSum_T_nonneg j
      rw [transpose_mulVec_onesVec] at hp
      have hsum : ∑ a ∈ Finset.Iic j, Tseq k a j =
          Tseq k j j + ∑ a ∈ Finset.Iio j, Tseq k a j := by
        rw [show Finset.Iic j = insert j (Finset.Iio j) by ext x; simp [le_iff_eq_or_lt],
          Finset.sum_insert Finset.notMem_Iio_self]
      have hp' : 0 ≤ Tseq k j j + ∑ a ∈ Finset.Iio j, Tseq k a j := by
        rw [← hsum]
        rwa [← Finset.sum_subset (Finset.subset_univ (Finset.Iic j)) fun a _ ha ↦
          (hfeas k).admissibleFactors.isUpperTriangular (not_le.mp (mt Finset.mem_Iic.mpr ha))]
          at hp
      have hle_sum : -Tseq k i j ≤ ∑ a ∈ Finset.Iio j, (-Tseq k a j) :=
        Finset.single_le_sum (fun a ha ↦ neg_nonneg.mpr
          ((hfeas k).admissibleFactors.strictUpper_nonpos (Finset.mem_Iio.mp ha)))
          (Finset.mem_Iio.mpr hij)
      have hneg_sum : ∑ a ∈ Finset.Iio j, (-Tseq k a j) ≤ Tseq k j j := by
        simp only [Finset.sum_neg_distrib]; linarith
      exact ⟨by linarith [hk₀ k hk j],
        by linarith [(hfeas k).admissibleFactors.strictUpper_nonpos hij, hB_pos.le]⟩
  obtain ⟨_, B, hB_pos, k₀, hT_box⟩ := hT_bdd
  have hC_box : ∃ k₁ ≥ k₀, ∀ k ≥ k₁, ∀ i j, Cseq k i j ∈ Icc (-1 : ℝ) 1 := by
    have hev_pos : ∀ᶠ k in atTop, ∀ i, 0 < Tseq k i i := by
      rw [eventually_all]
      exact fun i ↦ (hTdiag_tend i).eventually (Ioi_mem_nhds (lemniFactorTStar_diag_pos N i))
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hev_pos
    refine ⟨max k₀ k₁, le_max_left _ _, fun k hk i j ↦ ?_⟩
    have hk1 : ∀ m, Tseq k m m ≠ 0 := fun m ↦ (hk₁ k (le_trans (le_max_right _ _) hk) m).ne'
    have hy_nn : ∀ m, 0 ≤ (Cseq k *ᵥ onesVec (Fin (N + 1))) m :=
      nonneg_of_isUpperTriangular_mulVec_nonneg
        (hfeas k).admissibleFactors.isUpperTriangular
        (hfeas k).admissibleFactors.diag_nonneg
        (fun a b hab ↦ (hfeas k).admissibleFactors.strictUpper_nonpos hab)
        (fun m ↦ by simpa only [mulVec_mulVec] using (hfeas k).admissibleFactors.rowSum_nonneg m)
        fun m hm ↦ (hk1 m hm).elim
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hrow := hy_nn i; rw [mulVec_onesVec] at hrow
      have hsum : ∑ c ∈ Finset.Iic i, Cseq k i c = 1 + ∑ c ∈ Finset.Iio i, Cseq k i c := by
        rw [show Finset.Iic i = insert i (Finset.Iio i) by ext x; simp [le_iff_eq_or_lt],
          Finset.sum_insert Finset.notMem_Iio_self,
          (hfeas k).admissibleFactors.isUnitLowerTriangular_C.apply_diag i]
      have hrow' : 0 ≤ 1 + ∑ c ∈ Finset.Iio i, Cseq k i c := by
        rw [← hsum]
        rwa [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i)) fun c _ hc ↦
          (hfeas k).admissibleFactors.isUnitLowerTriangular_C.apply_of_lt
            (not_le.mp (mt Finset.mem_Iic.mpr hc))] at hrow
      have hle_sum : -Cseq k i j ≤ ∑ c ∈ Finset.Iio i, (-Cseq k i c) :=
        Finset.single_le_sum (fun c hc ↦ neg_nonneg.mpr
          ((hfeas k).admissibleFactors.strictLower_C_nonpos (Finset.mem_Iio.mp hc)))
          (Finset.mem_Iio.mpr hji)
      have hneg_sum : ∑ c ∈ Finset.Iio i, (-Cseq k i c) ≤ 1 := by
        simp only [Finset.sum_neg_distrib]; linarith
      exact ⟨by linarith, by linarith [(hfeas k).admissibleFactors.strictLower_C_nonpos hji]⟩
    · rw [(hfeas k).admissibleFactors.isUnitLowerTriangular_C.apply_diag j]
      exact ⟨by norm_num, le_rfl⟩
    · rw [(hfeas k).admissibleFactors.isUnitLowerTriangular_C.apply_of_lt hij]
      exact ⟨by norm_num, zero_le_one⟩
  obtain ⟨k₁, _, hC_box⟩ := hC_box
  let K : Set ((Fin (N + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → Fin (N + 1) → ℝ)) :=
    Set.pi Set.univ (fun _ ↦ Set.pi Set.univ (fun _ ↦ Icc (-B) B)) ×ˢ
      Set.pi Set.univ (fun _ ↦ Set.pi Set.univ (fun _ ↦ Icc (-1) 1))
  have hK_cpt : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hpair : Tendsto (fun k ↦ (Tseq k, Cseq k)) atTop
      (𝓝 (lemniFactorTStar N, lemniFactorCStar N)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hns.eventually (eventually_ge_atTop k₁))
    obtain ⟨⟨TlimFn, ClimFn⟩, _, ms, hms_mono, hlim⟩ := hK_cpt.tendsto_subseq
      (x := fun m ↦ (fun i j ↦ Tseq (ns (m + m₀)) i j, fun i j ↦ Cseq (ns (m + m₀)) i j))
      fun m ↦ ⟨fun i _ j _ ↦ hT_box _ (le_trans (by omega) (hm₀ _ (Nat.le_add_left _ _))) i j,
        fun i _ j _ ↦ hC_box _ (hm₀ _ (Nat.le_add_left _ _)) i j⟩
    let Tlim : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of TlimFn
    let Clim : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of ClimFn
    have hlimM : Tendsto (fun m ↦ (Tseq (ns (ms m + m₀)), Cseq (ns (ms m + m₀)))) atTop
        (𝓝 (Tlim, Clim)) := hlim
    have hsub : Tendsto (fun m ↦ ns (ms m + m₀)) atTop atTop :=
      hns.comp ((tendsto_add_atTop_nat m₀).comp hms_mono.tendsto_atTop)
    have hfeas_lim : IsLemniTCFeasible W Tlim Clim (lemniRate N) :=
      isLemniTCFeasible_of_tendsto (hfeas 0).isUnitLowerTriangular_W (lemniRate_pos N)
        (fun m ↦ hfeas (ns (ms m + m₀))) (continuous_fst.continuousAt.tendsto.comp hlimM)
        (continuous_snd.continuousAt.tendsto.comp hlimM) (hr.comp hsub)
    obtain ⟨hTeq, hCeq, _⟩ := lemni_tc_projection_eq hfeas_lim
    have hcomp : Tendsto (fun m ↦ (Tseq (ns (ms m + m₀)), Cseq (ns (ms m + m₀)))) atTop
        (𝓝 (lemniFactorTStar N, lemniFactorCStar N)) := by
      rwa [← hTeq, ← hCeq]
    exact ⟨fun m ↦ ms m + m₀, hcomp⟩
  exact ⟨continuous_fst.continuousAt.tendsto.comp hpair,
    continuous_snd.continuousAt.tendsto.comp hpair⟩

end LimitingFactors

/-! ### 2. Discovery of `lemniMatrix` and Theorem 1.3 (`thm:disttograd`) -/

section DiscoveryAndOptimality

private noncomputable def lemniStarProd (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  lemniFactorTStar N * lemniFactorCStar N

private lemma lemniStarProd_row_lt {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N)
    (j : Fin (N + 1)) :
    lemniStarProd N i j =
      if j = i then (1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)
      else if j.1 = i.1 + 1 then -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)
      else 0 := by
  let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩
  have hii1 : i ≠ i1 := by simp [Fin.ext_iff, i1]
  have hT_row : ∀ k, lemniFactorTStar N i k ≠ 0 → k = i ∨ k = i1 := fun k hk ↦ by
    by_contra hne; push Not at hne
    apply hk
    exact lemniFactorTStar_apply_ne (Ne.symm hne.1) (fun heq ↦ hne.2 (Fin.ext heq.symm))
  rw [lemniStarProd, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii1.symm, Finset.mem_univ i1⟩),
    Finset.sum_eq_zero (fun k hk ↦ by
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hT0 : lemniFactorTStar N i k = 0 := by
        by_contra hc; rcases hT_row k hc with rfl | rfl <;> contradiction
      rw [hT0, zero_mul]), add_zero]
  set α := (1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)
  have hTi : lemniFactorTStar N i i = α * (lemniPhi N i / lemniPhi N i1) :=
    lemniFactorTStar_diag_lt hi
  have hTi1 : lemniFactorTStar N i i1 = -α := by
    rw [lemniFactorTStar_superdiag hi]; dsimp only [α]; ring
  rw [hTi, hTi1]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hC0 : lemniFactorCStar N i j =
        -(lemniPhi N ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2⟩ - lemniPhi N j) /
          lemniPhi N i := lemniFactorCStar_apply_lt hji
    have hC1 : lemniFactorCStar N i1 j =
        -(lemniPhi N ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hji.trans (by
          rw [Fin.lt_def]; simp [i1]))) i1.2⟩ - lemniPhi N j) / lemniPhi N i1 :=
      lemniFactorCStar_apply_lt (hji.trans (by rw [Fin.lt_def]; simp [i1]))
    have hne1 : j ≠ i := hji.ne
    have hne2 : j.1 ≠ i.1 + 1 := by have := Fin.lt_def.mp hji; omega
    simp only [hne1, hne2, ↓reduceIte, hC0, hC1]
    have hφi := (lemniPhi_pos N i).ne'
    have hφ1 := (lemniPhi_pos N i1).ne'
    field_simp; ring
  · have hC0 := (lemniFactorCStar_isUnitLowerTriangular N).apply_diag j
    have hC1 : lemniFactorCStar N i1 j = -(lemniPhi N i1 - lemniPhi N j) / lemniPhi N i1 := by
      have hj1 : j < i1 := by rw [Fin.lt_def]; simp [i1]
      have hC1' := lemniFactorCStar_apply_lt hj1
      rwa [show (⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj1) i1.2⟩ : Fin (N + 1)) = i1
        from Fin.ext rfl] at hC1'
    simp only [↓reduceIte, hC0, hC1]
    have hφj := (lemniPhi_pos N j).ne'
    have hφ1 := (lemniPhi_pos N i1).ne'
    field_simp; ring
  · have hC0 := (lemniFactorCStar_isUnitLowerTriangular N).apply_of_lt hij
    rw [hC0, mul_zero, zero_add]
    by_cases h1 : j.1 = i.1 + 1
    · have hj_eq : j = i1 := Fin.ext h1
      subst hj_eq
      rw [(lemniFactorCStar_isUnitLowerTriangular N).apply_diag i1, mul_one]
      simp [hij.ne', h1, α]; ring
    · have hlt : i1 < j := by rw [Fin.lt_def]; have := Fin.lt_def.mp hij; simp [i1]; omega
      rw [(lemniFactorCStar_isUnitLowerTriangular N).apply_of_lt hlt, mul_zero]
      simp [hij.ne', h1]

private lemma lemniStarProd_row_last {N : ℕ} (j : Fin (N + 1)) :
    lemniStarProd N (Fin.last N) j =
      if h : j < Fin.last N then
        -(lemniPhi N ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩ - lemniPhi N j)
      else lemniPhi N (Fin.last N) := by
  rw [lemniStarProd, Matrix.mul_apply, Finset.sum_eq_single (Fin.last N)]
  · rw [lemniFactorTStar_diag_last]
    by_cases hj : j < Fin.last N
    · simp only [hj, ↓reduceDIte, lemniFactorCStar_apply_lt hj]
      have hφ := (lemniPhi_pos N (Fin.last N)).ne'
      field_simp
    · have hj_eq : j = Fin.last N := le_antisymm (Fin.le_last j) (not_lt.mp hj)
      subst hj_eq
      simp [(lemniFactorCStar_isUnitLowerTriangular N).apply_diag]
  · intro k _ hk
    have hk_lt : k < Fin.last N := lt_of_le_of_ne (Fin.le_last k) hk
    have hT0 : lemniFactorTStar N (Fin.last N) k = 0 :=
      (lemniFactorTStar_isUpperTriangular N) hk_lt
    rw [hT0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma lemniStarProd_diag {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    lemniStarProd N i i = (1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) := by
  rw [lemniStarProd_row_lt hi i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma lemniStarProd_superdiag {N : ℕ} {i j : Fin (N + 1)} (hi : i < Fin.last N)
    (hij : j.1 = i.1 + 1) :
    lemniStarProd N i j = -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) := by
  have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
  rw [lemniStarProd_row_lt hi j]; simp [hne, hij]

private lemma lemniStarProd_row_lt_eq_zero {N : ℕ} {i j : Fin (N + 1)} (hi : i < Fin.last N)
    (hne : j ≠ i) (h1 : j.1 ≠ i.1 + 1) : lemniStarProd N i j = 0 := by
  rw [lemniStarProd_row_lt hi j]; simp [hne, h1]

private lemma lemniStarProd_last_lt {N : ℕ} {j : Fin (N + 1)} (hj : j < Fin.last N) :
    lemniStarProd N (Fin.last N) j =
      -(lemniPhi N ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hj)⟩ - lemniPhi N j) := by
  rw [lemniStarProd_row_last j]; simp [hj]

private lemma lemniStarProd_last_last (N : ℕ) :
    lemniStarProd N (Fin.last N) (Fin.last N) = lemniPhi N (Fin.last N) := by
  rw [lemniStarProd_row_last]; simp

private lemma lemniStarProd_col_sum {N : ℕ} (j : Fin (N + 1)) :
    (((lemniFactorCStar N)ᵀ * (lemniFactorTStar N)ᵀ).mulVec (onesVec (Fin (N + 1)))) j =
      lemniRho N j.castSucc - lemniRho N j.succ := by
  rw [← transpose_mul, transpose_mulVec_onesVec]
  change ∑ i, lemniStarProd N i j = _
  have hsum_split : ∀ k : Fin (N + 1),
      (∑ i : Fin (N + 1), lemniStarProd N i k) =
        lemniStarProd N (Fin.last N) k +
          ∑ i ∈ Finset.Iio (Fin.last N), lemniStarProd N i k := fun k ↦ by
    rw [show Finset.univ = insert (Fin.last N) (Finset.Iio (Fin.last N)) by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]
      exact eq_or_lt_of_le (Fin.le_last x)]
    exact Finset.sum_insert Finset.notMem_Iio_self
  rw [hsum_split j, add_comm]
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hj
  · by_cases hN0 : N = 0
    · subst hN0
      have hI : Finset.Iio (Fin.last 0) = ∅ := by ext x; simp
      rw [hI, Finset.sum_empty, zero_add, lemniStarProd_last_last, Fin.last_zero, lemniPhi_zero]
      change 1 = lemniRho 0 0 - lemniRho 0 (Fin.last 1)
      rw [lemniRho_zero, lemniRho_last, sub_zero]
    · let prev : Fin (N + 1) := ⟨N - 1, by omega⟩
      have hprev_lt : prev < Fin.last N := by rw [Fin.lt_def]; simp [prev]; omega
      have hprev_mem : prev ∈ Finset.Iio (Fin.last N) := Finset.mem_Iio.mpr hprev_lt
      rw [← Finset.add_sum_erase _ _ hprev_mem,
        Finset.sum_eq_zero (fun i hi ↦ by
          have hip : i ≠ prev := (Finset.mem_erase.mp hi).1
          have hiN : i < Fin.last N := Finset.mem_Iio.mp (Finset.mem_erase.mp hi).2
          exact lemniStarProd_row_lt_eq_zero hiN hiN.ne' fun h ↦
            hip (Fin.ext (by simp only [prev, Fin.val_last] at h ⊢; omega))),
        add_zero, lemniStarProd_superdiag hprev_lt (by simp [prev]; omega),
        lemniStarProd_last_last]
      have hsucc : prev.succ = (Fin.last N).castSucc := by ext; simp [prev]; omega
      rw [hsucc, lemniRho_castSucc_last, show (Fin.last N).succ = Fin.last (N + 1) from rfl,
        lemniRho_last, sub_zero, lemniPhi_def, lemniRho_castSucc_last]
      have hΩ := (lemniOmega_pos N).ne'
      field_simp; ring
  · have hj_mem : j ∈ Finset.Iio (Fin.last N) := Finset.mem_Iio.mpr hj
    have hj_last := lemniStarProd_last_lt hj
    by_cases hj0 : j = 0
    · subst hj0
      have hsum_iio : ∑ i ∈ Finset.Iio (Fin.last N), lemniStarProd N i 0 =
          (1 - lemniRho N (0 : Fin (N + 1)).succ ^ 2) /
            (2 * lemniRho N (0 : Fin (N + 1)).succ) := by
        rw [← Finset.add_sum_erase _ _ hj_mem,
          Finset.sum_eq_zero (fun i hi ↦ by
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
            have hiN : i < Fin.last N := Finset.mem_Iio.mp (Finset.mem_erase.mp hi).2
            exact lemniStarProd_row_lt_eq_zero hiN hi0.symm (by simp)),
          add_zero, lemniStarProd_diag hj]
      rw [hsum_iio, hj_last, lemniPhi_zero, lemniPhi_def,
        show (⟨(0 : Fin (N + 1)).1 + 1, _⟩ : Fin (N + 1)).castSucc = (0 : Fin (N + 1)).succ by
          ext; rfl, Fin.castSucc_zero, lemniRho_zero]
      have hρ := (lemniRho_succ_pos_of_lt_last hj).ne'
      field_simp; ring
    · let prev : Fin (N + 1) := ⟨j.1 - 1, by omega⟩
      have hjpos := Fin.pos_of_ne_zero hj0
      have hprev_lt : prev < Fin.last N := by
        rw [Fin.lt_def]; have := Fin.lt_def.mp hj; simp [prev]; omega
      have hprev_mem : prev ∈ Finset.Iio (Fin.last N) := Finset.mem_Iio.mpr hprev_lt
      have hne : j ≠ prev := by
        intro h; have := congrArg Fin.val h; simp [prev] at this
        have := Fin.lt_def.mp hjpos; omega
      rw [← Finset.add_sum_erase _ _ hj_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hprev_mem⟩),
        Finset.sum_eq_zero (fun i hi ↦ by
          have hip : i ≠ prev := (Finset.mem_erase.mp hi).1
          have hij' : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hiN : i < Fin.last N :=
            Finset.mem_Iio.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
          exact lemniStarProd_row_lt_eq_zero hiN hij'.symm fun h ↦
            hip (Fin.ext (by simp only [prev]; omega))),
        add_zero, lemniStarProd_diag hj,
        lemniStarProd_superdiag hprev_lt (by simp [prev]; have := Fin.lt_def.mp hjpos; omega),
        hj_last]
      have hp_succ : prev.succ = j.castSucc := by
        ext; simp [prev]; have := Fin.lt_def.mp hjpos; omega
      rw [hp_succ, lemniPhi_def, lemniPhi_def,
        show (⟨j.1 + 1, _⟩ : Fin (N + 1)).castSucc = j.succ by ext; rfl]
      have hρj := (lemniRho_castSucc_pos N j).ne'
      have hρj1 := (lemniRho_succ_pos_of_lt_last hj).ne'
      field_simp; ring

/-- Admissibility of `(lemniFactorTStar N, lemniFactorCStar N)` in `IsLemniAdmissibleFactors`
(Appendix E.3). -/
theorem isLemniAdmissibleFactors_lemniFactorStar (N : ℕ) :
    IsLemniAdmissibleFactors (lemniFactorTStar N) (lemniFactorCStar N) := by
  have hTu := lemniFactorTStar_isUpperTriangular N
  have hCu := lemniFactorCStar_isUnitLowerTriangular N
  have hTnn : ∀ i, 0 ≤ lemniFactorTStar N i i := fun i ↦ (lemniFactorTStar_diag_pos N i).le
  have hTnp : ∀ i j, i < j → lemniFactorTStar N i j ≤ 0 := fun i j hij ↦ by
    rw [lemniFactorTStar_apply_gt hij]
    split_ifs with h1
    · have hlt : i < Fin.last N := by rw [Fin.lt_def]; simp; have := j.2; omega
      have hρ0 := lemniRho_succ_pos_of_lt_last hlt
      have h1mr : 0 ≤ 1 - lemniRho N i.succ ^ 2 := by nlinarith [lemniRho_succ_lt_one N i]
      rw [neg_div, neg_nonpos]; exact div_nonneg h1mr (by positivity)
    · exact le_rfl
  have hCnp : ∀ i j, j < i → lemniFactorCStar N i j ≤ 0 := fun i j hji ↦ by
    rw [lemniFactorCStar_apply_lt hji]
    have hlt :
        lemniPhi N j ≤ lemniPhi N ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2⟩ :=
      lemniPhi_mono N (by rw [Fin.le_iff_val_le_val]; simp)
    rw [neg_div, neg_nonpos]; exact div_nonneg (sub_nonneg.mpr hlt) (lemniPhi_pos N i).le
  have hAoff : HasNonposOffDiag (lemniStarProd N) := hasNonposOffDiag_iff.mpr fun i j hij ↦ by
    by_cases hi : i < Fin.last N
    · rw [lemniStarProd_row_lt hi j, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm)]
      split_ifs with h1
      · have hρ0 := lemniRho_succ_pos_of_lt_last hi
        have h1mr : 0 ≤ 1 - lemniRho N i.succ ^ 2 := by nlinarith [lemniRho_succ_lt_one N i]
        rw [neg_div, neg_nonpos]; exact div_nonneg h1mr (by positivity)
      · exact le_rfl
    · have hi_eq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
      subst hi_eq
      have hj : j < Fin.last N := lt_of_le_of_ne (Fin.le_last j) hij.symm
      rw [lemniStarProd_last_lt hj, neg_nonpos]
      exact sub_nonneg.mpr (lemniPhi_mono N (by rw [Fin.le_iff_val_le_val]; simp))
  have hrow : ((lemniFactorTStar N * lemniFactorCStar N).mulVec (onesVec (Fin (N + 1)))) =
      stdBasis (Fin.last N) := by
    ext i; rw [mulVec_onesVec]
    change ∑ j, lemniStarProd N i j = stdBasis (Fin.last N) i
    by_cases hi : i < Fin.last N
    · let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩
      have hii1 : i ≠ i1 := by simp [Fin.ext_iff, i1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii1.symm, Finset.mem_univ i1⟩),
        Finset.sum_eq_zero (fun k hk ↦ by
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          exact lemniStarProd_row_lt_eq_zero hi hki fun h ↦ hk1 (Fin.ext h)),
        add_zero, lemniStarProd_diag hi, lemniStarProd_superdiag hi (rfl : i1.1 = i.1 + 1),
        stdBasis_apply_ne hi.ne]
      ring
    · have hi_eq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
      subst hi_eq; rw [stdBasis_apply_same]
      calc
        ∑ j : Fin (N + 1), lemniStarProd N (Fin.last N) j =
            lemniStarProd N (Fin.last N) (Fin.last N) +
              ∑ j ∈ Finset.Iio (Fin.last N), lemniStarProd N (Fin.last N) j := by
          rw [← Finset.sum_insert Finset.notMem_Iio_self,
            show insert (Fin.last N) (Finset.Iio (Fin.last N)) = Finset.univ by
              ext k; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true]
              exact eq_or_lt_of_le (Fin.le_last k)]
        _ = lemniPhi N (Fin.last N) + -(lemniPhi N (Fin.last N) - 1) := by
          have hsum_val : ∑ j ∈ Finset.Iio (Fin.last N), lemniStarProd N (Fin.last N) j =
              -∑ j ∈ Finset.Iio (Fin.last N),
                (if h : j < Fin.last N then
                  lemniPhi N ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩ - lemniPhi N j
                else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjlt : j < Fin.last N := Finset.mem_Iio.mp hj
            rw [lemniStarProd_last_lt hjlt]; simp [hjlt]
          rw [lemniStarProd_last_last N, hsum_val, sum_Iio_diff (lemniPhi N) (Fin.last N),
            lemniPhi_zero]
        _ = 1 := by ring
  rw [isLemniAdmissibleFactors_def]
  exact ⟨hTu, hTnn, hTnp, hCu, hCnp, hAoff,
    fun i ↦ by rw [hrow, stdBasis_apply]; split_ifs <;> norm_num,
    fun j ↦ by
      rw [lemniStarProd_col_sum j]
      exact sub_nonneg.mpr (lemniRho_antitone N j.castSucc_lt_succ.le)⟩

private lemma lemni_alpha_rev_id {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    (1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) * lemniPhi N i.rev =
      (1 + lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) := by
  rw [lemniPhi_rev_eq N i]
  have hρ1 := (lemniRho_succ_pos_of_lt_last hi).ne'
  have h1mr : 1 - lemniRho N i.succ ^ 2 ≠ 0 := by
    have := lemniRho_succ_lt_one N i; have := (lemniRho_mem_Icc N i.succ).1; nlinarith
  field_simp

private lemma lemniMatrix_last_row {N : ℕ} (i : Fin (N + 1)) :
    lemniMatrix N (Fin.last N) i =
      lemniOmega N * (lemniRho N i.castSucc - lemniRho N i.succ) := by
  by_cases hi : i < Fin.last N
  · rw [lemniMatrix_apply_of_lt hi, Fin.rev_last, lemniPhi_zero, lemniPhi_rev_eq N i,
      lemniPhi_def, lemniPhi_def,
      show (⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ : Fin (N + 1)).castSucc = i.succ by
        ext; rfl]
    set r0 := lemniRho N i.castSucc
    set r1 := lemniRho N i.succ
    have hρ0 := (lemniRho_castSucc_pos N i).ne'
    have hρ1 := (lemniRho_succ_pos_of_lt_last hi).ne'
    have hdiff : r0 - r1 ≠ 0 := (sub_pos.mpr (lemniRho_strictAnti N i.castSucc_lt_succ)).ne'
    have h1mr : 1 - r1 ^ 2 ≠ 0 := by
      have := lemniRho_succ_lt_one N i; have := (lemniRho_mem_Icc N i.succ).1; nlinarith
    have hrec := lemniRho_rate_recursion N i
    have hΩ_eq : lemniOmega N = r0 * (1 - r1 ^ 2) / (r0 - r1) ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 hdiff)).mpr hrec
    rw [hΩ_eq]
    have hsub1 : (1 + r1 ^ 2) / (2 * r1) - (1 + r0 ^ 2) / (2 * r0) =
        (r0 - r1) * (1 - r0 * r1) / (2 * r0 * r1) := by
      have hden1 : 2 * r1 ≠ 0 := mul_ne_zero two_ne_zero hρ1
      have hden0 : 2 * r0 ≠ 0 := mul_ne_zero two_ne_zero hρ0
      have hden01 : 2 * r0 * r1 ≠ 0 := mul_ne_zero hden0 hρ1
      rw [div_sub_div _ _ hden1 hden0, div_eq_div_iff (mul_ne_zero hden1 hden0) hden01]; ring
    have hsub2 : (1 + r1 ^ 2) / (1 - r1 ^ 2) - 1 = 2 * r1 ^ 2 / (1 - r1 ^ 2) := by
      rw [div_sub_one h1mr]; ring_nf
    rw [hsub1, hsub2]
    have hden_lhs : (r0 - r1) ^ 2 * (2 * r0 * r1) * (1 - r1 ^ 2) ≠ 0 := by
      have hden01 : 2 * r0 * r1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hρ0) hρ1
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdiff) hden01) h1mr
    have hprod_eq :
        (r0 * (1 - r1 ^ 2) / (r0 - r1) ^ 2) *
            ((r0 - r1) * (1 - r0 * r1) / (2 * r0 * r1)) * (2 * r1 ^ 2 / (1 - r1 ^ 2)) =
          (r1 * (1 - r0 * r1)) / (r0 - r1) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hden_lhs hdiff]; ring
    rw [hprod_eq, one_add_div hdiff, div_mul_eq_mul_div, div_eq_div_iff hdiff (pow_ne_zero 2 hdiff)]
    ring
  · have hi_eq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
    subst hi_eq
    rw [lemniMatrix_diag, lemniRho_castSucc_last,
      show (Fin.last N).succ = Fin.last (N + 1) from rfl,
      lemniRho_last, sub_zero, mul_one_div_cancel (lemniOmega_pos N).ne']

private lemma lemniStarProd_transpose_mulVec_phi_rev (N : ℕ) :
    (lemniStarProd N)ᵀ.mulVec (fun i ↦ lemniPhi N i.rev) = stdBasis 0 := by
  ext j; rw [mulVec, dotProduct]
  have htr : (∑ i : Fin (N + 1), (lemniStarProd N)ᵀ j i * lemniPhi N i.rev) =
      ∑ i : Fin (N + 1), lemniStarProd N i j * lemniPhi N i.rev :=
    Finset.sum_congr rfl fun i _ ↦ by simp [transpose_apply]
  have hsplit : (∑ i : Fin (N + 1), lemniStarProd N i j * lemniPhi N i.rev) =
      lemniStarProd N (Fin.last N) j * lemniPhi N (Fin.last N).rev +
        ∑ i ∈ Finset.Iio (Fin.last N), lemniStarProd N i j * lemniPhi N i.rev := by
    rw [show Finset.univ = insert (Fin.last N) (Finset.Iio (Fin.last N)) by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]
      exact eq_or_lt_of_le (Fin.le_last x)]
    exact Finset.sum_insert Finset.notMem_Iio_self
  rw [htr, hsplit, add_comm, Fin.rev_last, lemniPhi_zero, mul_one]
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hj
  · by_cases hN0 : N = 0
    · subst hN0
      rw [show Finset.Iio (Fin.last 0) = ∅ by ext x; simp, Finset.sum_empty, zero_add,
        lemniStarProd_last_last 0, Fin.last_zero, lemniPhi_zero, stdBasis_apply_same]
    · let prev : Fin (N + 1) := ⟨N - 1, by omega⟩
      have hprev_lt : prev < Fin.last N := by rw [Fin.lt_def]; simp [prev]; omega
      have hlast_ne0 : Fin.last N ≠ (0 : Fin (N + 1)) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hprev_val : lemniStarProd N prev (Fin.last N) =
          -(1 - lemniRho N prev.succ ^ 2) / (2 * lemniRho N prev.succ) :=
        lemniStarProd_superdiag hprev_lt (by simp [prev]; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Iio.mpr hprev_lt),
        Finset.sum_eq_zero (fun i hi ↦ by
          have hip : i ≠ prev := (Finset.mem_erase.mp hi).1
          have hiN : i < Fin.last N := Finset.mem_Iio.mp (Finset.mem_erase.mp hi).2
          rw [lemniStarProd_row_lt_eq_zero hiN hiN.ne' fun h ↦
            hip (Fin.ext (by simp only [prev, Fin.val_last] at h ⊢; omega)), zero_mul]),
        add_zero, hprev_val, lemniStarProd_last_last N, stdBasis_apply_ne hlast_ne0]
      have hsucc : prev.succ = (Fin.last N).castSucc := by ext; simp [prev]; omega
      have hid := lemni_alpha_rev_id hprev_lt
      rw [hsucc, ← lemniPhi_def] at hid
      rw [neg_div, neg_mul, hsucc, hid, neg_add_cancel]
  · have hj_mem : j ∈ Finset.Iio (Fin.last N) := Finset.mem_Iio.mpr hj
    let j1 : Fin (N + 1) := ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hj)⟩
    have hj_last : lemniStarProd N (Fin.last N) j = -(lemniPhi N j1 - lemniPhi N j) :=
      lemniStarProd_last_lt hj
    have hαj : (1 - lemniRho N j.succ ^ 2) / (2 * lemniRho N j.succ) * lemniPhi N j.rev =
        lemniPhi N j1 := by
      simpa only [lemniPhi_def, show j1.castSucc = j.succ by ext; rfl] using lemni_alpha_rev_id hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [← Finset.add_sum_erase _ _ hj_mem,
        Finset.sum_eq_zero (fun i hi ↦ by
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          have hiN : i < Fin.last N := Finset.mem_Iio.mp (Finset.mem_erase.mp hi).2
          rw [lemniStarProd_row_lt_eq_zero hiN hi0.symm (by simp), zero_mul]),
        add_zero, lemniStarProd_diag hj, hαj, hj_last, lemniPhi_zero, stdBasis_apply_same]
      ring
    · let prev : Fin (N + 1) := ⟨j.1 - 1, by omega⟩
      have hjpos := Fin.pos_of_ne_zero hj0
      have hprev_lt : prev < Fin.last N := by
        rw [Fin.lt_def]; have := Fin.lt_def.mp hj; simp [prev]; omega
      have hne : j ≠ prev := by
        intro h; have := congrArg Fin.val h; simp [prev] at this
        have := Fin.lt_def.mp hjpos; omega
      have hprev_val : lemniStarProd N prev j =
          -(1 - lemniRho N prev.succ ^ 2) / (2 * lemniRho N prev.succ) :=
        lemniStarProd_superdiag hprev_lt (by simp [prev]; have := Fin.lt_def.mp hjpos; omega)
      rw [← Finset.add_sum_erase _ _ hj_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_Iio.mpr hprev_lt⟩),
        Finset.sum_eq_zero (fun i hi ↦ by
          have hip : i ≠ prev := (Finset.mem_erase.mp hi).1
          have hij' : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hiN : i < Fin.last N :=
            Finset.mem_Iio.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
          rw [lemniStarProd_row_lt_eq_zero hiN hij'.symm fun h ↦
            hip (Fin.ext (by simp only [prev]; omega)), zero_mul]),
        add_zero, lemniStarProd_diag hj, hprev_val, hj_last, hαj, stdBasis_apply_ne hj0]
      have hsucc : prev.succ = j.castSucc := by
        ext; simp [prev]; have := Fin.lt_def.mp hjpos; omega
      have hidp := lemni_alpha_rev_id hprev_lt
      rw [hsucc, ← lemniPhi_def] at hidp
      rw [neg_div, neg_mul, hsucc, hidp]; ring

private lemma symMatrix_lemniMatrix_transpose_mul_lemniStarProd (N : ℕ) :
    symMatrix ((lemniMatrix N)ᵀ * lemniStarProd N) =
      (lemniOmega N / 2) •
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) +
      (lemniOmega N / 2) •
        vecMulVec (fun j ↦ lemniRho N j.castSucc - lemniRho N j.succ)
          (fun j ↦ lemniRho N j.castSucc - lemniRho N j.succ) := by
  let δ : Fin (N + 1) → ℝ := fun j ↦ lemniRho N j.castSucc - lemniRho N j.succ
  let R : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    (lemniOmega N / 2) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) +
      (lemniOmega N / 2) • vecMulVec δ δ
  have hRsym : R.IsSymm := by
    ext i j; simp [R, vecMulVec_apply, mul_comm]
  have hcol := lemniStarProd_col_sum (N := N)
  have hphi := lemniStarProd_transpose_mulVec_phi_rev N
  have hle : ∀ i j : Fin (N + 1), i ≤ j → symMatrix ((lemniMatrix N)ᵀ * lemniStarProd N) i j =
      R i j := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [symMatrix_apply, add_self_div_two]
      change (∑ m : Fin (N + 1), lemniMatrix N m i * lemniStarProd N m i) = R i i
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hiN
      · rw [Finset.sum_eq_single (Fin.last N)]
        · rw [lemniMatrix_diag, one_mul, lemniStarProd_last_last N]
          simp only [R, δ, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
            stdBasis_apply_same, mul_one, smul_eq_mul, lemniPhi_def, lemniRho_castSucc_last,
            show (Fin.last N).succ = Fin.last (N + 1) from rfl, lemniRho_last, sub_zero]
          have hΩ := (lemniOmega_pos N).ne'
          field_simp [hΩ]
        · intro m _ hm
          rw [lemniMatrix_apply_of_gt (lt_of_le_of_ne (Fin.le_last m) hm), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hsplit : (∑ m : Fin (N + 1), lemniMatrix N m i * lemniStarProd N m i) =
            lemniMatrix N i i * lemniStarProd N i i +
              lemniMatrix N (Fin.last N) i * lemniStarProd N (Fin.last N) i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hiN.ne', Finset.mem_univ _⟩),
            Finset.sum_eq_zero (fun m hm ↦ by
              have hmN : m ≠ Fin.last N := (Finset.mem_erase.mp hm).1
              have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
              rcases lt_or_gt_of_ne hmi with hlt_mi | hgt_im
              · rw [lemniMatrix_apply_of_gt hlt_mi, zero_mul]
              · have hm_lt : m < Fin.last N := lt_of_le_of_ne (Fin.le_last m) hmN
                have hi_ne : i.1 ≠ m.1 + 1 := by have := Fin.lt_def.mp hgt_im; omega
                rw [lemniStarProd_row_lt_eq_zero hm_lt hmi.symm hi_ne, mul_zero]),
            add_zero, add_comm]
        rw [hsplit, lemniMatrix_diag, one_mul, lemniStarProd_diag hiN, lemniMatrix_last_row i,
          lemniStarProd_last_lt hiN]
        simp only [R, δ, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
          stdBasis_apply_ne hiN.ne, mul_zero, smul_eq_mul, zero_add]
        rw [lemniPhi_def, lemniPhi_def,
          show (⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hiN)⟩ : Fin (N + 1)).castSucc = i.succ
            by ext; rfl]
        set r0 := lemniRho N i.castSucc
        set r1 := lemniRho N i.succ
        have hρ0 := (lemniRho_castSucc_pos N i).ne'
        have hρ1 := (lemniRho_succ_pos_of_lt_last hiN).ne'
        have hrec := lemniRho_rate_recursion N i
        have hpoly : r0 * (1 - r1 ^ 2) +
            lemniOmega N * (r0 - r1) * (r1 * (1 + r0 ^ 2) - r0 * (1 + r1 ^ 2)) =
            lemniOmega N * (r0 - r1) ^ 2 * (r0 * r1) := by
          have hfac : r1 * (1 + r0 ^ 2) - r0 * (1 + r1 ^ 2) = -(r0 - r1) * (1 - r0 * r1) := by
            ring
          rw [hfac]; nlinarith [hrec]
        have hdiff_sub : (1 + r1 ^ 2) / (2 * r1) - (1 + r0 ^ 2) / (2 * r0) =
            (r0 * (1 + r1 ^ 2) - r1 * (1 + r0 ^ 2)) / (2 * r0 * r1) := by
          have hden1 : 2 * r1 ≠ 0 := mul_ne_zero two_ne_zero hρ1
          have hden0 : 2 * r0 ≠ 0 := mul_ne_zero two_ne_zero hρ0
          rw [div_sub_div _ _ hden1 hden0,
            div_eq_div_iff (mul_ne_zero hden1 hden0) (mul_ne_zero hden0 hρ1)]; ring
        rw [hdiff_sub]
        have hden : 2 * r0 * r1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hρ0) hρ1
        have hlhs : (1 - r1 ^ 2) / (2 * r1) +
            lemniOmega N * (r0 - r1) * -((r0 * (1 + r1 ^ 2) - r1 * (1 + r0 ^ 2)) /
              (2 * r0 * r1)) =
            (r0 * (1 - r1 ^ 2) +
              lemniOmega N * (r0 - r1) * (r1 * (1 + r0 ^ 2) - r0 * (1 + r1 ^ 2))) /
              (2 * r0 * r1) := by
          rw [mul_neg, mul_div_assoc', ← sub_eq_add_neg,
            div_sub_div _ _ (mul_ne_zero two_ne_zero hρ1) hden,
            div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hρ1) hden) hden]; ring
        rw [hlhs, hpoly, div_eq_iff hden]; ring
    · have hiN : i < Fin.last N := lt_of_lt_of_le hlt (Fin.le_last j)
      let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hiN)⟩
      have hWT_ij : ((lemniMatrix N)ᵀ * lemniStarProd N) i j =
          (1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) * lemniPhi N i.rev) * δ j := by
        have hsum_eq : (∑ m : Fin (N + 1), lemniMatrix N m i * lemniStarProd N m j) =
            ∑ m : Fin (N + 1), (1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) *
              (lemniPhi N i.rev - lemniPhi N m.rev)) * lemniStarProd N m j := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rcases lt_trichotomy m i with hmi | rfl | him
          · have hmN : m < Fin.last N := hmi.trans hiN
            have hne' : j ≠ m := (hmi.trans hlt).ne'
            have hm1 : j.1 ≠ m.1 + 1 := by
              have := Fin.lt_def.mp hmi; have := Fin.lt_def.mp hlt; omega
            rw [lemniStarProd_row_lt_eq_zero hmN hne' hm1, mul_zero, mul_zero]
          · rw [lemniMatrix_diag, sub_self, mul_zero, add_zero]
          · rw [lemniMatrix_apply_of_lt him]
        change (∑ m : Fin (N + 1), lemniMatrix N m i * lemniStarProd N m j) = _
        rw [hsum_eq]
        have hsplit : (∑ m : Fin (N + 1), (1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) *
              (lemniPhi N i.rev - lemniPhi N m.rev)) * lemniStarProd N m j) =
            (1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) * lemniPhi N i.rev) *
              (∑ m : Fin (N + 1), lemniStarProd N m j) -
            lemniOmega N * (lemniPhi N i1 - lemniPhi N i) *
              (∑ m : Fin (N + 1), lemniStarProd N m j * lemniPhi N m.rev) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hcs : (∑ m : Fin (N + 1), lemniStarProd N m j) = δ j := by
          have h := hcol j; rwa [← transpose_mul, transpose_mulVec_onesVec] at h
        have hmv : (∑ m : Fin (N + 1), lemniStarProd N m j * lemniPhi N m.rev) = 0 := by
          have hj0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hlt).ne'
          simpa only [mulVec, dotProduct, transpose_apply, stdBasis_apply_ne hj0] using
            congrFun hphi j
        rw [hsplit, hcs, hmv, mul_zero, sub_zero]
      have hWT_ji : ((lemniMatrix N)ᵀ * lemniStarProd N) j i =
          -(lemniOmega N * δ j) * (lemniPhi N i1 - lemniPhi N i) := by
        change (∑ m : Fin (N + 1), lemniMatrix N m j * lemniStarProd N m i) = _
        rw [Finset.sum_eq_single (Fin.last N)]
        · rw [lemniMatrix_last_row j, lemniStarProd_last_lt hiN]
          dsimp [δ, i1]; ring
        · intro m _ hmN
          by_cases hmj : m < j
          · rw [lemniMatrix_apply_of_gt hmj, zero_mul]
          · have hjm : j ≤ m := not_lt.mp hmj
            have hmi : i < m := lt_of_lt_of_le hlt hjm
            have hm_lt : m < Fin.last N := lt_of_le_of_ne (Fin.le_last m) hmN
            have hi_ne : i.1 ≠ m.1 + 1 := by have := Fin.lt_def.mp hmi; omega
            rw [lemniStarProd_row_lt_eq_zero hm_lt hmi.ne hi_ne, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [symMatrix_apply, hWT_ij, hWT_ji]
      have hW_last : lemniMatrix N (Fin.last N) i =
          1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) * lemniPhi N i.rev -
            lemniOmega N * (lemniPhi N i1 - lemniPhi N i) := by
        rw [lemniMatrix_apply_of_lt hiN, Fin.rev_last, lemniPhi_zero]; ring
      have hid : ((1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) * lemniPhi N i.rev) * δ j +
          -(lemniOmega N * δ j) * (lemniPhi N i1 - lemniPhi N i)) / 2 =
          (δ j * (1 + lemniOmega N * (lemniPhi N i1 - lemniPhi N i) * lemniPhi N i.rev -
            lemniOmega N * (lemniPhi N i1 - lemniPhi N i))) / 2 := by ring
      rw [hid, ← hW_last, lemniMatrix_last_row i]
      simp only [R, δ, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        stdBasis_apply_ne hiN.ne, zero_mul, smul_eq_mul]; ring
  ext i j
  rcases le_total i j with hij | hji
  · exact hle i j hij
  · change symMatrix ((lemniMatrix N)ᵀ * lemniStarProd N) i j = R i j
    rw [(symMatrix_isSymm _).apply j i, hRsym.apply j i]
    exact hle j i hji

/-- Optimal `TC` feasibility of `lemniMatrix N` at `lemniRate N` (Appendix E.3). -/
theorem lemniMatrix_tc_feasible (N : ℕ) :
    IsLemniTCFeasible (lemniMatrix N) (lemniFactorTStar N) (lemniFactorCStar N) (lemniRate N) := by
  have hAd := isLemniAdmissibleFactors_lemniFactorStar N
  rw [isLemniTCFeasible_def]
  refine ⟨lemniMatrix_isUnitLowerTriangular N, hAd, ?_, lemniRate_pos N⟩
  rw [posSemidef_scalarTopLeftBlock_iff (half_pos (Real.sqrt_pos.mpr (lemniRate_pos N)))]
  have hsqrt : Real.sqrt (lemniRate N) = 1 / lemniOmega N := by
    rw [lemniRate_def, one_div, one_div, Real.sqrt_inv, Real.sqrt_sq (lemniOmega_pos N).le]
  have hcol :
      (((lemniFactorCStar N)ᵀ * (lemniFactorTStar N)ᵀ).mulVec (onesVec (Fin (N + 1)))) =
        fun j ↦ lemniRho N j.castSucc - lemniRho N j.succ := funext lemniStarProd_col_sum
  have hzero : symMatrix ((lemniMatrix N)ᵀ * (lemniFactorTStar N * lemniFactorCStar N)) -
      (1 / (2 * Real.sqrt (lemniRate N))) •
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) -
      (1 / (Real.sqrt (lemniRate N) / 2)) •
        vecMulVec (-(1 / 2 : ℝ) • (((lemniFactorCStar N)ᵀ * (lemniFactorTStar N)ᵀ).mulVec
            (onesVec (Fin (N + 1)))))
          (-(1 / 2 : ℝ) • (((lemniFactorCStar N)ᵀ * (lemniFactorTStar N)ᵀ).mulVec
            (onesVec (Fin (N + 1))))) = 0 := by
    change symMatrix ((lemniMatrix N)ᵀ * lemniStarProd N) - _ - _ = 0
    rw [symMatrix_lemniMatrix_transpose_mul_lemniStarProd N, hsqrt, hcol]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply,
      vecMulVec_apply, smul_eq_mul, Matrix.zero_apply]
    have hΩ := (lemniOmega_pos N).ne'
    field_simp; ring
  rw [hzero]; exact PosSemidef.zero

/-- Dual PEP upper bound `lemniDualPEPVal (lemniMatrix N) ≤ lemniRate N`. -/
theorem lemniDualPEPVal_lemniMatrix_le (N : ℕ) :
    lemniDualPEPVal (lemniMatrix N) ≤ lemniRate N := by
  rw [lemniDualPEPVal_def]
  exact csInf_le ⟨0, fun _ ⟨_, hd⟩ ↦ hd.nonneg⟩
    ⟨_, (lemniMatrix_tc_feasible N).isLemniDualPEPFeasible⟩

/-- Worst-case distance-to-gradient upper bound
`worstCaseDistToGrad d (lemniMatrix N) ≤ lemniRate N` in any dimension `d`. -/
theorem worstCaseDistToGrad_lemniMatrix_le (d N : ℕ) :
    worstCaseDistToGrad d (lemniMatrix N) ≤ lemniRate N :=
  (worstCaseDistToGrad_le_lemniPrimalPEPVal d (lemniMatrix N)).trans
    ((lemniPrimalPEPVal_le_lemniDualPEPVal (lemniMatrix_isUnitLowerTriangular N)).trans
      (lemniDualPEPVal_lemniMatrix_le N))

/-- Minimax lower bound: for `N + 2 ≤ d`, every fixed-step method `W` satisfies
`lemniRate N ≤ worstCaseDistToGrad d W`. -/
theorem lemniRate_le_worstCaseDistToGrad {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    lemniRate N ≤ worstCaseDistToGrad d W := by
  have hWu := mem_fixedStepMethods_iff.mp hW
  rw [worstCaseDistToGrad_eq_lemniDualPEPVal hd hWu]
  obtain ⟨Λseq, rseq, hseq, hlim⟩ := exists_pos_lemniDualPEPFeasible_seq hWu
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨_, _, _, htc⟩ := (hseq k).2.exists_lemniTCFeasible hWu (hseq k).1
  exact htc.lemniRate_le

/-- **Theorem 1.3 (`thm:disttograd`, exact rate of `lemniMatrix`)**: for `N + 2 ≤ d`,
`worstCaseDistToGrad d (lemniMatrix N) = lemniRate N`. -/
theorem worstCaseDistToGrad_lemniMatrix {N d : ℕ} (hd : N + 2 ≤ d) :
    worstCaseDistToGrad d (lemniMatrix N) = lemniRate N :=
  le_antisymm (worstCaseDistToGrad_lemniMatrix_le d N)
    (lemniRate_le_worstCaseDistToGrad hd (lemniMatrix_mem_fixedStepMethods N))

/-- **Theorem 1.3 (`thm:disttograd`, minimax optimal rate)**: for `N + 2 ≤ d`,
`minimaxDistToGrad N d = lemniRate N`. -/
theorem minimaxDistToGrad_eq_lemniRate {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxDistToGrad N d = lemniRate N := by
  rw [minimaxDistToGrad_def]
  refine le_antisymm ?_ ?_
  · have hle : sInf (worstCaseDistToGrad d '' fixedStepMethods N) ≤
        worstCaseDistToGrad d (lemniMatrix N) :=
      csInf_le ⟨lemniRate N, fun _ ⟨W, hW, hEq⟩ ↦
        hEq ▸ lemniRate_le_worstCaseDistToGrad hd hW⟩
        ⟨lemniMatrix N, lemniMatrix_mem_fixedStepMethods N, rfl⟩
    exact hle.trans_eq (worstCaseDistToGrad_lemniMatrix hd)
  · refine le_csInf ((nonempty_fixedStepMethods N).image _) ?_
    rintro _ ⟨W, hW, rfl⟩; exact lemniRate_le_worstCaseDistToGrad hd hW

/-- **Theorem 1.3 (`thm:disttograd`, uniqueness of `lemniMatrix`)**: for `N + 2 ≤ d` and any
fixed-step method `W ∈ fixedStepMethods N`, `W` attains `minimaxDistToGrad N d` if and only if
`W = lemniMatrix N`. -/
theorem worstCaseDistToGrad_eq_minimax_iff_eq_lemniMatrix {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    worstCaseDistToGrad d W = minimaxDistToGrad N d ↔ W = lemniMatrix N := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, worstCaseDistToGrad_lemniMatrix hd, minimaxDistToGrad_eq_lemniRate hd]⟩
  have hWu := mem_fixedStepMethods_iff.mp hW
  rw [worstCaseDistToGrad_eq_lemniDualPEPVal hd hWu, minimaxDistToGrad_eq_lemniRate hd] at h
  obtain ⟨Λseq, rseq, hseq, hlim⟩ := exists_pos_lemniDualPEPFeasible_seq hWu
  rw [h] at hlim
  choose Tseq Cseq hTC_spec using fun k ↦ (hseq k).2.exists_lemniTCFeasible hWu (hseq k).1
  have hfeas : ∀ k, IsLemniTCFeasible W (Tseq k) (Cseq k) (rseq k) := fun k ↦ (hTC_spec k).2
  obtain ⟨hT, hC⟩ := tendsto_lemniFactors_of_tendsto_rate hfeas hlim
  have hW_feas : IsLemniTCFeasible W (lemniFactorTStar N) (lemniFactorCStar N) (lemniRate N) :=
    isLemniTCFeasible_of_tendsto hWu (lemniRate_pos N) hfeas hT hC hlim
  obtain ⟨_, _, htight⟩ := lemni_tc_projection_eq hW_feas
  exact lemni_eliminate_W_unique (isUnit_det_lemniFactorTStar N) htight hW_feas
    (lemniMatrix_tc_feasible N)

/-- **Theorem 1.3 (`thm:disttograd`, general-dimension `Θ(1 / N ^ 4)` rate)**: for any
dimension sequence `d : ℕ → ℕ` eventually satisfying `N + 2 ≤ d N`,
`minimaxDistToGrad N (d N) = Θ(1 / N ^ 4)`. -/
theorem minimaxDistToGrad_isTheta_of_ge {d : ℕ → ℕ}
    (hd : ∀ᶠ N in atTop, N + 2 ≤ d N) :
    (fun N : ℕ ↦ minimaxDistToGrad N (d N)) =Θ[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 4) := by
  have hEq : (fun N : ℕ ↦ minimaxDistToGrad N (d N)) =ᶠ[atTop] lemniRate :=
    hd.mono fun _ hN ↦ minimaxDistToGrad_eq_lemniRate hN
  exact hEq.isTheta.trans lemniRate_isTheta

/-- **Theorem 1.3 (`thm:disttograd`, `Θ(1 / N ^ 4)` rate)**:
`minimaxDistToGrad N (N + 2) = Θ(1 / N ^ 4)` as `N → ∞`. -/
theorem minimaxDistToGrad_isTheta :
    (fun N : ℕ ↦ minimaxDistToGrad N (N + 2)) =Θ[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 4) :=
  minimaxDistToGrad_isTheta_of_ge (Eventually.of_forall fun _ ↦ le_rfl)

end DiscoveryAndOptimality

end Papers.arxiv_2609_07671
