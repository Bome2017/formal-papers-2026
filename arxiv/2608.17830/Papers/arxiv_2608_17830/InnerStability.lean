module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.NonDegeneracy
public import Papers.arxiv_2608_17830.AlternativeCones
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Inner Stability and Lipschitz Upper-Semicontinuity Under `(ILICQ)` and `(ISOSC')`

Formalization of the inner stability estimates supporting the second-order expansion of `φ` in
Appendix A (`MinMax.tex:2284-2315`) of Stefano Cipolla, Oliver Stein, and Alain Zemkoho,
*A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`):

- `QuadraticMinMaxProblem.obj_add_sub_obj_of_innerKKT`: quadratic Taylor identity around an inner
  KKT point along perturbed feasible directions.
- `QuadraticMinMaxProblem.exists_inner_feasible_perturbation_of_hasILICQ`: local feasible inner
  perturbation via right inverse of `[B_I; 1_{ȳ}]` under `(ILICQ)`.
- `QuadraticMinMaxProblem.exists_mem_innerOptSet_of_nonempty`: attainment of `S(x)` near `x̄` under
  `InnerKKT` and `(ISOSC')`.
- `QuadraticMinMaxProblem.eventually_inner_optimalValue_lower_bound`: local linear lower bound on
  `φ(x) - φ(x̄)`.
- `QuadraticMinMaxProblem.innerOptSet_lipschitz_bound`: Aubin/Lipschitz upper-semicontinuity
  `‖y - ȳ‖ ≤ M ‖x - x̄‖` for all `y ∈ S(x)` near `x̄` under `(ILICQ)` and `(ISOSC')` (without
  inner strict complementarity `(ISCS)`).

## Formalization Notes

None.
-/

public section

open Matrix Set Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

section InnerStability

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    (Sum.elim a b) ⬝ᵥ (Sum.elim c d) = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma abs_dotProduct_le {k : ℕ} (u v : Fin k → ℝ) :
    |u ⬝ᵥ v| ≤ (k : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : Fin k, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
          (abs_nonneg _) (norm_nonneg _)
    _ = (k : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private def matAbsSum {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin s, |A i j|

private lemma matAbsSum_nonneg {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) :
    0 ≤ matAbsSum A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_dotProduct_mulVec_le {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (u : Fin r → ℝ) (v : Fin s → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (r : ℝ) * ((s : ℝ) * matAbsSum A * ‖v‖) * ‖u‖ := by
  refine (abs_dotProduct_le u (A *ᵥ v)).trans ?_
  have hM := matAbsSum_nonneg A
  have hAv : ‖A *ᵥ v‖ ≤ (s : ℝ) * matAbsSum A * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [mulVec]; refine (abs_dotProduct_le (A i) v).trans ?_
    have hAi : ‖A i‖ ≤ matAbsSum A := by
      rw [pi_norm_le_iff_of_nonneg hM]; intro j
      exact (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (A i j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin s, |A i' j'|)
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (A i' j')) (Finset.mem_univ i))
    gcongr
  rw [mul_right_comm]; gcongr

private lemma exists_inner_rightInverse_of_hasILICQ {yBar : Fin m → ℝ}
    (hILICQ : P.HasILICQ yBar) :
    ∃ R : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (∀ u : Fin q → ℝ, P.BI *ᵥ R u = u) ∧
      (∀ u : Fin q → ℝ, ∀ j ∈ activeY yBar, R u j = 0) := by
  have hrk := P.hasILICQ_iff_innerConstraintMat_rank.mp hILICQ
  let M := P.innerConstraintMat yBar
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change M.rank = _
    rw [hrk, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨R0, hR0⟩ := LinearMap.exists_rightInverse_of_surjective M.mulVecLin htop
  let emb : (Fin q → ℝ) →ₗ[ℝ] (Fin q ⊕ ↥(activeY yBar) → ℝ) :=
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun _ _ ↦ by ext (i | j) <;> simp
      map_smul' := fun _ _ ↦ by ext (i | j) <;> simp }
  refine ⟨R0.comp emb, fun u ↦ ?_, fun u j hj ↦ ?_⟩
  · ext i; exact congrFun (LinearMap.congr_fun hR0 (emb u)) (Sum.inl i)
  · have h : (activeYMat yBar *ᵥ R0 (emb u)) ⟨j, hj⟩ = 0 :=
      congrFun (LinearMap.congr_fun hR0 (emb u)) (Sum.inr ⟨j, hj⟩)
    rw [activeYMat_mulVec] at h
    exact h

/-- Exact second-order objective difference `f(x̄ + dx, ȳ + dy) - f(x̄, ȳ)` around an inner
KKT triple `(ȳ, λ_I, s_I)` along any direction `(dx, dy)` satisfying `A_I dx + B_I dy = 0`. -/
theorem obj_add_sub_obj_of_innerKKT {xBar dx : Fin n → ℝ} {yBar dy : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hfeas : P.AI *ᵥ dx + P.BI *ᵥ dy = 0) :
    P.obj (xBar + dx) (yBar + dy) - P.obj xBar yBar =
      (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ dx - sI ⬝ᵥ dy +
      (1 / 2 : ℝ) * ((Sum.elim dx dy) ⬝ᵥ (P.jointQ *ᵥ Sum.elim dx dy)) := by
  let zBar := Sum.elim xBar yBar; let dz := Sum.elim dx dy
  have hsum : Sum.elim (xBar + dx) (yBar + dy) = zBar + dz := by ext (i | j) <;> rfl
  rw [P.obj_eq_joint, P.obj_eq_joint, hsum]
  have hquad : (zBar + dz) ⬝ᵥ (P.jointQ *ᵥ (zBar + dz)) - zBar ⬝ᵥ (P.jointQ *ᵥ zBar) =
      2 * ((P.jointQ *ᵥ zBar) ⬝ᵥ dz) + dz ⬝ᵥ (P.jointQ *ᵥ dz) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      show zBar ⬝ᵥ (P.jointQ *ᵥ dz) = (P.jointQ *ᵥ zBar) ⬝ᵥ dz by
        rw [dotProduct_mulVec, ← mulVec_transpose, P.jointQ_isSymm.eq, dotProduct_comm],
      dotProduct_comm dz (P.jointQ *ᵥ zBar)]; ring
  have hlin : (P.jointQ *ᵥ zBar + P.jointC) ⬝ᵥ dz =
      (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ dx - sI ⬝ᵥ dy := by
    have hcompL : zBar ∘ Sum.inl = xBar := funext fun _ ↦ rfl
    have hcompR : zBar ∘ Sum.inr = yBar := funext fun _ ↦ rfl
    rw [add_dotProduct, P.jointQ_def, P.jointC_def, Matrix.fromBlocks_mulVec, hcompL, hcompR]
    simp only [dz, sum_elim_dotProduct]
    have hstat : P.Q12ᵀ *ᵥ xBar + (-P.Q22) *ᵥ yBar + P.cy = -(P.BIᵀ *ᵥ lamI + sI) := by
      ext j; have hj := congrFun hkkt.2.2.2 j
      simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢; linarith
    have hBI_eq : P.BI *ᵥ dy = -(P.AI *ᵥ dx) := eq_neg_of_add_eq_zero_right hfeas
    have hlam : (-(P.BIᵀ *ᵥ lamI + sI)) ⬝ᵥ dy = (P.AIᵀ *ᵥ lamI) ⬝ᵥ dx - sI ⬝ᵥ dy := by
      rw [neg_dotProduct, add_dotProduct,
        show (P.BIᵀ *ᵥ lamI) ⬝ᵥ dy = -(lamI ⬝ᵥ (P.AI *ᵥ dx)) by
          rw [mulVec_transpose, ← dotProduct_mulVec, hBI_eq, dotProduct_neg],
        show lamI ⬝ᵥ (P.AI *ᵥ dx) = (P.AIᵀ *ᵥ lamI) ⬝ᵥ dx by
          rw [dotProduct_mulVec, ← mulVec_transpose]]; ring
    have hgroup : (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar) ⬝ᵥ dx +
        (P.Q12ᵀ *ᵥ xBar + (-P.Q22) *ᵥ yBar) ⬝ᵥ dy + (P.cx ⬝ᵥ dx + P.cy ⬝ᵥ dy) =
        (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx) ⬝ᵥ dx +
          (P.Q12ᵀ *ᵥ xBar + (-P.Q22) *ᵥ yBar + P.cy) ⬝ᵥ dy := by
      simp only [add_dotProduct]; ring
    rw [hgroup, hstat, hlam]; simp only [add_dotProduct]; ring
  calc (1 / 2 : ℝ) * ((zBar + dz) ⬝ᵥ (P.jointQ *ᵥ (zBar + dz))) + P.jointC ⬝ᵥ (zBar + dz) -
      ((1 / 2 : ℝ) * (zBar ⬝ᵥ (P.jointQ *ᵥ zBar)) + P.jointC ⬝ᵥ zBar)
    _ = (1 / 2 : ℝ) * ((zBar + dz) ⬝ᵥ (P.jointQ *ᵥ (zBar + dz)) -
          zBar ⬝ᵥ (P.jointQ *ᵥ zBar)) + P.jointC ⬝ᵥ dz := by rw [dotProduct_add]; ring
    _ = (P.jointQ *ᵥ zBar + P.jointC) ⬝ᵥ dz + (1 / 2 : ℝ) * (dz ⬝ᵥ (P.jointQ *ᵥ dz)) := by
          rw [hquad, add_dotProduct]; ring
    _ = (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ dx - sI ⬝ᵥ dy +
          (1 / 2 : ℝ) * (dz ⬝ᵥ (P.jointQ *ᵥ dz)) := by rw [hlin]

/-- Unit-sphere recession contradiction under `InnerKKT` + `(ISOSC')`. -/
private lemma false_of_unbounded_inner_perturbation {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISOSC' : P.HasISOSCPrime xBar yBar) {dxSeq : ℕ → Fin n → ℝ} {dySeq : ℕ → Fin m → ℝ}
    {remSeq : ℕ → ℝ} (hfeas : ∀ k, P.AI *ᵥ dxSeq k + P.BI *ᵥ dySeq k = 0)
    (hnn : ∀ k j, 0 ≤ yBar j + dySeq k j)
    (hpos : ∀ k, remSeq k <
      (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ dxSeq k -
      sI ⬝ᵥ dySeq k + (1 / 2 : ℝ) * ((Sum.elim (dxSeq k) (dySeq k)) ⬝ᵥ
        (P.jointQ *ᵥ Sum.elim (dxSeq k) (dySeq k))))
    (hrem_lb : ∃ C_rem : ℝ, ∀ k, -C_rem ≤ remSeq k) (hdy_ne : ∀ k, dySeq k ≠ 0)
    (hinv_tend : Tendsto (fun k ↦ ‖dySeq k‖⁻¹) atTop (𝓝 0))
    (hdx_tend : Tendsto dxSeq atTop (𝓝 0))
    (hdx_over_dy : Tendsto (fun k ↦ ‖dySeq k‖⁻¹ • dxSeq k) atTop (𝓝 0)) :
    False := by
  obtain ⟨C_rem, hrem_bd⟩ := hrem_lb
  let g0 := P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI
  let uSeq : ℕ → Fin m → ℝ := fun k ↦ ‖dySeq k‖⁻¹ • dySeq k
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).tendsto_subseq (x := uSeq) fun k ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hdy_ne k))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
  have hnorm_pos : ∀ k, 0 < ‖dySeq (φ k)‖ := fun k ↦ norm_pos_iff.mpr (hdy_ne (φ k))
  have hinv_φ : Tendsto (fun k ↦ ‖dySeq (φ k)‖⁻¹) atTop (𝓝 0) :=
    hinv_tend.comp hφ_mono.tendsto_atTop
  have hdx_φ : Tendsto (fun k ↦ ‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) atTop (𝓝 0) :=
    hdx_over_dy.comp hφ_mono.tendsto_atTop
  have hdx0_φ : Tendsto (fun k ↦ dxSeq (φ k)) atTop (𝓝 0) :=
    hdx_tend.comp hφ_mono.tendsto_atTop
  have hBI_u : P.BI *ᵥ u = 0 := by
    have hc : Tendsto (fun k ↦ P.BI *ᵥ uSeq (φ k)) atTop (𝓝 (P.BI *ᵥ u)) :=
      (P.BI.mulVecLin.toContinuousLinearMap.continuous.tendsto u).comp hu_tend
    have heq : (fun k ↦ P.BI *ᵥ uSeq (φ k)) =
        fun k ↦ -(P.AI *ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k))) := by
      ext k i; have h1 := congrFun (hfeas (φ k)) i
      simp only [uSeq, Matrix.mulVec_smul, Pi.smul_apply, Pi.neg_apply, Pi.add_apply,
        Pi.zero_apply, smul_eq_mul] at h1 ⊢
      rw [show (P.BI *ᵥ dySeq (φ k)) i = -(P.AI *ᵥ dxSeq (φ k)) i by linarith]; ring
    rw [heq] at hc
    have hlim0 : Tendsto (fun k ↦ -(P.AI *ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)))) atTop (𝓝 0) := by
      have hcont : Continuous fun v : Fin n → ℝ ↦ -(P.AI *ᵥ v) :=
        P.AI.mulVecLin.toContinuousLinearMap.continuous.neg
      simpa only [Function.comp_def, Matrix.mulVec_zero, neg_zero] using
        (hcont.tendsto 0).comp hdx_φ
    exact tendsto_nhds_unique hc hlim0
  have hs_dy_nn : ∀ k, 0 ≤ sI ⬝ᵥ dySeq k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by
    by_cases hj : j ∈ activeY yBar
    · rw [show dySeq k j = yBar j + dySeq k j by simp [mem_activeY_iff.mp hj]]
      exact mul_nonneg (hkkt.2.1 j) (hnn k j)
    · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
      rw [hs0, zero_mul]
  have hq_cont : Continuous fun v : Fin m → ℝ ↦ v ⬝ᵥ (P.Q22 *ᵥ v) :=
    continuous_id.dotProduct P.Q22.mulVecLin.toContinuousLinearMap.continuous
  have hc11 : Continuous fun v : Fin n → ℝ ↦ v ⬝ᵥ (P.Q11 *ᵥ v) :=
    continuous_id.dotProduct P.Q11.mulVecLin.toContinuousLinearMap.continuous
  have hc12 : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 ⬝ᵥ (P.Q12 *ᵥ p.2) :=
    continuous_fst.dotProduct (P.Q12.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
  have hQ22_u : u ⬝ᵥ (P.Q22 *ᵥ u) = 0 := by
    refine le_antisymm ?_ (by simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg u)
    have hlim_rhs : Tendsto (fun k ↦
        2 * (‖dySeq (φ k)‖⁻¹ ^ 2 * C_rem +
          ‖dySeq (φ k)‖⁻¹ * (g0 ⬝ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k))) +
          (1 / 2 : ℝ) * ((‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) ⬝ᵥ
            (P.Q11 *ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)))) +
          (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) ⬝ᵥ (P.Q12 *ᵥ uSeq (φ k)))) atTop (𝓝 0) := by
      have ht0 := (hinv_φ.pow 2).mul (tendsto_const_nhds (x := C_rem))
      have ht1 := hinv_φ.mul
        (((continuous_const (y := g0).dotProduct continuous_id).tendsto 0).comp hdx_φ)
      have ht2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hc11.tendsto 0).comp hdx_φ)
      have ht3 := (hc12.tendsto (0, u)).comp (hdx_φ.prodMk_nhds hu_tend)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (((ht0.add ht1).add ht2).add ht3)
    refine le_of_tendsto_of_tendsto ((hq_cont.tendsto u).comp hu_tend) hlim_rhs
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    have hk := hpos (φ k); rw [P.jointQ_elim_expand] at hk
    have hinv2 := sq_nonneg ‖dySeq (φ k)‖⁻¹
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hk) hinv2
    have h1 : -C_rem * ‖dySeq (φ k)‖⁻¹ ^ 2 ≤ ‖dySeq (φ k)‖⁻¹ ^ 2 * remSeq (φ k) := by
      nlinarith [hrem_bd (φ k)]
    have h2 : 0 ≤ ‖dySeq (φ k)‖⁻¹ ^ 2 * (sI ⬝ᵥ dySeq (φ k)) := mul_nonneg hinv2 (hs_dy_nn (φ k))
    have hq22 : uSeq (φ k) ⬝ᵥ (P.Q22 *ᵥ uSeq (φ k)) =
        ‖dySeq (φ k)‖⁻¹ ^ 2 * (dySeq (φ k) ⬝ᵥ (P.Q22 *ᵥ dySeq (φ k))) := by
      simp [uSeq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hg1 : ‖dySeq (φ k)‖⁻¹ * (g0 ⬝ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k))) =
        ‖dySeq (φ k)‖⁻¹ ^ 2 * (g0 ⬝ᵥ dxSeq (φ k)) := by simp [dotProduct_smul, smul_eq_mul]; ring
    have hq11 : (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) ⬝ᵥ
        (P.Q11 *ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k))) =
        ‖dySeq (φ k)‖⁻¹ ^ 2 * (dxSeq (φ k) ⬝ᵥ (P.Q11 *ᵥ dxSeq (φ k))) := by
      simp [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hq12 : (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) ⬝ᵥ (P.Q12 *ᵥ uSeq (φ k)) =
        ‖dySeq (φ k)‖⁻¹ ^ 2 * (dxSeq (φ k) ⬝ᵥ (P.Q12 *ᵥ dySeq (φ k))) := by
      simp [uSeq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hq22, hg1, hq11, hq12]; nlinarith
  have hu_nn : ∀ j ∈ activeY yBar, 0 ≤ u j := fun j hj ↦
    ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hu_tend)
      (Eventually.of_forall fun k ↦ by
        have hyj := hnn (φ k) j; rw [mem_activeY_iff.mp hj, zero_add] at hyj
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hyj)
  have hs_u : sI ⬝ᵥ u = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact mul_nonneg (hkkt.2.1 j) (hu_nn j hj)
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul])
    have hlim_rhs : Tendsto (fun k ↦
        ‖dySeq (φ k)‖⁻¹ * C_rem +
        g0 ⬝ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) +
        (1 / 2 : ℝ) * ((‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) ⬝ᵥ (P.Q11 *ᵥ dxSeq (φ k))) +
        dxSeq (φ k) ⬝ᵥ (P.Q12 *ᵥ uSeq (φ k))) atTop (𝓝 0) := by
      have ht0 := hinv_φ.mul (tendsto_const_nhds (x := C_rem))
      have ht1 := ((continuous_const (y := g0).dotProduct continuous_id).tendsto 0).comp hdx_φ
      have hc_bil11 : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (P.Q11 *ᵥ p.2) :=
        continuous_fst.dotProduct
          (P.Q11.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
      have ht2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((hc_bil11.tendsto (0, 0)).comp (hdx_φ.prodMk_nhds hdx0_φ))
      have ht3 := (hc12.tendsto (0, u)).comp (hdx0_φ.prodMk_nhds hu_tend)
      simpa using ((ht0.add ht1).add ht2).add ht3
    refine le_of_tendsto_of_tendsto
      (((continuous_const (y := sI).dotProduct continuous_id).tendsto u).comp hu_tend) hlim_rhs
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    have hk := hpos (φ k); rw [P.jointQ_elim_expand] at hk
    have hinv_nn := inv_nonneg.mpr (norm_nonneg (dySeq (φ k)))
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hk) hinv_nn
    have h1 : -C_rem * ‖dySeq (φ k)‖⁻¹ ≤ ‖dySeq (φ k)‖⁻¹ * remSeq (φ k) := by
      nlinarith [hrem_bd (φ k)]
    have hq22_nn : 0 ≤ ‖dySeq (φ k)‖ * (uSeq (φ k) ⬝ᵥ (P.Q22 *ᵥ uSeq (φ k))) :=
      mul_nonneg (norm_nonneg _) (by simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg _)
    have hq22 : ‖dySeq (φ k)‖⁻¹ * (dySeq (φ k) ⬝ᵥ (P.Q22 *ᵥ dySeq (φ k))) =
        ‖dySeq (φ k)‖ * (uSeq (φ k) ⬝ᵥ (P.Q22 *ᵥ uSeq (φ k))) := by
      simp only [uSeq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      field_simp [(hnorm_pos k).ne']
    have hsu : sI ⬝ᵥ uSeq (φ k) = ‖dySeq (φ k)‖⁻¹ * (sI ⬝ᵥ dySeq (φ k)) := by
      simp [uSeq, dotProduct_smul, smul_eq_mul]
    have hg1 : g0 ⬝ᵥ (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) =
        ‖dySeq (φ k)‖⁻¹ * (g0 ⬝ᵥ dxSeq (φ k)) := by simp [dotProduct_smul, smul_eq_mul]
    have hq11 : (‖dySeq (φ k)‖⁻¹ • dxSeq (φ k)) ⬝ᵥ (P.Q11 *ᵥ dxSeq (φ k)) =
        ‖dySeq (φ k)‖⁻¹ * (dxSeq (φ k) ⬝ᵥ (P.Q11 *ᵥ dxSeq (φ k))) := by
      simp [smul_dotProduct, smul_eq_mul]
    have hq12 : dxSeq (φ k) ⬝ᵥ (P.Q12 *ᵥ uSeq (φ k)) =
        ‖dySeq (φ k)‖⁻¹ * (dxSeq (φ k) ⬝ᵥ (P.Q12 *ᵥ dySeq (φ k))) := by
      simp [uSeq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hsu, hg1, hq11, hq12]; linarith
  exact P.false_of_isZero_innerGrad_dir hkkt hISOSC' hu_ne hBI_u hu_nn hs_u hQ22_u

/-- Existence of a linear right inverse `R` of `[B_I; 1_{ȳ}]` yielding inner feasibility
`ȳ + R(-A_I (x - x̄)) ∈ Y(x)` on a neighborhood of `x̄` under `(ILICQ)`. -/
theorem exists_inner_feasible_perturbation_of_hasILICQ {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) :
    ∃ R : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (∀ u, P.BI *ᵥ R u = u) ∧ (∀ u, ∀ j ∈ activeY yBar, R u j = 0) ∧
      ∀ᶠ x in 𝓝 xBar, yBar + R (-(P.AI *ᵥ (x - xBar))) ∈ P.innerSet x := by
  obtain ⟨R, hBI, hact⟩ := P.exists_inner_rightInverse_of_hasILICQ hILICQ
  refine ⟨R, hBI, hact, ?_⟩
  have hfin : ∀ j : Fin m,
      ∀ᶠ x in 𝓝 xBar, 0 ≤ (yBar + R (-(P.AI *ᵥ (x - xBar)))) j := fun j ↦ by
    by_cases hj : j ∈ activeY yBar
    · exact Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply]
        rw [mem_activeY_iff.mp hj, zero_add, hact _ j hj]
    · have hypos : 0 < yBar j := lt_of_le_of_ne (hkkt.1.2 j) (Ne.symm (by simpa using hj))
      have hcont : Continuous fun x : Fin n → ℝ ↦ (yBar + R (-(P.AI *ᵥ (x - xBar)))) j :=
        (continuous_apply j).comp (continuous_const.add
          (R.toContinuousLinearMap.continuous.comp
            (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp
              (continuous_id.sub continuous_const)).neg))
      have h0 : (yBar + R (-(P.AI *ᵥ (xBar - xBar)))) j = yBar j := by simp
      filter_upwards [(hcont.tendsto xBar).eventually (Ioi_mem_nhds (h0 ▸ hypos))] with x hx
      exact le_of_lt hx
  filter_upwards [eventually_all.mpr hfin] with x hx
  refine ⟨?_, hx⟩
  rw [Matrix.mulVec_add, hBI, ← add_assoc, add_neg_eq_iff_eq_add]
  have h1 : P.AI *ᵥ x + P.BI *ᵥ yBar = P.AI *ᵥ xBar + P.BI *ᵥ yBar + P.AI *ᵥ (x - xBar) := by
    rw [Matrix.mulVec_sub]; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [h1, hkkt.1.1]

private lemma unbounded_inner_of_no_opt {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    (x : Fin n → ℝ) (hne : (P.innerSet x).Nonempty)
    (hno : ¬ ∃ yOpt ∈ P.innerOptSet x, P.optimalValue x = P.obj x yOpt)
    (C R : ℝ) : ∃ y ∈ P.innerSet x, R < ‖y - yBar‖ ∧ C < P.obj x y - P.obj xBar yBar := by
  classical
  let κ := (Fin q ⊕ Fin q) ⊕ Fin m
  let A : Matrix κ (Fin m) ℝ := Matrix.of fun r j ↦ match r with
    | Sum.inl (Sum.inl i) => P.BI i j
    | Sum.inl (Sum.inr i) => -P.BI i j
    | Sum.inr j₀ => if j = j₀ then -1 else 0
  let b : κ → ℝ := fun r ↦ match r with
    | Sum.inl (Sum.inl i) => (P.bI - P.AI *ᵥ x) i
    | Sum.inl (Sum.inr i) => -(P.bI - P.AI *ᵥ x) i
    | Sum.inr _ => 0
  have hpoly : A.halfspacePolyhedron b = P.innerSet x := by
    ext y; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, mem_innerSet_iff]
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h1, h2⟩ r ↦ ?_⟩
    · have ha := h (Sum.inl (Sum.inl i)); have hb := h (Sum.inl (Sum.inr i))
      simp only [A, b, mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
        Pi.add_apply, Pi.sub_apply] at ha hb ⊢
      linarith
    · have ha := h (Sum.inr j)
      simp [A, b, mulVec, dotProduct] at ha; linarith
    · rcases r with (i | i) | j
      · have hi := congrFun h1 i
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.sub_apply] at hi ⊢
        linarith
      · have hi := congrFun h1 i
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.sub_apply, neg_mul,
          Finset.sum_neg_distrib] at hi ⊢
        linarith
      · simp [A, b, mulVec, dotProduct]; linarith [h2 j]
  let c : Fin m → ℝ := -(P.Q12ᵀ *ᵥ x + P.cy)
  have hobj_eq : ∀ y : Fin m → ℝ, -P.obj x y =
      -((1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + P.cx ⬝ᵥ x) +
        ((1 / 2 : ℝ) * (y ⬝ᵥ (P.Q22 *ᵥ y)) + c ⬝ᵥ y) := fun y ↦ by
    have h12 : (P.Q12ᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (P.Q12 *ᵥ y) := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    rw [P.obj_def]; simp only [c, neg_dotProduct, add_dotProduct, h12]; ring
  have hnot_bdd : ¬ BddBelow ((fun y ↦ y ⬝ᵥ (((1 / 2 : ℝ) • P.Q22) *ᵥ y) + c ⬝ᵥ y) ''
      A.halfspacePolyhedron b) := by
    intro hbdd
    obtain ⟨yOpt, hyOpt_mem, hyOpt_min⟩ :=
      Optimization.exists_isMinOn_quad_add_linear_of_bddBelow
        ((1 / 2 : ℝ) • P.Q22) c A b (hpoly ▸ hne) hbdd
    rw [hpoly] at hyOpt_mem hyOpt_min
    have hyOpt_opt : yOpt ∈ P.innerOptSet x := ⟨hyOpt_mem, fun y' hy' ↦ by
      have h1 : yOpt ⬝ᵥ (((1 / 2 : ℝ) • P.Q22) *ᵥ yOpt) + c ⬝ᵥ yOpt ≤
          y' ⬝ᵥ (((1 / 2 : ℝ) • P.Q22) *ᵥ y') + c ⬝ᵥ y' := hyOpt_min hy'
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      linarith [hobj_eq y', hobj_eq yOpt]⟩
    exact hno ⟨yOpt, hyOpt_opt, P.optimalValue_eq_of_mem_innerOptSet hyOpt_opt⟩
  rw [bddBelow_def] at hnot_bdd; push Not at hnot_bdd
  obtain ⟨M, hM⟩ := (isCompact_closedBall yBar R).bddAbove_image
    (P.continuous_obj_right x).continuousOn
  let T : ℝ := max C (M - P.obj xBar yBar)
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hnot_bdd (-T -
    (|P.obj xBar yBar| + |(1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + P.cx ⬝ᵥ x| + 1))
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hlt
  have hgt_obj : T < P.obj x y - P.obj xBar yBar := by
    have heq := hobj_eq y
    have h1 := le_abs_self (P.obj xBar yBar)
    have h2 := neg_abs_le ((1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + P.cx ⬝ᵥ x)
    linarith [hlt, heq, h1, h2]
  have hR_gt : R < ‖y - yBar‖ := by
    by_contra hle; push Not at hle
    have hmem : y ∈ Metric.closedBall yBar R := by simpa [Metric.mem_closedBall, dist_eq_norm]
    have hleM := hM ⟨y, hmem, rfl⟩
    linarith [le_max_right C (M - P.obj xBar yBar)]
  exact ⟨y, hpoly ▸ hy, hR_gt, lt_of_le_of_lt (le_max_left _ _) hgt_obj⟩

/-- Near `x̄`, whenever `Y(x)` is nonempty, `InnerKKT` and `(ISOSC')` at `(x̄, ȳ)` guarantee
attainment of the inner supremum `S(x)` and `φ(x) = f(x, yOpt)`. -/
theorem exists_mem_innerOptSet_of_nonempty {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISOSC' : P.HasISOSCPrime xBar yBar) :
    ∀ᶠ x in 𝓝 xBar, (P.innerSet x).Nonempty →
      ∃ yOpt ∈ P.innerOptSet x, P.optimalValue x = P.obj x yOpt := by
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝 xBar, (P.innerSet x).Nonempty ∧
      ¬ ∃ yOpt ∈ P.innerOptSet x, P.optimalValue x = P.obj x yOpt := by
    simpa [not_eventually] using hnot
  have hseq : ∀ k : ℕ, ∃ x : Fin n → ℝ, ‖x - xBar‖ < 1 / ((k : ℝ) + 1) ∧
      (P.innerSet x).Nonempty ∧ ¬ ∃ yOpt ∈ P.innerOptSet x, P.optimalValue x = P.obj x yOpt := by
    intro k
    have hball : {x : Fin n → ℝ | ‖x - xBar‖ < 1 / ((k : ℝ) + 1)} ∈ 𝓝 xBar :=
      Metric.ball_mem_nhds xBar (one_div_pos.mpr (Nat.cast_add_one_pos k))
    obtain ⟨x, ⟨hne, hno⟩, hxb⟩ := (hfreq.and_eventually hball).exists
    exact ⟨x, by simpa [Metric.mem_ball, dist_eq_norm] using hxb, hne, hno⟩
  choose xSeq hx_lt hne_seq hno_seq using hseq
  have hy_ex : ∀ k : ℕ, ∃ y ∈ P.innerSet (xSeq k),
      (k : ℝ) + 1 < ‖y - yBar‖ ∧ (k : ℝ) + 1 < P.obj (xSeq k) y - P.obj xBar yBar := fun k ↦
    P.unbounded_inner_of_no_opt (xSeq k) (hne_seq k) (hno_seq k) ((k : ℝ) + 1) ((k : ℝ) + 1)
  choose ySeq hy_mem hy_norm hy_obj using hy_ex
  have hy_ne : ∀ k : ℕ, ySeq k - yBar ≠ 0 := fun k h0 ↦ by
    have h1 := hy_norm k; rw [h0, norm_zero] at h1
    linarith [Nat.cast_add_one_pos (α := ℝ) k]
  have hinv_tend : Tendsto (fun k ↦ ‖ySeq k - yBar‖⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), one_div]
    exact inv_anti₀ (Nat.cast_add_one_pos k) (hy_norm k).le
  have hdx_tend : Tendsto (fun k ↦ xSeq k - xBar) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hx_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hrat_tend : Tendsto (fun k ↦ ‖ySeq k - yBar‖⁻¹ • (xSeq k - xBar)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hinv_tend
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hx1 : ‖xSeq k - xBar‖ ≤ 1 := (hx_lt k).le.trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    nlinarith [inv_nonneg.mpr (norm_nonneg (ySeq k - yBar))]
  exact P.false_of_unbounded_inner_perturbation hkkt hISOSC'
    (dxSeq := fun k ↦ xSeq k - xBar) (dySeq := fun k ↦ ySeq k - yBar)
    (remSeq := fun k ↦ (k : ℝ) + 1)
    (fun k ↦ by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext i
      have h1 := congrFun (hy_mem k).1 i; have h2 := congrFun hkkt.1.1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith)
    (fun k j ↦ by simpa using (hy_mem k).2 j)
    (fun k ↦ by
      rw [← P.obj_add_sub_obj_of_innerKKT hkkt (by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext i
        have h1 := congrFun (hy_mem k).1 i; have h2 := congrFun hkkt.1.1 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith),
        add_sub_cancel, add_sub_cancel]; exact hy_obj k)
    ⟨0, fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]⟩ hy_ne hinv_tend hdx_tend hrat_tend

/-- Local linear lower bound `-C₀ ‖x - x̄‖ ≤ φ(x) - φ(x̄)` near `x̄` under `InnerKKT`,
`(ILICQ)`, and `(ISOSC')`. -/
theorem eventually_inner_optimalValue_lower_bound {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ x in 𝓝 xBar,
      -C0 * ‖x - xBar‖ ≤ P.optimalValue x - P.optimalValue xBar := by
  obtain ⟨R_inv, hR_BI, hR_act, hfeas_ev⟩ :=
    P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
  let g0 := P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI
  let Lmap : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    -(R_inv.toContinuousLinearMap.comp P.AI.mulVecLin.toContinuousLinearMap)
  let C1 : ℝ := ‖Lmap‖ + 1
  let C0 : ℝ := (n : ℝ) * ‖g0‖ + (1 / 2 : ℝ) *
    ((n : ℝ) * ((n : ℝ) * matAbsSum P.Q11) +
      2 * ((n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * C1)) +
      (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * C1 ^ 2)) + 1
  have hQ11_nn := matAbsSum_nonneg P.Q11
  have hQ12_nn := matAbsSum_nonneg P.Q12
  have hQ22_nn := matAbsSum_nonneg P.Q22
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  refine ⟨C0, hC0_pos, ?_⟩
  filter_upwards [hfeas_ev, P.exists_mem_innerOptSet_of_nonempty hkkt hISOSC',
    Metric.ball_mem_nhds xBar zero_lt_one] with x hx_feas hex hx1
  rw [Metric.mem_ball, dist_eq_norm] at hx1
  obtain ⟨yOpt, hyOpt, hval⟩ := hex ⟨_, hx_feas⟩
  let dy0 : Fin m → ℝ := R_inv (-(P.AI *ᵥ (x - xBar)))
  have hdy0_bd : ‖dy0‖ ≤ C1 * ‖x - xBar‖ := by
    have heq : dy0 = Lmap (x - xBar) := by simp [dy0, Lmap]
    rw [heq]
    exact (Lmap.le_opNorm _).trans (by dsimp only [C1]; nlinarith [norm_nonneg (x - xBar)])
  have hle_opt : P.obj x (yBar + dy0) ≤ P.optimalValue x := by rw [hval]; exact hyOpt.2 _ hx_feas
  have hfeas_eq : P.AI *ᵥ (x - xBar) + P.BI *ᵥ dy0 = 0 := by
    dsimp only [dy0]; rw [hR_BI, add_neg_cancel]
  have hs_dy0 : sI ⬝ᵥ dy0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j ∈ activeY yBar
    · dsimp only [dy0]; rw [hR_act _ j hj, mul_zero]
    · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
      rw [hs0, zero_mul]
  have hobj_exp := P.obj_add_sub_obj_of_innerKKT hkkt hfeas_eq
  rw [add_sub_cancel, hs_dy0, sub_zero, P.jointQ_elim_expand] at hobj_exp
  have h_g0 := abs_le.mp (abs_dotProduct_le g0 (x - xBar))
  have h_q11 := abs_le.mp (abs_dotProduct_mulVec_le P.Q11 (x - xBar) (x - xBar))
  have h_q12 := abs_le.mp (abs_dotProduct_mulVec_le P.Q12 (x - xBar) dy0)
  have h_q22 := abs_le.mp (abs_dotProduct_mulVec_le P.Q22 dy0 dy0)
  have hdx_sq : ‖x - xBar‖ ^ 2 ≤ ‖x - xBar‖ := by nlinarith [norm_nonneg (x - xBar)]
  have hq11_bd : -((n : ℝ) * ((n : ℝ) * matAbsSum P.Q11) * ‖x - xBar‖) ≤
      (x - xBar) ⬝ᵥ (P.Q11 *ᵥ (x - xBar)) := by
    have h1 : (n : ℝ) * ((n : ℝ) * matAbsSum P.Q11 * ‖x - xBar‖) * ‖x - xBar‖ =
        (n : ℝ) * ((n : ℝ) * matAbsSum P.Q11) * ‖x - xBar‖ ^ 2 := by ring
    have h2 : (n : ℝ) * ((n : ℝ) * matAbsSum P.Q11) * ‖x - xBar‖ ^ 2 ≤
        (n : ℝ) * ((n : ℝ) * matAbsSum P.Q11) * ‖x - xBar‖ :=
      mul_le_mul_of_nonneg_left hdx_sq (by positivity)
    linarith [h_q11.1]
  have hq12_bd : -((n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * C1) * ‖x - xBar‖) ≤
      (x - xBar) ⬝ᵥ (P.Q12 *ᵥ dy0) := by
    have h1 : (n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * ‖dy0‖) * ‖x - xBar‖ ≤
        (n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * (C1 * ‖x - xBar‖)) * ‖x - xBar‖ := by gcongr
    have h2 : (n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * (C1 * ‖x - xBar‖)) * ‖x - xBar‖ =
        (n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * C1) * ‖x - xBar‖ ^ 2 := by ring
    have h3 : (n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * C1) * ‖x - xBar‖ ^ 2 ≤
        (n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * C1) * ‖x - xBar‖ :=
      mul_le_mul_of_nonneg_left hdx_sq (by positivity)
    linarith [h_q12.1]
  have hq22_bd : dy0 ⬝ᵥ (P.Q22 *ᵥ dy0) ≤
      (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * C1 ^ 2) * ‖x - xBar‖ := by
    have h1 : (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * ‖dy0‖) * ‖dy0‖ ≤
        (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * (C1 * ‖x - xBar‖)) * (C1 * ‖x - xBar‖) := by
      gcongr
    have h2 : (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * (C1 * ‖x - xBar‖)) * (C1 * ‖x - xBar‖) =
        (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * C1 ^ 2) * ‖x - xBar‖ ^ 2 := by ring
    have h3 : (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * C1 ^ 2) * ‖x - xBar‖ ^ 2 ≤
        (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * C1 ^ 2) * ‖x - xBar‖ :=
      mul_le_mul_of_nonneg_left hdx_sq (by positivity)
    linarith [h_q22.2]
  have hval_bar : P.optimalValue xBar = P.obj xBar yBar :=
    P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)
  have hg0_eq : g0 = P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI := rfl
  rw [← hg0_eq] at hobj_exp
  have hnegC0 : -C0 * ‖x - xBar‖ = -(((n : ℝ) * ‖g0‖ * ‖x - xBar‖) + (1 / 2 : ℝ) *
      ((n : ℝ) * ((n : ℝ) * matAbsSum P.Q11) * ‖x - xBar‖ +
        2 * ((n : ℝ) * ((m : ℝ) * matAbsSum P.Q12 * C1) * ‖x - xBar‖) +
        (m : ℝ) * ((m : ℝ) * matAbsSum P.Q22 * C1 ^ 2) * ‖x - xBar‖) + ‖x - xBar‖) := by
    dsimp only [C0]; ring
  linarith [norm_nonneg (x - xBar), h_g0.1]

/-- Local Lipschitz upper-semicontinuity of the inner solution map `S(x)`: under `InnerKKT`,
`(ILICQ)`, and `(ISOSC')`, there exists `M > 0` such that `‖y - ȳ‖ ≤ M ‖x - x̄‖` for all
`y ∈ S(x)` near `x̄`. -/
theorem innerOptSet_lipschitz_bound {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 xBar, ∀ y ∈ P.innerOptSet x, ‖y - yBar‖ ≤ M * ‖x - xBar‖ := by
  classical
  let MatT := Matrix.fromCols P.BIᵀ (activeYMat yBar)ᵀ
  have hinj : Function.Injective MatT.mulVec := P.hasILICQ_iff_mulVec_injective.mp hILICQ
  have hker : LinearMap.ker MatT.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective MatT.mulVecLin hker
  have hL_recover : ∀ (dlam : Fin q → ℝ) (ds : Fin m → ℝ),
      (∀ j ∉ activeY yBar, ds j = 0) →
      dlam = (L (P.BIᵀ *ᵥ dlam + ds)) ∘ Sum.inl := fun dlam ds hds ↦ by
    let w : Fin q ⊕ ↥(activeY yBar) → ℝ := Sum.elim dlam fun j ↦ ds j.1
    have hMw : MatT *ᵥ w = P.BIᵀ *ᵥ dlam + ds := by
      dsimp only [MatT, w]
      rw [Matrix.fromCols_mulVec_sumElim]
      congr 1
      ext j
      rw [activeYMat_transpose_mulVec]
      split_ifs with hj
      · rfl
      · exact (hds j hj).symm
    have hLw := LinearMap.congr_fun hL w
    change L (MatT *ᵥ w) = w at hLw
    rw [hMw] at hLw
    ext i; exact congrFun hLw.symm (Sum.inl i)
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ x : Fin n → ℝ, ∃ y ∈ P.innerOptSet x,
      ‖x - xBar‖ < 1 / ((k : ℝ) + 1) ∧ ((k : ℝ) + 1) * ‖x - xBar‖ < ‖y - yBar‖ := by
    intro k
    have hball : {x : Fin n → ℝ | ‖x - xBar‖ < 1 / ((k : ℝ) + 1)} ∈ 𝓝 xBar :=
      Metric.ball_mem_nhds xBar (one_div_pos.mpr (Nat.cast_add_one_pos k))
    obtain ⟨x, ⟨y, hy, hgt⟩, hxb⟩ := ((hnot ((k : ℝ) + 1) (Nat.cast_add_one_pos k)).and_eventually
      hball).exists
    exact ⟨x, y, hy, by simpa [Metric.mem_ball, dist_eq_norm] using hxb, hgt⟩
  choose xSeq ySeq hySeq_opt hxSeq_lt hySeq_gt using hseq
  have hy_ne : ∀ k, ySeq k - yBar ≠ 0 := fun k h0 ↦ by
    have h1 := hySeq_gt k; rw [h0, norm_zero] at h1
    linarith [mul_nonneg (Nat.cast_add_one_pos k).le (norm_nonneg (xSeq k - xBar))]
  have hx_tend : Tendsto (fun k ↦ xSeq k - xBar) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hxSeq_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R_inv, hR_BI, hR_act, _⟩ :=
    P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
  obtain ⟨C0, _, hobj_lb⟩ := P.eventually_inner_optimalValue_lower_bound hkkt hILICQ hISOSC'
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hx_tend).eventually
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
  obtain ⟨N1, hN1⟩ :=
    eventually_atTop.mp ((tendsto_sub_nhds_zero_iff.mp hx_tend).eventually hobj_lb)
  have hy_bdd : ∃ R : ℝ, ∀ k, ‖ySeq k - yBar‖ ≤ R := by
    by_contra hunb; push Not at hunb
    let bd : ℕ → ℕ → ℝ := fun k prev ↦ max ((k + 1 : ℕ) + 1 : ℝ)
      (((Finset.range (prev + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ prev)⟩
        fun i ↦ ‖ySeq i - yBar‖) + 1)
    let step : ℕ → ℕ := Nat.rec (Classical.choose (hunb 1)) fun k prev ↦
      Classical.choose (hunb (bd k prev))
    have hstep_gt : ∀ k : ℕ, (k : ℝ) + 1 < ‖ySeq (step k) - yBar‖ := fun k ↦ by
      cases k with
      | zero => simpa [step] using Classical.choose_spec (hunb 1)
      | succ k =>
          exact lt_of_le_of_lt (le_max_left _ _) (Classical.choose_spec (hunb (bd k (step k))))
    have hstep_mono : StrictMono step := strictMono_nat_of_lt_succ fun k ↦ by
      by_contra hle; push Not at hle
      have h1 := Classical.choose_spec (hunb (bd k (step k)))
      have h2 := Finset.le_sup' (fun i ↦ ‖ySeq i - yBar‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      linarith [le_max_right ((k + 1 : ℕ) + 1 : ℝ)
        (((Finset.range (step k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ (step k))⟩
          fun i ↦ ‖ySeq i - yBar‖) + 1)]
    let K := max N0 N1
    have hinv_s : Tendsto (fun k ↦ ‖ySeq (step (k + K)) - yBar‖⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨Nat.ceil (1 / ε), fun k hk ↦ ?_⟩
      have hk1 : 1 / ε < ‖ySeq (step (k + K)) - yBar‖ := by
        have h1 : 1 / ε ≤ (k : ℝ) := Nat.ceil_le.mp hk
        have h2 : (k : ℝ) ≤ ((k + K : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right k K)
        linarith [hstep_gt (k + K)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_lt_comm₀ (norm_pos_iff.mpr (hy_ne _)) hε, ← one_div]; exact hk1
    have hdx_s : Tendsto (fun k ↦ xSeq (step (k + K)) - xBar) atTop (𝓝 0) :=
      hx_tend.comp (hstep_mono.tendsto_atTop.comp (tendsto_add_atTop_nat K))
    have hrat_s : Tendsto (fun k ↦ ‖ySeq (step (k + K)) - yBar‖⁻¹ •
        (xSeq (step (k + K)) - xBar)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hinv_s
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hk_ge : K ≤ step (k + K) := le_trans (Nat.le_add_left K k) (hstep_mono.id_le _)
      have hx1 : ‖xSeq (step (k + K)) - xBar‖ ≤ 1 := by
        have := hN0 (step (k + K)) (le_trans (le_max_left _ _) hk_ge)
        simpa [Metric.mem_ball, dist_eq_norm] using this.le
      nlinarith [inv_nonneg.mpr (norm_nonneg (ySeq (step (k + K)) - yBar))]
    exact P.false_of_unbounded_inner_perturbation hkkt hISOSC'
      (dxSeq := fun k ↦ xSeq (step (k + K)) - xBar)
      (dySeq := fun k ↦ ySeq (step (k + K)) - yBar)
      (remSeq := fun _ ↦ -(C0 + 1))
      (fun k ↦ by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext i
        have h1 := congrFun (hySeq_opt (step (k + K))).1.1 i
        have h2 := congrFun hkkt.1.1 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith)
      (fun k j ↦ by simpa using (hySeq_opt (step (k + K))).1.2 j)
      (fun k ↦ by
        have hk_ge : K ≤ step (k + K) := le_trans (Nat.le_add_left K k) (hstep_mono.id_le _)
        have hx1 : ‖xSeq (step (k + K)) - xBar‖ ≤ 1 := by
          have := hN0 (step (k + K)) (le_trans (le_max_left _ _) hk_ge)
          simpa [Metric.mem_ball, dist_eq_norm] using this.le
        have hlb := hN1 (step (k + K)) (le_trans (le_max_right _ _) hk_ge)
        rw [P.optimalValue_eq_of_mem_innerOptSet (hySeq_opt (step (k + K)))] at hlb
        have hobj_sub := P.obj_add_sub_obj_of_innerKKT hkkt (dx := xSeq (step (k + K)) - xBar)
          (dy := ySeq (step (k + K)) - yBar) (by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext i
            have h1 := congrFun (hySeq_opt (step (k + K))).1.1 i
            have h2 := congrFun hkkt.1.1 i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith)
        rw [add_sub_cancel, add_sub_cancel] at hobj_sub
        have hval_bar : P.optimalValue xBar = P.obj xBar yBar :=
          P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)
        nlinarith)
      ⟨C0 + 1, fun _ ↦ by linarith⟩ (fun k ↦ hy_ne _) hinv_s hdx_s hrat_s
  obtain ⟨R, hR_bd⟩ := hy_bdd
  obtain ⟨yStar, _, ψ, hψ_mono, hy_tend⟩ :=
    (isCompact_closedBall yBar R).tendsto_subseq (x := ySeq) fun k ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hR_bd k
  have hx_ψ : Tendsto (fun k ↦ xSeq (ψ k)) atTop (𝓝 xBar) :=
    tendsto_sub_nhds_zero_iff.mp (hx_tend.comp hψ_mono.tendsto_atTop)
  have hyStar_mem : yStar ∈ P.innerSet xBar := by
    refine ⟨?_, fun j ↦ ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hy_tend)
      (Eventually.of_forall fun k ↦ (hySeq_opt (ψ k)).1.2 j)⟩
    have hc : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.AI *ᵥ p.1 + P.BI *ᵥ p.2 :=
      (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_fst).add
        (P.BI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
    exact tendsto_nhds_unique ((hc.tendsto (xBar, yStar)).comp (hx_ψ.prodMk_nhds hy_tend))
      (tendsto_const_nhds.congr fun k ↦ ((hySeq_opt (ψ k)).1.1).symm)
  have hyStar_opt : yStar ∈ P.innerOptSet xBar := by
    refine ⟨hyStar_mem, fun y' hy' ↦ ?_⟩
    suffices hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
        P.obj xBar ((1 - ε) • y' + ε • yBar) ≤ P.obj xBar yStar by
      have hconv_tend : Tendsto (fun t : ℝ ↦ P.obj xBar ((1 - t) • y' + t • yBar))
          (𝓝[>] (0 : ℝ)) (𝓝 (P.obj xBar y')) := by
        have hc : Continuous fun t : ℝ ↦ P.obj xBar ((1 - t) • y' + t • yBar) :=
          (P.continuous_obj_right xBar).comp
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hconv_tend ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht1 ht0
      exact hε_bound t ht0 ht1
    intro ε hε0 hε1
    let yε : Fin m → ℝ := (1 - ε) • y' + ε • yBar
    let yε_pert : ℕ → Fin m → ℝ := fun k ↦ yε + R_inv (-(P.AI *ᵥ (xSeq (ψ k) - xBar)))
    have hpert_tend : Tendsto yε_pert atTop (𝓝 yε) := by
      have hc : Continuous fun x : Fin n → ℝ ↦ yε + R_inv (-(P.AI *ᵥ (x - xBar))) :=
        continuous_const.add (R_inv.toContinuousLinearMap.continuous.comp
          (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp
            (continuous_id.sub continuous_const)).neg)
      simpa only [yε_pert, Function.comp_def, sub_self, Matrix.mulVec_zero, neg_zero, map_zero,
        add_zero] using (hc.tendsto xBar).comp hx_ψ
    have hpert_feas : ∀ᶠ k in atTop, yε_pert k ∈ P.innerSet (xSeq (ψ k)) := by
      have hfin : ∀ j : Fin m, ∀ᶠ k in atTop, 0 ≤ yε_pert k j := fun j ↦ by
        by_cases hj : j ∈ activeY yBar
        · exact Eventually.of_forall fun k ↦ by
            simp only [yε_pert, yε, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hR_act _ j hj, add_zero, mem_activeY_iff.mp hj, mul_zero]
            exact mul_nonneg (sub_nonneg.mpr hε1.le) (hy'.2 j)
        · have hypos : 0 < yBar j := lt_of_le_of_ne (hkkt.1.2 j) (Ne.symm (by simpa using hj))
          have hyε_pos : 0 < yε j := by
            simp only [yε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [hy'.2 j]
          filter_upwards [((continuous_apply j).continuousAt.tendsto.comp hpert_tend).eventually
            (Ioi_mem_nhds hyε_pos)] with k hk
          exact le_of_lt hk
      filter_upwards [eventually_all.mpr hfin] with k hk
      refine ⟨?_, hk⟩
      have hB : P.BI *ᵥ yε = P.bI - P.AI *ᵥ xBar := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        ext i; have h1 := congrFun hy'.1 i; have h2 := congrFun hkkt.1.1 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination (1 - ε) * h1 + ε * h2
      dsimp only [yε_pert]; rw [Matrix.mulVec_add, hB, hR_BI, Matrix.mulVec_sub]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
    refine le_of_tendsto_of_tendsto
      ((P.continuous_obj.tendsto (xBar, yε)).comp (hx_ψ.prodMk_nhds hpert_tend))
      ((P.continuous_obj.tendsto (xBar, yStar)).comp (hx_ψ.prodMk_nhds hy_tend)) ?_
    filter_upwards [hpert_feas] with k hk
    exact (hySeq_opt (ψ k)).2 _ hk
  have hyStar_eq : yStar = yBar :=
    mem_singleton_iff.mp (P.unique_innerOptSet_of_hasISOSCPrime hkkt hISOSC' ▸ hyStar_opt)
  subst yStar
  choose lamSeq sSeq hkktSeq using fun k ↦
    (P.mem_innerOptSet_iff_exists_innerKKT).mp (hySeq_opt (ψ k))
  have hs_zero_ev : ∀ᶠ k in atTop, ∀ j ∉ activeY yBar, sSeq k j - sI j = 0 := by
    rw [eventually_all]; intro j
    by_cases hj : j ∈ activeY yBar
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hypos : 0 < yBar j := lt_of_le_of_ne (hkkt.1.2 j) (Ne.symm (by simpa using hj))
      have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
      filter_upwards [((continuous_apply j).continuousAt.tendsto.comp hy_tend).eventually
        (Ioi_mem_nhds hypos)] with k hk _
      have hsk0 : sSeq k j = 0 := (mul_eq_zero.mp ((hkktSeq k).2.2.1 j)).resolve_left hk.ne'
      simp [hsk0, hs0]
  let dxSub : ℕ → Fin n → ℝ := fun k ↦ xSeq (ψ k) - xBar
  let dySub : ℕ → Fin m → ℝ := fun k ↦ ySeq (ψ k) - yBar
  have hstat_diff : ∀ k, P.BIᵀ *ᵥ (lamSeq k - lamI) + (sSeq k - sI) =
      P.Q22 *ᵥ dySub k - P.Q12ᵀ *ᵥ dxSub k := fun k ↦ by
    ext j
    have h1 := congrFun (hkktSeq k).2.2.2 j; have h2 := congrFun hkkt.2.2.2 j
    simp only [dxSub, dySub, mulVec_sub, mulVec_transpose, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  let L_lam : (Fin m → ℝ) →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin q ↦
      (LinearMap.proj (Sum.inl i)).toContinuousLinearMap).comp L.toContinuousLinearMap
  have hlam_diff : ∀ᶠ k in atTop,
      lamSeq k - lamI = L_lam (P.Q22 *ᵥ dySub k - P.Q12ᵀ *ᵥ dxSub k) := by
    filter_upwards [hs_zero_ev] with k hsz
    have hrec := hL_recover (lamSeq k - lamI) (sSeq k - sI) hsz
    rw [hstat_diff k] at hrec; ext i; exact congrFun hrec i
  let uSub : ℕ → Fin m → ℝ := fun k ↦ ‖dySub k‖⁻¹ • dySub k
  obtain ⟨u, hu_mem, θ, hθ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).tendsto_subseq (x := uSub) fun k ↦ by
      simp [uSub, dySub, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hy_ne (ψ k)))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
  have hrat_tend : Tendsto (fun k ↦ ‖dySub (θ k)‖⁻¹ • dxSub (θ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (hψ_mono.comp hθ_mono).tendsto_atTop)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hgt := hySeq_gt (ψ (θ k))
    have hpos_d : 0 < ‖dySub (θ k)‖ :=
      norm_pos_iff.mpr (show dySub (θ k) ≠ 0 from hy_ne (ψ (θ k)))
    have hpos_k : (0 : ℝ) < ((ψ (θ k) : ℕ) : ℝ) + 1 := Nat.cast_add_one_pos _
    dsimp only [Function.comp_apply, dxSub, dySub]
    rw [inv_mul_le_iff₀ hpos_d, mul_one_div, le_div_iff₀ hpos_k]; linarith
  have hBI_u : P.BI *ᵥ u = 0 := by
    have hc : Tendsto (fun k ↦ P.BI *ᵥ uSub (θ k)) atTop (𝓝 (P.BI *ᵥ u)) :=
      (P.BI.mulVecLin.toContinuousLinearMap.continuous.tendsto u).comp hu_tend
    have heq : (fun k ↦ P.BI *ᵥ uSub (θ k)) =
        fun k ↦ -(P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) := by
      ext k i
      have h1 := congrFun (hySeq_opt (ψ (θ k))).1.1 i; have h2 := congrFun hkkt.1.1 i
      simp only [uSub, dxSub, dySub, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply,
        Pi.neg_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
      rw [show (P.BI *ᵥ ySeq (ψ (θ k))) i - (P.BI *ᵥ yBar) i =
        -((P.AI *ᵥ xSeq (ψ (θ k))) i - (P.AI *ᵥ xBar) i) by linarith]; ring
    rw [heq] at hc
    have hlim0 : Tendsto (fun k ↦ -(P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k)))) atTop (𝓝 0) := by
      have hcont : Continuous fun v : Fin n → ℝ ↦ -(P.AI *ᵥ v) :=
        P.AI.mulVecLin.toContinuousLinearMap.continuous.neg
      simpa only [Function.comp_def, Matrix.mulVec_zero, neg_zero] using
        (hcont.tendsto 0).comp hrat_tend
    exact tendsto_nhds_unique hc hlim0
  have hu_nn : ∀ j ∈ activeY yBar, 0 ≤ u j := fun j hj ↦
    ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hu_tend)
      (Eventually.of_forall fun k ↦ by
        change 0 ≤ ‖dySub (θ k)‖⁻¹ * (ySeq (ψ (θ k)) j - yBar j)
        rw [mem_activeY_iff.mp hj, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((hySeq_opt (ψ (θ k))).1.2 j))
  have hdx0 : Tendsto (fun k ↦ dxSub (θ k)) atTop (𝓝 0) :=
    (hx_tend.comp hψ_mono.tendsto_atTop).comp hθ_mono.tendsto_atTop
  have hs_u : sI ⬝ᵥ u = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact mul_nonneg (hkkt.2.1 j) (hu_nn j hj)
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul])
    have h_ev : ∀ᶠ k in atTop, sI ⬝ᵥ uSub (θ k) ≤
        uSub (θ k) ⬝ᵥ (P.Q12ᵀ *ᵥ dxSub (θ k)) -
        (lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) := by
      refine Eventually.of_forall fun k ↦ ?_
      have hdot := congr_arg (fun v : Fin m → ℝ ↦ v ⬝ᵥ dySub (θ k)) (hstat_diff (θ k))
      simp only [add_dotProduct, sub_dotProduct] at hdot
      have hBI_d : (P.BIᵀ *ᵥ (lamSeq (θ k) - lamI)) ⬝ᵥ dySub (θ k) =
          -((lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ dxSub (θ k))) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]
        have h1 : P.BI *ᵥ dySub (θ k) = -(P.AI *ᵥ dxSub (θ k)) := by
          ext i
          have a := congrFun (hySeq_opt (ψ (θ k))).1.1 i
          have b := congrFun hkkt.1.1 i
          simp only [dxSub, dySub, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
            at a b ⊢
          linarith
        rw [h1, dotProduct_neg]
      have hs_comp : (sSeq (θ k) - sI) ⬝ᵥ dySub (θ k) ≤ -(sI ⬝ᵥ dySub (θ k)) := by
        have h1 : sSeq (θ k) ⬝ᵥ ySeq (ψ (θ k)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [mul_comm]; exact (hkktSeq (θ k)).2.2.1 j
        have h2 : sSeq (θ k) ⬝ᵥ yBar ≥ 0 :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hkktSeq (θ k)).2.1 j) (hkkt.1.2 j)
        simp only [dySub, sub_dotProduct, dotProduct_sub, h1]; linarith
      have hq_nn : 0 ≤ (P.Q22 *ᵥ dySub (θ k)) ⬝ᵥ dySub (θ k) := by
        rw [dotProduct_comm]; simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg _
      have hinv_nn := inv_nonneg.mpr (norm_nonneg (dySub (θ k)))
      have hscale := mul_le_mul_of_nonneg_left (show sI ⬝ᵥ dySub (θ k) ≤
        (P.Q12ᵀ *ᵥ dxSub (θ k)) ⬝ᵥ dySub (θ k) -
        (lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ dxSub (θ k)) by
          rw [sub_dotProduct] at hs_comp; linarith) hinv_nn
      have h1 : ‖dySub (θ k)‖⁻¹ * (sI ⬝ᵥ dySub (θ k)) = sI ⬝ᵥ uSub (θ k) := by
        simp [uSub, dotProduct_smul, smul_eq_mul]
      have h2 : ‖dySub (θ k)‖⁻¹ * ((P.Q12ᵀ *ᵥ dxSub (θ k)) ⬝ᵥ dySub (θ k)) =
          uSub (θ k) ⬝ᵥ (P.Q12ᵀ *ᵥ dxSub (θ k)) := by
        rw [dotProduct_comm _ (dySub (θ k))]
        simp [uSub, smul_dotProduct, smul_eq_mul]
      have h3 : ‖dySub (θ k)‖⁻¹ * ((lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ dxSub (θ k))) =
          (lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) := by
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [h1, mul_sub, h2, h3] at hscale; exact hscale
    have hlam_tend : Tendsto (fun k ↦ lamSeq (θ k) - lamI) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ L_lam (P.Q22 *ᵥ dySub (θ k) - P.Q12ᵀ *ᵥ dxSub (θ k)))
          atTop (𝓝 0) := by
        have hc : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
            L_lam (P.Q22 *ᵥ p.1 - P.Q12ᵀ *ᵥ p.2) :=
          L_lam.continuous.comp
            ((P.Q22.mulVecLin.toContinuousLinearMap.continuous.comp continuous_fst).sub
              (P.Q12ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd))
        have hdy0 : Tendsto (fun k ↦ dySub (θ k)) atTop (𝓝 0) :=
          tendsto_sub_nhds_zero_iff.mpr (hy_tend.comp hθ_mono.tendsto_atTop)
        simpa only [Function.comp_def, Matrix.mulVec_zero, sub_self, map_zero] using
          (hc.tendsto (0, 0)).comp (hdy0.prodMk_nhds hdx0)
      exact h1.congr' ((hθ_mono.tendsto_atTop.eventually hlam_diff).mono fun _ h ↦ h.symm)
    have hrhs_tend : Tendsto (fun k ↦
        uSub (θ k) ⬝ᵥ (P.Q12ᵀ *ᵥ dxSub (θ k)) -
        (lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k)))) atTop (𝓝 0) := by
      have hc1 : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (P.Q12ᵀ *ᵥ p.2) :=
        continuous_fst.dotProduct
          (P.Q12ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
      have hc2 : Continuous fun p : (Fin q → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (P.AI *ᵥ p.2) :=
        continuous_fst.dotProduct
          (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
      simpa using ((hc1.tendsto (u, 0)).comp (hu_tend.prodMk_nhds hdx0)).sub
        ((hc2.tendsto (0, 0)).comp (hlam_tend.prodMk_nhds hrat_tend))
    exact le_of_tendsto_of_tendsto
      (((continuous_const.dotProduct continuous_id).tendsto u).comp hu_tend) hrhs_tend h_ev
  have hq_cont : Continuous fun v : Fin m → ℝ ↦ v ⬝ᵥ (P.Q22 *ᵥ v) :=
    continuous_id.dotProduct P.Q22.mulVecLin.toContinuousLinearMap.continuous
  have hQ22_u : u ⬝ᵥ (P.Q22 *ᵥ u) = 0 := by
    refine le_antisymm ?_ (by simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg u)
    have h_ev : ∀ᶠ k in atTop, uSub (θ k) ⬝ᵥ (P.Q22 *ᵥ uSub (θ k)) ≤
        uSub (θ k) ⬝ᵥ (P.Q12ᵀ *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) -
        (‖dySub (θ k)‖⁻¹ • (lamSeq (θ k) - lamI)) ⬝ᵥ
          (P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) := by
      refine Eventually.of_forall fun k ↦ ?_
      have hdot := congr_arg (fun v : Fin m → ℝ ↦ v ⬝ᵥ dySub (θ k)) (hstat_diff (θ k))
      simp only [add_dotProduct, sub_dotProduct] at hdot
      have hBI_d : (P.BIᵀ *ᵥ (lamSeq (θ k) - lamI)) ⬝ᵥ dySub (θ k) =
          -((lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ dxSub (θ k))) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]
        have h1 : P.BI *ᵥ dySub (θ k) = -(P.AI *ᵥ dxSub (θ k)) := by
          ext i
          have a := congrFun (hySeq_opt (ψ (θ k))).1.1 i
          have b := congrFun hkkt.1.1 i
          simp only [dxSub, dySub, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
            at a b ⊢
          linarith
        rw [h1, dotProduct_neg]
      have hs_nn : (sSeq (θ k) - sI) ⬝ᵥ dySub (θ k) ≤ 0 := by
        have h1 : sSeq (θ k) ⬝ᵥ ySeq (ψ (θ k)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [mul_comm]; exact (hkktSeq (θ k)).2.2.1 j
        have h2 : sI ⬝ᵥ yBar = 0 := Finset.sum_eq_zero fun j _ ↦ by
          rw [mul_comm]; exact hkkt.2.2.1 j
        have h3 : 0 ≤ sSeq (θ k) ⬝ᵥ yBar :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hkktSeq (θ k)).2.1 j) (hkkt.1.2 j)
        have h4 : 0 ≤ sI ⬝ᵥ ySeq (ψ (θ k)) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hkkt.2.1 j) ((hySeq_opt (ψ (θ k))).1.2 j)
        simp only [dySub, sub_dotProduct, dotProduct_sub, h1, h2]; linarith
      have hinv2 := sq_nonneg ‖dySub (θ k)‖⁻¹
      have hscale := mul_le_mul_of_nonneg_left (show dySub (θ k) ⬝ᵥ (P.Q22 *ᵥ dySub (θ k)) ≤
        (P.Q12ᵀ *ᵥ dxSub (θ k)) ⬝ᵥ dySub (θ k) -
        (lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ dxSub (θ k)) by
          rw [dotProduct_comm]; rw [sub_dotProduct] at hs_nn; linarith) hinv2
      have hq22 : uSub (θ k) ⬝ᵥ (P.Q22 *ᵥ uSub (θ k)) =
          ‖dySub (θ k)‖⁻¹ ^ 2 * (dySub (θ k) ⬝ᵥ (P.Q22 *ᵥ dySub (θ k))) := by
        simp [uSub, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      have h2 : ‖dySub (θ k)‖⁻¹ ^ 2 * ((P.Q12ᵀ *ᵥ dxSub (θ k)) ⬝ᵥ dySub (θ k)) =
          uSub (θ k) ⬝ᵥ (P.Q12ᵀ *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) := by
        rw [dotProduct_comm _ (dySub (θ k))]
        simp [uSub, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have h3 : ‖dySub (θ k)‖⁻¹ ^ 2 * ((lamSeq (θ k) - lamI) ⬝ᵥ (P.AI *ᵥ dxSub (θ k))) =
          (‖dySub (θ k)‖⁻¹ • (lamSeq (θ k) - lamI)) ⬝ᵥ
            (P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) := by
        simp [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      rw [← hq22, mul_sub, h2, h3] at hscale; exact hscale
    have hlam_scaled : Tendsto (fun k ↦ ‖dySub (θ k)‖⁻¹ • (lamSeq (θ k) - lamI))
        atTop (𝓝 (L_lam (P.Q22 *ᵥ u))) := by
      have hc : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          L_lam (P.Q22 *ᵥ p.1 - P.Q12ᵀ *ᵥ p.2) :=
        L_lam.continuous.comp
          ((P.Q22.mulVecLin.toContinuousLinearMap.continuous.comp continuous_fst).sub
            (P.Q12ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd))
      have hlim : Tendsto (fun k ↦ L_lam (P.Q22 *ᵥ uSub (θ k) -
          P.Q12ᵀ *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k)))) atTop (𝓝 (L_lam (P.Q22 *ᵥ u))) := by
        simpa only [Function.comp_def, Matrix.mulVec_zero, sub_zero] using
          (hc.tendsto (u, 0)).comp (hu_tend.prodMk_nhds hrat_tend)
      refine hlim.congr' ((hθ_mono.tendsto_atTop.eventually hlam_diff).mono fun k hk ↦ ?_)
      dsimp only; rw [hk, ← L_lam.map_smul]; congr 1; dsimp only [uSub]
      simp only [Matrix.mulVec_smul, smul_sub]
    have hrhs_tend : Tendsto (fun k ↦
        uSub (θ k) ⬝ᵥ (P.Q12ᵀ *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k))) -
        (‖dySub (θ k)‖⁻¹ • (lamSeq (θ k) - lamI)) ⬝ᵥ
          (P.AI *ᵥ (‖dySub (θ k)‖⁻¹ • dxSub (θ k)))) atTop (𝓝 0) := by
      have hc1 : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (P.Q12ᵀ *ᵥ p.2) :=
        continuous_fst.dotProduct
          (P.Q12ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
      have hc2 : Continuous fun p : (Fin q → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (P.AI *ᵥ p.2) :=
        continuous_fst.dotProduct
          (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
      simpa using ((hc1.tendsto (u, 0)).comp (hu_tend.prodMk_nhds hrat_tend)).sub
        ((hc2.tendsto (L_lam (P.Q22 *ᵥ u), 0)).comp (hlam_scaled.prodMk_nhds hrat_tend))
    exact le_of_tendsto_of_tendsto ((hq_cont.tendsto u).comp hu_tend) hrhs_tend h_ev
  exact P.false_of_isZero_innerGrad_dir hkkt hISOSC' hu_ne hBI_u hu_nn hs_u hQ22_u

end InnerStability

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
