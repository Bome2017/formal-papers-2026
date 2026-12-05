module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.Dilations
public import Papers.arxiv_2609_18865.QuadraticCurve

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.Separation
import Papers.arxiv_2609_18865.RussellTwoProj
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Russell's Synchronous Three-Input Collapse and Semialgebraicity

Unconditional proof of Russell's theorem for synchronous binary correlations with at most three
inputs per party (, `n ≤ 3` direction): for every `n ≤ 3`,
the synchronous binary sectors of `FiniteTensorCorrelations` ($C_q$),
`ApproxTensorCorrelations` ($C_{qa}$), `MixedPOVMCorrelations`, and
`CommutingOperatorCorrelations` ($C_{qc}$) coincide and form a semialgebraic subset of
`BipartiteCorrelation (Fin n) (Fin n) Output2 Output2`.

## Main declarations

* `Papers.arxiv_2609_18865.synchronous_finiteTensor_eq_commutingOperator_le_three`:
  $C_q^{\mathrm{sync}}(n, 2) = C_{qc}^{\mathrm{sync}}(n, 2)$ for all $n \le 3$.
* `Papers.arxiv_2609_18865.synchronous_approxTensor_eq_finiteTensor_le_three`:
  $C_{qa}^{\mathrm{sync}}(n, 2) = C_q^{\mathrm{sync}}(n, 2)$ for all $n \le 3$.
* `Papers.arxiv_2609_18865.synchronous_mixedPOVM_eq_commutingOperator_le_three`,
  `Papers.arxiv_2609_18865.synchronous_closure_mixedPOVM_eq_mixedPOVM_le_three`:
  collapse for synchronous mixed-state binary POVM correlations and their closure for $n \le 3$.
* `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_synchronous_quantum_le_three`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_synchronous_approxTensor_le_three`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_synchronous_commutingOperator_le_three`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_synchronous_mixedPOVM_le_three`:
  semialgebraicity of $C_t^{\mathrm{sync}}(n, 2)$ for $t \in \{q, qa, qc\}$ and $n \le 3$.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`, Main Text L434–442 and Supplemental Material
  Corollary  (L1344–1360).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open CStarAlgebra Set

namespace Papers.arxiv_2609_18865

/-! ### Moment Parameterization and Compact Semialgebraic Model for $n = 3$ -/

private def diagMoment (v : Fin 6 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then v 0 else if i = 1 then v 1 else v 2

private def mSym (v : Fin 6 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then diagMoment v i
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then v 3
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then v 4
  else v 5

private def syncFromMoments (v : Fin 6 → ℝ) :
    BipartiteCorrelation (Fin 3) (Fin 3) Output2 Output2 :=
  fun i j a b ↦
    if a = 1 then (if b = 1 then mSym v i j else diagMoment v i - mSym v i j)
    else (if b = 1 then diagMoment v j - mSym v i j else
      1 - diagMoment v i - diagMoment v j + mSym v i j)

private lemma isSynchronous_syncFromMoments (v : Fin 6 → ℝ) :
    IsSynchronous (syncFromMoments v) := by
  rw [isSynchronous_binary_iff]; intro i; simp [syncFromMoments, mSym]

private lemma syncFromMoments_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 6 → ℝ)
    (hw : ∑ k ∈ s, w k = 1) :
    syncFromMoments (∑ k ∈ s, w k • z k) = ∑ k ∈ s, w k • syncFromMoments (z k) := by
  have hd (i : Fin 3) : diagMoment (∑ k ∈ s, w k • z k) i = ∑ k ∈ s, w k * diagMoment (z k) i := by
    fin_cases i <;> simp [diagMoment]
  have hm (i j : Fin 3) : mSym (∑ k ∈ s, w k • z k) i j = ∑ k ∈ s, w k * mSym (z k) i j := by
    fin_cases i <;> fin_cases j <;> simp [mSym, diagMoment]
  ext i j a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
      syncFromMoments, hd, hm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · calc 1 - ∑ k ∈ s, w k * diagMoment (z k) i - ∑ k ∈ s, w k * diagMoment (z k) j +
          ∑ k ∈ s, w k * mSym (z k) i j
        = ∑ k ∈ s, w k - ∑ k ∈ s, w k * diagMoment (z k) i -
            ∑ k ∈ s, w k * diagMoment (z k) j + ∑ k ∈ s, w k * mSym (z k) i j := by rw [hw]
      _ = ∑ k ∈ s, w k * (1 - diagMoment (z k) i - diagMoment (z k) j + mSym (z k) i j) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def detMomentVec (s : Fin 3 → Bool) : Fin 6 → ℝ :=
  let b (i : Fin 3) : ℝ := if s i then 1 else 0
  fun k ↦
    if k = 0 then b 0 else if k = 1 then b 1 else if k = 2 then b 2
    else if k = 3 then b 0 * b 1 else if k = 4 then b 0 * b 2 else b 1 * b 2

private def S₁ : Set (Fin 6 → ℝ) := Set.range detMomentVec

private lemma syncFromMoments_mem_cQ_of_mem_S₁ {v : Fin 6 → ℝ} (hv : v ∈ S₁) :
    syncFromMoments v ∈ FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2 := by
  obtain ⟨s, rfl⟩ := hv
  have heq : syncFromMoments (detMomentVec s) =
      deterministicBehavior (fun i ↦ if s i then (1 : Output2) else 0)
        (fun j ↦ if s j then (1 : Output2) else 0) := by
    ext i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      by_cases h0 : s 0 <;> by_cases h1 : s 1 <;> by_cases h2 : s 2 <;>
      simp [syncFromMoments, detMomentVec, diagMoment, mSym, deterministicBehavior_apply,
        h0, h1, h2]
  rw [heq]; exact deterministicBehavior_mem_finiteTensorCorrelations _ _

private def RealProjParam : Set ((Fin 3 × Fin 2 × Fin 2) → ℝ) :=
  {x | (∀ i r s, x (i, r, s) = x (i, s, r)) ∧
    ∀ i r s, ∑ k : Fin 2, x (i, r, k) * x (i, k, s) = x (i, r, s)}

private def projMomentPoly (k : Fin 6) : MvPolynomial (Fin 3 × Fin 2 × Fin 2) ℝ :=
  let trP (i : Fin 3) : MvPolynomial (Fin 3 × Fin 2 × Fin 2) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X (i, 0, 0) + MvPolynomial.X (i, 1, 1))
  let mulP (i j : Fin 3) : MvPolynomial (Fin 3 × Fin 2 × Fin 2) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
      ∑ r : Fin 2, ∑ s : Fin 2, MvPolynomial.X (i, r, s) * MvPolynomial.X (j, s, r)
  if k = 0 then trP 0 else if k = 1 then trP 1 else if k = 2 then trP 2
  else if k = 3 then mulP 0 1 else if k = 4 then mulP 0 2 else mulP 1 2

private def projMomentMap (x : (Fin 3 × Fin 2 × Fin 2) → ℝ) : Fin 6 → ℝ :=
  fun k ↦ MvPolynomial.eval x (projMomentPoly k)

private def S₂ : Set (Fin 6 → ℝ) := projMomentMap '' RealProjParam

private lemma isCompact_S₂ : IsCompact S₂ := by
  have hsub : RealProjParam ⊆ Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    intro x ⟨hsym, hidem⟩ ⟨i, r, s⟩ _
    have h0 := hidem i 0 0; have h1 := hidem i 1 1
    simp only [Fin.sum_univ_two, Fin.isValue] at h0 h1
    rw [hsym i 1 0] at h0; rw [hsym i 0 1] at h1
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      constructor <;>
      nlinarith [sq_nonneg (x (i, 0, 0)), sq_nonneg (x (i, 1, 1)), sq_nonneg (x (i, 0, 0) - 1),
        sq_nonneg (x (i, 1, 1) - 1), sq_nonneg (x (i, 0, 0) - 1 / 2),
        sq_nonneg (x (i, 1, 1) - 1 / 2), sq_nonneg (x (i, 0, 1) - 1),
        sq_nonneg (x (i, 0, 1) + 1), sq_nonneg (x (i, 1, 0) - 1),
        sq_nonneg (x (i, 1, 0) + 1), hsym i 0 1]
  have hcl : IsClosed RealProjParam := by
    have heq : RealProjParam =
        (⋂ (i : Fin 3) (r : Fin 2) (s : Fin 2), {x | x (i, r, s) = x (i, s, r)}) ∩
        (⋂ (i : Fin 3) (r : Fin 2) (s : Fin 2),
          {x | x (i, r, 0) * x (i, 0, s) + x (i, r, 1) * x (i, 1, s) = x (i, r, s)}) := by
      ext x; simp [RealProjParam, Fin.sum_univ_two]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun r ↦ isClosed_iInter fun s ↦
      isClosed_eq (continuous_apply (i, r, s)) (continuous_apply (i, s, r))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun r ↦ isClosed_iInter fun s ↦
        isClosed_eq (((continuous_apply (i, r, 0)).mul (continuous_apply (i, 0, s))).add
          ((continuous_apply (i, r, 1)).mul (continuous_apply (i, 1, s))))
          (continuous_apply (i, r, s)))
  refine ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub).image
    (continuous_pi fun k ↦ ?_)
  have hc (q : Fin 3 × Fin 2 × Fin 2) :
      Continuous fun x : (Fin 3 × Fin 2 × Fin 2) → ℝ ↦ x q := continuous_apply q
  have htr (i : Fin 3) : Continuous fun x : (Fin 3 × Fin 2 × Fin 2) → ℝ ↦
      (1 / 2 : ℝ) * (x (i, 0, 0) + x (i, 1, 1)) :=
    continuous_const.mul ((hc _).add (hc _))
  have hmul (i j : Fin 3) : Continuous fun x : (Fin 3 × Fin 2 × Fin 2) → ℝ ↦
      (1 / 2 : ℝ) * (x (i, 0, 0) * x (j, 0, 0) + x (i, 0, 1) * x (j, 1, 0) +
        (x (i, 1, 0) * x (j, 0, 1) + x (i, 1, 1) * x (j, 1, 1))) :=
    continuous_const.mul ((((hc _).mul (hc _)).add ((hc _).mul (hc _))).add
      (((hc _).mul (hc _)).add ((hc _).mul (hc _))))
  fin_cases k
  · simpa [projMomentMap, projMomentPoly] using htr 0
  · simpa [projMomentMap, projMomentPoly, (by decide : (1 : Fin 6) ≠ 0)] using htr 1
  · simpa [projMomentMap, projMomentPoly, (by decide : (2 : Fin 6) ≠ 0),
      (by decide : (2 : Fin 6) ≠ 1)] using htr 2
  · simpa [projMomentMap, projMomentPoly, Fin.sum_univ_two, (by decide : (3 : Fin 6) ≠ 0),
      (by decide : (3 : Fin 6) ≠ 1), (by decide : (3 : Fin 6) ≠ 2)] using hmul 0 1
  · simpa [projMomentMap, projMomentPoly, Fin.sum_univ_two, (by decide : (4 : Fin 6) ≠ 0),
      (by decide : (4 : Fin 6) ≠ 1), (by decide : (4 : Fin 6) ≠ 2),
      (by decide : (4 : Fin 6) ≠ 3)] using hmul 0 2
  · simpa [projMomentMap, projMomentPoly, Fin.sum_univ_two, (by decide : (5 : Fin 6) ≠ 0),
      (by decide : (5 : Fin 6) ≠ 1), (by decide : (5 : Fin 6) ≠ 2),
      (by decide : (5 : Fin 6) ≠ 3), (by decide : (5 : Fin 6) ≠ 4)] using hmul 1 2

private lemma isSemialgebraic_S₂ : TauCeti.IsSemialgebraic S₂ := by
  have hP : TauCeti.IsSemialgebraic RealProjParam := by
    have heq : RealProjParam =
        (⋂ (i : Fin 3) (r : Fin 2) (s : Fin 2),
          {x | MvPolynomial.eval x (MvPolynomial.X (i, r, s)) =
            MvPolynomial.eval x (MvPolynomial.X (i, s, r))}) ∩
        (⋂ (i : Fin 3) (r : Fin 2) (s : Fin 2),
          {x | MvPolynomial.eval x (∑ k : Fin 2, MvPolynomial.X (i, r, k) *
            MvPolynomial.X (i, k, s)) = MvPolynomial.eval x (MvPolynomial.X (i, r, s))}) := by
      ext x; simp [RealProjParam]
    rw [heq]
    exact (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
      TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq _ _).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
        TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq _ _)
  exact hP.image_eval projMomentPoly

private def realMat2CLM (M : Fin 2 → Fin 2 → ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun r ↦ ∑ s : Fin 2, (M r s : ℂ) * u s
      map_add' := fun u w ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext r; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma isStarProjection_realMat2CLM {M : Fin 2 → Fin 2 → ℝ}
    (hsym : ∀ r s, M r s = M s r) (hidem : ∀ r s, ∑ k : Fin 2, M r k * M k s = M r s) :
    IsStarProjection (realMat2CLM M) := by
  refine ⟨?_, ?_⟩
  · ext1 u; ext r
    have h0 := congrArg Complex.ofReal (hidem r 0)
    have h1 := congrArg Complex.ofReal (hidem r 1)
    simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul] at h0 h1
    simp only [mul_apply_eq_comp, realMat2CLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.sum_univ_two]
    linear_combination u 0 * h0 + u 1 * h1
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext1 w; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    simp only [realMat2CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, RCLike.inner_apply, Fin.sum_univ_two,
      map_add, map_mul, Complex.conj_ofReal, hsym 1 0]
    ring

private lemma syncFromMoments_mem_cQ_of_mem_S₂ {v : Fin 6 → ℝ} (hv : v ∈ S₂) :
    syncFromMoments v ∈ FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2 := by
  obtain ⟨x, ⟨hsym, hidem⟩, rfl⟩ := hv
  let M (i : Fin 3) (r s : Fin 2) : ℝ := x (i, r, s)
  let idM (r s : Fin 2) : ℝ := if r = s then 1 else 0
  let subM (N : Fin 2 → Fin 2 → ℝ) (r s : Fin 2) : ℝ := idM r s - N r s
  have hsub_clm (N : Fin 2 → Fin 2 → ℝ) : 1 - realMat2CLM N = realMat2CLM (subM N) := by
    ext1 u; ext r
    fin_cases r <;>
      simp [realMat2CLM, subM, idM, Fin.sum_univ_two, sub_apply, one_apply_eq_self] <;> ring
  let Q (i : Fin 3) := realMat2CLM (M i)
  have hQ (i : Fin 3) : IsStarProjection (Q i) := isStarProjection_realMat2CLM (hsym i) (hidem i)
  let E : Fin 3 → Output2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun i a ↦ if a = 1 then Q i else 1 - Q i
  have hPVM : IsCompletePVMSystem (EuclideanSpace ℂ (Fin 2)) E := by
    refine ⟨fun i a ↦ ?_, fun i a₁ a₂ hne ↦ ?_, fun i ↦ by simp [E, Fin.sum_univ_two]⟩
    · fin_cases a; exacts [(hQ i).one_sub, hQ i]
    · fin_cases a₁ <;> fin_cases a₂
      · exact (hne rfl).elim
      · simp [E, (hQ i).isIdempotentElem.eq, sub_mul]
      · simp [E, (hQ i).isIdempotentElem.eq, mul_sub]
      · exact (hne rfl).elim
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c * c = 1 / 2 := by
    dsimp [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  let Φ₂ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun p ↦ if p.1 = p.2 then (c : ℂ) else 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hΦ_norm : ‖Φ₂‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Φ₂, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_ne_one, h10, norm_zero,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hc_sq]
  have hinner_mat (A B : Fin 2 → Fin 2 → ℝ) :
      (⟪Φ₂, (tensorLeftCLM (dB := 2) (realMat2CLM A) *
        tensorRightCLM (dA := 2) (realMat2CLM B)) Φ₂⟫_ℂ).re =
        (1 / 2 : ℝ) * (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) := by
    have hR (r s : Fin 2) :
        tensorRightCLM (dA := 2) (realMat2CLM B) Φ₂ (r, s) = (B s r * c : ℂ) := by
      fin_cases r <;> fin_cases s <;>
        simp [tensorRightCLM_apply, realMat2CLM, Φ₂, Fin.sum_univ_two]
    have hLR (r s : Fin 2) :
        (tensorLeftCLM (dB := 2) (realMat2CLM A) *
          tensorRightCLM (dA := 2) (realMat2CLM B)) Φ₂ (r, s) =
          (A r 0 * B s 0 * c + A r 1 * B s 1 * c : ℂ) := by
      change tensorLeftCLM (dB := 2) (realMat2CLM A)
        (tensorRightCLM (dA := 2) (realMat2CLM B) Φ₂) (r, s) = _
      rw [tensorLeftCLM_apply]
      change (∑ k : Fin 2, (A r k : ℂ) *
        tensorRightCLM (dA := 2) (realMat2CLM B) Φ₂ (k, s)) = _
      rw [Fin.sum_univ_two, hR 0 s, hR 1 s]; ring
    rw [PiLp.inner_apply, Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, Fin.isValue]
    rw [hLR 0 0, hLR 0 1, hLR 1 0, hLR 1 1]
    simp only [Φ₂, ↓reduceIte, Fin.zero_ne_one, h10, RCLike.inner_apply, map_zero, mul_zero,
      add_zero, zero_add, Complex.conj_ofReal]
    norm_num [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) * hc_sq
  have hmSym_eq (i j : Fin 3) :
      mSym (projMomentMap x) i j =
        (1 / 2 : ℝ) * (M i 0 0 * M j 0 0 + M i 0 1 * M j 0 1 +
          M i 1 0 * M j 1 0 + M i 1 1 * M j 1 1) := by
    have hd (k : Fin 3) :
        (1 / 2 : ℝ) * (M k 0 0 * M k 0 0 + M k 0 1 * M k 0 1 +
          M k 1 0 * M k 1 0 + M k 1 1 * M k 1 1) = (1 / 2 : ℝ) * (M k 0 0 + M k 1 1) := by
      have h0 := hidem k 0 0; have h1 := hidem k 1 1
      simp only [Fin.sum_univ_two, Fin.isValue] at h0 h1
      dsimp [M]; nlinarith [hsym k 0 1]
    have hm0 : projMomentMap x 0 = (1 / 2 : ℝ) * (M 0 0 0 + M 0 1 1) := by
      simp [projMomentMap, projMomentPoly, M]
    have hm1 : projMomentMap x 1 = (1 / 2 : ℝ) * (M 1 0 0 + M 1 1 1) := by
      simp [projMomentMap, projMomentPoly, (by decide : (1 : Fin 6) ≠ 0), M]
    have hm2 : projMomentMap x 2 = (1 / 2 : ℝ) * (M 2 0 0 + M 2 1 1) := by
      simp [projMomentMap, projMomentPoly, (by decide : (2 : Fin 6) ≠ 0),
        (by decide : (2 : Fin 6) ≠ 1), M]
    have hm01 : projMomentMap x 3 = (1 / 2 : ℝ) *
        (x (0, 0, 0) * x (1, 0, 0) + x (0, 0, 1) * x (1, 1, 0) +
          x (0, 1, 0) * x (1, 0, 1) + x (0, 1, 1) * x (1, 1, 1)) := by
      simp [projMomentMap, projMomentPoly, Fin.sum_univ_two, (by decide : (3 : Fin 6) ≠ 0),
        (by decide : (3 : Fin 6) ≠ 1), (by decide : (3 : Fin 6) ≠ 2)]; ring
    have hm02 : projMomentMap x 4 = (1 / 2 : ℝ) *
        (x (0, 0, 0) * x (2, 0, 0) + x (0, 0, 1) * x (2, 1, 0) +
          x (0, 1, 0) * x (2, 0, 1) + x (0, 1, 1) * x (2, 1, 1)) := by
      simp [projMomentMap, projMomentPoly, Fin.sum_univ_two, (by decide : (4 : Fin 6) ≠ 0),
        (by decide : (4 : Fin 6) ≠ 1), (by decide : (4 : Fin 6) ≠ 2),
        (by decide : (4 : Fin 6) ≠ 3)]; ring
    have hm12 : projMomentMap x 5 = (1 / 2 : ℝ) *
        (x (1, 0, 0) * x (2, 0, 0) + x (1, 0, 1) * x (2, 1, 0) +
          x (1, 1, 0) * x (2, 0, 1) + x (1, 1, 1) * x (2, 1, 1)) := by
      simp [projMomentMap, projMomentPoly, Fin.sum_univ_two, (by decide : (5 : Fin 6) ≠ 0),
        (by decide : (5 : Fin 6) ≠ 1), (by decide : (5 : Fin 6) ≠ 2),
        (by decide : (5 : Fin 6) ≠ 3), (by decide : (5 : Fin 6) ≠ 4)]; ring
    have h01' : x (0, 1, 0) = x (0, 0, 1) := hsym 0 1 0
    have h11' : x (1, 1, 0) = x (1, 0, 1) := hsym 1 1 0
    have h21' : x (2, 1, 0) = x (2, 0, 1) := hsym 2 1 0
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, mSym, diagMoment]
    · simp only [↓reduceIte]; rw [hm0, ← hd 0]
    · simp only [(by decide : (0 : Fin 3) ≠ 1), ↓reduceIte]
      rw [hm01]; dsimp [M]; rw [h01', h11']
    · simp only [(by decide : (0 : Fin 3) ≠ 2), ↓reduceIte]
      rw [hm02]; dsimp [M]; rw [h01', h21']
    · simp only [(by decide : (1 : Fin 3) ≠ 0), ↓reduceIte]
      rw [hm01]; dsimp [M]; rw [h01', h11']; ring
    · simp only [(by decide : ¬((1 : Fin 3) = 0)), ↓reduceIte]
      rw [hm1, ← hd 1]
    · simp only [(by decide : (1 : Fin 3) ≠ 2), ↓reduceIte]
      rw [hm12]; dsimp [M]; rw [h11', h21']
    · simp only [(by decide : (2 : Fin 3) ≠ 0), ↓reduceIte]
      rw [hm02]; dsimp [M]; rw [h01', h21']; ring
    · simp only [(by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
      rw [hm12]; dsimp [M]; rw [h11', h21']; ring
    · simp only [(by decide : ¬((2 : Fin 3) = 0)), (by decide : ¬((2 : Fin 3) = 1)), ↓reduceIte]
      rw [hm2, ← hd 2]
  have hdiag_eq (k : Fin 3) :
      diagMoment (projMomentMap x) k = (1 / 2 : ℝ) * (M k 0 0 + M k 1 1) := by
    fin_cases k <;> simp [diagMoment, projMomentMap, projMomentPoly, M]
  refine ⟨2, 2, by omega, by omega, E, E, Φ₂, hPVM, hPVM, hΦ_norm, ?_⟩
  ext i j a b; rw [pvmCorrelationTable_apply]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one, ↓reduceIte, E, Q,
      hsub_clm, hinner_mat, syncFromMoments, hdiag_eq, hmSym_eq, subM, idM, h10] <;> ring

private def M_conv : Set (Fin 6 → ℝ) := convexHull ℝ (S₁ ∪ S₂)

private lemma isCompact_M_conv : IsCompact M_conv :=
  ((Set.finite_range detMomentVec).isCompact.union isCompact_S₂).convexHull

private lemma isSemialgebraic_M_conv : TauCeti.IsSemialgebraic M_conv := by
  classical
  have hU : TauCeti.IsSemialgebraic (S₁ ∪ S₂) :=
    (Set.finite_range detMomentVec).isSemialgebraic.union isSemialgebraic_S₂
  let σ := Fin 7 ⊕ (Fin 7 × Fin 6)
  let K : Set (σ → ℝ) :=
    (⋂ k : Fin 7, {y | 0 ≤ MvPolynomial.eval y (MvPolynomial.X (Sum.inl k))}) ∩
    {y | MvPolynomial.eval y (∑ k : Fin 7, MvPolynomial.X (Sum.inl k)) =
      MvPolynomial.eval y 1} ∩
    (⋂ k : Fin 7, (fun y : σ → ℝ ↦ y ∘ (fun j : Fin 6 ↦ Sum.inr (k, j))) ⁻¹' (S₁ ∪ S₂))
  have hK : TauCeti.IsSemialgebraic K :=
    ((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
      (TauCeti.isSemialgebraic_eval_eq _ _)).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ hU.preimage_comp _)
  let p : Fin 6 → MvPolynomial σ ℝ := fun j ↦
    ∑ k : Fin 7, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr (k, j))
  suffices M_conv = (fun y j ↦ MvPolynomial.eval y (p j)) '' K from this ▸ hK.image_eval p
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hv
    obtain ⟨i₀⟩ : Nonempty ι := by by_contra h; simp [not_nonempty_iff.1 h] at hw₁
    have hcard : Fintype.card ι ≤ Fintype.card (Fin 7) := by
      have hfr : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
      simpa [hfr] using
        hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    let w' : Fin 7 → ℝ := Function.extend g w (0 : Fin 7 → ℝ)
    let z' : Fin 7 → Fin 6 → ℝ := Function.extend g z (fun _ ↦ z i₀)
    refine ⟨Sum.elim w' (fun kj ↦ z' kj.1 kj.2), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [mem_iInter, mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inl]; intro k
      by_cases hk : ∃ i, g i = k
      · obtain ⟨i, rfl⟩ := hk; simpa [w', g.injective.extend_apply] using (hw₀ i).le
      · simp [w', Function.extend_apply' w (0 : Fin 7 → ℝ) k hk]
    · simp only [mem_ofPred_eq, map_sum, MvPolynomial.eval_X, map_one, Sum.elim_inl]; rw [← hw₁]
      exact (Fintype.sum_of_injective g g.injective w w'
        (fun k hk ↦ Function.extend_apply' w (0 : Fin 7 → ℝ) k hk)
        fun i ↦ (g.injective.extend_apply w (0 : Fin 7 → ℝ) i).symm).symm
    · simp only [mem_iInter, mem_preimage]; intro k
      change z' k ∈ S₁ ∪ S₂
      by_cases hk : ∃ i, g i = k
      · obtain ⟨i, rfl⟩ := hk; simpa [z', g.injective.extend_apply] using hzs (mem_range_self i)
      · simpa [z', Function.extend_apply' _ _ _ hk] using hzs (mem_range_self i₀)
    · ext j
      simp only [p, map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (Fintype.sum_of_injective g g.injective (fun i ↦ w i * z i j)
        (fun k ↦ w' k * z' k j)
        (fun k hk ↦ by simp [w', Function.extend_apply' w (0 : Fin 7 → ℝ) k hk])
        fun i ↦ by simp [w', z', g.injective.extend_apply]).symm
  · rintro _ ⟨y, ⟨⟨hy₀, hy₁⟩, hys⟩, rfl⟩
    simp only [mem_iInter, mem_ofPred_eq, MvPolynomial.eval_X, map_sum, map_one,
      mem_preimage] at hy₀ hy₁ hys
    have heq : (fun j : Fin 6 ↦ MvPolynomial.eval y (p j)) =
        ∑ k : Fin 7, y (Sum.inl k) • (fun j : Fin 6 ↦ y (Sum.inr (k, j))) := by
      ext j; simp [p]
    dsimp only; rw [heq]
    exact (convex_convexHull ℝ (S₁ ∪ S₂)).sum_mem (fun k _ ↦ hy₀ k) hy₁
      fun k _ ↦ subset_convexHull ℝ _ (hys k)

private lemma isSemialgebraicBehaviorSet_image_M_conv :
    IsSemialgebraicBehaviorSet (syncFromMoments '' M_conv) := by
  let diagP (i : Fin 3) : MvPolynomial (Fin 6) ℝ :=
    if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else MvPolynomial.X 2
  let mP (i j : Fin 3) : MvPolynomial (Fin 6) ℝ :=
    if i = j then diagP i
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then MvPolynomial.X 3
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then MvPolynomial.X 4
    else MvPolynomial.X 5
  let qPoly (q : Fin 3 × Fin 3 × Output2 × Output2) : MvPolynomial (Fin 6) ℝ :=
    if q.2.2.1 = 1 then (if q.2.2.2 = 1 then mP q.1 q.2.1 else diagP q.1 - mP q.1 q.2.1)
    else (if q.2.2.2 = 1 then diagP q.2.1 - mP q.1 q.2.1 else
      1 - diagP q.1 - diagP q.2.1 + mP q.1 q.2.1)
  rw [isSemialgebraicBehaviorSet_def]
  have heq : behaviorFlattenEquiv (Fin 3) (Fin 3) Output2 Output2 '' (syncFromMoments '' M_conv) =
      (fun v q ↦ MvPolynomial.eval v (qPoly q)) '' M_conv := by
    ext w; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    have hfun : behaviorFlattenEquiv (Fin 3) (Fin 3) Output2 Output2 (syncFromMoments v) =
        fun q ↦ MvPolynomial.eval v (qPoly q) := by
      ext ⟨i, j, a, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [behaviorFlattenEquiv_apply, syncFromMoments, diagMoment, mSym, qPoly, diagP, mP]
    rw [hfun]
  rw [heq]; exact isSemialgebraic_M_conv.image_eval qPoly

private lemma image_M_conv_subset_sync_cQ :
    syncFromMoments '' M_conv ⊆
      SynchronousCorrelations (FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_synchronousCorrelations_iff]
  refine ⟨?_, isSynchronous_syncFromMoments v⟩
  obtain ⟨ι, _, w, z, hw₀, hw₁, hzs, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hv
  rw [syncFromMoments_sum Finset.univ w z hw₁]
  refine (convex_finiteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2).sum_mem
    (fun k _ ↦ hw₀ k) hw₁ fun k _ ↦ ?_
  rcases hzs k with hk | hk
  · exact syncFromMoments_mem_cQ_of_mem_S₁ hk
  · exact syncFromMoments_mem_cQ_of_mem_S₂ hk

/-! ### Hahn–Banach Separation and Synchronous Collapse -/

private lemma eval_L_six (L : (Fin 6 → ℝ) →L[ℝ] ℝ) (v : Fin 6 → ℝ) :
    L v = L (Pi.single 0 1) * v 0 + L (Pi.single 1 1) * v 1 + L (Pi.single 2 1) * v 2 +
      L (Pi.single 3 1) * v 3 + L (Pi.single 4 1) * v 4 + L (Pi.single 5 1) * v 5 := by
  have hv : v = ∑ k : Fin 6, v k • Pi.single k 1 := by
    ext k; fin_cases k <;> simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; simp only [Fin.sum_univ_six, map_smul, smul_eq_mul]; ring

private lemma s2_interior_bound (L : (Fin 6 → ℝ) →L[ℝ] ℝ) {s : ℝ}
    (hs : ∀ v ∈ M_conv, L v < s) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let α₀ := L (Pi.single 0 1); let α₁ := L (Pi.single 1 1); let α₂ := L (Pi.single 2 1)
    let β₀₁ := L (Pi.single 3 1); let β₀₂ := L (Pi.single 4 1); let β₁₂ := L (Pi.single 5 1)
    let a := (β₀₂ + β₁₂) / 2; let b := (β₀₂ - β₁₂) / 2; let c := α₂ + a
    (α₀ + α₁ + β₀₁) / 2 - β₀₁ / 2 * z + envP c a b z ≤ s := by
  intro α₀ α₁ α₂ β₀₁ β₀₂ β₁₂ a b c
  obtain ⟨hz0, hz1⟩ := hz
  set r := envR a b z
  let t := Real.sqrt (z * (1 - z))
  have ht_sq : t ^ 2 = z * (1 - z) := Real.sq_sqrt (mul_nonneg hz0 (by linarith))
  have hr_nn : 0 ≤ a ^ 2 * (1 - z) + b ^ 2 * z :=
    add_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (mul_nonneg (sq_nonneg b) hz0)
  have hr_sq : r ^ 2 = a ^ 2 * (1 - z) + b ^ 2 * z := by
    dsimp [r]; rw [envR_def, max_eq_right hr_nn, Real.sq_sqrt hr_nn]
  let xp := a * (1 - z) + b * z; let yp := (a - b) * t
  have hxy_sq : xp ^ 2 + yp ^ 2 = r ^ 2 := by dsimp [xp, yp]; rw [mul_pow, ht_sq, hr_sq]; ring
  let P0 (r' s' : Fin 2) : ℝ := if r' = 0 ∧ s' = 0 then 1 else 0
  let P1 (r' s' : Fin 2) : ℝ :=
    if r' = 0 then (if s' = 0 then 1 - z else t) else (if s' = 0 then t else z)
  let P2 (r' s' : Fin 2) : ℝ :=
    if r ≤ c then (if r' = s' then 1 else 0)
    else if c ≤ -r then 0
    else if r' = 0 then (if s' = 0 then (1 + xp / r) / 2 else yp / (2 * r))
    else (if s' = 0 then yp / (2 * r) else (1 - xp / r) / 2)
  let param : (Fin 3 × Fin 2 × Fin 2) → ℝ := fun q ↦
    if q.1 = 0 then P0 q.2.1 q.2.2 else if q.1 = 1 then P1 q.2.1 q.2.2 else P2 q.2.1 q.2.2
  have hparam : param ∈ RealProjParam := by
    refine ⟨fun i r' s' ↦ ?_, fun i r' s' ↦ ?_⟩
    · fin_cases i <;> fin_cases r' <;> fin_cases s' <;> simp [param, P0, P1, P2]
    · fin_cases i
      · fin_cases r' <;> fin_cases s' <;> simp [param, P0]
      · fin_cases r' <;> fin_cases s' <;>
          simp only [param, P1, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            (by decide : (1 : Fin 2) ≠ 0), (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte,
            Fin.sum_univ_two] <;>
          nlinarith [ht_sq]
      · by_cases h1 : r ≤ c
        · fin_cases r' <;> fin_cases s' <;> simp [param, P2, h1]
        · by_cases h2 : c ≤ -r
          · fin_cases r' <;> fin_cases s' <;> simp [param, P2, h1, h2]
          · push Not at h1 h2
            have hr_ne : r ≠ 0 := ne_of_gt (by linarith : 0 < r)
            fin_cases r' <;> fin_cases s' <;>
              simp only [param, P2, not_le.mpr h1, not_le.mpr h2, ↓reduceIte, Fin.zero_eta,
                Fin.mk_one, Fin.reduceFinMk, Fin.isValue, (by decide : (1 : Fin 2) ≠ 0),
                (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), Fin.sum_univ_two] <;>
              (field_simp [hr_ne]; nlinarith [hxy_sq])
  have hL_lt := hs _ (subset_convexHull ℝ _ (Or.inr ⟨param, hparam, rfl⟩))
  rw [eval_L_six L] at hL_lt
  change α₀ * projMomentMap param 0 + α₁ * projMomentMap param 1 + α₂ * projMomentMap param 2 +
      β₀₁ * projMomentMap param 3 + β₀₂ * projMomentMap param 4 + β₁₂ * projMomentMap param 5 < s
    at hL_lt
  have hm0 : projMomentMap param 0 = 1 / 2 := by simp [projMomentMap, projMomentPoly, param, P0]
  have hm1 : projMomentMap param 1 = 1 / 2 := by simp [projMomentMap, projMomentPoly, param, P1]
  have hm3 : projMomentMap param 3 = (1 - z) / 2 := by
    simp [projMomentMap, projMomentPoly, Fin.sum_univ_two, param, P0, P1,
      (by decide : (3 : Fin 6) ≠ 0), (by decide : (3 : Fin 6) ≠ 1), (by decide : (3 : Fin 6) ≠ 2)]
    ring
  have hm245 : α₂ * projMomentMap param 2 + β₀₂ * projMomentMap param 4 +
      β₁₂ * projMomentMap param 5 = envP c a b z := by
    have h2 : projMomentMap param 2 = (1 / 2) * (P2 0 0 + P2 1 1) := by
      simp [projMomentMap, projMomentPoly, param,
        (by decide : (2 : Fin 6) ≠ 0), (by decide : (2 : Fin 6) ≠ 1)]
    have h4 : projMomentMap param 4 = (1 / 2) * P2 0 0 := by
      simp [projMomentMap, projMomentPoly, Fin.sum_univ_two, param, P0,
        (by decide : (4 : Fin 6) ≠ 0), (by decide : (4 : Fin 6) ≠ 1),
        (by decide : (4 : Fin 6) ≠ 2), (by decide : (4 : Fin 6) ≠ 3)]
    have h5 : projMomentMap param 5 =
        (1 / 2) * ((1 - z) * P2 0 0 + t * P2 1 0 + t * P2 0 1 + z * P2 1 1) := by
      simp [projMomentMap, projMomentPoly, Fin.sum_univ_two, param, P1,
        (by decide : (5 : Fin 6) ≠ 0), (by decide : (5 : Fin 6) ≠ 1),
        (by decide : (5 : Fin 6) ≠ 2), (by decide : (5 : Fin 6) ≠ 3),
        (by decide : (5 : Fin 6) ≠ 4)]
      ring
    rw [h2, h4, h5, envP_def, envU_def]; change _ = (max |c| r + c) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; rw [envR_def]; exact Real.sqrt_nonneg _
    by_cases hc1 : r ≤ c
    · rw [abs_of_nonneg (hr0.trans hc1), max_eq_left hc1]
      simp [P2, hc1]; dsimp [c, a]; ring
    · by_cases hc2 : c ≤ -r
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; simp [P2, hc1, hc2]
      · push Not at hc1 hc2
        have hr_ne : r ≠ 0 := ne_of_gt (by linarith : 0 < r)
        rw [max_eq_right (abs_le.mpr ⟨by linarith, hc1.le⟩)]
        dsimp [P2]
        simp only [not_le.mpr hc1, not_le.mpr hc2, ↓reduceIte]
        have hcomb : β₀₂ * xp + β₁₂ * ((1 - 2 * z) * xp + 2 * t * yp) = 2 * r ^ 2 := by
          dsimp [xp, yp, a, b] at hr_sq ⊢
          rw [hr_sq]
          calc β₀₂ * ((β₀₂ + β₁₂) / 2 * (1 - z) + (β₀₂ - β₁₂) / 2 * z) +
                β₁₂ * ((1 - 2 * z) * ((β₀₂ + β₁₂) / 2 * (1 - z) + (β₀₂ - β₁₂) / 2 * z) +
                  2 * t * (((β₀₂ + β₁₂) / 2 - (β₀₂ - β₁₂) / 2) * t))
              = β₀₂ * ((β₀₂ + β₁₂) / 2 * (1 - z) + (β₀₂ - β₁₂) / 2 * z) +
                  β₁₂ * ((1 - 2 * z) * ((β₀₂ + β₁₂) / 2 * (1 - z) + (β₀₂ - β₁₂) / 2 * z) +
                    2 * t ^ 2 * β₁₂) := by ring
            _ = 2 * (((β₀₂ + β₁₂) / 2) ^ 2 * (1 - z) + ((β₀₂ - β₁₂) / 2) ^ 2 * z) := by
                  rw [ht_sq]; ring
        have hc_sum : c = α₂ + (β₀₂ + β₁₂) / 2 := rfl
        rw [hc_sum]
        calc α₂ * (1 / 2 * ((1 + xp / r) / 2 + (1 - xp / r) / 2)) +
              β₀₂ * (1 / 2 * ((1 + xp / r) / 2)) +
              β₁₂ * (1 / 2 * ((1 - z) * ((1 + xp / r) / 2) + t * (yp / (2 * r)) +
                t * (yp / (2 * r)) + z * ((1 - xp / r) / 2)))
            = α₂ / 2 + (β₀₂ + β₁₂) / 4 +
                (β₀₂ * xp + β₁₂ * ((1 - 2 * z) * xp + 2 * t * yp)) / (4 * r) := by ring
          _ = α₂ / 2 + (β₀₂ + β₁₂) / 4 + (2 * r ^ 2) / (4 * r) := by rw [hcomb]
          _ = (r + (α₂ + (β₀₂ + β₁₂) / 2)) / 2 := by field_simp [hr_ne]; ring
  rw [hm0, hm1, hm3] at hL_lt; linarith

private lemma sync_cqc_three_moments
    {p : BipartiteCorrelation (Fin 3) (Fin 3) Output2 Output2}
    (hp : p ∈
      SynchronousCorrelations (CommutingOperatorCorrelations (Fin 3) (Fin 3) Output2 Output2)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A B : Fin 3 → H →L[ℂ] H) (ψ : H) (v₀ : Fin 6 → ℝ),
      ‖ψ‖ = 1 ∧ (∀ i, IsStarProjection (A i)) ∧ (∀ j, IsStarProjection (B j)) ∧
      (∀ i j, A i * B j = B j * A i) ∧ (∀ i, A i ψ = B i ψ) ∧
      p = syncFromMoments v₀ ∧
      v₀ 0 = (⟪ψ, A 0 ψ⟫_ℂ).re ∧ v₀ 1 = (⟪ψ, A 1 ψ⟫_ℂ).re ∧ v₀ 2 = (⟪ψ, A 2 ψ⟫_ℂ).re ∧
      v₀ 3 = (⟪ψ, (A 0 * A 1) ψ⟫_ℂ).re ∧ v₀ 4 = (⟪ψ, (A 0 * A 2) ψ⟫_ℂ).re ∧
      v₀ 5 = (⟪ψ, (A 1 * A 2) ψ⟫_ℂ).re := by
  rw [mem_synchronousCorrelations_iff] at hp
  obtain ⟨H, _, _, _, A, B, ψ, hψ, hA, hB, hcomm, hp_eq⟩ :=
    exists_commuting_projection_repr_of_mem_cqc hp.1
  have hsync := isSynchronous_binary_iff.mp hp.2
  have hAB_ψ (i : Fin 3) : A i ψ = B i ψ := by
    have h10 := (hsync i).1; have h01 := (hsync i).2
    rw [hp_eq i i 1 0] at h10; rw [hp_eq i i 0 1] at h01
    simp only [Fin.isValue, ↓reduceIte, Fin.zero_ne_one] at h10 h01
    have hsq : ‖(A i - B i) ψ‖ ^ 2 = 0 := by
      have hid : (A i - B i) * (A i - B i) = A i * (1 - B i) + (1 - A i) * B i := by
        calc (A i - B i) * (A i - B i)
            = A i * A i - A i * B i - B i * A i + B i * B i := by noncomm_ring
          _ = A i - A i * B i - A i * B i + B i := by
              rw [(hA i).isIdempotentElem.eq, (hB i).isIdempotentElem.eq, hcomm i i]
          _ = A i * (1 - B i) + (1 - A i) * B i := by noncomm_ring
      have hsa : IsSelfAdjoint (A i - B i) := (hA i).isSelfAdjoint.sub (hB i).isSelfAdjoint
      have hin : ⟪(A i - B i) ψ, (A i - B i) ψ⟫_ℂ =
          ⟪ψ, (A i * (1 - B i) + (1 - A i) * B i) ψ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
        exact congrArg (⟪ψ, ·⟫_ℂ) (DFunLike.congr_fun hid ψ)
      have hre := congrArg Complex.re hin
      rw [inner_self_re, add_apply, inner_add_right, Complex.add_re] at hre; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let d_val (i : Fin 3) : ℝ := (⟪ψ, A i ψ⟫_ℂ).re
  let m_val (i j : Fin 3) : ℝ := (⟪ψ, (A i * A j) ψ⟫_ℂ).re
  let v₀ : Fin 6 → ℝ := fun k ↦
    if k = 0 then d_val 0 else if k = 1 then d_val 1 else if k = 2 then d_val 2
    else if k = 3 then m_val 0 1 else if k = 4 then m_val 0 2 else m_val 1 2
  have hm_symm (i j : Fin 3) : m_val i j = m_val j i := by
    dsimp [m_val]
    have hc : ⟪ψ, (A j * A i) ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, (A i * A j) ψ⟫_ℂ := by
      rw [inner_conj_symm]
      calc ⟪ψ, (A j * A i) ψ⟫_ℂ
          = ⟪ψ, A j (A i ψ)⟫_ℂ := rfl
        _ = ⟪ψ, (A j).adjoint (A i ψ)⟫_ℂ := by rw [(hA j).isSelfAdjoint.adjoint_eq]
        _ = ⟪A j ψ, A i ψ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (A j) ψ (A i ψ)
        _ = ⟪A j ψ, (A i).adjoint ψ⟫_ℂ := by rw [(hA i).isSelfAdjoint.adjoint_eq]
        _ = ⟪A i (A j ψ), ψ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (A i) (A j ψ) ψ
        _ = ⟪(A i * A j) ψ, ψ⟫_ℂ := rfl
    rw [hc, Complex.conj_re]
  have hm_diag (i : Fin 3) : m_val i i = d_val i := by
    dsimp [m_val, d_val]; rw [(hA i).isIdempotentElem.eq]
  have hm_eq (i j : Fin 3) : (⟪ψ, (A i * B j) ψ⟫_ℂ).re = mSym v₀ i j := by
    have hAB : (A i * B j) ψ = (A i * A j) ψ := by
      change A i (B j ψ) = A i (A j ψ); rw [hAB_ψ j]
    rw [hAB]
    change m_val i j = mSym v₀ i j
    fin_cases i <;> fin_cases j
    · simp [mSym, diagMoment, v₀, hm_diag]
    · simp [mSym, v₀]
    · simp [mSym, v₀]
    · exact (hm_symm 1 0).trans (by simp [mSym, v₀])
    · simp [mSym, diagMoment, v₀, hm_diag]
    · simp [mSym, v₀]
    · exact (hm_symm 2 0).trans (by simp [mSym, v₀])
    · exact (hm_symm 2 1).trans (by simp [mSym, v₀])
    · simp [mSym, diagMoment, v₀, hm_diag]
  have hdiag_v₀ (i : Fin 3) : diagMoment v₀ i = (⟪ψ, A i ψ⟫_ℂ).re := by
    fin_cases i <;> simp [diagMoment, v₀, d_val]
  have h11 : (⟪ψ, ψ⟫_ℂ).re = 1 := by rw [inner_self_re, hψ, one_pow]
  have hp_v₀ : p = syncFromMoments v₀ := by
    ext i j a b; rw [hp_eq i j a b]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
        syncFromMoments, hdiag_v₀, ← hm_eq i j, mul_sub, sub_mul, one_mul, mul_one,
        sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, h11, ← hAB_ψ j]
    · ring
  exact ⟨H, inferInstance, inferInstance, inferInstance, A, B, ψ, v₀, hψ, hA, hB, hcomm,
    hAB_ψ, hp_v₀, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma envelope_upper_W_le_re
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : Fin 3 → H →L[ℂ] H) (ψ : H)
    (hA : ∀ i, IsStarProjection (A i)) (hB : ∀ j, IsStarProjection (B j))
    (hcomm : ∀ i j, A i * B j = B j * A i) (hAB_ψ : ∀ i, A i ψ = B i ψ)
    (α₂ β₀₂ β₁₂ : ℝ) :
    let D := A 0 - A 1; let K := A 0 + A 1 - 1; let Z := D * D
    let a := (β₀₂ + β₁₂) / 2; let b := (β₀₂ - β₁₂) / 2; let c := α₂ + a
    let X := a • K + b • D
    let W := α₂ • 1 + β₀₂ • A 0 + β₁₂ • A 1
    let M_pos := cfc (envP c a b) Z + cfc (envQ c a b) Z * X
    (⟪ψ, (W * A 2) ψ⟫_ℂ).re ≤ (⟪ψ, M_pos ψ⟫_ℂ).re := by
  intro D K Z a b c X W M_pos
  obtain ⟨_, _, hZ_sa, _, _, _, _, _, _, _⟩ := two_proj_identities (hA 0) (hA 1)
  have hcomm_sub {P Q : H →L[ℂ] H} (hc : P * Q = Q * P) : P * (1 - Q) = (1 - Q) * P :=
    (Commute.sub_right (Commute.one_right P) hc).eq
  have hM_pos_nn : 0 ≤ M_pos := envelope_nonneg (hA 0) (hA 1) c a b
  have hM_sub_nn : W ≤ M_pos := by
    rw [← sub_nonneg]
    have hneg := envelope_nonneg (hA 0) (hA 1) (-c) (-a) (-b)
    have hR_neg (z : ℝ) : envR (-a) (-b) z = envR a b z := by rw [envR_def, envR_def]; ring_nf
    have hU_neg (z : ℝ) : envU (-c) (-a) (-b) z = envU c a b z := by
      rw [envU_def, envU_def, abs_neg, hR_neg]
    have hV_neg (z : ℝ) : envV (-c) (-a) (-b) z = -envV c a b z := by
      rw [envV_def, envV_def, hU_neg]
      by_cases hc : c = 0
      · simp [hc]
      · simp [hc, neg_div]
    have hP_eq : cfc (envP (-c) (-a) (-b)) Z = cfc (envP c a b) Z - c • 1 := by
      rw [← cfc_const_c c hZ_sa, ← cfc_sub_c Z (continuous_envP c a b) continuous_const]
      exact cfc_congr fun z _ ↦ by rw [envP_def, envP_def, hU_neg]; ring
    have hQ_eq : cfc (envQ (-c) (-a) (-b)) Z * ((-a) • K + (-b) • D) =
        cfc (envQ c a b) Z * X - X := by
      have hX_neg : (-a) • K + (-b) • D = -X := by
        dsimp [X]; ext1 φ; simp only [add_apply, neg_apply, smul_apply]; module
      have hq1 : -(cfc (envQ (-c) (-a) (-b)) Z) = cfc (envQ c a b) Z - 1 := by
        rw [← neg_one_smul ℝ (cfc (envQ (-c) (-a) (-b)) Z),
          ← cfc_smul_c (-1) Z (continuous_envQ (-c) (-a) (-b)),
          ← one_smul ℝ (1 : H →L[ℂ] H), ← cfc_const_c 1 hZ_sa,
          ← cfc_sub_c Z (continuous_envQ c a b) continuous_const]
        exact cfc_congr fun z _ ↦ by rw [envQ_def, envQ_def, hV_neg]; ring
      rw [hX_neg, mul_neg, ← neg_mul, hq1, sub_mul, one_mul]
    have hW_eq : W = c • 1 + X := by
      dsimp [W, X, c, a, b, K, D]
      ext1 φ; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]; module
    have hdiff : M_pos - W =
        cfc (envP (-c) (-a) (-b)) Z + cfc (envQ (-c) (-a) (-b)) Z * ((-a) • K + (-b) • D) := by
      rw [hP_eq, hQ_eq, hW_eq]; dsimp [M_pos]; abel
    rwa [hdiff]
  have hc02 : Commute (A 0) (B 2) := hcomm 0 2
  have hc12 : Commute (A 1) (B 2) := hcomm 1 2
  have hDB2 : Commute D (B 2) := hc02.sub_left hc12
  have hKB2 : Commute K (B 2) := (hc02.add_left hc12).sub_left (Commute.one_left (B 2))
  have hZB2 : Commute Z (B 2) := hDB2.mul_left hDB2
  have hWB2 : Commute W (B 2) :=
    (((Commute.one_left (B 2)).smul_left α₂).add_left (hc02.smul_left β₀₂)).add_left
      (hc12.smul_left β₁₂)
  have hMB2 : Commute M_pos (B 2) :=
    (hZB2.cfc_real _).add_left
      ((hZB2.cfc_real _).mul_left ((hKB2.smul_left a).add_left (hDB2.smul_left b)))
  have hstep1 : ⟪ψ, (W * A 2) ψ⟫_ℂ = ⟪B 2 ψ, W (B 2 ψ)⟫_ℂ := by
    change ⟪ψ, W (A 2 ψ)⟫_ℂ = _
    rw [hAB_ψ 2]
    symm
    rw [← ContinuousLinearMap.adjoint_inner_right, (hB 2).isSelfAdjoint.adjoint_eq]
    change ⟪ψ, (B 2 * W * B 2) ψ⟫_ℂ = ⟪ψ, (W * B 2) ψ⟫_ℂ
    rw [← hWB2.eq, mul_assoc, (hB 2).isIdempotentElem.eq]
  have hcomp_nn := (nonneg_clm_iff_re hM_pos_nn.isSelfAdjoint).mp hM_pos_nn ((1 - B 2) ψ)
  have hid : (1 - B 2) * M_pos * (1 - B 2) = M_pos - B 2 * M_pos * B 2 := by
    have h1 : M_pos * (1 - B 2) = (1 - B 2) * M_pos := hcomm_sub hMB2.eq
    calc (1 - B 2) * M_pos * (1 - B 2)
        = M_pos * ((1 - B 2) * (1 - B 2)) := by rw [← h1, mul_assoc]
      _ = M_pos * (1 - B 2) := by rw [(hB 2).one_sub.isIdempotentElem.eq]
      _ = M_pos - M_pos * B 2 := by rw [mul_sub, mul_one]
      _ = M_pos - (M_pos * B 2) * B 2 := by rw [mul_assoc, (hB 2).isIdempotentElem.eq]
      _ = M_pos - B 2 * M_pos * B 2 := by rw [hMB2.eq]
  have hin1 : ⟪(1 - B 2) ψ, M_pos ((1 - B 2) ψ)⟫_ℂ =
      ⟪ψ, M_pos ψ⟫_ℂ - ⟪B 2 ψ, M_pos (B 2 ψ)⟫_ℂ := by
    have hL : ⟪(1 - B 2) ψ, M_pos ((1 - B 2) ψ)⟫_ℂ =
        ⟪ψ, ((1 - B 2) * M_pos * (1 - B 2)) ψ⟫_ℂ := by
      symm
      change ⟪ψ, (1 - B 2) (M_pos ((1 - B 2) ψ))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, (hB 2).one_sub.isSelfAdjoint.adjoint_eq]
    have hR : ⟪B 2 ψ, M_pos (B 2 ψ)⟫_ℂ = ⟪ψ, (B 2 * M_pos * B 2) ψ⟫_ℂ := by
      symm
      change ⟪ψ, B 2 (M_pos (B 2 ψ))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, (hB 2).isSelfAdjoint.adjoint_eq]
    rw [hL, hR, hid, sub_apply, inner_sub_right]
  have hre := congrArg Complex.re hin1; rw [Complex.sub_re] at hre
  rw [hstep1]; linarith [le_clm_re hM_sub_nn (B 2 ψ)]

private lemma envelope_endpoint_bounds (L : (Fin 6 → ℝ) →L[ℝ] ℝ) (s : ℝ)
    (hs_mem : ∀ v ∈ M_conv, L v < s) :
    let α₀ := L (Pi.single 0 1); let α₁ := L (Pi.single 1 1); let α₂ := L (Pi.single 2 1)
    let β₀₁ := L (Pi.single 3 1); let β₀₂ := L (Pi.single 4 1); let β₁₂ := L (Pi.single 5 1)
    let a := (β₀₂ + β₁₂) / 2; let b := (β₀₂ - β₁₂) / 2; let c := α₂ + a
    let h_fn (z : ℝ) : ℝ := (α₀ + α₁ + β₀₁) / 2 - β₀₁ / 2 * z + envP c a b z
    let γ_K : ℝ := (α₀ + α₁ + β₀₁) / 2 + a * envQ c a b 0
    let γ_D : ℝ := (α₀ - α₁) / 2 + b * envQ c a b 1
    h_fn 0 + |γ_K| ≤ s ∧ h_fn 1 + |γ_D| ≤ s := by
  intro α₀ α₁ α₂ β₀₁ β₀₂ β₁₂ a b c h_fn γ_K γ_D
  have hS₁_le (b0 b1 b2 : Bool) :
      α₀ * (if b0 then 1 else 0) + α₁ * (if b1 then 1 else 0) + α₂ * (if b2 then 1 else 0) +
        β₀₁ * ((if b0 then 1 else 0) * (if b1 then 1 else 0)) +
        β₀₂ * ((if b0 then 1 else 0) * (if b2 then 1 else 0)) +
        β₁₂ * ((if b1 then 1 else 0) * (if b2 then 1 else 0)) ≤ s := by
    let sb : Fin 3 → Bool := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else b2
    have hmem : detMomentVec sb ∈ M_conv := subset_convexHull ℝ _ (Or.inl ⟨sb, rfl⟩)
    have hle := (hs_mem _ hmem).le
    rw [eval_L_six L] at hle
    simpa [detMomentVec, sb] using hle
  have hr0 : envR a b 0 = |a| := by
    rw [envR_def]; simp [max_eq_right (sq_nonneg a), Real.sqrt_sq_eq_abs]
  have hr1 : envR a b 1 = |b| := by
    rw [envR_def]; simp [max_eq_right (sq_nonneg b), Real.sqrt_sq_eq_abs]
  refine ⟨?_, ?_⟩
  · have hp1 : h_fn 0 + γ_K = α₀ + α₁ + β₀₁ + max (α₂ + β₀₂ + β₁₂) 0 := by
      have hid := endpoint_max_id c a
      have hca : c + a = α₂ + β₀₂ + β₁₂ := by dsimp [c, a]; ring
      rw [hca] at hid
      dsimp [h_fn, γ_K]; rw [envP_def, envQ_def, envV_def, envU_def, hr0]
      linarith [hid]
    have hm1 : h_fn 0 - γ_K = max α₂ 0 := by
      have hid := endpoint_max_id c (-a); rw [abs_neg] at hid
      have hca : c + -a = α₂ := by dsimp [c, a]; ring
      rw [hca] at hid
      dsimp [h_fn, γ_K]; rw [envP_def, envQ_def, envV_def, envU_def, hr0]
      linarith [hid]
    have b1 := hS₁_le true true false; have b2 := hS₁_le true true true
    have b3 := hS₁_le false false false; have b4 := hS₁_le false false true
    simp only [↓reduceIte, Bool.false_eq_true] at b1 b2 b3 b4
    have hm_a : max (α₂ + β₀₂ + β₁₂) 0 ≤ s - (α₀ + α₁ + β₀₁) := max_le (by linarith) (by linarith)
    have hm_b : max α₂ 0 ≤ s := max_le (by linarith) (by linarith)
    rcases le_total 0 γ_K with hγ | hγ
    · rw [abs_of_nonneg hγ]; linarith
    · rw [abs_of_nonpos hγ]; linarith
  · have hp1 : h_fn 1 + γ_D = α₀ + max (α₂ + β₀₂) 0 := by
      have hid := endpoint_max_id c b
      have hcb : c + b = α₂ + β₀₂ := by dsimp [c, a, b]; ring
      rw [hcb] at hid
      dsimp [h_fn, γ_D]; rw [envP_def, envQ_def, envV_def, envU_def, hr1]
      linarith [hid]
    have hm1 : h_fn 1 - γ_D = α₁ + max (α₂ + β₁₂) 0 := by
      have hid := endpoint_max_id c (-b); rw [abs_neg] at hid
      have hcb : c + -b = α₂ + β₁₂ := by dsimp [c, a, b]; ring
      rw [hcb] at hid
      dsimp [h_fn, γ_D]; rw [envP_def, envQ_def, envV_def, envU_def, hr1]
      linarith [hid]
    have b1 := hS₁_le true false false; have b2 := hS₁_le true false true
    have b3 := hS₁_le false true false; have b4 := hS₁_le false true true
    simp only [↓reduceIte, Bool.false_eq_true] at b1 b2 b3 b4
    have hm_a : max (α₂ + β₀₂) 0 ≤ s - α₀ := max_le (by linarith) (by linarith)
    have hm_b : max (α₂ + β₁₂) 0 ≤ s - α₁ := max_le (by linarith) (by linarith)
    rcases le_total 0 γ_D with hγ | hγ
    · rw [abs_of_nonneg hγ]; linarith
    · rw [abs_of_nonpos hγ]; linarith

private lemma hahn_banach_envelope_contradiction
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : Fin 3 → H →L[ℂ] H) (ψ : H) (v₀ : Fin 6 → ℝ)
    (hψ : ‖ψ‖ = 1) (hA : ∀ i, IsStarProjection (A i)) (hB : ∀ j, IsStarProjection (B j))
    (hcomm : ∀ i j, A i * B j = B j * A i) (hAB_ψ : ∀ i, A i ψ = B i ψ)
    (hv0 : v₀ 0 = (⟪ψ, A 0 ψ⟫_ℂ).re) (hv1 : v₀ 1 = (⟪ψ, A 1 ψ⟫_ℂ).re)
    (hv2 : v₀ 2 = (⟪ψ, A 2 ψ⟫_ℂ).re) (hv3 : v₀ 3 = (⟪ψ, (A 0 * A 1) ψ⟫_ℂ).re)
    (hv4 : v₀ 4 = (⟪ψ, (A 0 * A 2) ψ⟫_ℂ).re) (hv5 : v₀ 5 = (⟪ψ, (A 1 * A 2) ψ⟫_ℂ).re)
    (L : (Fin 6 → ℝ) →L[ℝ] ℝ) (s : ℝ)
    (hs_mem : ∀ v ∈ M_conv, L v < s) (hs_v₀ : s < L v₀) : False := by
  let α₀ := L (Pi.single 0 1); let α₁ := L (Pi.single 1 1); let α₂ := L (Pi.single 2 1)
  let β₀₁ := L (Pi.single 3 1); let β₀₂ := L (Pi.single 4 1); let β₁₂ := L (Pi.single 5 1)
  let D := A 0 - A 1; let K := A 0 + A 1 - 1; let Z := D * D
  obtain ⟨_, _, hZ_sa, hZK_id, _, _, _, hspec, _, _⟩ := two_proj_identities (hA 0) (hA 1)
  obtain ⟨heval_K, habs_K⟩ := endpoint_zero_identities (hA 0) (hA 1) (hB 0) (hB 1)
    (hcomm 0 0) (hcomm 0 1) (hcomm 1 0) (hcomm 1 1) (hAB_ψ 0) (hAB_ψ 1) hψ
  have hcomm_sub {P Q : H →L[ℂ] H} (hc : P * Q = Q * P) : P * (1 - Q) = (1 - Q) * P :=
    (Commute.sub_right (Commute.one_right P) hc).eq
  have hcomm_sub_l {P Q : H →L[ℂ] H} (hc : P * Q = Q * P) : (1 - P) * Q = Q * (1 - P) :=
    (Commute.sub_left (Commute.one_left Q) hc).eq
  obtain ⟨_, habs_D'⟩ := endpoint_zero_identities (hA 0) (hA 1).one_sub (hB 0)
    (hB 1).one_sub (hcomm 0 0) (hcomm_sub (hcomm 0 1)) (hcomm_sub_l (hcomm 1 0))
    (hcomm_sub (hcomm_sub_l (hcomm 1 1))) (hAB_ψ 0) (by simp [sub_apply, hAB_ψ 1]) hψ
  obtain ⟨heval_D', _⟩ := endpoint_zero_identities (hA 0) (hA 1).one_sub (hB 0)
    (hB 1).one_sub (hcomm 0 0) (hcomm_sub (hcomm 0 1)) (hcomm_sub_l (hcomm 1 0))
    (hcomm_sub (hcomm_sub_l (hcomm 1 1))) (hAB_ψ 0) (by simp [sub_apply, hAB_ψ 1]) hψ
  have hDK_swap : A 0 - (1 - A 1) = K ∧ A 0 + (1 - A 1) - 1 = D := by
    dsimp [K, D]; exact ⟨by abel, by abel⟩
  have hcfc_flip {g : ℝ → ℝ} (hg : Continuous g) :
      cfc (fun t ↦ g (1 - t)) (K * K) = cfc g Z := by
    have h1 : cfc (fun z : ℝ ↦ (1 : ℝ) - z) Z = K * K := by
      rw [cfc_sub_c Z (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)) continuous_id',
        cfc_const_c 1 hZ_sa, cfc_id_c hZ_sa, one_smul, hZK_id]
    have hcomp := cfc_comp (fun t ↦ g (1 - t)) (fun z : ℝ ↦ (1 : ℝ) - z) Z hZ_sa
      (hg.comp (continuous_const.sub continuous_id')).continuousOn
      (continuous_const.sub continuous_id').continuousOn
    rw [h1] at hcomp; rw [← hcomp]
    exact cfc_congr fun z _ ↦ by dsimp; ring_nf
  have heval_D {f : ℝ → ℝ} (hf : Continuous f) :
      ⟪ψ, (cfc f Z * D) ψ⟫_ℂ = (f 1 : ℂ) * ⟪ψ, D ψ⟫_ℂ := by
    have h := heval_D' (fun t ↦ f (1 - t)) (hf.comp (continuous_const.sub continuous_id'))
    rw [hDK_swap.1, hDK_swap.2, hcfc_flip hf, sub_zero] at h; exact h
  let a := (β₀₂ + β₁₂) / 2; let b := (β₀₂ - β₁₂) / 2; let c := α₂ + a
  let X : H →L[ℂ] H := a • K + b • D
  let W : H →L[ℂ] H := α₂ • 1 + β₀₂ • A 0 + β₁₂ • A 1
  let M_pos : H →L[ℂ] H := cfc (envP c a b) Z + cfc (envQ c a b) Z * X
  have hWA2_le : (⟪ψ, (W * A 2) ψ⟫_ℂ).re ≤ (⟪ψ, M_pos ψ⟫_ℂ).re :=
    envelope_upper_W_le_re A B ψ hA hB hcomm hAB_ψ α₂ β₀₂ β₁₂
  let k₀ := (⟪ψ, K ψ⟫_ℂ).re; let d₀ := (⟪ψ, D ψ⟫_ℂ).re
  let h_fn (z : ℝ) : ℝ := (α₀ + α₁ + β₀₁) / 2 - β₀₁ / 2 * z + envP c a b z
  let γ_K : ℝ := (α₀ + α₁ + β₀₁) / 2 + a * envQ c a b 0
  let γ_D : ℝ := (α₀ - α₁) / 2 + b * envQ c a b 1
  have hh_cont : Continuous h_fn :=
    (continuous_const.sub (continuous_const.mul continuous_id')).add (continuous_envP c a b)
  have hLv₀_bound : L v₀ ≤ (⟪ψ, cfc h_fn Z ψ⟫_ℂ).re + γ_K * k₀ + γ_D * d₀ := by
    have hd0 : v₀ 0 = (1 + k₀ + d₀) / 2 := by
      have ha0 : (2 : ℝ) • A 0 = 1 + K + D := by
        dsimp [K, D]; ext1 φ; simp only [add_apply, sub_apply, smul_apply]; module
      have hre := congrArg Complex.re (congrArg (⟪ψ, ·⟫_ℂ) (DFunLike.congr_fun ha0 ψ))
      rw [inner_real_smul_re, add_apply, add_apply, one_apply_eq_self, inner_add_right,
        inner_add_right, Complex.add_re, Complex.add_re, inner_self_re, hψ, one_pow] at hre
      rw [hv0]; dsimp [k₀, d₀] at hre ⊢; linarith
    have hd1 : v₀ 1 = (1 + k₀ - d₀) / 2 := by
      have ha1 : (2 : ℝ) • A 1 = 1 + K - D := by
        dsimp [K, D]; ext1 φ; simp only [add_apply, sub_apply, smul_apply]; module
      have hre := congrArg Complex.re (congrArg (⟪ψ, ·⟫_ℂ) (DFunLike.congr_fun ha1 ψ))
      rw [inner_real_smul_re, sub_apply, add_apply, one_apply_eq_self, inner_sub_right,
        inner_add_right, Complex.sub_re, Complex.add_re, inner_self_re, hψ, one_pow] at hre
      rw [hv1]; dsimp [k₀, d₀] at hre ⊢; linarith
    have hm01 : v₀ 3 = (1 + k₀ - (⟪ψ, Z ψ⟫_ℂ).re) / 2 := by
      have hsum : A 0 * A 1 + A 1 * A 0 = 1 + K - Z := by
        dsimp [K, Z, D]
        calc A 0 * A 1 + A 1 * A 0
            = A 0 + A 1 - (A 0 - A 0 * A 1 - A 1 * A 0 + A 1) := by noncomm_ring
          _ = A 0 + A 1 - (A 0 * A 0 - A 0 * A 1 - A 1 * A 0 + A 1 * A 1) := by
              rw [(hA 0).isIdempotentElem.eq, (hA 1).isIdempotentElem.eq]
          _ = 1 + (A 0 + A 1 - 1) - (A 0 - A 1) * (A 0 - A 1) := by noncomm_ring
      have hre := congrArg Complex.re (congrArg (⟪ψ, ·⟫_ℂ) (DFunLike.congr_fun hsum ψ))
      rw [add_apply, inner_add_right, Complex.add_re, sub_apply, add_apply, one_apply_eq_self,
        inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re, inner_self_re,
        hψ, one_pow] at hre
      have hm10 : (⟪ψ, (A 0 * A 1) ψ⟫_ℂ).re = (⟪ψ, (A 1 * A 0) ψ⟫_ℂ).re := by
        have hc : ⟪ψ, (A 1 * A 0) ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, (A 0 * A 1) ψ⟫_ℂ := by
          rw [inner_conj_symm]
          calc ⟪ψ, (A 1 * A 0) ψ⟫_ℂ
              = ⟪ψ, A 1 (A 0 ψ)⟫_ℂ := rfl
            _ = ⟪ψ, (A 1).adjoint (A 0 ψ)⟫_ℂ := by rw [(hA 1).isSelfAdjoint.adjoint_eq]
            _ = ⟪A 1 ψ, A 0 ψ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (A 1) ψ (A 0 ψ)
            _ = ⟪A 1 ψ, (A 0).adjoint ψ⟫_ℂ := by rw [(hA 0).isSelfAdjoint.adjoint_eq]
            _ = ⟪A 0 (A 1 ψ), ψ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (A 0) (A 1 ψ) ψ
            _ = ⟪(A 0 * A 1) ψ, ψ⟫_ℂ := rfl
        rw [hc, Complex.conj_re]
      rw [hv3]; dsimp [k₀] at hre ⊢; linarith
    have hWA2_eq : α₂ * v₀ 2 + β₀₂ * v₀ 4 + β₁₂ * v₀ 5 = (⟪ψ, (W * A 2) ψ⟫_ℂ).re := by
      rw [hv2, hv4, hv5]; dsimp [W]
      simp only [add_mul, smul_mul_assoc, one_mul, add_apply, inner_add_right, Complex.add_re,
        inner_real_smul_re]
    have hM_eval : (⟪ψ, M_pos ψ⟫_ℂ).re =
        (⟪ψ, cfc (envP c a b) Z ψ⟫_ℂ).re + a * envQ c a b 0 * k₀ + b * envQ c a b 1 * d₀ := by
      have heK := heval_K (envQ c a b) (continuous_envQ c a b)
      have heD := heval_D (continuous_envQ c a b)
      dsimp [M_pos, X]
      rw [mul_add, mul_smul_comm, mul_smul_comm, add_apply, add_apply, inner_add_right,
        inner_add_right, Complex.add_re, Complex.add_re, inner_real_smul_re, inner_real_smul_re,
        heK, heD]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp [k₀, d₀]; ring
    have hcfc_h : (⟪ψ, cfc h_fn Z ψ⟫_ℂ).re =
        (α₀ + α₁ + β₀₁) / 2 - β₀₁ / 2 * (⟪ψ, Z ψ⟫_ℂ).re + (⟪ψ, cfc (envP c a b) Z ψ⟫_ℂ).re := by
      have hc : cfc h_fn Z = ((α₀ + α₁ + β₀₁) / 2) • 1 - (β₀₁ / 2) • Z + cfc (envP c a b) Z := by
        let linFn (z : ℝ) : ℝ := (α₀ + α₁ + β₀₁) / 2 - β₀₁ / 2 * z
        let cFn (z : ℝ) : ℝ := (α₀ + α₁ + β₀₁) / 2
        let mFn (z : ℝ) : ℝ := β₀₁ / 2 * z
        have hlin_c : Continuous linFn := continuous_const.sub (continuous_const.mul continuous_id')
        have hcFn_c : Continuous cFn := continuous_const
        have hmFn_c : Continuous mFn := continuous_const.mul continuous_id'
        have hc1 : cfc h_fn Z = cfc (fun z ↦ linFn z + envP c a b z) Z := rfl
        have hc2 : cfc linFn Z = cfc (fun z ↦ cFn z - mFn z) Z := rfl
        have hc3 : cfc mFn Z = cfc (fun z : ℝ ↦ (β₀₁ / 2) * z) Z := rfl
        have hmul : cfc (fun z : ℝ ↦ (β₀₁ / 2) * z) Z = (β₀₁ / 2) • Z := by
          rw [cfc_smul_c (β₀₁ / 2) Z continuous_id', cfc_id_c hZ_sa]
        rw [hc1, cfc_add_c Z hlin_c (continuous_envP c a b),
          hc2, cfc_sub_c Z hcFn_c hmFn_c,
          cfc_const_c _ hZ_sa, hc3, hmul]
      rw [hc, add_apply, sub_apply, inner_add_right, inner_sub_right, Complex.add_re,
        Complex.sub_re, inner_real_smul_re, inner_real_smul_re, one_apply_eq_self, inner_self_re,
        hψ, one_pow, mul_one]
    have hlhs : L v₀ = α₀ * v₀ 0 + α₁ * v₀ 1 + α₂ * v₀ 2 + β₀₁ * v₀ 3 + β₀₂ * v₀ 4 + β₁₂ * v₀ 5 :=
      eval_L_six L v₀
    have hrhs : α₀ * v₀ 0 + α₁ * v₀ 1 + β₀₁ * v₀ 3 =
        (α₀ + α₁ + β₀₁) / 2 - β₀₁ / 2 * (⟪ψ, Z ψ⟫_ℂ).re +
          ((α₀ + α₁ + β₀₁) / 2) * k₀ + ((α₀ - α₁) / 2) * d₀ := by
      rw [hd0, hd1, hm01]; ring
    have hm1 : (⟪ψ, (W * A 2) ψ⟫_ℂ).re ≤
        (⟪ψ, cfc (envP c a b) Z ψ⟫_ℂ).re + a * envQ c a b 0 * k₀ + b * envQ c a b 1 * d₀ :=
      hM_eval ▸ hWA2_le
    dsimp [γ_K, γ_D]
    linarith [hlhs, hrhs, hWA2_eq, hm1, hcfc_h]
  obtain ⟨h0_bound, h1_bound⟩ := envelope_endpoint_bounds L s hs_mem
  change h_fn 0 + |γ_K| ≤ s at h0_bound
  change h_fn 1 + |γ_D| ≤ s at h1_bound
  let ε := (L v₀ - s) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hs_v₀)
  obtain ⟨δ₀, hδ₀, hc0⟩ := Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := (0 : ℝ))) ε hε
  obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := (1 : ℝ))) ε hε
  let δ := min (1 / 4 : ℝ) (min (δ₀ / 2) (δ₁ / 2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδ₀) (half_pos hδ₁))
  let ϕ₀ (z : ℝ) : ℝ := max 0 (1 - z / δ)
  let ϕ₁ (z : ℝ) : ℝ := max 0 (1 - (1 - z) / δ)
  have hϕ₀_cont : Continuous ϕ₀ :=
    continuous_const.max (continuous_const.sub (continuous_id'.div_const δ))
  have hϕ₁_cont : Continuous ϕ₁ :=
    continuous_const.max (continuous_const.sub ((continuous_const.sub continuous_id').div_const δ))
  have hK_abs : |k₀| ≤ (⟪ψ, cfc ϕ₀ Z ψ⟫_ℂ).re :=
    habs_K ϕ₀ hϕ₀_cont (fun _ ↦ le_max_left 0 _) (by simp [ϕ₀])
  have hD_abs : |d₀| ≤ (⟪ψ, cfc ϕ₁ Z ψ⟫_ℂ).re := by
    have h := habs_D' (fun t ↦ ϕ₁ (1 - t)) (hϕ₁_cont.comp (continuous_const.sub continuous_id'))
      (fun _ ↦ le_max_left 0 _) (by simp [ϕ₁])
    rwa [hDK_swap.1, hDK_swap.2, hcfc_flip hϕ₁_cont] at h
  let H_fn (z : ℝ) : ℝ := h_fn z + |γ_K| * ϕ₀ z + |γ_D| * ϕ₁ z
  have hH_cont : Continuous H_fn :=
    (hh_cont.add (continuous_const.mul hϕ₀_cont)).add (continuous_const.mul hϕ₁_cont)
  have hH_le_s : ∀ z ∈ Set.Icc (0 : ℝ) 1, H_fn z ≤ s + ε := fun z ⟨hz0, hz1⟩ ↦ by
    have h0_le : h_fn 0 ≤ s := by linarith [abs_nonneg γ_K, h0_bound]
    have h1_le : h_fn 1 ≤ s := by linarith [abs_nonneg γ_D, h1_bound]
    have hδ_lt : δ ≤ 1 / 4 := min_le_left _ _
    by_cases hleft : z ≤ δ
    · have hϕ₁_z : ϕ₁ z = 0 := by
        dsimp [ϕ₁]; rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hδ]; linarith
      have hϕ₀_0 : 0 ≤ ϕ₀ z := le_max_left 0 _
      have hϕ₀_1 : ϕ₀ z ≤ 1 :=
        max_le zero_le_one (by have : 0 ≤ z / δ := div_nonneg hz0 hδ.le; linarith)
      have hh_n : h_fn z ≤ h_fn 0 + ε := by
        have hlt : dist z 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0]
          have : δ ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          exact hleft.trans_lt (this.trans_lt (half_lt_self hδ₀))
        have hc := hc0 hlt; rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2]
      have h_mul : |γ_K| * ϕ₀ z ≤ |γ_K| := mul_le_of_le_one_right (abs_nonneg γ_K) hϕ₀_1
      dsimp [H_fn]; rw [hϕ₁_z, mul_zero, add_zero]; linarith [h0_bound]
    · by_cases hright : 1 - δ ≤ z
      · have hϕ₀_z : ϕ₀ z = 0 := by
          dsimp [ϕ₀]; rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hδ]; linarith
        have hϕ₁_0 : 0 ≤ ϕ₁ z := le_max_left 0 _
        have hϕ₁_1 : ϕ₁ z ≤ 1 :=
          max_le zero_le_one (by have : 0 ≤ (1 - z) / δ := div_nonneg (by linarith) hδ.le; linarith)
        have hh_n : h_fn z ≤ h_fn 1 + ε := by
          have hlt : dist z 1 < δ₁ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]
            have : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
            linarith [half_lt_self hδ₁]
          have hc := hc1 hlt; rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2]
        have h_mul : |γ_D| * ϕ₁ z ≤ |γ_D| := mul_le_of_le_one_right (abs_nonneg γ_D) hϕ₁_1
        dsimp [H_fn]; rw [hϕ₀_z, mul_zero, add_zero]; linarith [h1_bound]
      · push Not at hleft hright
        have hϕ₀_z : ϕ₀ z = 0 := by
          dsimp [ϕ₀]; rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hδ]; linarith
        have hϕ₁_z : ϕ₁ z = 0 := by
          dsimp [ϕ₁]; rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hδ]; linarith
        dsimp [H_fn]; rw [hϕ₀_z, hϕ₁_z, mul_zero, mul_zero, add_zero, add_zero]
        have hs2 : h_fn z ≤ s := s2_interior_bound L hs_mem z ⟨hz0, hz1⟩
        linarith
  have hcfc_H_le : cfc H_fn Z ≤ (s + ε) • (1 : H →L[ℂ] H) := by
    rw [← cfc_const_c (s + ε) hZ_sa]
    exact cfc_mono_c Z hH_cont continuous_const fun z hz ↦ hH_le_s z (hspec z hz)
  have hH_re_le := le_clm_re hcfc_H_le ψ
  rw [inner_real_smul_re, one_apply_eq_self, inner_self_re, hψ, one_pow, mul_one] at hH_re_le
  have hcfc_H_split : (⟪ψ, cfc H_fn Z ψ⟫_ℂ).re =
      (⟪ψ, cfc h_fn Z ψ⟫_ℂ).re + |γ_K| * (⟪ψ, cfc ϕ₀ Z ψ⟫_ℂ).re +
        |γ_D| * (⟪ψ, cfc ϕ₁ Z ψ⟫_ℂ).re := by
    have hc : cfc H_fn Z = cfc h_fn Z + |γ_K| • cfc ϕ₀ Z + |γ_D| • cfc ϕ₁ Z := by
      let g₀ : ℝ → ℝ := fun z ↦ h_fn z + |γ_K| * ϕ₀ z
      let g₁ : ℝ → ℝ := fun z ↦ |γ_D| * ϕ₁ z
      let g₂ : ℝ → ℝ := fun z ↦ |γ_K| * ϕ₀ z
      have hg₀ : Continuous g₀ := hh_cont.add (continuous_const.mul hϕ₀_cont)
      have hg₁ : Continuous g₁ := continuous_const.mul hϕ₁_cont
      have hg₂ : Continuous g₂ := continuous_const.mul hϕ₀_cont
      have hadd1 := cfc_add_c (H := H) Z hg₀ hg₁
      have hadd2 := cfc_add_c (H := H) Z hh_cont hg₂
      have hsm1 := cfc_smul_c (H := H) |γ_K| Z hϕ₀_cont
      have hsm2 := cfc_smul_c (H := H) |γ_D| Z hϕ₁_cont
      have heq1 : H_fn = fun z ↦ g₀ z + g₁ z := rfl
      have heq2 : g₀ = fun z ↦ h_fn z + g₂ z := rfl
      have heq3 : g₁ = fun z ↦ |γ_D| * ϕ₁ z := rfl
      have heq4 : g₂ = fun z ↦ |γ_K| * ϕ₀ z := rfl
      calc cfc H_fn Z
          = cfc (fun z ↦ g₀ z + g₁ z) Z := by rw [heq1]
        _ = cfc g₀ Z + cfc g₁ Z := hadd1
        _ = cfc (fun z ↦ h_fn z + g₂ z) Z + cfc (fun z ↦ |γ_D| * ϕ₁ z) Z := by rw [heq2, heq3]
        _ = (cfc h_fn Z + cfc g₂ Z) + |γ_D| • cfc ϕ₁ Z := by rw [hadd2, hsm2]
        _ = cfc h_fn Z + |γ_K| • cfc ϕ₀ Z + |γ_D| • cfc ϕ₁ Z := by rw [heq4, hsm1]
    rw [hc, add_apply, add_apply, inner_add_right, inner_add_right, Complex.add_re,
      Complex.add_re, inner_real_smul_re, inner_real_smul_re]
  have hgk : γ_K * k₀ ≤ |γ_K| * (⟪ψ, cfc ϕ₀ Z ψ⟫_ℂ).re :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hK_abs (abs_nonneg _)))
  have hgd : γ_D * d₀ ≤ |γ_D| * (⟪ψ, cfc ϕ₁ Z ψ⟫_ℂ).re :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hD_abs (abs_nonneg _)))
  dsimp [ε] at hH_re_le; linarith

private lemma sync_cqc_three_subset_image_M_conv :
    SynchronousCorrelations (CommutingOperatorCorrelations (Fin 3) (Fin 3) Output2 Output2) ⊆
      syncFromMoments '' M_conv := by
  intro p hp
  obtain ⟨H, _, _, _, A, B, ψ, v₀, hψ, hA, hB, hcomm, hAB_ψ, hp_v₀,
    hv0, hv1, hv2, hv3, hv4, hv5⟩ := sync_cqc_three_moments hp
  refine ⟨v₀, ?_, hp_v₀.symm⟩
  by_contra hv₀
  obtain ⟨f_sep, u_sep, hsep_lt, hsep_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) isCompact_M_conv.isClosed hv₀
  exact hahn_banach_envelope_contradiction A B ψ v₀ hψ hA hB hcomm hAB_ψ
    hv0 hv1 hv2 hv3 hv4 hv5 (-f_sep) (-u_sep)
    (fun v hv ↦ neg_lt_neg (hsep_gt v hv)) (neg_lt_neg hsep_lt)

private lemma sync_cQ_eq_cqc_three :
    SynchronousCorrelations (FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2) =
      SynchronousCorrelations (CommutingOperatorCorrelations (Fin 3) (Fin 3) Output2 Output2) := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (sync_cqc_three_subset_image_M_conv.trans image_M_conv_subset_sync_cQ)
  rw [mem_synchronousCorrelations_iff] at hp ⊢
  exact ⟨finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _ hp.1, hp.2⟩

private lemma isSemialgebraic_sync_cQ_three :
    IsSemialgebraicBehaviorSet
      (SynchronousCorrelations (FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2)) := by
  have heq : SynchronousCorrelations (FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2) =
      syncFromMoments '' M_conv :=
    Subset.antisymm
      (Subset.trans (by rw [sync_cQ_eq_cqc_three]) sync_cqc_three_subset_image_M_conv)
      image_M_conv_subset_sync_cQ
  rw [heq]; exact isSemialgebraicBehaviorSet_image_M_conv

/-! ### Input Pullback, Restriction, and Synchronous Threshold for $n \le 3$ -/

private lemma pullback_mem_finiteTensor {X X' : Type*} (f : X' → X)
    {p : BipartiteCorrelation X X Output2 Output2}
    (hp : p ∈ FiniteTensorCorrelations X X Output2 Output2) :
    (fun i j a b ↦ p (f i) (f j) a b) ∈ FiniteTensorCorrelations X' X' Output2 Output2 := by
  obtain ⟨dA, dB, hdA, hdB, E, F, ξ, hE, hF, hξ, rfl⟩ := hp
  refine ⟨dA, dB, hdA, hdB, fun i ↦ E (f i), fun j ↦ F (f j), ξ,
    ⟨fun i ↦ hE.1 (f i), fun i ↦ hE.2.1 (f i), fun i ↦ hE.2.2 (f i)⟩,
    ⟨fun j ↦ hF.1 (f j), fun j ↦ hF.2.1 (f j), fun j ↦ hF.2.2 (f j)⟩, hξ, rfl⟩

private lemma pullback_mem_commutingOperator {X X' : Type*} (f : X' → X)
    {p : BipartiteCorrelation X X Output2 Output2}
    (hp : p ∈ CommutingOperatorCorrelations X X Output2 Output2) :
    (fun i j a b ↦ p (f i) (f j) a b) ∈ CommutingOperatorCorrelations X' X' Output2 Output2 := by
  obtain ⟨H, _, _, _, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩ := hp
  refine ⟨H, inferInstance, inferInstance, inferInstance, fun i ↦ E (f i), fun j ↦ F (f j), ξ,
    ⟨fun i ↦ hE.1 (f i), fun i ↦ hE.2.1 (f i), fun i ↦ hE.2.2 (f i)⟩,
    ⟨fun j ↦ hF.1 (f j), fun j ↦ hF.2.1 (f j), fun j ↦ hF.2.2 (f j)⟩,
    fun i j ↦ hcomm (f i) (f j), hξ, rfl⟩

/-- **Russell's synchronous three-input collapse (`supp:cor:synchronous-threshold`, `n ≤ 3`).**
For every `n ≤ 3`, the synchronous binary sectors of `FiniteTensorCorrelations` ($C_q$) and
`CommutingOperatorCorrelations` ($C_{qc}$) coincide unconditionally. -/
theorem synchronous_finiteTensor_eq_commutingOperator_le_three (n : ℕ) (hn : n ≤ 3) :
    SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2) =
      SynchronousCorrelations (CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2) := by
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_synchronousCorrelations_iff] at hp ⊢
    exact ⟨finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _ hp.1, hp.2⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨p₀, hp₀⟩ := nonempty_finiteTensorCorrelations (Fin 0) (Fin 0) Output2 Output2
      have heq : p = p₀ := by ext i; exact Fin.elim0 i
      rw [heq, mem_synchronousCorrelations_iff]
      exact ⟨hp₀, isSynchronous_iff.mpr fun i ↦ Fin.elim0 i⟩
    · let f : Fin 3 → Fin n := fun i ↦ if hi : i.1 < n then ⟨i.1, hi⟩ else ⟨0, hpos⟩
      let g : Fin n → Fin 3 := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩
      rw [mem_synchronousCorrelations_iff] at hp ⊢
      have hlift : (fun i j a b ↦ p (f i) (f j) a b) ∈
          SynchronousCorrelations
            (CommutingOperatorCorrelations (Fin 3) (Fin 3) Output2 Output2) := by
        rw [mem_synchronousCorrelations_iff]
        exact ⟨pullback_mem_commutingOperator f hp.1,
          isSynchronous_iff.mpr fun i a b hab ↦ isSynchronous_iff.mp hp.2 (f i) a b hab⟩
      rw [← sync_cQ_eq_cqc_three, mem_synchronousCorrelations_iff] at hlift
      have hproj := pullback_mem_finiteTensor g hlift.1
      have hfg (j : Fin n) : f (g j) = j := by dsimp [f, g]; simp [j.2]
      have hpeq : (fun i j a b ↦ p (f (g i)) (f (g j)) a b) = p := by
        ext i j a b; rw [hfg i, hfg j]
      exact ⟨hpeq ▸ hproj, hp.2⟩

/-- For every `n ≤ 3`, the synchronous binary sector of `ApproxTensorCorrelations` ($C_{qa}$)
coincides with the synchronous binary sector of `FiniteTensorCorrelations` ($C_q$). -/
theorem synchronous_approxTensor_eq_finiteTensor_le_three (n : ℕ) (hn : n ≤ 3) :
    SynchronousCorrelations (ApproxTensorCorrelations (Fin n) (Fin n) Output2 Output2) =
      SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2) := by
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [synchronous_finiteTensor_eq_commutingOperator_le_three n hn]
    rw [mem_synchronousCorrelations_iff] at hp ⊢
    have hsub : ApproxTensorCorrelations (Fin n) (Fin n) Output2 Output2 ⊆
        CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2 := by
      rw [approxTensorCorrelations_def,
        ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
      exact approxTensorCorrelations_subset_cqc (Fin n) (Fin n)
    exact ⟨hsub hp.1, hp.2⟩
  · rw [mem_synchronousCorrelations_iff] at hp ⊢
    exact ⟨finiteTensorCorrelations_subset_approxTensorCorrelations _ _ _ _ hp.1, hp.2⟩

/-- For every `n ≤ 3`, the synchronous binary sector of `MixedPOVMCorrelations` coincides with
`CommutingOperatorCorrelations` ($C_{qc}$). -/
theorem synchronous_mixedPOVM_eq_commutingOperator_le_three (n : ℕ) (hn : n ≤ 3) :
    SynchronousCorrelations (MixedPOVMCorrelations (Fin n) (Fin n) Output2 Output2) =
      SynchronousCorrelations (CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2) := by
  rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations,
    synchronous_finiteTensor_eq_commutingOperator_le_three n hn]

/-- For every `n ≤ 3`, the synchronous binary sector of `closure (MixedPOVMCorrelations ...)`
coincides with `MixedPOVMCorrelations`. -/
theorem synchronous_closure_mixedPOVM_eq_mixedPOVM_le_three (n : ℕ) (hn : n ≤ 3) :
    SynchronousCorrelations (closure (MixedPOVMCorrelations (Fin n) (Fin n) Output2 Output2)) =
      SynchronousCorrelations (MixedPOVMCorrelations (Fin n) (Fin n) Output2 Output2) := by
  rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations, ← approxTensorCorrelations_def,
    synchronous_approxTensor_eq_finiteTensor_le_three n hn]

/-- **Semialgebraicity of the synchronous quantum sector for `n ≤ 3`
(`supp:cor:synchronous-threshold`).** For every `n ≤ 3`,
`SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2)` is
semialgebraic. -/
theorem isSemialgebraicBehaviorSet_synchronous_quantum_le_three (n : ℕ) (hn : n ≤ 3) :
    IsSemialgebraicBehaviorSet
      (SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨p₀, hp₀⟩ := nonempty_finiteTensorCorrelations (Fin 0) (Fin 0) Output2 Output2
    have huniv : SynchronousCorrelations
        (FiniteTensorCorrelations (Fin 0) (Fin 0) Output2 Output2) = Set.univ := by
      ext p; simp only [mem_univ, iff_true, mem_synchronousCorrelations_iff]
      have heq : p = p₀ := by ext i; exact Fin.elim0 i
      exact heq ▸ ⟨hp₀, isSynchronous_iff.mpr fun i ↦ Fin.elim0 i⟩
    rw [huniv, isSemialgebraicBehaviorSet_iff, preimage_univ]
    exact TauCeti.isSemialgebraic_univ
  · let f : Fin 3 → Fin n := fun i ↦ if hi : i.1 < n then ⟨i.1, hi⟩ else ⟨0, hpos⟩
    let g : Fin n → Fin 3 := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩
    let gQ (t : Fin n × Fin n × Output2 × Output2) : Fin 3 × Fin 3 × Output2 × Output2 :=
      (g t.1, g t.2.1, t.2.2.1, t.2.2.2)
    have hfg (j : Fin n) : f (g j) = j := by dsimp [f, g]; simp [j.2]
    rw [isSemialgebraicBehaviorSet_def]
    have himg : behaviorFlattenEquiv (Fin n) (Fin n) Output2 Output2 ''
          SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2) =
        (fun w : Fin 3 × Fin 3 × Output2 × Output2 → ℝ ↦ w ∘ gQ) ''
          (behaviorFlattenEquiv (Fin 3) (Fin 3) Output2 Output2 ''
            SynchronousCorrelations
              (FiniteTensorCorrelations (Fin 3) (Fin 3) Output2 Output2)) := by
      ext v; simp only [mem_image, exists_exists_and_eq_and, mem_synchronousCorrelations_iff]
      constructor
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        refine ⟨fun i j a b ↦ p (f i) (f j) a b, ⟨pullback_mem_finiteTensor f hp1,
          isSynchronous_iff.mpr fun i a b hab ↦ isSynchronous_iff.mp hp2 (f i) a b hab⟩, ?_⟩
        ext ⟨i, j, a, b⟩
        simp [behaviorFlattenEquiv_apply, gQ, hfg]
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨fun i j a b ↦ q (g i) (g j) a b, ⟨pullback_mem_finiteTensor g hq1,
          isSynchronous_iff.mpr fun i a b hab ↦ isSynchronous_iff.mp hq2 (g i) a b hab⟩, ?_⟩
        ext ⟨i, j, a, b⟩
        simp [behaviorFlattenEquiv_apply, gQ]
    rw [himg]
    exact ((isSemialgebraicBehaviorSet_def _).mp isSemialgebraic_sync_cQ_three).image_comp gQ

/-- Semialgebraicity of `SynchronousCorrelations (ApproxTensorCorrelations ...)` for `n ≤ 3`. -/
theorem isSemialgebraicBehaviorSet_synchronous_approxTensor_le_three (n : ℕ) (hn : n ≤ 3) :
    IsSemialgebraicBehaviorSet
      (SynchronousCorrelations (ApproxTensorCorrelations (Fin n) (Fin n) Output2 Output2)) := by
  rw [synchronous_approxTensor_eq_finiteTensor_le_three n hn]
  exact isSemialgebraicBehaviorSet_synchronous_quantum_le_three n hn

/-- Semialgebraicity of `SynchronousCorrelations (CommutingOperatorCorrelations ...)` for
`n ≤ 3`. -/
theorem isSemialgebraicBehaviorSet_synchronous_commutingOperator_le_three (n : ℕ) (hn : n ≤ 3) :
    IsSemialgebraicBehaviorSet
      (SynchronousCorrelations
        (CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2)) := by
  rw [← synchronous_finiteTensor_eq_commutingOperator_le_three n hn]
  exact isSemialgebraicBehaviorSet_synchronous_quantum_le_three n hn

/-- Semialgebraicity of `SynchronousCorrelations (MixedPOVMCorrelations ...)` for `n ≤ 3`. -/
theorem isSemialgebraicBehaviorSet_synchronous_mixedPOVM_le_three (n : ℕ) (hn : n ≤ 3) :
    IsSemialgebraicBehaviorSet
      (SynchronousCorrelations (MixedPOVMCorrelations (Fin n) (Fin n) Output2 Output2)) := by
  rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
  exact isSemialgebraicBehaviorSet_synchronous_quantum_le_three n hn

end Papers.arxiv_2609_18865
