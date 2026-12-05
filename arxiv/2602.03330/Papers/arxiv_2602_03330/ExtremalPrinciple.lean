module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The Envelope Extremal Principle and Finite-Dimensional Score Approximation

Formalizes the Envelope Extremal Principle (Theorem 2.7 `WR1`), Closure Invariance Corollary
(Corollary 2.8), and Section 4.4 finite-dimensional score/coordinate approximation apparatus of
`arXiv:2602.03330v2` (`SIMA__11_.tex`) under standard Lean axioms (`targetScore`, `auxScore`,
`tendsto_score_costFunctional`, `inputProj`, `inputCoord`, `outputCoord`, `compressedCovOp`,
`repTruncMatrix`, `truncError`, `tendsto_quadForm_costFunctional`, `abs_costFunctional_sub_le`,
`tendsto_costFunctional`, `envelope_extremal_principle`, `envelope_extremal_closure_eq`, and
`exists_counterexample_envelope_closure_only`). See `README.md#formalization-notes` for details on
the $A \in \overline{\mathcal{A}}$ vs. $A \in \overline{C_{\mathcal{A}}(A)}$ refinement.
-/
public section
noncomputable section
open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace InnerProductSpace.StrongDual Matrix lp
namespace Papers.arxiv_2602_03330
open InnerProductSpace InnerProductSpace.StrongDual TauCeti
private lemma countable_of_orthonormal_separable {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeparableSpace E] {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  have hdisj : Pairwise fun i j : ι ↦
      Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2)) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj; rw [Metric.mem_ball] at hxi hxj
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) (v i) (-v j)
      (by rw [inner_neg_right, hv.2 hij, neg_zero])
    rw [norm_neg, hv.1 i, hv.1 j, ← sub_eq_add_neg] at hpyth
    have hsq : dist (v i) (v j) * dist (v i) (v j) = 2 := by rw [dist_eq_norm]; linarith
    have htri := dist_triangle (v i) x (v j); rw [dist_comm (v i) x] at htri
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  refine (?_ : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧ _).2
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hint, heq⟩
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]; exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, heq]⟩
private lemma tendsto_finset_sum_seq {ι E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma piLp_sum_apply' {Ho ι : Type*} [NormedAddCommGroup Ho] {d : ℕ}
    (s : Finset ι) (f : ι → WithLp 2 (Fin d → Ho)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
private lemma memLp_two_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
section CompLpHelpers
variable {Ω E F G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]
private lemma compLp_add_eq (L : E →L[ℝ] F) (U V : Lp E 2 μ) :
    L.compLp (U + V) = L.compLp U + L.compLp V := by simpa using (L.compLpₗ 2 μ).map_add U V
private lemma compLp_sub_eq (L : E →L[ℝ] F) (U V : Lp E 2 μ) :
    L.compLp (U - V) = L.compLp U - L.compLp V := by simpa using (L.compLpₗ 2 μ).map_sub U V
private lemma compLp_zero_eq (L : E →L[ℝ] F) : L.compLp (0 : Lp E 2 μ) = 0 := by
  simpa using (L.compLpₗ 2 μ).map_zero
private lemma sub_compLp_eq (L₁ L₂ : E →L[ℝ] F) (U : Lp E 2 μ) :
    (L₁ - L₂).compLp U = L₁.compLp U - L₂.compLp U := by
  ext1; filter_upwards [(L₁ - L₂).coeFn_compLp U, Lp.coeFn_sub (L₁.compLp U) (L₂.compLp U),
    L₁.coeFn_compLp U, L₂.coeFn_compLp U] with _ h1 h2 h3 h4
  rw [h1, sub_apply, h2, Pi.sub_apply, h3, h4]
private lemma comp_compLp_eq (L₁ : F →L[ℝ] G) (L₂ : E →L[ℝ] F) (U : Lp E 2 μ) :
    (L₁.comp L₂).compLp U = L₁.compLp (L₂.compLp U) := by
  ext1; filter_upwards [(L₁.comp L₂).coeFn_compLp U, L₁.coeFn_compLp (L₂.compLp U),
    L₂.coeFn_compLp U] with _ h1 h2 h3; rw [h1, ContinuousLinearMap.comp_apply, h2, h3]
end CompLpHelpers
private lemma summable_and_tsum_innerSL_compLp {Ω F ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Countable ι]
    (b : HilbertBasis ι ℝ F) (U : Lp F 2 μ) :
    Summable (fun k : ι ↦ ‖(innerSL ℝ (b k)).compLp U‖ ^ 2) ∧
      (∑' k : ι, ‖(innerSL ℝ (b k)).compLp U‖ ^ 2) = ‖U‖ ^ 2 := by
  have hid : (ContinuousLinearMap.id ℝ F).compLp U = U := by
    ext1; filter_upwards [(ContinuousLinearMap.id ℝ F).coeFn_compLp U] with _ hω; simpa using hω
  have hterm (k : ι) : ‖(innerSL ℝ (b k)).compLp U‖ ^ 2 =
      ⟪(ContinuousLinearMap.id ℝ F).adjoint (b k),
        covOp μ U ((ContinuousLinearMap.id ℝ F).adjoint (b k))⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ← real_inner_self_eq_norm_sq,
      L2.inner_def, inner_covOp_self]
    refine integral_congr_ae (((innerSL ℝ (b k)).coeFn_compLp U).mono fun ω hω ↦ ?_)
    change ⟪((innerSL ℝ (b k)).compLp U) ω, ((innerSL ℝ (b k)).compLp U) ω⟫_ℝ = _
    rw [hω, real_inner_self_eq_norm_sq, innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
  refine ⟨(summable_inner_compLp μ b (.id ℝ F) U).congr fun k ↦ (hterm k).symm, ?_⟩
  rw [tsum_congr hterm, ← norm_sq_compLp_eq_tsum μ b (.id ℝ F) U, hid]
private lemma integral_sum_inner_compLp_sq_le {Ω E F : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (b : HilbertBasis ℕ ℝ F) (L : E →L[ℝ] F) (W : Lp E 2 μ) (n : ℕ) :
    Integrable (fun ω ↦ ∑ k : Fin n, ⟪b k.1, L (W ω)⟫_ℝ ^ 2) μ ∧
      (∫ ω, ∑ k : Fin n, ⟪b k.1, L (W ω)⟫_ℝ ^ 2 ∂μ) ≤ ‖L‖ ^ 2 * ‖W‖ ^ 2 := by
  let g (k : Fin n) : Lp ℝ 2 μ := (innerSL ℝ (b k.1)).compLp (L.compLp W)
  have hgae (k : Fin n) : ∀ᵐ ω ∂μ, (g k ω) ^ 2 = ⟪b k.1, L (W ω)⟫_ℝ ^ 2 := by
    filter_upwards [(innerSL ℝ (b k.1)).coeFn_compLp (L.compLp W), L.coeFn_compLp W] with _ h1 h2
    dsimp only [g]; rw [h1, innerSL_apply_apply, h2]
  have hgint (k : Fin n) : Integrable (fun ω ↦ ⟪b k.1, L (W ω)⟫_ℝ ^ 2) μ :=
    ((Lp.memLp (g k)).norm.integrable_mul (Lp.memLp (g k)).norm).congr ((hgae k).mono fun ω hω ↦ by
      change ‖g k ω‖ * ‖g k ω‖ = _ ^ 2; rw [Real.norm_eq_abs, ← sq, sq_abs, hω])
  have hgnorm (k : Fin n) : (∫ ω, ⟪b k.1, L (W ω)⟫_ℝ ^ 2 ∂μ) = ‖g k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae ((hgae k).mono
      fun _ hω ↦ by dsimp only; rw [← hω, ← sq_abs, ← Real.norm_eq_abs, real_inner_self_eq_norm_sq])
  have hs := summable_and_tsum_innerSL_compLp μ b (L.compLp W); refine ⟨?_, ?_⟩
  · clear hgnorm hs; induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hgint a).add ih
  · rw [integral_finset_sum_real Finset.univ (fun k _ ↦ hgint k)]; simp_rw [hgnorm]; dsimp only [g]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖(innerSL ℝ (b k)).compLp (L.compLp W)‖ ^ 2) n]
    exact (hs.1.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)).trans
      (hs.2.le.trans ((pow_le_pow_left₀ (norm_nonneg _) (L.norm_compLp_le W) 2).trans_eq
        (mul_pow _ _ _)))
private lemma tendsto_compLp_of_strong {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℕ → E →L[ℝ] E} {C : ℝ}
    (hC : ∀ n, ‖L n‖ ≤ C) (hstrong : ∀ x : E, Tendsto (fun n ↦ L n x) atTop (𝓝 x))
    (U : Lp E 2 μ) : Tendsto (fun n ↦ (L n).compLp U) atTop (𝓝 U) := by
  have hnorm_sq (n : ℕ) : ‖(L n).compLp U - U‖ ^ 2 = ∫ ω, ‖L n (U ω) - U ω‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae
      (((Lp.coeFn_sub ((L n).compLp U) U).and ((L n).coeFn_compLp U)).mono fun ω ⟨h1, h2⟩ ↦ ?_)
    change ⟪((L n).compLp U - U) ω, ((L n).compLp U - U) ω⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, h1, Pi.sub_apply, h2]
  have hdom : Integrable (fun ω ↦ (C + 1) ^ 2 * ‖U ω‖ ^ 2) μ :=
    (((Lp.memLp U).norm.integrable_mul (Lp.memLp U).norm).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [sq])).const_mul ((C + 1) ^ 2)
  have hint : Tendsto (fun n ↦ ∫ ω, ‖L n (U ω) - U ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n ω ↦ ‖L n (U ω) - U ω‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ (C + 1) ^ 2 * ‖U ω‖ ^ 2) (fun n ↦ ((continuous_pow 2).comp
        continuous_norm).comp_aestronglyMeasurable (((L n).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable U)).sub (Lp.aestronglyMeasurable U))) hdom
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb : ‖L n (U ω) - U ω‖ ≤ (C + 1) * ‖U ω‖ :=
          (norm_sub_le _ _).trans (((add_le_add ((L n).le_opNorm (U ω)) le_rfl).trans
            (add_le_add (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)) le_rfl)).trans_eq
              (by ring))
        exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (mul_pow _ _ _))
      (Filter.Eventually.of_forall fun ω ↦ by
        have h0 : Tendsto (fun n ↦ L n (U ω) - U ω) atTop (𝓝 0) := by
          simpa [sub_self] using (hstrong (U ω)).sub (tendsto_const_nhds (x := U ω))
        simpa using h0.norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    (hint.congr fun n ↦ (hnorm_sq n).symm)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
private lemma orthonormal_norm_sum_sq {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : ι → F} (hv : Orthonormal ℝ v) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ k ∈ s, c k • v k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, conj_trivial, ← sq] using hv.inner_sum c c s

/-! ### Step 1: Score functionals, Parseval summability, and coordinate score limit -/
variable {Ω Ho H V₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}

/-- Finite-rank orthogonal projection $P_n : \mathbb{H}_o \to_L \mathbb{H}_o$. -/
def projHo (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ) : Ho →L[ℝ] Ho :=
  ∑ k ∈ Finset.range n, (innerSL ℝ (bHo k)).smulRight (bHo k)
@[simp] theorem projHo_apply (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ) (y : Ho) :
    projHo bHo n y = ∑ k ∈ Finset.range n, ⟪bHo k, y⟫_ℝ • bHo k := by
  change (∑ k ∈ Finset.range n, (innerSL ℝ (bHo k)).smulRight (bHo k)) y = _; rw [sum_apply]; rfl
theorem norm_projHo_apply_le (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ) (y : Ho) :
    ‖projHo bHo n y‖ ≤ ‖y‖ := by
  have hhas : HasSum (fun i : ℕ ↦ ⟪bHo i, y⟫_ℝ ^ 2) (‖y‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using
      (bHo.hasSum_inner_mul_inner y y).congr_fun fun i ↦ by rw [real_inner_comm y (bHo i), sq]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), projHo_apply,
    orthonormal_norm_sum_sq bHo.orthonormal, ← hhas.tsum_eq]
  exact hhas.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)
theorem norm_projHo_le (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ) : ‖projHo bHo n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa using norm_projHo_apply_le bHo n y
theorem tendsto_projHo (bHo : HilbertBasis ℕ ℝ Ho) (y : Ho) :
    Tendsto (fun n ↦ projHo bHo n y) atTop (𝓝 y) := by
  have hhas : HasSum (fun k : ℕ ↦ ⟪bHo k, y⟫_ℝ • bHo k) y := by
    simpa only [bHo.repr_apply_apply] using bHo.hasSum_repr y
  simpa only [projHo_apply] using hhas.tendsto_sum_nat
@[simp] theorem projHo_adjoint [CompleteSpace Ho] (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ) :
    (projHo bHo n).adjoint = projHo bHo n := by
  ext y; refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, projHo_apply, projHo_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm x (bHo k), mul_comm]

section Step1Complete
variable [CompleteSpace Ho] [CompleteSpace H]
section Scores
variable (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
/-- Target score $Z_k^A(\omega) = \langle Y^A(\omega), \phi_k \rangle_{\mathbb{H}_o}$. -/
def targetScore {ιo : Type*} (bHo : HilbertBasis ιo ℝ Ho) (k : ιo) : Lp ℝ 2 μ :=
  (innerSL ℝ (bHo k)).compLp (targetOut μ sys A ξ)
theorem targetScore_def {ιo : Type*} (bHo : HilbertBasis ιo ℝ Ho) (k : ιo) :
    targetScore μ sys A ξ bHo k = (innerSL ℝ (bHo k)).compLp (targetOut μ sys A ξ) := by rfl
theorem targetScore_ae {ιo : Type*} (bHo : HilbertBasis ιo ℝ Ho) (k : ιo) :
    ∀ᵐ ω ∂μ, targetScore μ sys A ξ bHo k ω = ⟪bHo k, targetOut μ sys A ξ ω⟫_ℝ :=
  (innerSL ℝ (bHo k)).coeFn_compLp (targetOut μ sys A ξ)
/-- Auxiliary score $\chi_\ell^A(\omega) = X^A(\omega)(\psi_\ell)$ in $L^2(\Omega; \mathbb{R})$. -/
def auxScore {ιH : Type*} (bH : HilbertBasis ιH ℝ H) (ℓ : ιH) : Lp ℝ 2 μ :=
  (innerSL ℝ (toDual ℝ H (bH ℓ))).compLp (auxOut μ sys A ξ)
theorem auxScore_def {ιH : Type*} (bH : HilbertBasis ιH ℝ H) (ℓ : ιH) :
    auxScore μ sys A ξ bH ℓ = (innerSL ℝ (toDual ℝ H (bH ℓ))).compLp (auxOut μ sys A ξ) := by rfl
theorem auxScore_ae {ιH : Type*} (bH : HilbertBasis ιH ℝ H) (ℓ : ιH) :
    ∀ᵐ ω ∂μ, auxScore μ sys A ξ bH ℓ ω = (auxOut μ sys A ξ ω) (bH ℓ) := by
  filter_upwards [(innerSL ℝ (toDual ℝ H (bH ℓ))).coeFn_compLp (auxOut μ sys A ξ)] with _ hω
  exact hω.trans (toDual_inner_left (bH ℓ) _)
/-- Parseval $L^2$-summability of `‖targetScore μ sys A ξ bHo k‖ ^ 2`. -/
theorem summable_norm_targetScore_sq {ιo : Type*} [Countable ιo] (bHo : HilbertBasis ιo ℝ Ho) :
    Summable (fun k : ιo ↦ ‖targetScore μ sys A ξ bHo k‖ ^ 2) :=
  (summable_and_tsum_innerSL_compLp μ bHo (targetOut μ sys A ξ)).1
/-- Parseval $L^2$-norm identity for `targetScore`. -/
theorem tsum_norm_targetScore_sq {ιo : Type*} [Countable ιo] (bHo : HilbertBasis ιo ℝ Ho) :
    (∑' k : ιo, ‖targetScore μ sys A ξ bHo k‖ ^ 2) = ‖targetOut μ sys A ξ‖ ^ 2 :=
  (summable_and_tsum_innerSL_compLp μ bHo (targetOut μ sys A ξ)).2
/-- Parseval $L^2$-summability of `‖auxScore μ sys A ξ bH ℓ‖ ^ 2`. -/
theorem summable_norm_auxScore_sq {ιH : Type*} [Countable ιH] (bH : HilbertBasis ιH ℝ H) :
    Summable (fun ℓ : ιH ↦ ‖auxScore μ sys A ξ bH ℓ‖ ^ 2) :=
  (summable_and_tsum_innerSL_compLp μ (hilbertBasis bH) (auxOut μ sys A ξ)).1.congr fun ℓ ↦ by
    rw [auxScore_def, hilbertBasis_apply]
/-- Parseval $L^2$-norm identity for `auxScore`. -/
theorem tsum_norm_auxScore_sq {ιH : Type*} [Countable ιH] (bH : HilbertBasis ιH ℝ H) :
    (∑' ℓ : ιH, ‖auxScore μ sys A ξ bH ℓ‖ ^ 2) = ‖auxOut μ sys A ξ‖ ^ 2 :=
  (tsum_congr fun ℓ ↦ by rw [auxScore_def, hilbertBasis_apply]).trans
    (summable_and_tsum_innerSL_compLp μ (hilbertBasis bH) (auxOut μ sys A ξ)).2
end Scores
section TruncHS
variable (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H)
  (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho)
/-- Finite-rank truncated Hilbert–Schmidt operator $T_n$. -/
def truncHSOp (n : ℕ) : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho :=
  (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo).symm (∑ p ∈ Finset.range n ×ˢ Finset.range n,
    lp.single 2 p (HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T p))
private lemma truncHSOp_matrixEquiv_apply (n : ℕ) (p : ℕ × ℕ) :
    HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo (truncHSOp bHo bH T n) p =
      if p ∈ Finset.range n ×ˢ Finset.range n then
        HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T p else 0 := by
  dsimp only [truncHSOp]; rw [LinearIsometryEquiv.apply_symm_apply]
  let v := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T
  change (∑ q ∈ Finset.range n ×ˢ Finset.range n, lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 2 q (v q)) p =
    if p ∈ Finset.range n ×ˢ Finset.range n then v p else 0
  induction (Finset.range n ×ˢ Finset.range n) using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.sum_insert hq, lp.coeFn_add, Pi.add_apply, ih]; by_cases hpq : p = q
    · subst hpq; simp [hq]
    · simp [hpq]
theorem truncHSOp_apply (n : ℕ) (x : StrongDual ℝ H) :
    (truncHSOp bHo bH T n).toContinuousLinearMap x = ∑ k ∈ Finset.range n, (∑ ℓ ∈ Finset.range n,
      HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T (k, ℓ) * x (bH ℓ)) • bHo k := by
  let bDual := hilbertBasis bH; let e := HilbertSchmidtOp.matrixEquiv bDual bHo
  have hhas := HilbertSchmidtOp.hasSum_matrixEquiv_apply bDual bHo (truncHSOp bHo bH T n) x
  have hfin : HasSum (fun p : ℕ × ℕ ↦ (e (truncHSOp bHo bH T n) p * ⟪bDual p.2, x⟫_ℝ) • bHo p.1)
      (∑ p ∈ Finset.range n ×ˢ Finset.range n,
        (e (truncHSOp bHo bH T n) p * ⟪bDual p.2, x⟫_ℝ) • bHo p.1) :=
    hasSum_sum_of_ne_finset_zero fun p hp ↦ by
      dsimp only [e]; rw [truncHSOp_matrixEquiv_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hp h), zero_mul, zero_smul]
  rw [hhas.unique hfin, Finset.sum_product]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hmem : (k, ℓ) ∈ Finset.range n ×ˢ Finset.range n := Finset.mem_product.mpr ⟨hk, hℓ⟩
  dsimp only [e]; rw [truncHSOp_matrixEquiv_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), inner_hilbertBasis]
theorem tendsto_truncHSOp : Tendsto (fun n ↦ truncHSOp bHo bH T n) atTop (𝓝 T) := by
  let e := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo
  have hcof : Tendsto (fun n : ℕ ↦ Finset.range n ×ˢ Finset.range n) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro s; refine ⟨s.sup (fun p ↦ max p.1 p.2) + 1, fun n hn p hp ↦ ?_⟩
    have hsup := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_lt ((le_max_left _ _).trans hsup) hn),
      Finset.mem_range.mpr (lt_of_le_of_lt ((le_max_right _ _).trans hsup) hn)⟩
  have hmap := (e.symm.continuous.tendsto _).comp ((lp.hasSum_single (by simp) (e T)).comp hcof)
  rw [LinearIsometryEquiv.symm_apply_apply] at hmap; exact hmap
end TruncHS

private lemma tendsto_projHo_residualMap_truncHSOp (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho)
    {U : ℕ → SourceSpace Ω Ho μ d} (hU : Tendsto U atTop (𝓝 (A + ξ))) :
    Tendsto (fun n ↦ ‖(projHo bHo n).compLp
      ((sys.residualMap (truncHSOp bHo bH T n)).compLp (U n))‖ ^ 2)
      atTop (𝓝 (costFunctional μ sys A ξ T)) := by
  let L := sys.residualMap T
  have hRn : Tendsto (fun n ↦ ‖sys.residualMap (truncHSOp bHo bH T n) - L‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖truncHSOp bHo bH T n - T‖ * ‖sys.auxOp‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_truncHSOp bHo bH T)).mul_const ‖sys.auxOp‖
    refine squeeze_zero (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _) (fun n ↦ ?_) h0
    have hsub : sys.residualMap (truncHSOp bHo bH T n) - L =
        (T - truncHSOp bHo bH T n).toContinuousLinearMap.comp sys.auxOp := by
      ext x; simp [L, RepresentationSystem.residualMap_apply]
    rw [hsub]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm (T - truncHSOp bHo bH T n)).trans_eq
        (norm_sub_rev T (truncHSOp bHo bH T n))) (ContinuousLinearMap.opNorm_nonneg _))
  have hLn : Tendsto (fun n ↦ (projHo bHo n).compLp
      ((sys.residualMap (truncHSOp bHo bH T n)).compLp (U n))) atTop (𝓝 (L.compLp (A + ξ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hproj := tendsto_compLp_of_strong μ (norm_projHo_le bHo) (tendsto_projHo bHo)
      (L.compLp (A + ξ))
    have h0 : Tendsto (fun n ↦ (‖sys.residualMap (truncHSOp bHo bH T n) - L‖ * ‖U n‖ +
        ‖L‖ * ‖U n - (A + ξ)‖) +
        ‖(projHo bHo n).compLp (L.compLp (A + ξ)) - L.compLp (A + ξ)‖) atTop (𝓝 0) := by
      simpa using ((hRn.mul hU.norm).add ((tendsto_iff_norm_sub_tendsto_zero.1 hU).const_mul
        ‖L‖)).add (tendsto_iff_norm_sub_tendsto_zero.1 hproj)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    have hsplit : (projHo bHo n).compLp
        ((sys.residualMap (truncHSOp bHo bH T n)).compLp (U n)) - L.compLp (A + ξ) =
        (projHo bHo n).compLp ((sys.residualMap (truncHSOp bHo bH T n) - L).compLp (U n) +
          L.compLp (U n - (A + ξ))) +
          ((projHo bHo n).compLp (L.compLp (A + ξ)) - L.compLp (A + ξ)) := by
      rw [sub_compLp_eq, compLp_sub_eq L, compLp_add_eq (projHo bHo n),
        compLp_sub_eq (projHo bHo n), compLp_sub_eq (projHo bHo n)]; abel
    rw [hsplit]; refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((ContinuousLinearMap.norm_compLp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_projHo_le bHo n) (norm_nonneg _)).trans_eq
        (one_mul _))).trans ((norm_add_le _ _).trans (add_le_add
          (ContinuousLinearMap.norm_compLp_le _ _) (ContinuousLinearMap.norm_compLp_le _ _)))
  rw [costFunctional_def, residualOut_eq_compLp_residualMap, ← compLp_add_eq]; exact hLn.norm.pow 2

/-- Coordinate score truncation limit for the quadratic cost functional $R_A(T)$. -/
theorem tendsto_score_costFunctional (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ∫ ω, (targetScore μ sys A ξ bHo k ω -
        ∑ ℓ ∈ Finset.range n, HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T (k, ℓ) *
          auxScore μ sys A ξ bH ℓ ω) ^ 2 ∂μ) atTop (𝓝 (costFunctional μ sys A ξ T)) := by
  let v := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T
  refine (tendsto_projHo_residualMap_truncHSOp μ sys A ξ bHo bH T
    (tendsto_const_nhds (x := A + ξ))).congr fun n ↦ ?_
  let Mn := (projHo bHo n).comp (sys.residualMap (truncHSOp bHo bH T n))
  rw [← comp_compLp_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint_k (k : ℕ) : Integrable (fun ω ↦ (targetScore μ sys A ξ bHo k ω -
      ∑ ℓ ∈ Finset.range n, v (k, ℓ) * auxScore μ sys A ξ bH ℓ ω) ^ 2) μ := by
    have hm := (Lp.memLp (targetScore μ sys A ξ bHo k)).sub (memLp_two_finset_sum
      (Finset.range n) fun ℓ _ ↦ (Lp.memLp (auxScore μ sys A ξ bH ℓ)).const_mul (v (k, ℓ)))
    exact (hm.norm.integrable_mul hm.norm).congr (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  rw [← integral_finset_sum_real (Finset.range n) (fun k _ ↦ hint_k k)]; refine integral_congr_ae ?_
  filter_upwards [Mn.coeFn_compLp (A + ξ), targetOut_ae μ sys A ξ, auxOut_ae μ sys A ξ,
    (Finset.eventually_all (Finset.range n)).2 (fun k _ ↦ targetScore_ae μ sys A ξ bHo k),
    (Finset.eventually_all (Finset.range n)).2 (fun ℓ _ ↦ auxScore_ae μ sys A ξ bH ℓ)] with
    ω hMn hY hX hZ hχ
  change ⟪(Mn.compLp (A + ξ)) ω, (Mn.compLp (A + ξ)) ω⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, hMn, ContinuousLinearMap.comp_apply, projHo_apply,
    orthonormal_norm_sum_sq bHo.orthonormal]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [RepresentationSystem.residualMap_apply, inner_sub_right, ← hY, ← hZ k hk, ← hX,
    truncHSOp_apply, bHo.orthonormal.inner_right_sum _ hk]
  congr 2; exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hχ ℓ hℓ]
end Step1Complete

/-! ### Steps 2–4: Input/output coordinates, compressed covariance, matrix $B^n$, and $\delta_n$ -/
section Step2Coords
variable (bHo : HilbertBasis ℕ ℝ Ho)
/-- Componentwise input projection $\mathbf{P}_n = \mathrm{diag}(P_n, \dots, P_n)$. -/
def inputProj (d n : ℕ) : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho) :=
  ∑ i : Fin d, (coordEmbed Ho d i).comp ((projHo bHo n).comp (coordProj Ho d i))
@[simp] theorem inputProj_apply (d n : ℕ) (x : WithLp 2 (Fin d → Ho)) (j : Fin d) :
    inputProj bHo d n x j = projHo bHo n (x j) := by
  change ((∑ i : Fin d, (coordEmbed Ho d i).comp ((projHo bHo n).comp (coordProj Ho d i))) :
      WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)) x j = _
  rw [sum_apply, piLp_sum_apply']; simp only [ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ coordEmbed_apply_ne Ho d hij.symm _)
    (fun hj ↦ False.elim (hj (Finset.mem_univ j))), coordEmbed_apply_self, coordProj_apply]
@[simp] theorem inputProj_adjoint [CompleteSpace Ho] (d n : ℕ) :
    (inputProj bHo d n).adjoint = inputProj bHo d n := by
  change ContinuousLinearMap.adjoint
      (∑ i : Fin d, (coordEmbed Ho d i).comp ((projHo bHo n).comp (coordProj Ho d i))) =
    ∑ i : Fin d, (coordEmbed Ho d i).comp ((projHo bHo n).comp (coordProj Ho d i))
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    coordProj_adjoint, projHo_adjoint, coordEmbed_adjoint, ContinuousLinearMap.comp_assoc]
theorem norm_inputProj_le (d n : ℕ) : ‖inputProj bHo d n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]; exact Finset.sum_le_sum fun j _ ↦ by
      rw [inputProj_apply]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_projHo_apply_le bHo n _) 2
/-- Strong convergence `inputProj bHo d n x → x` on `WithLp 2 (Fin d → Ho)` as `n → ∞`. -/
theorem tendsto_inputProj (d : ℕ) (x : WithLp 2 (Fin d → Ho)) :
    Tendsto (fun n ↦ inputProj bHo d n x) atTop (𝓝 x) := by
  have hsum : (fun n ↦ inputProj bHo d n x) =
      fun n ↦ ∑ i : Fin d, coordEmbed Ho d i (projHo bHo n (coordProj Ho d i x)) := by
    ext n j; change ((∑ i : Fin d, (coordEmbed Ho d i).comp
      ((projHo bHo n).comp (coordProj Ho d i))) :
        WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)) x j = _; rw [sum_apply]; rfl
  rw [hsum]; conv_rhs => rw [← sum_coordEmbed_coordProj Ho d x]
  exact tendsto_finset_sum_seq Finset.univ fun i _ ↦
    (coordEmbed Ho d i).continuous.tendsto _ |>.comp (tendsto_projHo bHo (coordProj Ho d i x))
/-- Input Fourier coefficient vector $F_{1:n}(u) \in \mathbb{R}^{d \times n}$. -/
def inputCoord (n : ℕ) (u : WithLp 2 (Fin d → Ho)) : Fin d × Fin n → ℝ :=
  fun p ↦ ⟪bHo p.2.1, u p.1⟫_ℝ
@[simp] theorem inputCoord_apply (n : ℕ) (u : WithLp 2 (Fin d → Ho)) (p : Fin d × Fin n) :
    inputCoord bHo n u p = ⟪bHo p.2.1, u p.1⟫_ℝ := by rfl
private lemma inputCoord_eq_inner_coordEmbed (n : ℕ) (u : WithLp 2 (Fin d → Ho))
    (p : Fin d × Fin n) : inputCoord bHo n u p = ⟪coordEmbed Ho d p.1 (bHo p.2.1), u⟫_ℝ := by
  rw [inner_coordEmbed_left, coordProj_apply, inputCoord_apply]
theorem inputProj_eq_sum_inputCoord (n : ℕ) (u : WithLp 2 (Fin d → Ho)) : inputProj bHo d n u =
    ∑ p : Fin d × Fin n, inputCoord bHo n u p • coordEmbed Ho d p.1 (bHo p.2.1) := by
  ext j
  rw [inputProj_apply, projHo_apply, Fintype.sum_prod_type, piLp_sum_apply', Finset.sum_eq_single j]
  · rw [piLp_sum_apply', ← Fin.sum_univ_eq_sum_range (fun k ↦ ⟪bHo k, u j⟫_ℝ • bHo k) n]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PiLp.smul_apply, coordEmbed_apply_self, inputCoord_apply]
  · intro i _ hij; rw [piLp_sum_apply']; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [PiLp.smul_apply, coordEmbed_apply_ne Ho d hij.symm, smul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
/-- Finite-dimensional test vector $g^{(n)}(w) = \sum_{(i, m)} w_{(i, m)} \iota_i(\phi_m)$. -/
def testVec (n : ℕ) (w : Fin d × Fin n → ℝ) : WithLp 2 (Fin d → Ho) :=
  ∑ p : Fin d × Fin n, w p • coordEmbed Ho d p.1 (bHo p.2.1)
@[simp] theorem inputCoord_testVec (n : ℕ) (w : Fin d × Fin n → ℝ) :
    inputCoord bHo n (testVec bHo n w) = w := by
  ext q; rw [inputCoord_eq_inner_coordEmbed]; dsimp only [testVec]
  rw [inner_sum, Finset.sum_eq_single q]
  · rw [inner_smul_right, inner_coordEmbed_left, coordProj_coordEmbed_self,
      real_inner_self_eq_norm_sq, bHo.orthonormal.1 q.2.1]; ring
  · intro p _ hpq; rw [inner_smul_right, inner_coordEmbed_left]; by_cases h1 : q.1 = p.1
    · have h2 : q.2.1 ≠ p.2.1 := fun h2' ↦ hpq (Prod.ext h1.symm (Fin.ext h2'.symm))
      rcases q with ⟨i, k⟩; rcases p with ⟨j, m⟩; dsimp at h1 h2; subst h1
      rw [coordProj_coordEmbed_self, bHo.orthonormal.2 h2, mul_zero]
    · rw [coordProj_coordEmbed_ne Ho d h1, inner_zero_right, mul_zero]
  · intro hq; exact False.elim (hq (Finset.mem_univ q))
@[simp] theorem inputProj_testVec (n : ℕ) (w : Fin d × Fin n → ℝ) :
    inputProj bHo d n (testVec bHo n w) = testVec bHo n w := by
  rw [inputProj_eq_sum_inputCoord, inputCoord_testVec]; rfl
/-- Compressed finite-rank covariance operator $\Sigma_U^{(n)}$. -/
def compressedCovOp (n : ℕ) (U : SourceSpace Ω Ho μ d) :
    WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho) :=
  (inputProj bHo d n).comp ((covOp μ U).comp (inputProj bHo d n))
theorem compressedCovOp_def (n : ℕ) (U : SourceSpace Ω Ho μ d) :
    compressedCovOp μ bHo n U = (inputProj bHo d n).comp ((covOp μ U).comp (inputProj bHo d n)) :=
  by rfl
/-- Quadratic-form agreement of `compressedCovOp` on elements fixed by `inputProj bHo d n`. -/
theorem inner_compressedCovOp_of_fixed [CompleteSpace Ho] (n : ℕ) (U : SourceSpace Ω Ho μ d)
    {g : WithLp 2 (Fin d → Ho)} (hg : inputProj bHo d n g = g) :
    ⟪g, compressedCovOp μ bHo n U g⟫_ℝ = ⟪g, covOp μ U g⟫_ℝ := by
  rw [compressedCovOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, inputProj_adjoint, hg]
/-- Finite-dimensional coordinate second-moment matrix. -/
def coordMomentMatrix (n : ℕ) (U₁ U₂ : SourceSpace Ω Ho μ d) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ :=
  Matrix.of fun p q ↦ ∫ ω, inputCoord bHo n (U₁ ω) p * inputCoord bHo n (U₂ ω) q ∂μ
theorem coordMomentMatrix_apply [CompleteSpace Ho] (n : ℕ) (U₁ U₂ : SourceSpace Ω Ho μ d)
    (p q : Fin d × Fin n) : coordMomentMatrix μ bHo n U₁ U₂ p q = ⟪coordEmbed Ho d p.1 (bHo p.2.1),
      secondMomentOp μ U₁ U₂ (coordEmbed Ho d q.1 (bHo q.2.1))⟫_ℝ := by
  dsimp only [coordMomentMatrix]; rw [Matrix.of_apply, inner_secondMomentOp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [inputCoord_eq_inner_coordEmbed, inputCoord_eq_inner_coordEmbed, real_inner_comm (U₂ ω)]
theorem dotProduct_coordMomentMatrix_mulVec [CompleteSpace Ho] (n : ℕ) (U : SourceSpace Ω Ho μ d)
    (w : Fin d × Fin n → ℝ) : w ⬝ᵥ (coordMomentMatrix μ bHo n U U).mulVec w =
      ⟪testVec bHo n w, covOp μ U (testVec bHo n w)⟫_ℝ := by
  dsimp only [testVec]; rw [map_sum, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, covOp_def,
    ← coordMomentMatrix_apply]; ring
end Step2Coords

/-- Truncated output coordinate map $\Pi_n^{\mathrm{coef}}$. -/
def outputCoord (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H) (n : ℕ)
    (z : WithLp 2 (Ho × StrongDual ℝ H)) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun k : Fin n ↦ ⟪bHo k.1, z.fst⟫_ℝ) (fun ℓ : Fin n ↦ z.snd (bH ℓ.1))
@[simp] theorem outputCoord_inl (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H) (n : ℕ)
    (z : WithLp 2 (Ho × StrongDual ℝ H)) (k : Fin n) :
    outputCoord bHo bH n z (Sum.inl k) = ⟪bHo k.1, z.fst⟫_ℝ := by rfl
@[simp] theorem outputCoord_inr (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H) (n : ℕ)
    (z : WithLp 2 (Ho × StrongDual ℝ H)) (ℓ : Fin n) :
    outputCoord bHo bH n z (Sum.inr ℓ) = z.snd (bH ℓ.1) := by rfl
private lemma outputCoord_add (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H) (n : ℕ)
    (z₁ z₂ : WithLp 2 (Ho × StrongDual ℝ H)) :
    outputCoord bHo bH n (z₁ + z₂) = outputCoord bHo bH n z₁ + outputCoord bHo bH n z₂ := by
  ext (k | ℓ); · change ⟪bHo k.1, z₁.fst + z₂.fst⟫_ℝ = _; rw [inner_add_right]; rfl
  · rfl
section RepTrunc
variable [CompleteSpace Ho] [CompleteSpace H] (sys : RepresentationSystem Ho H V₂ d)
section MatrixDefs
variable (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H)
/-- Finite-dimensional representation truncation matrix $B^n$. -/
def repTruncMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin d × Fin n) ℝ :=
  Matrix.of fun r p ↦ outputCoord bHo bH n (sys.fullOp (coordEmbed Ho d p.1 (bHo p.2.1))) r
@[simp] theorem repTruncMatrix_inl (n : ℕ) (k : Fin n) (p : Fin d × Fin n) :
    repTruncMatrix sys bHo bH n (Sum.inl k) p =
      ⟪bHo k.1, sys.S₁ (coordEmbed Ho d p.1 (bHo p.2.1))⟫_ℝ := by
  dsimp only [repTruncMatrix]
  rw [Matrix.of_apply, outputCoord_inl, RepresentationSystem.fullOp_fst]
@[simp] theorem repTruncMatrix_inr (n : ℕ) (ℓ : Fin n) (p : Fin d × Fin n) :
    repTruncMatrix sys bHo bH n (Sum.inr ℓ) p =
      (sys.auxOp (coordEmbed Ho d p.1 (bHo p.2.1))) (bH ℓ.1) := by
  dsimp only [repTruncMatrix]
  rw [Matrix.of_apply, outputCoord_inr, RepresentationSystem.fullOp_snd]
theorem repTruncMatrix_mulVec_inputCoord (n : ℕ) (u : WithLp 2 (Fin d → Ho)) :
    (repTruncMatrix sys bHo bH n).mulVec (inputCoord bHo n u) =
      outputCoord bHo bH n (sys.fullOp (inputProj bHo d n u)) := by
  rw [inputProj_eq_sum_inputCoord, map_sum]
  have hsum (s : Finset (Fin d × Fin n)) : outputCoord bHo bH n
      (∑ p ∈ s, inputCoord bHo n u p • sys.fullOp (coordEmbed Ho d p.1 (bHo p.2.1))) =
      ∑ p ∈ s, inputCoord bHo n u p •
        outputCoord bHo bH n (sys.fullOp (coordEmbed Ho d p.1 (bHo p.2.1))) := by
    induction s using Finset.induction_on with
    | empty => ext (k | ℓ) <;> simp
    | insert p s hp ih =>
      have hsm : ∀ (c : ℝ) (z : WithLp 2 (Ho × StrongDual ℝ H)),
          outputCoord bHo bH n (c • z) = c • outputCoord bHo bH n z := fun c z ↦ by
        ext (k | ℓ); · change ⟪bHo k.1, c • z.fst⟫_ℝ = _; rw [inner_smul_right]; rfl
        · rfl
      rw [Finset.sum_insert hp, outputCoord_add, hsm, ih, Finset.sum_insert hp]
  simp_rw [map_smul]; rw [hsum]; ext r; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by
    dsimp only [repTruncMatrix]; rw [Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.of_apply]
/-- Finite-dimensional residual weight vector $\mathbf{v}_{n, k} \in \mathbb{R}^{d \times n}$. -/
def vVec (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) (n : ℕ) (k : Fin n) : Fin d × Fin n → ℝ :=
  fun p ↦ repTruncMatrix sys bHo bH n (Sum.inl k) p - ∑ ℓ : Fin n,
    HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T (k.1, ℓ.1) *
      repTruncMatrix sys bHo bH n (Sum.inr ℓ) p
theorem vVec_dotProduct_inputCoord (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) (n : ℕ) (k : Fin n)
    (u : WithLp 2 (Fin d → Ho)) : vVec sys bHo bH T n k ⬝ᵥ inputCoord bHo n u =
      ⟪bHo k.1, sys.residualMap (truncHSOp bHo bH T n) (inputProj bHo d n u)⟫_ℝ := by
  let v := HilbertSchmidtOp.matrixEquiv (hilbertBasis bH) bHo T
  have hinl : (fun p ↦ repTruncMatrix sys bHo bH n (Sum.inl k) p) ⬝ᵥ inputCoord bHo n u =
      ⟪bHo k.1, sys.S₁ (inputProj bHo d n u)⟫_ℝ := by
    simpa [Matrix.mulVec] using congr_fun (repTruncMatrix_mulVec_inputCoord sys bHo bH n u) (.inl k)
  have hinr (ℓ : Fin n) : (fun p ↦ repTruncMatrix sys bHo bH n (Sum.inr ℓ) p) ⬝ᵥ
      inputCoord bHo n u = (sys.auxOp (inputProj bHo d n u)) (bH ℓ.1) := by
    simpa [Matrix.mulVec] using congr_fun (repTruncMatrix_mulVec_inputCoord sys bHo bH n u) (.inr ℓ)
  have hdot : vVec sys bHo bH T n k ⬝ᵥ inputCoord bHo n u =
      ⟪bHo k.1, sys.S₁ (inputProj bHo d n u)⟫_ℝ -
        ∑ ℓ : Fin n, v (k.1, ℓ.1) * (sys.auxOp (inputProj bHo d n u)) (bH ℓ.1) := by
    rw [← hinl]; simp only [dotProduct, vVec, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← hinr ℓ, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, RepresentationSystem.residualMap_apply, inner_sub_right, truncHSOp_apply,
    bHo.orthonormal.inner_right_sum _ (Finset.mem_range.2 k.2), ← Fin.sum_univ_eq_sum_range
      (fun ℓ ↦ v (k.1, ℓ) * (sys.auxOp (inputProj bHo d n u)) (bH ℓ)) n]
end MatrixDefs
/-- Pointwise truncation residual $\delta_n(A)(\omega) \in \mathbb{R}^{n \oplus n}$. -/
def truncError {μ : Measure Ω} (A ξ : SourceSpace Ω Ho μ d) (bHo : HilbertBasis ℕ ℝ Ho)
    (bH : HilbertBasis ℕ ℝ H) (n : ℕ) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  outputCoord bHo bH n (sys.fullOp ((A ω + ξ ω) - inputProj bHo d n (A ω + ξ ω)))
/-- Exact score decomposition into $B^n(F_{1:n}(A) + F_{1:n}(\xi)) + \delta_n$. -/
theorem scoreVec_ae_eq_repTruncMatrix_add_truncError (A ξ : SourceSpace Ω Ho μ d)
    (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H) (n : ℕ) :
    ∀ᵐ ω ∂μ, Sum.elim (fun k : Fin n ↦ targetScore μ sys A ξ bHo k.1 ω)
        (fun ℓ : Fin n ↦ auxScore μ sys A ξ bH ℓ.1 ω) =
      (repTruncMatrix sys bHo bH n).mulVec (inputCoord bHo n (A ω) + inputCoord bHo n (ξ ω)) +
        truncError sys A ξ bHo bH n ω := by
  filter_upwards [eventually_all.2 fun k : Fin n ↦ targetScore_ae μ sys A ξ bHo k.1,
    eventually_all.2 fun ℓ : Fin n ↦ auxScore_ae μ sys A ξ bH ℓ.1,
    targetOut_ae μ sys A ξ, auxOut_ae μ sys A ξ, Lp.coeFn_add A ξ] with ω hZ hX hY hAω hadd
  have hcoord : inputCoord bHo n (A ω) + inputCoord bHo n (ξ ω) = inputCoord bHo n (A ω + ξ ω) := by
    ext p; simp [inner_add_right]
  dsimp only [truncError]; rw [hcoord, repTruncMatrix_mulVec_inputCoord, ← outputCoord_add,
    ← map_add, add_sub_cancel, ← Pi.add_apply, ← hadd]
  ext (k | ℓ)
  · simp only [Sum.elim_inl, hZ k, hY, outputCoord_inl, RepresentationSystem.fullOp_fst]
  · simp only [Sum.elim_inr, hX ℓ, hAω, outputCoord_inr, RepresentationSystem.fullOp_snd]
/-- $L^2$-vanishing of the truncation residual $\delta_n$. -/
theorem tendsto_integral_truncError_sq (A ξ : SourceSpace Ω Ho μ d)
    (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∑ r : Fin n ⊕ Fin n, (truncError sys A ξ bHo bH n ω r) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let bDual := hilbertBasis bH
  have hLp_lim : Tendsto (fun n : ℕ ↦ (‖sys.S₁‖ ^ 2 + ‖sys.auxOp‖ ^ 2) *
      ‖(A + ξ) - (inputProj bHo d n).compLp (A + ξ)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_compLp_of_strong μ
      (norm_inputProj_le bHo d) (tendsto_inputProj bHo d) (A + ξ))).congr fun _ ↦ norm_sub_rev _ _
    simpa using (h0.pow 2).const_mul (‖sys.S₁‖ ^ 2 + ‖sys.auxOp‖ ^ 2)
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun n ↦ ?_) hLp_lim
  let Wn : SourceSpace Ω Ho μ d := (A + ξ) - (inputProj bHo d n).compLp (A + ξ)
  rcases integral_sum_inner_compLp_sq_le μ bHo sys.S₁ Wn n with ⟨hi₁, hb₁⟩
  rcases integral_sum_inner_compLp_sq_le μ bDual sys.auxOp Wn n with ⟨hi₂, hb₂⟩
  have heq : (∫ ω, ∑ r : Fin n ⊕ Fin n, (truncError sys A ξ bHo bH n ω r) ^ 2 ∂μ) =
      ∫ ω, ((∑ k : Fin n, ⟪bHo k.1, sys.S₁ (Wn ω)⟫_ℝ ^ 2) +
        ∑ ℓ : Fin n, ⟪bDual ℓ.1, sys.auxOp (Wn ω)⟫_ℝ ^ 2) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (A + ξ) ((inputProj bHo d n).compLp (A + ξ)),
      (inputProj bHo d n).coeFn_compLp (A + ξ), Lp.coeFn_add A ξ] with ω hsub hPn hadd
    have hWω : (A ω + ξ ω) - inputProj bHo d n (A ω + ξ ω) = Wn ω := by
      rw [hsub, Pi.sub_apply, hPn, hadd, Pi.add_apply]
    change (∑ r : Fin n ⊕ Fin n, (truncError sys A ξ bHo bH n ω r) ^ 2) = _
    rw [Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [truncError]
      rw [hWω, outputCoord_inl, RepresentationSystem.fullOp_fst]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp only [truncError]
      rw [hWω, outputCoord_inr, RepresentationSystem.fullOp_snd, inner_hilbertBasis]
  rw [heq, integral_add hi₁ hi₂, add_mul]; exact add_le_add hb₁ hb₂
/-- Finite-dimensional quadratic-form limit for the reconstruction cost $R_A(T)$. -/
theorem tendsto_quadForm_costFunctional (A ξ : SourceSpace Ω Ho μ d)
    (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    Tendsto (fun n : ℕ ↦ ∑ k : Fin n, vVec sys bHo bH T n k ⬝ᵥ
        (coordMomentMatrix μ bHo n (A + ξ) (A + ξ)).mulVec (vVec sys bHo bH T n k))
      atTop (𝓝 (costFunctional μ sys A ξ T)) := by
  let W := A + ξ; refine (tendsto_projHo_residualMap_truncHSOp μ sys A ξ bHo bH T
    (tendsto_compLp_of_strong μ (norm_inputProj_le bHo d) (tendsto_inputProj bHo d) W)).congr
    fun n ↦ ?_
  let Mn := ((projHo bHo n).comp (sys.residualMap (truncHSOp bHo bH T n))).comp (inputProj bHo d n)
  rw [show (projHo bHo n).compLp ((sys.residualMap (truncHSOp bHo bH T n)).compLp
      ((inputProj bHo d n).compLp W)) = Mn.compLp W by rw [← comp_compLp_eq, ← comp_compLp_eq],
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [dotProduct_coordMomentMatrix_mulVec, inner_covOp_self]
  have hint_k (k : Fin n) :
      Integrable (fun ω ↦ ⟪testVec bHo n (vVec sys bHo bH T n k), W ω⟫_ℝ ^ 2) μ := by
    let gk := (innerSL ℝ (testVec bHo n (vVec sys bHo bH T n k))).compLp W
    exact ((Lp.memLp gk).norm.integrable_mul (Lp.memLp gk).norm).congr
      ((innerSL ℝ (testVec bHo n (vVec sys bHo bH T n k))).coeFn_compLp W |>.mono fun ω hω ↦ by
        change ‖gk ω‖ * ‖gk ω‖ = _; rw [hω, innerSL_apply_apply, Real.norm_eq_abs, ← sq, sq_abs])
  rw [← integral_finset_sum_real Finset.univ (fun k _ ↦ hint_k k)]
  refine integral_congr_ae ((Mn.coeFn_compLp W).mono fun ω hω ↦ ?_)
  change ⟪(Mn.compLp W) ω, (Mn.compLp W) ω⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, hω]; dsimp only [Mn]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, projHo_apply,
    orthonormal_norm_sum_sq bHo.orthonormal, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ ⟪bHo k, sys.residualMap (truncHSOp bHo bH T n) (inputProj bHo d n (W ω))⟫_ℝ ^ 2) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← vVec_dotProduct_inputCoord]; congr 1; dsimp only [testVec]; rw [sum_inner, dotProduct]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [inner_smul_left, conj_trivial, ← inputCoord_eq_inner_coordEmbed]
end RepTrunc

/-! ### Steps 5–7 & Main Theorems: Orthogonality, Continuity, and Envelope Extremal Principle -/
theorem stabilitySet_nonempty_of_mem_closure {A : SourceSpace Ω Ho μ d}
    {𝒜 : Set (SourceSpace Ω Ho μ d)} (hA : A ∈ closure (stabilitySet μ A 𝒜)) :
    (stabilitySet μ A 𝒜).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; intro hemp; rw [hemp, closure_empty] at hA; exact hA
private lemma admissible_insert_stabilitySet {A : SourceSpace Ω Ho μ d}
    {𝒜 : Set (SourceSpace Ω Ho μ d)} {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d} (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    A ∈ closure 𝒜 ∧ IsAdmissibleBaseline μ (insert A (stabilitySet μ A 𝒜)) covξ ξ :=
  have hA_cl := closure_mono (stabilitySet_subset μ A 𝒜) hA
  ⟨hA_cl, hξ.mono μ fun _ hU ↦ hU.elim (fun h ↦ h ▸ hA_cl)
    (fun h ↦ subset_closure (stabilitySet_subset μ A 𝒜 h))⟩
private lemma sSup_image_eq_biSup_nonneg {α : Type*} {S : Set α} {f : α → ℝ} (hne : S.Nonempty)
    (hbdd : BddAbove (f '' S)) (hnn : ∀ a ∈ S, 0 ≤ f a) : sSup (f '' S) = ⨆ a ∈ S, f a := by
  classical rcases hbdd with ⟨M, hM⟩; rcases hne with ⟨a₀, ha₀⟩
  have hs : BddAbove (Set.range fun i : S ↦ f i) := ⟨M, fun _ ⟨i, h⟩ ↦ h ▸ hM ⟨i, i.2, rfl⟩⟩
  exact csSup_image hs (Real.sSup_empty.trans_le ((hnn a₀ ha₀).trans (le_ciSup hs ⟨a₀, ha₀⟩)))
section Steps5To7
variable [CompleteSpace Ho] {A A' : SourceSpace Ω Ho μ d} {𝒜 𝒮 : Set (SourceSpace Ω Ho μ d)}
  {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
  {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
theorem coordMomentMatrix_eq_zero_of_secondMomentOp_eq_zero (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ)
    (U : SourceSpace Ω Ho μ d) (ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d)
    (h0 : secondMomentOp μ U (ξ U) = 0) : coordMomentMatrix μ bHo n U (ξ U) = 0 := by
  ext p q; rw [coordMomentMatrix_apply, h0, zero_apply, inner_zero_right, Matrix.zero_apply]
theorem coordMomentMatrix_baseline_eq (bHo : HilbertBasis ℕ ℝ Ho) (n : ℕ)
    {U₁ U₂ : SourceSpace Ω Ho μ d} (h₁ : covOp μ (ξ U₁) = covξ) (h₂ : covOp μ (ξ U₂) = covξ) :
    coordMomentMatrix μ bHo n (ξ U₁) (ξ U₁) = coordMomentMatrix μ bHo n (ξ U₂) (ξ U₂) := by
  ext p q; rw [coordMomentMatrix_apply, coordMomentMatrix_apply, ← covOp_def, ← covOp_def, h₁, h₂]
section WithSystem
variable [CompleteSpace H] (sys : RepresentationSystem Ho H V₂ d)
theorem abs_costFunctional_zero_sub_le (U₁ U₂ : SourceSpace Ω Ho μ d)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    |costFunctional μ sys U₁ 0 T - costFunctional μ sys U₂ 0 T| ≤
      (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) ^ 2 * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖) := by
  let L := sys.residualMap T
  have h0 (U : SourceSpace Ω Ho μ d) : costFunctional μ sys U 0 T = ‖L.compLp U‖ ^ 2 := by
    rw [costFunctional_def, residualOut_eq_compLp_residualMap, compLp_zero_eq, add_zero]
  rw [h0 U₁, h0 U₂, (by ring : ‖L.compLp U₁‖ ^ 2 - ‖L.compLp U₂‖ ^ 2 =
      (‖L.compLp U₁‖ - ‖L.compLp U₂‖) * (‖L.compLp U₁‖ + ‖L.compLp U₂‖)),
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hsub : |‖L.compLp U₁‖ - ‖L.compLp U₂‖| ≤ ‖L‖ * ‖U₁ - U₂‖ := (abs_norm_sub_norm_le _ _).trans
    ((by rw [← compLp_sub_eq] : ‖L.compLp U₁ - L.compLp U₂‖ = _).trans_le (L.norm_compLp_le _))
  have hsum : ‖L.compLp U₁‖ + ‖L.compLp U₂‖ ≤ ‖L‖ * (‖U₁‖ + ‖U₂‖) :=
    (add_le_add (L.norm_compLp_le U₁) (L.norm_compLp_le U₂)).trans_eq (by ring)
  refine ((mul_le_mul hsub hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring : _ = ‖L‖ ^ 2 * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg L) (sys.norm_residualMap_le T) 2)
      (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
theorem sum_vVec_coordMomentMatrix_le (bHo : HilbertBasis ℕ ℝ Ho) (bH : HilbertBasis ℕ ℝ H)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) (n : ℕ) (hA' : A' ∈ stabilitySet μ A 𝒜) :
    (∑ k : Fin n, vVec sys bHo bH T n k ⬝ᵥ
      (coordMomentMatrix μ bHo n A' A').mulVec (vVec sys bHo bH T n k)) ≤ ∑ k : Fin n,
        vVec sys bHo bH T n k ⬝ᵥ (coordMomentMatrix μ bHo n A A).mulVec (vVec sys bHo bH T n k) :=
  Finset.sum_le_sum fun _ _ ↦ by
    rw [dotProduct_coordMomentMatrix_mulVec, dotProduct_coordMomentMatrix_mulVec]
    exact ((mem_stabilitySet_iff μ).1 hA').2 _
section SeparableHo
variable [SeparableSpace Ho] (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho)
private lemma exists_countable_basis : ∃ (w : Set Ho) (_ : Countable w),
    Nonempty (HilbertBasis w ℝ Ho) := by
  obtain ⟨w, bHo, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Ho)
  exact ⟨w, countable_of_orthonormal_separable bHo.orthonormal, ⟨bHo⟩⟩
theorem inner_compLp_residualMap_eq_zero (U V : SourceSpace Ω Ho μ d)
    (h0 : secondMomentOp μ U V = 0) :
    ⟪(sys.residualMap T).compLp U, (sys.residualMap T).compLp V⟫_ℝ = 0 := by
  obtain ⟨w, _, ⟨bHo⟩⟩ := exists_countable_basis (Ho := Ho); let L := sys.residualMap T
  have hint : ⟪L.compLp U, L.compLp V⟫_ℝ = ∫ ω, ⟪L (U ω), L (V ω)⟫_ℝ ∂μ := by
    rw [L2.inner_def]; exact integral_congr_ae
      (((L.coeFn_compLp U).and (L.coeFn_compLp V)).mono fun _ ⟨h1, h2⟩ ↦ by
        change ⟪(L.compLp U) _, (L.compLp V) _⟫_ℝ = _; rw [h1, h2])
  rw [hint, (integral_inner_compLp_eq_tsum μ bHo L U V).2, h0]; simp
theorem norm_compLp_residualMap_sq_eq {U₁ U₂ : SourceSpace Ω Ho μ d}
    (h₁ : covOp μ (ξ U₁) = covξ) (h₂ : covOp μ (ξ U₂) = covξ) :
    ‖(sys.residualMap T).compLp (ξ U₁)‖ ^ 2 = ‖(sys.residualMap T).compLp (ξ U₂)‖ ^ 2 := by
  obtain ⟨w, _, ⟨bHo⟩⟩ := exists_countable_basis (Ho := Ho)
  rw [norm_sq_compLp_eq_tsum μ bHo (sys.residualMap T) (ξ U₁),
    norm_sq_compLp_eq_tsum μ bHo (sys.residualMap T) (ξ U₂), h₁, h₂]
theorem costFunctional_eq_add_baseline (U ξ₀ : SourceSpace Ω Ho μ d)
    (h0 : secondMomentOp μ U ξ₀ = 0) : costFunctional μ sys U ξ₀ T =
      costFunctional μ sys U 0 T + ‖(sys.residualMap T).compLp ξ₀‖ ^ 2 := by
  rw [costFunctional_def, costFunctional_def, residualOut_eq_compLp_residualMap,
    residualOut_eq_compLp_residualMap, compLp_zero_eq, add_zero, norm_add_sq_real,
    inner_compLp_residualMap_eq_zero μ sys T U ξ₀ h0]; ring
theorem costFunctional_sub_eq_baseline_free (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ)
    {A' A'' : SourceSpace Ω Ho μ d} (hA' : A' ∈ 𝒮) (hA'' : A'' ∈ 𝒮) :
    costFunctional μ sys A' (ξ A') T - costFunctional μ sys A'' (ξ A'') T =
      costFunctional μ sys A' 0 T - costFunctional μ sys A'' 0 T := by
  rcases (isAdmissibleBaseline_iff μ).1 hξ A' hA' with ⟨hc₁, hm₁⟩
  rcases (isAdmissibleBaseline_iff μ).1 hξ A'' hA'' with ⟨hc₂, hm₂⟩
  rw [costFunctional_eq_add_baseline μ sys T A' (ξ A') hm₁,
    costFunctional_eq_add_baseline μ sys T A'' (ξ A'') hm₂,
    norm_compLp_residualMap_sq_eq μ sys T hc₁ hc₂]; ring
/-- Quantitative local Lipschitz bound for `costFunctional` under an admissible baseline. -/
theorem abs_costFunctional_sub_le (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ)
    {A' A'' : SourceSpace Ω Ho μ d} (hA' : A' ∈ 𝒮) (hA'' : A'' ∈ 𝒮) :
    |costFunctional μ sys A' (ξ A') T - costFunctional μ sys A'' (ξ A'') T| ≤
      (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) ^ 2 * ‖A' - A''‖ * (‖A'‖ + ‖A''‖) := by
  rw [costFunctional_sub_eq_baseline_free μ sys T hξ hA' hA'']
  exact abs_costFunctional_zero_sub_le μ sys A' A'' T
/-- Sequential source continuity of $A \mapsto R_A(T)$ on `𝒮` under an admissible baseline. -/
theorem tendsto_costFunctional (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ)
    {A : SourceSpace Ω Ho μ d} (hA : A ∈ 𝒮) {u : ℕ → SourceSpace Ω Ho μ d} (hu : ∀ n, u n ∈ 𝒮)
    (hlim : Tendsto u atTop (𝓝 A)) : Tendsto (fun n ↦ costFunctional μ sys (u n) (ξ (u n)) T)
      atTop (𝓝 (costFunctional μ sys A (ξ A) T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; let C := (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) ^ 2
  have h0 : Tendsto (fun n ↦ C * ‖u n - A‖ * (‖u n‖ + ‖A‖)) atTop (𝓝 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C).mul
      (hlim.norm.add (tendsto_const_nhds (x := ‖A‖))))
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (Real.norm_eq_abs _).trans_le (abs_costFunctional_sub_le μ sys T hξ (hu n) hA)) h0
/-- Topological continuity (`ContinuousOn`) of $A \mapsto R_A(T)$ on `𝒮`. -/
theorem continuousOn_costFunctional (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ) :
    ContinuousOn (fun A ↦ costFunctional μ sys A (ξ A) T) 𝒮 :=
  continuousOn_iff_continuous_domRestrict.2 <| SeqContinuous.continuous fun u x hux ↦
    tendsto_costFunctional μ sys T hξ x.2 (fun n ↦ (u n).2)
      (continuous_subtype_val.tendsto x |>.comp hux)
theorem costFunctional_zero_le_of_covOp_le
    (hle : ∀ g : WithLp 2 (Fin d → Ho), ⟪g, covOp μ A' g⟫_ℝ ≤ ⟪g, covOp μ A g⟫_ℝ) :
    costFunctional μ sys A' 0 T ≤ costFunctional μ sys A 0 T := by
  obtain ⟨w, _, ⟨bHo⟩⟩ := exists_countable_basis (Ho := Ho); let L := sys.residualMap T
  have h0 (U : SourceSpace Ω Ho μ d) : costFunctional μ sys U 0 T = ‖L.compLp U‖ ^ 2 := by
    rw [costFunctional_def, residualOut_eq_compLp_residualMap, compLp_zero_eq, add_zero]
  rw [h0 A', h0 A, norm_sq_compLp_eq_tsum μ bHo L A', norm_sq_compLp_eq_tsum μ bHo L A]
  exact (summable_inner_compLp μ bHo L A').tsum_le_tsum
    (fun k ↦ hle (L.adjoint (bHo k))) (summable_inner_compLp μ bHo L A)
/-- Unconditional envelope upper bound `R_{A'}(T) ≤ R_A(T)` for `A' ∈ stabilitySet μ A 𝒜`. -/
theorem costFunctional_le_of_mem_stabilitySet
    (hξ : IsAdmissibleBaseline μ (insert A (stabilitySet μ A 𝒜)) covξ ξ)
    (hA' : A' ∈ stabilitySet μ A 𝒜) :
    costFunctional μ sys A' (ξ A') T ≤ costFunctional μ sys A (ξ A) T := by
  have hsub := costFunctional_sub_eq_baseline_free μ sys T hξ
    (Set.mem_insert_of_mem A hA') (Set.mem_insert A _)
  linarith [costFunctional_zero_le_of_covOp_le μ sys T (((mem_stabilitySet_iff μ).1 hA').2)]
theorem bddAbove_costFunctional_stabilitySet
    (hξ : IsAdmissibleBaseline μ (insert A (stabilitySet μ A 𝒜)) covξ ξ) :
    BddAbove ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) :=
  ⟨costFunctional μ sys A (ξ A) T, fun _ ⟨_, hA', h⟩ ↦
    h ▸ costFunctional_le_of_mem_stabilitySet μ sys T hξ hA'⟩
/-- **Envelope Extremal Principle** (sharp repaired Theorem 2.7). -/
theorem envelope_extremal_principle (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) =
      costFunctional μ sys A (ξ A) T := by
  rcases admissible_insert_stabilitySet μ hA hξ with ⟨hA_cl, hξ_ins⟩
  have hbdd := bddAbove_costFunctional_stabilitySet μ sys T hξ_ins
  refine le_antisymm (csSup_le ((stabilitySet_nonempty_of_mem_closure μ hA).image _)
    fun _ ⟨_, hA', h⟩ ↦ h ▸ costFunctional_le_of_mem_stabilitySet μ sys T hξ_ins hA') ?_
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 hA
  exact le_of_tendsto' (tendsto_costFunctional μ sys T hξ hA_cl
    (fun n ↦ subset_closure (stabilitySet_subset μ A 𝒜 (hu_mem n))) hu_lim)
    fun n ↦ le_csSup hbdd ⟨u n, hu_mem n, rfl⟩
/-- Indexed-supremum (`⨆`) formulation of the **Envelope Extremal Principle**. -/
theorem envelope_extremal_principle_iSup (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    (⨆ A' ∈ stabilitySet μ A 𝒜, costFunctional μ sys A' (ξ A') T) =
      costFunctional μ sys A (ξ A) T := by
  rw [← sSup_image_eq_biSup_nonneg (stabilitySet_nonempty_of_mem_closure μ hA)
    (bddAbove_costFunctional_stabilitySet μ sys T (admissible_insert_stabilitySet μ hA hξ).2)
    (fun U _ ↦ costFunctional_nonneg μ sys U (ξ U) T), envelope_extremal_principle μ sys T hA hξ]
/-- Specialization of the **Envelope Extremal Principle** when `A ∈ 𝒜`. -/
theorem envelope_extremal_principle_of_mem (hA : A ∈ 𝒜)
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) =
      costFunctional μ sys A (ξ A) T :=
  envelope_extremal_principle μ sys T (subset_closure (self_mem_stabilitySet μ hA)) hξ
/-- Indexed-supremum (`⨆`) specialization of the **Envelope Extremal Principle** when `A ∈ 𝒜`. -/
theorem envelope_extremal_principle_iSup_of_mem (hA : A ∈ 𝒜)
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    (⨆ A' ∈ stabilitySet μ A 𝒜, costFunctional μ sys A' (ξ A') T) =
      costFunctional μ sys A (ξ A) T :=
  envelope_extremal_principle_iSup μ sys T (subset_closure (self_mem_stabilitySet μ hA)) hξ
/-- **Closure Invariance Corollary** (sharp repaired Corollary 2.8). -/
theorem envelope_extremal_closure_eq (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) =
      sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A (closure 𝒜)) := by
  have hξ_cl : IsAdmissibleBaseline μ (closure (closure 𝒜)) covξ ξ := by rwa [closure_closure]
  rw [envelope_extremal_principle μ sys T hA hξ,
    envelope_extremal_principle_of_mem μ sys T (closure_mono (stabilitySet_subset μ A 𝒜) hA) hξ_cl]
/-- Indexed-supremum (`⨆`) formulation of the **Closure Invariance Corollary**. -/
theorem envelope_extremal_closure_iSup_eq (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ) :
    (⨆ A' ∈ stabilitySet μ A 𝒜, costFunctional μ sys A' (ξ A') T) =
      (⨆ A' ∈ stabilitySet μ A (closure 𝒜), costFunctional μ sys A' (ξ A') T) := by
  have hξ_cl : IsAdmissibleBaseline μ (closure (closure 𝒜)) covξ ξ := by rwa [closure_closure]
  rw [envelope_extremal_principle_iSup μ sys T hA hξ,
    envelope_extremal_principle_iSup_of_mem μ sys T (closure_mono (stabilitySet_subset μ A 𝒜) hA)
      hξ_cl]
end SeparableHo
end WithSystem
end Steps5To7
/-! ### Non-degenerate intended-domain witness and Source Discrepancy counterexample -/
section WitnessesAndErrata
private lemma memLp_fintype_smul_count {α G : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [DiscreteTopology α] [OpensMeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    [Nonempty α] [NormedAddCommGroup G] (c : ℝ≥0∞) (hc : c ≠ ∞) (f : α → G) :
    MemLp f 2 (c • (Measure.count : Measure α)) := by
  have := Fintype.ofFinite α; have : IsFiniteMeasure (c • (Measure.count : Measure α)) := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite Set.univ Set.finite_univ,
      Set.Finite.toFinset_univ, Finset.card_univ]
    exact ENNReal.mul_lt_top hc.lt_top (ENNReal.natCast_lt_top _)⟩
  exact (memLp_top_of_bound continuous_of_discreteTopology.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖f x‖) (Filter.Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ ω))).mono_exponent le_top
private lemma ae_all_smul_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) {p : α → Prop}
    (h : ∀ᵐ ω ∂(c • (Measure.count : Measure α)), p ω) : ∀ ω : α, p ω := fun ω ↦ by
  by_contra hnot; refine hc0 (le_antisymm (ae_iff.1 h ▸ ?_) zero_le)
  have h1 : (c • (Measure.count : Measure α)) {ω} = c := by
    rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  exact le_of_eq_of_le h1.symm (measure_mono (Set.singleton_subset_iff.2 hnot))
private lemma prob_smul_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] {k : ℝ≥0∞} (hk : (Fintype.card α : ℝ≥0∞) = k) (hk0 : k ≠ 0) (hktop : k ≠ ∞) :
    IsProbabilityMeasure (k⁻¹ • (Measure.count : Measure α)) := ⟨by
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite Set.univ Set.finite_univ,
    Set.Finite.toFinset_univ, Finset.card_univ, hk]; exact ENNReal.inv_mul_cancel hk0 hktop⟩
/-- Infinite-dimensional non-zero-baseline witness on `Bool × Bool`. -/
theorem exists_admissibleBaseline_nonzero_witness :
    let μ : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
    ∃ (𝒜 : Set (SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1))
      (A : SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1)
      (covξ : WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)) →L[ℝ] WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)))
      (ξ : SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1 → SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1),
      IsProbabilityMeasure μ ∧ SeparableSpace ℓ²(ℕ, ℝ) ∧ IsClosed 𝒜 ∧ A ∈ 𝒜 ∧ A ≠ 0 ∧ covξ ≠ 0 ∧
      IsAdmissibleBaseline μ (closure 𝒜) covξ ξ ∧ A ∈ closure (stabilitySet μ A 𝒜) ∧
      ∀ (sys : RepresentationSystem ℓ²(ℕ, ℝ) ℓ²(ℕ, ℝ) (StrongDual ℝ ℓ²(ℕ, ℝ)) 1)
        (T : HilbertSchmidtOp ℝ (StrongDual ℝ ℓ²(ℕ, ℝ)) ℓ²(ℕ, ℝ)),
        sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) '' stabilitySet μ A 𝒜) =
          costFunctional μ sys A (ξ A) T := by
  let μ : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have hc0 : (4 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by norm_num)
  have hctop : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by norm_num)
  have hprob : IsProbabilityMeasure μ := prob_smul_count (by simp) (by norm_num) (by norm_num)
  have hsep : SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace (by simp)
  let u₀ : WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)) := coordEmbed ℓ²(ℕ, ℝ) 1 0 (lp.single 2 0 (1 : ℝ))
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_coordEmbed_apply]; simp
  let fA : Bool × Bool → WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)) := fun ω ↦ (cond ω.1 (1 : ℝ) (-1)) • u₀
  let fξ : Bool × Bool → WithLp 2 (Fin 1 → ℓ²(ℕ, ℝ)) := fun ω ↦ (cond ω.2 (1 : ℝ) (-1)) • u₀
  let A := (memLp_fintype_smul_count (4 : ℝ≥0∞)⁻¹ hctop fA).toLp fA
  let ξ₀ := (memLp_fintype_smul_count (4 : ℝ≥0∞)⁻¹ hctop fξ).toLp fξ
  have hA_eval : ∀ ω, A ω = fA ω := ae_all_smul_count hc0 (MemLp.coeFn_toLp _)
  have hξ_eval : ∀ ω, ξ₀ ω = fξ ω := ae_all_smul_count hc0 (MemLp.coeFn_toLp _)
  let covξ := covOp μ ξ₀; let 𝒜 : Set (SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1) :=
    {U | secondMomentOp μ U ξ₀ = 0}
  let ξ : SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1 → SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1 :=
    fun _ ↦ ξ₀
  have hclosed : IsClosed 𝒜 := isClosed_singleton.preimage (Metric.continuous_iff.2 fun U₀ ε hε ↦ by
    let M := ‖ξ₀‖ + 1; have hM : 0 < M := by positivity
    refine ⟨ε / M, by positivity, fun U hU ↦ ?_⟩
    rw [dist_eq_norm, ← secondMomentOp_sub_left]; rw [dist_eq_norm] at hU
    exact ((norm_secondMomentOp_le μ (U - U₀) ξ₀).trans (mul_le_mul_of_nonneg_left
      (by dsimp [M]; linarith) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hU hM).trans_eq (div_mul_cancel₀ ε hM.ne')))
  have hA_mem : A ∈ 𝒜 := ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ by
    rw [inner_secondMomentOp, zero_apply, inner_zero_right, integral_fintype Integrable.of_finite]
    have hμ (ω : Bool × Bool) : μ.real {ω} = 1 / 4 := by
      rw [measureReal_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        ENNReal.toReal_inv]; norm_num
    simp_rw [hμ, hA_eval, hξ_eval, Fintype.sum_prod_type, Fintype.sum_bool, fA, fξ]; simp
  have hcov_one {U : SourceSpace (Bool × Bool) ℓ²(ℕ, ℝ) μ 1} {s : Bool × Bool → Bool}
      (hev : ∀ ω, U ω = (cond (s ω) (1 : ℝ) (-1)) • u₀) : ⟪u₀, covOp μ U u₀⟫_ℝ = 1 := by
    rw [inner_covOp_self]; have hsq (ω : Bool × Bool) : ⟪u₀, U ω⟫_ℝ ^ 2 = 1 := by
      rw [hev ω, inner_smul_right, hu₀_inner, mul_one]; cases s ω <;> norm_num
    simp_rw [hsq, integral_const, probReal_univ, one_smul]
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h1 := hcov_one hA_eval; rw [h0, covOp_def, secondMomentOp_zero_left] at h1; simp at h1
  have hcovξ_ne : covξ ≠ 0 := fun h0 ↦ by
    have h1 : ⟪u₀, covξ u₀⟫_ℝ = 1 := hcov_one hξ_eval; rw [h0] at h1; simp at h1
  have hξ_adm : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ := by
    rw [hclosed.closure_eq, isAdmissibleBaseline_iff]; exact fun _ hU ↦ ⟨rfl, hU⟩
  have hA_stab : A ∈ closure (stabilitySet μ A 𝒜) := subset_closure (self_mem_stabilitySet μ hA_mem)
  exact ⟨𝒜, A, covξ, ξ, hprob, hsep, hclosed, hA_mem, hA_ne, hcovξ_ne, hξ_adm, hA_stab,
    fun sys T ↦ envelope_extremal_principle μ sys T hA_stab hξ_adm⟩
/-- Counterexample showing $A \in \overline{\mathcal{A}}$ alone is insufficient for Theorem 2.7
and Corollary 2.8 (`arXiv:2602.03330v2`). -/
theorem exists_counterexample_envelope_closure_only :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    ∃ (sys : RepresentationSystem ℓ²(ℕ, ℝ) ℓ²(ℕ, ℝ) (StrongDual ℝ ℓ²(ℕ, ℝ)) 1)
      (𝒜 : Set (SourceSpace Bool ℓ²(ℕ, ℝ) μ 1)) (A : SourceSpace Bool ℓ²(ℕ, ℝ) μ 1),
      IsProbabilityMeasure μ ∧ SeparableSpace ℓ²(ℕ, ℝ) ∧ A ∈ closure 𝒜 ∧
      (stabilitySet μ A 𝒜).Nonempty ∧ IsAdmissibleBaseline μ (closure 𝒜) 0 (fun _ ↦ 0) ∧
      sSup ((fun A' ↦ costFunctional μ sys A' 0 0) '' stabilitySet μ A 𝒜) <
        costFunctional μ sys A 0 0 ∧
      sSup ((fun A' ↦ costFunctional μ sys A' 0 0) '' stabilitySet μ A 𝒜) <
        sSup ((fun A' ↦ costFunctional μ sys A' 0 0) '' stabilitySet μ A (closure 𝒜)) := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hc0 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by norm_num)
  have hctop : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by norm_num)
  have hprob : IsProbabilityMeasure μ := prob_smul_count (by simp) (by norm_num) (by norm_num)
  have hsep : SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace (by simp)
  let e₀ : ℓ²(ℕ, ℝ) := lp.single 2 0 (1 : ℝ); let u₀ := coordEmbed ℓ²(ℕ, ℝ) 1 0 e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coordEmbed_apply, he₀_norm]; norm_num
  let A := (memLp_fintype_smul_count (2 : ℝ≥0∞)⁻¹ hctop (fun _ : Bool ↦ u₀)).toLp (fun _ ↦ u₀)
  have hA_eval : ∀ b : Bool, A b = u₀ := ae_all_smul_count hc0 (MemLp.coeFn_toLp _)
  let 𝒜 : Set (SourceSpace Bool ℓ²(ℕ, ℝ) μ 1) := insert 0 {U | ∃ c : ℝ, 1 < c ∧ U = c • A}
  let sys : RepresentationSystem ℓ²(ℕ, ℝ) ℓ²(ℕ, ℝ) (StrongDual ℝ ℓ²(ℕ, ℝ)) 1 :=
    RepresentationSystem.canonical (coordProj ℓ²(ℕ, ℝ) 1 0) 0
  have hA_cl : A ∈ closure 𝒜 := mem_closure_iff_seq_limit.2
    ⟨fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • A,
      fun n ↦ Or.inr ⟨1 + 1 / ((n : ℝ) + 1), lt_add_of_pos_right 1 (by positivity), rfl⟩, by
        have hc_lim := (tendsto_const_nhds (x := (1 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hc_lim; simpa [one_smul] using hc_lim.smul_const A⟩
  have h0_stab : (0 : SourceSpace Bool ℓ²(ℕ, ℝ) μ 1) ∈ stabilitySet μ A 𝒜 :=
    (mem_stabilitySet_iff μ).2 ⟨Set.mem_insert 0 _, fun g ↦ by
      rw [covOp_def, secondMomentOp_zero_left, zero_apply, inner_zero_right]
      exact inner_covOp_self_nonneg μ A g⟩
  have hcovA : ⟪u₀, covOp μ A u₀⟫_ℝ = 1 := by
    rw [inner_covOp_self]; simp_rw [hA_eval, hu₀_inner, one_pow, integral_const, probReal_univ]
    simp
  have hstab_eq : stabilitySet μ A 𝒜 = {0} := Set.ext fun U ↦ ⟨fun hU ↦ by
    rcases (mem_stabilitySet_iff μ).1 hU with ⟨rfl | ⟨c, hc, rfl⟩, hdom⟩; · rfl
    exfalso; have hdom_u₀ := hdom u₀
    rw [covOp_def, secondMomentOp_smul_left, secondMomentOp_smul_right, smul_smul, ← covOp_def,
      smul_apply, inner_smul_right, hcovA, mul_one] at hdom_u₀; nlinarith, fun h ↦ h.symm ▸ h0_stab⟩
  have hcost0 : costFunctional μ sys 0 0 0 = 0 := by
    rw [costFunctional_def, residualOut_eq_compLp_residualMap, compLp_zero_eq, add_zero, norm_zero,
      zero_pow two_ne_zero]
  have hcostA : costFunctional μ sys A 0 0 = 1 := by
    rw [costFunctional_def, residualOut_eq_compLp_residualMap, compLp_zero_eq, add_zero,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae := ae_all_smul_count hc0 ((sys.residualMap 0).coeFn_compLp A)
    simp_rw [hae, hA_eval, show sys.residualMap 0 u₀ = e₀ by simp [sys, u₀],
      real_inner_self_eq_norm_sq, he₀_norm, one_pow, integral_const, probReal_univ, one_smul]
  have hsSup_𝒜 : sSup ((fun A' ↦ costFunctional μ sys A' 0 0) '' stabilitySet μ A 𝒜) = 0 := by
    rw [hstab_eq, Set.image_singleton, hcost0, csSup_singleton]
  have hsSup_cl :
      sSup ((fun A' ↦ costFunctional μ sys A' 0 0) '' stabilitySet μ A (closure 𝒜)) = 1 := by
    rw [envelope_extremal_principle_of_mem μ sys 0 hA_cl
      (isAdmissibleBaseline_zero μ (closure (closure 𝒜))), hcostA]
  exact ⟨sys, 𝒜, A, hprob, hsep, hA_cl, ⟨0, h0_stab⟩, isAdmissibleBaseline_zero μ _,
    by rw [hsSup_𝒜, hcostA]; norm_num, by rw [hsSup_𝒜, hsSup_cl]; norm_num⟩
end WitnessesAndErrata
end Papers.arxiv_2602_03330
end
