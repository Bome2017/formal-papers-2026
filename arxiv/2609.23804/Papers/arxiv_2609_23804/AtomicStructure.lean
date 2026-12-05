module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_23804.MeasureModel
public import Papers.arxiv_2609_23804.SpectralBridge

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.ClusterPt

/-!
# Atomic Structure of Normalized Orbit Frames

Formalizes Section 2 (`thm:2-3`, `cor:2-4`, `thm:2-5`) of James Tian, *Normalized Orbit Frames and
Essential Spectrum* (`arXiv:2609.23804`):

1. **Nontriviality of `ker J*` and atomic structure** (`thm:2-3`, `eq:2-11`): if `(normMonomial μ)`
   is an `(A, B)`-Hilbert frame for `Lp ℂ 2 μ` with `outerRadius μ = 1`, then `synthesisOp` has a
   nonzero kernel (`exists_nonzero_mem_ker_synthesisOp`), `μ` has zero mass on the unit circle
   `Metric.sphere (0 : ℂ) 1`, and `μ = atomicMeasure lam w` for an injective sequence of atoms in
   `Metric.ball (0 : ℂ) 1` with no accumulation point in `Metric.ball (0 : ℂ) 1`
   (`atomicStructure_of_isHilbertFrame`).
2. **Kernel characterization in the atomic case** (`cor:2-4`, `eq:2-13`): for a purely atomic
   measure `μ = atomicMeasure lam w` in `Metric.ball (0 : ℂ) 1` with `outerRadius μ = 1`,
   `synthesisOp` evaluates at `lam j` as `evalFun` (`synthesisOp_apply_atom_eq_evalFun`),
   `‖synthesisOp μ hm hB g‖ ^ 2 = ∑' j, w j * ‖evalFun g (lam j)‖ ^ 2`
   (`norm_synthesisOp_sq_atomic`),
   and `g ∈ LinearMap.ker (synthesisOp μ hm hB).toLinearMap ↔ ∀ j, evalFun g (lam j) = 0`
   (`mem_ker_synthesisOp_iff_forall_evalFun_eq_zero`).
3. **Frame / Riesz-sequence equivalence** (`thm:2-5`, `eq:2-14`): for `μ = atomicMeasure lam w`,
   `(normMonomial μ)` is an `(A, B)`-Hilbert frame for `Lp ℂ 2 μ` if and only if
   `j ↦ √(w j) • K_{lam j}` is an `(A, B)`-Riesz sequence in `H0Space μ hm`
   (`isHilbertFrame_normMonomial_iff_isRieszSequence_kernelVec`).

## Main declarations

- `exists_nonzero_mem_ker_synthesisOp`
- `atomicStructure_of_isHilbertFrame`
- `synthesisOp_apply_atom_eq_evalFun`
- `norm_synthesisOp_sq_atomic`
- `mem_ker_synthesisOp_iff_forall_evalFun_eq_zero`
- `isHilbertFrame_normMonomial_iff_isRieszSequence_kernelVec`

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`, Section 2, lines 361–539):

- `\label{thm:2-3}` & `\label{eq:2-11}`: `exists_nonzero_mem_ker_synthesisOp`,
  `atomicStructure_of_isHilbertFrame`.
- `\label{cor:2-4}` & `\label{eq:2-13}`: `synthesisOp_apply_atom_eq_evalFun`,
  `norm_synthesisOp_sq_atomic`, `mem_ker_synthesisOp_iff_forall_evalFun_eq_zero`.
- `\label{thm:2-5}` & `\label{eq:2-14}`:
  `isHilbertFrame_normMonomial_iff_isRieszSequence_kernelVec`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2609_23804

/-! ### Theorem 2.3: Nontrivial kernel of `J*`, zero boundary mass, and atomic decomposition -/

section Theorem23

private lemma synthesisCLM_eq_synthesisOp_symm {μ : Measure ℂ} (hm : ∀ n : ℕ, 0 < moment μ n)
    {B : ℝ} (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    hB.synthesisCLM c = synthesisOp μ hm hB ((toLpEquiv (moment μ) hm).symm c) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [hB.inner_synthesisCLM_left, inner_synthesisOp_left, analysisOp_def,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.inner_map_map]

private lemma multZ_normMonomial {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n : ℕ, 0 < moment μ n) (n : ℕ) :
    multZ μ zero_le_one hμ (normMonomial μ n) =
      (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ) • normMonomial μ (n + 1) := by
  rw [Lp.ext_iff]
  filter_upwards [multZ_ae_eq μ zero_le_one hμ (normMonomial μ n), normMonomial_ae_eq hμ n,
    normMonomial_ae_eq hμ (n + 1),
    Lp.coeFn_smul (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ) (normMonomial μ (n + 1))]
    with z h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, smul_eq_mul, h3]
  have hn0 : (Real.sqrt (moment μ n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hm n)).ne'
  have hn1 : (Real.sqrt (moment μ (n + 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hm (n + 1))).ne'
  have hsqrt : (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ) =
      (Real.sqrt (moment μ (n + 1)) : ℂ) / (Real.sqrt (moment μ n) : ℂ) := by
    rw [Real.sqrt_div (hm (n + 1)).le, Complex.ofReal_div]
  rw [hsqrt, pow_succ']
  field_simp [hn0, hn1]

/-- First step of Theorem 2.3: if `(normMonomial μ)` is an `(A, B)`-Hilbert
frame for `Lp ℂ 2 μ`, then `synthesisOp` has a nontrivial kernel (`ker J* ≠ {0}`). -/
theorem exists_nonzero_mem_ker_synthesisOp {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n : ℕ, 0 < moment μ n)
    {A B : ℝ} (hf : InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ) A B) :
    ∃ g : H0Space μ hm, g ≠ 0 ∧ synthesisOp μ hm hf.isBesselFamily g = 0 := by
  by_contra hno
  push Not at hno
  let hB := hf.isBesselFamily
  let S : H0Space μ hm →L[ℂ] Lp ℂ 2 μ := synthesisOp μ hm hB
  have hS_inj : Function.Injective S := by
    intro g₁ g₂ h12
    have hsub : S (g₁ - g₂) = 0 := by rw [map_sub, h12, sub_self]
    exact sub_eq_zero.mp (by by_contra hne; exact hno (g₁ - g₂) hne hsub)
  have hS_surj : Function.Surjective S := by
    intro f
    let x := hf.frameEquiv.symm f
    refine ⟨(toLpEquiv (moment μ) hm).symm (hB.analysisCLM x), ?_⟩
    rw [← synthesisCLM_eq_synthesisOp_symm hm hB, ← hB.frameCLM_apply]
    exact hf.frameCLM_frameEquiv_symm f
  let eS : H0Space μ hm ≃L[ℂ] Lp ℂ 2 μ :=
    ContinuousLinearEquiv.ofBijective S
      (LinearMap.ker_eq_bot.mpr hS_inj) (LinearMap.range_eq_top.mpr hS_surj)
  have heS_apply : ∀ g : H0Space μ hm, eS g = S g := fun _ ↦ rfl
  let C : ℝ := ‖(eS.symm : Lp ℂ 2 μ →L[ℂ] H0Space μ hm)‖ + 1
  have hC_pos : 0 < C := by positivity
  let A' : ℝ := (C ^ 2)⁻¹
  let B' : ℝ := (‖S‖ + 1) ^ 2
  have hA'_pos : 0 < A' := inv_pos.mpr (sq_pos_of_pos hC_pos)
  have hA'B' : A' ≤ B' := by
    have hC1 : 1 ≤ C := by linarith [norm_nonneg (eS.symm : Lp ℂ 2 μ →L[ℂ] H0Space μ hm)]
    have hS1 : 1 ≤ ‖S‖ + 1 := by linarith [norm_nonneg S]
    have h1 : A' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC1)
    have h2 : 1 ≤ B' := one_le_pow₀ hS1
    exact h1.trans h2
  have hr_seq : InnerProductSpace.IsRieszSequence ℂ (normMonomial μ) A' B' := by
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA'_pos, hA'B', fun s c ↦ ?_⟩
    let g : H0Space μ hm := ∑ n ∈ s, c n • basisVec (moment μ) hm n
    have hg_norm : ‖g‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
      have horth := (orthonormal_basisVec (moment μ) hm).isRieszSequence
      exact le_antisymm (by simpa using horth.norm_sum_sq_le s c)
        (by simpa using horth.le_norm_sum_sq s c)
    have hSg : eS g = ∑ n ∈ s, c n • normMonomial μ n := by
      rw [heS_apply, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, synthesisOp_basisVec]
    refine ⟨?_, ?_⟩
    · have hle1 : ‖g‖ ≤ C * ‖eS g‖ := by
        calc ‖g‖ = ‖eS.symm (eS g)‖ := by rw [eS.symm_apply_apply]
          _ ≤ ‖(eS.symm : Lp ℂ 2 μ →L[ℂ] H0Space μ hm)‖ * ‖eS g‖ :=
            (eS.symm : Lp ℂ 2 μ →L[ℂ] H0Space μ hm).le_opNorm (eS g)
          _ ≤ C * ‖eS g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hsq : ‖g‖ ^ 2 ≤ C ^ 2 * ‖eS g‖ ^ 2 := by
        calc ‖g‖ ^ 2 ≤ (C * ‖eS g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
          _ = C ^ 2 * ‖eS g‖ ^ 2 := by ring
      rw [← hSg, ← hg_norm]
      exact (inv_mul_le_iff₀ (sq_pos_of_pos hC_pos)).mpr hsq
    · have hle2 : ‖eS g‖ ≤ (‖S‖ + 1) * ‖g‖ := by
        calc ‖eS g‖ = ‖S g‖ := rfl
          _ ≤ ‖S‖ * ‖g‖ := S.le_opNorm g
          _ ≤ (‖S‖ + 1) * ‖g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [← hSg, ← hg_norm]
      calc ‖eS g‖ ^ 2 ≤ ((‖S‖ + 1) * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle2 2
        _ = B' * ‖g‖ ^ 2 := by ring
  let N : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := multZ μ zero_le_one hμ
  have hN_series : ∀ g : H0Space μ hm,
      HasSum (fun n : ℕ ↦
        ((g.toLp : ℕ → ℂ) n * (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ)) •
          normMonomial μ (n + 1)) (N (S g)) := by
    intro g
    have hs := (N.continuous.tendsto (S g)).comp (hasSum_synthesisOp μ hm hB g)
    refine hs.congr fun s ↦ ?_
    simp only [Function.comp_apply, map_sum, map_smul, multZ_normMonomial hμ hm, smul_smul, N]
  have hN_inj : LinearMap.ker N.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    obtain ⟨g, rfl⟩ := hS_surj f
    have hg0 : g = 0 := by
      ext n
      have hlim : Tendsto (fun K : ℕ ↦
          ‖∑ k ∈ Finset.range (K + 1),
            ((g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)) •
              normMonomial μ (k + 1)‖ ^ 2) atTop (𝓝 0) := by
        have ht := ((hN_series g).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
        have hnorm0 : ‖N (S g)‖ = 0 := by
          rw [← norm_eq_zero] at hf
          exact hf
        rw [hnorm0] at ht
        have ht2 := (continuous_pow 2).continuousAt.tendsto.comp ht
        rw [zero_pow (by norm_num : 2 ≠ 0)] at ht2
        exact ht2
      have hbound : ∀ K : ℕ,
          A' * ∑ k ∈ Finset.range (K + 1),
            ‖(g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)‖ ^ 2 ≤
          ‖∑ k ∈ Finset.range (K + 1),
            ((g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)) •
              normMonomial μ (k + 1)‖ ^ 2 := by
        intro K
        let sK : Finset ℕ := (Finset.range (K + 1)).image (· + 1)
        let dK : ℕ → ℂ := fun m ↦
          if hm1 : 1 ≤ m then
            (g.toLp : ℕ → ℂ) (m - 1) * (Real.sqrt (moment μ m / moment μ (m - 1)) : ℂ)
          else 0
        have hsum_norm : ∑ m ∈ sK, ‖dK m‖ ^ 2 =
            ∑ k ∈ Finset.range (K + 1),
              ‖(g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)‖ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [dK]
        have hsum_vec : ∑ m ∈ sK, dK m • normMonomial μ m =
            ∑ k ∈ Finset.range (K + 1),
              ((g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)) •
                normMonomial μ (k + 1) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [dK]
        rw [← hsum_norm, ← hsum_vec]
        exact hr_seq.le_norm_sum_sq sK dK
      have hterm_le :
          A' * ‖(g.toLp : ℕ → ℂ) n * (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ)‖ ^ 2 ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
        filter_upwards [eventually_ge_atTop n] with K hKn
        have hsingle :
            ‖(g.toLp : ℕ → ℂ) n * (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ)‖ ^ 2 ≤
              ∑ k ∈ Finset.range (K + 1),
                ‖(g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun k ↦
              ‖(g.toLp : ℕ → ℂ) k * (Real.sqrt (moment μ (k + 1) / moment μ k) : ℂ)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hKn))
        exact (mul_le_mul_of_nonneg_left hsingle hA'_pos.le).trans (hbound K)
      have hsq0 : ‖(g.toLp : ℕ → ℂ) n * (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ)‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hterm_le hA'_pos) (sq_nonneg _)
      rw [sq_eq_zero_iff, norm_eq_zero, mul_eq_zero] at hsq0
      have hsqrt_ne : (Real.sqrt (moment μ (n + 1) / moment μ n) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (div_pos (hm (n + 1)) (hm n))).ne'
      exact hsq0.resolve_right hsqrt_ne
    rw [hg0, map_zero]
  have hN_adj_ker : LinearMap.ker (ContinuousLinearMap.adjoint N).toLinearMap = ⊥ := by
    have hnorm : IsStarNormal N := isStarNormal_multZ μ zero_le_one hμ
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hNy : N y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ← mul_apply_eq_comp, ← ContinuousLinearMap.star_eq_adjoint,
        hnorm.star_comm_self, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, hy, map_zero, inner_zero_left]
    have hNy_mem : y ∈ LinearMap.ker N.toLinearMap := by
      rw [LinearMap.mem_ker]
      exact hNy
    rw [hN_inj] at hNy_mem
    exact hNy_mem
  have hN_range_dense : (LinearMap.range N.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have hadj0 : ContinuousLinearMap.adjoint N y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left,
        ← inner_conj_symm,
        hy (N (ContinuousLinearMap.adjoint N y)) ⟨ContinuousLinearMap.adjoint N y, rfl⟩,
        map_zero]
    have hadj_mem : y ∈ LinearMap.ker (ContinuousLinearMap.adjoint N).toLinearMap := by
      rw [LinearMap.mem_ker]
      exact hadj0
    rw [hN_adj_ker] at hadj_mem
    exact hadj_mem
  let V₁ : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun n : ℕ ↦ normMonomial μ (n + 1))
  have hrange_le : LinearMap.range N.toLinearMap ≤ V₁.topologicalClosure := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := hS_surj f
    refine mem_closure_of_tendsto (hN_series g).tendsto_sum_nat ?_
    refine Eventually.of_forall fun K ↦ ?_
    exact Submodule.sum_mem V₁ fun k _ ↦
      Submodule.smul_mem V₁ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hV₁_top : V₁.topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (LinearMap.range N.toLinearMap).topologicalClosure := by
      rw [hN_range_dense]
      trivial
    exact V₁.isClosed_topologicalClosure.closure_subset_iff.mpr hrange_le hx
  have hmem0 : normMonomial μ 0 ∈ (V₁ : Set (Lp ℂ 2 μ)) → False := by
    intro h0
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h0
    let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
    let d₀ : ℕ →₀ ℂ := Finsupp.single 0 1 - c.embDomain emb
    have hd₀0 : d₀ 0 = 1 := by
      simp [d₀, Finsupp.embDomain_of_notMem_range, emb]
    have hd₀_sum : ∑ m ∈ d₀.support, d₀ m • normMonomial μ m = 0 := by
      change (d₀.sum fun m a ↦ a • normMonomial μ m) = 0
      rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _),
        Finsupp.sum_single_index (h := fun m a ↦ a • normMonomial μ m) (zero_smul _ _),
        one_smul, Finsupp.sum_embDomain]
      dsimp [emb]
      exact sub_eq_zero.mpr hc.symm
    have hlow := ((InnerProductSpace.isRieszSequence_iff.mp hr_seq).2.2 d₀).1
    rw [hd₀_sum, norm_zero, sq, mul_zero] at hlow
    have hge : A' * 1 ≤ A' * ∑ m ∈ d₀.support, ‖d₀ m‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hA'_pos.le
      have hmem_supp : (0 : ℕ) ∈ d₀.support := Finsupp.mem_support_iff.mpr (by simp [hd₀0])
      calc (1 : ℝ) = ‖d₀ 0‖ ^ 2 := by simp [hd₀0]
        _ ≤ ∑ m ∈ d₀.support, ‖d₀ m‖ ^ 2 :=
          Finset.single_le_sum (f := fun m ↦ ‖d₀ m‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem_supp
    linarith
  have h0_clos : normMonomial μ 0 ∈ closure (V₁ : Set (Lp ℂ 2 μ)) := by
    change normMonomial μ 0 ∈ V₁.topologicalClosure
    rw [hV₁_top]
    trivial
  obtain ⟨v, hv_mem, hv_clos⟩ :=
    Metric.mem_closure_iff.mp h0_clos (Real.sqrt A' / 2) (by positivity)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv_mem
  let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let d₀ : ℕ →₀ ℂ := Finsupp.single 0 1 - c.embDomain emb
  have hd₀0 : d₀ 0 = 1 := by
    simp [d₀, Finsupp.embDomain_of_notMem_range, emb]
  have hd₀_sum : ∑ m ∈ d₀.support, d₀ m • normMonomial μ m = normMonomial μ 0 - v := by
    change (d₀.sum fun m a ↦ a • normMonomial μ m) = normMonomial μ 0 - v
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _),
      Finsupp.sum_single_index (h := fun m a ↦ a • normMonomial μ m) (zero_smul _ _),
      one_smul, Finsupp.sum_embDomain]
    dsimp [emb]
    exact sub_right_inj.mpr hc
  have hlow := ((InnerProductSpace.isRieszSequence_iff.mp hr_seq).2.2 d₀).1
  rw [hd₀_sum, ← dist_eq_norm] at hlow
  have hdist_sq : dist (normMonomial μ 0) v ^ 2 < A' / 4 := by
    calc dist (normMonomial μ 0) v ^ 2 < (Real.sqrt A' / 2) ^ 2 :=
          pow_lt_pow_left₀ hv_clos dist_nonneg (by norm_num)
      _ = A' / 4 := by rw [div_pow, Real.sq_sqrt hA'_pos.le]; norm_num
  have hge : A' ≤ A' * ∑ m ∈ d₀.support, ‖d₀ m‖ ^ 2 := by
    have hmem_supp : (0 : ℕ) ∈ d₀.support := Finsupp.mem_support_iff.mpr (by simp [hd₀0])
    calc A' = A' * ‖d₀ 0‖ ^ 2 := by simp [hd₀0]
      _ ≤ A' * ∑ m ∈ d₀.support, ‖d₀ m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun m ↦ ‖d₀ m‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem_supp)
          hA'_pos.le
  linarith

private lemma tendsto_tsum_nat_add_of_summable {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, a (n + k)) atTop (𝓝 0) := by
  have hsplit : ∀ k : ℕ, (∑ i ∈ Finset.range k, a i) + (∑' n : ℕ, a (n + k)) = ∑' i : ℕ, a i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hshift : a k + ∑' n : ℕ, a (n + (k + 1)) = ∑' n : ℕ, a (n + k) := by
        have hk : Summable (fun n : ℕ ↦ a (n + k)) := ha.comp_injective (add_left_injective k)
        rw [hk.tsum_eq_zero_add, zero_add, add_comm]
        have htsum_eq : (∑' n : ℕ, a (n + (k + 1))) = ∑' n : ℕ, a (n + 1 + k) :=
          tsum_congr fun n ↦ by ring_nf
        rw [htsum_eq, add_comm]
      rw [hshift, ih]
  have heq : (fun k : ℕ ↦ ∑' n : ℕ, a (n + k)) =
      fun k : ℕ ↦ (∑' i : ℕ, a i) - ∑ i ∈ Finset.range k, a i := by
    ext k
    linarith [hsplit k]
  rw [heq]
  simpa using (tendsto_const_nhds (x := ∑' i : ℕ, a i)).sub ha.hasSum.tendsto_sum_nat

private lemma lp_norm_sq_eq_integral {μ : Measure ℂ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ z, ‖(f : ℂ → ℂ) z‖ ^ 2 ∂μ := by
  have h1 : (‖f‖ ^ 2 : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp
  have h2 : ⟪f, f⟫_ℂ = ((∫ z, ‖(f : ℂ → ℂ) z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun z ↦ ⟪(f : ℂ → ℂ) z, (f : ℂ → ℂ) z⟫_ℂ) =ᵐ[μ]
        fun z ↦ ((‖(f : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) :=
      Eventually.of_forall fun z ↦ by
        dsimp only
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp
    rw [integral_congr_ae hae, integral_complex_ofReal]
  exact_mod_cast h1.trans h2

private lemma measure_sphere_eq_zero_of_isHilbertFrame {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n : ℕ, 0 < moment μ n)
    {A B : ℝ} (hf : InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ) A B) :
    μ (Metric.sphere (0 : ℂ) 1) = 0 := by
  by_contra hne
  let S : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hS_meas : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  let σ : Measure ℂ := μ.restrict S
  have hσ_fin : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top μ S⟩
  let b : ℝ := σ.real Set.univ
  have hb_pos : 0 < b := by
    have hpos_top : 0 < σ Set.univ := by
      rw [Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.mpr hne
    exact ENNReal.toReal_pos hpos_top.ne' (measure_ne_top σ Set.univ)
  have hb_le_mom : ∀ n : ℕ, b ≤ moment μ n := by
    intro n
    have hae_one : (fun _ : ℂ ↦ (1 : ℝ)) =ᵐ[σ] fun z ↦ ‖z‖ ^ (2 * n) := by
      filter_upwards [ae_restrict_mem hS_meas] with z hz
      simp only [S, Metric.mem_sphere, dist_zero_right] at hz
      simp [hz]
    calc b = ∫ _ : ℂ, (1 : ℝ) ∂σ := by simp [b, measureReal_def]
      _ = ∫ z : ℂ, ‖z‖ ^ (2 * n) ∂σ := integral_congr_ae hae_one
      _ ≤ ∫ z : ℂ, ‖z‖ ^ (2 * n) ∂μ :=
        setIntegral_le_integral (integrable_norm_pow_two_mul hμ n)
          (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
      _ = moment μ n := (moment_def μ n).symm
  have hσ_cb : σ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun z hz ↦ ?_) (measure_empty (μ := μ))
    exfalso
    exact hz.1 (Metric.sphere_subset_closedBall hz.2)
  have hf' := InnerProductSpace.isHilbertFrame_iff.mp hf
  have hframe_σ : ∀ g : Lp ℂ 2 σ,
      Summable (fun n : ℕ ↦ ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2) ∧
        A * b * ‖g‖ ^ 2 ≤ ∑' n : ℕ, ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2 := by
    intro g
    have hg_elp : eLpNorm (S.indicator (g : ℂ → ℂ)) 2 μ = eLpNorm (g : ℂ → ℂ) 2 σ :=
      eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.nullMeasurableSet
    have hg_mem : MemLp (S.indicator (g : ℂ → ℂ)) 2 μ := by
      rw [MemLp, hg_elp]
      exact Lp.eLpNorm_lt_top g
    let f : Lp ℂ 2 μ := hg_mem.toLp (S.indicator (g : ℂ → ℂ))
    have hf_norm : ‖f‖ = ‖g‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hg_mem.coeFn_toLp), hg_elp]
    have hinner_eq : ∀ n : ℕ,
        ‖⟪normMonomial μ n, f⟫_ℂ‖ ^ 2 =
          (moment μ n)⁻¹ * ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2 := by
      intro n
      rw [inner_normMonomial_apply hμ n f]
      have hae_int : (fun z ↦ (starRingEnd ℂ z) ^ n / (Real.sqrt (moment μ n) : ℂ) * f z) =ᵐ[μ]
          S.indicator (fun z ↦ (1 / (Real.sqrt (moment μ n) : ℂ)) *
            ((starRingEnd ℂ z) ^ n * g z)) := by
        filter_upwards [hg_mem.coeFn_toLp] with z hz
        rw [hz]
        by_cases hzS : z ∈ S
        · simp [hzS, div_eq_mul_inv, mul_comm, mul_left_comm]
        · simp [hzS]
      rw [integral_congr_ae hae_int, integral_indicator hS_meas, integral_const_mul,
        norm_mul, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (hm n).le]
      simp only [one_div, σ]
    have hsum_f : Summable (fun n : ℕ ↦ ‖⟪normMonomial μ n, f⟫_ℂ‖ ^ 2) := (hf'.2.2 f).1
    have hsum_g : Summable (fun n : ℕ ↦ ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (hsum_f.mul_left (moment μ 0))
      rw [hinner_eq n, ← mul_assoc]
      have hpos0 := hm 0
      have hle0 := moment_le_moment_zero hμ n
      have hposn := hm n
      have h1 : 1 ≤ moment μ 0 * (moment μ n)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hposn]
        exact hle0
      nlinarith [sq_nonneg ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖]
    refine ⟨hsum_g, ?_⟩
    have hlow_f : A * ‖g‖ ^ 2 ≤
        ∑' n : ℕ, (moment μ n)⁻¹ * ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2 := by
      rw [← hf_norm]
      simpa only [hinner_eq] using (hf'.2.2 f).2.1
    have hle_b : (∑' n : ℕ, (moment μ n)⁻¹ * ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2) ≤
        b⁻¹ * ∑' n : ℕ, ‖∫ z, (starRingEnd ℂ z) ^ n * g z ∂σ‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (by simpa only [← hinner_eq] using hsum_f) (hsum_g.mul_left b⁻¹)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hb_pos (hb_le_mom n)) (sq_nonneg _)
    have hcomb := hlow_f.trans hle_b
    have hmul := mul_le_mul_of_nonneg_left hcomb hb_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul
    linarith
  let g₀ : Lp ℂ 2 σ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top σ _) (1 : ℂ)
  have hg₀_norm : ‖g₀‖ ^ 2 = b := by
    have hae : (fun z ↦ ‖(g₀ : ℂ → ℂ) z‖ ^ 2) =ᵐ[σ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top σ _) (c := (1 : ℂ))] with z hz
      rw [hz]
      simp
    calc ‖g₀‖ ^ 2 = ∫ z, ‖(g₀ : ℂ → ℂ) z‖ ^ 2 ∂σ := lp_norm_sq_eq_integral g₀
      _ = ∫ _ : ℂ, (1 : ℝ) ∂σ := integral_congr_ae hae
      _ = b := by simp [b, measureReal_def]
  let Tconj : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ := ContinuousLinearMap.adjoint (multZ σ zero_le_one hσ_cb)
  have hTconj_ae : ∀ (k : ℕ) (g : Lp ℂ 2 σ),
      ((Tconj ^ k) g : ℂ → ℂ) =ᵐ[σ] fun z ↦ (starRingEnd ℂ z) ^ k * g z := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [adjoint_multZ_ae_eq σ zero_le_one hσ_cb ((Tconj ^ k) g), ih] with z h1 h2
      rw [h1, h2, ← mul_assoc, ← pow_succ']
  have hgk_norm : ∀ k : ℕ, ‖(Tconj ^ k) g₀‖ ^ 2 = b := by
    intro k
    have hae : (fun z ↦ ‖((Tconj ^ k) g₀ : ℂ → ℂ) z‖ ^ 2) =ᵐ[σ]
        fun z ↦ ‖(g₀ : ℂ → ℂ) z‖ ^ 2 := by
      filter_upwards [hTconj_ae k g₀, ae_restrict_mem hS_meas] with z hz hzS
      simp only [S, Metric.mem_sphere, dist_zero_right] at hzS
      rw [hz, norm_mul, norm_pow, RingHomIsometric.norm_map, hzS, one_pow, one_mul]
    calc ‖(Tconj ^ k) g₀‖ ^ 2
        = ∫ z, ‖((Tconj ^ k) g₀ : ℂ → ℂ) z‖ ^ 2 ∂σ := lp_norm_sq_eq_integral ((Tconj ^ k) g₀)
      _ = ∫ z, ‖(g₀ : ℂ → ℂ) z‖ ^ 2 ∂σ := integral_congr_ae hae
      _ = ‖g₀‖ ^ 2 := (lp_norm_sq_eq_integral g₀).symm
      _ = b := hg₀_norm
  let a : ℕ → ℝ := fun m ↦ ‖∫ z, (starRingEnd ℂ z) ^ m * g₀ z ∂σ‖ ^ 2
  have ha_sum : Summable a := (hframe_σ g₀).1
  have hlow_k : ∀ k : ℕ, A * b ^ 2 ≤ ∑' n : ℕ, a (n + k) := by
    intro k
    have h := (hframe_σ ((Tconj ^ k) g₀)).2
    rw [hgk_norm k] at h
    have htsum : (∑' n : ℕ, ‖∫ z, (starRingEnd ℂ z) ^ n * ((Tconj ^ k) g₀ : ℂ → ℂ) z ∂σ‖ ^ 2) =
        ∑' n : ℕ, a (n + k) := by
      refine tsum_congr fun n ↦ ?_
      have hae : (fun z ↦ (starRingEnd ℂ z) ^ n * ((Tconj ^ k) g₀ : ℂ → ℂ) z) =ᵐ[σ]
          fun z ↦ (starRingEnd ℂ z) ^ (n + k) * g₀ z := by
        filter_upwards [hTconj_ae k g₀] with z hz
        rw [hz, ← mul_assoc, ← pow_add]
      rw [integral_congr_ae hae]
    rw [htsum] at h
    linarith [show A * b * b = A * b ^ 2 by ring]
  have hlim_zero := tendsto_tsum_nat_add_of_summable ha_sum
  have hle0 : A * b ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero (Eventually.of_forall hlow_k)
  have hpos : 0 < A * b ^ 2 := mul_pos hf'.1 (sq_pos_of_pos hb_pos)
  linarith

private lemma exists_mem_ball_evalFun_ne_zero {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    {g : WeightedPowerSeriesSpace w hw} (hg : g ≠ 0) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, evalFun g z ≠ 0 := by
  by_contra hall
  push Not at hall
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), evalFun g z = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hall z hz
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (coeff g)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rw [ENNReal.coe_lt_one_iff] at hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    have hmaj : Summable (fun n ↦ (‖coeff g n‖ ^ 2 * w n + (r : ℝ) ^ (2 * n) / w n) / 2) :=
      ((summable_norm_coeff_sq_mul g).add (hsum r r.2 hr)).div_const 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    have hsq : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt (hw n).le
    have hamgm := two_mul_le_add_sq (‖coeff g n‖ * Real.sqrt (w n)) ((r : ℝ) ^ n / Real.sqrt (w n))
    have hprod : (‖coeff g n‖ * Real.sqrt (w n)) * ((r : ℝ) ^ n / Real.sqrt (w n)) =
        ‖coeff g n‖ * (r : ℝ) ^ n := by
      field_simp [(Real.sqrt_pos.mpr (hw n)).ne']
    have hsimp : ((‖coeff g n‖ * Real.sqrt (w n)) ^ 2 + ((r : ℝ) ^ n / Real.sqrt (w n)) ^ 2) / 2 =
        (‖coeff g n‖ ^ 2 * w n + (r : ℝ) ^ (2 * n) / w n) / 2 := by
      rw [mul_pow, div_pow, hsq, ← pow_mul, mul_comm n 2]
    linarith
  have hfps : HasFPowerSeriesAt (evalFun g) p 0 := by
    have h0 := ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hrad)).mono
      (by norm_num) hrad).hasFPowerSeriesAt
    have heq : p.sum = evalFun g := by
      ext z
      simp [p, FormalMultilinearSeries.sum, evalFun_def, mul_comm]
    rwa [heq] at h0
  have hp0 : p = constFormalMultilinearSeries ℂ ℂ (0 : ℂ) :=
    hfps.eq_formalMultilinearSeries_of_eventually hasFPowerSeriesAt_const hev
  apply hg
  refine ext_coeff fun n ↦ ?_
  have hpn : (p n) (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [hp0]
    cases n <;> simp [constFormalMultilinearSeries]
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using hpn

private lemma ae_evalFun_eq_zero_of_ker_synthesisOp {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n : ℕ, 0 < moment μ n)
    (hr : outerRadius μ = 1) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    {g : H0Space μ hm} (hg : synthesisOp μ hm hB g = 0)
    (hμ_sph : μ (Metric.sphere (0 : ℂ) 1) = 0) :
    ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : ℂ) 1 ∧ evalFun g z = 0 := by
  have hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / moment μ n) :=
    fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ hr hm hr0 hr1
  have hae_ball : ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [ae_iff]
    have hcompl : {z : ℂ | z ∉ Metric.ball (0 : ℂ) 1} =
        (Metric.closedBall (0 : ℂ) 1)ᶜ ∪ Metric.sphere (0 : ℂ) 1 := by
      ext z
      simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, not_lt, mem_union, mem_compl_iff,
        Metric.mem_closedBall, not_le, Metric.mem_sphere]
      exact ⟨fun h ↦ (lt_or_eq_of_le h).imp id Eq.symm,
        fun h ↦ h.elim le_of_lt (fun e ↦ e.symm.le)⟩
    rw [hcompl]
    exact measure_union_null hμ hμ_sph
  have hae_closedBall : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0 : ℂ) r → evalFun g z = 0 := by
    intro r hr0 hr1
    let D := Metric.closedBall (0 : ℂ) r
    have hD_meas : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
    let μr : Measure ℂ := μ.restrict D
    have hμr_fin : IsFiniteMeasure μr :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top μ D⟩
    let p : ℕ → Polynomial ℂ := fun k ↦
      ∑ n ∈ Finset.range k, Polynomial.monomial n (coeff g n)
    have hp_eval : ∀ (k : ℕ) (z : ℂ), (p k).eval z = ∑ n ∈ Finset.range k, coeff g n * z ^ n := by
      intro k z
      dsimp [p]
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_monomial, ih,
          Finset.sum_insert ha]
    have hp_coeff : ∀ (k m : ℕ),
        (p k).coeff m = if m ∈ Finset.range k then coeff g m else 0 := by
      intro k m
      dsimp [p]
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
        by_cases hma : m = a
        · subst hma; simp [ha]
        · simp [hma]
    have hpolyVec : ∀ k : ℕ, polyVec hm (p k) =
        ∑ n ∈ Finset.range k,
          (coeff g n * (Real.sqrt (moment μ n) : ℂ)) • basisVec (moment μ) hm n := by
      intro k
      refine ext_coeff fun m ↦ ?_
      rw [coeff_polyVec, hp_coeff]
      have hsum_c : ∀ s : Finset ℕ,
          coeff (∑ n ∈ s, (coeff g n * (Real.sqrt (moment μ n) : ℂ)) • basisVec (moment μ) hm n) m =
            if m ∈ s then coeff g m else 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, coeff_add, coeff_smul, ih]
          by_cases hma : m = a
          · subst hma
            have hne : (Real.sqrt (moment μ m) : ℂ) ≠ 0 := by
              exact_mod_cast (Real.sqrt_pos.mpr (hm m)).ne'
            simp only [Finset.mem_insert, true_or, ↓reduceIte, coeff_basisVec_self]
            field_simp [hne]
            simp [ha]
          · simp [hma, coeff_basisVec_ne hma]
      rw [hsum_c]
    have hpk_tend : Tendsto (fun k : ℕ ↦ polyVec hm (p k)) atTop (𝓝 g) := by
      simp_rw [hpolyVec]
      exact (hasSum_coeff_smul_basisVec g).tendsto_sum_nat
    have hsyn_tend : Tendsto (fun k : ℕ ↦ synthesisOp μ hm hB (polyVec hm (p k))) atTop (𝓝 0) := by
      rw [← hg]
      exact ((synthesisOp μ hm hB).continuous.tendsto g).comp hpk_tend
    have hunif := tendstoUniformlyOn_evalFun_partialSum hsum_mom g hr0 hr1
    have heval_cont : ContinuousOn (evalFun g) D :=
      (analyticOnNhd_evalFun hsum_mom g).continuousOn.mono
        (Metric.closedBall_subset_ball hr1)
    have hmem_eval : MemLp (D.indicator (evalFun g)) 2 μ := by
      obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℂ) r |>.exists_bound_of_continuousOn heval_cont
      refine MemLp.of_bound
        ((aestronglyMeasurable_indicator_iff hD_meas).mpr
          (heval_cont.aestronglyMeasurable hD_meas)) M ?_
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hzD : z ∈ D
      · simp [hzD, hM z hzD]
      · simp only [hzD, not_false_eq_true, indicator_of_notMem, norm_zero]
        have h0D : (0 : ℂ) ∈ D := by simp [D, Metric.mem_closedBall, hr0]
        exact (norm_nonneg _).trans (hM 0 h0D)
    let f_inf : Lp ℂ 2 μ := hmem_eval.toLp (D.indicator (evalFun g))
    have hmem_pk : ∀ k : ℕ, MemLp (D.indicator (fun z ↦ (p k).eval z)) 2 μ := by
      intro k
      refine MemLp.of_bound (by fun_prop) (∑ n ∈ Finset.range k, ‖coeff g n‖ * r ^ n)
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hzD : z ∈ D
      · simp only [hzD, indicator_of_mem, hp_eval]
        calc ‖∑ n ∈ Finset.range k, coeff g n * z ^ n‖
            ≤ ∑ n ∈ Finset.range k, ‖coeff g n * z ^ n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range k, ‖coeff g n‖ * r ^ n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, norm_pow]
            have hz_le : ‖z‖ ≤ r := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hzD
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le n)
              (norm_nonneg _)
      · simp only [hzD, not_false_eq_true, indicator_of_notMem, norm_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
    let fk : ℕ → Lp ℂ 2 μ := fun k ↦ (hmem_pk k).toLp (D.indicator (fun z ↦ (p k).eval z))
    have hfinf_zero : f_inf = 0 := by
      refine tendsto_nhds_unique (f := fk) (l := atTop) ?_ ?_
      · rw [Metric.tendsto_nhds]
        intro ε hε
        let C : ℝ := Real.sqrt (μ.real Set.univ) + 1
        have hC_pos : 0 < C := by positivity
        rw [Metric.tendstoUniformlyOn_iff] at hunif
        filter_upwards [hunif (ε / C) (div_pos hε hC_pos)] with k hk
        rw [dist_eq_norm]
        have hle_bd : ‖fk k - f_inf‖ ≤ (ε / C) * Real.sqrt (μ.real Set.univ) := by
          have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
          have hsq : ‖fk k - f_inf‖ ^ 2 ≤ ((ε / C) * Real.sqrt (μ.real Set.univ)) ^ 2 := by
            have hae_diff : (fun z ↦ ‖((fk k - f_inf : Lp ℂ 2 μ) : ℂ → ℂ) z‖ ^ 2) ≤ᵐ[μ]
                fun _ ↦ (ε / C) ^ 2 := by
              filter_upwards [Lp.coeFn_sub (fk k) f_inf, (hmem_pk k).coeFn_toLp,
                hmem_eval.coeFn_toLp] with z hsub h1 h2'
              rw [hsub, Pi.sub_apply, h1, h2']
              by_cases hzD : z ∈ D
              · simp only [hzD, indicator_of_mem, hp_eval]
                have hd : dist (evalFun g z) (∑ n ∈ Finset.range k, coeff g n * z ^ n) < ε / C :=
                  hk z hzD
                rw [dist_eq_norm, norm_sub_rev] at hd
                exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
              · simp [hzD, sq_nonneg]
            have hint : Integrable (fun z ↦ ‖((fk k - f_inf : Lp ℂ 2 μ) : ℂ → ℂ) z‖ ^ 2) μ := by
              have hi := (Lp.memLp (fk k - f_inf)).integrable_norm_rpow (by norm_num) (by norm_num)
              simpa [h2, Real.rpow_two] using hi
            calc ‖fk k - f_inf‖ ^ 2
                = ∫ z, ‖((fk k - f_inf : Lp ℂ 2 μ) : ℂ → ℂ) z‖ ^ 2 ∂μ :=
                  lp_norm_sq_eq_integral (fk k - f_inf)
              _ ≤ ∫ _ : ℂ, (ε / C) ^ 2 ∂μ :=
                  integral_mono_ae hint (integrable_const ((ε / C) ^ 2)) hae_diff
              _ = ((ε / C) * Real.sqrt (μ.real Set.univ)) ^ 2 := by
                  rw [integral_const, smul_eq_mul, mul_pow, Real.sq_sqrt measureReal_nonneg]
                  ring
          have hsqrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (mul_nonneg (div_nonneg hε.le hC_pos.le) (Real.sqrt_nonneg _))] at hsqrt
          exact hsqrt
        calc ‖fk k - f_inf‖
            ≤ (ε / C) * Real.sqrt (μ.real Set.univ) := hle_bd
          _ < (ε / C) * C := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hC_pos)
          _ = ε := div_mul_cancel₀ ε hC_pos.ne'
      · have hsyn_norm : Tendsto (fun k : ℕ ↦ ‖synthesisOp μ hm hB (polyVec hm (p k))‖)
            atTop (𝓝 0) := by
          simpa using hsyn_tend.norm
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsyn_norm
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        have hae_le : ∀ᵐ z ∂μ,
            ‖(fk k : ℂ → ℂ) z‖ ≤ ‖(synthesisOp μ hm hB (polyVec hm (p k)) : ℂ → ℂ) z‖ := by
          filter_upwards [(hmem_pk k).coeFn_toLp, synthesisOp_poly hμ hm hB (p k)] with z h1 h2
          rw [h1, h2]
          by_cases hzD : z ∈ D
          · simp [hzD]
          · simp [hzD]
        exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_le
    have hae_finf : (f_inf : ℂ → ℂ) =ᵐ[μ] 0 := by
      rw [hfinf_zero]
      exact Lp.coeFn_zero ℂ 2 μ
    filter_upwards [hmem_eval.coeFn_toLp, hae_finf] with z h1 h2 hzD
    rw [h1, indicator_of_mem hzD] at h2
    exact h2
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_bounds : ∀ k : ℕ, 0 ≤ r k ∧ r k < 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hpos_div : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hae_all_k : ∀ᵐ z ∂μ, ∀ k : ℕ, z ∈ Metric.closedBall (0 : ℂ) (r k) → evalFun g z = 0 :=
    ae_all_iff.mpr fun k ↦ hae_closedBall (hr_bounds k).1 (hr_bounds k).2
  filter_upwards [hae_ball, hae_all_k] with z hz_ball hzk
  refine ⟨hz_ball, ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ‖z‖))
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_ball
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hle_rk : ‖z‖ ≤ r k := by
    have h1 : 1 / (1 - ‖z‖) < (k : ℝ) + 2 := lt_trans hk (by linarith)
    have h2 : 1 < ((k : ℝ) + 2) * (1 - ‖z‖) := (div_lt_iff₀ h1z).mp h1
    have h3 : 1 / ((k : ℝ) + 2) < 1 - ‖z‖ := (div_lt_iff₀' hk2).mpr h2
    simp only [r]
    linarith
  exact hzk k (by simpa [Metric.mem_closedBall, dist_zero_right] using hle_rk)

private lemma countable_zeroSet_of_no_accPt {Z : Set ℂ} (hZ_sub : Z ⊆ Metric.ball (0 : ℂ) 1)
    (hZ_closed : IsClosed {z : Metric.ball (0 : ℂ) 1 | (z : ℂ) ∈ Z})
    (hnoacc : ∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal Z)) :
    Z.Countable := by
  let K : ℕ → Set ℂ := fun n ↦ Z ∩ Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))
  have hZ_union : Z = ⋃ n : ℕ, K n := by
    ext z
    simp only [K, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hz ↦ ?_, fun ⟨n, hz, _⟩ ↦ hz⟩
    have hz1 := hZ_sub hz
    rw [Metric.mem_ball, dist_zero_right] at hz1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z‖))
    refine ⟨n, hz, ?_⟩
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hn2 : 0 < (n : ℝ) + 2 := by positivity
    have h1 : 1 / (1 - ‖z‖) < (n : ℝ) + 2 := lt_trans hn (by linarith)
    have h2 : 1 < ((n : ℝ) + 2) * (1 - ‖z‖) := (div_lt_iff₀ h1z).mp h1
    have h3 : 1 / ((n : ℝ) + 2) < 1 - ‖z‖ := (div_lt_iff₀' hn2).mpr h2
    linarith
  rw [hZ_union]
  refine Set.countable_iUnion fun n ↦ ?_
  have hcb_sub : Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz ⊢
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hK_compact : IsCompact (K n) := by
    refine (isCompact_closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))).of_isClosed_subset ?_
      inter_subset_right
    rw [isClosed_iff_clusterPt]
    intro z hz
    have hne_K : (𝓝[K n] z).NeBot := hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) :=
      Metric.isClosed_closedBall.mem_of_tendsto (b := nhdsWithin z (K n))
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (eventually_nhdsWithin_of_forall fun _ hy ↦ hy.2)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hcb_sub hz_cb
    have hz_clos : z ∈ closure (K n) := mem_closure_iff_clusterPt.mpr hz
    rw [mem_closure_iff_nhds] at hz_clos
    have hz_Z : z ∈ Z := by
      have hz_sub : (⟨z, hz_ball⟩ : Metric.ball (0 : ℂ) 1) ∈
          {w : Metric.ball (0 : ℂ) 1 | (w : ℂ) ∈ Z} := by
        rw [← hZ_closed.closure_eq, mem_closure_iff_nhds]
        intro U hU
        rw [nhds_subtype_eq_comap] at hU
        obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
        obtain ⟨w, hwV, hwK⟩ := hz_clos V hV
        exact ⟨⟨w, hcb_sub hwK.2⟩, hVU hwV, hwK.1⟩
      exact hz_sub
    exact ⟨hz_Z, hz_cb⟩
  have hball_fin : ∀ z ∈ K n, ∃ r : ℝ, 0 < r ∧ (Metric.ball z r ∩ Z).Subsingleton := by
    intro z hz
    have hno := hnoacc z (hZ_sub hz.1)
    rw [accPt_iff_nhds] at hno
    push Not at hno
    obtain ⟨U, hU, hU_sub⟩ := hno
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr_pos, fun x hx y hy ↦ ?_⟩
    have hx1 : x = z := hU_sub x ⟨hrU hx.1, hx.2⟩
    have hy1 : y = z := hU_sub y ⟨hrU hy.1, hy.2⟩
    exact hx1.trans hy1.symm
  choose r hr_pos hr_sub using fun z : K n ↦ hball_fin z.1 z.2
  have hcov : K n ⊆ ⋃ z : K n, Metric.ball z.1 (r z) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover (fun z : K n ↦ Metric.ball z.1 (r z))
    (fun z ↦ Metric.isOpen_ball) hcov
  have hK_sub : K n ⊆ ⋃ z ∈ s, (Metric.ball z.1 (r z) ∩ Z) := by
    intro w hw
    obtain ⟨z, hzs, hwz⟩ := mem_iUnion₂.mp (hs hw)
    exact mem_iUnion₂.mpr ⟨z, hzs, hwz, hw.1⟩
  exact ((s.finite_toSet.biUnion fun z _ ↦ (hr_sub z).finite).subset hK_sub).countable

/-- **Theorem 2.3**: if `(normMonomial μ)` is an
`(A, B)`-Hilbert frame for `Lp ℂ 2 μ` with `outerRadius μ = 1` and positive moments, then
`μ (Metric.sphere (0 : ℂ) 1) = 0` and `μ = atomicMeasure lam w` for an injective sequence of
atoms `lam : ι → ℂ` in `Metric.ball (0 : ℂ) 1` with positive summable weights `w : ι → ℝ` and
no accumulation point in `Metric.ball (0 : ℂ) 1`. -/
theorem atomicStructure_of_isHilbertFrame {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n : ℕ, 0 < moment μ n)
    (hr : outerRadius μ = 1) {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ) A B) :
    μ (Metric.sphere (0 : ℂ) 1) = 0 ∧
      ∃ (ι : Type) (_ : Countable ι) (lam : ι → ℂ) (w : ι → ℝ),
        Function.Injective lam ∧
          (∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) ∧
          (∀ j, 0 < w j) ∧
          Summable w ∧
          μ = atomicMeasure lam w ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal (Set.range lam))) := by
  have hμ_sph : μ (Metric.sphere (0 : ℂ) 1) = 0 :=
    measure_sphere_eq_zero_of_isHilbertFrame hμ hm hf
  refine ⟨hμ_sph, ?_⟩
  let hB := hf.isBesselFamily
  obtain ⟨g, hg_ne, hg_ker⟩ := exists_nonzero_mem_ker_synthesisOp hμ hm hf
  have hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / moment μ n) :=
    fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ hr hm hr0 hr1
  obtain ⟨z₀, hz₀_ball, hz₀_ne⟩ := exists_mem_ball_evalFun_ne_zero hsum_mom hg_ne
  let Z : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | evalFun g z = 0}
  have hnoacc_Z : ∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal Z) := by
    intro z hz hacc
    have hfreq : ∃ᶠ w in 𝓝[≠] z, evalFun g w = 0 := by
      rw [Filter.Frequently, eventually_nhdsWithin_iff]
      intro hev
      rw [accPt_iff_nhds] at hacc
      obtain ⟨U, hU, hU_mem⟩ := Filter.eventually_iff_exists_mem.mp hev
      obtain ⟨w, ⟨hwU, hwZ⟩, hwz⟩ := hacc U hU
      exact hU_mem w hwU hwz hwZ.2
    have heq0 := (analyticOnNhd_evalFun hsum_mom g).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz hfreq
    exact hz₀_ne (heq0 hz₀_ball)
  have hZ_closed : IsClosed {z : Metric.ball (0 : ℂ) 1 | (z : ℂ) ∈ Z} := by
    have hcont : Continuous fun z : Metric.ball (0 : ℂ) 1 ↦ evalFun g z :=
      (analyticOnNhd_evalFun hsum_mom g).continuousOn.domRestrict
    have heq : {z : Metric.ball (0 : ℂ) 1 | (z : ℂ) ∈ Z} =
        (fun z : Metric.ball (0 : ℂ) 1 ↦ evalFun g z) ⁻¹' {0} := by
      ext z
      have hz1 : ‖(z : ℂ)‖ < 1 := (dist_zero_right (z : ℂ)) ▸ Metric.mem_ball.mp z.2
      simp [Z, hz1]
    rw [heq]
    exact isClosed_singleton.preimage hcont
  have hZ_count : Z.Countable :=
    countable_zeroSet_of_no_accPt (fun _ hz ↦ hz.1) hZ_closed hnoacc_Z
  have hμ_Zc : μ Zᶜ = 0 := by
    refine ae_iff.mp ?_
    filter_upwards [ae_evalFun_eq_zero_of_ker_synthesisOp hμ hm hr hB hg_ker hμ_sph] with z hz
    exact hz
  let ι : Type := {z : ℂ // z ∈ Z ∧ 0 < μ {z}}
  have hι_count : Countable ι := by
    have hZ_type_count : Countable Z := hZ_count.to_subtype
    exact Function.Injective.countable (f := fun x : ι ↦ (⟨x.1, x.2.1⟩ : Z))
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : Z → ℂ) h)
  let lam : ι → ℂ := fun j ↦ j.1
  let w : ι → ℝ := fun j ↦ μ.real {j.1}
  have hinj : Function.Injective lam := Subtype.val_injective
  have hlam : ∀ j : ι, lam j ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ j.2.1.1
  have hw_pos : ∀ j : ι, 0 < w j := fun j ↦
    ENNReal.toReal_pos j.2.2.ne' (measure_ne_top μ _)
  have hrng : Set.range lam = {z ∈ Z | 0 < μ {z}} := by
    ext z
    simp [lam, ι]
  have hμ_rng_compl : μ (Set.range lam)ᶜ = 0 := by
    have hsub : (Set.range lam)ᶜ ⊆ Zᶜ ∪ (Z \ {z ∈ Z | 0 < μ {z}}) := by
      intro z hz
      rw [hrng] at hz
      by_cases hzZ : z ∈ Z
      · exact Or.inr ⟨hzZ, hz⟩
      · exact Or.inl hzZ
    refine measure_mono_null hsub (measure_union_null hμ_Zc ?_)
    have hnull_count : (Z \ {z ∈ Z | 0 < μ {z}}).Countable := hZ_count.mono Set.sdiff_subset
    rw [← Set.biUnion_of_singleton (Z \ {z ∈ Z | 0 < μ {z}})]
    refine (measure_biUnion_null_iff hnull_count).mpr fun z hz ↦ ?_
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt, nonpos_iff_eq_zero] at hz
    exact hz.2 hz.1
  have hμ_eq : μ = atomicMeasure lam w := by
    refine Measure.ext fun E hE ↦ ?_
    have hμE : μ E = μ (E ∩ Set.range lam) := by
      have hdecomp := measure_inter_add_sdiff E (Set.countable_range lam).measurableSet (μ := μ)
      have hdiff0 : μ (E \ Set.range lam) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl (s := E) (t := Set.range lam)) hμ_rng_compl
      rw [hdiff0, add_zero] at hdecomp
      exact hdecomp.symm
    have hunion : E ∩ Set.range lam = ⋃ j : ι, E ∩ {lam j} := by
      ext z
      simp only [mem_inter_iff, mem_range, mem_iUnion, mem_singleton_iff]
      exact ⟨fun ⟨hzE, j, hj⟩ ↦ ⟨j, hzE, hj.symm⟩, fun ⟨j, hzE, hj⟩ ↦ ⟨hzE, j, hj.symm⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun j : ι ↦ E ∩ {lam j}) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hzi hzj
      exact hij (hinj (hzi.2.symm.trans hzj.2))
    rw [hμE, hunion, measure_iUnion hdisj (fun j ↦ hE.inter (MeasurableSet.singleton (lam j))),
      atomicMeasure_apply lam w hE]
    refine tsum_congr fun j ↦ ?_
    by_cases hjE : lam j ∈ E
    · have hinter : E ∩ {lam j} = {lam j} := inter_eq_right.mpr (singleton_subset_iff.mpr hjE)
      rw [hinter, Measure.dirac_apply_of_mem hjE, mul_one]
      dsimp [lam, w]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · have hinter : E ∩ {lam j} = ∅ := inter_singleton_eq_empty.mpr hjE
      rw [hinter, measure_empty, Measure.dirac_apply' _ hE, Set.indicator_of_notMem hjE, mul_zero]
  have hw_sum : Summable w := by
    have hfin_univ : atomicMeasure lam w Set.univ < ⊤ := hμ_eq ▸ measure_lt_top μ Set.univ
    rw [atomicMeasure_apply lam w MeasurableSet.univ] at hfin_univ
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at hfin_univ
    refine summable_of_sum_le (c := (∑' j : ι, ENNReal.ofReal (w j)).toReal)
      (fun j ↦ (hw_pos j).le) fun s ↦ ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin_univ.ne,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hw_pos j).le]
    exact sum_le_tsum s
  have hnoacc_lam : ∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal (Set.range lam)) := by
    intro z hz hacc
    refine hnoacc_Z z hz (hacc.mono ?_)
    rw [Filter.principal_mono, hrng]
    exact fun _ h ↦ h.1
  exact ⟨ι, hι_count, lam, w, hinj, hlam, hw_pos, hw_sum, hμ_eq, hnoacc_lam⟩

end Theorem23

/-! ### Corollary 2.4 & Theorem 2.5: Atomic kernel evaluation and Riesz-sequence duality -/

section Corollary24AndTheorem25

private lemma analysisOp_atomONB_eq_kernelVec {ι : Type*} {lam : ι → ℂ}
    (hinj : Function.Injective lam) (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    (hm : ∀ n : ℕ, 0 < moment (atomicMeasure lam w) n)
    (hr : outerRadius (atomicMeasure lam w) = 1) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial (atomicMeasure lam w)) B) (j : ι) :
    let _ : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
    let hμ := atomicMeasure_closedBall_compl hlam
    analysisOp (atomicMeasure lam w) hm hB (atomONB lam w j) =
      (Real.sqrt (w j) : ℂ) •
        kernelVec (moment (atomicMeasure lam w)) hm
          (fun _r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ hr hm hr0 hr1) (lam j) := by
  intro hfin hμ
  have hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n ↦ r ^ (2 * n) / moment (atomicMeasure lam w) n) :=
    fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ hr hm hr0 hr1
  refine ext_coeff fun n ↦ ?_
  rw [coeff_analysisOp, coeff_smul, coeff_kernelVec hsum_mom (hlam j) n,
    ← inner_conj_symm, inner_atomONB_apply hinj hw_pos hw_sum j]
  have hpos_sing : 0 < atomicMeasure lam w {lam j} := by
    rw [atomicMeasure_singleton hinj w j]
    exact ENNReal.ofReal_pos.mpr (hw_pos j)
  have hat : (normMonomial (atomicMeasure lam w) n : ℂ → ℂ) (lam j) =
      (lam j) ^ n / (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ) := by
    by_contra hne
    have hnull : atomicMeasure lam w {lam j} = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (normMonomial_ae_eq hμ n)
      rw [mem_singleton_iff] at hz
      rwa [hz]
    exact hpos_sing.ne' hnull
  rw [hat, map_mul, Complex.conj_ofReal, map_div₀, map_pow, Complex.conj_ofReal, mul_div_assoc,
    div_div]
  have hsq : (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ) *
      (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ) =
        (moment (atomicMeasure lam w) n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hm n).le
  rw [hsq]

/-- **Corollary 2.4 (pointwise atom evaluation)**: for a purely atomic measure
`μ = atomicMeasure lam w` in `Metric.ball (0 : ℂ) 1` with `outerRadius μ = 1` and `B`-Bessel
normalized monomials, `(synthesisOp μ hm hB g) (lam j) = evalFun g (lam j)`. -/
theorem synthesisOp_apply_atom_eq_evalFun {ι : Type*} {lam : ι → ℂ}
    (hinj : Function.Injective lam) (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    {μ : Measure ℂ} (hμ_eq : μ = atomicMeasure lam w)
    (hm : ∀ n : ℕ, 0 < moment μ n) (hr : outerRadius μ = 1) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (g : H0Space μ hm) (j : ι) :
    (synthesisOp μ hm hB g : ℂ → ℂ) (lam j) = evalFun g (lam j) := by
  subst hμ_eq
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  have hμ := atomicMeasure_closedBall_compl (w := w) hlam
  have hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n ↦ r ^ (2 * n) / moment (atomicMeasure lam w) n) :=
    fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ hr hm hr0 hr1
  have hne : (Real.sqrt (w j) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hw_pos j)).ne'
  refine mul_left_cancel₀ hne ?_
  calc (Real.sqrt (w j) : ℂ) * (synthesisOp (atomicMeasure lam w) hm hB g : ℂ → ℂ) (lam j)
      = ⟪atomONB lam w j, synthesisOp (atomicMeasure lam w) hm hB g⟫_ℂ :=
        (inner_atomONB_apply hinj hw_pos hw_sum j _).symm
    _ = starRingEnd ℂ ⟪synthesisOp (atomicMeasure lam w) hm hB g, atomONB lam w j⟫_ℂ :=
        (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪g, analysisOp (atomicMeasure lam w) hm hB (atomONB lam w j)⟫_ℂ := by
        rw [inner_synthesisOp_left]
    _ = ⟪analysisOp (atomicMeasure lam w) hm hB (atomONB lam w j), g⟫_ℂ :=
        inner_conj_symm _ _
    _ = ⟪(Real.sqrt (w j) : ℂ) •
          kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j), g⟫_ℂ := by
        rw [analysisOp_atomONB_eq_kernelVec hinj hlam hw_pos hw_sum hm hr hB j]
    _ = (Real.sqrt (w j) : ℂ) *
          ⟪kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j), g⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
    _ = (Real.sqrt (w j) : ℂ) * evalFun g (lam j) := by
        rw [inner_kernelVec_left hsum_mom (hlam j) g]

private lemma summable_weight_mul_norm_evalFun_sq {ι : Type*} {lam : ι → ℂ}
    (hinj : Function.Injective lam) (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    {μ : Measure ℂ} (hμ_eq : μ = atomicMeasure lam w)
    (hm : ∀ n : ℕ, 0 < moment μ n) (hr : outerRadius μ = 1) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (g : H0Space μ hm) :
    Summable (fun j : ι ↦ w j * ‖evalFun g (lam j)‖ ^ 2) := by
  subst hμ_eq
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  have hparseval := InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp
      (atomHilbertBasis hinj hw_pos hw_sum).isParsevalFrame)
  have hsum := (hparseval.2.2 (synthesisOp (atomicMeasure lam w) hm hB g)).1
  refine hsum.congr fun j ↦ ?_
  rw [atomHilbertBasis_apply, inner_atomONB_apply hinj hw_pos hw_sum j,
    synthesisOp_apply_atom_eq_evalFun hinj hlam hw_pos hw_sum rfl hm hr hB g j,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hw_pos j).le]

/-- **Corollary 2.4 (synthesis norm identity)**: for `μ = atomicMeasure lam w`
in `Metric.ball (0 : ℂ) 1` with `outerRadius μ = 1` and `B`-Bessel normalized monomials,
`‖synthesisOp μ hm hB g‖ ^ 2 = ∑' j : ι, w j * ‖evalFun g (lam j)‖ ^ 2`. -/
theorem norm_synthesisOp_sq_atomic {ι : Type*} {lam : ι → ℂ}
    (hinj : Function.Injective lam) (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    {μ : Measure ℂ} (hμ_eq : μ = atomicMeasure lam w)
    (hm : ∀ n : ℕ, 0 < moment μ n) (hr : outerRadius μ = 1) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (g : H0Space μ hm) :
    ‖synthesisOp μ hm hB g‖ ^ 2 = ∑' j : ι, w j * ‖evalFun g (lam j)‖ ^ 2 := by
  subst hμ_eq
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  have hparseval := InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp
      (atomHilbertBasis hinj hw_pos hw_sum).isParsevalFrame)
  have hlow := (hparseval.2.2 (synthesisOp (atomicMeasure lam w) hm hB g)).2.1
  have hhigh := (hparseval.2.2 (synthesisOp (atomicMeasure lam w) hm hB g)).2.2
  simp only [one_mul] at hlow hhigh
  have heq : (∑' j : ι, ‖⟪atomHilbertBasis hinj hw_pos hw_sum j,
      synthesisOp (atomicMeasure lam w) hm hB g⟫_ℂ‖ ^ 2) =
      ∑' j : ι, w j * ‖evalFun g (lam j)‖ ^ 2 := by
    refine tsum_congr fun j ↦ ?_
    rw [atomHilbertBasis_apply, inner_atomONB_apply hinj hw_pos hw_sum j,
      synthesisOp_apply_atom_eq_evalFun hinj hlam hw_pos hw_sum rfl hm hr hB g j,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hw_pos j).le]
  rw [← heq]
  exact le_antisymm hlow hhigh

/-- **Corollary 2.4**: for `μ = atomicMeasure lam w`
in `Metric.ball (0 : ℂ) 1` with `outerRadius μ = 1` and `B`-Bessel normalized monomials, `g`
belongs to `LinearMap.ker (synthesisOp μ hm hB).toLinearMap` if and only if
`evalFun g (lam j) = 0` for every `j`. -/
theorem mem_ker_synthesisOp_iff_forall_evalFun_eq_zero {ι : Type*} {lam : ι → ℂ}
    (hinj : Function.Injective lam) (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    {μ : Measure ℂ} (hμ_eq : μ = atomicMeasure lam w)
    (hm : ∀ n : ℕ, 0 < moment μ n) (hr : outerRadius μ = 1) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (g : H0Space μ hm) :
    g ∈ LinearMap.ker (synthesisOp μ hm hB).toLinearMap ↔ ∀ j : ι, evalFun g (lam j) = 0 := by
  have hsum := summable_weight_mul_norm_evalFun_sq hinj hlam hw_pos hw_sum hμ_eq hm hr hB g
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← norm_eq_zero, ← sq_eq_zero_iff,
    norm_synthesisOp_sq_atomic hinj hlam hw_pos hw_sum hμ_eq hm hr hB g]
  refine ⟨fun h0 j ↦ ?_, fun hall ↦ ?_⟩
  · have hnonneg : ∀ i : ι, 0 ≤ w i * ‖evalFun g (lam i)‖ ^ 2 :=
      fun i ↦ mul_nonneg (hw_pos i).le (sq_nonneg _)
    have hterm0 : w j * ‖evalFun g (lam j)‖ ^ 2 = 0 :=
      le_antisymm (h0 ▸ hsum.le_tsum j fun i _ ↦ hnonneg i) (hnonneg j)
    rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hterm0
    exact hterm0.resolve_left (hw_pos j).ne'
  · simp [hall]

private lemma inner_normMonomial_atomONB_eq_inner_basisVec
    {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    [IsFiniteMeasure (atomicMeasure lam w)]
    (hμ : (atomicMeasure lam w) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (hm : ∀ n : ℕ, 0 < moment (atomicMeasure lam w) n)
    (hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n ↦ r ^ (2 * n) / moment (atomicMeasure lam w) n))
    (n : ℕ) (j : ι) :
    ⟪normMonomial (atomicMeasure lam w) n, atomONB lam w j⟫_ℂ =
      ⟪basisVec (moment (atomicMeasure lam w)) hm n,
        (Real.sqrt (w j) : ℂ) •
          kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j)⟫_ℂ := by
  rw [← inner_conj_symm, inner_atomONB_apply hinj hw_pos hw_sum j]
  have hpos_sing : 0 < atomicMeasure lam w {lam j} := by
    rw [atomicMeasure_singleton hinj w j]
    exact ENNReal.ofReal_pos.mpr (hw_pos j)
  have hat : (normMonomial (atomicMeasure lam w) n : ℂ → ℂ) (lam j) =
      (lam j) ^ n / (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ) := by
    by_contra hne
    have hnull : atomicMeasure lam w {lam j} = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (normMonomial_ae_eq hμ n)
      rw [mem_singleton_iff] at hz
      rwa [hz]
    exact hpos_sing.ne' hnull
  rw [hat, map_mul, Complex.conj_ofReal, map_div₀, map_pow, Complex.conj_ofReal]
  rw [inner_eq_tsum]
  have htsum : (∑' k : ℕ,
      starRingEnd ℂ (coeff (basisVec (moment (atomicMeasure lam w)) hm n) k) *
        coeff ((Real.sqrt (w j) : ℂ) •
          kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j)) k *
        (moment (atomicMeasure lam w) k : ℂ)) =
      starRingEnd ℂ (coeff (basisVec (moment (atomicMeasure lam w)) hm n) n) *
        coeff ((Real.sqrt (w j) : ℂ) •
          kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j)) n *
        (moment (atomicMeasure lam w) n : ℂ) := by
    refine tsum_eq_single n fun k hk ↦ ?_
    simp [coeff_basisVec_ne hk]
  rw [htsum, coeff_basisVec_self]
  simp only [coeff_smul, coeff_kernelVec hsum_mom (hlam j) n, map_div₀, map_one,
    Complex.conj_ofReal]
  have hmn_ne : (moment (atomicMeasure lam w) n : ℂ) ≠ 0 := by
    exact_mod_cast (hm n).ne'
  have hsqrt_ne : (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hm n)).ne'
  calc (Real.sqrt (w j) : ℂ) *
        ((starRingEnd ℂ (lam j)) ^ n / (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ))
      = (1 / (Real.sqrt (moment (atomicMeasure lam w) n) : ℂ)) *
          ((Real.sqrt (w j) : ℂ) *
            ((starRingEnd ℂ (lam j)) ^ n / (moment (atomicMeasure lam w) n : ℂ))) *
          (moment (atomicMeasure lam w) n : ℂ) := by
        field_simp [hmn_ne, hsqrt_ne]

private lemma finset_sum_atomONB_norm_sq_and_inner_tsum
    {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    [IsFiniteMeasure (atomicMeasure lam w)]
    (hμ : (atomicMeasure lam w) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (hm : ∀ n : ℕ, 0 < moment (atomicMeasure lam w) n)
    (hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n ↦ r ^ (2 * n) / moment (atomicMeasure lam w) n))
    (s : Finset ι) (c : ι → ℂ) :
    ‖∑ j ∈ s, c j • atomONB lam w j‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 ∧
    Summable (fun n : ℕ ↦ ‖⟪normMonomial (atomicMeasure lam w) n,
      ∑ j ∈ s, c j • atomONB lam w j⟫_ℂ‖ ^ 2) ∧
    (∑' n : ℕ, ‖⟪normMonomial (atomicMeasure lam w) n,
      ∑ j ∈ s, c j • atomONB lam w j⟫_ℂ‖ ^ 2) =
      ‖∑ j ∈ s, c j • ((Real.sqrt (w j) : ℂ) •
        kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j))‖ ^ 2 := by
  have horth := (orthonormal_atomONB hinj hw_pos hw_sum).isRieszSequence
  have hnorm_g : ‖∑ j ∈ s, c j • atomONB lam w j‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 :=
    le_antisymm (by simpa using horth.norm_sum_sq_le s c)
      (by simpa using horth.le_norm_sum_sq s c)
  have hinner_eq : ∀ n : ℕ,
      ⟪normMonomial (atomicMeasure lam w) n, ∑ j ∈ s, c j • atomONB lam w j⟫_ℂ =
        ⟪basisVec (moment (atomicMeasure lam w)) hm n,
          ∑ j ∈ s, c j • ((Real.sqrt (w j) : ℂ) •
            kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j))⟫_ℂ := by
    intro n
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right,
      inner_normMonomial_atomONB_eq_inner_basisVec hinj hlam hw_pos hw_sum hμ hm hsum_mom n j]
  have hparseval := InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp
      (hilbertBasis_basisVec (moment (atomicMeasure lam w)) hm).isParsevalFrame)
  let v := ∑ j ∈ s, c j • ((Real.sqrt (w j) : ℂ) •
    kernelVec (moment (atomicMeasure lam w)) hm hsum_mom (lam j))
  have hsum_h := (hparseval.2.2 v).1
  have hlow_h := (hparseval.2.2 v).2.1
  have hhigh_h := (hparseval.2.2 v).2.2
  simp only [hilbertBasis_basisVec_apply, one_mul] at hsum_h hlow_h hhigh_h
  simp_rw [hinner_eq]
  exact ⟨hnorm_g, hsum_h, le_antisymm hhigh_h hlow_h⟩

/-- **Theorem 2.5**: for a purely atomic measure
`μ = atomicMeasure lam w` on `Metric.ball (0 : ℂ) 1` with `outerRadius μ = 1`, the normalized
monomials `(normMonomial μ)` form an `(A, B)`-Hilbert frame for `Lp ℂ 2 μ` if and only if
`j ↦ √(w j) • K_{lam j}` is an `(A, B)`-Riesz sequence in `H0Space μ hm`. -/
theorem isHilbertFrame_normMonomial_iff_isRieszSequence_kernelVec
    {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    {μ : Measure ℂ} (hμ_eq : μ = atomicMeasure lam w)
    (hm : ∀ n : ℕ, 0 < moment μ n) (hr : outerRadius μ = 1) (A B : ℝ) :
    let hfin : IsFiniteMeasure μ := hμ_eq ▸ isFiniteMeasure_atomicMeasure hw_pos hw_sum
    let hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
      hμ_eq ▸ atomicMeasure_closedBall_compl hlam
    let h : ι → H0Space μ hm := fun j ↦
      (Real.sqrt (w j) : ℂ) •
        kernelVec (moment μ) hm
          (fun _r hr0 hr1 ↦ @moment_summable_of_outerRadius_eq_one μ hfin hμ hr hm _r hr0 hr1)
          (lam j)
    InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ) A B ↔
      InnerProductSpace.IsRieszSequence ℂ h A B := by
  subst hμ_eq
  intro hfin hμ h
  have hsum_mom : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n ↦ r ^ (2 * n) / moment (atomicMeasure lam w) n) :=
    fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ hr hm hr0 hr1
  refine ⟨fun hf ↦ ?_, fun hr_seq ↦ ?_⟩
  · have hf' := InnerProductSpace.isHilbertFrame_iff.mp hf
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hf'.1, hf'.2.1, fun s c ↦ ?_⟩
    obtain ⟨hnorm_g, _, htsum_eq⟩ :=
      finset_sum_atomONB_norm_sq_and_inner_tsum hinj hlam hw_pos hw_sum hμ hm hsum_mom s c
    have hlow := (hf'.2.2 (∑ j ∈ s, c j • atomONB lam w j)).2.1
    have hhigh := (hf'.2.2 (∑ j ∈ s, c j • atomONB lam w j)).2.2
    rw [hnorm_g, htsum_eq] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  · have hr_seq' := InnerProductSpace.isRieszSequence_iff.mp hr_seq
    let V : Submodule ℂ (Lp ℂ 2 (atomicMeasure lam w)) :=
      Submodule.span ℂ (Set.range (atomONB lam w))
    have hV_dense : Dense (V : Set (Lp ℂ 2 (atomicMeasure lam w))) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      have hbasis := (atomHilbertBasis hinj hw_pos hw_sum).dense_span
      have hrng_eq :
          Set.range (atomHilbertBasis hinj hw_pos hw_sum) = Set.range (atomONB lam w) := by
        ext x
        simp
      rwa [hrng_eq] at hbasis
    have hV_bounds : ∀ g ∈ V,
        Summable (fun n : ℕ ↦ ‖⟪normMonomial (atomicMeasure lam w) n, g⟫_ℂ‖ ^ 2) ∧
          A * ‖g‖ ^ 2 ≤ (∑' n : ℕ, ‖⟪normMonomial (atomicMeasure lam w) n, g⟫_ℂ‖ ^ 2) ∧
          (∑' n : ℕ, ‖⟪normMonomial (atomicMeasure lam w) n, g⟫_ℂ‖ ^ 2) ≤ B * ‖g‖ ^ 2 := by
      intro g hg
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
      rw [Finsupp.sum]
      obtain ⟨hnorm_g, hsum_g, htsum_eq⟩ :=
        finset_sum_atomONB_norm_sq_and_inner_tsum hinj hlam hw_pos hw_sum hμ hm hsum_mom
          c.support c
      refine ⟨hsum_g, ?_, ?_⟩
      · rw [hnorm_g, htsum_eq]
        exact (hr_seq'.2.2 c).1
      · rw [hnorm_g, htsum_eq]
        exact (hr_seq'.2.2 c).2
    have hB_upper : ∀ (N : ℕ) (f : Lp ℂ 2 (atomicMeasure lam w)),
        ∑ n ∈ Finset.range N, ‖⟪normMonomial (atomicMeasure lam w) n, f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
      intro N
      have hclosed : IsClosed {f : Lp ℂ 2 (atomicMeasure lam w) |
          ∑ n ∈ Finset.range N, ‖⟪normMonomial (atomicMeasure lam w) n, f⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      refine fun f ↦ hclosed.closure_subset_iff.mpr (fun g hg ↦ ?_) (hV_dense f)
      obtain ⟨hsum_g, _, hhigh_g⟩ := hV_bounds g hg
      exact (hsum_g.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)).trans hhigh_g
    have hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial (atomicMeasure lam w)) B := by
      refine InnerProductSpace.isBesselFamily_iff.mpr
        ⟨(hr_seq'.1.trans_le hr_seq'.2.1).le, fun f ↦ ?_⟩
      have hsum := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (fun N ↦ hB_upper N f)
      exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) (fun N ↦ hB_upper N f)⟩
    have hB' := InnerProductSpace.isBesselFamily_iff.mp hB
    refine InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨hr_seq'.1, hr_seq'.2.1, fun f ↦ ⟨(hB'.2 f).1, ?_, (hB'.2 f).2⟩⟩
    rw [← norm_analysisOp_sq (atomicMeasure lam w) hm hB f]
    have hclosed_low : IsClosed {f : Lp ℂ 2 (atomicMeasure lam w) |
        A * ‖f‖ ^ 2 ≤ ‖analysisOp (atomicMeasure lam w) hm hB f‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine hclosed_low.closure_subset_iff.mpr (fun g hg ↦ ?_) (hV_dense f)
    simp only [Set.mem_ofPred_eq]
    rw [norm_analysisOp_sq (atomicMeasure lam w) hm hB g]
    exact (hV_bounds g hg).2.1

end Corollary24AndTheorem25

end Papers.arxiv_2609_23804
