module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix",
   arXiv:2609.31983 (v1), https://arxiv.org/abs/2609.31983. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_31983.CrossEntropyFisher

/-!
# Cross-Class Gradient Aggregation and Top-Subspace Alignment

Formalizes Section 4.1 (`\label{eq:papyan_def}`, Theorem 3 `\label{thm:simplify_g_prime}`, and
Theorem 4 `\label{thm:g_subspace_diff}`), Appendix D, Appendix E, and Lemma 2
(`\label{lem:q_inner_diff}`, Appendix F) of Fangshuo Liao and Anastasios Kyrillidis,
*Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix*
(`arXiv:2609.31983v1`):

- `crossClassSampleGrad`, `papyanClassGrad`, `papyanGramMatrix`, `weightedClassGrad`:
  cross-class gradient aggregations and softmax-weighted class gradients;
- `thm_simplify_g_prime`: Theorem 3 showing `g̃_c = -(ω_c C)⁻¹ g'_c` and equality of the spans
  and Gram range `range(Ĝ) = span{g̃_1, ..., g̃_C} = span{g'_1, ..., g'_C}`;
- `lem_q_inner_diff`: Lemma 2 bounding `(qᵀ(g'_c - p̄_c g_c))^2 ≤ (1/4) qᵀ Σ_c q`;
- `thm_g_subspace_diff`: Theorem 4 in its exact class-weighted form (matching Appendix E) bounding
  `σ_min(Uᵀ U')^2 ≥ 1 - ‖Σ_bulk‖_2 / (4 σ_C(G̃)^2)`;
- `thm_g_subspace_diff_minWeight`: minimum-class-weight corollary on the unweighted row matrix `G'`.

## Source correspondence

* `main.tex` (`arXiv:2609.31983v1`), Section 4.1, Appendices D, E, F:
  - `\label{eq:papyan_def}` (Eq. 9) -> `crossClassSampleGrad`, `papyanClassGrad`,
    `papyanGramMatrix`, `weightedClassGrad`
  - `\label{thm:simplify_g_prime}` (Theorem 3) -> `papyanClassGrad_eq_neg_smul_weightedClassGrad`,
    `thm_simplify_g_prime`
  - `\label{lem:q_inner_diff}` (Lemma 2) -> `lem_q_inner_diff`
  - `\label{thm:g_subspace_diff}` (Theorem 4) -> `thm_g_subspace_diff`,
    `thm_g_subspace_diff_minWeight`

## Formalization notes

* `main.tex` (`arXiv:2609.31983v1`), Theorem 4 (Section 4.1, line 225): the main-text display
  writes `σ_C(G')^2` for the unweighted row matrix `G'` with `c`-th row `g'_c`, omitting the
  class-proportion weights `√(n_c / n)` used in Appendix E (line 451). `thm_g_subspace_diff`
  formalizes the exact class-weighted statement proved in Appendix E, and
  `thm_g_subspace_diff_minWeight` states the corresponding bound on `σ_C(G')^2` with
  `min_c (n_c / n)`. See `README.md#formalization-notes` and
  `Papers/arxiv_2609_31983/Errata.lean` for a compiling counterexample.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_31983

section CrossClassSimplification

variable {p C n : ℕ}

/-- Softmax probability `p_{i, c'} = softmax(z_i)_{c'}` of sample `i` for class `c'`. -/
noncomputable def sampleSoftmax (z : Fin n → Fin C → ℝ) (i : Fin n) (c' : Fin C) : ℝ :=
  Finset.softmax Finset.univ (z i) c'

/-- Per-sample cross-class gradient `g̃_{i, c'} = J_iᵀ (p_i - e_{c'})` of sample `i` evaluated
at candidate label `c'`. -/
noncomputable def crossClassSampleGrad (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (i : Fin n) (c' : Fin C) : Fin p → ℝ :=
  fun k ↦ ∑ c'' : Fin C,
    jac i c'' k * (sampleSoftmax z i c'' - if c'' = c' then (1 : ℝ) else 0)

/-- Definitional expansion of `crossClassSampleGrad`. -/
theorem crossClassSampleGrad_def (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (i : Fin n) (c' : Fin C) :
    crossClassSampleGrad z jac i c' =
      fun k ↦ ∑ c'' : Fin C,
        jac i c'' k * (sampleSoftmax z i c'' - if c'' = c' then (1 : ℝ) else 0) :=
  rfl

/-- True-label per-sample gradient `ĝ_i = g̃_{i, y_i}` under cross-entropy loss. -/
noncomputable def trueSampleGrad (z : Fin n → Fin C → ℝ) (y : Fin n → Fin C)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (i : Fin n) : Fin p → ℝ :=
  crossClassSampleGrad z jac i (y i)

/-- Definitional expansion of `trueSampleGrad`. -/
theorem trueSampleGrad_def (z : Fin n → Fin C → ℝ) (y : Fin n → Fin C)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (i : Fin n) :
    trueSampleGrad z y jac i = crossClassSampleGrad z jac i (y i) :=
  rfl

/-- Cross-class sample weight `ω_{i, c, c'} = p_{i, c'} / (n_c C)` (Equation 9). -/
noncomputable def crossClassWeightSample (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (i : Fin n) (c' : Fin C) : ℝ :=
  sampleSoftmax z i c' / ((classCount y (y i) : ℝ) * (C : ℝ))

/-- Aggregated cross-class pair weight `ω_{c, c'} = ∑_{i ∈ I_c} ω_{i, c, c'}` (Equation 9). -/
noncomputable def crossClassWeightPair (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (c c' : Fin C) : ℝ :=
  ∑ i ∈ classIndices y c, sampleSoftmax z i c' / ((classCount y c : ℝ) * (C : ℝ))

/-- Cross-class pair gradient `g̃_{c, c'} = ∑_{i ∈ I_c} (ω_{i, c, c'} / ω_{c, c'}) g̃_{i, c'}`
(Equation 9). -/
noncomputable def crossClassGradPair (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (c c' : Fin C) : Fin p → ℝ :=
  ∑ i ∈ classIndices y c,
    ((sampleSoftmax z i c' / ((classCount y c : ℝ) * (C : ℝ))) /
      crossClassWeightPair y z c c') • crossClassSampleGrad z jac i c'

/-- Off-diagonal cross-class weight `ω_c = ∑_{c' ≠ c} ω_{c, c'}` (Equation 9). -/
noncomputable def crossClassWeightTotal (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (c : Fin C) : ℝ :=
  ∑ c' ∈ Finset.univ.erase c, crossClassWeightPair y z c c'

/-- Cross-class aggregated gradient `g̃_c = ∑_{c' ≠ c} (ω_{c, c'} / ω_c) g̃_{c, c'}`
(Equation 9). -/
noncomputable def papyanClassGrad (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (c : Fin C) : Fin p → ℝ :=
  ∑ c' ∈ Finset.univ.erase c,
    (crossClassWeightPair y z c c' / crossClassWeightTotal y z c) •
      crossClassGradPair y z jac c c'

/-- Rank-`C` cross-class moment matrix `Ĝ = ∑_{c=1}^C ω_c g̃_c g̃_cᵀ` (Section 4.1). -/
noncomputable def papyanGramMatrix (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ c : Fin C, crossClassWeightTotal y z c •
    vecOuter (papyanClassGrad y z jac c) (papyanClassGrad y z jac c)

/-- Simplified softmax-weighted class gradient `g'_c = n_c⁻¹ ∑_{i ∈ I_c} p_{i, c} ĝ_i`
(Theorem 3). -/
noncomputable def weightedClassGrad (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (c : Fin C) : Fin p → ℝ :=
  ((classCount y c : ℝ)⁻¹) •
    ∑ i ∈ classIndices y c, sampleSoftmax z i c • trueSampleGrad z y jac i

/-- Definitional expansion of `weightedClassGrad`. -/
theorem weightedClassGrad_def (y : Fin n → Fin C) (z : Fin n → Fin C → ℝ)
    (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (c : Fin C) :
    weightedClassGrad y z jac c =
      ((classCount y c : ℝ)⁻¹) •
        ∑ i ∈ classIndices y c, sampleSoftmax z i c • trueSampleGrad z y jac i :=
  rfl

/-- Probability-weighted sum of cross-class sample gradients vanishes for every sample `i`:
`∑_{c'=1}^C p_{i, c'} g̃_{i, c'} = 0` (Appendix D, Equation 432). -/
theorem sum_sampleSoftmax_smul_crossClassSampleGrad_eq_zero (hC : 0 < C)
    (z : Fin n → Fin C → ℝ) (jac : Fin n → Matrix (Fin C) (Fin p) ℝ) (i : Fin n) :
    ∑ c' : Fin C, sampleSoftmax z i c' • crossClassSampleGrad z jac i c' = 0 := by
  classical
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hsum_p : ∑ c' : Fin C, sampleSoftmax z i c' = 1 := Finset.sum_softmax huniv (z i)
  ext k
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, crossClassSampleGrad, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c'' _ ↦ ?_
  have h1 : ∑ c' : Fin C,
      sampleSoftmax z i c' * (jac i c'' k *
        (sampleSoftmax z i c'' - if c'' = c' then (1 : ℝ) else 0)) =
      jac i c'' k * ((∑ c' : Fin C, sampleSoftmax z i c') * sampleSoftmax z i c'' -
        ∑ c' : Fin C, if c'' = c' then sampleSoftmax z i c' else 0) := by
    have hmul : ∀ c' : Fin C,
        sampleSoftmax z i c' * (jac i c'' k *
          (sampleSoftmax z i c'' - if c'' = c' then (1 : ℝ) else 0)) =
        jac i c'' k * (sampleSoftmax z i c' * sampleSoftmax z i c'' -
          if c'' = c' then sampleSoftmax z i c' else 0) := by
      intro c'
      by_cases h : c'' = c' <;> simp [h] <;> ring
    simp_rw [hmul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_mul]
  have h2 : ∑ c' : Fin C, (if c'' = c' then sampleSoftmax z i c' else 0) =
      sampleSoftmax z i c'' := by
    simp
  rw [h1, hsum_p, h2]
  ring

/-- Off-diagonal cross-class weight `ω_c` is strictly positive when `2 ≤ C` and `0 < n_c`. -/
theorem crossClassWeightTotal_pos (hC : 2 ≤ C) (y : Fin n → Fin C)
    (z : Fin n → Fin C → ℝ) {c : Fin C} (hnc : 0 < classCount y c) :
    0 < crossClassWeightTotal y z c := by
  classical
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have herase : (Finset.univ.erase c).Nonempty := by
    have hcard : 1 < (Finset.univ : Finset (Fin C)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ c)]; omega)
  unfold crossClassWeightTotal
  refine Finset.sum_pos (fun c' _ ↦ ?_) herase
  unfold crossClassWeightPair
  refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.card_pos.mp hnc)
  have hp : 0 < sampleSoftmax z i c' := Finset.softmax_pos huniv (z i) c'
  have hnc_pos : (0 : ℝ) < classCount y c := Nat.cast_pos.mpr hnc
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  positivity

/-- **Appendix D exact identity**: `g̃_c = -(ω_c C)⁻¹ • g'_c` for every class `c`. -/
theorem papyanClassGrad_eq_neg_smul_weightedClassGrad (hC : 2 ≤ C) (y : Fin n → Fin C)
    (z : Fin n → Fin C → ℝ) (jac : Fin n → Matrix (Fin C) (Fin p) ℝ)
    {c : Fin C} (hnc : 0 < classCount y c) :
    papyanClassGrad y z jac c =
      -((crossClassWeightTotal y z c * (C : ℝ))⁻¹ • weightedClassGrad y z jac c) := by
  classical
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hω_pos : 0 < crossClassWeightTotal y z c := crossClassWeightTotal_pos hC y z hnc
  have hω_ne : crossClassWeightTotal y z c ≠ 0 := hω_pos.ne'
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc_ne : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc.ne'
  have hpair_ne : ∀ c' : Fin C, crossClassWeightPair y z c c' ≠ 0 := by
    intro c'
    refine ne_of_gt (Finset.sum_pos (fun i _ ↦ ?_) (Finset.card_pos.mp hnc))
    have hp : 0 < sampleSoftmax z i c' := Finset.softmax_pos huniv (z i) c'
    have hnc_pos : (0 : ℝ) < classCount y c := Nat.cast_pos.mpr hnc
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
    positivity
  ext k
  simp only [papyanClassGrad, crossClassGradPair, weightedClassGrad, trueSampleGrad,
    Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hterm : ∀ c' ∈ Finset.univ.erase c,
      (crossClassWeightPair y z c c' / crossClassWeightTotal y z c) *
        ∑ i ∈ classIndices y c,
          ((sampleSoftmax z i c' / ((classCount y c : ℝ) * (C : ℝ))) /
            crossClassWeightPair y z c c') * crossClassSampleGrad z jac i c' k =
      ((crossClassWeightTotal y z c * (classCount y c : ℝ) * (C : ℝ))⁻¹) *
        ∑ i ∈ classIndices y c, sampleSoftmax z i c' * crossClassSampleGrad z jac i c' k := by
    intro c' _
    have hpne := hpair_ne c'
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hpne, hω_ne, hnc_ne, hC_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ i ∈ classIndices y c,
      ∑ c' ∈ Finset.univ.erase c, sampleSoftmax z i c' * crossClassSampleGrad z jac i c' k =
      -(sampleSoftmax z i c * crossClassSampleGrad z jac i c k) := by
    intro i _
    have h0 := congrFun (sum_sampleSoftmax_smul_crossClassSampleGrad_eq_zero (by omega) z jac i) k
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)] at h0
    linarith
  rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib]
  have hy_eq : ∀ i ∈ classIndices y c,
      crossClassSampleGrad z jac i c k = crossClassSampleGrad z jac i (y i) k := by
    intro i hi
    rw [mem_classIndices.mp hi]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hy_eq i hi]]
  field_simp [hω_ne, hnc_ne, hC_ne]

/-- **Theorem 3 (`thm:simplify_g_prime`)**: For `2 ≤ C` and nonempty classes `0 < n_c`,
the cross-class gradients `{g̃_1, ..., g̃_C}`, the softmax-weighted class gradients
`{g'_1, ..., g'_C}`, and the column/row range of `Ĝ = ∑_c ω_c g̃_c g̃_cᵀ` all span the exact
same subspace of `ℝ^p`. -/
theorem thm_simplify_g_prime (hC : 2 ≤ C) (y : Fin n → Fin C)
    (z : Fin n → Fin C → ℝ) (jac : Fin n → Matrix (Fin C) (Fin p) ℝ)
    (hnc : ∀ c : Fin C, 0 < classCount y c) :
    Submodule.span ℝ (Set.range (papyanClassGrad y z jac)) =
      Submodule.span ℝ (Set.range (weightedClassGrad y z jac)) ∧
    LinearMap.range ((papyanGramMatrix y z jac).toEuclideanLin) =
      Submodule.span ℝ (Set.range fun c : Fin C ↦
        (WithLp.toLp 2 (weightedClassGrad y z jac c) : EuclideanSpace ℝ (Fin p))) := by
  have hω_pos : ∀ c : Fin C, 0 < crossClassWeightTotal y z c :=
    fun c ↦ crossClassWeightTotal_pos hC y z (hnc c)
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hspan_eq : Submodule.span ℝ (Set.range (papyanClassGrad y z jac)) =
      Submodule.span ℝ (Set.range (weightedClassGrad y z jac)) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      rw [papyanClassGrad_eq_neg_smul_weightedClassGrad hC y z jac (hnc c)]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have hrec : weightedClassGrad y z jac c =
          (-(crossClassWeightTotal y z c * (C : ℝ))) • papyanClassGrad y z jac c := by
        rw [papyanClassGrad_eq_neg_smul_weightedClassGrad hC y z jac (hnc c),
          smul_neg, neg_smul, neg_neg, smul_smul,
          mul_inv_cancel₀ (mul_pos (hω_pos c) hC_pos).ne', one_smul]
      rw [hrec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  refine ⟨hspan_eq, ?_⟩
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
    Submodule.span ℝ (Set.range fun c : Fin C ↦
      (WithLp.toLp 2 (weightedClassGrad y z jac c) : EuclideanSpace ℝ (Fin p)))
  have hS_papyan : S = Submodule.span ℝ (Set.range fun c : Fin C ↦
      (WithLp.toLp 2 (papyanClassGrad y z jac c) : EuclideanSpace ℝ (Fin p))) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have hrec : (WithLp.toLp 2 (weightedClassGrad y z jac c) : EuclideanSpace ℝ (Fin p)) =
          (-(crossClassWeightTotal y z c * (C : ℝ))) •
            WithLp.toLp 2 (papyanClassGrad y z jac c) := by
        ext k
        have h1 := congrFun (papyanClassGrad_eq_neg_smul_weightedClassGrad hC y z jac (hnc c)) k
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
        have hne : crossClassWeightTotal y z c * (C : ℝ) ≠ 0 :=
          (mul_pos (hω_pos c) hC_pos).ne'
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [h1, mul_neg, neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      change (WithLp.toLp 2 (weightedClassGrad y z jac c) : EuclideanSpace ℝ (Fin p)) ∈ _
      rw [hrec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have hrec : (WithLp.toLp 2 (papyanClassGrad y z jac c) : EuclideanSpace ℝ (Fin p)) =
          (-(crossClassWeightTotal y z c * (C : ℝ))⁻¹) •
            WithLp.toLp 2 (weightedClassGrad y z jac c) := by
        ext k
        have h1 := congrFun (papyanClassGrad_eq_neg_smul_weightedClassGrad hC y z jac (hnc c)) k
        simpa [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using h1
      change (WithLp.toLp 2 (papyanClassGrad y z jac c) : EuclideanSpace ℝ (Fin p)) ∈ S
      rw [hrec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have hle : LinearMap.range ((papyanGramMatrix y z jac).toEuclideanLin) ≤ S := by
    rw [hS_papyan]
    rintro _ ⟨x, rfl⟩
    have hvec : (papyanGramMatrix y z jac).toEuclideanLin x =
        ∑ c : Fin C, (crossClassWeightTotal y z c *
          (∑ k : Fin p, papyanClassGrad y z jac c k * x.ofLp k)) •
          (WithLp.toLp 2 (papyanClassGrad y z jac c) : EuclideanSpace ℝ (Fin p)) := by
      ext j
      change ((papyanGramMatrix y z jac) *ᵥ x.ofLp) j = _
      simp only [papyanGramMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, vecOuter_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hvec]
    exact Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have horth_eq : (LinearMap.range ((papyanGramMatrix y z jac).toEuclideanLin))ᗮ = Sᗮ := by
    refine le_antisymm ?_ (Submodule.orthogonal_le hle)
    intro x hx
    rw [hS_papyan, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨c, rfl⟩
    have hinner0 : ⟪(papyanGramMatrix y z jac).toEuclideanLin x, x⟫_ℝ = 0 := by
      rw [Submodule.mem_orthogonal] at hx
      exact hx _ (LinearMap.mem_range_self _ x)
    have hquad : ⟪(papyanGramMatrix y z jac).toEuclideanLin x, x⟫_ℝ =
        ∑ c' : Fin C, crossClassWeightTotal y z c' *
          (∑ k : Fin p, papyanClassGrad y z jac c' k * x.ofLp k) ^ 2 := by
      change x.ofLp ⬝ᵥ (papyanGramMatrix y z jac *ᵥ x.ofLp) = _
      simp only [papyanGramMatrix, dotProduct, Matrix.mulVec, Matrix.sum_apply,
        Matrix.smul_apply, vecOuter_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad] at hinner0
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦
      mul_nonneg (hω_pos c').le (sq_nonneg _)).mp hinner0 c (Finset.mem_univ c)
    have hdot0 : ∑ k : Fin p, papyanClassGrad y z jac c k * x.ofLp k = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (hω_pos c).ne')
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    simpa [mul_comm] using hdot0
  have hge : S ≤ LinearMap.range ((papyanGramMatrix y z jac).toEuclideanLin) := by
    rw [← S.orthogonal_orthogonal,
      ← (LinearMap.range ((papyanGramMatrix y z jac).toEuclideanLin)).orthogonal_orthogonal,
      horth_eq]
  exact le_antisymm hle hge

end CrossClassSimplification

section LemmaTwoAndTheoremFour

variable {p C n : ℕ}

/-- **Lemma 2 (`lem:q_inner_diff`)**: Let `g_c = n_c⁻¹ ∑_{i ∈ I_c} ĝ_i` and
`g'_c = n_c⁻¹ ∑_{i ∈ I_c} p_{i, c} ĝ_i` with `0 ≤ p_{i, c} ≤ 1` (`0 < n_c`). Then for any
vector `q : Fin p → ℝ`, `(q ⬝ᵥ (g'_c - p̄_c • g_c))^2 ≤ (1/4) (q ⬝ᵥ (Σ_c *ᵥ q))`, where
`p̄_c = n_c⁻¹ ∑_{i ∈ I_c} p_{i, c}`. -/
theorem lem_q_inner_diff (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ)
    (prob : Fin n → Fin C → ℝ) {c : Fin C} (hnc : 0 < classCount y c)
    (hp0 : ∀ i ∈ classIndices y c, 0 ≤ prob i c)
    (hp1 : ∀ i ∈ classIndices y c, prob i c ≤ 1)
    (q : Fin p → ℝ) :
    let pBar : ℝ := ((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, prob i c
    let gc := classGradient y grad c
    let gc' : Fin p → ℝ := ((classCount y c : ℝ)⁻¹) •
      ∑ i ∈ classIndices y c, prob i c • grad i
    (q ⬝ᵥ (gc' - pBar • gc)) ^ 2 ≤
      (1 / 4 : ℝ) * (q ⬝ᵥ (classGradCovariance y grad c *ᵥ q)) := by
  intro pBar gc gc'
  have hcne : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc.ne'
  have hcpos : (0 : ℝ) < classCount y c := Nat.cast_pos.mpr hnc
  have hdiff_eq : q ⬝ᵥ (gc' - pBar • gc) =
      ((classCount y c : ℝ)⁻¹) *
        ∑ i ∈ classIndices y c, (prob i c - pBar) * (q ⬝ᵥ (grad i - gc)) := by
    have hpBar_eq : pBar = ((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, prob i c := rfl
    have hgc_eq : gc = ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, grad i :=
      classGradient_def y grad c
    have hgc'_eq : gc' = ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, prob i c • grad i := rfl
    have hsum_p0 : ∑ i ∈ classIndices y c, (prob i c - pBar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← classCount_def, hpBar_eq]
      field_simp [hcne]
      ring
    have h1 : ∑ i ∈ classIndices y c, (prob i c - pBar) * (q ⬝ᵥ (grad i - gc)) =
        (∑ i ∈ classIndices y c, prob i c * (q ⬝ᵥ grad i)) -
          pBar * (∑ i ∈ classIndices y c, q ⬝ᵥ grad i) := by
      have hexp : ∀ i ∈ classIndices y c,
          (prob i c - pBar) * (q ⬝ᵥ (grad i - gc)) =
            prob i c * (q ⬝ᵥ grad i) - pBar * (q ⬝ᵥ grad i) -
              (prob i c - pBar) * (q ⬝ᵥ gc) := fun i _ ↦ by
        simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum_p0, zero_mul, sub_zero]
    rw [h1, hgc'_eq, hgc_eq, dotProduct_sub]
    simp_rw [dotProduct_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (classIndices y c)
    (fun i ↦ prob i c - pBar) (fun i ↦ q ⬝ᵥ (grad i - gc))
  have hvar : ((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, (prob i c - pBar) ^ 2 ≤ 1 / 4 := by
    have hsq_le : ∑ i ∈ classIndices y c, prob i c ^ 2 ≤ ∑ i ∈ classIndices y c, prob i c :=
      Finset.sum_le_sum fun i hi ↦ by nlinarith [hp0 i hi, hp1 i hi]
    have hvar_id : ∑ i ∈ classIndices y c, (prob i c - pBar) ^ 2 =
        (∑ i ∈ classIndices y c, prob i c ^ 2) - (classCount y c : ℝ) * pBar ^ 2 := by
      have hexp : ∀ i ∈ classIndices y c,
          (prob i c - pBar) ^ 2 = prob i c ^ 2 - 2 * pBar * prob i c + pBar ^ 2 := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← classCount_def]
      have hsum_p : ∑ i ∈ classIndices y c, prob i c = (classCount y c : ℝ) * pBar := by
        simp only [pBar]; field_simp [hcne]
      rw [hsum_p]
      ring
    have hvar_le : ((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, (prob i c - pBar) ^ 2 ≤
        pBar * (1 - pBar) := by
      rw [hvar_id]
      have h1 : (∑ i ∈ classIndices y c, prob i c ^ 2) - (classCount y c : ℝ) * pBar ^ 2 ≤
          (classCount y c : ℝ) * pBar - (classCount y c : ℝ) * pBar ^ 2 := by
        have hsum_p : ∑ i ∈ classIndices y c, prob i c = (classCount y c : ℝ) * pBar := by
          simp only [pBar]; field_simp [hcne]
        linarith
      calc
        ((classCount y c : ℝ)⁻¹) *
            ((∑ i ∈ classIndices y c, prob i c ^ 2) - (classCount y c : ℝ) * pBar ^ 2)
            ≤ ((classCount y c : ℝ)⁻¹) *
                ((classCount y c : ℝ) * pBar - (classCount y c : ℝ) * pBar ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcpos.le)
        _ = pBar * (1 - pBar) := by field_simp [hcne]
    nlinarith [sq_nonneg (pBar - 1 / 2)]
  have hcov_split : q ⬝ᵥ (classGradCovariance y grad c *ᵥ q) =
      (q ⬝ᵥ (gc - fullGradient grad)) ^ 2 +
      ((classCount y c : ℝ)⁻¹) *
        ∑ i ∈ classIndices y c, (q ⬝ᵥ (grad i - gc)) ^ 2 := by
    rw [classGradCovariance_eq_between_add_within y grad hnc, Matrix.add_mulVec, dotProduct_add,
      dotProduct_vecOuter_self_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sum_mulVec, dotProduct_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact dotProduct_vecOuter_self_mulVec q (grad i - gc)
  have hwithin_le : ((classCount y c : ℝ)⁻¹) *
      ∑ i ∈ classIndices y c, (q ⬝ᵥ (grad i - gc)) ^ 2 ≤
      q ⬝ᵥ (classGradCovariance y grad c *ᵥ q) := by
    linarith [sq_nonneg (q ⬝ᵥ (gc - fullGradient grad))]
  calc
    (q ⬝ᵥ (gc' - pBar • gc)) ^ 2
        = ((classCount y c : ℝ)⁻¹) ^ 2 *
            (∑ i ∈ classIndices y c, (prob i c - pBar) * (q ⬝ᵥ (grad i - gc))) ^ 2 := by
          rw [hdiff_eq, mul_pow]
    _ ≤ ((classCount y c : ℝ)⁻¹) ^ 2 *
          ((∑ i ∈ classIndices y c, (prob i c - pBar) ^ 2) *
            (∑ i ∈ classIndices y c, (q ⬝ᵥ (grad i - gc)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, (prob i c - pBar) ^ 2) *
          (((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, (q ⬝ᵥ (grad i - gc)) ^ 2) := by
        ring
    _ ≤ (1 / 4 : ℝ) * (q ⬝ᵥ (classGradCovariance y grad c *ᵥ q)) :=
        mul_le_mul hvar hwithin_le (mul_nonneg (inv_nonneg.mpr hcpos.le)
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (by norm_num)

/-- **Theorem 4 (`thm:g_subspace_diff`, exact class-weighted form of Appendix E)**:
Let `U, U' : Matrix (Fin p) (Fin C) ℝ` (`1 ≤ C`) have orthonormal columns spanning
`span{g_1, ..., g_C}` and `span{g'_1, ..., g'_C}` respectively, and let
`G̃ : Matrix (Fin C) (Fin p) ℝ` have `c`-th row `√(n_c / n) • g'_c`. Then
`σ_min(Uᵀ U')^2 ≥ 1 - spectralNorm(Σ_bulk) / (4 σ_C(G̃)^2)`. -/
theorem thm_g_subspace_diff (hC : 1 ≤ C) (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (prob : Fin n → Fin C → ℝ)
    (hnc : ∀ c : Fin C, 0 < classCount y c)
    (hp0 : ∀ c : Fin C, ∀ i ∈ classIndices y c, 0 ≤ prob i c)
    (hp1 : ∀ c : Fin C, ∀ i ∈ classIndices y c, prob i c ≤ 1)
    {U U' : Matrix (Fin p) (Fin C) ℝ}
    (hU : U.IsOrthonormalCols) (hU' : U'.IsOrthonormalCols)
    (hspanU : LinearMap.range U.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin C ↦
        (WithLp.toLp 2 (classGradient y grad c) : EuclideanSpace ℝ (Fin p))))
    (hspanU' : LinearMap.range U'.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin C ↦
        (WithLp.toLp 2 (((classCount y c : ℝ)⁻¹) •
          ∑ i ∈ classIndices y c, prob i c • grad i) : EuclideanSpace ℝ (Fin p)))) :
    let gc' : Fin C → Fin p → ℝ := fun c ↦
      ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, prob i c • grad i
    let Gtilde : Matrix (Fin C) (Fin p) ℝ :=
      Matrix.of fun c k ↦ Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * gc' c k
    1 - Matrix.spectralNorm (gradCovarianceBulk y grad) /
        (4 * (Gtilde.singularValue (C - 1)) ^ 2) ≤
      ((Uᵀ * U').singularValue (C - 1)) ^ 2 := by
  classical
  intro gc' Gtilde
  have hrange_Gt : LinearMap.range Gtildeᵀ.toEuclideanLin = LinearMap.range U'.toEuclideanLin := by
    rw [hspanU']
    refine le_antisymm ?_ ?_
    · rintro _ ⟨α, rfl⟩
      have hvec : Gtildeᵀ.toEuclideanLin α =
          ∑ c : Fin C, (Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * α.ofLp c) •
            (WithLp.toLp 2 (gc' c) : EuclideanSpace ℝ (Fin p)) := by
        ext k
        change (Gtildeᵀ *ᵥ α.ofLp) k = _
        simp only [Gtilde, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hvec]
      exact Submodule.sum_mem _ fun c _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have hw_pos : 0 < Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hnc c)) (Nat.cast_pos.mpr hn))
      refine ⟨(Real.sqrt ((classCount y c : ℝ) / (n : ℝ)))⁻¹ •
        EuclideanSpace.single c (1 : ℝ), ?_⟩
      ext k
      change (Gtildeᵀ *ᵥ
        (((Real.sqrt ((classCount y c : ℝ) / (n : ℝ)))⁻¹ •
          EuclideanSpace.single c (1 : ℝ)).ofLp)) k = gc' c k
      simp only [Gtilde, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      field_simp [hw_pos.ne']
  by_cases hσ0 : Gtilde.singularValue (C - 1) = 0
  · exfalso
    have hrank_lt : Gtilde.rank ≤ C - 1 :=
      (Matrix.singularValue_eq_zero_iff Gtilde (C - 1)).mp hσ0
    have hGt_rank : Gtildeᵀ.rank ≤ C - 1 := by simpa using hrank_lt
    have hcard_eq : Fintype.card (Fin C) ≤ C - 1 := by
      rw [← hU'.rank_eq_card, Matrix.rank_eq_finrank_range_toEuclideanLin, ← hrange_Gt,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hGt_rank
    simp only [Fintype.card_fin] at hcard_eq
    omega
  have hσ_pos : 0 < Gtilde.singularValue (C - 1) :=
    lt_of_le_of_ne (Matrix.singularValue_nonneg Gtilde (C - 1)) (Ne.symm hσ0)
  -- For any unit vector w ∈ ℝ^C, bound ‖(Uᵀ U') w‖^2 from below
  have hw_bound : ∀ w : EuclideanSpace ℝ (Fin C), ‖w‖ = 1 →
      1 - Matrix.spectralNorm (gradCovarianceBulk y grad) /
          (4 * (Gtilde.singularValue (C - 1)) ^ 2) ≤
        ‖(Uᵀ * U').toEuclideanLin w‖ ^ 2 := by
    intro w hw
    let u' : EuclideanSpace ℝ (Fin p) := U'.toEuclideanLin w
    have hu'_norm : ‖u'‖ = 1 := by rw [hU'.norm_toEuclideanLin, hw]
    obtain ⟨α, hα_eq⟩ : u' ∈ LinearMap.range Gtildeᵀ.toEuclideanLin := by
      rw [hrange_Gt]; exact ⟨w, rfl⟩
    have hα_bound : Gtilde.singularValue (C - 1) ^ 2 * ‖α‖ ^ 2 ≤ 1 := by
      have hlow : Gtilde.singularValue (C - 1) * ‖α‖ ≤ 1 := by
        simpa [Matrix.singularValue_transpose, hα_eq, hu'_norm] using
          Matrix.singularValue_min_mul_norm_le_norm_apply hC Gtildeᵀ α
      calc
        Gtilde.singularValue (C - 1) ^ 2 * ‖α‖ ^ 2
            = (Gtilde.singularValue (C - 1) * ‖α‖) ^ 2 := by ring
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (mul_nonneg hσ_pos.le (norm_nonneg α)) hlow 2
        _ = 1 := one_pow 2
    let Q : Matrix (Fin p) (Fin p) ℝ := 1 - U * Uᵀ
    have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
    have hQ2 : Q * Q = Q := by
      calc
        Q * Q = (1 - U * Uᵀ) - (1 - U * Uᵀ) * (U * Uᵀ) := by
          simp [Q, Matrix.mul_sub]
        _ = (1 - U * Uᵀ) - (U * Uᵀ - U * (Uᵀ * U) * Uᵀ) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = Q := by
          rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one, sub_self, sub_zero]
    let q : EuclideanSpace ℝ (Fin p) := Q.toEuclideanLin u'
    have hpyth : ‖(Uᵀ * U').toEuclideanLin w‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
      have hUU_norm : ‖(U * Uᵀ).toEuclideanLin u'‖ ^ 2 = ‖(Uᵀ * U').toEuclideanLin w‖ ^ 2 := by
        have h1 : (U * Uᵀ).toEuclideanLin u' = U.toEuclideanLin ((Uᵀ * U').toEuclideanLin w) := by
          ext i
          change ((U * Uᵀ) *ᵥ (U' *ᵥ w.ofLp)) i = (U *ᵥ ((Uᵀ * U') *ᵥ w.ofLp)) i
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, hU.norm_toEuclideanLin]
      have hproj_sum : (U * Uᵀ).toEuclideanLin u' + q = u' := by
        ext i
        change ((U * Uᵀ) *ᵥ u'.ofLp) i + ((1 - U * Uᵀ) *ᵥ u'.ofLp) i = u'.ofLp i
        rw [← Pi.add_apply, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
      have horth_pq : ⟪(U * Uᵀ).toEuclideanLin u', q⟫_ℝ = 0 := by
        have h1 := ContinuousLinearMap.ext_iff.mp
          hU.toEuclideanLin_mul_transpose_eq_starProjection u'
        have h2 := ContinuousLinearMap.ext_iff.mp
          hU.toEuclideanLin_one_sub_mul_transpose_eq_starProjection u'
        change ⟪LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin u',
          LinearMap.toContinuousLinearMap Q.toEuclideanLin u'⟫_ℝ = 0
        rw [h1, h2]
        exact Submodule.inner_right_of_mem_orthogonal
          ((LinearMap.range U.toEuclideanLin).starProjection_apply_mem u')
          ((LinearMap.range U.toEuclideanLin)ᗮ.starProjection_apply_mem u')
      have hnorm_add := norm_add_sq_real ((U * Uᵀ).toEuclideanLin u') q
      rw [hproj_sum, hu'_norm, horth_pq, hUU_norm] at hnorm_add
      linarith
    have hq_orth_gc : ∀ c : Fin C, q.ofLp ⬝ᵥ classGradient y grad c = 0 := by
      intro c
      have hq_mem : q ∈ (LinearMap.range U.toEuclideanLin)ᗮ := by
        have h2 := ContinuousLinearMap.ext_iff.mp
          hU.toEuclideanLin_one_sub_mul_transpose_eq_starProjection u'
        have hq_eq : q = (LinearMap.range U.toEuclideanLin)ᗮ.starProjection u' := h2
        rw [hq_eq]
        exact Submodule.starProjection_apply_mem _ _
      rw [hspanU] at hq_mem
      have hinner0 := Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (⟨c, rfl⟩ :
          (WithLp.toLp 2 (classGradient y grad c) : EuclideanSpace ℝ (Fin p)) ∈
            Set.range fun c : Fin C ↦
              (WithLp.toLp 2 (classGradient y grad c) : EuclideanSpace ℝ (Fin p))))
        hq_mem
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm] using
        hinner0
    have hq_orth_g : q.ofLp ⬝ᵥ fullGradient grad = 0 := by
      rw [fullGradient_eq_sum_classGradient y grad hnc]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun c _ ↦ by
        have hmul : ∑ i : Fin p, q.ofLp i * ((classCount y c : ℝ) / (n : ℝ) *
            classGradient y grad c i) =
            ((classCount y c : ℝ) / (n : ℝ)) * (q.ofLp ⬝ᵥ classGradient y grad c) := by
          change _ = ((classCount y c : ℝ) / (n : ℝ)) *
            ∑ i : Fin p, q.ofLp i * classGradient y grad c i
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmul, hq_orth_gc c, mul_zero]
    have hq_cov : q.ofLp ⬝ᵥ (gradCovariance grad *ᵥ q.ofLp) ≤
        Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2 := by
      rw [gradCovariance_eq_top_add_bulk y grad hnc, Matrix.add_mulVec, dotProduct_add]
      have htop0 : q.ofLp ⬝ᵥ (gradCovarianceTop y grad *ᵥ q.ofLp) = 0 := by
        rw [gradCovarianceTop_def]
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
          dotProduct_smul, dotProduct_vecOuter_self_mulVec, smul_eq_mul]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hsub0 :
            ∑ i : Fin p, q.ofLp i * (classGradient y grad c - fullGradient grad) i = 0 := by
          simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          have hc0 := hq_orth_gc c
          have hg0 := hq_orth_g
          change ∑ i : Fin p, q.ofLp i * classGradient y grad c i = 0 at hc0
          change ∑ i : Fin p, q.ofLp i * fullGradient grad i = 0 at hg0
          linarith
        rw [hsub0, sq, mul_zero, mul_zero]
      rw [htop0, zero_add]
      have hinner : q.ofLp ⬝ᵥ (gradCovarianceBulk y grad *ᵥ q.ofLp) =
          ⟪q, (gradCovarianceBulk y grad).toEuclideanLin q⟫_ℝ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner]
      calc
        ⟪q, (gradCovarianceBulk y grad).toEuclideanLin q⟫_ℝ
            ≤ ‖q‖ * ‖(gradCovarianceBulk y grad).toEuclideanLin q‖ := real_inner_le_norm _ _
        _ ≤ ‖q‖ * (Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ q) (norm_nonneg q)
        _ = Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2 := by ring
    have hGt_q_sq : ‖Gtilde.toEuclideanLin q‖ ^ 2 ≤
        (1 / 4 : ℝ) * Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2 := by
      have hnorm_eq : ‖Gtilde.toEuclideanLin q‖ ^ 2 =
          ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) * (q.ofLp ⬝ᵥ gc' c) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hw_nonneg : 0 ≤ (classCount y c : ℝ) / (n : ℝ) := by positivity
        change ‖(Gtilde *ᵥ q.ofLp) c‖ ^ 2 = _
        simp only [Gtilde, Matrix.mulVec, Matrix.of_apply, dotProduct, Real.norm_eq_abs, sq_abs]
        have hfac : ∑ k : Fin p, Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * gc' c k * q.ofLp k =
            Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * ∑ k : Fin p, q.ofLp k * gc' c k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfac, mul_pow, Real.sq_sqrt hw_nonneg]
      rw [hnorm_eq]
      have hterm : ∀ c : Fin C,
          ((classCount y c : ℝ) / (n : ℝ)) * (q.ofLp ⬝ᵥ gc' c) ^ 2 ≤
            (1 / 4 : ℝ) * (((classCount y c : ℝ) / (n : ℝ)) *
              (q.ofLp ⬝ᵥ (classGradCovariance y grad c *ᵥ q.ofLp))) := by
        intro c
        let pBar : ℝ := ((classCount y c : ℝ)⁻¹) * ∑ i ∈ classIndices y c, prob i c
        have hshift : q.ofLp ⬝ᵥ gc' c =
            q.ofLp ⬝ᵥ (gc' c - pBar • classGradient y grad c) := by
          simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib]
          have h0 : ∑ k : Fin p, q.ofLp k * (pBar * classGradient y grad c k) = 0 := by
            have hmul : ∑ k : Fin p, q.ofLp k * (pBar * classGradient y grad c k) =
                pBar * (q.ofLp ⬝ᵥ classGradient y grad c) := by
              change _ = pBar * ∑ k : Fin p, q.ofLp k * classGradient y grad c k
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hmul, hq_orth_gc c, mul_zero]
          linarith
        rw [hshift]
        have hlem := lem_q_inner_diff y grad prob (hnc c) (hp0 c) (hp1 c) q.ofLp
        have hw_nonneg : 0 ≤ (classCount y c : ℝ) / (n : ℝ) := by positivity
        nlinarith
      calc
        ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) * (q.ofLp ⬝ᵥ gc' c) ^ 2
            ≤ ∑ c : Fin C, (1 / 4 : ℝ) * (((classCount y c : ℝ) / (n : ℝ)) *
                (q.ofLp ⬝ᵥ (classGradCovariance y grad c *ᵥ q.ofLp))) :=
              Finset.sum_le_sum fun c _ ↦ hterm c
        _ = (1 / 4 : ℝ) * (q.ofLp ⬝ᵥ (gradCovariance grad *ᵥ q.ofLp)) := by
            rw [← Finset.mul_sum, gradCovariance_eq_sum_classGradCovariance y grad hnc,
              Matrix.sum_mulVec, dotProduct_sum]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ ≤ (1 / 4 : ℝ) * (Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hq_cov (by norm_num)
        _ = (1 / 4 : ℝ) * Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2 := by ring
    have hq_bound : ‖q‖ ^ 2 ≤
        Matrix.spectralNorm (gradCovarianceBulk y grad) /
          (4 * (Gtilde.singularValue (C - 1)) ^ 2) := by
      by_cases hq0 : q = 0
      · simp only [hq0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact div_nonneg (Matrix.spectralNorm_nonneg _) (by positivity)
      · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
        have hq4 : ‖q‖ ^ 4 ≤ ‖Gtilde.toEuclideanLin q‖ ^ 2 * ‖α‖ ^ 2 := by
          have hq_sq : ‖q‖ ^ 2 = ⟪Gtilde.toEuclideanLin q, α⟫_ℝ := by
            have hQq : Q.toEuclideanLin q = q := by
              ext i
              change (Q *ᵥ (Q *ᵥ u'.ofLp)) i = (Q *ᵥ u'.ofLp) i
              rw [Matrix.mulVec_mulVec, hQ2]
            calc
              ‖q‖ ^ 2 = ⟪q, q⟫_ℝ := (real_inner_self_eq_norm_sq q).symm
              _ = ⟪q, Q.toEuclideanLin u'⟫_ℝ := rfl
              _ = ⟪Q.toEuclideanLin q, u'⟫_ℝ := by
                have hinner_Q : ∀ a b : EuclideanSpace ℝ (Fin p),
                    ⟪a, Q.toEuclideanLin b⟫_ℝ = ⟪Q.toEuclideanLin a, b⟫_ℝ := by
                  intro a b
                  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
                  change ∑ i, (Q *ᵥ b.ofLp) i * a.ofLp i = ∑ i, b.ofLp i * (Q *ᵥ a.ofLp) i
                  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  have hQij : Q i j = Q j i := (congrFun (congrFun hQT i) j).symm
                  rw [hQij]; ring
                exact hinner_Q q u'
              _ = ⟪q, Gtildeᵀ.toEuclideanLin α⟫_ℝ := by rw [hQq, hα_eq]
              _ = ⟪Gtilde.toEuclideanLin q, α⟫_ℝ := by
                simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
                change ∑ i, (Gtildeᵀ *ᵥ α.ofLp) i * q.ofLp i =
                  ∑ c, α.ofLp c * (Gtilde *ᵥ q.ofLp) c
                simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct,
                  Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          have hcs_q : ‖q‖ ^ 2 ≤ ‖Gtilde.toEuclideanLin q‖ * ‖α‖ := by
            rw [hq_sq]; exact real_inner_le_norm _ _
          calc
            ‖q‖ ^ 4 = (‖q‖ ^ 2) ^ 2 := by ring
            _ ≤ (‖Gtilde.toEuclideanLin q‖ * ‖α‖) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs_q 2
            _ = ‖Gtilde.toEuclideanLin q‖ ^ 2 * ‖α‖ ^ 2 := mul_pow _ _ 2
        have hstep : Gtilde.singularValue (C - 1) ^ 2 * ‖q‖ ^ 4 ≤
            (1 / 4 : ℝ) * Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2 := by
          calc
            Gtilde.singularValue (C - 1) ^ 2 * ‖q‖ ^ 4
                ≤ Gtilde.singularValue (C - 1) ^ 2 * (‖Gtilde.toEuclideanLin q‖ ^ 2 * ‖α‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hq4 (sq_nonneg _)
            _ = (Gtilde.singularValue (C - 1) ^ 2 * ‖α‖ ^ 2) * ‖Gtilde.toEuclideanLin q‖ ^ 2 := by
                  ring
            _ ≤ 1 * ‖Gtilde.toEuclideanLin q‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right hα_bound (sq_nonneg _)
            _ ≤ (1 / 4 : ℝ) * Matrix.spectralNorm (gradCovarianceBulk y grad) * ‖q‖ ^ 2 := by
                  linarith
        have hq2_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos hq_pos
        have hstep2 : Gtilde.singularValue (C - 1) ^ 2 * ‖q‖ ^ 2 ≤
            (1 / 4 : ℝ) * Matrix.spectralNorm (gradCovarianceBulk y grad) := by
          nlinarith
        rw [le_div_iff₀ (by positivity)]
        linarith
    linarith
  -- Apply hw_bound to the (C - 1)-th right singular vector of Uᵀ * U'
  let kLast : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin C))) :=
    ⟨C - 1, by simp [finrank_euclideanSpace]; omega⟩
  let wLast : EuclideanSpace ℝ (Fin C) := (Uᵀ * U').toEuclideanLin.rightSingularBasis kLast
  have hwLast_norm : ‖wLast‖ = 1 :=
    (Uᵀ * U').toEuclideanLin.rightSingularBasis.orthonormal.1 kLast
  have hwLast_sv : ‖(Uᵀ * U').toEuclideanLin wLast‖ = (Uᵀ * U').singularValue (C - 1) := by
    have h1 := (Uᵀ * U').toEuclideanLin.norm_apply_rightSingularBasis kLast
    simpa [wLast, kLast, Matrix.singularValue_def] using h1
  have hfinal := hw_bound wLast hwLast_norm
  rwa [hwLast_sv] at hfinal

/-- **Theorem 4 (`thm:g_subspace_diff`, minimum-class-weight bound on unweighted `G'`)**:
Let `G' : Matrix (Fin C) (Fin p) ℝ` have `c`-th row `g'_c` (`1 ≤ C`), and let
`w_min = Finset.univ.inf' _ (fun c ↦ (classCount y c : ℝ) / (n : ℝ))` be the minimum class
proportion. Then `σ_min(Uᵀ U')^2 ≥ 1 - spectralNorm(Σ_bulk) / (4 w_min σ_C(G')^2)`. -/
theorem thm_g_subspace_diff_minWeight (hC : 1 ≤ C) (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (prob : Fin n → Fin C → ℝ)
    (hnc : ∀ c : Fin C, 0 < classCount y c)
    (hp0 : ∀ c : Fin C, ∀ i ∈ classIndices y c, 0 ≤ prob i c)
    (hp1 : ∀ c : Fin C, ∀ i ∈ classIndices y c, prob i c ≤ 1)
    {U U' : Matrix (Fin p) (Fin C) ℝ}
    (hU : U.IsOrthonormalCols) (hU' : U'.IsOrthonormalCols)
    (hspanU : LinearMap.range U.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin C ↦
        (WithLp.toLp 2 (classGradient y grad c) : EuclideanSpace ℝ (Fin p))))
    (hspanU' : LinearMap.range U'.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin C ↦
        (WithLp.toLp 2 (((classCount y c : ℝ)⁻¹) •
          ∑ i ∈ classIndices y c, prob i c • grad i) : EuclideanSpace ℝ (Fin p)))) :
    let huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
    let wMin : ℝ := Finset.univ.inf' huniv fun c ↦ (classCount y c : ℝ) / (n : ℝ)
    let gc' : Fin C → Fin p → ℝ := fun c ↦
      ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, prob i c • grad i
    let G' : Matrix (Fin C) (Fin p) ℝ := Matrix.of fun c k ↦ gc' c k
    1 - Matrix.spectralNorm (gradCovarianceBulk y grad) /
        (4 * wMin * (G'.singularValue (C - 1)) ^ 2) ≤
      ((Uᵀ * U').singularValue (C - 1)) ^ 2 := by
  classical
  intro huniv wMin gc' G'
  let Gtilde : Matrix (Fin C) (Fin p) ℝ :=
    Matrix.of fun c k ↦ Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * gc' c k
  have hwMin_pos : 0 < wMin := by
    rw [Finset.lt_inf'_iff]
    intro c _
    exact div_pos (Nat.cast_pos.mpr (hnc c)) (Nat.cast_pos.mpr hn)
  have hsv_rel : wMin * (G'.singularValue (C - 1)) ^ 2 ≤
      (Gtilde.singularValue (C - 1)) ^ 2 := by
    have hlow : Real.sqrt wMin * G'.singularValue (C - 1) ≤ Gtilde.singularValue (C - 1) := by
      let kLast : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin C))) :=
        ⟨C - 1, by simp [finrank_euclideanSpace]; omega⟩
      let v : EuclideanSpace ℝ (Fin C) := Gtildeᵀ.toEuclideanLin.rightSingularBasis kLast
      have hv_norm : ‖v‖ = 1 :=
        Gtildeᵀ.toEuclideanLin.rightSingularBasis.orthonormal.1 kLast
      have hv_sv : ‖Gtildeᵀ.toEuclideanLin v‖ = Gtilde.singularValue (C - 1) := by
        have h1 := Gtildeᵀ.toEuclideanLin.norm_apply_rightSingularBasis kLast
        rw [h1]
        change Gtildeᵀ.singularValue (C - 1) = Gtilde.singularValue (C - 1)
        exact Matrix.singularValue_transpose Gtilde (C - 1)
      let vWeighted : EuclideanSpace ℝ (Fin C) :=
        WithLp.toLp 2 fun c ↦ Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * v.ofLp c
      have hG'_apply : G'ᵀ.toEuclideanLin vWeighted = Gtildeᵀ.toEuclideanLin v := by
        ext k
        change (G'ᵀ *ᵥ vWeighted.ofLp) k = (Gtildeᵀ *ᵥ v.ofLp) k
        simp only [G', Gtilde, vWeighted, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
          dotProduct]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      have hvW_norm : Real.sqrt wMin ≤ ‖vWeighted‖ := by
        have hsq : wMin ≤ ‖vWeighted‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hw_le : ∀ c : Fin C, wMin ≤ (classCount y c : ℝ) / (n : ℝ) :=
            fun c ↦ Finset.inf'_le _ (Finset.mem_univ c)
          have hv_sq : ∑ c : Fin C, v.ofLp c ^ 2 = 1 := by
            have h1 := EuclideanSpace.norm_sq_eq v
            rw [hv_norm, one_pow] at h1
            simpa [Real.norm_eq_abs, sq_abs] using h1.symm
          calc
            wMin = wMin * ∑ c : Fin C, v.ofLp c ^ 2 := by rw [hv_sq, mul_one]
            _ = ∑ c : Fin C, wMin * v.ofLp c ^ 2 := Finset.mul_sum _ _ _
            _ ≤ ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) * v.ofLp c ^ 2 :=
              Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hw_le c) (sq_nonneg _)
            _ = ∑ c : Fin C, ‖Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * v.ofLp c‖ ^ 2 := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
          (by rw [Real.sq_sqrt hwMin_pos.le]; exact hsq)
      have hG'_low : G'.singularValue (C - 1) * ‖vWeighted‖ ≤ ‖G'ᵀ.toEuclideanLin vWeighted‖ := by
        simpa [Matrix.singularValue_transpose] using
          Matrix.singularValue_min_mul_norm_le_norm_apply hC G'ᵀ vWeighted
      calc
        Real.sqrt wMin * G'.singularValue (C - 1)
            = G'.singularValue (C - 1) * Real.sqrt wMin := mul_comm _ _
        _ ≤ G'.singularValue (C - 1) * ‖vWeighted‖ :=
          mul_le_mul_of_nonneg_left hvW_norm (Matrix.singularValue_nonneg _ _)
        _ ≤ ‖G'ᵀ.toEuclideanLin vWeighted‖ := hG'_low
        _ = Gtilde.singularValue (C - 1) := by rw [hG'_apply, hv_sv]
    calc
      wMin * (G'.singularValue (C - 1)) ^ 2
          = (Real.sqrt wMin * G'.singularValue (C - 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hwMin_pos.le]
      _ ≤ (Gtilde.singularValue (C - 1)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Matrix.singularValue_nonneg _ _))
              hlow 2
  have hmain := thm_g_subspace_diff hC hn y grad prob hnc hp0 hp1 hU hU' hspanU hspanU'
  by_cases hG'0 : G'.singularValue (C - 1) = 0
  · simp only [hG'0, sq, mul_zero, div_zero, sub_zero]
    have hnonneg : 0 ≤ Matrix.spectralNorm (gradCovarianceBulk y grad) /
        (4 * (Gtilde.singularValue (C - 1)) ^ 2) :=
      div_nonneg (Matrix.spectralNorm_nonneg _) (by positivity)
    have hmain' : 1 - Matrix.spectralNorm (gradCovarianceBulk y grad) /
        (4 * (Gtilde.singularValue (C - 1)) ^ 2) ≤
        ((Uᵀ * U').singularValue (C - 1)) ^ 2 := hmain
    have hGt0 : Gtilde.singularValue (C - 1) = 0 := by
      -- Since G' has rank < C, its weighted row-rescaling Gtilde also has rank < C
      have hrankG' : G'.rank ≤ C - 1 := (Matrix.singularValue_eq_zero_iff G' (C - 1)).mp hG'0
      have hG'_range :
          LinearMap.range G'ᵀ.toEuclideanLin = LinearMap.range Gtildeᵀ.toEuclideanLin := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨α, rfl⟩
          refine ⟨WithLp.toLp 2 fun c ↦
            (Real.sqrt ((classCount y c : ℝ) / (n : ℝ)))⁻¹ * α.ofLp c, ?_⟩
          ext k
          have hw_pos : ∀ c : Fin C, 0 < Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) :=
            fun c ↦ Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hnc c)) (Nat.cast_pos.mpr hn))
          change (Gtildeᵀ *ᵥ
            (WithLp.toLp 2 fun c ↦
              (Real.sqrt ((classCount y c : ℝ) / (n : ℝ)))⁻¹ * α.ofLp c).ofLp) k =
            (G'ᵀ *ᵥ α.ofLp) k
          simp only [G', Gtilde, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hwc : Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) ≠ 0 := (hw_pos c).ne'
          calc
            Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * gc' c k *
                ((Real.sqrt ((classCount y c : ℝ) / (n : ℝ)))⁻¹ * α.ofLp c)
                = (Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) *
                    (Real.sqrt ((classCount y c : ℝ) / (n : ℝ)))⁻¹) *
                  (gc' c k * α.ofLp c) := by ring
            _ = gc' c k * α.ofLp c := by rw [mul_inv_cancel₀ hwc, one_mul]
        · rintro _ ⟨α, rfl⟩
          refine ⟨WithLp.toLp 2 fun c ↦
            Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * α.ofLp c, ?_⟩
          ext k
          change (G'ᵀ *ᵥ
            (WithLp.toLp 2 fun c ↦
              Real.sqrt ((classCount y c : ℝ) / (n : ℝ)) * α.ofLp c).ofLp) k =
            (Gtildeᵀ *ᵥ α.ofLp) k
          simp only [G', Gtilde, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [Matrix.singularValue_eq_zero_iff]
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_range_toEuclideanLin, ← hG'_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose]
      exact hrankG'
    simp only [hGt0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      sub_zero] at hmain'
    simpa only [← sq] using hmain'
  · have hG'_pos : 0 < G'.singularValue (C - 1) :=
      lt_of_le_of_ne (Matrix.singularValue_nonneg _ _) (Ne.symm hG'0)
    have hden_pos : 0 < 4 * wMin * (G'.singularValue (C - 1)) ^ 2 := by positivity
    have hdiv_le : Matrix.spectralNorm (gradCovarianceBulk y grad) /
        (4 * (Gtilde.singularValue (C - 1)) ^ 2) ≤
        Matrix.spectralNorm (gradCovarianceBulk y grad) /
          (4 * wMin * (G'.singularValue (C - 1)) ^ 2) :=
      div_le_div_of_nonneg_left (Matrix.spectralNorm_nonneg _) hden_pos (by linarith)
    linarith

end LemmaTwoAndTheoremFour

end Papers.arxiv_2609_31983
