module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.LooVariance

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Second-Moment Reduction and Centered Variance of the LOO Estimator

This module establishes the finite-sample alignment-based second-moment bound for the leave-one-out
estimator (`\label{lem:loo-second-moment}`), its uniform `μ`-independent upper bound, and the
centered `L²` estimation variance bound `integral_norm_sq_looScoreEstimator_sub_le` decaying as
`O(B^(-1/4))` for `arXiv:2605.27316v1`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».lem_loo_second_moment`: alignment-based finite-sample second-moment
  bound in terms of `(1 - R²)` and `(Var(U), Var(V), b⋆, μ_V)` (`\label{lem:loo-second-moment}`).
- `Papers.«arxiv-2605.27316».lem_loo_second_moment_unif`: `μ`-independent second-moment bound with
  `looErrorBound`.
- `Papers.«arxiv-2605.27316».integral_norm_sq_looScoreEstimator_sub_le`: centered `L²` error
  bound `E[‖est - ∇G‖²] ≤ (2 B⁻¹ + 2 looErrorBound) g_*² I S₂(Σ)`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{lem:loo-second-moment}`) and Appendix B.6
  (`\label{app:loo-second-moment}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section LooSecondMoment

private lemma loo_coord_sq_eval {d s : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ gMax) (k : Fin (s + 1)) :
    let ν := prodKernelMeasure d p μ σ
    let νr := Measure.pi fun _ : Fin s ↦ ν
    let G : EuclideanSpace ℝ (Fin d) × (Fin s → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q ↦ (ψ q.1 - looBaselineRest d s S f p g θ σ μ lam q.2) ^ 2 * ‖scoreVec d p μ σ q.1‖ ^ 2
    Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
      ‖(ψ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) • scoreVec d p μ σ (X k)‖ ^ 2)
        (batchMeasure d (s + 1) p μ σ) ∧
      ∫ X : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
        ‖(ψ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) • scoreVec d p μ σ (X k)‖ ^ 2
          ∂(batchMeasure d (s + 1) p μ σ) =
        ∫ y, ∫ x, G (x, y) ∂ν ∂νr := by
  intro ν νr G
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hsc := measurable_scoreVec hreg μ σ
  have hbr_meas := measurable_looBaselineRest (s := s) hS hf hreg hg_mono σ μ lam
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ EuclideanSpace ℝ (Fin d)) k
  have hmp : MeasurePreserving e (batchMeasure d (s + 1) p μ σ) (ν.prod νr) := by
    rw [batchMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ ν) k
  have hmp_symm := hmp.symm
  have hG_meas : Measurable G :=
    (((hψ_meas.comp measurable_fst).sub (hbr_meas.comp measurable_snd)).pow_const 2).mul
      ((hsc.comp measurable_fst).norm.pow_const 2)
  have hG_int : Integrable G (ν.prod νr) := by
    refine ((h2.const_mul (gMax ^ 2)).comp_fst νr).mono' hG_meas.aestronglyMeasurable
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    have hx := hψ_bd x
    have hyb := looBaselineRest_nonneg_le (d := d) (s := s) (S := S) (f := f) (p := p)
      (g := g) (θ := θ) (σ := σ) (μ := μ) hlam hgMax hg_bound y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _)
  have hcomp_eq : (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
      ‖(ψ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
        scoreVec d p μ σ (X k)‖ ^ 2) ∘ e.symm = G := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, looBaseline_insertNth, G, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hcomp_symm_eq : G ∘ e = fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
      ‖(ψ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
        scoreVec d p μ σ (X k)‖ ^ 2 := by
    rw [← hcomp_eq, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  have hX_int : Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
      ‖(ψ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
        scoreVec d p μ σ (X k)‖ ^ 2) (batchMeasure d (s + 1) p μ σ) := by
    rw [← hcomp_symm_eq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  refine ⟨hX_int, ?_⟩
  rw [← hmp_symm.integral_comp', show (fun q ↦
      ‖(ψ (e.symm q k) - looBaseline d (s + 1) S f p g θ σ μ lam (e.symm q) k) •
        scoreVec d p μ σ (e.symm q k)‖ ^ 2) = G from hcomp_eq,
    integral_prod_symm _ hG_int]

private lemma loo_avg_sq_bound_of_coord {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (ν : Measure Ω) {s : ℕ} (Y : Fin (s + 1) → Ω → E)
    (hY_meas : ∀ k, Measurable (Y k)) (B : ℝ)
    (hY : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ 2) ν ∧ ∫ ω, ‖Y k ω‖ ^ 2 ∂ν ≤ B) :
    let avg : Ω → E := fun ω ↦ ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin (s + 1), Y k ω
    Integrable (fun ω ↦ ‖avg ω‖ ^ 2) ν ∧ ∫ ω, ‖avg ω‖ ^ 2 ∂ν ≤ B := by
  intro avg
  have hpt : ∀ ω, ‖avg ω‖ ^ 2 ≤ ((s + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (s + 1), ‖Y k ω‖ ^ 2 :=
    fun ω ↦ by
      dsimp [avg]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
      have hsq := norm_sum_fin_sq_le_mul_sum_norm_sq fun k : Fin (s + 1) ↦ Y k ω
      have hpos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos s)
      calc ((s + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖∑ k : Fin (s + 1), Y k ω‖ ^ 2
          ≤ ((s + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (((s + 1 : ℕ) : ℝ) * ∑ k : Fin (s + 1), ‖Y k ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = ((s + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (s + 1), ‖Y k ω‖ ^ 2 := by field_simp [hpos.ne']
  have hmeas : Measurable (fun ω ↦ ‖avg ω‖ ^ 2) :=
    ((continuous_const_smul _).measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ hY_meas k)).norm.pow_const 2
  have hsum_int : Integrable (fun ω ↦ ((s + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (s + 1), ‖Y k ω‖ ^ 2) ν :=
    (integrable_finsetSum Finset.univ fun k _ ↦ (hY k).1).const_mul _
  have havg_int : Integrable (fun ω ↦ ‖avg ω‖ ^ 2) ν :=
    hsum_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨havg_int, ?_⟩
  calc ∫ ω, ‖avg ω‖ ^ 2 ∂ν
      ≤ ∫ ω, ((s + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (s + 1), ‖Y k ω‖ ^ 2 ∂ν :=
        integral_mono havg_int hsum_int hpt
    _ = ((s + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (s + 1), ∫ ω, ‖Y k ω‖ ^ 2 ∂ν := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ (hY k).1]
    _ ≤ ((s + 1 : ℕ) : ℝ)⁻¹ * ∑ _k : Fin (s + 1), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hY k).2)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)), one_mul]

private lemma loo_sample_avg_zero_mean_sq_le {d s : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hZ_int : Integrable Z ν) (hZ_mean : ∫ x, Z x ∂ν = 0)
    (hZ2_int : Integrable (fun x ↦ ‖Z x‖ ^ 2) ν) {B_Z : ℝ}
    (hZ2_le : ∫ x, ‖Z x‖ ^ 2 ∂ν ≤ B_Z) :
    let T1 : (Fin (s + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun X ↦ ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin (s + 1), Z (X k)
    let μB := Measure.pi fun _ : Fin (s + 1) ↦ ν
    Integrable (fun X ↦ ‖T1 X‖ ^ 2) μB ∧
      ∫ X, ‖T1 X‖ ^ 2 ∂μB ≤ ((s + 1 : ℕ) : ℝ)⁻¹ * B_Z := by
  intro T1 μB
  have hdiag : ∀ k : Fin (s + 1),
      Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ ‖Z (X k)‖ ^ 2) μB ∧
      ∫ X : Fin (s + 1) → EuclideanSpace ℝ (Fin d), ‖Z (X k)‖ ^ 2 ∂μB = ∫ x, ‖Z x‖ ^ 2 ∂ν :=
    fun k ↦ ⟨integrable_comp_eval (μ := fun _ : Fin (s + 1) ↦ ν) (i := k) hZ2_int,
      integral_comp_eval (μ := fun _ : Fin (s + 1) ↦ ν) (i := k) hZ2_int.aestronglyMeasurable⟩
  have hoff : ∀ k j : Fin (s + 1), k ≠ j →
      Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ ⟪Z (X k), Z (X j)⟫) μB ∧
      ∫ X : Fin (s + 1) → EuclideanSpace ℝ (Fin d), ⟪Z (X k), Z (X j)⟫ ∂μB = 0 := by
    intro k j hkj
    have hcoord_int : ∀ i : Fin d, Integrable (fun x ↦ Z x i) ν := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hZ_int
    have hterm_c : ∀ i : Fin d,
        Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ Z (X k) i * Z (X j) i) μB ∧
        ∫ X : Fin (s + 1) → EuclideanSpace ℝ (Fin d), Z (X k) i * Z (X j) i ∂μB = 0 := fun i ↦ by
      let α : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
        Function.update (Function.update (fun _ _ ↦ (1 : ℝ)) k (fun x ↦ Z x i)) j (fun x ↦ Z x i)
      have hα_j : α j = fun x ↦ Z x i := Function.update_self ..
      have hα_k : α k = fun x ↦ Z x i := by
        dsimp only [α]; rw [Function.update_of_ne hkj, Function.update_self]
      have hα_other : ∀ l : Fin (s + 1), l ≠ k → l ≠ j → α l = fun _ ↦ (1 : ℝ) :=
        fun l hlk hlj ↦ by simp [α, hlk, hlj]
      have heq_p : (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ Z (X k) i * Z (X j) i) =
          fun X ↦ ∏ l : Fin (s + 1), α l (X l) := by
        ext X
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase (Finset.univ.erase k) _
            (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩), hα_k, hα_j]
        have h1 : ∏ l ∈ (Finset.univ.erase k).erase j, α l (X l) = 1 :=
          Finset.prod_eq_one fun l hl ↦ by
            rw [hα_other l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
              (Finset.ne_of_mem_erase hl)]
        dsimp only; rw [h1, mul_one]
      have hα_int : ∀ l : Fin (s + 1), Integrable (α l) ν := fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; rw [hα_j]; exact hcoord_int i
        · by_cases hlk : l = k
          · subst hlk; rw [hα_k]; exact hcoord_int i
          · rw [hα_other l hlk hlj]; exact integrable_const 1
      have hci0 : ∫ x, Z x i ∂ν = 0 := by
        change ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i) (Z x) ∂ν = 0
        rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hZ_int, hZ_mean, map_zero]
      rw [heq_p]
      refine ⟨Integrable.fintype_prod hα_int, ?_⟩
      rw [integral_fintype_prod_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hα_k, hci0, zero_mul]
    have hid : (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ ⟪Z (X k), Z (X j)⟫) =
        fun X ↦ ∑ i : Fin d, Z (X k) i * Z (X j) i := funext fun X ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hid]
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hterm_c i).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hterm_c i).1]
    exact Finset.sum_eq_zero fun i _ ↦ (hterm_c i).2
  have hnorm : (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ ‖T1 X‖ ^ 2) =
      fun X ↦ ((s + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ k : Fin (s + 1), ‖Z (X k)‖ ^ 2 +
        ∑ k : Fin (s + 1), ∑ j ∈ Finset.univ.erase k, ⟪Z (X k), Z (X j)⟫) := by
    funext X
    dsimp [T1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsplit : ∑ k : Fin (s + 1), ∑ j : Fin (s + 1), ⟪Z (X k), Z (X j)⟫ =
        ∑ k : Fin (s + 1), (⟪Z (X k), Z (X k)⟫ +
          ∑ j ∈ Finset.univ.erase k, ⟪Z (X k), Z (X j)⟫) :=
      Finset.sum_congr rfl fun k _ ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [hsplit, Finset.sum_add_distrib]
    simp_rw [real_inner_self_eq_norm_sq]
  have hint : Integrable (fun X ↦ ‖T1 X‖ ^ 2) μB := by
    rw [hnorm]
    exact ((integrable_finsetSum _ fun k _ ↦ (hdiag k).1).add
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦
        (hoff k j (Finset.ne_of_mem_erase hj).symm).1)).const_mul _
  refine ⟨hint, ?_⟩
  rw [hnorm, integral_const_mul,
    integral_add (integrable_finsetSum _ fun k _ ↦ (hdiag k).1)
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦
        (hoff k j (Finset.ne_of_mem_erase hj).symm).1),
    integral_finsetSum _ fun k _ ↦ (hdiag k).1,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦
      (hoff k j (Finset.ne_of_mem_erase hj).symm).1]
  have h1 : ∑ k : Fin (s + 1), ∫ X, ‖Z (X k)‖ ^ 2 ∂μB = ((s + 1 : ℕ) : ℝ) * ∫ x, ‖Z x‖ ^ 2 ∂ν := by
    simp_rw [(hdiag _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2' : ∑ k : Fin (s + 1), ∫ X, ∑ j ∈ Finset.univ.erase k, ⟪Z (X k), Z (X j)⟫ ∂μB = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ (hoff k j (Finset.ne_of_mem_erase hj).symm).1]
    exact Finset.sum_eq_zero fun j hj ↦ (hoff k j (Finset.ne_of_mem_erase hj).symm).2
  rw [h1, h2', add_zero]
  have hBne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  rw [show ((s + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (((s + 1 : ℕ) : ℝ) * ∫ x, ‖Z x‖ ^ 2 ∂ν) =
      ((s + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ‖Z x‖ ^ 2 ∂ν by field_simp [hBne]]
  exact mul_le_mul_of_nonneg_left hZ2_le (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Finite-sample alignment-based second-moment bound (`\label{lem:loo-second-moment}`), giving both
the variance-explicit bound in `(Var(U), Var(V), b⋆, μ_V)` and the uniform `looErrorBound`. -/
theorem lem_loo_second_moment {d B : ℕ} (hd : 1 ≤ d) (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    let ν := prodKernelMeasure d p μ σ
    let U := fun x ↦ truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2
    let V := fun x ↦ ‖scoreVec d p μ σ x‖ ^ 2
    let μU := ∫ x, U x ∂ν
    let μV := ∫ x, V x ∂ν
    let bStar := μU / μV
    Integrable (fun X ↦ ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2)
        (batchMeasure d B p μ σ) ∧
      ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤
        ((1 - R2Alignment d S f p g θ σ μ) * (g θ (f xStar)) ^ 2 +
          (2 * (bStar * lam / (μV + lam)) ^ 2 +
            4 / (lam ^ 2 * ((B - 1 : ℕ) : ℝ)) *
              ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)))) *
          I * scaleSumSq d σ := by
  intro ν U V μU μV bStar
  obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  rw [Nat.succ_eq_add_one] at hs_eq
  subst hs_eq
  have hs : 1 ≤ s := by omega
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  set gMax := g θ (f xStar)
  have hg_mono' := ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have htr := measurable_truncObj hS hf hg_mono'
  have hsc := measurable_scoreVec hreg μ σ
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  obtain ⟨hU_int, _, _, _⟩ := integrable_looV_and_looU hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ
  have hR2 := one_sub_R2Alignment_mul hd hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ
  have herr := looBaselineRest_err_integral hd hs hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ hlam
  have hμV_pos := integral_norm_sq_scoreVec_pos hd hreg μ hσ
  obtain ⟨hb0, hbM⟩ :=
    looOptBaseline_bounds hd hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ
  have hcross_zero : ∫ x, (truncObj S f g θ x - bStar) * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν = 0 := by
    have heq : (fun x ↦ (truncObj S f g θ x - bStar) * ‖scoreVec d p μ σ x‖ ^ 2) =
        fun x ↦ U x - bStar * V x := funext fun x ↦ by dsimp [U, V]; ring
    have hsub := integral_sub (μ := ν) (f := U) (g := fun x ↦ bStar * V x) hU_int
      (h2.const_mul bStar)
    rw [heq, hsub, integral_const_mul]
    change μU - bStar * μV = 0
    have hμV_ne : μV ≠ 0 := hμV_pos.ne'
    dsimp [bStar]
    field_simp [hμV_ne]
    ring
  set νr := Measure.pi fun _ : Fin s ↦ ν
  have hterm : ∀ k : Fin (s + 1),
      Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
        ‖(truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)‖ ^ 2) (batchMeasure d (s + 1) p μ σ) ∧
      ∫ X : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
        ‖(truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ) ≤
        ((1 - R2Alignment d S f p g θ σ μ) * gMax ^ 2 +
          (2 * (bStar * lam / (μV + lam)) ^ 2 +
            4 / (lam ^ 2 * (s : ℝ)) *
              ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)))) *
          I * scaleSumSq d σ := fun k ↦ by
    have hcoord := loo_coord_sq_eval (s := s) hS hf hreg hg_mono' hb.1 hb.2 hσ μ hlam
      (truncObj S f g θ) htr (fun x ↦ ⟨truncObj_nonneg (fun z hz ↦ (hb.2 z hz).1) x,
        truncObj_le hb.1 (fun z hz ↦ (hb.2 z hz).2) x⟩) k
    refine ⟨hcoord.1, ?_⟩
    rw [hcoord.2]
    change ∫ y : Fin s → EuclideanSpace ℝ (Fin d),
        ∫ x : EuclideanSpace ℝ (Fin d),
          (truncObj S f g θ x - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 *
            ‖scoreVec d p μ σ x‖ ^ 2 ∂ν ∂νr ≤
      ((1 - R2Alignment d S f p g θ σ μ) * gMax ^ 2 +
        (2 * (bStar * lam / (μV + lam)) ^ 2 +
          4 / (lam ^ 2 * (s : ℝ)) *
            ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)))) *
        I * scaleSumSq d σ
    have hbr_meas := measurable_looBaselineRest (s := s) hS hf hreg hg_mono' σ μ lam
    have hinner : ∀ y : Fin s → EuclideanSpace ℝ (Fin d),
        ∫ x, (truncObj S f g θ x - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 *
            ‖scoreVec d p μ σ x‖ ^ 2 ∂ν =
          (∫ x, (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν) +
            (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 * μV := fun y ↦ by
      set c := bStar - looBaselineRest d s S f p g θ σ μ lam y
      have h1 : Integrable (fun x ↦ (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2)
          ν := by
        refine (h2.const_mul (gMax ^ 2)).mono'
          (((htr.sub measurable_const).pow_const 2).mul
            (hsc.norm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        have hx0 := truncObj_nonneg (fun z hz ↦ (hb.2 z hz).1) x
        have hxM := truncObj_le hb.1 (fun z hz ↦ (hb.2 z hz).2) x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _)
      have h2' : Integrable (fun x ↦ c ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2) ν := h2.const_mul _
      have h3 : Integrable (fun x ↦ 2 * c * ((truncObj S f g θ x - bStar) *
          ‖scoreVec d p μ σ x‖ ^ 2)) ν :=
        ((hU_int.sub (h2.const_mul bStar)).congr (ae_of_all _ fun x ↦ by
          dsimp [U, V]; ring)).const_mul _
      have heq_G : (fun x ↦ (truncObj S f g θ x - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 *
            ‖scoreVec d p μ σ x‖ ^ 2) = fun x ↦
          ((truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 +
            c ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2) +
            2 * c * ((truncObj S f g θ x - bStar) * ‖scoreVec d p μ σ x‖ ^ 2) :=
        funext fun x ↦ by dsimp [c]; ring
      have ha1 := integral_add (μ := ν)
        (f := fun x ↦ (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 +
          c ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2)
        (g := fun x ↦ 2 * c * ((truncObj S f g θ x - bStar) * ‖scoreVec d p μ σ x‖ ^ 2))
        (h1.add h2') h3
      have ha2 := integral_add (μ := ν)
        (f := fun x ↦ (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2)
        (g := fun x ↦ c ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2) h1 h2'
      rw [heq_G, ha1, ha2, integral_const_mul, integral_const_mul, hcross_zero, mul_zero, add_zero]
    simp_rw [hinner]
    have hint_A : Integrable (fun _ : Fin s → EuclideanSpace ℝ (Fin d) ↦
        ∫ x, (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν) νr :=
      integrable_const _
    have hint_B : Integrable (fun y : Fin s → EuclideanSpace ℝ (Fin d) ↦
        (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 * μV) νr := herr.1.mul_const _
    have hadd_y := integral_add hint_A hint_B
    rw [hadd_y, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_mul_const]
    have hB_le : (∫ y, (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ∂νr) * μV ≤
        (2 * (bStar * lam / (μV + lam)) ^ 2 +
          4 / (lam ^ 2 * (s : ℝ)) *
            ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν))) *
          (I * scaleSumSq d σ) :=
      mul_le_mul herr.2.1 (integral_norm_sq_scoreVec_le hreg μ hσ) hμV_pos.le
        (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
            (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))))
    linarith [hR2.2]
  have hY_meas : ∀ k : Fin (s + 1), Measurable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
      (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
        scoreVec d p μ σ (X k)) := fun k ↦
    ((htr.comp (measurable_pi_apply k)).sub ((measurable_looBaseline lam hS hf hreg hg_mono' k).comp
      (measurable_const.prodMk measurable_id))).smul (hsc.comp (measurable_pi_apply k))
  have havg := loo_avg_sq_bound_of_coord (batchMeasure d (s + 1) p μ σ)
    (fun k X ↦ (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
      scoreVec d p μ σ (X k)) hY_meas _ hterm
  rw [Nat.add_sub_cancel]
  simpa only [show looScoreEstimator d (s + 1) S f p g θ σ μ lam = fun X ↦
      ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin (s + 1),
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k) from funext fun X ↦ looScoreEstimator_def ..] using havg

/-- Uniform `μ`-independent second-moment bound for `looScoreEstimator` factoring
`(g θ (f xStar))^2`. -/
theorem lem_loo_second_moment_unif {d B : ℕ} (hd : 1 ≤ d) (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤
      ((1 - R2Alignment d S f p g θ σ μ) + looErrorBound d B p I σ lam) *
        (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by
  have hI := fisherInfo_pos_of_fisherRegular hreg
  obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  rw [Nat.succ_eq_add_one] at hs_eq
  subst hs_eq
  have hmain := (lem_loo_second_moment hd hB hS hf hmax hreg hM4 hg_mono hg_nn hθ hσ μ hlam).2
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hg_mono' := ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  have hrem := looVar_bounds_of_sub_mean (s := s) hd hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ lam
  have hS2_nn : 0 ≤ I * scaleSumSq d σ := mul_nonneg hI.le (scaleSumSq_nonneg d σ)
  calc ∫ X, ‖looScoreEstimator d (s + 1) S f p g θ σ μ lam X‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ)
      ≤ ((1 - R2Alignment d S f p g θ σ μ) * (g θ (f xStar)) ^ 2 +
          looErrorBound d (s + 1) p I σ lam * (g θ (f xStar)) ^ 2) * I * scaleSumSq d σ := by
        have hstep := mul_le_mul_of_nonneg_right
          (add_le_add_left hrem ((1 - R2Alignment d S f p g θ σ μ) * (g θ (f xStar)) ^ 2)) hS2_nn
        linarith [hmain, hstep]
    _ = ((1 - R2Alignment d S f p g θ σ μ) + looErrorBound d (s + 1) p I σ lam) *
          (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by ring

private lemma integrable_centered_scoreVec_sq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax) (hσ : ∀ i : Fin d, 0 < σ i)
    (μ : EuclideanSpace ℝ (Fin d)) {bStar : ℝ} (hb0 : 0 ≤ bStar) (hbM : bStar ≤ gMax) :
    Integrable (fun x ↦ ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2)
      (prodKernelMeasure d p μ σ) := by
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec hreg μ σ
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  refine (h2.const_mul (gMax ^ 2)).mono'
    (((htr.sub measurable_const).smul hsc).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
  have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _)

/-- Centered `L²` variance bound for `looScoreEstimator`, decaying to `0` as `O(B^(-1/4))`
when `lam = (B - 1)^(-1/8)`. -/
theorem integral_norm_sq_looScoreEstimator_sub_le {d B : ℕ} (hd : 1 ≤ d) (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X - smoothedGrad d S f p g θ σ μ‖ ^ 2
        ∂(batchMeasure d B p μ σ) ≤
      (2 * (B : ℝ)⁻¹ + 2 * looErrorBound d B p I σ lam) *
        (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by
  obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  rw [Nat.succ_eq_add_one] at hs_eq
  subst hs_eq
  have hs : 1 ≤ s := by omega
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hg_mono' := ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  set gMax := g θ (f xStar)
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  set ν := prodKernelMeasure d p μ σ
  set νr := Measure.pi fun _ : Fin s ↦ ν
  set m := smoothedGrad d S f p g θ σ μ
  have htr := measurable_truncObj hS hf hg_mono'
  have hsc := measurable_scoreVec hreg μ σ
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  have hsc_int := integrable_scoreVec_prodKernelMeasure hreg μ hσ
  set μU := ∫ x, truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
  set μV := ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
  set bStar := μU / μV
  have hμV_pos := integral_norm_sq_scoreVec_pos hd hreg μ hσ
  obtain ⟨hbStar_nn, hbStar_le⟩ :=
    looOptBaseline_bounds hd hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ
  have hW_int : Integrable (fun x ↦ (truncObj S f g θ x - bStar) • scoreVec d p μ σ x) ν :=
    ((integrable_truncObj_smul_scoreVec hS hf hreg hg_mono' hb.1 hb.2 hσ μ).sub
      (hsc_int.smul bStar)).congr (ae_of_all _ fun x ↦ (sub_smul _ _ _).symm)
  have hW_mean : ∫ x, (truncObj S f g θ x - bStar) • scoreVec d p μ σ x ∂ν = m := by
    have h1 := integrable_truncObj_smul_scoreVec hS hf hreg hg_mono' hb.1 hb.2 hσ μ
    have hsub_eq : ∫ x, (truncObj S f g θ x - bStar) • scoreVec d p μ σ x ∂ν =
        (∫ x, truncObj S f g θ x • scoreVec d p μ σ x ∂ν) -
          ∫ x, bStar • scoreVec d p μ σ x ∂ν := by
      rw [integral_congr_ae (ae_of_all _ fun x ↦ sub_smul _ _ _)]
      exact integral_sub h1 (hsc_int.smul bStar)
    rw [hsub_eq, integral_truncObj_smul_scoreVec_eq hS hreg hσ μ, integral_smul,
      integral_scoreVec_eq_zero hreg μ hσ, smul_zero, sub_zero]
  let Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (truncObj S f g θ x - bStar) • scoreVec d p μ σ x - m
  have hZ_meas : Measurable Z := ((htr.sub measurable_const).smul hsc).sub measurable_const
  have hZ_int : Integrable Z ν := hW_int.sub (integrable_const m)
  have hZ_mean : ∫ x, Z x ∂ν = 0 := by
    have hsub1 := integral_sub hW_int (integrable_const m)
    change ∫ x, (truncObj S f g θ x - bStar) • scoreVec d p μ σ x - m ∂ν = 0
    rw [hsub1, hW_mean, integral_const, probReal_univ, one_smul, sub_self]
  have h0_int := integrable_centered_scoreVec_sq hS hf hreg hg_mono' hb.1 hb.2 hσ μ
    hbStar_nn hbStar_le
  have hZ2_int : Integrable (fun x ↦ ‖Z x‖ ^ 2) ν := by
    refine ((h0_int.const_mul 2).add (integrable_const (2 * ‖m‖ ^ 2))).mono'
      (hZ_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    change ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x - m‖ ^ 2 ≤
      2 * ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2 + 2 * ‖m‖ ^ 2
    set w := (truncObj S f g θ x - bStar) • scoreVec d p μ σ x
    have hnorm := norm_sub_le w m
    have hwn := norm_nonneg w
    have hmn := norm_nonneg m
    have hwmn := norm_nonneg (w - m)
    have hsq1 : ‖w - m‖ ^ 2 ≤ (‖w‖ + ‖m‖) ^ 2 := sq_le_sq' (by linarith) hnorm
    linarith [sq_nonneg (‖w‖ - ‖m‖)]
  have hZ2_le : ∫ x, ‖Z x‖ ^ 2 ∂ν ≤ gMax ^ 2 * I * scaleSumSq d σ := by
    have hZ_cross : Integrable (fun x ↦ ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫)
        ν := by
      rw [show (fun x ↦ ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫) =
          fun x ↦ (innerSL ℝ m) ((truncObj S f g θ x - bStar) • scoreVec d p μ σ x) from
        funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm]]
      exact (innerSL ℝ m).integrable_comp hW_int
    have hsub_var : ∫ x, ‖Z x‖ ^ 2 ∂ν =
        (∫ x, ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2 ∂ν) - ‖m‖ ^ 2 := by
      have heq : (fun x ↦ ‖Z x‖ ^ 2) = fun x ↦
          (‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2 -
            2 * ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫) + ‖m‖ ^ 2 :=
        funext fun x ↦ norm_sub_sq_real _ m
      have hadd := integral_add (μ := ν)
        (f := fun x ↦ ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2 -
          2 * ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫)
        (g := fun _ ↦ ‖m‖ ^ 2) (h0_int.sub (hZ_cross.const_mul 2)) (integrable_const _)
      have hsub := integral_sub (μ := ν)
        (f := fun x ↦ ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2)
        (g := fun x ↦ 2 * ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫)
        h0_int (hZ_cross.const_mul 2)
      rw [heq, hadd, hsub, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
        show ∫ x, ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫ ∂ν =
          ⟪∫ x, (truncObj S f g θ x - bStar) • scoreVec d p μ σ x ∂ν, m⟫ from by
          have hid : (fun x ↦ ⟪(truncObj S f g θ x - bStar) • scoreVec d p μ σ x, m⟫) =
              fun x ↦ (innerSL ℝ m) ((truncObj S f g θ x - bStar) • scoreVec d p μ σ x) :=
            funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm]
          rw [hid, (innerSL ℝ m).integral_comp_comm hW_int, innerSL_apply_apply, real_inner_comm],
        hW_mean, real_inner_self_eq_norm_sq]
      ring
    have hW_bd : ∫ x, ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2 ∂ν ≤
        gMax ^ 2 * I * scaleSumSq d σ := by
      calc ∫ x, ‖(truncObj S f g θ x - bStar) • scoreVec d p μ σ x‖ ^ 2 ∂ν
          ≤ ∫ x, gMax ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν := by
            refine integral_mono h0_int (h2.const_mul (gMax ^ 2)) fun x ↦ ?_
            have hx0 := truncObj_nonneg (fun z hz ↦ (hb.2 z hz).1) x
            have hxM := truncObj_le hb.1 (fun z hz ↦ (hb.2 z hz).2) x
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _)
        _ = gMax ^ 2 * μV := integral_const_mul _ _
        _ ≤ gMax ^ 2 * (I * scaleSumSq d σ) :=
            mul_le_mul_of_nonneg_left (integral_norm_sq_scoreVec_le hreg μ hσ) (sq_nonneg _)
        _ = gMax ^ 2 * I * scaleSumSq d σ := by ring
    linarith [sq_nonneg ‖m‖]
  let T1 : (Fin (s + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun X ↦ ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin (s + 1), Z (X k)
  let T2 : (Fin (s + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun X ↦ ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin (s + 1),
      (bStar - looBaseline d (s + 1) S f p g θ σ μ lam X k) • scoreVec d p μ σ (X k)
  have hdecomp : ∀ X, looScoreEstimator d (s + 1) S f p g θ σ μ lam X - m = T1 X + T2 X := by
    intro X
    have hBne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    have hsum_eq : ∑ k : Fin (s + 1),
        ((truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k) - m) =
        ∑ k : Fin (s + 1), Z (X k) + ∑ k : Fin (s + 1),
          (bStar - looBaseline d (s + 1) S f p g θ σ μ lam X k) • scoreVec d p μ σ (X k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Z]
      module
    rw [looScoreEstimator_def]
    dsimp [T1, T2]
    rw [← smul_add, ← hsum_eq, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hBne, one_smul]
  have hT1_res := loo_sample_avg_zero_mean_sq_le (s := s) ν Z hZ_int hZ_mean hZ2_int hZ2_le
  have hT1_int : Integrable (fun X ↦ ‖T1 X‖ ^ 2) (batchMeasure d (s + 1) p μ σ) := by
    rw [batchMeasure_def]; exact hT1_res.1
  have hT1_bd : ∫ X, ‖T1 X‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ) ≤
      ((s + 1 : ℕ) : ℝ)⁻¹ * gMax ^ 2 * I * scaleSumSq d σ := by
    rw [batchMeasure_def]; exact hT1_res.2.trans_eq (by ring)
  have herr := looBaselineRest_err_integral hd hs hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ μ hlam
  have hT2_term : ∀ k : Fin (s + 1),
      Integrable (fun X ↦ ‖(bStar - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)‖ ^ 2) (batchMeasure d (s + 1) p μ σ) ∧
      ∫ X, ‖(bStar - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ) ≤
        looErrorBound d (s + 1) p I σ lam * gMax ^ 2 * I * scaleSumSq d σ := fun k ↦ by
    have hcoord := loo_coord_sq_eval (s := s) hS hf hreg hg_mono' hb.1 hb.2 hσ μ hlam
      (fun _ ↦ bStar) measurable_const (fun _ ↦ ⟨hbStar_nn, hbStar_le⟩) k
    refine ⟨hcoord.1, ?_⟩
    rw [hcoord.2]
    change ∫ y : Fin s → EuclideanSpace ℝ (Fin d),
        ∫ x : EuclideanSpace ℝ (Fin d),
          (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2
            ∂ν ∂νr ≤
      looErrorBound d (s + 1) p I σ lam * gMax ^ 2 * I * scaleSumSq d σ
    have hinner : ∀ y : Fin s → EuclideanSpace ℝ (Fin d),
        ∫ x, (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν =
          (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 * μV := fun y ↦ by
      dsimp [μV]; rw [integral_const_mul]
    simp_rw [hinner, integral_mul_const]
    have hE_nn : 0 ≤ looErrorBound d (s + 1) p I σ lam * gMax ^ 2 :=
      le_trans (integral_nonneg fun _ ↦ sq_nonneg _) herr.2.2
    calc (∫ y, (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ∂νr) * μV
        ≤ (looErrorBound d (s + 1) p I σ lam * gMax ^ 2) * (I * scaleSumSq d σ) :=
          mul_le_mul herr.2.2 (integral_norm_sq_scoreVec_le hreg μ hσ) hμV_pos.le hE_nn
      _ = looErrorBound d (s + 1) p I σ lam * gMax ^ 2 * I * scaleSumSq d σ := by ring
  have hT2_meas : ∀ k : Fin (s + 1), Measurable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
      (bStar - looBaseline d (s + 1) S f p g θ σ μ lam X k) • scoreVec d p μ σ (X k)) := fun k ↦
    (measurable_const.sub ((measurable_looBaseline lam hS hf hreg hg_mono' k).comp
      (measurable_const.prodMk measurable_id))).smul (hsc.comp (measurable_pi_apply k))
  have hT2_avg := loo_avg_sq_bound_of_coord (batchMeasure d (s + 1) p μ σ)
    (fun k X ↦ (bStar - looBaseline d (s + 1) S f p g θ σ μ lam X k) • scoreVec d p μ σ (X k))
    hT2_meas _ hT2_term
  have hT2_int : Integrable (fun X ↦ ‖T2 X‖ ^ 2) (batchMeasure d (s + 1) p μ σ) := hT2_avg.1
  have hT2_bd : ∫ X, ‖T2 X‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ) ≤
      looErrorBound d (s + 1) p I σ lam * gMax ^ 2 * I * scaleSumSq d σ := hT2_avg.2
  have hsub_meas : Measurable (fun X ↦
      ‖looScoreEstimator d (s + 1) S f p g θ σ μ lam X - m‖ ^ 2) :=
    (((measurable_looScoreEstimator hS hf hreg hg_mono').comp
      (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const 2
  have hsub_pt : ∀ X, ‖looScoreEstimator d (s + 1) S f p g θ σ μ lam X - m‖ ^ 2 ≤
      2 * ‖T1 X‖ ^ 2 + 2 * ‖T2 X‖ ^ 2 := fun X ↦ by
    rw [hdecomp X]
    have htr := norm_add_le (T1 X) (T2 X)
    nlinarith [sq_nonneg (‖T1 X‖ - ‖T2 X‖), norm_nonneg (T1 X + T2 X)]
  have hsub_int : Integrable (fun X ↦
      ‖looScoreEstimator d (s + 1) S f p g θ σ μ lam X - m‖ ^ 2)
      (batchMeasure d (s + 1) p μ σ) :=
    ((hT1_int.const_mul 2).add (hT2_int.const_mul 2)).mono' hsub_meas.aestronglyMeasurable
      (ae_of_all _ fun X ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]; exact hsub_pt X)
  calc ∫ X, ‖looScoreEstimator d (s + 1) S f p g θ σ μ lam X - m‖ ^ 2
        ∂(batchMeasure d (s + 1) p μ σ)
      ≤ ∫ X, (2 * ‖T1 X‖ ^ 2 + 2 * ‖T2 X‖ ^ 2) ∂(batchMeasure d (s + 1) p μ σ) :=
        integral_mono hsub_int ((hT1_int.const_mul 2).add (hT2_int.const_mul 2)) hsub_pt
    _ = 2 * (∫ X, ‖T1 X‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ)) +
          2 * (∫ X, ‖T2 X‖ ^ 2 ∂(batchMeasure d (s + 1) p μ σ)) := by
        rw [integral_add (hT1_int.const_mul 2) (hT2_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (((s + 1 : ℕ) : ℝ)⁻¹ * gMax ^ 2 * I * scaleSumSq d σ) +
          2 * (looErrorBound d (s + 1) p I σ lam * gMax ^ 2 * I * scaleSumSq d σ) := by
        linarith
    _ = (2 * ((s + 1 : ℕ) : ℝ)⁻¹ + 2 * looErrorBound d (s + 1) p I σ lam) *
          gMax ^ 2 * I * scaleSumSq d σ := by ring

end LooSecondMoment

end Papers.arxiv_2605_27316
