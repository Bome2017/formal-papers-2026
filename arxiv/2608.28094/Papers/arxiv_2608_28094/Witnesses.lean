module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_28094.Defs
public import Papers.arxiv_2608_28094.MainTheorem

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Non-Vacuity Witness and Sharpness Counterexample for `thm: main thm`

This module provides:

1. **Sharpness counterexample (`not_khatriRao_ose_literal_log_unrestricted`)**: proves
   unconditionally under standard Lean axioms that the unshifted factor
   `(log(k / (ε δ)))^(d + 1)` in Theorem 1.3 (`main.tex:738`) cannot hold unrestrictedly across
   all `ε, δ ∈ (0, 1)` when `k = 1`, because `log(1 / (ε δ)) → 0` as `ε, δ → 1⁻`, allowing
   `m = 1` for any fixed `d`-dependent prefactor `M`, whereas a 3-point symmetric isotropic
   bounded sub-Gaussian distribution (`±√10` with probability `1/20` each, `0` with probability
   `9/10`) fails the `(ε, δ, 1)`-OSE property at `m = 1` for all `ε, δ ∈ (0, 1)`.
2. **Joint non-vacuity witness (`khatriRao_ose_nonvacuous`)**: instantiates all hypotheses of
   `khatriRao_ose_of_isSubgaussianVec` (and `khatriRao_ose`) simultaneously on a concrete
   non-degenerate intended-domain model: `d = 2`, `n₁ = n₂ = 2`, `N = 4`, `k = 2`, `ε = δ = 1/2`,
   with i.i.d. Rademacher `±1` factor matrices on the finite product probability space.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_28094

/-! ### 1. Finite Uniform Probability Measure Helpers -/

/-- Uniform probability measure on a finite type with discrete measurable space. -/
private noncomputable def finUnifMeasure (α : Type*) [Fintype α]
    [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_finUnifMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (finUnifMeasure α) := by
  constructor
  simp only [finUnifMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private lemma integral_finUnifMeasure {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ℝ) :
    ∫ a, f a ∂(finUnifMeasure α) = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
  rw [finUnifMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_count]

private lemma iIndepFun_comp_of_map {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {g : Ω → Ω'} {f : (i : ι) → Ω' → β i}
    (h : iIndepFun f (μ.map g)) (hg : Measurable g) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hmap := h S hsets
  have hinter : ⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i = g ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  rw [hinter, ← Measure.map_apply hg (Finset.measurableSet_biInter S
    fun i hi ↦ hf i (hsets i hi)), hmap]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact Measure.map_apply hg (hf i (hsets i hi))

private lemma hasSubgaussianMGF_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {g : Ω → Ω'} (hg : Measurable g) {f : Ω' → ℝ} (hf : Measurable f)
    {c : ℝ≥0} (h : HasSubgaussianMGF f c (μ.map g)) :
    HasSubgaussianMGF (fun ω ↦ f (g ω)) c μ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hi := h.integrable_exp_mul t
    exact (integrable_map_measure (by fun_prop) hg.aemeasurable).mp hi
  · have hm := h.mgf_le t
    rw [mgf, integral_map hg.aemeasurable (by fun_prop)] at hm
    exact hm

/-! ### 2. Sharpness Counterexample for Unshifted `log(k / (ε δ))` at `k = 1` -/

/-- Three-point symmetric isotropic bounded random variable on `Fin 20`:
`+√10` at `0`, `-√10` at `1`, and `0` elsewhere (`𝔼[X] = 0`, `𝔼[X²] = 1`, `|X| ≤ √10`). -/
private noncomputable def sparseThreePoint (i : Fin 20) : ℝ :=
  if i = 0 then Real.sqrt 10 else if i = 1 then -Real.sqrt 10 else 0

private lemma sparseThreePoint_succ_succ (i : Fin 18) :
    sparseThreePoint i.succ.succ = 0 := by
  have h0 : i.succ.succ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h1 : i.succ.succ ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this
  simp [sparseThreePoint, h0, h1]

private lemma sparseThreePoint_integral :
    ∫ i, sparseThreePoint i ∂(finUnifMeasure (Fin 20)) = 0 := by
  rw [integral_finUnifMeasure, Fintype.card_fin]
  have hsum : ∑ i : Fin 20, sparseThreePoint i = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [sparseThreePoint_succ_succ, Finset.sum_const_zero, add_zero]
    simp [sparseThreePoint]
  rw [hsum, mul_zero]

private lemma sparseThreePoint_integral_sq :
    ∫ i, sparseThreePoint i ^ 2 ∂(finUnifMeasure (Fin 20)) = 1 := by
  rw [integral_finUnifMeasure, Fintype.card_fin]
  have hsum : ∑ i : Fin 20, sparseThreePoint i ^ 2 = 20 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [sparseThreePoint_succ_succ, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    simp [sparseThreePoint, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  rw [hsum]
  norm_num

private lemma sparseThreePoint_hasSubgaussianMGF :
    HasSubgaussianMGF sparseThreePoint 10 (finUnifMeasure (Fin 20)) := by
  have : IsProbabilityMeasure (finUnifMeasure (Fin 20)) :=
    isProbabilityMeasure_finUnifMeasure (Fin 20)
  have hmem : ∀ᵐ i ∂(finUnifMeasure (Fin 20)),
      sparseThreePoint i ∈ Set.Icc (-Real.sqrt 10) (Real.sqrt 10) := by
    refine ae_of_all _ fun i ↦ ?_
    dsimp only [sparseThreePoint]
    split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg 10]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite sparseThreePoint).aemeasurable hmem sparseThreePoint_integral
  refine h.mono (le_of_eq ?_)
  apply NNReal.coe_injective
  push_cast
  have hpos : 0 ≤ Real.sqrt 10 - -Real.sqrt 10 := by linarith [Real.sqrt_nonneg 10]
  rw [Real.norm_of_nonneg hpos]
  have hsimp : (Real.sqrt 10 - -Real.sqrt 10) / 2 = Real.sqrt 10 := by ring
  rw [hsimp, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

/-- **Sharpness counterexample for literal unshifted `log(k / (ε δ))` in `thm: main thm`
(`main.tex:738`)**: for every `d ≥ 1`, every `n : Fin d → ℕ` with `n r ≥ 2`, and every
`d`-dependent prefactor `M : ℝ`, there exist `ε, δ ∈ (0, 1)` and a finite probability space with
independent, isotropic, mean-zero, uniformly sub-Gaussian factor matrices
`A_r ∈ ℝ^{n_r × 1}` (universal MGF proxy `c = 10` and `ψ₂`-norm `2 √10`, independent of
`d, n, ε, δ, M`) such that `m = 1` satisfies
`M * (1 / ε²) * (log(1 / (ε δ)))^(d + 1) ≤ 1`, yet `khatriRaoSketch A` is **not** an
`(ε, δ, 1)`-OSE. -/
theorem not_khatriRao_ose_literal_log_unrestricted {d : ℕ} (hd : 1 ≤ d)
    (n : Fin d → ℕ) (hn : ∀ r, 2 ≤ n r) (M : ℝ) :
    ∃ (ε δ : ℝ), 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      M * ((1 : ℝ) / ε ^ 2) * (Real.log ((1 : ℝ) / (ε * δ))) ^ (d + 1) ≤ (1 : ℝ) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (A : (r : Fin d) → Ω → Matrix (Fin (n r)) (Fin 1) ℝ),
        (∀ (r : Fin d) (c : Fin 1), Measurable (fun ω (i : Fin (n r)) ↦ A r ω i c)) ∧
        iIndepFun (fun p : Fin d × Fin 1 ↦ fun ω (i : Fin (n p.1)) ↦ A p.1 ω i p.2) μ ∧
        (∀ (r : Fin d) (c : Fin 1), IsIsotropicVec (fun ω (i : Fin (n r)) ↦ A r ω i c) μ) ∧
        (∀ (r : Fin d) (c : Fin 1),
          HasSubgaussianPsi2Vec (fun ω (i : Fin (n r)) ↦ A r ω i c) (2 * Real.sqrt 10) μ) ∧
        ¬ IsObliviousSubspaceEmbedding μ (fun ω ↦ khatriRaoSketch (fun r ↦ A r ω)) ε δ 1 := by
  -- Pick `ε = δ = exp(-η)` close enough to `1` so `M / ε² * (2 η)^(d + 1) ≤ 1`.
  let M' : ℝ := max 1 |M|
  let η : ℝ := min (1 / 4) (1 / (8 * M'))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_M : 8 * M' * η ≤ 1 := by
    have h := min_le_right (1 / 4 : ℝ) (1 / (8 * M'))
    exact (le_div_iff₀' (by positivity : 0 < 8 * M')).mp h
  let ε : ℝ := Real.exp (-η)
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hε_ge_half : (1 / 2 : ℝ) ≤ ε := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hbound : M * ((1 : ℝ) / ε ^ 2) * (Real.log ((1 : ℝ) / (ε * ε))) ^ (d + 1) ≤ 1 := by
    have hlog : Real.log ((1 : ℝ) / (ε * ε)) = 2 * η := by
      dsimp only [ε]
      rw [← Real.exp_add, one_div, ← Real.exp_neg, Real.log_exp]
      ring
    rw [hlog]
    have h2η_le1 : 2 * η ≤ 1 := by linarith
    have hpow : (2 * η) ^ (d + 1) ≤ 2 * η := by
      have h1 : (2 * η) ^ d ≤ 1 := pow_le_one₀ (by positivity) h2η_le1
      rw [pow_succ]
      nlinarith
    have hinv_le : (1 : ℝ) / ε ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (pow_pos hε0 2)]
      nlinarith
    have hM_le : M ≤ M' := (le_abs_self M).trans (le_max_right 1 |M|)
    calc M * ((1 : ℝ) / ε ^ 2) * (2 * η) ^ (d + 1)
        ≤ M' * 4 * (2 * η) := by
          have h1 : M * ((1 : ℝ) / ε ^ 2) ≤ M' * 4 := by
            have hM' : 0 ≤ M' := by positivity
            calc M * ((1 : ℝ) / ε ^ 2)
                ≤ M' * ((1 : ℝ) / ε ^ 2) := mul_le_mul_of_nonneg_right hM_le (by positivity)
              _ ≤ M' * 4 := mul_le_mul_of_nonneg_left hinv_le hM'
          have h2 : M * ((1 : ℝ) / ε ^ 2) * (2 * η) ^ (d + 1) ≤
              M' * 4 * (2 * η) ^ (d + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
          exact h2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = 8 * M' * η := by ring
      _ ≤ 1 := hη_M
  refine ⟨ε, ε, hε0, hε1, hε0, hε1, hbound, ?_⟩
  -- Build the finite product space `Ω = (r : Fin d) → Fin (n r) → Fin 20`.
  let Ω : Type := (r : Fin d) → (Fin (n r) → Fin 20)
  have : IsProbabilityMeasure (finUnifMeasure (Fin 20)) :=
    isProbabilityMeasure_finUnifMeasure (Fin 20)
  let μRow : (r : Fin d) → Measure (Fin (n r) → Fin 20) :=
    fun r ↦ Measure.pi (fun _ : Fin (n r) ↦ finUnifMeasure (Fin 20))
  have hprobRow : ∀ r, IsProbabilityMeasure (μRow r) := fun r ↦ inferInstance
  let μ : Measure Ω := Measure.pi μRow
  have hprob : IsProbabilityMeasure μ := inferInstance
  let A : (r : Fin d) → Ω → Matrix (Fin (n r)) (Fin 1) ℝ :=
    fun r ω ↦ Matrix.of fun i _ ↦ sparseThreePoint (ω r i)
  refine ⟨Ω, inferInstance, μ, hprob, A, ?_, ?_, ?_, ?_, ?_⟩
  · -- Measurability
    intro r c
    exact measurable_of_finite _
  · -- Joint independence of all columns `(r, c) : Fin d × Fin 1`
    have hind_eval : iIndepFun (fun r : Fin d ↦ fun ω : Ω ↦ ω r) μ :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hind_col :
        iIndepFun (fun r : Fin d ↦ fun ω (i : Fin (n r)) ↦ sparseThreePoint (ω r i)) μ :=
      hind_eval.comp (fun r f i ↦ sparseThreePoint (f i)) (fun _ ↦ measurable_of_finite _)
    exact hind_col.precomp (g := Prod.fst)
      (fun p₁ p₂ h ↦ Prod.ext h (Subsingleton.elim _ _))
  · -- Isotropy of every column
    intro r c
    have hmap : μ.map (fun ω : Ω ↦ ω r) = μRow r :=
      (MeasureTheory.measurePreserving_eval μRow r).map_eq
    have hcoord_indep : iIndepFun (fun i : Fin (n r) ↦ fun ω : Ω ↦ sparseThreePoint (ω r i)) μ := by
      have hpi : iIndepFun (fun i : Fin (n r) ↦ fun f : Fin (n r) → Fin 20 ↦ sparseThreePoint (f i))
          (μRow r) :=
        iIndepFun_pi (fun _ ↦ (measurable_of_finite sparseThreePoint).aemeasurable)
      rw [← hmap] at hpi
      exact iIndepFun_comp_of_map hpi (measurable_pi_apply r) (fun _ ↦ measurable_of_finite _)
    have hcoord_law (i : Fin (n r)) :
        μ.map (fun ω : Ω ↦ ω r i) = finUnifMeasure (Fin 20) := by
      have h1 : (μRow r).map (fun f : Fin (n r) → Fin 20 ↦ f i) = finUnifMeasure (Fin 20) :=
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin (n r) ↦ finUnifMeasure (Fin 20)) i).map_eq
      rw [← h1, ← hmap, Measure.map_map (measurable_pi_apply i) (measurable_pi_apply r)]
      rfl
    refine ⟨fun i ↦ MemLp.of_bound ((measurable_of_finite _).aestronglyMeasurable) (Real.sqrt 10)
      (ae_of_all _ fun ω ↦ by
        simp only [A, Matrix.of_apply, sparseThreePoint, Real.norm_eq_abs]
        split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg 10), Real.sqrt_nonneg]),
      fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hchg : ∫ ω, A r ω i c * A r ω i c ∂μ =
          ∫ x, sparseThreePoint x ^ 2 ∂(finUnifMeasure (Fin 20)) := by
        rw [← hcoord_law i, integral_map (measurable_of_finite _).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
        simp [A, sq]
      rw [hchg, sparseThreePoint_integral_sq]
    · have hind_ij : IndepFun (fun ω : Ω ↦ sparseThreePoint (ω r i))
          (fun ω : Ω ↦ sparseThreePoint (ω r j)) μ :=
        hcoord_indep.indepFun hij
      have hmul := hind_ij.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable
      have hint0 (a : Fin (n r)) : ∫ ω, sparseThreePoint (ω r a) ∂μ = 0 := by
        rw [← sparseThreePoint_integral, ← hcoord_law a,
          integral_map (measurable_of_finite _).aemeasurable
            (measurable_of_finite _).aestronglyMeasurable]
      simpa only [A, Matrix.of_apply, hint0, mul_zero] using hmul
  · -- Sub-Gaussianity with universal `ψ₂`-norm `2 √10`
    intro r c
    have hmap : μ.map (fun ω : Ω ↦ ω r) = μRow r :=
      (MeasureTheory.measurePreserving_eval μRow r).map_eq
    have hcoord_indep : iIndepFun (fun i : Fin (n r) ↦ fun ω : Ω ↦ sparseThreePoint (ω r i)) μ := by
      have hpi : iIndepFun (fun i : Fin (n r) ↦ fun f : Fin (n r) → Fin 20 ↦ sparseThreePoint (f i))
          (μRow r) :=
        iIndepFun_pi (fun _ ↦ (measurable_of_finite sparseThreePoint).aemeasurable)
      rw [← hmap] at hpi
      exact iIndepFun_comp_of_map hpi (measurable_pi_apply r) (fun _ ↦ measurable_of_finite _)
    have hcoord_law (i : Fin (n r)) :
        μ.map (fun ω : Ω ↦ ω r i) = finUnifMeasure (Fin 20) := by
      have h1 : (μRow r).map (fun f : Fin (n r) → Fin 20 ↦ f i) = finUnifMeasure (Fin 20) :=
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin (n r) ↦ finUnifMeasure (Fin 20)) i).map_eq
      rw [← h1, ← hmap, Measure.map_map (measurable_pi_apply i) (measurable_pi_apply r)]
      rfl
    have hvec : IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (fun i : Fin (n r) ↦ A r ω i c)) 10 μ := by
      intro u
      have hlin : (fun ω ↦ inner ℝ u (WithLp.toLp 2 (fun i : Fin (n r) ↦ A r ω i c))) =
          fun ω ↦ ∑ i : Fin (n r), u.ofLp i * sparseThreePoint (ω r i) := by
        funext ω
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [A, dotProduct, mul_comm]
      rw [hlin]
      have hY_indep :
          iIndepFun (fun i : Fin (n r) ↦ fun ω ↦ u.ofLp i * sparseThreePoint (ω r i)) μ :=
        hcoord_indep.comp (fun i x ↦ u.ofLp i * x) (fun _ ↦ measurable_const_mul _)
      have hcoord_mgf (i : Fin (n r)) :
          HasSubgaussianMGF (fun ω : Ω ↦ sparseThreePoint (ω r i)) 10 μ := by
        have h1 := sparseThreePoint_hasSubgaussianMGF
        rw [← hcoord_law i] at h1
        exact hasSubgaussianMGF_comp_of_map (measurable_of_finite _) (measurable_of_finite _) h1
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep
        (c := fun i ↦ NNReal.mk ((u.ofLp i) ^ 2) (sq_nonneg _) * 10) (s := Finset.univ)
        (fun i _ ↦ (hcoord_mgf i).const_mul (u.ofLp i))
      refine hsum.mono (le_of_eq ?_)
      apply NNReal.coe_injective
      push_cast
      rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hpsi := hasSubgaussianPsi2Vec_of_isSubgaussianVec
      (measurable_of_finite _).aemeasurable hvec (by norm_num : (0 : ℝ≥0) < 10)
    simpa only [NNReal.coe_ofNat] using hpsi
  · -- Failure of `(ε, ε, 1)`-OSE at `V = span {e₀}`
    intro hose
    let idx₀ : (r : Fin d) → Fin (n r) := fun r ↦ ⟨0, by have := hn r; omega⟩
    let e₀ : EuclideanSpace ℝ ((r : Fin d) → Fin (n r)) :=
      EuclideanSpace.single idx₀ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
    let V : Submodule ℝ (EuclideanSpace ℝ ((r : Fin d) → Fin (n r))) := Submodule.span ℝ {e₀}
    have hV_dim : Module.finrank ℝ V = 1 := finrank_span_singleton he₀_ne
    have hprob_ge := hose.prob_ge V hV_dim
    have hempty : {ω : Ω | ∀ x ∈ V,
        (1 - ε) * ‖x‖ ≤ ‖Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ x‖ ∧
        ‖Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ x‖ ≤ (1 + ε) * ‖x‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨e₀, Submodule.subset_span (Set.mem_singleton e₀), ?_⟩
      -- Compute `‖(khatriRaoSketch A ω)ᵀ e₀‖ = |∏ r, sparseThreePoint (ω r 0)|`.
      have hnorm_val :
          ‖Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ e₀‖ =
            ∏ r : Fin d, |sparseThreePoint (ω r (idx₀ r))| := by
        have hsq : ‖Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ e₀‖ ^ 2 =
            (∏ r : Fin d, |sparseThreePoint (ω r (idx₀ r))|) ^ 2 := by
          have hsingle (x : (r : Fin d) → Fin (n r)) :
              e₀.ofLp x = if x = idx₀ then (1 : ℝ) else 0 := by
            simp [e₀, EuclideanSpace.single]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            khatriRaoSketch_apply, Fintype.card_fin, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
            Real.norm_eq_abs, sq_abs, A, Matrix.of_apply, hsingle, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [← Finset.prod_pow, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun r _ ↦ (sq_abs _).symm
        have hlhs_nn := norm_nonneg (Matrix.toEuclideanLin (khatriRaoSketch (fun r ↦ A r ω))ᵀ e₀)
        have hrhs_nn : 0 ≤ ∏ r : Fin d, |sparseThreePoint (ω r (idx₀ r))| :=
          Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith
      rw [he₀_norm, mul_one, mul_one, hnorm_val]
      -- Each factor is `0` or `√10`, so the product is `0` or `(√10)^d ≥ √10 > 2 > 1 + ε`.
      by_cases hzero : ∃ r : Fin d, sparseThreePoint (ω r (idx₀ r)) = 0
      · rcases hzero with ⟨r₀, hr₀⟩
        have hprod0 : ∏ r : Fin d, |sparseThreePoint (ω r (idx₀ r))| = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
        rw [hprod0]
        intro ⟨hlo, _⟩
        linarith
      · push Not at hzero
        have hfac (r : Fin d) : |sparseThreePoint (ω r (idx₀ r))| = Real.sqrt 10 := by
          have hne := hzero r
          dsimp only [sparseThreePoint] at hne ⊢
          split_ifs with h1 h2
          · exact abs_of_nonneg (Real.sqrt_nonneg 10)
          · rw [abs_neg]; exact abs_of_nonneg (Real.sqrt_nonneg 10)
          · simp only [h1, h2, ↓reduceIte] at hne
            exact absurd rfl hne
        have hprod : ∏ r : Fin d, |sparseThreePoint (ω r (idx₀ r))| = (Real.sqrt 10) ^ d := by
          simp [hfac]
        rw [hprod]
        have hsqrt10_gt2 : (2 : ℝ) < Real.sqrt 10 := by
          have h4 : (4 : ℝ) < 10 := by norm_num
          have h := Real.sqrt_lt_sqrt (by norm_num) h4
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rwa [hsq4] at h
        have hpow_gt2 : (2 : ℝ) < (Real.sqrt 10) ^ d := by
          calc (2 : ℝ) < Real.sqrt 10 := hsqrt10_gt2
            _ = (Real.sqrt 10) ^ 1 := (pow_one _).symm
            _ ≤ (Real.sqrt 10) ^ d := pow_le_pow_right₀ (by linarith) hd
        intro ⟨_, hhi⟩
        linarith
    rw [hempty, measureReal_empty] at hprob_ge
    linarith

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness for `thm: main thm` -/

/-- Rademacher `±1` random variable on `Bool`. -/
private def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

private lemma rademacherVal_integral :
    ∫ b, rademacherVal b ∂(finUnifMeasure Bool) = 0 := by
  rw [integral_finUnifMeasure]
  simp [rademacherVal]

private lemma rademacherVal_integral_sq :
    ∫ b, rademacherVal b ^ 2 ∂(finUnifMeasure Bool) = 1 := by
  rw [integral_finUnifMeasure]
  simp [rademacherVal]

private lemma rademacherVal_hasSubgaussianMGF :
    HasSubgaussianMGF rademacherVal 1 (finUnifMeasure Bool) := by
  have : IsProbabilityMeasure (finUnifMeasure Bool) := isProbabilityMeasure_finUnifMeasure Bool
  have hmem : ∀ᵐ b ∂(finUnifMeasure Bool), rademacherVal b ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun b ↦ by cases b <;> simp [rademacherVal]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite rademacherVal).aemeasurable hmem rademacherVal_integral
  refine h.mono (le_of_eq ?_)
  apply NNReal.coe_injective
  norm_num

/-- **Unconditional non-degenerate joint-hypothesis witness** for
`khatriRao_ose_of_isSubgaussianVec` (and `khatriRao_ose`): for `d = 2`, `n₁ = n₂ = 2`, `N = 4`,
`k = 2`, `ε = δ = 1 / 2`, i.i.d. Rademacher `±1` matrices on the finite product probability space
simultaneously satisfy every hypothesis of the Main Theorem and yield a `(1 / 2, 1 / 2, 2)`-OSE. -/
theorem khatriRao_ose_nonvacuous :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : (r : Fin 2) → Ω → Matrix (Fin 2) (Fin m) ℝ),
      1 ≤ m ∧
      (∀ (r : Fin 2) (j : Fin m), Measurable (fun ω (i : Fin 2) ↦ A r ω i j)) ∧
      iIndepFun (fun p : Fin 2 × Fin m ↦ fun ω (i : Fin 2) ↦ A p.1 ω i p.2) μ ∧
      (∀ (r : Fin 2) (j : Fin m), IsIsotropicVec (fun ω (i : Fin 2) ↦ A r ω i j) μ) ∧
      (∀ (r : Fin 2) (j : Fin m),
        IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ A r ω i j)) 1 μ) ∧
      IsObliviousSubspaceEmbedding μ (fun ω ↦ khatriRaoSketch (fun r ↦ A r ω))
        (1 / 2) (1 / 2) 2 := by
  obtain ⟨C, hC, hmain⟩ := khatriRao_ose_of_isSubgaussianVec 1 one_pos
  let thresh : ℝ := (C * (2 : ℝ)) ^ (2 * 2) * ((2 : ℝ) / (1 / 2 : ℝ) ^ 2) *
    (Real.log (Real.exp 1 * (2 : ℝ) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)))) ^ (2 + 1)
  let m : ℕ := max 1 (Nat.ceil thresh)
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_ge_thresh : thresh ≤ (m : ℝ) :=
    (Nat.le_ceil thresh).trans (Nat.cast_le.mpr (le_max_right _ _))
  let Ω : Type := (Fin 2 × Fin m) → (Fin 2 → Bool)
  have : IsProbabilityMeasure (finUnifMeasure Bool) := isProbabilityMeasure_finUnifMeasure Bool
  let μCol : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ finUnifMeasure Bool)
  have hprobCol : IsProbabilityMeasure μCol := inferInstance
  let μ : Measure Ω := Measure.pi (fun _ : Fin 2 × Fin m ↦ μCol)
  have hprob : IsProbabilityMeasure μ := inferInstance
  let A : (r : Fin 2) → Ω → Matrix (Fin 2) (Fin m) ℝ :=
    fun r ω ↦ Matrix.of fun i j ↦ rademacherVal (ω (r, j) i)
  have hmeas : ∀ (r : Fin 2) (j : Fin m), Measurable (fun ω (i : Fin 2) ↦ A r ω i j) :=
    fun _ _ ↦ measurable_of_finite _
  have hindep : iIndepFun (fun p : Fin 2 × Fin m ↦ fun ω (i : Fin 2) ↦ A p.1 ω i p.2) μ := by
    have hpi : iIndepFun (fun p : Fin 2 × Fin m ↦ fun ω : Ω ↦ ω p) μ :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    exact hpi.comp (fun _ f i ↦ rademacherVal (f i)) (fun _ ↦ measurable_of_finite _)
  have hcol_map (r : Fin 2) (j : Fin m) : μ.map (fun ω : Ω ↦ ω (r, j)) = μCol :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 × Fin m ↦ μCol) (r, j)).map_eq
  have hcoord_law (r : Fin 2) (j : Fin m) (i : Fin 2) :
      μ.map (fun ω : Ω ↦ ω (r, j) i) = finUnifMeasure Bool := by
    have h1 : μCol.map (fun f : Fin 2 → Bool ↦ f i) = finUnifMeasure Bool :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ finUnifMeasure Bool) i).map_eq
    rw [← h1, ← hcol_map r j, Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (r, j))]
    rfl
  have hcoord_indep (r : Fin 2) (j : Fin m) :
      iIndepFun (fun i : Fin 2 ↦ fun ω : Ω ↦ rademacherVal (ω (r, j) i)) μ := by
    have hpi : iIndepFun (fun i : Fin 2 ↦ fun f : Fin 2 → Bool ↦ rademacherVal (f i)) μCol :=
      iIndepFun_pi (fun _ ↦ (measurable_of_finite rademacherVal).aemeasurable)
    rw [← hcol_map r j] at hpi
    exact iIndepFun_comp_of_map hpi (measurable_pi_apply (r, j)) (fun _ ↦ measurable_of_finite _)
  have hiso : ∀ (r : Fin 2) (j : Fin m), IsIsotropicVec (fun ω (i : Fin 2) ↦ A r ω i j) μ := by
    intro r j
    refine ⟨fun i ↦ MemLp.of_bound ((measurable_of_finite _).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        cases h : ω (r, j) i <;> simp [A, rademacherVal, h]),
      fun i ↦ ?_, fun i l hil ↦ ?_⟩
    · have hchg : ∫ ω, A r ω i j * A r ω i j ∂μ =
          ∫ b, rademacherVal b ^ 2 ∂(finUnifMeasure Bool) := by
        rw [← hcoord_law r j i, integral_map (measurable_of_finite _).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
        simp [A, sq]
      rw [hchg, rademacherVal_integral_sq]
    · have hind_il := (hcoord_indep r j).indepFun hil
      have hmul := hind_il.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable
      have hint0 (a : Fin 2) : ∫ ω, rademacherVal (ω (r, j) a) ∂μ = 0 := by
        rw [← rademacherVal_integral, ← hcoord_law r j a,
          integral_map (measurable_of_finite _).aemeasurable
            (measurable_of_finite _).aestronglyMeasurable]
      simpa only [A, Matrix.of_apply, hint0, mul_zero] using hmul
  have hsg : ∀ (r : Fin 2) (j : Fin m),
      IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ A r ω i j)) 1 μ := by
    intro r j u
    have hlin : (fun ω ↦ inner ℝ u (WithLp.toLp 2 (fun i : Fin 2 ↦ A r ω i j))) =
        fun ω ↦ ∑ i : Fin 2, u.ofLp i * rademacherVal (ω (r, j) i) := by
      funext ω
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [A, dotProduct, mul_comm]
    rw [hlin]
    have hY_indep : iIndepFun (fun i : Fin 2 ↦ fun ω ↦ u.ofLp i * rademacherVal (ω (r, j) i)) μ :=
      (hcoord_indep r j).comp (fun i x ↦ u.ofLp i * x) (fun _ ↦ measurable_const_mul _)
    have hcoord_mgf (i : Fin 2) :
        HasSubgaussianMGF (fun ω : Ω ↦ rademacherVal (ω (r, j) i)) 1 μ := by
      have h1 := rademacherVal_hasSubgaussianMGF
      rw [← hcoord_law r j i] at h1
      exact hasSubgaussianMGF_comp_of_map (measurable_of_finite _) (measurable_of_finite _) h1
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep
      (c := fun i ↦ NNReal.mk ((u.ofLp i) ^ 2) (sq_nonneg _) * 1) (s := Finset.univ)
      (fun i _ ↦ (hcoord_mgf i).const_mul (u.ofLp i))
    refine hsum.mono (le_of_eq ?_)
    apply NNReal.coe_injective
    push_cast
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hose := hmain (d := 2) (m := m) (k := 2) (by omega) (by omega) (fun _ ↦ 2)
    (fun _ ↦ le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    A hmeas hindep hiso hsg hm_ge_thresh
  exact ⟨m, Ω, inferInstance, μ, hprob, A, hm_ge1, hmeas, hindep, hiso, hsg, hose⟩

end Papers.arxiv_2608_28094
