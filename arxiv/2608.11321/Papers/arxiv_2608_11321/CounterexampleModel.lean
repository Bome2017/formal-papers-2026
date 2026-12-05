module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.CounterexampleSpectrum
import Mathlib.Probability.Moments.Variance

/-!
# Canonical Population Embedding and Literal Disproof of `lem: discontinuity2`

Formalization of the canonical population embedding `populationEmbedding` (`eq:GiddyWisp`) and the
explicit disproof of literal Lemma `lem: discontinuity2` (`Appendix A`) on the proportional-rows
counterexample model `propRowsCounterModel` (`X = [0, 1]`, `μ = Uniform([0, 1])`,
`K(x, y) = (1 + x)(1 + y) / 4`, `P = [[1, 2/3], [2/3, 4/9]]`, `q = (1/2, 1/2)`) for Avrachenkov,
Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous latent geometry*
(`arXiv:2608.11321v1`), proved under standard Lean axioms:

* `rawPopulationCol`, `normalizedCol`, and `populationEmbedding`: canonical unit-normalized
  population spectral embedding over `B`.
* `counterRawCoord` and `counterNormVec`: exact 1D coordinate `(1 + x₀) (1 if s = 0 else 2/3)`
  and its sample `ℓ²`-normalization, proved equidistant to `populationEmbedding` on
  `propRowsCounterModel` and `B_counter = (1/4, 1)` (`norm_sub_populationEmbedding_propRows`).
* `disproof_lem_discontinuity2_of_proportional`, `disproof_lem_discontinuity2_counterNormVec`,
  `disproof_lem_discontinuity2`, and `disproof_lem_discontinuity2_canonical`: for every `ε₀ > 0`,
  cross-cluster distances drop below `ε₀ / √n` with positive probability not tending to `0`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Canonical Population Embedding and 1D Coordinate Equivalence -/

/-- Unnormalized column vector `v ↦ M.tensorEigenfunCont j i (z v)` on a sample `z`. -/
noncomputable def rawPopulationCol {d k : ℕ} (M : MultiClusterModel d k) (j : Fin k)
    (i : M.toLatentSpaceModel.kernelEigenIdx) {n : ℕ} (z : Fin n → M.X × Fin k)
    (v : Fin n) : ℝ :=
  M.tensorEigenfunCont j i (z v)

lemma rawPopulationCol_def {d k : ℕ} (M : MultiClusterModel d k) (j : Fin k)
    (i : M.toLatentSpaceModel.kernelEigenIdx) {n : ℕ} (z : Fin n → M.X × Fin k) :
    rawPopulationCol M j i z = fun v ↦ M.tensorEigenfunCont j i (z v) := by rfl

@[simp]
lemma rawPopulationCol_apply {d k : ℕ} (M : MultiClusterModel d k) (j : Fin k)
    (i : M.toLatentSpaceModel.kernelEigenIdx) {n : ℕ} (z : Fin n → M.X × Fin k) (v : Fin n) :
    rawPopulationCol M j i z v = M.tensorEigenfunCont j i (z v) := by rfl

/-- Sample `ℓ²`-normalization `u / ‖u‖₂` of a real vector `u : Fin n → ℝ`. -/
noncomputable def normalizedCol {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ :=
  fun v ↦ (‖WithLp.toLp 2 u‖)⁻¹ * u v

lemma normalizedCol_def {n : ℕ} (u : Fin n → ℝ) :
    normalizedCol u = fun v ↦ (‖WithLp.toLp 2 u‖)⁻¹ * u v := by rfl

@[simp]
lemma normalizedCol_apply {n : ℕ} (u : Fin n → ℝ) (v : Fin n) :
    normalizedCol u v = (‖WithLp.toLp 2 u‖)⁻¹ * u v := by rfl

/-- Canonical population embedding `V_w = [ (ψ̃_i^{(j)})_w : τ_j κ_i ∈ B ]` (`eq:GiddyWisp`)
with unit-normalized columns. -/
noncomputable def populationEmbedding {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) {n : ℕ}
    (z : Fin n → M.X × Fin k) : Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)) :=
  let S := (M.finite_blockEigenvaluePair_mem h0).toFinset
  let e := S.equivFinOfCardEq (M.spectralCount_eq_card hB h0).symm
  fun v ↦ WithLp.toLp 2 fun r : Fin (M.spectralCount B) ↦
    let p := (e.symm r).1
    normalizedCol (rawPopulationCol M p.1 p.2 z) v

lemma populationEmbedding_def {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) {n : ℕ} (z : Fin n → M.X × Fin k) :
    populationEmbedding M hB h0 z =
      fun v ↦ WithLp.toLp 2 fun r : Fin (M.spectralCount B) ↦
        let e := (M.finite_blockEigenvaluePair_mem h0).toFinset.equivFinOfCardEq
          (M.spectralCount_eq_card hB h0).symm
        normalizedCol (rawPopulationCol M (e.symm r).1.1 (e.symm r).1.2 z) v := by rfl

lemma populationEmbedding_apply {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) {n : ℕ} (z : Fin n → M.X × Fin k)
    (v : Fin n) (r : Fin (M.spectralCount B)) :
    let e := (M.finite_blockEigenvaluePair_mem h0).toFinset.equivFinOfCardEq
      (M.spectralCount_eq_card hB h0).symm
    populationEmbedding M hB h0 z v r =
      normalizedCol (rawPopulationCol M (e.symm r).1.1 (e.symm r).1.2 z) v := by rfl

/-- Exact 1D limiting coordinate `(1 + x₀) · (1 if s = 0 else 2/3)` of `propRowsCounterModel`. -/
noncomputable def counterRawCoord (z : propRowsCounterModel.X × Fin 2) : ℝ :=
  (1 + z.1.1 0) * (if z.2 = 0 then (1 : ℝ) else 2 / 3)

lemma counterRawCoord_def (z : propRowsCounterModel.X × Fin 2) :
    counterRawCoord z = (1 + z.1.1 0) * (if z.2 = 0 then (1 : ℝ) else 2 / 3) := by rfl

@[simp]
lemma counterRawCoord_apply (x : propRowsCounterModel.X) (s : Fin 2) :
    counterRawCoord (x, s) = (1 + x.1 0) * (if s = 0 then (1 : ℝ) else 2 / 3) := by rfl

lemma counterRawCoord_mem (z : propRowsCounterModel.X × Fin 2) :
    counterRawCoord z ∈ Set.Icc (2 / 3 : ℝ) 2 := by
  have hx := mem_propRowsCounterModel_X z.1
  rw [counterRawCoord_def]
  have hs : z.2 = 0 ∨ z.2 = 1 := by
    cases z.2 with | mk v hv => interval_cases v <;> [left; right] <;> rfl
  rcases hs with h0 | h1
  · simp only [h0, ↓reduceIte, mul_one, Set.mem_Icc]
    constructor <;> linarith [hx.1, hx.2]
  · simp only [h1, one_ne_zero, ↓reduceIte, Set.mem_Icc]
    constructor <;> linarith [hx.1, hx.2]

/-- Sample-normalized 1D embedding built directly from `counterRawCoord`. -/
noncomputable def counterNormVec {n : ℕ} (z : Fin n → propRowsCounterModel.X × Fin 2) :
    Fin n → EuclideanSpace ℝ (Fin 1) :=
  fun v ↦ WithLp.toLp 2 fun _ ↦ normalizedCol (fun w ↦ counterRawCoord (z w)) v

lemma counterNormVec_def {n : ℕ} (z : Fin n → propRowsCounterModel.X × Fin 2) :
    counterNormVec z =
      fun v ↦ WithLp.toLp 2 fun _ ↦ normalizedCol (fun w ↦ counterRawCoord (z w)) v := by rfl

@[simp]
lemma counterNormVec_apply {n : ℕ} (z : Fin n → propRowsCounterModel.X × Fin 2)
    (v : Fin n) (r : Fin 1) :
    counterNormVec z v r = normalizedCol (fun w ↦ counterRawCoord (z w)) v := by rfl

private lemma norm_toLp_smul_eq {n : ℕ} (α : ℝ) (g : Fin n → ℝ) :
    ‖WithLp.toLp 2 (fun w ↦ α * g w)‖ = |α| * ‖WithLp.toLp 2 g‖ := by
  have h : WithLp.toLp 2 (fun w ↦ α * g w) = α • WithLp.toLp 2 g := by ext w; simp
  rw [h, norm_smul, Real.norm_eq_abs]

private lemma abs_normalizedCol_sub_of_mul {n : ℕ} {α : ℝ} (hα : α ≠ 0) (g : Fin n → ℝ)
    (v w : Fin n) :
    |normalizedCol (fun u ↦ α * g u) v - normalizedCol (fun u ↦ α * g u) w| =
      |normalizedCol g v - normalizedCol g w| := by
  simp only [normalizedCol_apply, norm_toLp_smul_eq]
  by_cases hg : ‖WithLp.toLp 2 g‖ = 0
  · simp [hg]
  · have hfrac : (|α| * ‖WithLp.toLp 2 g‖)⁻¹ * α = (α / |α|) * (‖WithLp.toLp 2 g‖)⁻¹ := by
      field_simp [abs_ne_zero.mpr hα, hg]
    calc |(|α| * ‖WithLp.toLp 2 g‖)⁻¹ * (α * g v) - (|α| * ‖WithLp.toLp 2 g‖)⁻¹ * (α * g w)|
        = |((|α| * ‖WithLp.toLp 2 g‖)⁻¹ * α) * (g v - g w)| := by ring_nf
      _ = |(α / |α|) * ((‖WithLp.toLp 2 g‖)⁻¹ * g v - (‖WithLp.toLp 2 g‖)⁻¹ * g w)| := by
          rw [hfrac]; ring_nf
      _ = |(α / |α|)| * |(‖WithLp.toLp 2 g‖)⁻¹ * g v - (‖WithLp.toLp 2 g‖)⁻¹ * g w| :=
          abs_mul _ _
      _ = |(‖WithLp.toLp 2 g‖)⁻¹ * g v - (‖WithLp.toLp 2 g‖)⁻¹ * g w| := by
          rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hα), one_mul]

private lemma norm_euclidean_fin1_sub {E : Fin 1 → ℝ} :
    ‖WithLp.toLp 2 E‖ = |E 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem norm_sub_eq_of_proportional_unit {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → propRowsCounterModel.X × Fin 2)
    (V : Fin n → EuclideanSpace ℝ (Fin 1)) (α : ℝ) (hα : α ≠ 0)
    (hprop : ∀ v : Fin n, V v 0 = α * counterRawCoord (z v))
    (hunit : ‖WithLp.toLp 2 (fun v : Fin n ↦ V v 0)‖ = 1) (v w : Fin n) :
    ‖V v - V w‖ = ‖counterNormVec z v - counterNormVec z w‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hg_pos : 0 < ‖WithLp.toLp 2 (fun u : Fin n ↦ counterRawCoord (z u))‖ := by
    have hsq : 0 < ‖WithLp.toLp 2 (fun u : Fin n ↦ counterRawCoord (z u))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hpos : (0 : ℝ) < ∑ _ : Fin n, (2 / 3 : ℝ) ^ 2 := by simp [hn_pos]
      refine lt_of_lt_of_le hpos (Finset.sum_le_sum fun u _ ↦ ?_)
      rw [Real.norm_eq_abs, sq_abs]
      have hc := (counterRawCoord_mem (z u)).1
      nlinarith
    by_contra hle
    have h0 : ‖WithLp.toLp 2 (fun u : Fin n ↦ counterRawCoord (z u))‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq; norm_num at hsq
  have hnorm_eq : 1 = |α| * ‖WithLp.toLp 2 (fun u : Fin n ↦ counterRawCoord (z u))‖ := by
    rw [← hunit, ← norm_toLp_smul_eq]
    congr 1; ext u; simp [hprop u]
  have hV_norm : ∀ u : Fin n, V u 0 - V w 0 =
      (α / |α|) * (normalizedCol (fun t ↦ counterRawCoord (z t)) u -
        normalizedCol (fun t ↦ counterRawCoord (z t)) w) := fun u ↦ by
    have hinv : (‖WithLp.toLp 2 (fun t : Fin n ↦ counterRawCoord (z t))‖)⁻¹ = |α| := by
      have h1 := congrArg Inv.inv hnorm_eq
      rw [inv_one] at h1
      have hne1 : |α| ≠ 0 := abs_ne_zero.mpr hα
      have hne2 : ‖WithLp.toLp 2 (fun t : Fin n ↦ counterRawCoord (z t))‖ ≠ 0 := hg_pos.ne'
      field_simp at h1 ⊢
      linarith
    rw [hprop u, hprop w, normalizedCol_apply, normalizedCol_apply, hinv]
    field_simp [abs_ne_zero.mpr hα]
  have hL : ‖V v - V w‖ = |V v 0 - V w 0| := by
    have heq : V v - V w = WithLp.toLp 2 (fun _ : Fin 1 ↦ V v 0 - V w 0) := by
      ext r; fin_cases r; simp
    rw [heq, norm_euclidean_fin1_sub]
  have hR : ‖counterNormVec z v - counterNormVec z w‖ =
      |normalizedCol (fun t ↦ counterRawCoord (z t)) v -
        normalizedCol (fun t ↦ counterRawCoord (z t)) w| := by
    have heq : counterNormVec z v - counterNormVec z w =
        WithLp.toLp 2 (fun _ : Fin 1 ↦
          normalizedCol (fun t ↦ counterRawCoord (z t)) v -
            normalizedCol (fun t ↦ counterRawCoord (z t)) w) := by
      ext r; fin_cases r; simp
    rw [heq, norm_euclidean_fin1_sub]
  rw [hL, hR, hV_norm v, abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr hα), one_mul]

theorem norm_sub_populationEmbedding_propRows {n : ℕ}
    (z : Fin n → propRowsCounterModel.X × Fin 2) (v w : Fin n) :
    ‖populationEmbedding propRowsCounterModel measurableSet_B_counter
        zero_notMem_closure_B_counter z v -
      populationEmbedding propRowsCounterModel measurableSet_B_counter
        zero_notMem_closure_B_counter z w‖ =
      ‖counterNormVec z v - counterNormVec z w‖ := by
  let S := (propRowsCounterModel.finite_blockEigenvaluePair_mem
    zero_notMem_closure_B_counter).toFinset
  let e := S.equivFinOfCardEq
    (propRowsCounterModel.spectralCount_eq_card measurableSet_B_counter
      zero_notMem_closure_B_counter).symm
  let r0 : Fin (propRowsCounterModel.spectralCount B_counter) :=
    ⟨0, by rw [propRowsCounterModel_spectralCount_B_counter]; decide⟩
  let p := (e.symm r0).1
  have hpB : propRowsCounterModel.blockEigenvaluePair p ∈ B_counter := by
    have hmem : (e.symm r0).1 ∈ S := (e.symm r0).2
    simpa [S, Set.Finite.mem_toFinset] using hmem
  obtain ⟨α, hα_ne, hprop⟩ := propRowsCounterModel_tensorEigenfunCont_eq_proportional hpB
  have hraw : rawPopulationCol propRowsCounterModel p.1 p.2 z =
      fun u ↦ α * counterRawCoord (z u) := by
    ext u
    rw [rawPopulationCol_apply, hprop (z u), counterRawCoord_def]
  have heq_diff :
      ∀ V₁ V₂ : EuclideanSpace ℝ (Fin (propRowsCounterModel.spectralCount B_counter)),
        ‖V₁ - V₂‖ = |V₁ r0 - V₂ r0| := fun V₁ V₂ ↦ by
    rw [EuclideanSpace.norm_eq]
    have hcard : propRowsCounterModel.spectralCount B_counter = 1 :=
      propRowsCounterModel_spectralCount_B_counter
    have hsum : ∑ r : Fin (propRowsCounterModel.spectralCount B_counter), ‖(V₁ - V₂) r‖ ^ 2 =
        ‖V₁ r0 - V₂ r0‖ ^ 2 := by
      have huniq : ∀ r : Fin (propRowsCounterModel.spectralCount B_counter), r = r0 := fun r ↦ by
        ext; have := r.2; omega
      rw [Finset.sum_eq_single r0]
      · simp
      · intro r _ hr; exact absurd (huniq r) hr
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hR : ‖counterNormVec z v - counterNormVec z w‖ =
      |normalizedCol (fun u ↦ counterRawCoord (z u)) v -
        normalizedCol (fun u ↦ counterRawCoord (z u)) w| := by
    have heq : counterNormVec z v - counterNormVec z w =
        WithLp.toLp 2 (fun _ : Fin 1 ↦
          normalizedCol (fun t ↦ counterRawCoord (z t)) v -
            normalizedCol (fun t ↦ counterRawCoord (z t)) w) := by
      ext r; fin_cases r; simp
    rw [heq, norm_euclidean_fin1_sub]
  rw [heq_diff, populationEmbedding_apply, populationEmbedding_apply]
  dsimp only [p] at hraw
  rw [hraw, abs_normalizedCol_sub_of_mul hα_ne, hR]

theorem norm_counterNormVec_sub_le_of_mem {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → propRowsCounterModel.X × Fin 2) {δ : ℝ} (hδ : 0 < δ) {v w : Fin n}
    (hv_lab : (z v).2 = 0) (hv_x : (z v).1.1 0 ≤ δ)
    (hw_lab : (z w).2 = 1) (hw_x : |(z w).1.1 0 - 1 / 2| ≤ δ) :
    ‖counterNormVec z v - counterNormVec z w‖ ≤ (3 * δ) / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let raw : Fin n → ℝ := fun u ↦ counterRawCoord (z u)
  have hnorm_ge : (2 / 3 : ℝ) * √(n : ℝ) ≤ ‖WithLp.toLp 2 raw‖ := by
    have hsq : ((2 / 3 : ℝ) * √(n : ℝ)) ^ 2 ≤ ‖WithLp.toLp 2 raw‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hn_pos.le]
      have hconst : ∑ _ : Fin n, (2 / 3 : ℝ) ^ 2 = (2 / 3 : ℝ) ^ 2 * n := by simp [mul_comm]
      rw [← hconst]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hu := (counterRawCoord_mem (z u)).1
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 raw), Real.sqrt_nonneg n]
  have hraw_diff : |raw v - raw w| ≤ 2 * δ := by
    have hv_nn : 0 ≤ (z v).1.1 0 := (mem_propRowsCounterModel_X (z v).1).1
    have hrv : raw v = 1 + (z v).1.1 0 := by simp [raw, counterRawCoord_def, hv_lab]
    have hrw : raw w = (1 + (z w).1.1 0) * (2 / 3) := by simp [raw, counterRawCoord_def, hw_lab]
    have hw_abs := abs_le.mp hw_x
    rw [hrv, hrw, abs_le]
    constructor <;> linarith
  have heq : counterNormVec z v - counterNormVec z w =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ normalizedCol raw v - normalizedCol raw w) := by
    ext r; fin_cases r; simp [raw]
  rw [heq, norm_euclidean_fin1_sub, normalizedCol_apply, normalizedCol_apply, ← mul_sub,
    abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
  have hinv_le : (‖WithLp.toLp 2 raw‖)⁻¹ ≤ ((2 / 3 : ℝ) * √(n : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hnorm_ge
  calc (‖WithLp.toLp 2 raw‖)⁻¹ * |raw v - raw w|
      ≤ ((2 / 3 : ℝ) * √(n : ℝ))⁻¹ * (2 * δ) :=
        mul_le_mul hinv_le hraw_diff (abs_nonneg _) (by positivity)
    _ = (3 * δ) / √(n : ℝ) := by
        have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp

/-! ### 2. Asymptotic Hitting Lemma and Literal Disproof of `lem: discontinuity2` -/

lemma aas_exists_mem_of_pos_measure {d k : ℕ} (M : MultiClusterModel d k)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    {E : Set (M.X × Fin k)} (hEm : MeasurableSet E)
    (hE_pos : 0 < M.latentClusterMeasure E) :
    Aas S.prob fun n ↦ {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E} := by
  have : IsProbabilityMeasure M.latentClusterMeasure :=
    M.isProbabilityMeasure_latentClusterMeasure
  have h_meas_set : ∀ n, MeasurableSet {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E} := fun n ↦ by
    have heq : {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E} =
        ⋃ v : Fin n, (fun ω ↦ S.Z n ω v) ⁻¹' E := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun v ↦
      hEm.preimage ((measurable_pi_apply v).comp (S.measurable_Z n))
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  refine Aas.of_compl_tendsto_zero h_meas_set ?_
  let I : M.X × Fin k → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hI_meas : Measurable I := measurable_const.indicator hEm
  have hI_mem : MemLp I 2 M.latentClusterMeasure :=
    MemLp.of_bound hI_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; by_cases hz : z ∈ E <;> simp [I, hz])
  let p : ℝ := M.latentClusterMeasure.real E
  have hp_pos : 0 < p := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top _ _)
  have hI_exp : M.latentClusterMeasure[I] = p := by
    simp [I, integral_indicator_const (1 : ℝ) hEm, p]
  have hI_var_le : variance I M.latentClusterMeasure ≤ 1 := by
    have hI_icc : ∀ᵐ z ∂M.latentClusterMeasure, I z ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ E <;> simp [I, hz]
    have hbd := ProbabilityTheory.variance_le_sub_mul_sub hI_icc hI_meas.aemeasurable
    have hp_le1 : p ≤ 1 :=
      (measureReal_mono (Set.subset_univ E) (μ := M.latentClusterMeasure)).trans_eq probReal_univ
    rw [hI_exp] at hbd
    nlinarith [hp_pos, hp_le1]
  have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * p ^ 2)) atTop (nhds 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hp_pos)
    exact tendsto_const_nhds.div_atTop hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have : IsProbabilityMeasure (S.prob n) := S.instProb n
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  let N : (Fin n → M.X × Fin k) → ℝ := ∑ v : Fin n, fun z ↦ I (z v)
  have hN_meas : Measurable N := by
    have heq : N = fun z : Fin n → M.X × Fin k ↦ ∑ v : Fin n, I (z v) := by
      ext z; simp [N]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun v _ ↦ hI_meas.comp (measurable_pi_apply v)
  have hN_mem : MemLp N 2 (latentClusterPiMeasure M n) :=
    MemLp.of_bound hN_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun z ↦ by
      have hsum : N z = ∑ v : Fin n, I (z v) := by simp [N]
      rw [hsum, Real.norm_eq_abs]
      calc |∑ v : Fin n, I (z v)| ≤ ∑ v : Fin n, |I (z v)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
            by_cases hv : z v ∈ E <;> simp [I, hv]
        _ = n := by simp)
  have hN_exp : (latentClusterPiMeasure M n)[N] = (n : ℝ) * p := by
    have hint : ∀ v : Fin n, Integrable (fun z : Fin n → M.X × Fin k ↦ I (z v))
        (latentClusterPiMeasure M n) := fun v ↦ by
      rw [latentClusterPiMeasure_def]
      exact (hI_mem.comp_measurePreserving (measurePreserving_eval _ v)).integrable one_le_two
    have hsum_eq : (latentClusterPiMeasure M n)[N] =
        ∫ z : Fin n → M.X × Fin k, ∑ v : Fin n, I (z v) ∂(latentClusterPiMeasure M n) := by
      simp [N]
    rw [hsum_eq, integral_finsetSum Finset.univ fun v _ ↦ hint v]
    have hcomp : ∀ v : Fin n,
        ∫ z : Fin n → M.X × Fin k, I (z v) ∂(latentClusterPiMeasure M n) = p := fun v ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ M.latentClusterMeasure) v
      rw [latentClusterPiMeasure_def,
        ← integral_map (measurable_pi_apply v).aemeasurable hI_meas.aestronglyMeasurable,
        hmp.map_eq]
      exact hI_exp
    simp [hcomp]
  have hN_var : variance N (latentClusterPiMeasure M n) ≤ n := by
    rw [show N = ∑ v : Fin n, fun z ↦ I (z v) from rfl, latentClusterPiMeasure_def,
      ProbabilityTheory.variance_sum_pi (fun _ ↦ hI_mem)]
    calc ∑ _ : Fin n, variance I M.latentClusterMeasure
        ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hI_var_le
      _ = n := by simp
  have hsub : {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E}ᶜ ⊆
      (S.Z n) ⁻¹' {z : Fin n → M.X × Fin k |
        (n : ℝ) * p ≤ |N z - (latentClusterPiMeasure M n)[N]|} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hω
    have hN0 : N (S.Z n ω) = 0 := by
      simp only [N, Finset.sum_apply]
      exact Finset.sum_eq_zero fun v _ ↦ Set.indicator_of_notMem (hω v) _
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hN0, hN_exp, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg hn_pos.le hp_pos.le), le_refl]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hN_mem (mul_pos hn_pos hp_pos)
  have hmeas_dev : MeasurableSet
      {z : Fin n → M.X × Fin k | (n : ℝ) * p ≤ |N z - (latentClusterPiMeasure M n)[N]|} :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp (hN_meas.sub measurable_const))
  have hpre_eq : (S.prob n) ((S.Z n) ⁻¹'
      {z : Fin n → M.X × Fin k | (n : ℝ) * p ≤ |N z - (latentClusterPiMeasure M n)[N]|}) =
      (latentClusterPiMeasure M n)
        {z : Fin n → M.X × Fin k | (n : ℝ) * p ≤ |N z - (latentClusterPiMeasure M n)[N]|} := by
    rw [← Measure.map_apply (S.measurable_Z n) hmeas_dev, S.map_Z_eq n]
  have hle1 : (S.prob n) {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E}ᶜ ≤
      ENNReal.ofReal (variance N (latentClusterPiMeasure M n) / ((n : ℝ) * p) ^ 2) :=
    (measure_mono hsub).trans (hpre_eq ▸ hcheb)
  have hle2 : (S.prob n).real {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E}ᶜ ≤
      variance N (latentClusterPiMeasure M n) / ((n : ℝ) * p) ^ 2 := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hle1).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)))
  calc (S.prob n).real {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E}ᶜ
      ≤ variance N (latentClusterPiMeasure M n) / ((n : ℝ) * p) ^ 2 := hle2
    _ ≤ (n : ℝ) / ((n : ℝ) * p) ^ 2 := div_le_div_of_nonneg_right hN_var (sq_nonneg _)
    _ = (1 : ℝ) / ((n : ℝ) * p ^ 2) := by field_simp [hn_pos.ne', hp_pos.ne']

theorem propRowsCounterModel_isSuperLogSparsity_one :
    IsSuperLogSparsity (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isSuperLogSparsity_iff, tendsto_atTop_atTop]
  intro C
  let N : ℕ := Nat.ceil (4 * max C 1 ^ 2) + 4
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * √(n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow]
      norm_num
    linarith
  have hC : 4 * max C 1 ^ 2 ≤ n := by
    have hle : 4 * max C 1 ^ 2 ≤ (Nat.ceil (4 * max C 1 ^ 2) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (4 * max C 1 ^ 2) : ℝ) ≤ n := by
      exact_mod_cast (by omega : Nat.ceil _ ≤ n)
    linarith
  have hsqrt_ge : 2 * max C 1 ≤ √(n : ℝ) := by
    have hsq : (2 * max C 1) ^ 2 ≤ √(n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; linarith
    nlinarith [le_max_right C 1]
  have hratio : C ≤ √(n : ℝ) / 2 := by linarith [le_max_left C 1]
  have hmain : √(n : ℝ) / 2 ≤ (n : ℝ) * 1 / Real.log (n : ℝ) := by
    rw [mul_one, le_div_iff₀ hlog_pos]
    calc √(n : ℝ) / 2 * Real.log (n : ℝ)
        ≤ √(n : ℝ) / 2 * (2 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = √(n : ℝ) ^ 2 := by ring
      _ = n := Real.sq_sqrt hn_pos.le
  exact hratio.trans hmain

theorem disproof_lem_discontinuity2_of_proportional
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (V : ∀ n : ℕ, (Fin n → propRowsCounterModel.X × Fin 2) → Fin n → EuclideanSpace ℝ (Fin 1))
    (hV : ∀ (n : ℕ), 1 ≤ n → ∀ (z : Fin n → propRowsCounterModel.X × Fin 2),
      ∃ α : ℝ, α ≠ 0 ∧
        (∀ v : Fin n, V n z v 0 = α * counterRawCoord (z v)) ∧
        ‖WithLp.toLp 2 (fun v : Fin n ↦ V n z v 0)‖ = 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n, S.label n v ω ≠ S.label n w ω →
      ε₀ / √(n : ℝ) < ‖V n (S.Z n ω) v - V n (S.Z n ω) w‖} := by
  intro hAas
  let δ : ℝ := min (ε₀ / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε₀ / 4 := min_le_left _ _
  let E₀ : Set (propRowsCounterModel.X × Fin 2) := {z | z.2 = 0 ∧ z.1.1 0 ∈ Set.Ioo 0 δ}
  let E₁ : Set (propRowsCounterModel.X × Fin 2) :=
    {z | z.2 = 1 ∧ z.1.1 0 ∈ Set.Ioo (1 / 2 - δ) (1 / 2 + δ)}
  have hm_coord : Measurable fun z : propRowsCounterModel.X × Fin 2 ↦ z.1.1 0 :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).comp continuous_fst |>.measurable
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_Ioo.preimage hm_coord)
  have hE₁_meas : MeasurableSet E₁ :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_Ioo.preimage hm_coord)
  have hA₀ := aas_exists_mem_of_pos_measure propRowsCounterModel S hE₀_meas
    (propRowsCounterModel_latentClusterMeasure_prod_Ioo_pos 0 le_rfl (by linarith) hδ_pos)
  have hA₁ := aas_exists_mem_of_pos_measure propRowsCounterModel S hE₁_meas
    (propRowsCounterModel_latentClusterMeasure_prod_Ioo_pos 1 (by linarith) (by linarith)
      (by linarith))
  have hE₀_set_meas : ∀ n, MeasurableSet {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E₀} := fun n ↦ by
    have heq : {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E₀} =
        ⋃ v : Fin n, (fun ω ↦ S.Z n ω v) ⁻¹' E₀ := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun v ↦
      hE₀_meas.preimage ((measurable_pi_apply v).comp (S.measurable_Z n))
  have hE₁_set_meas : ∀ n, MeasurableSet {ω : Ω n | ∃ w : Fin n, S.Z n ω w ∈ E₁} := fun n ↦ by
    have heq : {ω : Ω n | ∃ w : Fin n, S.Z n ω w ∈ E₁} =
        ⋃ w : Fin n, (fun ω ↦ S.Z n ω w) ⁻¹' E₁ := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun w ↦
      hE₁_meas.preimage ((measurable_pi_apply w).comp (S.measurable_Z n))
  let Good : ∀ n, Set (Ω n) := fun n ↦
    {ω : Ω n | ∃ v : Fin n, S.Z n ω v ∈ E₀} ∩ {ω : Ω n | ∃ w : Fin n, S.Z n ω w ∈ E₁}
  have hGood_meas : ∀ n, MeasurableSet (Good n) := fun n ↦
    (hE₀_set_meas n).inter (hE₁_set_meas n)
  have hGood : Aas S.prob Good := by
    have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
    exact hA₀.inter hA₁ hE₁_set_meas
  let Claim : ∀ n, Set (Ω n) := fun n ↦
    {ω : Ω n | ∀ v w : Fin n, S.label n v ω ≠ S.label n w ω →
      ε₀ / √(n : ℝ) < ‖V n (S.Z n ω) v - V n (S.Z n ω) w‖}
  have hsub_compl : ∀ᶠ n : ℕ in atTop, Claim n ⊆ (Good n)ᶜ := by
    filter_upwards [eventually_ge_atTop 1] with n hn ω hclaim ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    have hne : S.label n v ω ≠ S.label n w ω := by
      have hlv : S.label n v ω = 0 := by simpa using hv.1
      have hlw : S.label n w ω = 1 := by simpa using hw.1
      rw [hlv, hlw]; decide
    have hgt := hclaim v w hne
    obtain ⟨α, hα, hprop, hunit⟩ := hV n hn (S.Z n ω)
    have heq_norm := norm_sub_eq_of_proportional_unit hn (S.Z n ω) (V n (S.Z n ω)) α hα
      hprop hunit v w
    have hle := norm_counterNormVec_sub_le_of_mem hn (S.Z n ω) hδ_pos hv.1 hv.2.2.le
      hw.1 (abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hlt : (3 * δ) / √(n : ℝ) < ε₀ / √(n : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hsqrt_pos
    linarith
  have htend_compl : Tendsto (fun n ↦ (S.prob n).real (Good n)ᶜ) atTop (nhds 0) := by
    have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
    exact hGood.compl_tendsto_zero hGood_meas
  have htend0 : Tendsto (fun n ↦ (S.prob n).real (Claim n)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_compl
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hsub_compl] with n hn
    have : IsProbabilityMeasure (S.prob n) := S.instProb n
    exact measureReal_mono hn
  exact zero_ne_one (tendsto_nhds_unique htend0 (aas_iff.mp hAas))

theorem disproof_lem_discontinuity2_counterNormVec
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n, S.label n v ω ≠ S.label n w ω →
      ε₀ / √(n : ℝ) < ‖counterNormVec (S.Z n ω) v - counterNormVec (S.Z n ω) w‖} := by
  refine disproof_lem_discontinuity2_of_proportional S (fun _ z ↦ counterNormVec z) ?_ hε₀
  intro n hn z
  have hn_pos : (0 : ℝ) < n := by positivity
  let raw : Fin n → ℝ := fun u ↦ counterRawCoord (z u)
  have hraw_pos : 0 < ‖WithLp.toLp 2 raw‖ := by
    have hsq : 0 < ‖WithLp.toLp 2 raw‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine lt_of_lt_of_le (by simp [hn_pos] : (0 : ℝ) < ∑ _ : Fin n, (2 / 3 : ℝ) ^ 2)
        (Finset.sum_le_sum fun u _ ↦ ?_)
      rw [Real.norm_eq_abs, sq_abs]
      have hu := (counterRawCoord_mem (z u)).1
      nlinarith
    by_contra hle
    have h0 : ‖WithLp.toLp 2 raw‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq; norm_num at hsq
  refine ⟨(‖WithLp.toLp 2 raw‖)⁻¹, inv_ne_zero hraw_pos.ne', fun v ↦ rfl, ?_⟩
  have heq : WithLp.toLp 2 (fun v : Fin n ↦ counterNormVec z v 0) =
      (‖WithLp.toLp 2 raw‖)⁻¹ • WithLp.toLp 2 raw := by
    ext v; simp [raw]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hraw_pos.ne']

/-- Literal disproof of Lemma `lem: discontinuity2` (Appendix A): for every `ε₀ > 0`, the
canonical 1D population embedding `populationEmbedding` on `propRowsCounterModel` and
`B_counter = (1/4, 1)` fails `‖V_v - V_w‖ > ε₀ / √n` for `σ_v ≠ σ_w` asymptotically almost
surely. -/
theorem disproof_lem_discontinuity2
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n, S.label n v ω ≠ S.label n w ω →
      ε₀ / √(n : ℝ) <
        ‖populationEmbedding propRowsCounterModel measurableSet_B_counter
          zero_notMem_closure_B_counter (S.Z n ω) v -
          populationEmbedding propRowsCounterModel measurableSet_B_counter
          zero_notMem_closure_B_counter (S.Z n ω) w‖} := by
  intro hAas
  rw [aas_iff] at hAas
  refine disproof_lem_discontinuity2_counterNormVec S hε₀ (aas_iff.mpr (hAas.congr fun n ↦ ?_))
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun v w ↦ imp_congr_right fun _ ↦ ?_
  rw [norm_sub_populationEmbedding_propRows]

/-- Canonical dense sample (`ρ_n ≡ 1`) specialization of `disproof_lem_discontinuity2`. -/
theorem disproof_lem_discontinuity2_canonical {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let S := canonicalSample propRowsCounterModel (fun _ : ℕ ↦ (1 : ℝ))
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    ¬ Aas S.prob fun n ↦ {ω | ∀ v w : Fin n, S.label n v ω ≠ S.label n w ω →
      ε₀ / √(n : ℝ) <
        ‖populationEmbedding propRowsCounterModel measurableSet_B_counter
          zero_notMem_closure_B_counter (S.Z n ω) v -
          populationEmbedding propRowsCounterModel measurableSet_B_counter
          zero_notMem_closure_B_counter (S.Z n ω) w‖} :=
  disproof_lem_discontinuity2 _ hε₀

end Papers.arxiv_2608_11321
