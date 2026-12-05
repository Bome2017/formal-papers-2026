module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Papers.arxiv_2607_12459.Model

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Distributions.Stable.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Invariant Connection Functions and Weight Laws

This module formalizes the three invariance lemmas of `arXiv:2607.12459v1`
(`RIHRG-final-14072026.tex`, Sections 1.3 and 3.1):

1. `leminv`: the multiplicative-linear intensity pair `g_δ^{≠}(x, y) = δ x y` and
   `g_η^{=}(x) = η x` (`δ > 0`, `η ≥ 0`) is invariant under weight addition in greedy
   aggregation.
2. `lemstable`: for `γ ∈ (0, 1)`, the standard positive `γ`-stable weight law
   `stdPosStableMeasure γ = stableSubMeasure (2 * γ) 1` satisfies
   `E[exp (-λ Y)] = exp (-λ ^ γ)` (`λ ≥ 0`), `m ^ (-1/γ) ∑_{i=1}^m Y_i =^d Y_1`, and annealed
   invariance of the loopy random graph ensemble under greedy aggregation and rescaling.
3. `lemER`: deterministic constant weights `w > 0` are invariant under averaging by `m⁻¹`, yielding
   the two-parameter homogeneous Erdős–Rényi attractor with
   `p^{≠} = 1 - exp (-δ w ^ 2)` and `p^{=} = 1 - exp (-(δ w ^ 2 + η w) / 2)`.

## Main declarations

* `Papers.arxiv_2607_12459.invEdgeIntensity`, `Papers.arxiv_2607_12459.invLoopIntensity`:
  invariant intensities `g_δ^{≠}` and `g_η^{=}`.
* `Papers.arxiv_2607_12459.blockWeightSum`: aggregated block weight `∑_{i ∈ π⁻¹(I)} x_i`.
* `Papers.arxiv_2607_12459.leminv_greedyRenorm`,
  `Papers.arxiv_2607_12459.leminv_greedyRenormIter`: intensity and graph-measure invariance
  under greedy aggregation (`leminv`).
* `Papers.arxiv_2607_12459.stdPosStableMeasure`,
  `Papers.arxiv_2607_12459.laplace_stdPosStableMeasure`,
  `Papers.arxiv_2607_12459.stdPosStableMeasure_map_sum_rescale`,
  `Papers.arxiv_2607_12459.annealedLoopyGraphMeasure`,
  `Papers.arxiv_2607_12459.lemstable_annealed_invariance`,
  `Papers.arxiv_2607_12459.lemstable_annealed_invariance_iter`: standard positive `γ`-stable law,
  sum-rescaling invariance, and single-step and `ℓ`-step annealed graph invariance (`lemstable`).
* `Papers.arxiv_2607_12459.lemER_weight_avg`,
  `Papers.arxiv_2607_12459.lemER_homogeneousGraphMeasure`,
  `Papers.arxiv_2607_12459.lemER_greedyRenorm_invariance`: deterministic weight invariance and
  homogeneous Erdős–Rényi fixed point (`lemER`).

## Source correspondence

* `RIHRG-final-14072026.tex` Lemmas `leminv` (L228–235, L803–824), `lemstable` (L240–255,
  L826–841), and `lemER` (L259–270, L843–853).

## Formalization Notes

None (in Section 1.3 L265, `g^{=}_η(x, x) = η x` is a minor notation slip for `g^{=}_η(x) = η x`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

/-! ### Invariant connection intensities (`leminv`) -/

section InvariantIntensities

/-- Invariant edge intensity `g_δ^{≠}(x, y) = δ * x * y`. -/
def invEdgeIntensity (δ x y : ℝ) : ℝ := δ * x * y

/-- Definitional unfolding of `invEdgeIntensity`. -/
lemma invEdgeIntensity_def (δ x y : ℝ) : invEdgeIntensity δ x y = δ * x * y := (rfl)

/-- Symmetry of `invEdgeIntensity δ`. -/
lemma invEdgeIntensity_symm (δ x y : ℝ) : invEdgeIntensity δ x y = invEdgeIntensity δ y x := by
  simp only [invEdgeIntensity_def]; ring

/-- Nonnegativity of `invEdgeIntensity δ` on `[0, ∞)` when `0 ≤ δ`. -/
lemma invEdgeIntensity_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ invEdgeIntensity δ x y := by
  rw [invEdgeIntensity_def]; positivity

/-- Invariant self-loop intensity `g_η^{=}(x) = η * x`. -/
def invLoopIntensity (η x : ℝ) : ℝ := η * x

/-- Definitional unfolding of `invLoopIntensity`. -/
lemma invLoopIntensity_def (η x : ℝ) : invLoopIntensity η x = η * x := (rfl)

/-- Nonnegativity of `invLoopIntensity η` on `[0, ∞)` when `0 ≤ η`. -/
lemma invLoopIntensity_nonneg {η : ℝ} (hη : 0 ≤ η) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ invLoopIntensity η x := by
  rw [invLoopIntensity_def]; positivity

/-- Aggregated block weight `x̄_I = ∑_{i ∈ π⁻¹(I)} x_i` under partition `π : V → W`. -/
def blockWeightSum {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (x : V → ℝ) (I : W) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun v ↦ π v = I), x i

/-- Definitional unfolding of `blockWeightSum`. -/
lemma blockWeightSum_def {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (x : V → ℝ) (I : W) :
    blockWeightSum π x I = ∑ i ∈ Finset.univ.filter (fun v ↦ π v = I), x i := (rfl)

/-- Nonnegativity of `blockWeightSum` when all microscopic weights are nonnegative. -/
lemma blockWeightSum_nonneg {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (I : W) :
    0 ≤ blockWeightSum π x I :=
  Finset.sum_nonneg fun i _ ↦ hx i

/-- Intensity factorization for `invEdgeIntensity δ` under block aggregation (`leminv`). -/
lemma renormEdgeIntensity_inv {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (δ : ℝ) (x : V → ℝ) (I J : W) :
    renormEdgeIntensity π (invEdgeIntensity δ) x I J =
      invEdgeIntensity δ (blockWeightSum π x I) (blockWeightSum π x J) := by
  rw [renormEdgeIntensity_def, invEdgeIntensity_def, blockWeightSum_def, blockWeightSum_def]
  simp only [invEdgeIntensity_def, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Intensity additivity for `invLoopIntensity η` under block aggregation (`leminv`). -/
lemma renormLoopIntensity_inv {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (η : ℝ) (x : V → ℝ) (I : W) :
    renormLoopIntensity π (invLoopIntensity η) x I =
      invLoopIntensity η (blockWeightSum π x I) := by
  rw [renormLoopIntensity_def, invLoopIntensity_def, blockWeightSum_def]
  simp only [invLoopIntensity_def, ← Finset.mul_sum]

/-- Connection probabilities for `(invEdgeIntensity (c ^ 2 * δ), invLoopIntensity (c * η))`
equal those for `(invEdgeIntensity δ, invLoopIntensity η)` evaluated on rescaled weights `c * x`. -/
lemma connProbOfIntensity_inv_rescale {V : Type*} (δ η c : ℝ) (x : V → ℝ) :
    connProbOfIntensity (invEdgeIntensity (c ^ 2 * δ))
        (invEdgeIntensity_symm (c ^ 2 * δ)) (invLoopIntensity (c * η)) x =
      connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
        (invLoopIntensity η) (fun v ↦ c * x v) := by
  funext e
  rw [connProbOfIntensity_def, connProbOfIntensity_def]
  congr 1
  induction e using Sym2.ind with | _ u v =>
  classical
  simp only [pairIntensity_mk, invEdgeIntensity_def, invLoopIntensity_def]
  split_ifs <;> ring

/-- **Lemma `leminv` (single-step)**: under greedy aggregation along `π : V → W`, the loopy random
graph with connection functions `g_δ^{≠}(x, y) = δ x y` and `g_η^{=}(x) = η x` transforms into
the loopy random graph on `W` with the same connection functions and aggregated weights
`blockWeightSum π x`. -/
theorem leminv_greedyRenorm {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (π : V → W) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (loopyGraphMeasure V (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
        (invLoopIntensity η) x)).map (greedyRenorm π) =
      loopyGraphMeasure W (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
        (invLoopIntensity η) (blockWeightSum π x)) := by
  rw [map_greedyRenorm_connProbOfIntensity π (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
    (invLoopIntensity η) (fun _ _ ↦ invEdgeIntensity_nonneg hδ)
    (fun _ ↦ invLoopIntensity_nonneg hη) hx]
  congr 1
  funext e'
  induction e' using Sym2.ind with | _ I J =>
  by_cases hIJ : I = J
  · subst hIJ
    rw [renormConnProb_diag, connProbOfIntensity_def, pairIntensity_diag,
      renormEdgeIntensity_inv, renormLoopIntensity_inv]
  · rw [renormConnProb_mk_of_ne _ _ _ _ _ hIJ, connProbOfIntensity_def,
      pairIntensity_mk_of_ne _ _ _ _ hIJ, renormEdgeIntensity_inv]

/-- **Lemma `leminv` (iterated)**: `ℓ`-fold greedy renormalisation on `Fin (m ^ L)` preserves the
invariant connection family `(invEdgeIntensity δ, invLoopIntensity η)` with block-summed weights. -/
theorem leminv_greedyRenormIter (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) {x : Fin (m ^ L) → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (loopyGraphMeasure (Fin (m ^ L)) (connProbOfIntensity (invEdgeIntensity δ)
        (invEdgeIntensity_symm δ) (invLoopIntensity η) x)).map
        (greedyRenormIter m L ℓ hℓ hm) =
      loopyGraphMeasure (Fin (m ^ (L - ℓ))) (connProbOfIntensity (invEdgeIntensity δ)
        (invEdgeIntensity_symm δ) (invLoopIntensity η)
        (blockWeightSum (blockAgg m L ℓ hℓ hm) x)) := by
  rw [show greedyRenormIter m L ℓ hℓ hm = greedyRenorm (blockAgg m L ℓ hℓ hm) from
    funext (greedyRenormIter_def m L ℓ hℓ hm)]
  exact leminv_greedyRenorm (blockAgg m L ℓ hℓ hm) hδ hη hx

end InvariantIntensities

/-! ### Standard positive `γ`-stable weights (`lemstable`) -/

section StableInvariance

/-- Canonical standard positive `γ`-stable probability measure on `ℝ` (for `γ ∈ (0, 1)`), realized
as `stableSubMeasure (2 * γ) 1` with Laplace transform `E[exp (-λ Y)] = exp (-λ ^ γ)`. -/
def stdPosStableMeasure (γ : ℝ) : Measure ℝ :=
  stableSubMeasure (2 * γ) 1

/-- Definitional unfolding of `stdPosStableMeasure`. -/
lemma stdPosStableMeasure_def (γ : ℝ) : stdPosStableMeasure γ = stableSubMeasure (2 * γ) 1 :=
  (rfl)

/-- `stdPosStableMeasure γ` is a probability measure for `γ ∈ (0, 1)`. -/
lemma isProbabilityMeasure_stdPosStableMeasure {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsProbabilityMeasure (stdPosStableMeasure γ) := by
  rw [stdPosStableMeasure_def]
  exact isProbabilityMeasure_stableSubMeasure (by linarith) (by linarith) 1

/-- `stdPosStableMeasure γ` puts zero measure on `(-∞, 0)`. -/
lemma stdPosStableMeasure_Iio_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    stdPosStableMeasure γ (Set.Iio 0) = 0 := by
  rw [stdPosStableMeasure_def]
  exact stableSubMeasure_Iio_zero (by linarith) (by linarith) 1

/-- `stdPosStableMeasure γ` has no atom at `0` (in fact it is atomless). -/
lemma stdPosStableMeasure_singleton_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    stdPosStableMeasure γ {0} = 0 := by
  rw [stdPosStableMeasure_def, stableSubMeasure_def]
  exact TauCeti.Probability.stableMeasure_singleton
    (stableSubScale_pos (α := 2 * γ) (by linarith) (by linarith) one_pos) 0

/-- A random variable distributed according to `stdPosStableMeasure γ` is strictly positive a.s. -/
lemma ae_pos_stdPosStableMeasure {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᵐ y ∂stdPosStableMeasure γ, 0 < y := by
  have hle : ∀ᵐ y ∂stdPosStableMeasure γ, 0 ≤ y := by
    rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext a; simp]
    exact stdPosStableMeasure_Iio_zero hγ0 hγ1
  have hne : ∀ᵐ y ∂stdPosStableMeasure γ, y ≠ 0 := by
    rw [ae_iff, show {a : ℝ | ¬ a ≠ 0} = {0} by ext a; simp]
    exact stdPosStableMeasure_singleton_zero hγ0 hγ1
  filter_upwards [hle, hne] with y hy hny
  exact lt_of_le_of_ne hy hny.symm

/-- Laplace transform of `stdPosStableMeasure γ` for `γ ∈ (0, 1)` and `0 ≤ lam`:
`∫ y, exp (-lam * y) ∂stdPosStableMeasure γ = exp (-lam ^ γ)`. -/
theorem laplace_stdPosStableMeasure {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) :
    ∫ y, Real.exp (-(lam * y)) ∂stdPosStableMeasure γ = Real.exp (-(lam ^ γ)) := by
  rw [stdPosStableMeasure_def,
    integral_stableSubMeasure_eq_setIntegral (by linarith) (by linarith) one_pos]
  have hlap := laplace_stableSubDensity (α := 2 * γ) (t := 1) (u := lam)
    (by linarith) (by linarith) one_pos hlam
  simpa only [one_mul, show (2 * γ) / 2 = γ by ring] using hlap

private lemma convolutionPower_stableSubMeasure_one {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∀ k : ℕ, (stableSubMeasure α 1).convolutionPower k = stableSubMeasure α k
  | 0 => by simp [Measure.convolutionPower_zero, stableSubMeasure_zero hα0 hα2]
  | k + 1 => by
      rw [Measure.convolutionPower_succ, convolutionPower_stableSubMeasure_one hα0 hα2 k,
        stableSubMeasure_conv hα0 hα2 (Nat.cast_nonneg k) zero_le_one, Nat.cast_add, Nat.cast_one]

/-- **Lemma `lemstable` (weight invariance)**: for `γ ∈ (0, 1)` and `m ≥ 1`, if `Y_1, …, Y_m` are
i.i.d. `stdPosStableMeasure γ`, then `m ^ (-1/γ) ∑_{i=1}^m Y_i` has distribution
`stdPosStableMeasure γ`. -/
theorem stdPosStableMeasure_map_sum_rescale {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦ stdPosStableMeasure γ).map
        (fun y ↦ (m : ℝ) ^ (-(1 / γ)) * ∑ i, y i) =
      stdPosStableMeasure γ := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdecomp : (Measure.pi fun _ : Fin m ↦ stdPosStableMeasure γ).map
        (fun y ↦ (m : ℝ) ^ (-(1 / γ)) * ∑ i, y i) =
      ((Measure.pi fun _ : Fin m ↦ stdPosStableMeasure γ).map (fun y ↦ ∑ i, y i)).map
        (fun z ↦ (m : ℝ) ^ (-(1 / γ)) * z) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hdecomp, Measure.map_sum_pi_eq_convolutionPower, Fintype.card_fin, stdPosStableMeasure_def,
    convolutionPower_stableSubMeasure_one (by linarith) (by linarith) m,
    ← stableSubMeasure_map_scale (by linarith) (by linarith) hm_pos,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun z : ℝ ↦ (m : ℝ) ^ (-(1 / γ)) * z) ∘
      fun s : ℝ ↦ (m : ℝ) ^ (2 / (2 * γ)) * s) = id := by
    funext s
    simp only [Function.comp_apply, id_eq, ← mul_assoc, ← Real.rpow_add hm_pos]
    have hexp : -(1 / γ) + 2 / (2 * γ) = 0 := by field_simp [hγ0.ne']; ring
    rw [hexp, Real.rpow_zero, one_mul]
  rw [hcomp, Measure.map_id]

/-- Annealed loopy random graph probability measure with i.i.d. weights distributed according to `μ`
and connection functions `(gNeq, gEq)`. -/
def annealedLoopyGraphMeasure (V : Type*) [Fintype V] (μ : Measure ℝ)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) :
    Measure (Sym2 V → Bool) :=
  (Measure.pi fun _ : V ↦ μ).bind
    fun x ↦ loopyGraphMeasure V (connProbOfIntensity gNeq hsym gEq x)

/-- Definitional unfolding of `annealedLoopyGraphMeasure`. -/
lemma annealedLoopyGraphMeasure_def (V : Type*) [Fintype V] (μ : Measure ℝ)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) :
    annealedLoopyGraphMeasure V μ gNeq hsym gEq =
      (Measure.pi fun _ : V ↦ μ).bind
        fun x ↦ loopyGraphMeasure V (connProbOfIntensity gNeq hsym gEq x) := (rfl)

/-- Measurability of `loopyGraphMeasure V` in its connection-probability parameter. -/
lemma measurable_loopyGraphMeasure (V : Type*) [Fintype V] :
    Measurable (loopyGraphMeasure V) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro s _
  have hsum : (fun p : Sym2 V → unitInterval ↦ loopyGraphMeasure V p s) =
      fun p ↦ ∑ G ∈ Finset.univ.filter (· ∈ s), loopyGraphMeasure V p {G} := by
    funext p
    have hunion : s = ⋃ G ∈ Finset.univ.filter (· ∈ s), ({G} : Set (Sym2 V → Bool)) := by
      ext G; simp
    conv_lhs => rw [hunion]
    rw [measure_biUnion_finset (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G)]
  rw [hsum]
  refine Finset.measurable_sum _ fun G _ ↦ ?_
  have hsing : (fun p : Sym2 V → unitInterval ↦ loopyGraphMeasure V p {G}) =
      fun p ↦ ∏ e : Sym2 V, ENNReal.ofReal (if G e then (p e : ℝ) else 1 - (p e : ℝ)) := by
    funext p; exact loopyGraphMeasure_singleton V p G
  rw [hsing]
  refine Finset.measurable_prod _ fun e _ ↦ ENNReal.measurable_ofReal.comp ?_
  cases G e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact measurable_const.sub (measurable_subtype_coe.comp (measurable_pi_apply e))
  · simp only [↓reduceIte]
    exact measurable_subtype_coe.comp (measurable_pi_apply e)

/-- Measurability of `connProbOfIntensity` in the vertex-weight vector `x : V → ℝ`. -/
lemma measurable_connProbOfIntensity {V : Type*}
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ)
    (hgNeq : Measurable (Function.uncurry gNeq)) (hgEq : Measurable gEq) :
    Measurable (connProbOfIntensity (V := V) gNeq hsym gEq) := by
  classical
  refine measurable_pi_iff.mpr fun e ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hexp : Measurable expConnProb := by
    refine Measurable.subtype_mk ?_
    have hfun : (fun r : ℝ ↦ (expConnProb r : ℝ)) = fun r ↦ 1 - Real.exp (-max r 0) := by
      funext r; simp [expConnProb_def]
    rw [hfun]
    exact measurable_const.sub (Real.measurable_exp.comp
      ((measurable_id.max measurable_const).neg))
  have hcp : (fun x : V → ℝ ↦ connProbOfIntensity gNeq hsym gEq x s(u, v)) =
      fun x ↦ expConnProb (pairIntensity gNeq hsym gEq x s(u, v)) := by
    funext x; rw [connProbOfIntensity_def]
  rw [hcp]
  refine hexp.comp ?_
  simp only [pairIntensity_mk]
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte]
    have hdiag : Measurable (fun x : V → ℝ ↦ gNeq (x v) (x v)) := by
      change Measurable (Function.uncurry gNeq ∘ fun x : V → ℝ ↦ (x v, x v))
      exact hgNeq.comp ((measurable_pi_apply v).prodMk (measurable_pi_apply v))
    exact (hdiag.add (hgEq.comp (measurable_pi_apply v))).div_const 2
  · simp only [huv, ↓reduceIte]
    change Measurable (Function.uncurry gNeq ∘ fun x : V → ℝ ↦ (x u, x v))
    exact hgNeq.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

private lemma map_blockWeightSum_pi {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (π : V → W) {m : ℕ}
    (hcard : ∀ I : W, (Finset.univ.filter (fun v : V ↦ π v = I)).card = m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (hsingle : (Measure.pi fun _ : Fin m ↦ μ).map (fun y ↦ c * ∑ j, y j) = μ) :
    (Measure.pi fun _ : V ↦ μ).map (fun x I ↦ c * blockWeightSum π x I) =
      Measure.pi fun _ : W ↦ μ := by
  classical
  let equivFib (I : W) : {v : V // π v = I} ≃ Fin m := by
    have hfin : Fintype.card {v : V // π v = I} = m := by
      rw [Fintype.card_subtype]; exact hcard I
    exact Fintype.equivFinOfCardEq hfin
  let eV : (Σ I : W, Fin m) ≃ V :=
    (Equiv.sigmaCongrRight fun I ↦ (equivFib I).symm).trans (Equiv.sigmaFiberEquiv π)
  let Φ : (V → ℝ) ≃ᵐ (∀ I : W, Fin m → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : W, Fin m ↦ ℝ) eV.symm).trans
      (MeasurableEquiv.piCurry fun _ _ ↦ ℝ)
  have hΦ_mp : MeasurePreserving Φ (Measure.pi fun _ : V ↦ μ)
      (Measure.pi fun _ : W ↦ Measure.pi fun _ : Fin m ↦ μ) :=
    (TauCeti.measurePreserving_piCurry (fun (_ : W) (_ : Fin m) ↦ μ)).comp
      (measurePreserving_piCongrLeft (fun _ : Σ _ : W, Fin m ↦ μ) eV.symm)
  have hsum_eq : (fun x : V → ℝ ↦ fun I : W ↦ c * blockWeightSum π x I) =
      (fun z : (∀ I : W, Fin m → ℝ) ↦ fun I : W ↦ c * ∑ j : Fin m, z I j) ∘ Φ := by
    funext x I
    simp only [Function.comp_apply, blockWeightSum_def]
    congr 1
    refine (Finset.sum_bij (fun (j : Fin m) _ ↦ ((equivFib I).symm j).1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((equivFib I).symm j).2⟩)
      (fun j₁ _ j₂ _ h ↦ (equivFib I).symm.injective (Subtype.ext h))
      (fun v hv ↦ ⟨equivFib I ⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, by simp⟩)
      fun j _ ↦ ?_).symm
    simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCurry, Sigma.curry,
      MeasurableEquiv.coe_piCongrLeft]
    rw [← eV.symm_apply_apply ⟨I, j⟩, Equiv.piCongrLeft_apply_apply]
    rfl
  have hinner : Measurable (fun y : Fin m → ℝ ↦ c * ∑ j : Fin m, y j) := by fun_prop
  have houter : Measurable (fun z : (∀ I : W, Fin m → ℝ) ↦ fun I : W ↦ c * ∑ j : Fin m, z I j) :=
    measurable_pi_iff.mpr fun I ↦ hinner.comp (measurable_pi_apply I)
  rw [hsum_eq, ← Measure.map_map houter Φ.measurable, hΦ_mp.map_eq,
    Measure.pi_map_pi fun _ ↦ hinner.aemeasurable]
  congr 1; funext I; exact hsingle

/-- **Lemma `lemstable` (`ℓ`-step annealed graph-law invariance)**: for `γ ∈ (0, 1)`, `δ ≥ 0`,
`η ≥ 0`, `m ≥ 2`, and `ℓ ≤ L`, starting with i.i.d. `stdPosStableMeasure γ` weights on
`Fin (m ^ L)` and diluted invariant connection functions `((m ^ ℓ) ^ (-(2 / γ)) * δ) x y` and
`((m ^ ℓ) ^ (-(1 / γ)) * η) x`, `ℓ`-step greedy aggregation produces the exact annealed stable-law
loopy graph measure on `Fin (m ^ (L - ℓ))` with `(δ, η)`. -/
theorem lemstable_annealed_invariance_iter (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) {γ δ η : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    (annealedLoopyGraphMeasure (Fin (m ^ L)) (stdPosStableMeasure γ)
        (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * δ))
        (invEdgeIntensity_symm (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * δ))
        (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * η))).map
        (greedyRenormIter m L ℓ hℓ hm) =
      annealedLoopyGraphMeasure (Fin (m ^ (L - ℓ))) (stdPosStableMeasure γ)
        (invEdgeIntensity δ) (invEdgeIntensity_symm δ) (invLoopIntensity η) := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  have hm_pos : 0 < m ^ ℓ := pow_pos (by omega) ℓ
  have hmR : (0 : ℝ) < (m ^ ℓ : ℕ) := Nat.cast_pos.mpr hm_pos
  let c : ℝ := ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ))
  have hc_sq : c ^ 2 = ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]
    congr 1; ring
  let π := blockAgg m L ℓ hℓ hm
  let V₁ := Fin (m ^ L)
  let V₀ := Fin (m ^ (L - ℓ))
  have hgNeq : Measurable (Function.uncurry
      (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * δ))) := by
    unfold Function.uncurry invEdgeIntensity; fun_prop
  have hgEq : Measurable (invLoopIntensity (c * η)) := by
    unfold invLoopIntensity; fun_prop
  have hmeas_K₁ : Measurable (fun x : V₁ → ℝ ↦ loopyGraphMeasure V₁
      (connProbOfIntensity (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * δ))
        (invEdgeIntensity_symm _) (invLoopIntensity (c * η)) x)) :=
    (measurable_loopyGraphMeasure V₁).comp
      (measurable_connProbOfIntensity _ _ _ hgNeq hgEq)
  have hgNeq0 : Measurable (Function.uncurry (invEdgeIntensity δ)) := by
    unfold Function.uncurry invEdgeIntensity; fun_prop
  have hgEq0 : Measurable (invLoopIntensity η) := by
    unfold invLoopIntensity; fun_prop
  have hmeas_K₀ : Measurable (fun y : V₀ → ℝ ↦ loopyGraphMeasure V₀
      (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
        (invLoopIntensity η) y)) :=
    (measurable_loopyGraphMeasure V₀).comp
      (measurable_connProbOfIntensity _ _ _ hgNeq0 hgEq0)
  rw [show greedyRenormIter m L ℓ hℓ hm = greedyRenorm π from
    funext (greedyRenormIter_def m L ℓ hℓ hm)]
  rw [annealedLoopyGraphMeasure_def, Measure.map_bind hmeas_K₁.aemeasurable
    (measurable_of_finite _).aemeasurable]
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : V₁ ↦ stdPosStableMeasure γ), ∀ i : V₁, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ t ∂stdPosStableMeasure γ, 0 ≤ t :=
      (ae_pos_stdPosStableMeasure hγ0 hγ1).mono fun _ ht ↦ ht.le
    exact (measurePreserving_eval (fun _ : V₁ ↦ stdPosStableMeasure γ) i).quasiMeasurePreserving.ae
      hi
  have hbind_congr :
      ((Measure.pi fun _ : V₁ ↦ stdPosStableMeasure γ).bind fun x ↦
        (loopyGraphMeasure V₁ (connProbOfIntensity
          (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * δ))
          (invEdgeIntensity_symm _) (invLoopIntensity (c * η)) x)).map
          (greedyRenorm π)) =
      (Measure.pi fun _ : V₁ ↦ stdPosStableMeasure γ).bind fun x ↦
        loopyGraphMeasure V₀ (connProbOfIntensity (invEdgeIntensity δ)
          (invEdgeIntensity_symm δ) (invLoopIntensity η)
          (fun I ↦ c * blockWeightSum π x I)) := by
    refine Measure.bind_congr_right (hae.mono fun x hx ↦ ?_)
    dsimp only
    have hsc := connProbOfIntensity_inv_rescale δ η c x
    rw [hc_sq] at hsc
    rw [hsc]
    have hx' : ∀ i : V₁, 0 ≤ c * x i := fun i ↦
      mul_nonneg (Real.rpow_nonneg hmR.le _) (hx i)
    have hinv := leminv_greedyRenorm π hδ hη hx'
    rw [hinv]
    congr 2
    funext I
    rw [blockWeightSum_def, blockWeightSum_def, Finset.mul_sum]
  rw [hbind_congr]
  have hmap_sum : Measurable (fun x : V₁ → ℝ ↦ fun I : V₀ ↦ c * blockWeightSum π x I) :=
    measurable_pi_iff.mpr fun I ↦ measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  rw [← Measure.bind_map hmap_sum.aemeasurable hmeas_K₀.aemeasurable]
  rw [map_blockWeightSum_pi π (card_blockAgg_fiber m L ℓ hℓ hm)
      (stdPosStableMeasure γ) c (stdPosStableMeasure_map_sum_rescale hγ0 hγ1 hm_pos)]
  rfl

/-- **Lemma `lemstable` (single-step annealed graph-law invariance)**: for `γ ∈ (0, 1)`, `δ ≥ 0`,
`η ≥ 0`, `m ≥ 2`, and `L : ℕ`, starting with i.i.d. `stdPosStableMeasure γ` weights on
`Fin (m ^ (L + 1))` and diluted invariant connection functions `(m ^ (-(2 / γ)) * δ) x y` and
`(m ^ (-(1 / γ)) * η) x`, greedy 1-step aggregation produces the exact annealed stable-law loopy
graph measure on `Fin (m ^ L)` with `(δ, η)`. -/
theorem lemstable_annealed_invariance (m L : ℕ) (hm : 2 ≤ m) {γ δ η : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    (annealedLoopyGraphMeasure (Fin (m ^ (L + 1))) (stdPosStableMeasure γ)
        (invEdgeIntensity ((m : ℝ) ^ (-(2 / γ)) * δ))
        (invEdgeIntensity_symm ((m : ℝ) ^ (-(2 / γ)) * δ))
        (invLoopIntensity ((m : ℝ) ^ (-(1 / γ)) * η))).map
        (greedyRenorm (blockAgg m (L + 1) 1 (Nat.le_add_left 1 L) hm)) =
      annealedLoopyGraphMeasure (Fin (m ^ L)) (stdPosStableMeasure γ)
        (invEdgeIntensity δ) (invEdgeIntensity_symm δ) (invLoopIntensity η) := by
  have hiter := lemstable_annealed_invariance_iter m (L + 1) 1
    (Nat.le_add_left 1 L) hm hγ0 hγ1 hδ hη
  rw [show greedyRenormIter m (L + 1) 1 (Nat.le_add_left 1 L) hm =
      greedyRenorm (blockAgg m (L + 1) 1 (Nat.le_add_left 1 L) hm) from
    funext (greedyRenormIter_def m (L + 1) 1 (Nat.le_add_left 1 L) hm)] at hiter
  simpa [pow_one] using hiter

end StableInvariance

/-! ### Deterministic weights and homogeneous Erdős–Rényi invariance (`lemER`) -/

section DeterministicInvariance

/-- **Lemma `lemER` (weight averaging)**: averaging `m` copies of a deterministic weight `w` by
`m⁻¹` leaves `w` invariant. -/
theorem lemER_weight_avg {m : ℕ} (hm : 0 < m) (w : ℝ) :
    (m : ℝ)⁻¹ * ∑ _i : Fin m, w = w := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [Finset.sum_const, hm0]

/-- **Lemma `lemER` (homogeneous Erdős–Rényi identification)**: the inhomogeneous graph measure
with constant weights `w` and `(invEdgeIntensity δ, invLoopIntensity η)` equals the two-parameter
homogeneous Erdős–Rényi measure with `p^{≠} = expConnProb (δ w ^ 2)` and
`p^{=} = expConnProb ((δ w ^ 2 + η w) / 2)`. -/
theorem lemER_homogeneousGraphMeasure (V : Type*) [Fintype V] (δ η w : ℝ) :
    loopyGraphMeasure V (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
        (invLoopIntensity η) (fun _ ↦ w)) =
      homogeneousGraphMeasure V (expConnProb (δ * w ^ 2))
        (expConnProb ((δ * w ^ 2 + η * w) / 2)) := by
  classical
  rw [homogeneousGraphMeasure_def]
  congr 1; funext e
  induction e using Sym2.ind with | _ u v =>
  by_cases huv : u = v
  · subst huv
    simp [connProbOfIntensity_def, invEdgeIntensity_def, invLoopIntensity_def, sq, mul_assoc]
  · simp [connProbOfIntensity_def, pairIntensity_mk_of_ne _ _ _ _ huv, invEdgeIntensity_def,
      huv, sq, mul_assoc]

/-- **Lemma `lemER` (renormalisation invariance)**: under greedy aggregation of `m` vertices per
block with diluted intensities `(m⁻¹)^2 * δ` and `m⁻¹ * η` and constant weight `w ≥ 0`, the
homogeneous Erdős–Rényi law on `Fin (m ^ (L + 1))` pushes forward to the exact same two-parameter
homogeneous Erdős–Rényi law on `Fin (m ^ L)`. -/
theorem lemER_greedyRenorm_invariance (m L : ℕ) (hm : 2 ≤ m) {δ η w : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hw : 0 ≤ w) :
    (loopyGraphMeasure (Fin (m ^ (L + 1))) (connProbOfIntensity
        (invEdgeIntensity ((m : ℝ)⁻¹ ^ 2 * δ)) (invEdgeIntensity_symm _)
        (invLoopIntensity ((m : ℝ)⁻¹ * η)) (fun _ ↦ w))).map
        (greedyRenorm (blockAgg m (L + 1) 1 (Nat.le_add_left 1 L) hm)) =
      homogeneousGraphMeasure (Fin (m ^ L)) (expConnProb (δ * w ^ 2))
        (expConnProb ((δ * w ^ 2 + η * w) / 2)) := by
  have hm_pos : 0 < m := by omega
  have hw_nn : ∀ _ : Fin (m ^ (L + 1)), 0 ≤ (m : ℝ)⁻¹ * w := fun _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) hw
  rw [connProbOfIntensity_inv_rescale δ η (m : ℝ)⁻¹ (fun _ ↦ w),
    leminv_greedyRenorm _ hδ hη hw_nn]
  have hsum : blockWeightSum (blockAgg m (L + 1) 1 (Nat.le_add_left 1 L) hm)
      (fun _ ↦ (m : ℝ)⁻¹ * w) = fun _ ↦ w := by
    funext I
    rw [blockWeightSum_def, Finset.sum_const, card_blockAgg_fiber, pow_one, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
  rw [hsum]
  exact lemER_homogeneousGraphMeasure (Fin (m ^ L)) δ η w

end DeterministicInvariance

end Papers.arxiv_2607_12459
