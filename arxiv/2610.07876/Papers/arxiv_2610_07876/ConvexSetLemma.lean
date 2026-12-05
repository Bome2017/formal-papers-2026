module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antoine Song and Michel Talagrand,
"A very short proof of the subgaussian convex-order comparison theorem", arXiv:2610.07876 (v1),
https://arxiv.org/abs/2610.07876. Original paper copyright (c) 2026 Antoine Song and Michel
Talagrand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Sub-Gaussian Seminorm Comparison and Convex-Set Dilation Lemma

This module formalizes under standard Lean axioms the convex-set dilation comparison lemma and
its underlying Gaussian and sub-Gaussian seminorm bounds from Antoine Song and Michel Talagrand,
*A very short proof of the subgaussian convex-order comparison theorem* (`arXiv:2610.07876v1`).

Given a centered $1$-sub-Gaussian random vector $X$ and a standard Gaussian vector $G$ on a
finite-dimensional real inner product space $E$:

1. **Talagrand's seminorm comparison inequality**: via Hahn–Banach dual representation of an
   arbitrary seminorm $p : \mathrm{Seminorm}\;\mathbb{R}\;E$, countable dense exhaustion of its
   dual unit ball, Talagrand's generic chaining supremum bound, and the Fernique–Talagrand
   majorizing measure theorem, $\mathbb{E}[p(X)] \le L_{\mathrm{sg}}\,\mathbb{E}[p(G)]$ with
   explicit universal constant `subgaussianSeminormConst`.
2. **Borell's Gaussian seminorm expectation bound**: via Gaussian fourth-moment hypercontractivity
   and Borell–TIS sub-Gaussian variance control, any seminorm $p$ satisfying
   $\mathbb{P}(p(G) \le 1) \ge 3/4$ satisfies $\mathbb{E}[p(G)] \le 8$.
3. **Convex-set dilation comparison**: for any convex set $C \subseteq E$ (without measurability
   or closedness assumptions) with $\mathbb{P}(G \in C) \ge 7/8$, symmetrizing the closure
   $K := \overline{C} \cap (-\overline{C})$, constructing the polar gauge seminorm of $K$, and
   combining geometric Hahn–Banach separation with finite-dimensional convex interiority yields
   $\mathbb{P}(X \in L \cdot C) \ge 1/2$ for the universal constant `subgaussianComparisonConst`.

## Main declarations

- `Papers.arxiv_2610_07876.borellSeminormConst`, `Papers.arxiv_2610_07876.borellSeminormConst_pos`:
  universal constant (`8`) in Borell's Gaussian seminorm expectation bound.
- `Papers.arxiv_2610_07876.subgaussianSeminormConst`,
  `Papers.arxiv_2610_07876.subgaussianSeminormConst_pos`:
  universal constant (`6 * ferniqueTalagrandUpperConst`) in Talagrand's seminorm comparison
  inequality.
- `Papers.arxiv_2610_07876.subgaussianComparisonConst`,
  `Papers.arxiv_2610_07876.subgaussianComparisonConst_pos`,
  `Papers.arxiv_2610_07876.one_lt_subgaussianComparisonConst`:
  universal dilation constant (`max 2 (6 * borellSeminormConst * subgaussianSeminormConst)`) in
  the convex-set comparison lemma.
- `Papers.arxiv_2610_07876.integral_seminorm_le_subgaussianSeminormConst_mul_stdGaussian`,
  `Papers.arxiv_2610_07876.exists_universal_const_seminorm_comparison`:
  Talagrand's sub-Gaussian seminorm comparison theorem on finite-dimensional real inner product
  spaces and on `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2610_07876.integral_seminorm_stdGaussian_le_borellSeminormConst`:
  Borell's Gaussian seminorm expectation bound when `(stdGaussian E).real {g | p g ≤ 1} ≥ 3 / 4`.
- `Papers.arxiv_2610_07876.prob_mem_smul_convex_ge_half`,
  `Papers.arxiv_2610_07876.exists_universal_const_prob_mem_smul_convex_ge_half`:
  convex-set dilation comparison lemma on finite-dimensional real inner product spaces and on
  `EuclideanSpace ℝ (Fin N)`.

## Source correspondence

- Historical notes (`subgaussian_comparison.tex`, lines 126 and 148):
  `Papers.arxiv_2610_07876.subgaussianSeminormConst`,
  `Papers.arxiv_2610_07876.integral_seminorm_le_subgaussianSeminormConst_mul_stdGaussian`,
  `Papers.arxiv_2610_07876.exists_universal_const_seminorm_comparison`.
- Borell's Gaussian seminorm bound (`subgaussian_comparison.tex`, line 148):
  `Papers.arxiv_2610_07876.borellSeminormConst`,
  `Papers.arxiv_2610_07876.integral_seminorm_stdGaussian_le_borellSeminormConst`.
- Lemma 0.2 (`subgaussian_comparison.tex`, lines 145–150):
  `Papers.arxiv_2610_07876.subgaussianComparisonConst`,
  `Papers.arxiv_2610_07876.prob_mem_smul_convex_ge_half`,
  `Papers.arxiv_2610_07876.exists_universal_const_prob_mem_smul_convex_ge_half`.
-/

public section

open MeasureTheory Real Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2610_07876

/-! ### 1. Universal Constants -/

/-- Explicit universal constant `8` in Borell's Gaussian seminorm expectation bound:
whenever `3 / 4 ≤ (stdGaussian E).real {g | p g ≤ 1}` for a seminorm `p`, one has
`∫ g, p g ∂stdGaussian E ≤ borellSeminormConst`. -/
def borellSeminormConst : ℝ := 8

lemma borellSeminormConst_def : borellSeminormConst = 8 := by rfl

/-- Positivity of `borellSeminormConst`. -/
theorem borellSeminormConst_pos : 0 < borellSeminormConst := by
  rw [borellSeminormConst_def]; norm_num

/-- Explicit universal constant `6 * ferniqueTalagrandUpperConst` in Talagrand's sub-Gaussian
seminorm comparison inequality `𝔼[p(X)] ≤ subgaussianSeminormConst * 𝔼[p(G)]`. -/
noncomputable def subgaussianSeminormConst : ℝ := 6 * ferniqueTalagrandUpperConst

lemma subgaussianSeminormConst_def :
    subgaussianSeminormConst = 6 * ferniqueTalagrandUpperConst := by rfl

/-- Positivity of `subgaussianSeminormConst`. -/
theorem subgaussianSeminormConst_pos : 0 < subgaussianSeminormConst := by
  rw [subgaussianSeminormConst_def]
  exact mul_pos (by norm_num) ferniqueTalagrandUpperConst_pos

/-- Explicit universal dilation constant
`max 2 (6 * borellSeminormConst * subgaussianSeminormConst)` in the sub-Gaussian convex-set
comparison lemma. -/
noncomputable def subgaussianComparisonConst : ℝ :=
  max 2 (6 * borellSeminormConst * subgaussianSeminormConst)

lemma subgaussianComparisonConst_def :
    subgaussianComparisonConst =
      max 2 (6 * borellSeminormConst * subgaussianSeminormConst) := by rfl

/-- Strict lower bound `1 < subgaussianComparisonConst`. -/
theorem one_lt_subgaussianComparisonConst : 1 < subgaussianComparisonConst := by
  rw [subgaussianComparisonConst_def]
  exact lt_of_lt_of_le one_lt_two (le_max_left _ _)

/-- Positivity of `subgaussianComparisonConst`. -/
theorem subgaussianComparisonConst_pos : 0 < subgaussianComparisonConst :=
  zero_lt_one.trans one_lt_subgaussianComparisonConst

private lemma two_mul_borell_mul_subgaussian_lt_comparisonConst :
    2 * (borellSeminormConst * subgaussianSeminormConst) < subgaussianComparisonConst := by
  have hpos : 0 < borellSeminormConst * subgaussianSeminormConst :=
    mul_pos borellSeminormConst_pos subgaussianSeminormConst_pos
  have hlt : 2 * (borellSeminormConst * subgaussianSeminormConst) <
      6 * borellSeminormConst * subgaussianSeminormConst := by linarith
  exact hlt.trans_le (subgaussianComparisonConst_def ▸ le_max_right _ _)

/-! ### 2. Finite-Dimensional Seminorm Duality and Exhaustion -/

section SeminormDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def seminormDualBall (p : Seminorm ℝ E) : Set E :=
  {y : E | ∀ z : E, ⟪y, z⟫ ≤ p z}

private lemma zero_mem_seminormDualBall (p : Seminorm ℝ E) : (0 : E) ∈ seminormDualBall p :=
  fun z ↦ by simp [apply_nonneg p z]

private lemma abs_inner_le_of_mem_seminormDualBall {p : Seminorm ℝ E} {y : E}
    (hy : y ∈ seminormDualBall p) (z : E) : |⟪y, z⟫| ≤ p z :=
  abs_le.mpr ⟨by linarith [hy (-z), inner_neg_right (𝕜 := ℝ) y z, map_neg_eq_map p z], hy z⟩

private lemma seminorm_sum_le {ι : Type*} (p : Seminorm ℝ E) (s : Finset ι) (v : ι → E) :
    p (∑ i ∈ s, v i) ≤ ∑ i ∈ s, p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [map_add_le_add p (v a) (∑ i ∈ t, v i)]

variable [FiniteDimensional ℝ E]

private lemma exists_seminorm_le_mul_norm (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨∑ i, p (b i), Finset.sum_nonneg fun i _ ↦ apply_nonneg p (b i), fun x ↦ ?_⟩
  calc p x = p (∑ i, ⟪b i, x⟫ • b i) := by rw [b.sum_repr' x]
    _ ≤ ∑ i, p (⟪b i, x⟫ • b i) := seminorm_sum_le p _ _
    _ = ∑ i, |⟪b i, x⟫| * p (b i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖x‖ * p (b i) := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        ((abs_real_inner_le_norm (b i) x).trans_eq (by rw [b.orthonormal.1 i, one_mul]))
        (apply_nonneg p (b i))
    _ = (∑ i, p (b i)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma continuous_seminorm (p : Seminorm ℝ E) : Continuous p := by
  obtain ⟨C, hC0, hC⟩ := exists_seminorm_le_mul_norm p
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal C hC0, Real.dist_eq, dist_eq_norm]
  have habs : |p x - p y| ≤ p (x - y) := abs_sub_le_iff.mpr
    ⟨by linarith [map_add_le_add p (x - y) y, congrArg p (sub_add_cancel x y)],
     by linarith [map_add_le_add p (y - x) x, congrArg p (sub_add_cancel y x), map_sub_rev p y x]⟩
  exact habs.trans (hC (x - y))

private lemma exists_mem_seminormDualBall_inner_eq (p : Seminorm ℝ E) (x : E) :
    ∃ y ∈ seminormDualBall p, ⟪y, x⟫ = p x := by
  by_cases hx : x = 0
  · subst hx; exact ⟨0, zero_mem_seminormDualBall p, by simp⟩
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  let S : Submodule ℝ E := ℝ ∙ x
  let f : Module.Dual ℝ S := ((p x / ‖x‖ ^ 2) • (innerSL ℝ x).toLinearMap).domRestrict S
  have hf_le : ∀ s : S, f s ≤ p s := fun ⟨_, hs⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hval : f ⟨c • x, hs⟩ = c * p x := by
      simp only [f, LinearMap.domRestrict_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
      field_simp [hnorm_pos.ne']
    rw [hval, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg p x)
  obtain ⟨g, hg_ext, hg_le⟩ := f.exists_extension_of_le_seminorm_real S hf_le
  let gL : StrongDual ℝ E := g.toContinuousLinearMap
  let y : E := (InnerProductSpace.toDual ℝ E).symm gL
  have hy_apply : ∀ z : E, ⟪y, z⟫ = g z := fun z ↦ by
    change InnerProductSpace.toDual ℝ E y z = g z
    simp [y, gL]
  refine ⟨y, fun z ↦ (hy_apply z).trans_le ((le_abs_self _).trans (hg_le z)), ?_⟩
  rw [hy_apply, show g x = f ⟨x, Submodule.mem_span_singleton_self x⟩ from
    hg_ext ⟨x, Submodule.mem_span_singleton_self x⟩]
  simp only [f, LinearMap.domRestrict_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp [hnorm_pos.ne']

private lemma exists_seminorm_finset_exhaustion (p : Seminorm ℝ E) :
    ∃ (F : ℕ → Finset E) (h0F : ∀ n, (0 : E) ∈ F n), Monotone F ∧
      (∀ n, (F n : Set E) ⊆ seminormDualBall p) ∧
      ∀ x : E, (⨆ n : ℕ, ENNReal.ofReal ((F n).sup' ⟨0, h0F n⟩ (fun y ↦ ⟪y, x⟫))) =
        ENNReal.ofReal (p x) := by
  classical
  obtain ⟨D', hD'_cnt, hD'_dense⟩ := TopologicalSpace.exists_countable_dense (seminormDualBall p)
  let D : Set E := insert 0 (Subtype.val '' D')
  have hD_cnt : D.Countable := (hD'_cnt.image Subtype.val).insert 0
  have hDB : D ⊆ seminormDualBall p :=
    Set.insert_subset (zero_mem_seminormDualBall p) (by rintro _ ⟨y, _, rfl⟩; exact y.2)
  have h0D : (0 : E) ∈ D := Set.mem_insert 0 _
  have hD_dense : Dense (Subtype.val ⁻¹' D : Set (seminormDualBall p)) :=
    hD'_dense.mono fun y hy ↦ Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩
  obtain ⟨d, hd⟩ := hD_cnt.exists_eq_range ⟨0, h0D⟩
  let F : ℕ → Finset E := fun n ↦ insert 0 ((Finset.range n).image d)
  have hmono : Monotone F := fun _ _ hmn ↦
    Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn))
  have h0F : ∀ n, (0 : E) ∈ F n := fun _ ↦ Finset.mem_insert_self 0 _
  have hFD : ∀ n, (F n : Set E) ⊆ D := fun n y hy ↦ by
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with rfl | ⟨k, _, rfl⟩
    · exact h0D
    · exact hd ▸ ⟨k, rfl⟩
  refine ⟨F, h0F, hmono, fun n ↦ (hFD n).trans hDB, fun x ↦ le_antisymm ?_ ?_⟩
  · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <|
      Finset.sup'_le _ _ fun y hy ↦ hDB (hFD n hy) x
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨y₀, hy₀B, hy₀_eq⟩ := exists_mem_seminormDualBall_inner_eq p x
    obtain ⟨⟨y, hyB⟩, hy_gt, hyD⟩ := hD_dense.inter_open_nonempty
      {u : seminormDualBall p | p x - (ε : ℝ) < ⟪(u : E), x⟫}
      (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const))
      ⟨⟨y₀, hy₀B⟩, by
        simp only [mem_ofPred_eq, hy₀_eq]
        linarith [NNReal.coe_pos.mpr hε]⟩
    have hy_range : y ∈ Set.range d := hd ▸ hyD
    obtain ⟨k, rfl⟩ := hy_range
    have hkF : d k ∈ F (k + 1) := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
    have hpx_le : p x ≤ ⟪d k, x⟫ + (ε : ℝ) := by
      have : p x - (ε : ℝ) < ⟪d k, x⟫ := hy_gt
      linarith
    calc ENNReal.ofReal (p x)
        ≤ ENNReal.ofReal (⟪d k, x⟫ + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hpx_le
      _ ≤ ENNReal.ofReal ⟪d k, x⟫ + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ (⨆ n : ℕ, ENNReal.ofReal ((F n).sup' ⟨0, h0F n⟩ (fun u ↦ ⟪u, x⟫))) + ε := by
          rw [ENNReal.ofReal_coe_nnreal]; gcongr
          exact le_iSup_of_le (k + 1)
            (ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun u ↦ ⟪u, x⟫) hkF))

end SeminormDuality

/-! ### 3. Talagrand's Sub-Gaussian Seminorm Comparison Theorem -/

section SeminormComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma aemeasurable_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → E} {c : ℝ≥0} (hX : IsSubgaussianVec X c μ) : AEMeasurable X μ := by
  let b := stdOrthonormalBasis ℝ E
  let Φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun v ↦ ∑ i, v i • b i
  have hΦ : Measurable Φ := (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const).measurable
  have hcoord : AEMeasurable (fun ω i ↦ ⟪b i, X ω⟫) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX.hasSubgaussianMGF_inner (b i)).aemeasurable
  exact (hΦ.comp_aemeasurable hcoord).congr (ae_of_all _ fun ω ↦ b.sum_repr' (X ω))

private lemma integrable_seminorm_stdGaussian (p : Seminorm ℝ E) :
    Integrable p (stdGaussian E) := by
  obtain ⟨C, _, hC⟩ := exists_seminorm_le_mul_norm p
  refine (((IsGaussian.memLp_id (stdGaussian E) 1 (by simp)).integrable le_rfl).norm.const_mul
      C).mono' (continuous_seminorm p).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg p g)]; exact hC g

private lemma lintegral_seminorm_comp_le_of_finset_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z μ) (p : Seminorm ℝ E) {B : ℝ}
    (hB : ∀ (A : Finset E) (hA : A.Nonempty), (0 : E) ∈ A → (A : Set E) ⊆ seminormDualBall p →
      Integrable (fun ω ↦ A.sup' hA (fun y ↦ ⟪y, Z ω⟫)) μ ∧
        ∫ ω, A.sup' hA (fun y ↦ ⟪y, Z ω⟫) ∂μ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (p (Z ω)) ∂μ ≤ ENNReal.ofReal B := by
  obtain ⟨F, h0F, hmono, hFB, hiSup⟩ := exists_seminorm_finset_exhaustion p
  have hne : ∀ n, (F n).Nonempty := fun n ↦ ⟨0, h0F n⟩
  have hpt : ∀ ω, ENNReal.ofReal (p (Z ω)) =
      ⨆ n : ℕ, ENNReal.ofReal ((F n).sup' (hne n) (fun y ↦ ⟪y, Z ω⟫)) :=
    fun ω ↦ (hiSup (Z ω)).symm
  simp_rw [hpt]
  have hm : ∀ n, AEMeasurable
      (fun ω ↦ ENNReal.ofReal ((F n).sup' (hne n) (fun y ↦ ⟪y, Z ω⟫))) μ := fun n ↦
    (ENNReal.measurable_ofReal.comp (Continuous.finset_sup'_apply (hne n)
      (f := fun y z ↦ ⟪y, z⟫) fun _ _ ↦ by fun_prop).measurable).comp_aemeasurable hZ
  rw [lintegral_iSup' hm (ae_of_all _ fun ω _ _ hmn ↦
    ENNReal.ofReal_le_ofReal (Finset.sup'_mono (fun y ↦ ⟪y, Z ω⟫) (hmono hmn) _))]
  refine iSup_le fun n ↦ ?_
  obtain ⟨hint, hle⟩ := hB (F n) (hne n) (h0F n) (hFB n)
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ (F n).sup' (hne n) (fun y ↦ ⟪y, Z ω⟫) := ae_of_all _ fun ω ↦
    (inner_zero_left (Z ω)).symm.le.trans (Finset.le_sup' (f := fun y ↦ ⟪y, Z ω⟫) (h0F n))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Talagrand's sub-Gaussian seminorm comparison theorem.**
For any `1`-sub-Gaussian random vector `X : Ω → E` on a probability space `(Ω, μ)`, any standard
Gaussian vector `G : Ω' → E` on `(Ω', ν)`, and any seminorm `p : Seminorm ℝ E` on a
finite-dimensional real inner product Borel space `E`, both `p ∘ X` and `p ∘ G` are integrable
and `∫ ω, p (X ω) ∂μ ≤ subgaussianSeminormConst * ∫ ω', p (G ω') ∂ν`. -/
theorem integral_seminorm_le_subgaussianSeminormConst_mul_stdGaussian
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
    {X : Ω → E} {G : Ω' → E} (p : Seminorm ℝ E)
    (hX : IsSubgaussianVec X 1 μ) (hG : HasLaw G (stdGaussian E) ν) :
    Integrable (fun ω ↦ p (X ω)) μ ∧
      Integrable (fun ω' ↦ p (G ω')) ν ∧
      ∫ ω, p (X ω) ∂μ ≤ subgaussianSeminormConst * ∫ ω', p (G ω') ∂ν := by
  have hp_std : Integrable p (stdGaussian E) := integrable_seminorm_stdGaussian p
  have hpG_int : Integrable (fun ω' ↦ p (G ω')) ν := by
    have hmap : Integrable p (ν.map G) := hG.map_eq.symm ▸ hp_std
    exact (integrable_map_measure (continuous_seminorm p).aestronglyMeasurable
      hG.aemeasurable).mp hmap
  have hpG_eq : ∫ ω', p (G ω') ∂ν = ∫ g, p g ∂stdGaussian E := by
    rw [← hG.map_eq, integral_map hG.aemeasurable
      (hG.map_eq.symm ▸ (continuous_seminorm p).aestronglyMeasurable)]
  have hX_meas : AEMeasurable X μ := aemeasurable_of_isSubgaussianVec hX
  have hRHS_nn : 0 ≤ subgaussianSeminormConst * ∫ g, p g ∂stdGaussian E :=
    mul_nonneg subgaussianSeminormConst_pos.le (integral_nonneg fun g ↦ apply_nonneg p g)
  have hlint : ∫⁻ ω, ENNReal.ofReal (p (X ω)) ∂μ ≤
      ENNReal.ofReal (subgaussianSeminormConst * ∫ g, p g ∂stdGaussian E) := by
    refine lintegral_seminorm_comp_le_of_finset_bound hX_meas p fun A hA h0A hAB ↦ ?_
    have hintA : Integrable (fun ω ↦ A.sup' hA (fun y ↦ ⟪y, X ω⟫)) μ :=
      integrable_finset_sup' hA fun y _ ↦ (hX.hasSubgaussianMGF_inner y).integrable
    refine ⟨hintA, ?_⟩
    have htail : HasSubgaussianTailOn μ (fun y ω ↦ ⟪y, X ω⟫) (A : Set E) dist 2 :=
      hasSubgaussianTailOn_of_hasSubgaussianMGF (fun _ _ _ _ ↦ dist_nonneg) fun y₁ _ y₂ _ ↦ by
        have hsub := (hX.hasSubgaussianMGF_inner (y₁ - y₂)).congr
          (ae_of_all _ fun ω ↦ inner_sub_left y₁ y₂ (X ω))
        rwa [mul_one, show ‖y₁ - y₂‖₊ ^ 2 = (dist y₁ y₂).toNNReal ^ 2 by
          ext; simp [dist_eq_norm]] at hsub
    have hchain : ∫ ω, A.sup' hA (fun y ↦ ⟪y, X ω⟫) ∂μ ≤ 6 * gamma2 (A : Set E) dist :=
      integral_sup'_le_six_mul_gamma2_of_centered hA h0A
        (fun y _ ↦ (hX.hasSubgaussianMGF_inner y).aemeasurable)
        (by simp) (by simp) htail
        (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite A.finite_toSet).ne
    have hft : gamma2 (A : Set E) dist ≤ ferniqueTalagrandUpperConst * gaussianWidthFinset A :=
      gamma2_le_const_mul_gaussianWidthFinset A
    have hgw : gaussianWidthFinset A ≤ ∫ g, p g ∂stdGaussian E := by
      rw [gaussianWidthFinset_of_nonempty hA]
      exact integral_mono (integrable_finset_sup' hA fun y _ ↦
        (TauCeti.Probability.memLp_inner_stdGaussian y 1 (by simp)).integrable le_rfl)
        hp_std fun g ↦ Finset.sup'_le _ _ fun y hy ↦ hAB hy g
    rw [subgaussianSeminormConst_def]
    calc ∫ ω, A.sup' hA (fun y ↦ ⟪y, X ω⟫) ∂μ
        ≤ 6 * (ferniqueTalagrandUpperConst * gaussianWidthFinset A) :=
          hchain.trans (mul_le_mul_of_nonneg_left hft (by norm_num))
      _ ≤ 6 * ferniqueTalagrandUpperConst * ∫ g, p g ∂stdGaussian E := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hgw
            (mul_nonneg (by norm_num) ferniqueTalagrandUpperConst_pos.le)
  have hpX_meas : AEMeasurable (fun ω ↦ p (X ω)) μ :=
    (continuous_seminorm p).measurable.comp_aemeasurable hX_meas
  have hpX_nn : 0 ≤ᵐ[μ] fun ω ↦ p (X ω) := ae_of_all _ fun ω ↦ apply_nonneg p (X ω)
  have hpX_int : Integrable (fun ω ↦ p (X ω)) μ :=
    ⟨hpX_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpX_nn).mpr (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hpX_int, hpG_int, ?_⟩
  rw [hpG_eq, integral_eq_lintegral_of_nonneg_ae hpX_nn hpX_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hRHS_nn hlint

/-- Universal-constant sub-Gaussian seminorm comparison theorem on `EuclideanSpace ℝ (Fin N)`:
there exists a positive universal constant `L` independent of dimension `N`, seminorm `p`, and
random vector `X` such that `𝔼[p(X)] ≤ L 𝔼[p(G)]` for every `1`-sub-Gaussian vector `X` and
standard Gaussian vector `G` in `ℝ^N`. -/
theorem exists_universal_const_seminorm_comparison :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ν : Measure Ω') [IsProbabilityMeasure ν]
        (X : Ω → EuclideanSpace ℝ (Fin N))
        (G : Ω' → EuclideanSpace ℝ (Fin N))
        (p : Seminorm ℝ (EuclideanSpace ℝ (Fin N))),
        IsSubgaussianVec X 1 μ →
        HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) ν →
        Integrable (fun ω ↦ p (X ω)) μ ∧
          Integrable (fun ω' ↦ p (G ω')) ν ∧
          ∫ ω, p (X ω) ∂μ ≤ L * ∫ ω', p (G ω') ∂ν := by
  refine ⟨subgaussianSeminormConst, subgaussianSeminormConst_pos, ?_⟩
  intro N Ω Ω' _ _ μ _ ν _ X G p hX hG
  exact integral_seminorm_le_subgaussianSeminormConst_mul_stdGaussian p hX hG

end SeminormComparison

/-! ### 4. Borell's Gaussian Seminorm Expectation Bound -/

section BorellSeminorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_le_three_of_abs_inner_le_one {S : Set E} (hS_meas : MeasurableSet S)
    (hS_prob : 3 / 4 ≤ (stdGaussian E).real S) {y : E} (hy : ∀ g ∈ S, |⟪y, g⟫| ≤ 1) :
    ‖y‖ ≤ 3 := by
  by_cases hy0 : y = 0
  · subst hy0; norm_num
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hy_pos
  have hSc : (stdGaussian E).real Sᶜ ≤ 1 / 4 := by
    rw [probReal_compl_eq_one_sub hS_meas]; linarith
  have hpt : ∀ g : E, ⟪y, g⟫ ^ 2 ≤ (1 + (7 / 4 * ‖y‖ ^ 2) * Sᶜ.indicator (1 : E → ℝ) g) +
      (1 / (7 * ‖y‖ ^ 2)) * ⟪y, g⟫ ^ 4 := fun g ↦ by
    by_cases hg : g ∈ S
    · have h1 : ⟪y, g⟫ ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [hy g hg, abs_nonneg ⟪y, g⟫]
      have h2 : 0 ≤ (7 / 4 * ‖y‖ ^ 2) * Sᶜ.indicator (1 : E → ℝ) g := by
        simp [hg]
      have h3 : 0 ≤ (1 / (7 * ‖y‖ ^ 2)) * ⟪y, g⟫ ^ 4 := by positivity
      linarith
    · rw [Set.indicator_of_mem (Set.mem_compl hg), Pi.one_apply, mul_one]
      have hsq : 0 ≤ (⟪y, g⟫ ^ 2 - 7 / 2 * ‖y‖ ^ 2) ^ 2 := sq_nonneg _
      have hmul : (7 * ‖y‖ ^ 2) * ⟪y, g⟫ ^ 2 ≤
          (7 * ‖y‖ ^ 2) * ((1 + 7 / 4 * ‖y‖ ^ 2) + (1 / (7 * ‖y‖ ^ 2)) * ⟪y, g⟫ ^ 4) := by
        have hsimpl : (7 * ‖y‖ ^ 2) * ((1 / (7 * ‖y‖ ^ 2)) * ⟪y, g⟫ ^ 4) = ⟪y, g⟫ ^ 4 := by
          field_simp [hy_sq_pos.ne']
        nlinarith [hy_sq_pos]
      exact le_of_mul_le_mul_left hmul (by positivity)
  have hint2 : Integrable (fun g ↦ ⟪y, g⟫ ^ 2) (stdGaussian E) :=
    (TauCeti.Probability.memLp_inner_stdGaussian y 2 (by simp)).integrable_sq
  have hint4 : Integrable (fun g ↦ ⟪y, g⟫ ^ 4) (stdGaussian E) := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian y 4 (by simp)).integrable_norm_pow (by norm_num)
  have hint_ind : Integrable (Sᶜ.indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).indicator hS_meas.compl
  have hint_rhs12 : Integrable (fun g ↦ (1 : ℝ) +
      (7 / 4 * ‖y‖ ^ 2) * Sᶜ.indicator (1 : E → ℝ) g) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).add (hint_ind.const_mul _)
  have hint_le : ∫ g, ⟪y, g⟫ ^ 2 ∂stdGaussian E ≤
      ∫ g, ((1 + (7 / 4 * ‖y‖ ^ 2) * Sᶜ.indicator (1 : E → ℝ) g) +
        (1 / (7 * ‖y‖ ^ 2)) * ⟪y, g⟫ ^ 4) ∂stdGaussian E :=
    integral_mono hint2 (hint_rhs12.add (hint4.const_mul _)) hpt
  rw [TauCeti.Probability.integral_sq_inner_stdGaussian,
    integral_add hint_rhs12 (hint4.const_mul _),
    integral_add (integrable_const (1 : ℝ)) (hint_ind.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_one hS_meas.compl, integral_const_mul,
    TauCeti.Probability.integral_pow_four_inner_stdGaussian] at hint_le
  have h4_eq : 1 / (7 * ‖y‖ ^ 2) * (3 * ‖y‖ ^ 4) = 3 / 7 * ‖y‖ ^ 2 := by
    field_simp [hy_sq_pos.ne']
  rw [h4_eq] at hint_le
  have hsc_mul : 7 / 4 * ‖y‖ ^ 2 * (stdGaussian E).real Sᶜ ≤ 7 / 16 * ‖y‖ ^ 2 := by
    nlinarith [hy_sq_pos]
  have hnorm_sq : ‖y‖ ^ 2 ≤ 9 := by linarith
  nlinarith [norm_nonneg y]

/-- **Borell's Gaussian seminorm expectation bound.**
If `p : Seminorm ℝ E` satisfies `3 / 4 ≤ (stdGaussian E).real {g | p g ≤ 1}` on a
finite-dimensional real inner product Borel space `E`, then
`∫ g, p g ∂stdGaussian E ≤ borellSeminormConst` (`= 8`). -/
theorem integral_seminorm_stdGaussian_le_borellSeminormConst (p : Seminorm ℝ E)
    (hp : 3 / 4 ≤ (stdGaussian E).real {g : E | p g ≤ 1}) :
    ∫ g, p g ∂stdGaussian E ≤ borellSeminormConst := by
  let S : Set E := {g : E | p g ≤ 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_Iic.preimage (continuous_seminorm p)).measurableSet
  have hball_norm : ∀ y ∈ seminormDualBall p, ‖y‖ ≤ 3 := fun y hy ↦
    norm_le_three_of_abs_inner_le_one hS_meas hp fun g hg ↦
      (abs_inner_le_of_mem_seminormDualBall hy g).trans hg
  have hfin_bound : ∀ (A : Finset E) (hA : A.Nonempty), (A : Set E) ⊆ seminormDualBall p →
      gaussianWidthFinset A ≤ borellSeminormConst := fun A hA hAB ↦ by
    rw [borellSeminormConst_def]
    set W : ℝ := gaussianWidthFinset A
    by_cases hW1 : W ≤ 1
    · linarith
    push Not at hW1
    let Z : E → ℝ := fun g ↦ W - A.sup' hA (fun t ↦ ⟪t - 0, g⟫)
    have hZ_sub : HasSubgaussianMGF Z (NNReal.pi ^ 2 / 4 * (3 : ℝ≥0) ^ 2) (stdGaussian E) :=
      (hasSubgaussianMGF_sup'_inner_sub_integral hA 0 (σ := 3) fun t ht ↦ by
        simpa using hball_norm t (hAB ht)).neg.congr (ae_of_all _ fun g ↦ by simp [Z, W])
    have hZ_sq : ∫ g, Z g ^ 2 ∂stdGaussian E ≤ 36 := by
      refine hZ_sub.integral_sq_le.trans ?_
      simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_real_pi,
        NNReal.coe_ofNat]
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_nonneg, Real.pi_lt_four]
      linarith
    have hpt_Z : ∀ g : E, (W - 1) ^ 2 * S.indicator (1 : E → ℝ) g ≤ Z g ^ 2 := fun g ↦ by
      by_cases hg : g ∈ S
      · rw [Set.indicator_of_mem hg, Pi.one_apply, mul_one]
        have hsup_le : A.sup' hA (fun t ↦ ⟪t - 0, g⟫) ≤ 1 :=
          Finset.sup'_le _ _ fun t ht ↦ by
            rw [sub_zero]; exact (hAB ht g).trans hg
        have hle_Z : W - 1 ≤ Z g := by dsimp only [Z]; linarith
        nlinarith
      · rw [Set.indicator_of_notMem hg, mul_zero]; exact sq_nonneg _
    have hint_lhs : Integrable (fun g ↦ (W - 1) ^ 2 * S.indicator (1 : E → ℝ) g)
        (stdGaussian E) := ((integrable_const (1 : ℝ)).indicator hS_meas).const_mul _
    have hint_le := integral_mono hint_lhs (hZ_sub.memLp 2).integrable_sq hpt_Z
    rw [integral_const_mul, integral_indicator_one hS_meas] at hint_le
    have hW_sq : (W - 1) ^ 2 ≤ 48 := by
      have : (W - 1) ^ 2 * (3 / 4) ≤ (W - 1) ^ 2 * (stdGaussian E).real S :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      linarith
    nlinarith
  have hlint : ∫⁻ g, ENNReal.ofReal (p g) ∂stdGaussian E ≤
      ENNReal.ofReal borellSeminormConst :=
    lintegral_seminorm_comp_le_of_finset_bound aemeasurable_id p fun A hA _ hAB ↦
      ⟨integrable_finset_sup' hA fun y _ ↦
        (TauCeti.Probability.memLp_inner_stdGaussian y 1 (by simp)).integrable le_rfl,
        (gaussianWidthFinset_of_nonempty hA).symm.trans_le (hfin_bound A hA hAB)⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun g ↦ apply_nonneg p g)
    (continuous_seminorm p).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal borellSeminormConst_pos.le hlint

end BorellSeminorm

/-! ### 5. Convex-Set Dilation Comparison Lemma -/

section ConvexSetComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma interior_closure_eq_interior_of_nonempty_interior_closure {C : Set E}
    (hC : Convex ℝ C) (hne : (interior (closure C)).Nonempty) :
    interior (closure C) = interior C := by
  have hspan_cl : affineSpan ℝ (closure C) = ⊤ :=
    hC.closure.interior_nonempty_iff_affineSpan_eq_top.mp hne
  have hcl_sub : closure C ⊆ (affineSpan ℝ C : Set E) :=
    closure_minimal (subset_affineSpan ℝ C) (affineSpan ℝ C).isClosed_of_finiteDimensional
  have hspan_C : affineSpan ℝ C = ⊤ := top_unique <| by
    rw [← hspan_cl, ← (affineSpan ℝ C).affineSpan_coe]
    exact affineSpan_mono ℝ hcl_sub
  exact hC.interior_closure_eq_interior_of_nonempty_interior
    (hC.interior_nonempty_iff_affineSpan_eq_top.mpr hspan_C)

private noncomputable def polarSeminorm (K : Set E)
    (h0 : (0 : E) ∈ {y : E | ∀ z ∈ K, |⟪y, z⟫| ≤ 1})
    (hbdd : ∀ x : E, BddAbove ((fun y ↦ |⟪y, x⟫|) '' {y : E | ∀ z ∈ K, |⟪y, z⟫| ≤ 1})) :
    Seminorm ℝ E :=
  let P : Set E := {y : E | ∀ z ∈ K, |⟪y, z⟫| ≤ 1}
  let f : E → ℝ := fun x ↦ sSup ((fun y ↦ |⟪y, x⟫|) '' P)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    simpa using le_csSup (hbdd x) ⟨0, h0, rfl⟩
  Seminorm.ofSMulLE f
    (le_antisymm (csSup_le ⟨0, 0, h0, by simp⟩ fun _ ⟨y, _, heq⟩ ↦ by simp [← heq]) (hf_nn 0))
    (fun x₁ x₂ ↦ csSup_le ⟨|⟪0, x₁ + x₂⟫|, 0, h0, rfl⟩ fun _ ⟨y, hyP, heq⟩ ↦ by
      dsimp only at heq; subst heq
      rw [inner_add_right]
      exact (abs_add_le _ _).trans
        (add_le_add (le_csSup (hbdd x₁) ⟨y, hyP, rfl⟩) (le_csSup (hbdd x₂) ⟨y, hyP, rfl⟩)))
    (fun r x ↦ csSup_le ⟨|⟪0, r • x⟫|, 0, h0, rfl⟩ fun _ ⟨y, hyP, heq⟩ ↦ by
      dsimp only at heq; subst heq
      rw [real_inner_smul_right, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd x) ⟨y, hyP, rfl⟩) (norm_nonneg r))

variable [MeasurableSpace E] [BorelSpace E]

/-- **Sub-Gaussian convex-set dilation comparison lemma** (finite-dimensional real inner product
space form). If `X : Ω → E` is `1`-sub-Gaussian under `μ`, `G : Ω' → E` has law `stdGaussian E`
under `ν`, and `C ⊆ E` is convex with `7 / 8 ≤ ν.real {ω' | G ω' ∈ C}`, then
`1 / 2 ≤ μ.real {ω | X ω ∈ subgaussianComparisonConst • C}`. -/
theorem prob_mem_smul_convex_ge_half
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : Ω → E} {G : Ω' → E} {C : Set E}
    (hX : IsSubgaussianVec X 1 μ) (hG : HasLaw G (stdGaussian E) ν)
    (hC : Convex ℝ C) (hGC : 7 / 8 ≤ ν.real {ω' | G ω' ∈ C}) :
    1 / 2 ≤ μ.real {ω | X ω ∈ subgaussianComparisonConst • C} := by
  have hcl_prob : 7 / 8 ≤ (stdGaussian E).real (closure C) := by
    have hpre : ν.real {ω' | G ω' ∈ C} ≤ ν.real (G ⁻¹' closure C) :=
      measureReal_mono fun _ hω' ↦ subset_closure hω'
    have hmap : (stdGaussian E).real (closure C) = ν.real (G ⁻¹' closure C) := by
      simp [Measure.real, ← hG.map_eq,
        Measure.map_apply_of_aemeasurable hG.aemeasurable isClosed_closure.measurableSet]
    linarith
  have hneg_prob : 7 / 8 ≤ (stdGaussian E).real (-closure C) := by
    have hsymm : (stdGaussian E).map (fun g : E ↦ -g) = stdGaussian E :=
      IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
    have hm_eq : (stdGaussian E) (-closure C) = (stdGaussian E) (closure C) := calc
      (stdGaussian E) (-closure C)
          = (stdGaussian E) ((fun g : E ↦ -g) ⁻¹' closure C) := rfl
      _ = ((stdGaussian E).map (fun g : E ↦ -g)) (closure C) :=
          (Measure.map_apply measurable_neg isClosed_closure.measurableSet).symm
      _ = (stdGaussian E) (closure C) := by rw [hsymm]
    have heq : (stdGaussian E).real (-closure C) = (stdGaussian E).real (closure C) := by
      simp only [Measure.real, hm_eq]
    linarith
  let K : Set E := closure C ∩ -closure C
  have hK_closed : IsClosed K := isClosed_closure.inter isClosed_closure.neg
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_conv : Convex ℝ K := hC.closure.inter hC.closure.neg
  have hK_symm : ∀ z ∈ K, -z ∈ K := fun z ⟨hz1, hz2⟩ ↦
    ⟨Set.mem_neg.mp hz2, Set.mem_neg.mpr (by simpa using hz1)⟩
  have hK_prob : 3 / 4 ≤ (stdGaussian E).real K := by
    have hKc : Kᶜ = (closure C)ᶜ ∪ (-closure C)ᶜ := Set.compl_inter _ _
    have hKc_le : (stdGaussian E).real Kᶜ ≤ 1 / 4 := by
      calc (stdGaussian E).real Kᶜ
          ≤ (stdGaussian E).real (closure C)ᶜ + (stdGaussian E).real (-closure C)ᶜ :=
            hKc ▸ measureReal_union_le _ _
        _ = (1 - (stdGaussian E).real (closure C)) + (1 - (stdGaussian E).real (-closure C)) := by
            rw [probReal_compl_eq_one_sub isClosed_closure.measurableSet,
              probReal_compl_eq_one_sub isClosed_closure.neg.measurableSet]
        _ ≤ 1 / 4 := by linarith
    rw [← compl_compl K, probReal_compl_eq_one_sub hK_meas.compl]; linarith
  have hK_ne : K.Nonempty := by
    by_contra hK_emp
    rw [Set.not_nonempty_iff_eq_empty] at hK_emp
    rw [hK_emp, measureReal_empty] at hK_prob; norm_num at hK_prob
  have h0K : (0 : E) ∈ K := by
    obtain ⟨z₀, hz₀⟩ := hK_ne
    have hmid := hK_conv hz₀ (hK_symm z₀ hz₀) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  let P : Set E := {y : E | ∀ z ∈ K, |⟪y, z⟫| ≤ 1}
  have h0P : (0 : E) ∈ P := fun _ _ ↦ by simp
  have hP_norm : ∀ y ∈ P, ‖y‖ ≤ 3 := fun y hy ↦
    norm_le_three_of_abs_inner_le_one hK_meas hK_prob hy
  have hP_bdd : ∀ x : E, BddAbove ((fun y ↦ |⟪y, x⟫|) '' P) := fun x ↦
    ⟨3 * ‖x‖, by
      rintro _ ⟨y, hyP, rfl⟩
      exact (abs_real_inner_le_norm y x).trans
        (mul_le_mul_of_nonneg_right (hP_norm y hyP) (norm_nonneg x))⟩
  let p : Seminorm ℝ E := polarSeminorm K h0P hP_bdd
  have hp_apply : ∀ x : E, p x = sSup ((fun y ↦ |⟪y, x⟫|) '' P) := fun _ ↦ rfl
  have hball_sub_K : {z : E | p z < 1} ⊆ K := fun z hz ↦ by
    by_contra hzK
    obtain ⟨f, u, hfK, hfz⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hzK
    have hu_pos : 0 < u := by simpa using hfK 0 h0K
    let y₀ : E := (InnerProductSpace.toDual ℝ E).symm f
    have hy₀ : ∀ w : E, ⟪y₀, w⟫ = f w := fun w ↦ by
      change InnerProductSpace.toDual ℝ E y₀ w = f w; simp [y₀]
    let y : E := u⁻¹ • y₀
    have hyP : y ∈ P := fun a ha ↦ by
      rw [real_inner_smul_left, hy₀, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
      have habs : |f a| ≤ u := abs_le.mpr
        ⟨by have := hfK (-a) (hK_symm a ha); rw [map_neg] at this; linarith, (hfK a ha).le⟩
      exact (mul_le_mul_of_nonneg_left habs (inv_pos.mpr hu_pos).le).trans_eq
        (inv_mul_cancel₀ hu_pos.ne')
    have hgt : 1 < |⟪y, z⟫| := by
      rw [real_inner_smul_left, hy₀, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
        abs_of_pos (hu_pos.trans hfz), ← div_eq_inv_mul, one_lt_div hu_pos]
      exact hfz
    have hle : |⟪y, z⟫| ≤ p z := hp_apply z ▸ le_csSup (hP_bdd z) ⟨y, hyP, rfl⟩
    exact not_lt_of_ge hle (hz.trans hgt)
  have hball_open : IsOpen {z : E | p z < 1} := isOpen_Iio.preimage (continuous_seminorm p)
  have h0_ball : (0 : E) ∈ {z : E | p z < 1} := by simp [map_zero]
  have hball_int_cl : {z : E | p z < 1} ⊆ interior (closure C) :=
    interior_maximal (hball_sub_K.trans Set.inter_subset_left) hball_open
  have hball_sub_C : {z : E | p z < 1} ⊆ C :=
    (hball_int_cl.trans_eq (interior_closure_eq_interior_of_nonempty_interior_closure hC
      ⟨0, hball_int_cl h0_ball⟩)).trans interior_subset
  have hp_prob : 3 / 4 ≤ (stdGaussian E).real {g : E | p g ≤ 1} :=
    hK_prob.trans <| measureReal_mono fun g hg ↦ by
      rw [mem_ofPred_eq, hp_apply]
      exact csSup_le ⟨0, 0, h0P, by simp⟩ fun _ ⟨y, hyP, heq⟩ ↦ heq ▸ hyP g hg
  have hp_borell : ∫ g, p g ∂stdGaussian E ≤ borellSeminormConst :=
    integral_seminorm_stdGaussian_le_borellSeminormConst p hp_prob
  obtain ⟨hpX_int, _, hpX_le⟩ := integral_seminorm_le_subgaussianSeminormConst_mul_stdGaussian
    p hX ⟨aemeasurable_id, Measure.map_id⟩
  set M : ℝ := borellSeminormConst * subgaussianSeminormConst
  have hM_pos : 0 < M := mul_pos borellSeminormConst_pos subgaussianSeminormConst_pos
  have hpX_M : ∫ ω, p (X ω) ∂μ ≤ M := by
    have hid : ∫ g, p (id g) ∂stdGaussian E = ∫ g, p g ∂stdGaussian E := rfl
    rw [hid] at hpX_le
    exact hpX_le.trans ((mul_le_mul_of_nonneg_left hp_borell
      subgaussianSeminormConst_pos.le).trans_eq (mul_comm _ _))
  have hmarkov : μ.real {ω | 2 * M < p (X ω)} ≤ 1 / 2 := by
    have hge := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ apply_nonneg p (X ω)) hpX_int (2 * M)
    have hsub : μ.real {ω | 2 * M < p (X ω)} ≤ μ.real {ω | 2 * M ≤ p (X ω)} :=
      measureReal_mono fun _ (hω : 2 * M < _) ↦ hω.le
    have hmul : (2 * M) * μ.real {ω | 2 * M < p (X ω)} ≤ M :=
      (mul_le_mul_of_nonneg_left hsub (by positivity)).trans (hge.trans hpX_M)
    linarith [(le_div_iff₀' (by positivity : 0 < 2 * M)).mpr hmul,
      show M / (2 * M) = (1 / 2 : ℝ) by field_simp [hM_pos.ne']]
  have hprob_le_2M : 1 / 2 ≤ μ.real {ω | p (X ω) ≤ 2 * M} := by
    have hnm : NullMeasurableSet {ω | 2 * M < p (X ω)} μ :=
      hpX_int.aemeasurable.nullMeasurable measurableSet_Ioi
    rw [show {ω | p (X ω) ≤ 2 * M} = {ω | 2 * M < p (X ω)}ᶜ by ext ω; simp [not_lt],
      probReal_compl_eq_one_sub₀ hnm]
    linarith
  set L : ℝ := subgaussianComparisonConst
  have hL_pos : 0 < L := subgaussianComparisonConst_pos
  have h2M_lt_L : 2 * M < L := two_mul_borell_mul_subgaussian_lt_comparisonConst
  refine hprob_le_2M.trans (measureReal_mono fun ω (hω : p (X ω) ≤ 2 * M) ↦ ?_)
  have hp_inv : p (L⁻¹ • X ω) < 1 := by
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hL_pos.le]
    exact (inv_mul_lt_iff₀ hL_pos).mpr (by linarith)
  exact ⟨L⁻¹ • X ω, hball_sub_C hp_inv, smul_inv_smul₀ hL_pos.ne' (X ω)⟩

/-- **Sub-Gaussian convex-set dilation comparison lemma** (Lemma 0.2 of `arXiv:2610.07876v1`).
There exists a positive universal constant `L` such that for every dimension `N`, every
`1`-sub-Gaussian random vector `X` in `ℝ^N`, every standard Gaussian vector `G` in `ℝ^N`, and
every convex set `C ⊆ ℝ^N` with `ℙ(G ∈ C) ≥ 7 / 8`, one has `ℙ(X ∈ L • C) ≥ 1 / 2`. -/
theorem exists_universal_const_prob_mem_smul_convex_ge_half :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ν : Measure Ω') [IsProbabilityMeasure ν]
        (X : Ω → EuclideanSpace ℝ (Fin N))
        (G : Ω' → EuclideanSpace ℝ (Fin N))
        (C : Set (EuclideanSpace ℝ (Fin N))),
        IsSubgaussianVec X 1 μ →
        HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) ν →
        Convex ℝ C →
        7 / 8 ≤ ν.real {ω' | G ω' ∈ C} →
        1 / 2 ≤ μ.real {ω | X ω ∈ L • C} := by
  refine ⟨subgaussianComparisonConst, subgaussianComparisonConst_pos, ?_⟩
  intro N Ω Ω' _ _ μ _ ν _ X G C hX hG hC hGC
  exact prob_mem_smul_convex_ge_half hX hG hC hGC

end ConvexSetComparison

end Papers.arxiv_2610_07876
