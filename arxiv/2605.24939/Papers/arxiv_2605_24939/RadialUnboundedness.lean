module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2605_24939.KLLogit

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Radial Unboundedness of Relative Entropy for Log-Linear Policies

Maximizer-set assumptions (`asp:app:mdp:max_set_affine`, `asp:app:mdp:max_set_simplex`), full
affine span equivalence (`rem:app:mdp:affine_span`), uniform radial unboundedness on compact
subsets of directions, and radial unboundedness of `θ ↦ KL(π_θ(·|s) | μ)` in both the affine
and simplex parameterizations for `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.argmaxFeatureSet`, `Papers.arxiv_2605_24939.AspAffineMaxSet`,
  `Papers.arxiv_2605_24939.AspSimplexMaxSet`: feature inner-product maximizer sets and the
  affine and simplex null-maximizer-set assumptions.
- `Papers.arxiv_2605_24939.fullAffineSpan_iff_forall_not_const`,
  `Papers.arxiv_2605_24939.AspAffineMaxSet.fullAffineSpan`: equivalence between non-constancy
  along all unit directions and full affine span (`rem:app:mdp:affine_span`).
- `Papers.arxiv_2605_24939.klDiv_piTheta_ge_of_isCompact`: uniform divergence growth along rays
  from any compact subset of directions.
- `Papers.arxiv_2605_24939.klDiv_piTheta_ge_of_norm_ge`,
  `Papers.arxiv_2605_24939.tendsto_klDiv_piTheta_affine`: radial unboundedness in the affine
  case (`thm:main:mdp:Radial_unboundedness_of_relative_entropy`).
- `Papers.arxiv_2605_24939.piTheta_perpOnes_eq`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_ge_of_norm_perpOnes_ge`,
  `Papers.arxiv_2605_24939.tendsto_klDiv_piTheta_simplex`: projection invariance on the
  simplex and radial unboundedness orthogonal to `onesVec p`
  (`thm:main:mdp:Radial_unboundedness_of_relative_entropy_in_subspace_simplex`).

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `asp:app:mdp:max_set_affine` (`L332–339`), `rem:app:mdp:affine_span` (`L1201–1227`),
  `thm:main:mdp:Radial_unboundedness_of_relative_entropy` (`L348–356`, `L1230–1304`).
- `asp:app:mdp:max_set_simplex` (`L417–425`),
  `thm:main:mdp:Radial_unboundedness_of_relative_entropy_in_subspace_simplex` (`L429–437`,
  `L1362–1442`). In the proof of the simplex theorem, `L1371` writes `‖θ‖₂` for `‖θ_⊥‖₂` and
  `L1435` cites `asp:app:mdp:max_set_affine` in place of `asp:app:mdp:max_set_simplex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2605_24939

/-! ### Maximizer Sets and Null-Maximizer Assumptions -/

section MaximizerAssumptions

/-- Set of actions maximizing the linear feature inner product `a ↦ ⟪u, g (s, a)⟫_ℝ`. -/
def argmaxFeatureSet {S A : Type*} {p : ℕ} (g : S × A → EuclideanSpace ℝ (Fin p)) (s : S)
    (u : EuclideanSpace ℝ (Fin p)) : Set A :=
  {a : A | ∀ a' : A, ⟪u, g (s, a')⟫_ℝ ≤ ⟪u, g (s, a)⟫_ℝ}

theorem argmaxFeatureSet_def {S A : Type*} {p : ℕ} (g : S × A → EuclideanSpace ℝ (Fin p))
    (s : S) (u : EuclideanSpace ℝ (Fin p)) :
    argmaxFeatureSet g s u = {a : A | ∀ a' : A, ⟪u, g (s, a')⟫_ℝ ≤ ⟪u, g (s, a)⟫_ℝ} := by
  rfl

@[simp]
theorem mem_argmaxFeatureSet_iff {S A : Type*} {p : ℕ} (g : S × A → EuclideanSpace ℝ (Fin p))
    (s : S) (u : EuclideanSpace ℝ (Fin p)) (a : A) :
    a ∈ argmaxFeatureSet g s u ↔ ∀ a' : A, ⟪u, g (s, a')⟫_ℝ ≤ ⟪u, g (s, a)⟫_ℝ :=
  Iff.rfl

theorem isClosed_argmaxFeatureSet {S A : Type*} {p : ℕ} [TopologicalSpace A]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (s : S) (hg_cont : Continuous (fun a ↦ g (s, a)))
    (u : EuclideanSpace ℝ (Fin p)) :
    IsClosed (argmaxFeatureSet g s u) := by
  have h_eq : argmaxFeatureSet g s u =
      ⋂ a' : A, {a : A | ⟪u, g (s, a')⟫_ℝ ≤ ⟪u, g (s, a)⟫_ℝ} := by
    ext a
    simp [mem_argmaxFeatureSet_iff]
  rw [h_eq]
  refine isClosed_iInter fun a' ↦ ?_
  exact isClosed_Ici.preimage (continuous_const.inner (𝕜 := ℝ) hg_cont)

theorem measurableSet_argmaxFeatureSet {S A : Type*} {p : ℕ} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (g : S × A → EuclideanSpace ℝ (Fin p)) (s : S)
    (hg_cont : Continuous (fun a ↦ g (s, a))) (u : EuclideanSpace ℝ (Fin p)) :
    MeasurableSet (argmaxFeatureSet g s u) :=
  (isClosed_argmaxFeatureSet g s hg_cont u).measurableSet

/-- Affine null-maximizer assumption (`asp:app:mdp:max_set_affine`): for every state `s`,
`a ↦ g (s, a)` is continuous and the maximizer set of `a ↦ ⟪u, g (s, a)⟫_ℝ` has `μ`-measure zero
for every unit vector `u ∈ S^{p-1}`. -/
def AspAffineMaxSet {S A : Type*} {p : ℕ} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (g : S × A → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ s, Continuous (fun a ↦ g (s, a))) ∧
    ∀ s, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, μ (argmaxFeatureSet g s u) = 0

theorem aspAffineMaxSet_def {S A : Type*} {p : ℕ} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (g : S × A → EuclideanSpace ℝ (Fin p)) :
    AspAffineMaxSet μ g =
      ((∀ s, Continuous (fun a ↦ g (s, a))) ∧
        ∀ s, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
          μ (argmaxFeatureSet g s u) = 0) := by
  rfl

theorem aspAffineMaxSet_iff {S A : Type*} {p : ℕ} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (g : S × A → EuclideanSpace ℝ (Fin p)) :
    AspAffineMaxSet μ g ↔
      (∀ s, Continuous (fun a ↦ g (s, a))) ∧
        ∀ s, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
          μ (argmaxFeatureSet g s u) = 0 :=
  Iff.rfl

theorem AspAffineMaxSet.continuous {S A : Type*} {p : ℕ} [TopologicalSpace A]
    [MeasurableSpace A] {μ : Measure A} {g : S × A → EuclideanSpace ℝ (Fin p)}
    (h : AspAffineMaxSet μ g) (s : S) : Continuous (fun a ↦ g (s, a)) :=
  h.1 s

theorem AspAffineMaxSet.measure_argmaxFeatureSet_eq_zero {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [MeasurableSpace A] {μ : Measure A}
    {g : S × A → EuclideanSpace ℝ (Fin p)} (h : AspAffineMaxSet μ g) (s : S)
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    μ (argmaxFeatureSet g s u) = 0 :=
  h.2 s u hu

/-- Simplex null-maximizer assumption (`asp:app:mdp:max_set_simplex`): `g (s, a)` lies in the
probability simplex `Δ_{p-1}`, `a ↦ g (s, a)` is continuous, and the maximizer set of
`a ↦ ⟪u, g (s, a)⟫_ℝ` has `μ`-measure zero for every nonzero `u ⊥ onesVec p`. -/
def AspSimplexMaxSet {S A : Type*} {p : ℕ} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (g : S × A → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ s a, ∑ i : Fin p, g (s, a) i = 1) ∧
    (∀ s a i, 0 ≤ g (s, a) i) ∧
    (∀ s, Continuous (fun a ↦ g (s, a))) ∧
    ∀ s, ∀ u : EuclideanSpace ℝ (Fin p), u ≠ 0 → ⟪u, onesVec p⟫_ℝ = 0 →
      μ (argmaxFeatureSet g s u) = 0

theorem aspSimplexMaxSet_def {S A : Type*} {p : ℕ} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (g : S × A → EuclideanSpace ℝ (Fin p)) :
    AspSimplexMaxSet μ g =
      ((∀ s a, ∑ i : Fin p, g (s, a) i = 1) ∧
        (∀ s a i, 0 ≤ g (s, a) i) ∧
        (∀ s, Continuous (fun a ↦ g (s, a))) ∧
        ∀ s, ∀ u : EuclideanSpace ℝ (Fin p), u ≠ 0 → ⟪u, onesVec p⟫_ℝ = 0 →
          μ (argmaxFeatureSet g s u) = 0) := by
  rfl

theorem aspSimplexMaxSet_iff {S A : Type*} {p : ℕ} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (g : S × A → EuclideanSpace ℝ (Fin p)) :
    AspSimplexMaxSet μ g ↔
      (∀ s a, ∑ i : Fin p, g (s, a) i = 1) ∧
        (∀ s a i, 0 ≤ g (s, a) i) ∧
        (∀ s, Continuous (fun a ↦ g (s, a))) ∧
        ∀ s, ∀ u : EuclideanSpace ℝ (Fin p), u ≠ 0 → ⟪u, onesVec p⟫_ℝ = 0 →
          μ (argmaxFeatureSet g s u) = 0 :=
  Iff.rfl

theorem AspSimplexMaxSet.sum_eq_one {S A : Type*} {p : ℕ} [TopologicalSpace A]
    [MeasurableSpace A] {μ : Measure A} {g : S × A → EuclideanSpace ℝ (Fin p)}
    (h : AspSimplexMaxSet μ g) (s : S) (a : A) : ∑ i : Fin p, g (s, a) i = 1 :=
  h.1 s a

theorem AspSimplexMaxSet.nonneg {S A : Type*} {p : ℕ} [TopologicalSpace A]
    [MeasurableSpace A] {μ : Measure A} {g : S × A → EuclideanSpace ℝ (Fin p)}
    (h : AspSimplexMaxSet μ g) (s : S) (a : A) (i : Fin p) : 0 ≤ g (s, a) i :=
  h.2.1 s a i

theorem AspSimplexMaxSet.continuous {S A : Type*} {p : ℕ} [TopologicalSpace A]
    [MeasurableSpace A] {μ : Measure A} {g : S × A → EuclideanSpace ℝ (Fin p)}
    (h : AspSimplexMaxSet μ g) (s : S) : Continuous (fun a ↦ g (s, a)) :=
  h.2.2.1 s

theorem AspSimplexMaxSet.measure_argmaxFeatureSet_eq_zero {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [MeasurableSpace A] {μ : Measure A}
    {g : S × A → EuclideanSpace ℝ (Fin p)} (h : AspSimplexMaxSet μ g) (s : S)
    {u : EuclideanSpace ℝ (Fin p)} (hu_ne : u ≠ 0) (hu_orth : ⟪u, onesVec p⟫_ℝ = 0) :
    μ (argmaxFeatureSet g s u) = 0 :=
  h.2.2.2 s u hu_ne hu_orth

end MaximizerAssumptions

/-! ### Full Affine Span Equivalence -/

section AffineSpan

private lemma nonempty_of_isProbabilityMeasure {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] : Nonempty A := by
  by_contra h
  have : IsEmpty A := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr this, measure_empty] at h1
  exact zero_ne_one h1

/-- Equivalence between non-constancy of `a ↦ ⟪u, g (s, a)⟫_ℝ` for every unit vector `u` and
full affine span of `{g (s, a) : a ∈ A}` (`rem:app:mdp:affine_span`). -/
theorem fullAffineSpan_iff_forall_not_const {S A : Type*} {p : ℕ} [Nonempty A]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (s : S) :
    (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        ¬ ∃ c : ℝ, ∀ a : A, ⟪u, g (s, a)⟫_ℝ = c) ↔
      Submodule.span ℝ
        {v : EuclideanSpace ℝ (Fin p) | ∃ a a' : A, v = g (s, a) - g (s, a')} = ⊤ := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
    Submodule.span ℝ {v : EuclideanSpace ℝ (Fin p) | ∃ a a' : A, v = g (s, a) - g (s, a')}
  constructor
  · intro h_not_const
    by_contra hV
    have hV_orth : Vᗮ ≠ ⊥ := by
      intro hbot
      have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := V)
      rw [hbot, sup_bot_eq] at hsup
      exact hV hsup
    obtain ⟨m, hm_orth, hm_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth
    let u : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
    have hm_norm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
    have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hm_norm_pos.le), inv_mul_cancel₀ hm_norm_pos.ne']
    obtain ⟨a₀⟩ := ‹Nonempty A›
    refine h_not_const u hu_sphere ⟨⟪u, g (s, a₀)⟫_ℝ, fun a ↦ ?_⟩
    have hmem : g (s, a) - g (s, a₀) ∈ V := Submodule.subset_span ⟨a, a₀, rfl⟩
    have h_inner_m : ⟪m, g (s, a) - g (s, a₀)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hm_orth _ hmem
    have h_inner_u : ⟪u, g (s, a)⟫_ℝ - ⟪u, g (s, a₀)⟫_ℝ = 0 := by
      rw [← inner_sub_right, real_inner_smul_left, h_inner_m, mul_zero]
    exact sub_eq_zero.mp h_inner_u
  · intro hV u hu_sphere ⟨c, hc⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sphere
    have hu_mem : u ∈ V := by dsimp only [V]; rw [hV]; exact Submodule.mem_top
    have h_orth : ∀ v ∈ V, ⟪u, v⟫_ℝ = 0 := by
      intro v hv
      refine Submodule.span_induction (p := fun w _ ↦ ⟪u, w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv
      · rintro w ⟨a, a', rfl⟩
        rw [inner_sub_right, hc a, hc a', sub_self]
      · exact inner_zero_right u
      · intro x y _ _ hx hy
        rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx
        rw [real_inner_smul_right, hx, mul_zero]
    have h_uu : ⟪u, u⟫_ℝ = 0 := h_orth u hu_mem
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h_uu
    exact one_ne_zero h_uu

/-- `AspAffineMaxSet` implies non-constancy along every unit direction and hence full affine
span (`rem:app:mdp:affine_span`). -/
theorem AspAffineMaxSet.fullAffineSpan {S A : Type*} {p : ℕ} [TopologicalSpace A]
    [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {g : S × A → EuclideanSpace ℝ (Fin p)} (hg : AspAffineMaxSet μ g) (s : S) :
    (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        ¬ ∃ c : ℝ, ∀ a : A, ⟪u, g (s, a)⟫_ℝ = c) ∧
      Submodule.span ℝ
        {v : EuclideanSpace ℝ (Fin p) | ∃ a a' : A, v = g (s, a) - g (s, a')} = ⊤ := by
  have : Nonempty A := nonempty_of_isProbabilityMeasure μ
  have h1 : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      ¬ ∃ c : ℝ, ∀ a : A, ⟪u, g (s, a)⟫_ℝ = c := by
    intro u hu ⟨c, hc⟩
    have huniv : argmaxFeatureSet g s u = Set.univ := by
      ext a
      simp only [mem_argmaxFeatureSet_iff, Set.mem_univ, iff_true]
      intro a'
      rw [hc a', hc a]
    have h0 : μ (argmaxFeatureSet g s u) = 0 := hg.measure_argmaxFeatureSet_eq_zero s hu
    rw [huniv, measure_univ] at h0
    exact one_ne_zero h0
  exact ⟨h1, (fullAffineSpan_iff_forall_not_const g s).mp h1⟩

end AffineSpan

/-! ### Uniform Radial Unboundedness on Compact Subsets of the Unit Sphere -/

section CompactSphere

private lemma neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) : -1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · by_cases hx1 : x ≤ 1
    · have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      rw [Real.log_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hx_pos.le
      rw [mul_sub, mul_inv_cancel₀ hx_pos.ne', mul_one, mul_neg] at hmul
      linarith
    · have hlog : 0 ≤ Real.log x := Real.log_nonneg (le_of_not_ge hx1)
      linarith [mul_nonneg hx_pos.le hlog]

private lemma measureReal_piTheta_eq_setIntegral
    {S A : Type*} {p : ℕ} [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) {E : Set A} (hE : MeasurableSet E) :
    (piTheta μ g hg hg_bdd θ s).real E =
      ∫ a in E, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ∂μ := by
  let f := featureScore g hg hg_bdd θ
  have h1 : (piTheta μ g hg hg_bdd θ s).real E =
      ∫ a, E.indicator (fun _ ↦ (1 : ℝ)) a ∂(piTheta μ g hg hg_bdd θ s) := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, piTheta_def, integral_softmaxPolicy, ← integral_indicator hE]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  by_cases ha : a ∈ E <;> simp [ha]

private lemma piTheta_compl_le_of_ball
    {S A : Type*} {p : ℕ} [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (s : S)
    {u₀ : EuclideanSpace ℝ (Fin p)} {φ_max ε : ℝ}
    {A' A'' : Set A} (hA'_meas : MeasurableSet A') (hA''_meas : MeasurableSet A'')
    (hA'_eq : A' = {a : A | φ_max - ε < ⟪u₀, g (s, a)⟫_ℝ})
    (hA''_eq : A'' = {a : A | φ_max - ε / 4 < ⟪u₀, g (s, a)⟫_ℝ})
    (hA''_pos : 0 < μ.real A'')
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ Metric.ball u₀ (ε / 4))
    {r : ℝ} (hr : 0 ≤ r) :
    (piTheta μ g hg hg_bdd (r • u) s).real A'ᶜ ≤ Real.exp (-r * ε / 4) / μ.real A'' := by
  let f := featureScore g hg hg_bdd (r • u)
  have hu_norm : ‖u - u₀‖ < ε / 4 := mem_ball_iff_norm.mp hu
  have h_diff : ∀ a : A, |⟪u, g (s, a)⟫_ℝ - ⟪u₀, g (s, a)⟫_ℝ| < ε / 4 := by
    intro a
    rw [← inner_sub_left]
    calc |⟪u - u₀, g (s, a)⟫_ℝ|
        ≤ ‖u - u₀‖ * ‖g (s, a)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u - u₀‖ * 1 := mul_le_mul_of_nonneg_left (hg_bdd s a) (norm_nonneg _)
      _ = ‖u - u₀‖ := mul_one _
      _ < ε / 4 := hu_norm
  have hint_exp : Integrable (fun a ↦ Real.exp (f (s, a))) μ := by
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        (f.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (Real.exp ‖f‖) (.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (f.norm_coe_le_norm (s, a)))
  have h_num : ∫ a in A'ᶜ, Real.exp (f (s, a)) ∂μ ≤ Real.exp (r * (φ_max - 3 * ε / 4)) := by
    have h_pt : ∀ a ∈ A'ᶜ, Real.exp (f (s, a)) ≤ Real.exp (r * (φ_max - 3 * ε / 4)) := by
      intro a ha
      rw [hA'_eq, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ha
      have ha_diff := (abs_lt.mp (h_diff a)).2
      have h_lin : f (s, a) ≤ r * (φ_max - 3 * ε / 4) := by
        rw [featureScore_apply, real_inner_smul_left]
        refine mul_le_mul_of_nonneg_left ?_ hr
        linarith
      exact Real.exp_le_exp.mpr h_lin
    calc ∫ a in A'ᶜ, Real.exp (f (s, a)) ∂μ
        ≤ ∫ _a in A'ᶜ, Real.exp (r * (φ_max - 3 * ε / 4)) ∂μ :=
          setIntegral_mono_on hint_exp.integrableOn (integrableOn_const) hA'_meas.compl h_pt
      _ = μ.real A'ᶜ * Real.exp (r * (φ_max - 3 * ε / 4)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (r * (φ_max - 3 * ε / 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc μ.real A'ᶜ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
            _ = 1 := probReal_univ
      _ = Real.exp (r * (φ_max - 3 * ε / 4)) := one_mul _
  have h_den : μ.real A'' * Real.exp (r * (φ_max - ε / 2)) ≤ softmaxPartition μ f s := by
    have h_pt : ∀ a ∈ A'', Real.exp (r * (φ_max - ε / 2)) ≤ Real.exp (f (s, a)) := by
      intro a ha
      rw [hA''_eq, Set.mem_ofPred_eq] at ha
      have ha_diff := (abs_lt.mp (h_diff a)).1
      have h_lin : r * (φ_max - ε / 2) ≤ f (s, a) := by
        rw [featureScore_apply, real_inner_smul_left]
        refine mul_le_mul_of_nonneg_left ?_ hr
        linarith
      exact Real.exp_le_exp.mpr h_lin
    rw [softmaxPartition_def]
    calc μ.real A'' * Real.exp (r * (φ_max - ε / 2))
        = ∫ _a in A'', Real.exp (r * (φ_max - ε / 2)) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ a in A'', Real.exp (f (s, a)) ∂μ :=
          setIntegral_mono_on integrableOn_const hint_exp.integrableOn hA''_meas h_pt
      _ ≤ ∫ a, Real.exp (f (s, a)) ∂μ :=
          setIntegral_le_integral hint_exp (.of_forall fun a ↦ (Real.exp_pos _).le)
  have hden_pos : 0 < μ.real A'' * Real.exp (r * (φ_max - ε / 2)) :=
    mul_pos hA''_pos (Real.exp_pos _)
  have hZ_inv : (softmaxPartition μ f s)⁻¹ ≤
      (μ.real A'' * Real.exp (r * (φ_max - ε / 2)))⁻¹ :=
    inv_anti₀ hden_pos h_den
  rw [measureReal_piTheta_eq_setIntegral μ g hg hg_bdd (r • u) s hA'_meas.compl]
  have hdens : (∫ a in A'ᶜ, softmaxDensity μ f s a ∂μ) =
      (softmaxPartition μ f s)⁻¹ * ∫ a in A'ᶜ, Real.exp (f (s, a)) ∂μ := by
    simp_rw [softmaxDensity_def]
    exact integral_const_mul _ _
  rw [hdens]
  calc (softmaxPartition μ f s)⁻¹ * ∫ a in A'ᶜ, Real.exp (f (s, a)) ∂μ
      ≤ (μ.real A'' * Real.exp (r * (φ_max - ε / 2)))⁻¹ *
          Real.exp (r * (φ_max - 3 * ε / 4)) := by
        refine mul_le_mul hZ_inv h_num ?_ (inv_nonneg.mpr hden_pos.le)
        exact setIntegral_nonneg hA'_meas.compl fun a _ ↦ (Real.exp_pos _).le
    _ = Real.exp (-r * ε / 4) / μ.real A'' := by
        rw [mul_inv, div_eq_mul_inv, ← Real.exp_neg]
        calc (μ.real A'')⁻¹ * Real.exp (-(r * (φ_max - ε / 2))) *
              Real.exp (r * (φ_max - 3 * ε / 4))
            = (Real.exp (-(r * (φ_max - ε / 2))) *
                Real.exp (r * (φ_max - 3 * ε / 4))) * (μ.real A'')⁻¹ := by ring
          _ = Real.exp (-(r * (φ_max - ε / 2)) + r * (φ_max - 3 * ε / 4)) *
                (μ.real A'')⁻¹ := by rw [← Real.exp_add]
          _ = Real.exp (-r * ε / 4) * (μ.real A'')⁻¹ := by congr 2; ring

private lemma toReal_klDiv_piTheta_ge_of_measureReal_compl_le
    {S A : Type*} {p : ℕ} [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) (s : S)
    {M : ℝ} {A' : Set A} (hA'_meas : MeasurableSet A')
    (hq0 : 0 < μ.real A') (hq_lt : μ.real A' < Real.exp (-(4 / 3) * (max M 0 + 2)))
    (hcompl : (piTheta μ g hg hg_bdd θ s).real A'ᶜ ≤ 1 / 4) :
    M ≤ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal := by
  let π := piTheta μ g hg hg_bdd θ s
  have hfin : klDiv π μ ≠ ∞ := by
    dsimp [π]
    rw [piTheta_def]
    exact klDiv_softmaxPolicy_mu_ne_top μ (featureScore g hg hg_bdd θ) s
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hq1 : μ.real A' < 1 :=
    hq_lt.trans (Real.exp_lt_one_iff.mpr (by linarith))
  have hp_ge : 3 / 4 ≤ π.real A' := by
    have hcomp := probReal_compl_eq_one_sub (μ := π) hA'_meas
    linarith
  have hp_pos : 0 < π.real A' := by linarith
  have hp_le1 : π.real A' ≤ 1 := measureReal_le_one
  have h_bin := binaryKL_measureReal_le_klDiv π μ hA'_meas
  rw [binaryKL_of_pos_of_lt_one ⟨π.real A', by simp⟩ hq0 hq1] at h_bin
  have h_real : π.real A' * Real.log (π.real A' / μ.real A') +
      (1 - π.real A') * Real.log ((1 - π.real A') / (1 - μ.real A')) ≤
      (klDiv π μ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp h_bin
  have h_term1 : π.real A' * Real.log (π.real A' / μ.real A') =
      π.real A' * Real.log (π.real A') - π.real A' * Real.log (μ.real A') := by
    rw [Real.log_div hp_pos.ne' hq0.ne', mul_sub]
  have h_term2 : (1 - π.real A') * Real.log ((1 - π.real A') / (1 - μ.real A')) =
      (1 - π.real A') * Real.log (1 - π.real A') -
        (1 - π.real A') * Real.log (1 - μ.real A') := by
    rcases (sub_nonneg.mpr hp_le1).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (sub_pos.mpr hq1).ne', mul_sub]
  have h_ent1 : -1 ≤ π.real A' * Real.log (π.real A') :=
    neg_one_le_mul_log hp_pos.le
  have h_ent2 : -1 ≤ (1 - π.real A') * Real.log (1 - π.real A') :=
    neg_one_le_mul_log (sub_nonneg.mpr hp_le1)
  have h_log_1mq : Real.log (1 - μ.real A') ≤ 0 :=
    Real.log_nonpos (sub_pos.mpr hq1).le (by linarith)
  have h_ent3 : 0 ≤ -((1 - π.real A') * Real.log (1 - μ.real A')) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp_le1) h_log_1mq)
  have h_log_q : Real.log (μ.real A') < -(4 / 3) * (max M 0 + 2) :=
    (Real.log_lt_iff_lt_exp hq0).mpr hq_lt
  have h_neg_log_q : (4 / 3) * (max M 0 + 2) < -Real.log (μ.real A') := by linarith
  have h_neg_log_q_pos : 0 < -Real.log (μ.real A') := by linarith
  have h_ent4 : (3 / 4) * (-Real.log (μ.real A')) ≤ -(π.real A' * Real.log (μ.real A')) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_right hp_ge h_neg_log_q_pos.le
  have hM_le : M ≤ (3 / 4) * (-Real.log (μ.real A')) - 2 := by
    linarith [le_max_left M 0]
  linarith

/-- Uniform radial lower bound on `klDiv (piTheta μ g hg hg_bdd (r • u) s) μ` over any compact
subset `K` of directions where `μ (argmaxFeatureSet g s u) = 0`. -/
theorem klDiv_piTheta_ge_of_isCompact
    {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (s : S) (hg_cont : Continuous (fun a ↦ g (s, a)))
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK_compact : IsCompact K)
    (hK_null : ∀ u ∈ K, μ (argmaxFeatureSet g s u) = 0) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ K, ∀ r : ℝ, R ≤ r →
      M ≤ (klDiv (piTheta μ g hg hg_bdd (r • u) s) μ).toReal := by
  have : Nonempty A := nonempty_of_isProbabilityMeasure μ
  have h_local : ∀ u₀ ∈ K, ∃ δ > 0, ∃ R₀ ≥ 0, ∀ u ∈ Metric.ball u₀ δ, ∀ r : ℝ, R₀ ≤ r →
      M ≤ (klDiv (piTheta μ g hg hg_bdd (r • u) s) μ).toReal := by
    intro u₀ hu₀
    let φ : A → ℝ := fun a ↦ ⟪u₀, g (s, a)⟫_ℝ
    have hφ_cont : Continuous φ := continuous_const.inner hg_cont
    obtain ⟨a_max, -, ha_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ_cont.continuousOn
    have hmax : ∀ a : A, φ a ≤ φ a_max := fun a ↦ ha_max (Set.mem_univ a)
    let E : ℕ → Set A := fun n ↦ {a : A | φ a_max - 1 / ((n : ℝ) + 1) < φ a}
    have hE_open : ∀ n : ℕ, IsOpen (E n) := fun n ↦ isOpen_Ioi.preimage hφ_cont
    have hE_anti : Antitone E := by
      intro m n hmn a ha
      rw [Set.mem_ofPred_eq] at ha ⊢
      have hmn' : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hmnr : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact one_div_le_one_div_of_le hm1 hmnr
      linarith
    have hE_iInter : (⋂ n : ℕ, E n) = argmaxFeatureSet g s u₀ := by
      ext a
      simp only [Set.mem_iInter, mem_argmaxFeatureSet_iff, E, Set.mem_ofPred_eq]
      constructor
      · intro h a'
        have hle : φ a_max ≤ φ a := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          have hna := h n
          linarith
        exact (hmax a').trans hle
      · intro h n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [h a_max]
    have h_tendsto : Tendsto (fun n : ℕ ↦ μ (E n)) atTop (𝓝 0) := by
      have h_iInter := tendsto_measure_iInter_atTop
        (fun n ↦ (hE_open n).measurableSet.nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top μ (E 0)⟩
      rwa [hE_iInter, hK_null u₀ hu₀] at h_iInter
    let thresh : ℝ := Real.exp (-(4 / 3) * (max M 0 + 2))
    have hthresh_pos : 0 < thresh := Real.exp_pos _
    have h_ev := h_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthresh_pos))
    obtain ⟨N, hN⟩ := h_ev.exists
    let ε : ℝ := 1 / ((N : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let A' : Set A := E N
    let A'' : Set A := {a : A | φ a_max - ε / 4 < φ a}
    have hA'_open : IsOpen A' := hE_open N
    have hA''_open : IsOpen A'' := isOpen_Ioi.preimage hφ_cont
    have hA'_meas : MeasurableSet A' := hA'_open.measurableSet
    have hA''_meas : MeasurableSet A'' := hA''_open.measurableSet
    have hA'_ne : A'.Nonempty := ⟨a_max, by dsimp [A', E]; linarith⟩
    have hA''_ne : A''.Nonempty := ⟨a_max, by dsimp [A'']; linarith⟩
    have hA'_pos : 0 < μ.real A' := by
      exact ENNReal.toReal_pos (hA'_open.measure_ne_zero μ hA'_ne) (measure_ne_top μ A')
    have hA''_pos : 0 < μ.real A'' := by
      exact ENNReal.toReal_pos (hA''_open.measure_ne_zero μ hA''_ne) (measure_ne_top μ A'')
    have hA'_lt : μ.real A' < thresh :=
      ENNReal.toReal_lt_of_lt_ofReal hN
    let R₀ : ℝ := max 0 ((4 / ε) * (-Real.log (μ.real A'' / 4)))
    refine ⟨ε / 4, by positivity, R₀, le_max_left _ _, fun u hu r hr ↦ ?_⟩
    have hr0 : 0 ≤ r := (le_max_left _ _).trans hr
    have h_compl_le := piTheta_compl_le_of_ball μ g hg hg_bdd s hA'_meas hA''_meas
      rfl rfl hA''_pos hu hr0
    have h_exp_le : Real.exp (-r * ε / 4) / μ.real A'' ≤ 1 / 4 := by
      have hr_ge : (4 / ε) * (-Real.log (μ.real A'' / 4)) ≤ r := (le_max_right _ _).trans hr
      have hmul : -Real.log (μ.real A'' / 4) ≤ r * ε / 4 := by
        have h1 := mul_le_mul_of_nonneg_left hr_ge (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 4))
        have hε_ne : ε ≠ 0 := hε.ne'
        have hcalc : (ε / 4) * ((4 / ε) * (-Real.log (μ.real A'' / 4))) =
            -Real.log (μ.real A'' / 4) := by field_simp
        linarith
      have hexp : Real.exp (-r * ε / 4) ≤ μ.real A'' / 4 := by
        rw [← Real.exp_log (div_pos hA''_pos (by norm_num : (0 : ℝ) < 4))]
        exact Real.exp_le_exp.mpr (by linarith)
      exact (div_le_iff₀ hA''_pos).mpr (by linarith)
    exact toReal_klDiv_piTheta_ge_of_measureReal_compl_le μ g hg hg_bdd (r • u) s hA'_meas
      hA'_pos hA'_lt (h_compl_le.trans h_exp_le)
  choose δ hδ R_fun hR_nonneg h_ball using h_local
  have h_cover : K ⊆ ⋃ u₀ : K, Metric.ball u₀.1 (δ u₀.1 u₀.2) := by
    intro u hu
    exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδ u hu)⟩
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover
    (fun u₀ : K ↦ Metric.ball u₀.1 (δ u₀.1 u₀.2))
    (fun _ ↦ Metric.isOpen_ball) h_cover
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨0, le_rfl, fun u hu ↦ ?_⟩
    exfalso
    have hu' := ht hu
    simp at hu'
  · refine ⟨t.sup' ht_ne (fun u₀ ↦ R_fun u₀.1 u₀.2), ?_, fun u hu r hr ↦ ?_⟩
    · obtain ⟨u₀, hu₀⟩ := ht_ne
      exact (hR_nonneg u₀.1 u₀.2).trans (Finset.le_sup' (fun x : K ↦ R_fun x.1 x.2) hu₀)
    · have hu' := ht hu
      simp only [Set.mem_iUnion, exists_prop] at hu'
      obtain ⟨u₀, hu₀_mem, hu_ball⟩ := hu'
      exact h_ball u₀.1 u₀.2 u hu_ball r
        ((Finset.le_sup' (fun x : K ↦ R_fun x.1 x.2) hu₀_mem).trans hr)

end CompactSphere

/-! ### Main Radial Unboundedness Theorems (Affine and Simplex) -/

section MainTheorems

/-- Quantitative radial lower bound for `klDiv (piTheta μ g hg hg_bdd θ s) μ` under
`AspAffineMaxSet` (`thm:main:mdp:Radial_unboundedness_of_relative_entropy`). -/
theorem klDiv_piTheta_ge_of_norm_ge
    {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspAffineMaxSet μ g) (s : S) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ θ : EuclideanSpace ℝ (Fin p), R ≤ ‖θ‖ →
      M ≤ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal := by
  obtain ⟨R₀, -, hR₀⟩ := klDiv_piTheta_ge_of_isCompact μ g hg hg_bdd s
    (h_asp.continuous s) (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (fun u hu ↦ h_asp.measure_argmaxFeatureSet_eq_zero s hu) M
  refine ⟨max R₀ 1, le_trans zero_le_one (le_max_right _ _), fun θ hθ ↦ ?_⟩
  have h_norm_ge1 : 1 ≤ ‖θ‖ := (le_max_right _ _).trans hθ
  have h_norm_pos : 0 < ‖θ‖ := lt_of_lt_of_le zero_lt_one h_norm_ge1
  let u : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_norm_pos.le),
      inv_mul_cancel₀ h_norm_pos.ne']
  have h_eq : ‖θ‖ • u = θ := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ h_norm_pos.ne', one_smul]
  rw [← h_eq]
  exact hR₀ u hu_sphere ‖θ‖ ((le_max_left _ _).trans hθ)

/-- Radial unboundedness of `θ ↦ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal` under
`AspAffineMaxSet` (`thm:main:mdp:Radial_unboundedness_of_relative_entropy`). -/
theorem tendsto_klDiv_piTheta_affine
    {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspAffineMaxSet μ g) (s : S) :
    Tendsto (fun θ : EuclideanSpace ℝ (Fin p) ↦ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨R, -, hR⟩ := klDiv_piTheta_ge_of_norm_ge μ g hg hg_bdd h_asp s M
  refine Filter.eventually_comap.mpr ?_
  filter_upwards [Filter.eventually_ge_atTop R] with r hr θ hθ
  exact hR θ (hθ ▸ hr)

/-- Shift invariance of `softmaxPolicy` under state-wise constant additive shifts of the
log-weight `f (s, ·)`. -/
theorem softmaxPolicy_eq_of_sub_eq_const
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (f₁ f₂ : BoundedBorelMap (S × A) ℝ) (s : S) (c : ℝ)
    (h_eq : ∀ a : A, f₁ (s, a) = f₂ (s, a) + c) :
    softmaxPolicy μ f₁ s = softmaxPolicy μ f₂ s := by
  have hpart : softmaxPartition μ f₁ s = Real.exp c * softmaxPartition μ f₂ s := by
    rw [softmaxPartition_def, softmaxPartition_def]
    simp_rw [h_eq, Real.exp_add, mul_comm (Real.exp (f₂ (s, _))) (Real.exp c)]
    exact integral_const_mul (Real.exp c) _
  have hdens : ∀ a : A, softmaxDensity μ f₁ s a = softmaxDensity μ f₂ s a := by
    intro a
    rw [softmaxDensity_def, softmaxDensity_def, hpart, h_eq a, Real.exp_add, mul_inv]
    have hexp_ne : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
    calc (Real.exp c)⁻¹ * (softmaxPartition μ f₂ s)⁻¹ * (Real.exp (f₂ (s, a)) * Real.exp c)
        = ((Real.exp c)⁻¹ * Real.exp c) *
            ((softmaxPartition μ f₂ s)⁻¹ * Real.exp (f₂ (s, a))) := by ring
      _ = (softmaxPartition μ f₂ s)⁻¹ * Real.exp (f₂ (s, a)) := by
          rw [inv_mul_cancel₀ hexp_ne, one_mul]
  rw [softmaxPolicy_apply, softmaxPolicy_apply]
  congr 1
  ext a
  rw [hdens a]

/-- When simplex features sum to `1` at state `s`, `piTheta` is invariant under projecting `θ`
onto `(onesVec p)ᗮ`. -/
theorem piTheta_perpOnes_eq
    {S A : Type*} {p : ℕ} [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (s : S) (hg_sum : ∀ a : A, ∑ i : Fin p, g (s, a) i = 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    piTheta μ g hg hg_bdd θ s = piTheta μ g hg hg_bdd (perpOnes p θ) s := by
  rw [piTheta_def, piTheta_def]
  refine softmaxPolicy_eq_of_sub_eq_const μ _ _ s ((p : ℝ)⁻¹ * ⟪θ, onesVec p⟫_ℝ) fun a ↦ ?_
  rw [featureScore_apply, featureScore_apply, perpOnes_def, inner_sub_left,
    real_inner_smul_left, inner_onesVec_left, hg_sum a, mul_one, sub_add_cancel]

/-- Quantitative radial lower bound for `klDiv (piTheta μ g hg hg_bdd θ s) μ` in terms of
`‖perpOnes p θ‖` under `AspSimplexMaxSet`
(`thm:main:mdp:Radial_unboundedness_of_relative_entropy_in_subspace_simplex`). -/
theorem klDiv_piTheta_ge_of_norm_perpOnes_ge
    {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspSimplexMaxSet μ g) (s : S) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ θ : EuclideanSpace ℝ (Fin p), R ≤ ‖perpOnes p θ‖ →
      M ≤ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal := by
  let K : Set (EuclideanSpace ℝ (Fin p)) :=
    Metric.sphere 0 1 ∩ {u : EuclideanSpace ℝ (Fin p) | ⟪u, onesVec p⟫_ℝ = 0}
  have hK_compact : IsCompact K := by
    refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).inter_right ?_
    exact isClosed_singleton.preimage (continuous_id.inner continuous_const)
  have hK_null : ∀ u ∈ K, μ (argmaxFeatureSet g s u) = 0 := by
    rintro u ⟨hu_sphere, hu_orth⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu_sphere
      exact zero_ne_one hu_sphere
    exact h_asp.measure_argmaxFeatureSet_eq_zero s hu_ne hu_orth
  obtain ⟨R₀, -, hR₀⟩ := klDiv_piTheta_ge_of_isCompact μ g hg hg_bdd s
    (h_asp.continuous s) hK_compact hK_null M
  refine ⟨max R₀ 1, le_trans zero_le_one (le_max_right _ _), fun θ hθ ↦ ?_⟩
  have h_norm_ge1 : 1 ≤ ‖perpOnes p θ‖ := (le_max_right _ _).trans hθ
  have h_norm_pos : 0 < ‖perpOnes p θ‖ := lt_of_lt_of_le zero_lt_one h_norm_ge1
  let u : EuclideanSpace ℝ (Fin p) := ‖perpOnes p θ‖⁻¹ • perpOnes p θ
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_norm_pos.le),
      inv_mul_cancel₀ h_norm_pos.ne']
  have hu_orth : ⟪u, onesVec p⟫_ℝ = 0 := by
    dsimp [u]
    rw [real_inner_smul_left, inner_perpOnes_onesVec, mul_zero]
  have h_eq : ‖perpOnes p θ‖ • u = perpOnes p θ := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ h_norm_pos.ne', one_smul]
  rw [piTheta_perpOnes_eq μ g hg hg_bdd s (h_asp.sum_eq_one s) θ, ← h_eq]
  exact hR₀ u ⟨hu_sphere, hu_orth⟩ ‖perpOnes p θ‖ ((le_max_left _ _).trans hθ)

/-- Radial unboundedness of `θ ↦ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal` along
`‖perpOnes p θ‖ → ∞` under `AspSimplexMaxSet`
(`thm:main:mdp:Radial_unboundedness_of_relative_entropy_in_subspace_simplex`). -/
theorem tendsto_klDiv_piTheta_simplex
    {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspSimplexMaxSet μ g) (s : S) :
    Tendsto (fun θ : EuclideanSpace ℝ (Fin p) ↦ (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal)
      (Filter.comap (fun θ ↦ ‖perpOnes p θ‖) Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨R, -, hR⟩ := klDiv_piTheta_ge_of_norm_perpOnes_ge μ g hg hg_bdd h_asp s M
  refine Filter.eventually_comap.mpr ?_
  filter_upwards [Filter.eventually_ge_atTop R] with r hr θ hθ
  exact hR θ (hθ ▸ hr)

end MainTheorems

end Papers.arxiv_2605_24939

end
