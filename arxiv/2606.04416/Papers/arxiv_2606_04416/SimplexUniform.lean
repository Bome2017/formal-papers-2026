module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Probability Simplex Geometry and Deterministic Uniform Convergence

Formalization of the probability simplex $\Delta_+$, the nonnegative orthant $\Lambda^+$, and
deterministic finite-net uniform convergence under $(1 + \delta)$-moment bounds from Sections 3.3,
4.1, and Appendix B of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty (`arXiv:2606.04416v1`),
proved under standard Lean axioms.

## Main declarations

- **Probability simplex $\Delta_+$ and nonnegative orthant $\Lambda^+$** (`probSimplex`,
  `simplexVertex0`, `simplexVertex0_mem_probSimplex`, `probSimplex_nonempty`,
  `probSimplex_eq_image_stdSimplex`, `convex_probSimplex`, `isCompact_probSimplex`,
  `isClosed_probSimplex`, `norm_le_one_of_mem_probSimplex`, `dist_le_two_of_mem_probSimplex`,
  `nonnegOrthant`, `convex_nonnegOrthant`, `probSimplex_subset_nonnegOrthant`,
  `rescaled_mem_probSimplex`): convexity, compactness, Euclidean norm/diameter bounds, rescaling
  from $\Lambda^+ \setminus \{0\}$ into $\Delta_+$, and bridge to `Convexity.StdSimplex`.
- **Deterministic finite-net uniform convergence** (`tendsto_uniform_of_equiLipschitzOn`,
  `tendsto_sSup_abs_sub_of_equiLipschitzOn`, `detScoreAvg`, `detWorstMean`, `detWorstVar`,
  `detScoreAvg_tendsto_uniform`, `detWorstMean_tendsto_uniform`, `detWorstVar_tendsto_uniform`):
  equi-Lipschitz pointwise convergence on compact sets implies uniform convergence, applied via
  Jensen's and Hölder's inequalities to $\theta_s$, $\bar{\mu}_{\Gamma, s}$, and
  $\bar{\nu}_{\Gamma, s}^2$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`):
  - Section 3.3 and Section 4.1 (`\eqref{p1}`, lines 285--301, 340--349): `probSimplex`,
    `simplexVertex0`, `nonnegOrthant`, `rescaled_mem_probSimplex`.
  - Appendix B (lines 1204, 1388--1435): `tendsto_uniform_of_equiLipschitzOn`,
    `detScoreAvg_tendsto_uniform`, `detWorstMean_tendsto_uniform`, `detWorstVar_tendsto_uniform`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### 1. Probability Simplex and Nonnegative Orthant in Euclidean Space -/

section SimplexGeometry

/-- The probability simplex $\Delta_+ \subset \mathbb{R}^K$ of nonnegative weight vectors summing
to one. -/
def probSimplex (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) :=
  { w | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1 }

/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (K : ℕ) :
    probSimplex K = { w : EuclideanSpace ℝ (Fin K) | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1 } :=
  rfl

/-- Membership characterization for `probSimplex`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {K : ℕ} {w : EuclideanSpace ℝ (Fin K)} :
    w ∈ probSimplex K ↔ (∀ k, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1 :=
  Iff.rfl

/-- The first standard basis vector $\mathbf{e}_1 \in \mathbb{R}^K$ (defaulting to `0` when
`K = 0`). -/
noncomputable def simplexVertex0 (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  if h : 0 < K then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0

/-- Definitional unfolding of `simplexVertex0`. -/
theorem simplexVertex0_def (K : ℕ) :
    simplexVertex0 K =
      if h : 0 < K then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0 :=
  rfl

/-- Coordinate evaluation of `simplexVertex0` when `0 < K`. -/
@[simp, grind =]
theorem simplexVertex0_apply {K : ℕ} (hK : 0 < K) (k : Fin K) :
    simplexVertex0 K k = if k = ⟨0, hK⟩ then 1 else 0 := by
  simp [simplexVertex0, hK, PiLp.single_apply]

/-- For `0 < K`, the first standard basis vector `simplexVertex0 K` lies in `probSimplex K`. -/
theorem simplexVertex0_mem_probSimplex {K : ℕ} (hK : 0 < K) :
    simplexVertex0 K ∈ probSimplex K := by
  rw [mem_probSimplex_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [simplexVertex0_apply hK]
    split_ifs <;> norm_num
  · simp [simplexVertex0_apply hK]

/-- For `0 < K`, the probability simplex `probSimplex K` is nonempty. -/
theorem probSimplex_nonempty {K : ℕ} (hK : 0 < K) : (probSimplex K).Nonempty :=
  ⟨simplexVertex0 K, simplexVertex0_mem_probSimplex hK⟩

/-- Bridge identifying `probSimplex K` with the image of `Convexity.StdSimplex ℝ (Fin K)` under
`(EuclideanSpace.equiv (Fin K) ℝ).symm`. -/
theorem probSimplex_eq_image_stdSimplex (K : ℕ) :
    probSimplex K =
      (EuclideanSpace.equiv (Fin K) ℝ).symm ''
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ ⇑t.weights) := by
  ext w
  rw [mem_probSimplex_iff, Set.mem_image]
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr hw
    refine ⟨⇑t.weights, ⟨t, rfl⟩, ?_⟩
    ext k
    exact congrFun ht k
  · rintro ⟨x, hx, rfl⟩
    exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx

/-- The probability simplex `probSimplex K` is convex over `ℝ`. -/
theorem convex_probSimplex (K : ℕ) : Convex ℝ (probSimplex K) := by
  rw [probSimplex_eq_image_stdSimplex]
  exact (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin K)).linear_image
    (EuclideanSpace.equiv (Fin K) ℝ).symm.toLinearMap

/-- The probability simplex `probSimplex K` is compact. -/
theorem isCompact_probSimplex (K : ℕ) : IsCompact (probSimplex K) := by
  rw [probSimplex_eq_image_stdSimplex]
  exact (isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous).image
    (EuclideanSpace.equiv (Fin K) ℝ).symm.continuous

/-- The probability simplex `probSimplex K` is closed. -/
theorem isClosed_probSimplex (K : ℕ) : IsClosed (probSimplex K) :=
  (isCompact_probSimplex K).isClosed

/-- Every vector in `probSimplex K` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_probSimplex {K : ℕ} {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ∈ probSimplex K) : ‖w‖ ≤ 1 := by
  rw [mem_probSimplex_iff] at hw
  have hsq : ‖w‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ k : Fin K, ‖w k‖ ^ 2 = ∑ k : Fin K, (w k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_of_nonneg (hw.1 k)]
      _ ≤ ∑ k : Fin K, w k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk1 : w k ≤ 1 := by
          rw [← hw.2]
          exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ k)
        nlinarith [hw.1 k]
      _ = 1 := hw.2
  nlinarith [norm_nonneg w]

/-- Every vector `w` in `probSimplex K` satisfies `‖w‖ ≤ √K`. -/
theorem norm_le_sqrt_card_of_mem_probSimplex {K : ℕ} {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ∈ probSimplex K) : ‖w‖ ≤ √(K : ℝ) := by
  have hK : 0 < K := by
    by_contra hle
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos hle
    subst hK0
    have hsum := (mem_probSimplex_iff.mp hw).2
    simp at hsum
  have h1 : (1 : ℝ) ≤ √(K : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  exact (norm_le_one_of_mem_probSimplex hw).trans h1

/-- Any two vectors in `probSimplex K` are at Euclidean distance at most `2`. -/
theorem dist_le_two_of_mem_probSimplex {K : ℕ} {u v : EuclideanSpace ℝ (Fin K)}
    (hu : u ∈ probSimplex K) (hv : v ∈ probSimplex K) : dist u v ≤ 2 := by
  calc
    dist u v ≤ dist u 0 + dist 0 v := dist_triangle u 0 v
    _ = ‖u‖ + ‖v‖ := by simp [dist_zero_right, dist_zero_left]
    _ ≤ 1 + 1 := add_le_add (norm_le_one_of_mem_probSimplex hu) (norm_le_one_of_mem_probSimplex hv)
    _ = 2 := by norm_num

/-- The nonnegative orthant $\Lambda^+ \subset \mathbb{R}^K$. -/
def nonnegOrthant (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) :=
  { w | ∀ k, 0 ≤ w k }

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (K : ℕ) :
    nonnegOrthant K = { w : EuclideanSpace ℝ (Fin K) | ∀ k, 0 ≤ w k } :=
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {K : ℕ} {w : EuclideanSpace ℝ (Fin K)} :
    w ∈ nonnegOrthant K ↔ ∀ k, 0 ≤ w k :=
  Iff.rfl

/-- The nonnegative orthant `nonnegOrthant K` is convex over `ℝ`. -/
theorem convex_nonnegOrthant (K : ℕ) : Convex ℝ (nonnegOrthant K) := by
  intro u hu v hv a b ha hb _ k
  exact add_nonneg (mul_nonneg ha (hu k)) (mul_nonneg hb (hv k))

/-- The probability simplex `probSimplex K` is contained in `nonnegOrthant K`. -/
theorem probSimplex_subset_nonnegOrthant (K : ℕ) : probSimplex K ⊆ nonnegOrthant K :=
  fun _ hw ↦ hw.1

/-- Any nonzero vector in `nonnegOrthant K` has strictly positive coordinate sum. -/
theorem sum_pos_of_mem_nonnegOrthant_ne_zero {K : ℕ} {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ∈ nonnegOrthant K) (hw0 : w ≠ 0) : 0 < ∑ k : Fin K, w k := by
  have hk : ∃ k : Fin K, w k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0 (PiLp.ext hall)
  obtain ⟨k₀, hk₀⟩ := hk
  have hpos : 0 < w k₀ := lt_of_le_of_ne (hw k₀) (Ne.symm hk₀)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ k₀))

/-- Rescaling any nonzero vector $w \in \Lambda^+ \setminus \{0\}$ by $(\sum_k w_k)^{-1}$ produces a
point in `probSimplex K`. -/
theorem rescaled_mem_probSimplex {K : ℕ} {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ∈ nonnegOrthant K) (hw0 : w ≠ 0) :
    (∑ k : Fin K, w k)⁻¹ • w ∈ probSimplex K := by
  have hpos : 0 < ∑ k : Fin K, w k := sum_pos_of_mem_nonnegOrthant_ne_zero hw hw0
  rw [mem_probSimplex_iff]
  refine ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hw k), ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hpos.ne'

end SimplexGeometry

/-! ### 2. Deterministic Finite-Net Uniform Convergence on Compact Sets -/

section UniformConvergence

/-- If `C` is a compact subset of a pseudometric space `X`, `f : ℕ → X → ℝ` converges pointwise on
`C` to `g`, and `f n` is `L`-Lipschitz on `C` uniformly in `n`, then `g` is `L`-Lipschitz on `C`
and `f n` converges uniformly to `g` on `C`. -/
theorem tendsto_uniform_of_equiLipschitzOn {X : Type*} [PseudoMetricSpace X]
    {C : Set X} (hC : IsCompact C) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hpt : ∀ x ∈ C, Tendsto (fun n ↦ f n x) atTop (nhds (g x)))
    {L : ℝ} (hLip : ∀ n, ∀ x ∈ C, ∀ y ∈ C, |f n x - f n y| ≤ L * dist x y) :
    (∀ x ∈ C, ∀ y ∈ C, |g x - g y| ≤ L * dist x y) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ C, |f n x - g x| < ε) := by
  have hgLip : ∀ x ∈ C, ∀ y ∈ C, |g x - g y| ≤ L * dist x y := by
    intro x hx y hy
    have htend : Tendsto (fun n ↦ |f n x - f n y|) atTop (nhds |g x - g y|) :=
      ((hpt x hx).sub (hpt y hy)).abs
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hLip n x hx y hy)
  refine ⟨hgLip, fun ε hε ↦ ?_⟩
  set L' : ℝ := max L 1
  have hL'pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hfLip' : ∀ n, ∀ x ∈ C, ∀ y ∈ C, |f n x - f n y| ≤ L' * dist x y :=
    fun n x hx y hy ↦ (hLip n x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 1) dist_nonneg)
  have hgLip' : ∀ x ∈ C, ∀ y ∈ C, |g x - g y| ≤ L' * dist x y :=
    fun x hx y hy ↦ (hgLip x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 1) dist_nonneg)
  set δ : ℝ := ε / (5 * L')
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded δ hδ
  classical
  let s : Finset X := ht_fin.toFinset.filter (fun y ↦ (C ∩ Metric.ball y δ).Nonempty)
  have hrep : ∀ y : X, y ∈ s → ∃ c ∈ C, dist y c < δ := by
    intro y hy
    obtain ⟨c, hcC, hcy⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨c, hcC, by simpa [dist_comm] using Metric.mem_ball.mp hcy⟩
  let rep : X → X := fun y ↦ if hy : y ∈ s then Classical.choose (hrep y hy) else y
  have hrep_mem : ∀ y ∈ s, rep y ∈ C := fun y hy ↦ by
    dsimp only [rep]
    rw [dite_eq_left hy]
    exact (Classical.choose_spec (hrep y hy)).1
  have hrep_dist : ∀ y ∈ s, dist y (rep y) < δ := fun y hy ↦ by
    dsimp only [rep]
    rw [dite_eq_left hy]
    exact (Classical.choose_spec (hrep y hy)).2
  have hev : ∀ᶠ n in atTop, ∀ y ∈ s, |f n (rep y) - g (rep y)| < ε / 5 := by
    rw [Finset.eventually_all]
    intro y hy
    rw [eventually_atTop]
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp (hpt (rep y) (hrep_mem y hy)) (ε / 5)
      (by positivity)
  filter_upwards [hev] with n hn x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hys : y ∈ s := Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hyt, ⟨x, hx, hxy⟩⟩
  have hdist_x : dist x (rep y) < 2 * δ := by
    calc
      dist x (rep y) ≤ dist x y + dist y (rep y) := dist_triangle x y (rep y)
      _ < δ + δ := add_lt_add (Metric.mem_ball.mp hxy) (hrep_dist y hys)
      _ = 2 * δ := by ring
  have h1 : |f n x - f n (rep y)| ≤ L' * (2 * δ) :=
    (hfLip' n x hx (rep y) (hrep_mem y hys)).trans
      (mul_le_mul_of_nonneg_left hdist_x.le hL'pos.le)
  have h2 : |f n (rep y) - g (rep y)| < ε / 5 := hn y hys
  have h3 : |g (rep y) - g x| ≤ L' * (2 * δ) := by
    rw [dist_comm] at hdist_x
    exact (hgLip' (rep y) (hrep_mem y hys) x hx).trans
      (mul_le_mul_of_nonneg_left hdist_x.le hL'pos.le)
  have htri : |f n x - g x| ≤
      |f n x - f n (rep y)| + |f n (rep y) - g (rep y)| + |g (rep y) - g x| := by
    calc
      |f n x - g x| = |(f n x - f n (rep y)) + ((f n (rep y) - g (rep y)) + (g (rep y) - g x))| :=
        by ring_nf
      _ ≤ |f n x - f n (rep y)| + |(f n (rep y) - g (rep y)) + (g (rep y) - g x)| :=
        abs_add_le _ _
      _ ≤ |f n x - f n (rep y)| + (|f n (rep y) - g (rep y)| + |g (rep y) - g x|) := by
        gcongr
        exact abs_add_le _ _
      _ = |f n x - f n (rep y)| + |f n (rep y) - g (rep y)| + |g (rep y) - g x| := by ring
  have hcalc : L' * (2 * δ) + ε / 5 + L' * (2 * δ) = ε := by
    dsimp [δ]
    field_simp
    ring
  linarith

/-- Under the hypotheses of `tendsto_uniform_of_equiLipschitzOn` with `C.Nonempty`, the supremum
deviation `sSup ((fun x ↦ |f n x - g x|) '' C)` converges to `0`. -/
theorem tendsto_sSup_abs_sub_of_equiLipschitzOn {X : Type*} [PseudoMetricSpace X]
    {C : Set X} (hC : IsCompact C) (hCne : C.Nonempty) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hpt : ∀ x ∈ C, Tendsto (fun n ↦ f n x) atTop (nhds (g x)))
    {L : ℝ} (hLip : ∀ n, ∀ x ∈ C, ∀ y ∈ C, |f n x - f n y| ≤ L * dist x y) :
    Tendsto (fun n ↦ sSup ((fun x ↦ |f n x - g x|) '' C)) atTop (nhds 0) := by
  have hunif := (tendsto_uniform_of_equiLipschitzOn hC hpt hLip).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  set S : Set ℝ := (fun x ↦ |f n x - g x|) '' C
  have hSne : S.Nonempty := hCne.image _
  have hnonneg : 0 ≤ sSup S := Real.sSup_nonneg fun y ⟨x, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hle : sSup S ≤ ε / 2 := csSup_le hSne fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hN n hn x hx).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

private lemma integral_rpow_ge_rpow_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    {p : ℝ} (hp : 1 ≤ p) (hfp_int : Integrable (fun ω ↦ (f ω) ^ p) P) :
    (∫ ω, f ω ∂P) ^ p ≤ ∫ ω, (f ω) ^ p ∂P := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici (0 : ℝ)) := by
    refine continuousOn_id.rpow_const fun x hx ↦ Or.inr (by linarith)
  exact hconv.map_integral_le hcont isClosed_Ici (Eventually.of_forall hf_nonneg) hf_int hfp_int

/-- If `f ≥ 0` everywhere on a probability space and `f ^ p` is integrable for `1 ≤ p`, then `f`
itself is integrable. -/
theorem integrable_of_nonneg_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω) {p : ℝ} (hp : 1 ≤ p)
    (hfp_int : Integrable (fun ω ↦ (f ω) ^ p) P) :
    Integrable f P := by
  have hp_pos : 0 < p := by positivity
  have hf_meas : AEStronglyMeasurable f P := by
    have hid : f = fun ω ↦ ((f ω) ^ p) ^ (1 / p) := by
      ext ω
      rw [← Real.rpow_mul (hf_nonneg ω), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [hid]
    exact (hfp_int.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hfp_int) hf_meas
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hf_nonneg ω)]
  simp only [Pi.add_apply]
  rcases le_or_gt (f ω) 1 with hle | hgt
  · linarith [Real.rpow_nonneg (hf_nonneg ω) p]
  · have hrpow : f ω ≤ (f ω) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hgt.le hp
    linarith

private lemma finset_avg_integral_le_rpow {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf_nonneg : ∀ i ω, 0 ≤ f i ω) {p : ℝ} (hp : 1 ≤ p)
    (hfp_int : ∀ i, Integrable (fun ω ↦ (f i ω) ^ p) P)
    {C : ℝ} (hmom : ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ ω, (f i ω) ^ p ∂P) ≤ C) :
    ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ ω, f i ω ∂P) ≤ C ^ (1 / p) := by
  have hp_pos : 0 < p := by positivity
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hz_nonneg : ∀ i ∈ s, 0 ≤ ∫ ω, f i ω ∂P :=
    fun i _ ↦ integral_nonneg (hf_nonneg i)
  have hmean := Real.arith_mean_le_rpow_mean s (fun _ ↦ (s.card : ℝ)⁻¹)
    (fun i ↦ ∫ ω, f i ω ∂P) hw_nonneg hw_sum hz_nonneg hp
  simp only [← Finset.mul_sum] at hmean
  have hjensen : ∀ i ∈ s, (∫ ω, f i ω ∂P) ^ p ≤ ∫ ω, (f i ω) ^ p ∂P := fun i _ ↦
    integral_rpow_ge_rpow_integral P (hf_nonneg i)
      (integrable_of_nonneg_rpow_integrable P (hf_nonneg i) hp (hfp_int i)) hp (hfp_int i)
  have hsum_le :
      ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (∫ ω, f i ω ∂P) ^ p) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hjensen)
      (inv_nonneg.mpr hcard_pos.le)) hmom
  exact hmean.trans (Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hz_nonneg i hi) p))
    hsum_le (by positivity))

/-- Deterministic average of the linear combination test statistic $\theta_s(\lambda) =
\frac{1}{I_s} \sum_{i \in S_s} \mathbb{E}[\langle \lambda, T_i \rangle]$. -/
noncomputable def detScoreAvg {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (T : ι → Ω → EuclideanSpace ℝ (Fin K))
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ⟪w, T i ω⟫_ℝ ∂P

/-- Definitional unfolding of `detScoreAvg`. -/
theorem detScoreAvg_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (T : ι → Ω → EuclideanSpace ℝ (Fin K))
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) :
    detScoreAvg P S T n w = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ⟪w, T i ω⟫_ℝ ∂P :=
  rfl

/-- Evaluation lemma for `detScoreAvg`. -/
@[simp, grind =]
theorem detScoreAvg_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (T : ι → Ω → EuclideanSpace ℝ (Fin K))
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) :
    detScoreAvg P S T n w = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ⟪w, T i ω⟫_ℝ ∂P :=
  rfl

/-- Deterministic average of worst-case means $\bar{\mu}_{\Gamma, s}(\lambda) =
\frac{1}{I_s} \sum_{i \in S_s} \mathbb{E}[\mu_{\Gamma, i}(\lambda)]$. -/
noncomputable def detWorstMean {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) : ℝ :=
  ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, μ_i i w Γ ω ∂P

/-- Definitional unfolding of `detWorstMean`. -/
theorem detWorstMean_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    detWorstMean P S μ_i n w Γ = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, μ_i i w Γ ω ∂P :=
  rfl

/-- Evaluation lemma for `detWorstMean`. -/
@[simp, grind =]
theorem detWorstMean_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    detWorstMean P S μ_i n w Γ = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, μ_i i w Γ ω ∂P :=
  rfl

/-- Deterministic average of worst-case variances $\bar{\nu}_{\Gamma, s}^2(\lambda) =
\frac{1}{I_s} \sum_{i \in S_s} \mathbb{E}[\nu_{\Gamma, i}^2(\lambda)]$. -/
noncomputable def detWorstVar {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) : ℝ :=
  ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, νSq_i i w Γ ω ∂P

/-- Definitional unfolding of `detWorstVar`. -/
theorem detWorstVar_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    detWorstVar P S νSq_i n w Γ = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, νSq_i i w Γ ω ∂P :=
  rfl

/-- Evaluation lemma for `detWorstVar`. -/
@[simp, grind =]
theorem detWorstVar_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Finset ι) {K : ℕ} (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    detWorstVar P S νSq_i n w Γ = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, νSq_i i w Γ ω ∂P :=
  rfl

private lemma detScoreAvg_equiLipschitzOn {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} (T : ι → Ω → EuclideanSpace ℝ (Fin K)) {δ : ℝ} (hδ : 0 < δ)
    (hT_meas : ∀ i, AEStronglyMeasurable (T i) P)
    (hT_int : ∀ i, Integrable (fun ω ↦ ‖T i ω‖ ^ (1 + δ)) P)
    (hT_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖T i ω‖ ^ (1 + δ) ∂P ≤ C) :
    ∃ L : ℝ, ∀ n, ∀ u ∈ probSimplex K, ∀ v ∈ probSimplex K,
      |detScoreAvg P S T n u - detScoreAvg P S T n v| ≤ L * dist u v := by
  obtain ⟨C₀, hC₀⟩ := hT_mom
  set C : ℝ := max C₀ 0
  have hmom : ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖T i ω‖ ^ (1 + δ) ∂P ≤ C :=
    fun n ↦ (hC₀ n).trans (le_max_left C₀ 0)
  have hp : 1 ≤ 1 + δ := by linarith
  have hT_int1 : ∀ i, Integrable (T i) P := fun i ↦
    (integrable_norm_iff (hT_meas i)).mp
      (integrable_of_nonneg_rpow_integrable P (fun ω ↦ norm_nonneg _) hp (hT_int i))
  refine ⟨C ^ (1 / (1 + δ)), fun n u _ v _ ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (S n).card := Nat.cast_pos.mpr (hS n).card_pos
  have hid : ∀ w : EuclideanSpace ℝ (Fin K),
      detScoreAvg P S T n w =
        ⟪w, ((S n).card : ℝ)⁻¹ • ∑ i ∈ S n, ∫ ω, T i ω ∂P⟫_ℝ := by
    intro w
    rw [detScoreAvg_apply, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (innerSL ℝ w).integral_comp_comm (hT_int1 i)
  rw [hid u, hid v, ← inner_sub_left]
  have hcs : |⟪u - v, ((S n).card : ℝ)⁻¹ • ∑ i ∈ S n, ∫ ω, T i ω ∂P⟫_ℝ| ≤
      ‖u - v‖ * ‖((S n).card : ℝ)⁻¹ • ∑ i ∈ S n, ∫ ω, T i ω ∂P‖ :=
    abs_real_inner_le_norm _ _
  have hnorm_avg :
      ‖((S n).card : ℝ)⁻¹ • ∑ i ∈ S n, ∫ ω, T i ω ∂P‖ ≤
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖T i ω‖ ∂P := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_integral_le_integral_norm _)
  have hjensen :
      ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖T i ω‖ ∂P ≤ C ^ (1 / (1 + δ)) :=
    finset_avg_integral_le_rpow P (S n) (hS n) (fun i ω ↦ ‖T i ω‖)
      (fun _ _ ↦ norm_nonneg _) hp hT_int (hmom n)
  rw [dist_eq_norm, mul_comm (C ^ (1 / (1 + δ)))]
  exact hcs.trans (mul_le_mul_of_nonneg_left (hnorm_avg.trans hjensen) (norm_nonneg _))

/-- Deterministic uniform convergence of $\theta_s(\lambda)$ to $\theta(\lambda)$ on
`probSimplex K` (in supremum norm, for `0 < K`). -/
theorem detScoreAvg_tendsto_uniform {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} (hK : 0 < K) (T : ι → Ω → EuclideanSpace ℝ (Fin K))
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hT_meas : ∀ i, AEStronglyMeasurable (T i) P)
    (hT_int : ∀ i, Integrable (fun ω ↦ ‖T i ω‖ ^ (1 + δ)) P)
    (hT_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖T i ω‖ ^ (1 + δ) ∂P ≤ C)
    (hpt : ∀ w ∈ probSimplex K, Tendsto (fun n ↦ detScoreAvg P S T n w) atTop (nhds (θ w))) :
    Tendsto (fun n ↦ sSup ((fun w ↦ |detScoreAvg P S T n w - θ w|) '' probSimplex K))
      atTop (nhds 0) := by
  obtain ⟨L, hLip⟩ := detScoreAvg_equiLipschitzOn P S hS T hδ hT_meas hT_int hT_mom
  exact tendsto_sSup_abs_sub_of_equiLipschitzOn (isCompact_probSimplex K)
    (probSimplex_nonempty hK) hpt hLip

/-- Deterministic uniform convergence of $\theta_s(\lambda)$ to $\theta(\lambda)$ on
`probSimplex K` (epsilon-neighborhood form). -/
theorem detScoreAvg_tendsto_uniformOn {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} (T : ι → Ω → EuclideanSpace ℝ (Fin K))
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hT_meas : ∀ i, AEStronglyMeasurable (T i) P)
    (hT_int : ∀ i, Integrable (fun ω ↦ ‖T i ω‖ ^ (1 + δ)) P)
    (hT_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖T i ω‖ ^ (1 + δ) ∂P ≤ C)
    (hpt : ∀ w ∈ probSimplex K, Tendsto (fun n ↦ detScoreAvg P S T n w) atTop (nhds (θ w))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ probSimplex K, |detScoreAvg P S T n w - θ w| < ε := by
  obtain ⟨L, hLip⟩ := detScoreAvg_equiLipschitzOn P S hS T hδ hT_meas hT_int hT_mom
  exact (tendsto_uniform_of_equiLipschitzOn (isCompact_probSimplex K) hpt hLip).2

private lemma detAvg_product_equiLipschitzOn {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} {Γ_L Γ_U : ℝ}
    (φ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (M L : ι → Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ i w Γ, AEStronglyMeasurable (fun ω ↦ φ_i i w Γ ω) P)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω)
    (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |φ_i i w Γ ω| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω)
    (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |φ_i i w Γ ω - φ_i i w' Γ' ω| ≤ L i ω * (‖w - w'‖ + |Γ - Γ'|))
    (hL_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C) :
    ∃ K_Lip : ℝ, ∀ n, ∀ p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U,
      ∀ q ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U,
      |(((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, φ_i i p.1 p.2 ω ∂P) -
        (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, φ_i i q.1 q.2 ω ∂P)| ≤
        K_Lip * dist p q := by
  obtain ⟨C₀, hC₀⟩ := hL_mom
  set C : ℝ := max C₀ 0
  have hmom : ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C :=
    fun n ↦ (hC₀ n).trans (le_max_left C₀ 0)
  have hp : 1 ≤ 1 + δ := by linarith
  have hM_int1 : ∀ i, Integrable (M i) P :=
    fun i ↦ integrable_of_nonneg_rpow_integrable P (hM_nonneg i) hp (hM_int i)
  have hL_int1 : ∀ i, Integrable (L i) P :=
    fun i ↦ integrable_of_nonneg_rpow_integrable P (hL_nonneg i) hp (hL_int i)
  have hφ_int : ∀ i, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Integrable (fun ω ↦ φ_i i w Γ ω) P := by
    intro i w hw Γ hΓmem
    refine Integrable.mono' (hM_int1 i) (hmeas i w Γ) ?_
    filter_upwards [hbound i] with ω hω
    simpa [Real.norm_eq_abs] using hω w hw Γ hΓmem
  refine ⟨2 * C ^ (1 / (1 + δ)), fun n p hp_mem q hq_mem ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (S n).card := Nat.cast_pos.mpr (hS n).card_pos
  have hterm : ∀ i ∈ S n,
      |∫ ω, φ_i i p.1 p.2 ω ∂P - ∫ ω, φ_i i q.1 q.2 ω ∂P| ≤
        (∫ ω, L i ω ∂P) * (2 * dist p q) := by
    intro i _
    rw [← integral_sub (hφ_int i p.1 hp_mem.1 p.2 hp_mem.2)
      (hφ_int i q.1 hq_mem.1 q.2 hq_mem.2)]
    have hae : (fun ω ↦ |φ_i i p.1 p.2 ω - φ_i i q.1 q.2 ω|) ≤ᵐ[P]
        (fun ω ↦ L i ω * (‖p.1 - q.1‖ + |p.2 - q.2|)) :=
      (hLip i).mono fun ω hω ↦ hω p.1 hp_mem.1 p.2 hp_mem.2 q.1 hq_mem.1 q.2 hq_mem.2
    have hint_lhs : Integrable (fun ω ↦ |φ_i i p.1 p.2 ω - φ_i i q.1 q.2 ω|) P :=
      ((hφ_int i p.1 hp_mem.1 p.2 hp_mem.2).sub (hφ_int i q.1 hq_mem.1 q.2 hq_mem.2)).abs
    have hmono : ∫ ω, |φ_i i p.1 p.2 ω - φ_i i q.1 q.2 ω| ∂P ≤
        (∫ ω, L i ω ∂P) * (‖p.1 - q.1‖ + |p.2 - q.2|) := by
      simpa [integral_mul_const] using
        integral_mono_ae hint_lhs ((hL_int1 i).mul_const _) hae
    have hdist_le : ‖p.1 - q.1‖ + |p.2 - q.2| ≤ 2 * dist p q := by
      have h1 : ‖p.1 - q.1‖ ≤ dist p q := dist_eq_norm p.1 q.1 ▸ le_max_left _ _
      have h2 : |p.2 - q.2| ≤ dist p q := Real.dist_eq p.2 q.2 ▸ le_max_right _ _
      linarith
    exact abs_integral_le_integral_abs.trans
      (hmono.trans (mul_le_mul_of_nonneg_left hdist_le (integral_nonneg (hL_nonneg i))))
  have hjensen :
      ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P ≤ C ^ (1 / (1 + δ)) :=
    finset_avg_integral_le_rpow P (S n) (hS n) L hL_nonneg hp hL_int (hmom n)
  calc
    |(((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, φ_i i p.1 p.2 ω ∂P) -
        (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, φ_i i q.1 q.2 ω ∂P)|
      = ((S n).card : ℝ)⁻¹ *
          |∑ i ∈ S n, (∫ ω, φ_i i p.1 p.2 ω ∂P - ∫ ω, φ_i i q.1 q.2 ω ∂P)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos), Finset.sum_sub_distrib]
    _ ≤ ((S n).card : ℝ)⁻¹ *
          ∑ i ∈ S n, |∫ ω, φ_i i p.1 p.2 ω ∂P - ∫ ω, φ_i i q.1 q.2 ω ∂P| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hcard_pos.le)
    _ ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, (∫ ω, L i ω ∂P) * (2 * dist p q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hcard_pos.le)
    _ = (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P) * (2 * dist p q) := by
          rw [← Finset.sum_mul, mul_assoc]
    _ ≤ C ^ (1 / (1 + δ)) * (2 * dist p q) :=
          mul_le_mul_of_nonneg_right hjensen (by positivity)
    _ = (2 * C ^ (1 / (1 + δ))) * dist p q := by ring

/-- Deterministic uniform convergence of $\bar{\mu}_{\Gamma, s}(\lambda)$ to $\mu_\Gamma(\lambda)$
on `probSimplex K ×ˢ Set.Icc Γ_L Γ_U` (in supremum norm). -/
theorem detWorstMean_tendsto_uniform {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U)
    (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (M L : ι → Ω → ℝ) {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ i w Γ, AEStronglyMeasurable (fun ω ↦ μ_i i w Γ ω) P)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω)
    (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |μ_i i w Γ ω| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω)
    (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |μ_i i w Γ ω - μ_i i w' Γ' ω| ≤ L i ω * (‖w - w'‖ + |Γ - Γ'|))
    (hL_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C)
    (hpt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Tendsto (fun n ↦ detWorstMean P S μ_i n w Γ) atTop (nhds (μ w Γ))) :
    Tendsto (fun n ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      |detWorstMean P S μ_i n p.1 p.2 - μ p.1 p.2|) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)))
      atTop (nhds 0) := by
  simp only [detWorstMean_apply]
  obtain ⟨_, hLip⟩ := detAvg_product_equiLipschitzOn P S hS μ_i M L hδ hmeas
    hM_nonneg hM_int hbound hL_nonneg hL_int hLip hL_mom
  exact tendsto_sSup_abs_sub_of_equiLipschitzOn ((isCompact_probSimplex K).prod isCompact_Icc)
    ((probSimplex_nonempty hK).prod ⟨Γ_L, left_mem_Icc.mpr hΓ⟩)
    (fun p (hp : p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U) ↦ hpt p.1 hp.1 p.2 hp.2) hLip

/-- Deterministic uniform convergence of $\bar{\mu}_{\Gamma, s}(\lambda)$ to $\mu_\Gamma(\lambda)$
on `probSimplex K ×ˢ Set.Icc Γ_L Γ_U` (epsilon-neighborhood form). -/
theorem detWorstMean_tendsto_uniformOn {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} {Γ_L Γ_U : ℝ}
    (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (M L : ι → Ω → ℝ) {μ : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ i w Γ, AEStronglyMeasurable (fun ω ↦ μ_i i w Γ ω) P)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω)
    (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |μ_i i w Γ ω| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω)
    (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |μ_i i w Γ ω - μ_i i w' Γ' ω| ≤ L i ω * (‖w - w'‖ + |Γ - Γ'|))
    (hL_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C)
    (hpt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Tendsto (fun n ↦ detWorstMean P S μ_i n w Γ) atTop (nhds (μ w Γ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |detWorstMean P S μ_i n w Γ - μ w Γ| < ε := by
  simp only [detWorstMean_apply]
  obtain ⟨_, hLip⟩ := detAvg_product_equiLipschitzOn P S hS μ_i M L hδ hmeas
    hM_nonneg hM_int hbound hL_nonneg hL_int hLip hL_mom
  have hunif := (tendsto_uniform_of_equiLipschitzOn ((isCompact_probSimplex K).prod isCompact_Icc)
    (fun p (hp : p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U) ↦ hpt p.1 hp.1 p.2 hp.2) hLip).2
  exact fun ε hε ↦ (hunif ε hε).mono fun n hn w hw Γ hΓm ↦ hn (w, Γ) ⟨hw, hΓm⟩

/-- Deterministic uniform convergence of $\bar{\nu}_{\Gamma, s}^2(\lambda)$ to
$\nu_\Gamma^2(\lambda)$ on `probSimplex K ×ˢ Set.Icc Γ_L Γ_U` (in supremum norm). -/
theorem detWorstVar_tendsto_uniform {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U)
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (M L : ι → Ω → ℝ) {νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ i w Γ, AEStronglyMeasurable (fun ω ↦ νSq_i i w Γ ω) P)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω)
    (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |νSq_i i w Γ ω| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω)
    (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |νSq_i i w Γ ω - νSq_i i w' Γ' ω| ≤ L i ω * (‖w - w'‖ + |Γ - Γ'|))
    (hL_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C)
    (hpt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Tendsto (fun n ↦ detWorstVar P S νSq_i n w Γ) atTop (nhds (νSq w Γ))) :
    Tendsto (fun n ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      |detWorstVar P S νSq_i n p.1 p.2 - νSq p.1 p.2|) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)))
      atTop (nhds 0) := by
  simp only [detWorstVar_apply]
  obtain ⟨_, hLip⟩ := detAvg_product_equiLipschitzOn P S hS νSq_i M L hδ hmeas
    hM_nonneg hM_int hbound hL_nonneg hL_int hLip hL_mom
  exact tendsto_sSup_abs_sub_of_equiLipschitzOn ((isCompact_probSimplex K).prod isCompact_Icc)
    ((probSimplex_nonempty hK).prod ⟨Γ_L, left_mem_Icc.mpr hΓ⟩)
    (fun p (hp : p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U) ↦ hpt p.1 hp.1 p.2 hp.2) hLip

/-- Deterministic uniform convergence of $\bar{\nu}_{\Gamma, s}^2(\lambda)$ to
$\nu_\Gamma^2(\lambda)$ on `probSimplex K ×ˢ Set.Icc Γ_L Γ_U` (epsilon-neighborhood form). -/
theorem detWorstVar_tendsto_uniformOn {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℕ → Finset ι) (hS : ∀ n, (S n).Nonempty)
    {K : ℕ} {Γ_L Γ_U : ℝ}
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (M L : ι → Ω → ℝ) {νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ i w Γ, AEStronglyMeasurable (fun ω ↦ νSq_i i w Γ ω) P)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω)
    (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |νSq_i i w Γ ω| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω)
    (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |νSq_i i w Γ ω - νSq_i i w' Γ' ω| ≤ L i ω * (‖w - w'‖ + |Γ - Γ'|))
    (hL_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C)
    (hpt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Tendsto (fun n ↦ detWorstVar P S νSq_i n w Γ) atTop (nhds (νSq w Γ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |detWorstVar P S νSq_i n w Γ - νSq w Γ| < ε := by
  simp only [detWorstVar_apply]
  obtain ⟨_, hLip⟩ := detAvg_product_equiLipschitzOn P S hS νSq_i M L hδ hmeas
    hM_nonneg hM_int hbound hL_nonneg hL_int hLip hL_mom
  have hunif := (tendsto_uniform_of_equiLipschitzOn ((isCompact_probSimplex K).prod isCompact_Icc)
    (fun p (hp : p ∈ probSimplex K ×ˢ Set.Icc Γ_L Γ_U) ↦ hpt p.1 hp.1 p.2 hp.2) hLip).2
  exact fun ε hε ↦ (hunif ε hε).mono fun n hn w hw Γ hΓm ↦ hn (w, Γ) ⟨hw, hΓm⟩

end UniformConvergence

end

end Papers.arxiv_2606_04416
