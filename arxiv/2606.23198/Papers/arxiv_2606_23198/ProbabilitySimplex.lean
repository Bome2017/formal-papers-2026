module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.LimitingMirrorFlow
public import Papers.arxiv_2606_23198.MirrorFlow
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2606_23198.SubgradientFlow
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Mirror Flows and Incremental Learning on the Probability Simplex

This module formalizes under standard Lean axioms the convex geometry, entropic mirror potential,
log-sum-exp Fenchel conjugate and softmax gradient, max-coordinate support function and active-face
subdifferential, near-vertex initialization asymptotics, and singular-initialization limiting
mirror-flow dynamics on the probability simplex $\Delta_d \subset \mathbb{R}^d$.

## Main declarations

* `Papers.arxiv_2606_23198.unitSumHyperplane`, `Papers.arxiv_2606_23198.probSimplex`,
  `Papers.arxiv_2606_23198.mem_probSimplex_iff_ofLp_mem_range_stdSimplex`,
  `Papers.arxiv_2606_23198.probSimplex_eq_preimage_range_stdSimplex`,
  `Papers.arxiv_2606_23198.probSimplex_eq_range_stdSimplex`,
  `Papers.arxiv_2606_23198.posProbSimplex`,
  `Papers.arxiv_2606_23198.intrinsicInterior_probSimplex`: unit-sum affine hyperplane
  $\mathcal{S}_1$, probability simplex $\Delta_d = \mathbb{R}_{\ge 0}^d \cap \mathcal{S}_1$ and
  its canonical identification with `Convexity.StdSimplex ℝ (Fin d)`, strictly positive simplex,
  closedness, convexity, compactness, affine span, and relative interior identification
  $\mathrm{ri}\,\Delta_d = \Delta_{d, > 0}$.
* `Papers.arxiv_2606_23198.simplexEntropicPotential`,
  `Papers.arxiv_2606_23198.simplexEntropicPotential_eq_ite`,
  `Papers.arxiv_2606_23198.effDom_simplexEntropicPotential`,
  `Papers.arxiv_2606_23198.isGammaZero_simplexEntropicPotential`,
  `Papers.arxiv_2606_23198.subdiff_simplexEntropicPotential_of_mem_posProbSimplex`:
  affine-constrained entropic mirror potential
  $h(x) = \sum_k (x_k \log x_k - x_k) + \iota_{\mathcal{S}_1}(x)$ on $\mathbb{R}_{\ge 0}^d$,
  membership in $\Gamma_0(\mathbb{R}^d)$ for $d > 0$, and subdifferential
  $\partial h(x) = \log x + \mathbb{R}\mathbf{1}$ on $\mathrm{ri}\,\Delta_d$.
* `Papers.arxiv_2606_23198.softmaxVec`,
  `Papers.arxiv_2606_23198.softmaxVec_eq_div_sum_abs_exp`,
  `Papers.arxiv_2606_23198.fenchelConj_simplexEntropicPotential`,
  `Papers.arxiv_2606_23198.effDom_fenchelConj_simplexEntropicPotential`,
  `Papers.arxiv_2606_23198.hasGradientAt_fenchelConj_simplexEntropicPotential`,
  `Papers.arxiv_2606_23198.subdiff_fenchelConj_simplexEntropicPotential`: softmax map
  $e^w / \|e^w\|_1$, log-sum-exp Fenchel conjugate $h^*(w) = 1 + \log(\sum_i e^{w_i})$ with full
  domain $\mathbb{R}^d$, and gradient/subdifferential formula $\nabla h^*(w) = e^w / \|e^w\|_1$.
* `Papers.arxiv_2606_23198.supportFun_probSimplex`,
  `Papers.arxiv_2606_23198.simplexActiveCoords`,
  `Papers.arxiv_2606_23198.simplexActiveFinset`,
  `Papers.arxiv_2606_23198.subdiff_supportFun_probSimplex`,
  `Papers.arxiv_2606_23198.subdiff_supportFun_probSimplex_eq_sum`,
  `Papers.arxiv_2606_23198.subdiff_supportFun_probSimplex_eq_convexHull`: support function
  $\sigma_{\Delta_d}(w) = \max_i w_i$ with full domain and subdifferential domain $\mathbb{R}^d$,
  active coordinate set $I(w) = \{k \mid w_k = \max_i w_i\}$, and the three equivalent active-face
  representations of $\partial \sigma_{\Delta_d}(w)$.
* `Papers.arxiv_2606_23198.simplexNearVertexPrimalInit`,
  `Papers.arxiv_2606_23198.simplexNearVertexDualInit`,
  `Papers.arxiv_2606_23198.simplexLimitDualInit`,
  `Papers.arxiv_2606_23198.tendsto_norm_simplexNearVertexDualInit_div`,
  `Papers.arxiv_2606_23198.tendsto_norm_simplexNearVertexDualInit_atTop`,
  `Papers.arxiv_2606_23198.tendsto_norm_inv_smul_simplexNearVertexDualInit`,
  `Papers.arxiv_2606_23198.simplex_nearVertex_mirrorFlow_exists`,
  `Papers.arxiv_2606_23198.simplex_limiting_mirrorFlow`,
  `Papers.arxiv_2606_23198.simplex_limiting_mirrorFlow_of_ker_eq_bot`,
  `Papers.arxiv_2606_23198.simplex_limiting_mirrorFlow_canonical`,
  `Papers.arxiv_2606_23198.simplex_limiting_mirrorFlow_identity_exists`: near-$e_1$ primal and
  dual initializations for $d > 1$, norm scaling
  $\mu^\varepsilon \sim \sqrt{d - 1}\log(1/\varepsilon)$, normalized limit $\overline{w}_0$,
  existence of finite-$\varepsilon$ mirror-flow trajectories, and convergence of rescaled
  trajectories to the sparse active-face limiting mirror flow on $\Delta_d$.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{subsec:simplex}` (Section 4.3, lines 535–587): `unitSumHyperplane`, `probSimplex`,
  `posProbSimplex`, `intrinsicInterior_probSimplex`, `simplexEntropicPotential`,
  `isGammaZero_simplexEntropicPotential`, `subdiff_simplexEntropicPotential_of_mem_posProbSimplex`,
  `supportFun_probSimplex`, `effDom_supportFun_probSimplex`, `subdiffDom_supportFun_probSimplex`,
  `simplexActiveCoords`, `subdiff_supportFun_probSimplex`,
  `subdiff_supportFun_probSimplex_eq_convexHull`, `simplexNearVertexPrimalInit`,
  `simplexNearVertexDualInit`, `simplexLimitDualInit`,
  `tendsto_norm_simplexNearVertexDualInit_div`, `tendsto_norm_simplexNearVertexDualInit_atTop`,
  `tendsto_norm_inv_smul_simplexNearVertexDualInit`, `simplex_nearVertex_mirrorFlow_exists`,
  `simplex_limiting_mirrorFlow`, `simplex_limiting_mirrorFlow_of_ker_eq_bot`,
  `simplex_limiting_mirrorFlow_canonical`, and `simplex_limiting_mirrorFlow_identity_exists`.
* `\label{lem:mirror-potential-simplex}` (Appendix C.3.1, Lemma C.1, lines 1347–1375):
  `softmaxVec`, `softmaxVec_eq_div_sum_abs_exp`, `fenchelConj_simplexEntropicPotential`,
  `effDom_fenchelConj_simplexEntropicPotential`,
  `hasGradientAt_fenchelConj_simplexEntropicPotential`, and
  `subdiff_fenchelConj_simplexEntropicPotential`.
* `\label{lem:proof-support-function-simplex}` (Appendix C.3.2, Lemma C.2, lines 1377–1415):
  `simplexActiveFinset`, `subdiff_supportFun_probSimplex_eq_sum`,
  `subdiff_supportFun_probSimplex_eq_convexHull`, and `subdiff_supportFun_probSimplex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Private Euclidean and scalar entropy helpers -/
section PrivateHelpers
private lemma euclidean_inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i := by simp [PiLp.inner_apply, mul_comm]
private lemma euclidean_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]
private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]; exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_sum_finset {α ι E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {s : Finset ι} {f : ι → α → E} {g : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i t hit ih =>
      simp_rw [Finset.sum_insert hit]; exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Scalar KL / Gibbs inequality `a - b ≤ a log a - a log b` for `a ≥ 0` and `b > 0`. -/
private lemma sub_le_mul_log_sub_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log a - a * Real.log b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hb.le]
  · have hkl := mul_le_mul_of_nonneg_left
      (Real.self_sub_one_le_mul_log (div_nonneg ha_pos.le hb.le)) hb.le
    have h1 : b * (a / b - 1) = a - b := by rw [mul_sub, mul_div_cancel₀ a hb.ne', mul_one]
    have h2 : b * (a / b * Real.log (a / b)) = a * Real.log a - a * Real.log b := by
      rw [← mul_assoc, mul_div_cancel₀ a hb.ne', Real.log_div ha_pos.ne' hb.ne', mul_sub]
    linarith
private lemma sub_one_pos_of_one_lt {d : ℕ} (hd : 1 < d) : 0 < (d : ℝ) - 1 := by
  linarith [show (1 : ℝ) < d from Nat.one_lt_cast.2 hd]
private lemma sum_fin_ite_zero_eq {d : ℕ} (hd : 0 < d) (a b : ℝ) :
    (∑ i : Fin d, if i.1 = 0 then a else b) = a + ((d : ℝ) - 1) * b := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.2 (Finset.mem_univ i₀)),
    Finset.sum_singleton, add_comm]
  have hrest : ∑ i ∈ Finset.univ \ {i₀}, (if i.1 = 0 then a else b) =
      ∑ _i ∈ Finset.univ \ {i₀}, b := Finset.sum_congr rfl fun i hi ↦ by
    have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2 (Fin.ext h))
    simp [hi0]
  rw [show (if i₀.1 = 0 then a else b) = a from rfl, hrest, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 (Finset.mem_univ i₀)),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Nat.cast_sub hd, Nat.cast_one]
private lemma tendsto_log_one_div_atTop :
    Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [one_div, Real.log_inv, Function.comp_def] using
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
end PrivateHelpers

/-! ### Probability simplex geometry and entropic mirror potential -/
section SimplexGeometryAndPotential
/-- The affine hyperplane $\mathcal{S}_1 = \{x \in \mathbb{R}^d \mid \sum_{k=1}^d x_k = 1\}$ of
vectors in `EuclideanSpace ℝ (Fin d)` whose coordinates sum to `1`. -/
def unitSumHyperplane (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∑ k : Fin d, x k = 1}
/-- Definitional set-comprehension of `unitSumHyperplane`. -/
theorem unitSumHyperplane_def (d : ℕ) :
    unitSumHyperplane d = {x : EuclideanSpace ℝ (Fin d) | ∑ k : Fin d, x k = 1} := (rfl)
@[simp, grind =] theorem mem_unitSumHyperplane_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitSumHyperplane d ↔ ∑ k : Fin d, x k = 1 := (Iff.rfl)
/-- The hyperplane `unitSumHyperplane d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitSumHyperplane (d : ℕ) : IsClosed (unitSumHyperplane d) :=
  isClosed_eq (continuous_sum_finset fun k _ ↦ PiLp.continuous_apply 2 _ k) continuous_const
/-- The hyperplane `unitSumHyperplane d` is convex. -/
theorem convex_unitSumHyperplane (d : ℕ) : Convex ℝ (unitSumHyperplane d) := by
  intro x hx y hy a b _ _ hab; rw [mem_unitSumHyperplane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy, mul_one]; exact hab
/-- For `d > 0`, `unitSumHyperplane d` is nonempty. -/
theorem unitSumHyperplane_nonempty {d : ℕ} (hd : 0 < d) : (unitSumHyperplane d).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by simp [PiLp.single_apply]⟩
/-- The probability simplex
$\Delta_d = \{x \in \mathbb{R}^d \mid (\forall k,\, 0 \le x_k) \wedge \sum_{k=1}^d x_k = 1\}$ in
`EuclideanSpace ℝ (Fin d)`. -/
def probSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ k : Fin d, 0 ≤ x k) ∧ ∑ k : Fin d, x k = 1}
/-- Definitional set-comprehension of `probSimplex`. -/
theorem probSimplex_def (d : ℕ) : probSimplex d =
    {x : EuclideanSpace ℝ (Fin d) | (∀ k : Fin d, 0 ≤ x k) ∧ ∑ k : Fin d, x k = 1} := (rfl)
@[simp, grind =] theorem mem_probSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ probSimplex d ↔ (∀ k : Fin d, 0 ≤ x k) ∧ ∑ k : Fin d, x k = 1 := (Iff.rfl)
/-- Decomposition $\Delta_d = \mathbb{R}_{\ge 0}^d \cap \mathcal{S}_1$ of `probSimplex d` as the
intersection of the nonnegative orthant and `unitSumHyperplane d`. -/
theorem probSimplex_eq_inter (d : ℕ) : probSimplex d =
    {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 0 ≤ x k} ∩ unitSumHyperplane d := by ext x; simp
/-- Bridge identifying membership in `probSimplex d` on `EuclideanSpace ℝ (Fin d)` with weight
vectors of Mathlib's canonical `Convexity.StdSimplex ℝ (Fin d)` via `WithLp.ofLp`. -/
theorem mem_probSimplex_iff_ofLp_mem_range_stdSimplex {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ probSimplex d ↔
      x.ofLp ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑s.weights) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm
/-- Set-level identification of `probSimplex d` as the preimage of the weight-vector range of
`Convexity.StdSimplex ℝ (Fin d)` under `WithLp.ofLp`. -/
theorem probSimplex_eq_preimage_range_stdSimplex (d : ℕ) :
    probSimplex d =
      WithLp.ofLp ⁻¹' Set.range (fun s : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑s.weights) :=
  Set.ext fun _ ↦ mem_probSimplex_iff_ofLp_mem_range_stdSimplex
/-- Image representation of `probSimplex d` as the range of `Convexity.StdSimplex ℝ (Fin d)`
embedded into `EuclideanSpace ℝ (Fin d)` via `WithLp.toLp 2`. -/
theorem probSimplex_eq_range_stdSimplex (d : ℕ) :
    probSimplex d =
      Set.range (fun s : Convexity.StdSimplex ℝ (Fin d) ↦ WithLp.toLp 2 (⇑s.weights)) := by
  ext x; rw [mem_probSimplex_iff_ofLp_mem_range_stdSimplex]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, WithLp.ofLp_injective 2 hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, congrArg WithLp.ofLp hs⟩⟩
/-- Each canonical basis vector $e_k$ belongs to `probSimplex d`. -/
theorem single_mem_probSimplex {d : ℕ} (k : Fin d) :
    EuclideanSpace.single k (1 : ℝ) ∈ probSimplex d := by
  refine ⟨fun i ↦ ?_, by simp [PiLp.single_apply]⟩
  simp only [PiLp.single_apply]; split_ifs <;> norm_num
/-- For `d > 0`, `probSimplex d` is nonempty. -/
theorem probSimplex_nonempty {d : ℕ} (hd : 0 < d) : (probSimplex d).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), single_mem_probSimplex ⟨0, hd⟩⟩
/-- The probability simplex `probSimplex d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_probSimplex (d : ℕ) : IsClosed (probSimplex d) := by
  rw [probSimplex_eq_inter, show {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 0 ≤ x k} =
    ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x k} by ext x; simp]
  exact (isClosed_iInter fun k ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ k)).inter (isClosed_unitSumHyperplane d)
/-- The probability simplex `probSimplex d` is convex. -/
theorem convex_probSimplex (d : ℕ) : Convex ℝ (probSimplex d) := by
  rw [probSimplex_eq_inter]; refine Convex.inter (fun x hx y hy a b ha hb _ k ↦ ?_)
    (convex_unitSumHyperplane d)
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))
/-- The probability simplex `probSimplex d` is compact. -/
theorem isCompact_probSimplex (d : ℕ) : IsCompact (probSimplex d) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_probSimplex d) ?_
  rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt d, fun x hx ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hle_one : ∀ k : Fin d, x k ≤ 1 := fun k ↦ by
    rw [← hx.2]; exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ k)
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ k : Fin d, ‖x k‖ ^ 2
      = ∑ k : Fin d, x k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_of_nonneg (hx.1 k)]
    _ ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by nlinarith [hx.1 k, hle_one k]
    _ = d := by simp
/-- The strictly positive probability simplex
$\Delta_{d, > 0} = \{x \in \mathbb{R}^d \mid (\forall k,\, 0 < x_k) \wedge
\sum_{k=1}^d x_k = 1\}$. -/
def posProbSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ k : Fin d, 0 < x k) ∧ ∑ k : Fin d, x k = 1}
/-- Definitional set-comprehension of `posProbSimplex`. -/
theorem posProbSimplex_def (d : ℕ) : posProbSimplex d =
    {x : EuclideanSpace ℝ (Fin d) | (∀ k : Fin d, 0 < x k) ∧ ∑ k : Fin d, x k = 1} := (rfl)
@[simp, grind =] theorem mem_posProbSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ posProbSimplex d ↔ (∀ k : Fin d, 0 < x k) ∧ ∑ k : Fin d, x k = 1 := (Iff.rfl)
/-- Every point of `posProbSimplex d` belongs to `probSimplex d`. -/
theorem posProbSimplex_subset_probSimplex (d : ℕ) : posProbSimplex d ⊆ probSimplex d :=
  fun _ hx ↦ ⟨fun k ↦ (hx.1 k).le, hx.2⟩
/-- For `d > 0`, `posProbSimplex d` is nonempty (witnessed by $(1/d, \dots, 1/d)$). -/
theorem posProbSimplex_nonempty {d : ℕ} (hd : 0 < d) : (posProbSimplex d).Nonempty := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ) / d), ⟨fun _ ↦ by positivity, ?_⟩⟩
  simp [Finset.sum_const, hd_pos.ne']
/-- The underlying set of `affineSpan ℝ (probSimplex d)` is `unitSumHyperplane d`. -/
theorem affineSpan_probSimplex_coe (d : ℕ) :
    (affineSpan ℝ (probSimplex d) : Set (EuclideanSpace ℝ (Fin d))) = unitSumHyperplane d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [show probSimplex 0 = ∅ by ext x; simp, show unitSumHyperplane 0 = ∅ by ext x; simp]
  · let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := unitSumHyperplane d
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ (hp₁ : ∑ k, p₁ k = 1) (hp₂ : ∑ k, p₂ k = 1)
            (hp₃ : ∑ k, p₃ k = 1) ↦ by
          change ∑ k : Fin d, (c • (p₁ - p₂) + p₃) k = 1
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp₁, hp₂, hp₃]
          ring }
    have hle : affineSpan ℝ (probSimplex d) ≤ A := affineSpan_le.2 fun _ hx ↦ hx.2
    refine Subset.antisymm (SetLike.coe_subset_coe.2 hle) fun y hy ↦ ?_
    let i₀ : Fin d := ⟨0, hd⟩
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
    have he₀_mem : e i₀ ∈ affineSpan ℝ (probSimplex d) :=
      subset_affineSpan ℝ (probSimplex d) (single_mem_probSimplex i₀)
    have hdir : ∀ k : Fin d, e k -ᵥ e i₀ ∈ (affineSpan ℝ (probSimplex d)).direction := fun k ↦ by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (single_mem_probSimplex k) (single_mem_probSimplex i₀)
    have hsum_dir : ∑ k : Fin d, y k • (e k -ᵥ e i₀) ∈ (affineSpan ℝ (probSimplex d)).direction :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (y k) (hdir k)
    have hy_eq : (∑ k : Fin d, y k • (e k -ᵥ e i₀)) +ᵥ e i₀ = y := by
      change (∑ k : Fin d, y k • (e k - e i₀)) + e i₀ = y
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        mem_unitSumHyperplane_iff.1 hy, one_smul, sub_add_cancel]
      exact (euclidean_eq_sum_single y).symm
    rw [← hy_eq]; exact AffineSubspace.vadd_mem_of_mem_direction hsum_dir he₀_mem
/-- The relative interior `intrinsicInterior ℝ (probSimplex d)` equals `posProbSimplex d`. -/
theorem intrinsicInterior_probSimplex (d : ℕ) :
    intrinsicInterior ℝ (probSimplex d) = posProbSimplex d := by
  ext x; constructor
  · intro hx; have hx_mem : x ∈ probSimplex d := intrinsicInterior_subset hx
    refine ⟨fun k₀ ↦ ?_, hx_mem.2⟩; by_contra hk₀_le
    have hx_k₀ : x k₀ = 0 := le_antisymm (not_lt.1 hk₀_le) (hx_mem.1 k₀)
    obtain ⟨k₁, _, hk₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx_mem.2.trans_ne one_ne_zero)
    have hk_ne : k₁ ≠ k₀ := fun h ↦ hk₁_ne (h ▸ hx_k₀)
    let v : EuclideanSpace ℝ (Fin d) :=
      EuclideanSpace.single k₁ (1 : ℝ) - EuclideanSpace.single k₀ (1 : ℝ)
    have hv_sum : ∑ k : Fin d, v k = 0 := by
      simp [v, PiLp.sub_apply, Finset.sum_sub_distrib, PiLp.single_apply]
    have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.1 hx).2
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht_nhds := (hcont.tendsto' 0 x (by simp)).eventually hev
    obtain ⟨t, ht_imp, ht_pos⟩ :=
      ((ht_nhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace ht_pos : 0 < t := mem_Ioi.1 ht_pos
    have ht_aff : x + t • v ∈ affineSpan ℝ (probSimplex d) := by
      rw [← SetLike.mem_coe, affineSpan_probSimplex_coe, mem_unitSumHyperplane_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx_mem.2, hv_sum, mul_zero, add_zero]
    have ht_mem := (ht_imp ht_aff).1 k₀
    have hval : (x + t • v) k₀ = -t := by simp [v, hx_k₀, hk_ne.symm]
    linarith
  · intro hx; rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    have hx_aff : x ∈ affineSpan ℝ (probSimplex d) := by
      rw [← SetLike.mem_coe, affineSpan_probSimplex_coe, mem_unitSumHyperplane_iff]; exact hx.2
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 0 < y k} := by
      rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 0 < y k} =
        ⋂ k : Fin d, {y : EuclideanSpace ℝ (Fin d) | 0 < y k} by ext y; simp]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k)
    refine ⟨hx_aff, Filter.mem_of_superset (hopen.mem_nhds hx.1) fun y hy_pos hy_aff ↦ ?_⟩
    exact ⟨fun k ↦ (hy_pos k).le, show y ∈ unitSumHyperplane d by
      rwa [← affineSpan_probSimplex_coe, SetLike.mem_coe]⟩
/-- The affine-constrained entropic mirror potential on `EuclideanSpace ℝ (Fin d)`, equal to
$\sum_{k=1}^d (x_k \log x_k - x_k) + \iota_{\mathcal{S}_1}(x)$ on $\mathbb{R}_{\ge 0}^d$ and
$+\infty$ outside $\mathbb{R}_{\ge 0}^d$. -/
noncomputable def simplexEntropicPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EReal := by
  classical exact if ∀ k : Fin d, 0 ≤ x k then
    ((∑ k : Fin d, (x k * Real.log (x k) - x k) : ℝ) : EReal) +
      indicatorFun (unitSumHyperplane d) x else ⊤
/-- Definitional formula of `simplexEntropicPotential`. -/
theorem simplexEntropicPotential_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEntropicPotential d x = by
      classical exact if ∀ k : Fin d, 0 ≤ x k then
        ((∑ k : Fin d, (x k * Real.log (x k) - x k) : ℝ) : EReal) +
          indicatorFun (unitSumHyperplane d) x else ⊤ := (rfl)
/-- Piecewise representation of `simplexEntropicPotential d` as
`∑ k, (x k * log (x k) - x k)` on `probSimplex d` and `⊤` outside `probSimplex d`. -/
theorem simplexEntropicPotential_eq_ite (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEntropicPotential d x = by
      classical exact if x ∈ probSimplex d then
        ((∑ k : Fin d, (x k * Real.log (x k) - x k) : ℝ) : EReal) else ⊤ := by
  classical rw [simplexEntropicPotential_def]; split_ifs with h1 h2 h3
  · rw [indicatorFun_of_mem h2.2, add_zero]
  · rw [indicatorFun_of_notMem (fun hs ↦ h2 ⟨h1, hs⟩), EReal.coe_add_top]
  · exact False.elim (h1 h3.1)
  · rfl
/-- Value of `simplexEntropicPotential d` on `probSimplex d`. -/
theorem simplexEntropicPotential_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ probSimplex d) :
    simplexEntropicPotential d x =
      ((∑ k : Fin d, (x k * Real.log (x k) - x k) : ℝ) : EReal) := by
  classical rw [simplexEntropicPotential_eq_ite]; simp only [hx, ite_true]
/-- Outside `probSimplex d`, `simplexEntropicPotential d` evaluates to `⊤`. -/
theorem simplexEntropicPotential_of_notMem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ probSimplex d) : simplexEntropicPotential d x = ⊤ := by
  classical rw [simplexEntropicPotential_eq_ite]; simp only [hx, ite_false]
/-- The effective domain of `simplexEntropicPotential d` is `probSimplex d`. -/
@[simp] theorem effDom_simplexEntropicPotential (d : ℕ) :
    effDom (simplexEntropicPotential d) = probSimplex d := by
  ext x; by_cases hx : x ∈ probSimplex d
  · rw [mem_effDom_iff, simplexEntropicPotential_of_mem hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [mem_effDom_iff, simplexEntropicPotential_of_notMem hx]; simp [hx]
/-- For `d > 0`, `simplexEntropicPotential d` belongs to $\Gamma_0(\mathbb{R}^d)$. -/
theorem isGammaZero_simplexEntropicPotential {d : ℕ} (hd : 0 < d) :
    IsGammaZero (simplexEntropicPotential d) := by
  classical
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ k : Fin d, (x k * Real.log (x k) - x k)
  have hite : simplexEntropicPotential d =
      fun x ↦ if x ∈ probSimplex d then (g x : EReal) else ⊤ :=
    funext (simplexEntropicPotential_eq_ite d)
  have hg_cont : Continuous g := continuous_sum_finset fun k _ ↦
    (Real.continuous_mul_log.comp (PiLp.continuous_apply 2 _ k)).sub (PiLp.continuous_apply 2 _ k)
  have hg_conv : ConvexOn ℝ (probSimplex d) g := by
    have h1d : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t - t) :=
      Real.convexOn_mul_log.sub (convexOn_id (convex_Ici 0))
    refine ⟨convex_probSimplex d, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        h1d.2 (hx.1 k) (hy.1 k) ha hb hab
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [hite]; exact TauCeti.ite_ne_bot x
  · obtain ⟨x₀, hx₀⟩ := probSimplex_nonempty hd
    exact ⟨x₀, by rw [simplexEntropicPotential_of_mem hx₀]; exact EReal.coe_ne_top _⟩
  · rw [hite]; exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
    | bot =>
        rw [show simplexEntropicPotential d ⁻¹' Iic ⊥ = ∅ by
          ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, hite, TauCeti.ite_ne_bot,
            mem_empty_iff_false]]
        exact isClosed_empty
    | coe r =>
        have hpre : simplexEntropicPotential d ⁻¹' Iic (r : EReal) =
            probSimplex d ∩ {x | g x ≤ r} := by
          ext x; by_cases hx : x ∈ probSimplex d
          · simp only [mem_preimage, mem_Iic, simplexEntropicPotential_of_mem hx,
              EReal.coe_le_coe_iff, mem_inter_iff, hx, true_and, Set.mem_ofPred_eq, g]
          · simp only [mem_preimage, mem_Iic, simplexEntropicPotential_of_notMem hx, top_le_iff,
              EReal.coe_ne_top, mem_inter_iff, hx, false_and]
        rw [hpre]; exact (isClosed_probSimplex d).inter (isClosed_le hg_cont continuous_const)
    | top =>
        rw [show simplexEntropicPotential d ⁻¹' Iic ⊤ = univ by ext x; simp]; exact isClosed_univ

/-- On the relative interior `posProbSimplex d`, the subdifferential of
`simplexEntropicPotential d` is $\log x + \mathbb{R}\mathbf{1}$:
$$\partial h(x) = \{(\log x_k + c)_{k=1}^d \mid c \in \mathbb{R}\}.$$ -/
theorem subdiff_simplexEntropicPotential_of_mem_posProbSimplex {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ posProbSimplex d) :
    subdiff (simplexEntropicPotential d) x =
      {WithLp.toLp 2 (fun k ↦ Real.log (x k) + c) | c : ℝ} := by
  have hx_mem : x ∈ probSimplex d := posProbSimplex_subset_probSimplex d hx
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∑ k : Fin d, (y k * Real.log (y k) - y k)
  ext z
  simp only [mem_subdiff_iff, simplexEntropicPotential_of_mem hx_mem, ne_eq, EReal.coe_ne_bot,
    not_false_eq_true, EReal.coe_ne_top, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hz
    obtain ⟨i₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
    refine ⟨z i₀ - Real.log (x i₀), ?_⟩
    ext k; change Real.log (x k) + (z i₀ - Real.log (x i₀)) = z k
    by_cases hk : k = i₀
    · subst hk; ring
    · let v : EuclideanSpace ℝ (Fin d) :=
        EuclideanSpace.single k (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ)
      let φ : ℝ → ℝ := fun t ↦ g (x + t • v) - t * (z k - z i₀)
      have hδ_pos : 0 < min (x k) (x i₀) := lt_min (hx.1 k) (hx.1 i₀)
      have hloc_min : IsLocalMin φ 0 := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ_pos) hδ_pos] with t ht
        have habs : |t| < min (x k) (x i₀) := abs_lt.2 ht
        have hy_mem : x + t • v ∈ probSimplex d := by
          refine ⟨fun j ↦ ?_, ?_⟩
          · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
              smul_eq_mul]
            by_cases hjk : j = k
            · subst hjk; simp only [ite_true, hk, ite_false]
              linarith [(abs_lt.1 (lt_of_lt_of_le habs (min_le_left _ _))).1]
            · by_cases hj0 : j = i₀
              · subst hj0; simp only [hjk, ite_false, ite_true]
                linarith [(abs_lt.1 (lt_of_lt_of_le habs (min_le_right _ _))).2]
              · simp only [hjk, hj0, ite_false]; linarith [hx.1 j]
          · simp [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_sub_distrib, PiLp.single_apply, hx.2]
        have hineq := hz (x + t • v)
        rw [simplexEntropicPotential_of_mem hy_mem, add_sub_cancel_left, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hineq
        have hinner : ⟪z, t • v⟫_ℝ = t * (z k - z i₀) := by
          rw [real_inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
            EuclideanSpace.inner_single_right]; simp
        rw [hinner] at hineq; dsimp only [φ]
        have hφ0 : g (x + (0 : ℝ) • v) - 0 * (z k - z i₀) = g x := by simp
        rw [hφ0]; linarith
      have hderiv_g : HasDerivAt (fun t : ℝ ↦ g (x + t • v))
          (Real.log (x k) - Real.log (x i₀)) 0 := by
        have hcoord : ∀ j : Fin d, HasDerivAt
            (fun t : ℝ ↦ (x + t • v) j * Real.log ((x + t • v) j) - (x + t • v) j)
            (Real.log (x j) * v j) 0 := fun j ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ x j + t * v j) (v j) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
          have hval0 : x j + (0 : ℝ) * v j = x j := by ring
          have hd_ml : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log (x j) + 1)
              (x j + (0 : ℝ) * v j) := by rw [hval0]; exact Real.hasDerivAt_mul_log (hx.1 j).ne'
          refine ((hd_ml.comp (0 : ℝ) hlin).sub hlin).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply])
            |>.congr_deriv (by ring)
        refine (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [g]) |>.congr_deriv ?_
        simp only [v, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, PiLp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hlin_z : HasDerivAt (fun t : ℝ ↦ t * (z k - z i₀)) (z k - z i₀) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (z k - z i₀)
      have hzero : (Real.log (x k) - Real.log (x i₀)) - (z k - z i₀) = 0 := by
        rw [← (hderiv_g.sub hlin_z).deriv]; exact hloc_min.deriv_eq_zero
      linarith
  · rintro ⟨c, rfl⟩ y
    by_cases hy : y ∈ probSimplex d
    · rw [simplexEntropicPotential_of_mem hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hinner : ⟪WithLp.toLp 2 (fun k ↦ Real.log (x k) + c), y - x⟫_ℝ =
          ∑ k : Fin d, Real.log (x k) * (y k - x k) := by
        rw [euclidean_inner_eq_sum]
        simp only [PiLp.sub_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hy.2, hx.2, sub_self, mul_zero, add_zero]
      rw [hinner, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by linarith [sub_le_mul_log_sub_mul_log (hy.1 k) (hx.1 k)]
    · rw [simplexEntropicPotential_of_notMem hy]; exact le_top

end SimplexGeometryAndPotential

/-! ### Softmax map and Fenchel conjugate of the simplex entropic potential -/
section SoftmaxAndConjugate
/-- The softmax vector $e^w / \sum_{j=1}^d e^{w_j}$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def softmaxVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Real.exp (w i) / ∑ j : Fin d, Real.exp (w j))
/-- Definitional formula of `softmaxVec`. -/
theorem softmaxVec_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    softmaxVec w = WithLp.toLp 2 (fun i ↦ Real.exp (w i) / ∑ j : Fin d, Real.exp (w j)) := (rfl)
@[simp, grind =] theorem softmaxVec_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    softmaxVec w i = Real.exp (w i) / ∑ j : Fin d, Real.exp (w j) := (rfl)
private lemma simplex_sum_exp_pos {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j : Fin d, Real.exp (w j) :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (w j))
    (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd))
/-- For `d > 0`, the $\ell^1$ norm $\sum_j |e^{w_j}|$ equals $\sum_j e^{w_j} > 0$, so `softmaxVec`
agrees with $e^w / \|e^w\|_1$. -/
theorem softmaxVec_eq_div_sum_abs_exp {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, |Real.exp (w j)| = ∑ j : Fin d, Real.exp (w j)) ∧
      (0 < ∑ j : Fin d, Real.exp (w j)) ∧
      ∀ i : Fin d, softmaxVec w i = Real.exp (w i) / ∑ j : Fin d, |Real.exp (w j)| := by
  have habs : ∑ j : Fin d, |Real.exp (w j)| = ∑ j : Fin d, Real.exp (w j) :=
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (Real.exp_pos (w j))
  exact ⟨habs, simplex_sum_exp_pos hd w, fun i ↦ by rw [habs, softmaxVec_apply]⟩
/-- For `d > 0`, `softmaxVec w` lies in `posProbSimplex d`. -/
theorem softmaxVec_mem_posProbSimplex {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    softmaxVec w ∈ posProbSimplex d := by
  have hZ := simplex_sum_exp_pos hd w
  refine ⟨fun i ↦ div_pos (Real.exp_pos (w i)) hZ, ?_⟩
  simp only [softmaxVec_apply, ← Finset.sum_div]; exact div_self hZ.ne'
/-- For `d > 0`, `softmaxVec w` lies in `probSimplex d`. -/
theorem softmaxVec_mem_probSimplex {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    softmaxVec w ∈ probSimplex d :=
  posProbSimplex_subset_probSimplex d (softmaxVec_mem_posProbSimplex hd w)
/-- **Fenchel conjugate of the entropic mirror potential on the probability simplex.**
For `d > 0` and all `w : EuclideanSpace ℝ (Fin d)`,
$h^*(w) = 1 + \log\left(\sum_{i=1}^d e^{w_i}\right)$. -/
theorem fenchelConj_simplexEntropicPotential {d : ℕ} (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (simplexEntropicPotential d) w =
      ((1 + Real.log (∑ i : Fin d, Real.exp (w i)) : ℝ) : EReal) := by
  rw [fenchelConj_apply]
  set Z : ℝ := ∑ j : Fin d, Real.exp (w j)
  have hZ : 0 < Z := simplex_sum_exp_pos hd w
  let p : EuclideanSpace ℝ (Fin d) := softmaxVec w
  have hp_pos : p ∈ posProbSimplex d := softmaxVec_mem_posProbSimplex hd w
  have hp_mem : p ∈ probSimplex d := posProbSimplex_subset_probSimplex d hp_pos
  have hlog_p : ∀ i : Fin d, Real.log (p i) = w i - Real.log Z := fun i ↦ by
    change Real.log (softmaxVec w i) = w i - Real.log Z
    rw [softmaxVec_apply, Real.log_div (Real.exp_pos (w i)).ne' hZ.ne', Real.log_exp]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : x ∈ probSimplex d
    · rw [simplexEntropicPotential_of_mem hx, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        euclidean_inner_eq_sum]
      have hsum_kl : ∑ i : Fin d, (x i - p i) ≤
          ∑ i : Fin d, (x i * Real.log (x i) - x i * (w i - Real.log Z)) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← hlog_p i]; exact sub_le_mul_log_sub_mul_log (hx.1 i) (hp_pos.1 i)
      have hlhs : ∑ i : Fin d, (x i - p i) = 0 := by
        rw [Finset.sum_sub_distrib, hx.2, hp_pos.2, sub_self]
      have h1 : ∑ i : Fin d, x i * (w i - Real.log Z) = ∑ i : Fin d, w i * x i - Real.log Z := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (w i)
      rw [hlhs, Finset.sum_sub_distrib, h1] at hsum_kl
      have h2 : ∑ i : Fin d, (x i * Real.log (x i) - x i) =
          ∑ i : Fin d, x i * Real.log (x i) - 1 := by rw [Finset.sum_sub_distrib, hx.2]
      linarith
    · rw [simplexEntropicPotential_of_notMem hx, EReal.sub_top]; exact bot_le
  · refine le_trans ?_ (le_iSup (fun x ↦ (⟪w, x⟫_ℝ : EReal) - simplexEntropicPotential d x) p)
    rw [simplexEntropicPotential_of_mem hp_mem, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      euclidean_inner_eq_sum]
    have hp_ent : ∑ i : Fin d, (p i * Real.log (p i) - p i) =
        ∑ i : Fin d, w i * p i - Real.log Z - 1 := by
      calc ∑ i : Fin d, (p i * Real.log (p i) - p i)
          = ∑ i : Fin d, (w i * p i - p i * Real.log Z - p i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hlog_p i]; ring
        _ = ∑ i : Fin d, w i * p i - (∑ i : Fin d, p i) * Real.log Z - ∑ i : Fin d, p i := by
            simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = ∑ i : Fin d, w i * p i - Real.log Z - 1 := by rw [hp_pos.2, one_mul]
    linarith
/-- For `d > 0`, `effDom (fenchelConj (simplexEntropicPotential d)) = Set.univ`. -/
@[simp] theorem effDom_fenchelConj_simplexEntropicPotential {d : ℕ} (hd : 0 < d) :
    effDom (fenchelConj (simplexEntropicPotential d)) = Set.univ := by
  ext w; rw [mem_effDom_iff, fenchelConj_simplexEntropicPotential hd w]
  exact ⟨fun _ ↦ mem_univ w, fun _ ↦ EReal.coe_ne_top _⟩
/-- For `d > 0`, `subdiffDom (fenchelConj (simplexEntropicPotential d)) = Set.univ`. -/
@[simp] theorem subdiffDom_fenchelConj_simplexEntropicPotential {d : ℕ} (hd : 0 < d) :
    subdiffDom (fenchelConj (simplexEntropicPotential d)) = Set.univ :=
  subdiffDom_fenchelConj_eq_univ_of_effDom_eq_univ
    (isGammaZero_simplexEntropicPotential hd) (effDom_fenchelConj_simplexEntropicPotential hd)
/-- **Gradient of the log-sum-exp Fenchel conjugate on the simplex.**
For `d > 0` and all `w : EuclideanSpace ℝ (Fin d)`, the real conjugate
$v \mapsto 1 + \log(\sum_{i=1}^d e^{v_i})$ has gradient `softmaxVec w` at `w`. -/
theorem hasGradientAt_fenchelConj_simplexEntropicPotential {d : ℕ} (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + Real.log (∑ i : Fin d, Real.exp (v i)))
      (softmaxVec w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i
  have hexp : ∀ i : Fin d, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (v i))
      (Real.exp (w i) • π i) w := fun i ↦
    ((Real.hasDerivAt_exp (w i)).comp_hasFDerivAt w (π i).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, Real.exp (v i))
      (∑ i : Fin d, Real.exp (w i) • π i) w :=
    (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hexp i).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hd_log : HasDerivAt Real.log (∑ i : Fin d, Real.exp (w i))⁻¹ (∑ i : Fin d, Real.exp (w i)) :=
    Real.hasDerivAt_log (simplex_sum_exp_pos hd w).ne'
  have hlog :
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.log (∑ i : Fin d, Real.exp (v i)))
      ((∑ i : Fin d, Real.exp (w i))⁻¹ • ∑ i : Fin d, Real.exp (w i) • π i) w :=
    (hd_log.comp_hasFDerivAt w hsum).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine (hlog.const_add (1 : ℝ)).congr_fderiv ?_
  ext u; rw [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_sum]
  simp only [smul_apply, sum_apply, smul_eq_mul, π, PiLp.proj_apply, softmaxVec_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- For `d > 0` and all `w`, `subdiff (fenchelConj (simplexEntropicPotential d)) w` is the
singleton `{softmaxVec w}`. -/
theorem subdiff_fenchelConj_simplexEntropicPotential {d : ℕ} (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin d)) :
    subdiff (fenchelConj (simplexEntropicPotential d)) w = {softmaxVec w} := by
  have hh_conj := (isGammaZero_simplexEntropicPotential hd).fenchelConj
  have htoReal : (fun v : EuclideanSpace ℝ (Fin d) ↦
      (fenchelConj (simplexEntropicPotential d) v).toReal) =
      fun v ↦ 1 + Real.log (∑ i : Fin d, Real.exp (v i)) := by
    ext v; rw [fenchelConj_simplexEntropicPotential hd v, EReal.toReal_coe]
  refine subdiff_eq_singleton_of_hasGradientAt hh_conj.convex_epigraph hh_conj.ne_bot
    (Eventually.of_forall fun y ↦ by
      rw [fenchelConj_simplexEntropicPotential hd y]; exact EReal.coe_ne_top _) ?_
  rw [htoReal]; exact hasGradientAt_fenchelConj_simplexEntropicPotential hd w
/-- Subgradient reciprocity: for `d > 0`, `w ∈ subdiff (simplexEntropicPotential d) x` iff
`x = softmaxVec w`. -/
theorem mem_subdiff_simplexEntropicPotential_iff_eq_softmaxVec {d : ℕ} (hd : 0 < d)
    {x w : EuclideanSpace ℝ (Fin d)} :
    w ∈ subdiff (simplexEntropicPotential d) x ↔ x = softmaxVec w := by
  rw [(isGammaZero_simplexEntropicPotential hd).mem_subdiff_iff_mem_subdiff_fenchelConj,
    subdiff_fenchelConj_simplexEntropicPotential hd w, mem_singleton_iff]
end SoftmaxAndConjugate

/-! ### Support function of the probability simplex and active-face subdifferential -/
section SupportFunAndActiveSet
/-- For `d > 0` and all `w : EuclideanSpace ℝ (Fin d)`, the support function of `probSimplex d` is
the maximum coordinate $\sigma_{\Delta_d}(w) = \max_{1 \le i \le d} w_i$. -/
theorem supportFun_probSimplex {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    supportFun (probSimplex d) w =
      ((Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd))
        (fun i ↦ w i) : ℝ) : EReal) := by
  rw [supportFun_apply]
  set hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd)
  set m : ℝ := Finset.univ.sup' hne (fun i ↦ w i)
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
  · rw [EReal.coe_le_coe_iff, euclidean_inner_eq_sum]
    calc ∑ i : Fin d, w i * x i
        ≤ ∑ i : Fin d, m * x i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ w j) (Finset.mem_univ i)) (hx.1 i)
      _ = m * ∑ i : Fin d, x i := (Finset.mul_sum _ _ _).symm
      _ = m := by rw [hx.2, mul_one]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ w i)
    refine le_trans ?_ (le_biSup (fun x ↦ (⟪w, x⟫_ℝ : EReal)) (single_mem_probSimplex i₀))
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
      EReal.coe_le_coe_iff]; exact hi₀.le
/-- For `d > 0`, `effDom (supportFun (probSimplex d)) = Set.univ`. -/
@[simp] theorem effDom_supportFun_probSimplex {d : ℕ} (hd : 0 < d) :
    effDom (supportFun (probSimplex d)) = Set.univ := by
  ext w; rw [mem_effDom_iff, supportFun_probSimplex hd w]
  exact ⟨fun _ ↦ mem_univ w, fun _ ↦ EReal.coe_ne_top _⟩
/-- For `d > 0`, `subdiffDom (supportFun (probSimplex d)) = Set.univ`. -/
@[simp] theorem subdiffDom_supportFun_probSimplex {d : ℕ} (hd : 0 < d) :
    subdiffDom (supportFun (probSimplex d)) = Set.univ := by
  have hind := isGammaZero_indicatorFun (probSimplex_nonempty hd) (convex_probSimplex d)
    (isClosed_probSimplex d)
  have hdom : effDom (fenchelConj (indicatorFun (probSimplex d))) = Set.univ := by
    rw [fenchelConj_indicatorFun]; exact effDom_supportFun_probSimplex hd
  rw [← fenchelConj_indicatorFun]
  exact subdiffDom_fenchelConj_eq_univ_of_effDom_eq_univ hind hdom
/-- For `d > 0`, `affineSpan ℝ (effDom (supportFun (probSimplex d))) = ⊤`. -/
theorem affineSpan_effDom_supportFun_probSimplex {d : ℕ} (hd : 0 < d) :
    affineSpan ℝ (effDom (supportFun (probSimplex d))) = ⊤ := by
  rw [effDom_supportFun_probSimplex hd]
  exact eq_top_iff.2 fun x _ ↦ subset_affineSpan ℝ Set.univ (mem_univ x)
/-- For `d > 0`, every `w₀` satisfies the mirror-flow initialization qualification condition for
`indicatorFun (probSimplex d)` and any linear operator `L`. -/
theorem mem_mirrorFlow_init_supportFun_probSimplex {d : ℕ} (hd : 0 < d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    w₀ ∈ subdiffDom (supportFun (probSimplex d)) ∩
      (intrinsicInterior ℝ (effDom (supportFun (probSimplex d))) +
        (LinearMap.range L : Set _)) := by
  have hind := isGammaZero_indicatorFun (probSimplex_nonempty hd) (convex_probSimplex d)
    (isClosed_probSimplex d)
  have hdom : effDom (fenchelConj (indicatorFun (probSimplex d))) = Set.univ := by
    rw [fenchelConj_indicatorFun]; exact effDom_supportFun_probSimplex hd
  simpa only [fenchelConj_indicatorFun] using mem_mirrorFlow_init_of_effDom_eq_univ hind hdom L w₀
/-- Active set of coordinates $I(w) = \{k \mid \forall i,\, w_i \le w_k\}$ attaining the maximum
entry of `w : EuclideanSpace ℝ (Fin d)`. -/
def simplexActiveCoords {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Set (Fin d) :=
  {k : Fin d | ∀ i : Fin d, w i ≤ w k}
/-- Definitional set-comprehension of `simplexActiveCoords`. -/
theorem simplexActiveCoords_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    simplexActiveCoords w = {k : Fin d | ∀ i : Fin d, w i ≤ w k} := (rfl)
@[simp, grind =] theorem mem_simplexActiveCoords_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    {k : Fin d} : k ∈ simplexActiveCoords w ↔ ∀ i : Fin d, w i ≤ w k := (Iff.rfl)
/-- For `d > 0`, `k ∈ simplexActiveCoords w` iff `w k = max_i w_i`. -/
theorem mem_simplexActiveCoords_iff_eq_sup' {d : ℕ} (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin d)} {k : Fin d} :
    k ∈ simplexActiveCoords w ↔
      w k = Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd)) (w ·) := by
  set hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd)
  rw [mem_simplexActiveCoords_iff]
  refine ⟨fun hk ↦ le_antisymm (Finset.le_sup' (w ·) (Finset.mem_univ k))
    (Finset.sup'_le hne (w ·) fun i _ ↦ hk i), fun hk i ↦ ?_⟩
  rw [hk]; exact Finset.le_sup' (w ·) (Finset.mem_univ i)
/-- Active `Finset` of coordinates $\{k \in \mathrm{Fin}\,d \mid \forall i,\, w_i \le w_k\}$
attaining the maximum entry of `w`. -/
noncomputable def simplexActiveFinset {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun k ↦ ∀ i : Fin d, w i ≤ w k) (Classical.decPred _) Finset.univ
/-- Definitional formula of `simplexActiveFinset`. -/
theorem simplexActiveFinset_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    simplexActiveFinset w = @Finset.filter (Fin d) (fun k ↦ ∀ i : Fin d, w i ≤ w k)
      (Classical.decPred _) Finset.univ := (rfl)
@[simp, grind =] theorem mem_simplexActiveFinset_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    {k : Fin d} : k ∈ simplexActiveFinset w ↔ ∀ i : Fin d, w i ≤ w k := by
  simp [simplexActiveFinset_def]
/-- Coercion from `simplexActiveFinset w` to `Set (Fin d)` recovers `simplexActiveCoords w`. -/
@[simp] theorem coe_simplexActiveFinset {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    (simplexActiveFinset w : Set (Fin d)) = simplexActiveCoords w := by ext k; simp
/-- For `d > 0`, `simplexActiveFinset w` is nonempty. -/
theorem simplexActiveFinset_nonempty {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    (simplexActiveFinset w).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd)) (fun i ↦ w i)
  exact ⟨k, mem_simplexActiveFinset_iff.2 ((mem_simplexActiveCoords_iff_eq_sup' hd).2 hk.symm)⟩
/-- **Subdifferential of the support function of the probability simplex (support-restricted face
form).** For `d > 0` and all `w : EuclideanSpace ℝ (Fin d)`,
$$\partial \sigma_{\Delta_d}(w) = \{y \in \Delta_d \mid \mathrm{supp}(y) \subseteq I(w)\}.$$ -/
theorem subdiff_supportFun_probSimplex {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    subdiff (supportFun (probSimplex d)) w =
      {y ∈ probSimplex d | Function.support (fun k : Fin d ↦ y k) ⊆ simplexActiveCoords w} := by
  have hind := isGammaZero_indicatorFun (probSimplex_nonempty hd) (convex_probSimplex d)
    (isClosed_probSimplex d)
  set hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hd)
  set m : ℝ := Finset.univ.sup' hne (fun i ↦ w i)
  ext y
  rw [← fenchelConj_indicatorFun, ← hind.mem_subdiff_iff_mem_subdiff_fenchelConj,
    mem_subdiff_iff_add_fenchelConj_eq, fenchelConj_indicatorFun, supportFun_probSimplex hd w]
  change indicatorFun (probSimplex d) y + (m : EReal) = (⟪w, y⟫_ℝ : EReal) ↔ _
  by_cases hy : y ∈ probSimplex d
  · simp only [indicatorFun_of_mem hy, zero_add, EReal.coe_eq_coe_iff, euclidean_inner_eq_sum,
      Set.mem_sep_iff, hy, true_and]
    have hdiff : m - ∑ i : Fin d, w i * y i = ∑ i : Fin d, (m - w i) * y i := by
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hy.2, mul_one]
    have hterm_nn : ∀ i : Fin d, 0 ≤ (m - w i) * y i := fun i ↦
      mul_nonneg (sub_nonneg.2 (Finset.le_sup' (fun j ↦ w j) (Finset.mem_univ i))) (hy.1 i)
    refine ⟨fun hmy k hk_supp ↦ ?_, fun hsupp ↦ ?_⟩
    · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).1 (by linarith) k
        (Finset.mem_univ k)
      have hmw := (mul_eq_zero.1 hk0).resolve_right (Function.mem_support.1 hk_supp)
      exact (mem_simplexActiveCoords_iff_eq_sup' hd).2 (sub_eq_zero.1 hmw).symm
    · have hsum0 : ∑ i : Fin d, (m - w i) * y i = 0 := Finset.sum_eq_zero fun k _ ↦ by
        by_cases hyk : y k = 0
        · simp [hyk]
        · have hwk := (mem_simplexActiveCoords_iff_eq_sup' hd).1
            (hsupp (Function.mem_support.2 hyk))
          change (m - w k) * y k = 0; rw [hwk, sub_self, zero_mul]
      linarith
  · rw [indicatorFun_of_notMem hy, EReal.top_add_coe]
    exact ⟨fun h ↦ False.elim (EReal.top_ne_coe _ h), fun h ↦ False.elim (hy h.1)⟩
/-- **Subdifferential of the support function of the probability simplex (active-coordinate convex
combination form).** For `d > 0` and all `w : EuclideanSpace ℝ (Fin d)`,
$$\partial \sigma_{\Delta_d}(w) = \left\{\sum_{k \in I(w)} \alpha_k e_k \,\middle|\,
  (\forall k \in I(w),\, 0 \le \alpha_k) \wedge \sum_{k \in I(w)} \alpha_k = 1\right\}.$$ -/
theorem subdiff_supportFun_probSimplex_eq_sum {d : ℕ} (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin d)) :
    subdiff (supportFun (probSimplex d)) w =
      {p : EuclideanSpace ℝ (Fin d) | ∃ α : Fin d → ℝ,
        (∀ k ∈ simplexActiveFinset w, 0 ≤ α k) ∧ (∑ k ∈ simplexActiveFinset w, α k = 1) ∧
        p = ∑ k ∈ simplexActiveFinset w, α k • EuclideanSpace.single k (1 : ℝ)} := by
  rw [subdiff_supportFun_probSimplex hd w]; ext p; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hp_mem, hp_supp⟩
    have hzero : ∀ k ∉ simplexActiveFinset w, p k = 0 := fun k hk_not ↦ by
      by_contra hpk
      exact hk_not (mem_simplexActiveFinset_iff.2 (hp_supp (Function.mem_support.2 hpk)))
    refine ⟨fun k ↦ p k, fun k _ ↦ hp_mem.1 k, ?_, ?_⟩
    · rw [← hp_mem.2]; exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hzero k hk
    · nth_rw 1 [euclidean_eq_sum_single p]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      rw [hzero k hk, zero_smul]
  · rintro ⟨α, hα_nn, hα_sum, rfl⟩
    have hcoord : ∀ j : Fin d,
        (∑ k ∈ simplexActiveFinset w, α k • EuclideanSpace.single k (1 : ℝ)) j =
          if j ∈ simplexActiveFinset w then α j else 0 :=
      fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    refine ⟨⟨fun j ↦ ?_, ?_⟩, fun j hj ↦ ?_⟩
    · rw [hcoord]; split_ifs with hj; exacts [hα_nn j hj, le_rfl]
    · simp_rw [hcoord]; rw [Finset.sum_ite_mem, Finset.univ_inter, hα_sum]
    · have hj_ne : (if j ∈ simplexActiveFinset w then α j else 0) ≠ 0 := by
        rw [← hcoord j]; exact Function.mem_support.1 hj
      by_cases hj_mem : j ∈ simplexActiveFinset w
      · exact mem_simplexActiveFinset_iff.1 hj_mem
      · simp [hj_mem] at hj_ne
/-- **Subdifferential of the support function of the probability simplex (convex-hull form).**
For `d > 0` and all `w : EuclideanSpace ℝ (Fin d)`, $\partial \sigma_{\Delta_d}(w)$ is the convex
hull of $(e_k)_{k \in I(w)}$. -/
theorem subdiff_supportFun_probSimplex_eq_convexHull {d : ℕ} (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin d)) :
    subdiff (supportFun (probSimplex d)) w =
      convexHull ℝ ((fun k : Fin d ↦ EuclideanSpace.single k (1 : ℝ)) ''
        simplexActiveCoords w) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_subdiff (supportFun (probSimplex d)) w))
  · rw [subdiff_supportFun_probSimplex_eq_sum hd w]; rintro p ⟨α, hα_nn, hα_sum, rfl⟩
    have hmem : ∀ k ∈ simplexActiveFinset w,
        EuclideanSpace.single k (1 : ℝ) ∈
          (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) '' simplexActiveCoords w :=
      fun k hk ↦ ⟨k, mem_simplexActiveCoords_iff.2 (mem_simplexActiveFinset_iff.1 hk), rfl⟩
    have hcm := (simplexActiveFinset w).centerMass_mem_convexHull (R := ℝ) hα_nn
      (by linarith : 0 < ∑ k ∈ simplexActiveFinset w, α k) hmem
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hα_sum] at hcm
  · rintro _ ⟨k, hk, rfl⟩; rw [subdiff_supportFun_probSimplex hd w]
    refine ⟨single_mem_probSimplex k, fun j hj ↦ ?_⟩
    have hjk : j = k := by by_contra hne; exact Function.mem_support.1 hj (by simp [hne])
    exact hjk ▸ hk
/-- Differential-inclusion characterization of the limiting mirror flow on `probSimplex d`: for
`d > 0`, `(wBar, xBar)` solves `IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) L q` iff for
a.e. $s \ge 0$, $\overline{w}'(s) = -\nabla\ell(\overline{x}(s))$ and
$\overline{x}(s) \in \partial\sigma_{\Delta_d}(\overline{w}(s))$. -/
theorem isMirrorFlowWithPrimal_indicatorFun_probSimplex_iff {d : ℕ} (hd : 0 < d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) L q wBar xBar ↔
      ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))),
        DifferentiableAt ℝ wBar s ∧ deriv wBar s = -gradQuadLoss L q (xBar s) ∧
          xBar s ∈ subdiff (supportFun (probSimplex d)) (wBar s) := by
  have hind := isGammaZero_indicatorFun (probSimplex_nonempty hd) (convex_probSimplex d)
    (isClosed_probSimplex d)
  rw [isMirrorFlowWithPrimal_def]
  exact eventually_congr (Eventually.of_forall fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ by rw [hind.mem_subdiff_iff_mem_subdiff_fenchelConj,
      fenchelConj_indicatorFun])
/-- Active-face quadratic minimization property for any Lipschitz limiting mirror flow on
`probSimplex d`: for a.e. $s \ge 0$,
$\overline{x}(s) \in \mathrm{Argmin}\{\ell(y) \mid y \in \Delta_d,\,
\mathrm{supp}(y) \subseteq I(\overline{w}(s))\}$. -/
theorem primal_argmin_limiting_probSimplex {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ)
    {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hLip : LipschitzOnWith K wBar (Ici 0))
    (hxBar : IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar xBar) :
    ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))),
      xBar s ∈ argminSet {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}
        (quadLoss M.toEuclideanLin q c) := by
  have hind := isGammaZero_indicatorFun (probSimplex_nonempty hd) (convex_probSimplex d)
    (isClosed_probSimplex d)
  have hw0 := mem_mirrorFlow_init_supportFun_probSimplex hd M.toEuclideanLin (wBar 0)
  rw [← fenchelConj_indicatorFun] at hw0
  filter_upwards [primal_argmin_of_mirrorFlow_euclidean hind hM hq c hw0 hLip rfl hxBar] with
    s ⟨hs_arg, _⟩
  rwa [fenchelConj_indicatorFun, subdiff_supportFun_probSimplex hd (wBar s)] at hs_arg
end SupportFunAndActiveSet

/-! ### Near-vertex initialization asymptotics and limiting mirror flow on the simplex -/
section NearVertexLimitingFlow
/-- Near-vertex primal initialization
$x_0^\varepsilon = (1 - \varepsilon, \frac{\varepsilon}{d - 1}, \dots, \frac{\varepsilon}{d - 1})$
near the first canonical basis vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexNearVertexPrimalInit {d : ℕ} (ε : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then 1 - ε else ε / ((d : ℝ) - 1))
/-- Definitional formula of `simplexNearVertexPrimalInit`. -/
theorem simplexNearVertexPrimalInit_def {d : ℕ} (ε : ℝ) :
    simplexNearVertexPrimalInit (d := d) ε =
      WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then 1 - ε else ε / ((d : ℝ) - 1)) := (rfl)
@[simp, grind =] theorem simplexNearVertexPrimalInit_apply {d : ℕ} (ε : ℝ) (i : Fin d) :
    simplexNearVertexPrimalInit (d := d) ε i =
      if i.1 = 0 then 1 - ε else ε / ((d : ℝ) - 1) := (rfl)
/-- Near-vertex dual initialization
$w_0^\varepsilon = (\log(1 - \varepsilon), \log\frac{\varepsilon}{d - 1}, \dots,
\log\frac{\varepsilon}{d - 1})$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexNearVertexDualInit {d : ℕ} (ε : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    if i.1 = 0 then Real.log (1 - ε) else Real.log (ε / ((d : ℝ) - 1)))
/-- Definitional formula of `simplexNearVertexDualInit`. -/
theorem simplexNearVertexDualInit_def {d : ℕ} (ε : ℝ) :
    simplexNearVertexDualInit (d := d) ε =
      WithLp.toLp 2 (fun i : Fin d ↦
        if i.1 = 0 then Real.log (1 - ε) else Real.log (ε / ((d : ℝ) - 1))) := (rfl)
@[simp, grind =] theorem simplexNearVertexDualInit_apply {d : ℕ} (ε : ℝ) (i : Fin d) :
    simplexNearVertexDualInit (d := d) ε i =
      if i.1 = 0 then Real.log (1 - ε) else Real.log (ε / ((d : ℝ) - 1)) := (rfl)
/-- Limiting normalized dual initialization
$\overline{w}_0 = -(0, \frac{1}{\sqrt{d - 1}}, \dots, \frac{1}{\sqrt{d - 1}})$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexLimitDualInit (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then (0 : ℝ) else 1 / Real.sqrt ((d : ℝ) - 1))
/-- Definitional formula of `simplexLimitDualInit`. -/
theorem simplexLimitDualInit_def (d : ℕ) :
    simplexLimitDualInit d = -WithLp.toLp 2 (fun i : Fin d ↦
      if i.1 = 0 then (0 : ℝ) else 1 / Real.sqrt ((d : ℝ) - 1)) := (rfl)
@[simp, grind =] theorem simplexLimitDualInit_apply (d : ℕ) (i : Fin d) :
    simplexLimitDualInit d i =
      -(if i.1 = 0 then (0 : ℝ) else 1 / Real.sqrt ((d : ℝ) - 1)) := (rfl)
private noncomputable def nearVertexUnnormalizedLimit (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then (0 : ℝ) else (-1 : ℝ))
private lemma norm_nearVertexUnnormalizedLimit {d : ℕ} (hd : 1 < d) :
    ‖nearVertexUnnormalizedLimit d‖ = Real.sqrt ((d : ℝ) - 1) := by
  have hsq : ‖nearVertexUnnormalizedLimit d‖ ^ 2 = (d : ℝ) - 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcongr : (∑ i : Fin d, ‖nearVertexUnnormalizedLimit d i‖ ^ 2) =
        ∑ i : Fin d, if i.1 = 0 then (0 : ℝ) else (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i.1 = 0 <;> simp [nearVertexUnnormalizedLimit, hi]
    rw [hcongr, sum_fin_ite_zero_eq (zero_lt_one.trans hd), zero_add, mul_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- For `d > 1`, `simplexLimitDualInit d` has Euclidean norm `1`. -/
theorem norm_simplexLimitDualInit {d : ℕ} (hd : 1 < d) : ‖simplexLimitDualInit d‖ = 1 := by
  have hd_sub := sub_one_pos_of_one_lt hd
  have hsq : ‖simplexLimitDualInit d‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcongr : (∑ i : Fin d, ‖simplexLimitDualInit d i‖ ^ 2) =
        ∑ i : Fin d, if i.1 = 0 then (0 : ℝ) else (1 / Real.sqrt ((d : ℝ) - 1)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 = 0 <;> simp [hi]
    rw [hcongr, sum_fin_ite_zero_eq (zero_lt_one.trans hd), zero_add, one_div, inv_pow,
      Real.sq_sqrt hd_sub.le]
    exact mul_inv_cancel₀ hd_sub.ne'
  exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (simplexLimitDualInit d)])
/-- For `d > 1`, the initial active coordinate set of `simplexLimitDualInit d` is `{⟨0, _⟩}`. -/
theorem simplexActiveCoords_simplexLimitDualInit {d : ℕ} (hd : 1 < d) :
    simplexActiveCoords (simplexLimitDualInit d) = {⟨0, zero_lt_one.trans hd⟩} := by
  have hneg : -(1 / Real.sqrt ((d : ℝ) - 1)) < 0 :=
    neg_neg_of_pos (one_div_pos.2 (Real.sqrt_pos.2 (sub_one_pos_of_one_lt hd)))
  ext k; simp only [mem_simplexActiveCoords_iff, mem_singleton_iff]; constructor
  · intro hk; by_contra hk0
    have hk_val : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    have hle := hk ⟨0, zero_lt_one.trans hd⟩
    simp only [simplexLimitDualInit_apply, ite_true, neg_zero, hk_val, ite_false] at hle; linarith
  · rintro rfl i; by_cases hi : i.1 = 0
    · simp [hi]
    · simp only [simplexLimitDualInit_apply, hi, ite_false, ite_true, neg_zero]; exact hneg.le
/-- For `d > 1` and $\varepsilon \in (0, 1)$, `simplexNearVertexPrimalInit ε` belongs to
`posProbSimplex d`. -/
theorem simplexNearVertexPrimalInit_mem_posProbSimplex {d : ℕ} (hd : 1 < d) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    simplexNearVertexPrimalInit (d := d) ε ∈ posProbSimplex d := by
  have hd_sub := sub_one_pos_of_one_lt hd
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [simplexNearVertexPrimalInit_apply]
    split_ifs; exacts [by linarith [hε.2], div_pos hε.1 hd_sub]
  · simp only [simplexNearVertexPrimalInit_apply]
    rw [sum_fin_ite_zero_eq (zero_lt_one.trans hd), mul_div_cancel₀ ε hd_sub.ne']; ring
/-- For `d > 1` and $\varepsilon \in (0, 1)$, `simplexNearVertexPrimalInit ε` belongs to
`probSimplex d`. -/
theorem simplexNearVertexPrimalInit_mem_probSimplex {d : ℕ} (hd : 1 < d) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) : simplexNearVertexPrimalInit (d := d) ε ∈ probSimplex d :=
  posProbSimplex_subset_probSimplex d (simplexNearVertexPrimalInit_mem_posProbSimplex hd hε)
/-- For `d > 1` and $\varepsilon \in (0, 1)$, `softmaxVec (simplexNearVertexDualInit ε)` equals
`simplexNearVertexPrimalInit ε`. -/
theorem softmaxVec_simplexNearVertexDualInit {d : ℕ} (hd : 1 < d) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    softmaxVec (simplexNearVertexDualInit (d := d) ε) = simplexNearVertexPrimalInit (d := d) ε := by
  have hd_sub := sub_one_pos_of_one_lt hd
  have hexp_eq : ∀ j : Fin d, Real.exp (simplexNearVertexDualInit (d := d) ε j) =
      simplexNearVertexPrimalInit (d := d) ε j := fun j ↦ by
    simp only [simplexNearVertexDualInit_apply, simplexNearVertexPrimalInit_apply]
    split_ifs; exacts [Real.exp_log (by linarith [hε.2]), Real.exp_log (div_pos hε.1 hd_sub)]
  have hsum_one : ∑ j : Fin d, Real.exp (simplexNearVertexDualInit (d := d) ε j) = 1 := by
    simp_rw [hexp_eq]; exact (simplexNearVertexPrimalInit_mem_posProbSimplex hd hε).2
  ext i; rw [softmaxVec_apply, hexp_eq i, hsum_one, div_one]
/-- For `d > 1` and $\varepsilon \in (0, 1)$, `simplexNearVertexDualInit ε` belongs to
`subdiff (simplexEntropicPotential d) (simplexNearVertexPrimalInit ε)`. -/
theorem simplexNearVertexDualInit_mem_subdiff {d : ℕ} (hd : 1 < d) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    simplexNearVertexDualInit (d := d) ε ∈
      subdiff (simplexEntropicPotential d) (simplexNearVertexPrimalInit (d := d) ε) := by
  rw [mem_subdiff_simplexEntropicPotential_iff_eq_softmaxVec (zero_lt_one.trans hd)]
  exact (softmaxVec_simplexNearVertexDualInit hd hε).symm

private lemma tendsto_inv_log_smul_simplexNearVertexDualInit {d : ℕ} (hd : 1 < d) :
    Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε))⁻¹ • simplexNearVertexDualInit (d := d) ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (nearVertexUnnormalizedLimit d)) := by
  have hd_sub := sub_one_pos_of_one_lt hd
  have hinv_log_zero : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_one_div_atTop
  have hcoord : ∀ i : Fin d,
      Tendsto (fun ε : ℝ ↦ ((Real.log (1 / ε))⁻¹ • simplexNearVertexDualInit (d := d) ε) i)
        (𝓝[>] (0 : ℝ)) (𝓝 (nearVertexUnnormalizedLimit d i)) := fun i ↦ by
    change Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε))⁻¹ * simplexNearVertexDualInit (d := d) ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (if i.1 = 0 then (0 : ℝ) else (-1 : ℝ)))
    by_cases hi0 : i.1 = 0
    · simp only [simplexNearVertexDualInit_apply, hi0, ite_true]
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (1 - ε)) 0 :=
        (continuous_const.sub continuous_id).continuousAt.log (by norm_num)
      simpa using hinv_log_zero.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
    · simp only [simplexNearVertexDualInit_apply, hi0, ite_false]
      have hlim_rhs : Tendsto (fun ε : ℝ ↦ -1 - Real.log ((d : ℝ) - 1) * (Real.log (1 / ε))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
        simpa using tendsto_const_nhds.sub (hinv_log_zero.const_mul (Real.log ((d : ℝ) - 1)))
      refine hlim_rhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hL_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).2 hε.2)
      have hlog_div : Real.log (ε / ((d : ℝ) - 1)) =
          -Real.log (1 / ε) - Real.log ((d : ℝ) - 1) := by
        rw [Real.log_div hε.1.ne' hd_sub.ne', one_div, Real.log_inv, neg_neg]
      rw [hlog_div]; field_simp [hL_pos.ne']
  rw [euclidean_eq_sum_single (nearVertexUnnormalizedLimit d)]
  exact (tendsto_sum_finset fun i _ ↦
    (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))).congr fun _ ↦
      (euclidean_eq_sum_single _).symm

/-- **Asymptotic equivalence of the dual initialization norm.**
For `d > 1`, $\|w_0^\varepsilon\| / (\sqrt{d - 1}\,\log(1/\varepsilon)) \to 1$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_norm_simplexNearVertexDualInit_div {d : ℕ} (hd : 1 < d) :
    Tendsto (fun ε : ℝ ↦
        ‖simplexNearVertexDualInit (d := d) ε‖ / (Real.sqrt ((d : ℝ) - 1) * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.2 (sub_one_pos_of_one_lt hd)
  have hnorm_lim := (tendsto_inv_log_smul_simplexNearVertexDualInit hd).norm
  rw [norm_nearVertexUnnormalizedLimit hd] at hnorm_lim
  have hdiv := hnorm_lim.div_const (Real.sqrt ((d : ℝ) - 1))
  rw [div_self hsqrt_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hL_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).2 hε.2)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le)]
  field_simp [hL_pos.ne', hsqrt_pos.ne']

/-- **Divergence of the dual initialization norm.**
For `d > 1`, $\|w_0^\varepsilon\| \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_norm_simplexNearVertexDualInit_atTop {d : ℕ} (hd : 1 < d) :
    Tendsto (fun ε : ℝ ↦ ‖simplexNearVertexDualInit (d := d) ε‖) (𝓝[>] (0 : ℝ)) atTop := by
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.2 (sub_one_pos_of_one_lt hd)
  have hprod := Filter.Tendsto.pos_mul_atTop zero_lt_one
    (tendsto_norm_simplexNearVertexDualInit_div hd)
    (Tendsto.const_mul_atTop hsqrt_pos tendsto_log_one_div_atTop)
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hL_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).2 hε.2)
  exact div_mul_cancel₀ _ (mul_ne_zero hsqrt_pos.ne' hL_pos.ne')

/-- **Normalized dual initialization limit.**
For `d > 1`, $\|w_0^\varepsilon\|^{-1} w_0^\varepsilon \to \mathrm{simplexLimitDualInit}(d)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_norm_inv_smul_simplexNearVertexDualInit {d : ℕ} (hd : 1 < d) :
    Tendsto (fun ε : ℝ ↦
        ‖simplexNearVertexDualInit (d := d) ε‖⁻¹ • simplexNearVertexDualInit (d := d) ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (simplexLimitDualInit d)) := by
  have hv_norm := norm_nearVertexUnnormalizedLimit hd
  have hv_ne : ‖nearVertexUnnormalizedLimit d‖ ≠ 0 := by
    rw [hv_norm]; exact (Real.sqrt_pos.2 (sub_one_pos_of_one_lt hd)).ne'
  have hlim_v := tendsto_inv_log_smul_simplexNearVertexDualInit hd
  have hlim_smul := (hlim_v.norm.inv₀ hv_ne).smul hlim_v
  have htarget : ‖nearVertexUnnormalizedLimit d‖⁻¹ • nearVertexUnnormalizedLimit d =
      simplexLimitDualInit d := by
    ext i; rw [PiLp.smul_apply, smul_eq_mul, hv_norm, simplexLimitDualInit_apply]
    by_cases hi0 : i.1 = 0 <;> simp [nearVertexUnnormalizedLimit, hi0, one_div]
  rw [htarget] at hlim_smul
  refine hlim_smul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hL_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).2 hε.2)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_inv, inv_inv, smul_smul]
  have hsc : Real.log (1 / ε) * ‖simplexNearVertexDualInit (d := d) ε‖⁻¹ *
      (Real.log (1 / ε))⁻¹ = ‖simplexNearVertexDualInit (d := d) ε‖⁻¹ := by field_simp [hL_pos.ne']
  rw [hsc]

/-- On the probability simplex for `d > 0`, `IsMirrorFlow (simplexEntropicPotential d) L q w` holds
iff `(w, softmaxVec ∘ w)` solves `IsMirrorFlowWithPrimal (simplexEntropicPotential d) L q`. -/
theorem isMirrorFlow_simplexEntropicPotential_iff {d : ℕ} (hd : 0 < d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (w : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMirrorFlow (simplexEntropicPotential d) L q w ↔
      IsMirrorFlowWithPrimal (simplexEntropicPotential d) L q w (fun t ↦ softmaxVec (w t)) := by
  rw [isMirrorFlow_def]; refine ⟨?_, fun hx ↦ ⟨fun t ↦ softmaxVec (w t), hx⟩⟩
  rintro ⟨x, hx⟩; rw [isMirrorFlowWithPrimal_def] at hx ⊢
  filter_upwards [hx] with t ⟨hdw, hderiv, hsub⟩
  have hx_eq : x t = softmaxVec (w t) :=
    (mem_subdiff_simplexEntropicPotential_iff_eq_softmaxVec hd).1 hsub
  rw [hx_eq] at hderiv hsub; exact ⟨hdw, hderiv, hsub⟩

/-- **Existence and uniqueness of Lipschitz mirror-flow trajectories on the probability simplex.**
For `d > 0`, positive semidefinite `M`, `q ∈ range M.toEuclideanLin`, and any initial dual state
`w₀`, `w = mirrorFlowTrajectory (simplexEntropicPotential d) M.toEuclideanLin q w₀` and
`x(t) = softmaxVec (w(t))` form the unique Lipschitz dual mirror-flow solution on `[0, ∞)` with
primal trajectory in `posProbSimplex d`. -/
theorem simplex_existence_uniqueness_mirrorFlow {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    let w := mirrorFlowTrajectory (simplexEntropicPotential d) M.toEuclideanLin q w₀
    let x := fun t : ℝ ↦ softmaxVec (w t)
    (∃ K : ℝ≥0, LipschitzOnWith K w (Ici 0)) ∧
      w 0 = w₀ ∧ x 0 = softmaxVec w₀ ∧
      (∀ t : ℝ, x t ∈ posProbSimplex d) ∧
      IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q w x ∧
      ∀ (w' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0),
        LipschitzOnWith K' w' (Ici 0) →
        IsMirrorFlow (simplexEntropicPotential d) M.toEuclideanLin q w' →
        w' 0 = w₀ → EqOn w' w (Ici 0) := by
  intro w x
  have hh := isGammaZero_simplexEntropicPotential hd
  have hw₀ := mem_mirrorFlow_init_of_effDom_eq_univ hh
    (effDom_fenchelConj_simplexEntropicPotential hd) M.toEuclideanLin w₀
  have hLip : LipschitzOnWith _ w (Ici 0) :=
    (lipschitzWith_mirrorFlowTrajectory hh (isSymmPSD_toEuclideanLin hM) q hw₀).lipschitzOnWith
  have hw0 : w 0 = w₀ := mirrorFlowTrajectory_zero _ _ _ _
  have hmf : IsMirrorFlow (simplexEntropicPotential d) M.toEuclideanLin q w :=
    isMirrorFlow_mirrorFlowTrajectory hh (isSymmPSD_toEuclideanLin hM) hq hw₀
  have hx_flow : IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q w x :=
    (isMirrorFlow_simplexEntropicPotential_iff hd M.toEuclideanLin q w).1 hmf
  exact ⟨⟨_, hLip⟩, hw0, by simp [x, hw0], fun t ↦ softmaxVec_mem_posProbSimplex hd (w t),
    hx_flow, fun _ _ hLip' hmf' hw'0 ↦
      eqOn_mirrorFlowTrajectory_of_lipschitz hh (isSymmPSD_toEuclideanLin hM) hq hw₀ hLip' hmf'
        hw'0⟩

/-- **Explicit existence of finite-$\varepsilon$ mirror-flow trajectories near $e_1$.**
For `d > 1`, positive semidefinite `M`, `q ∈ range M.toEuclideanLin`, and $\varepsilon \in (0, 1)$,
the canonical trajectory initialized at `simplexNearVertexDualInit ε` starts at
`simplexNearVertexPrimalInit ε ∈ posProbSimplex d`, stays in `posProbSimplex d`, and solves
`IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q`. -/
theorem simplex_nearVertex_mirrorFlow_exists {d : ℕ} (hd : 1 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let w := mirrorFlowTrajectory (simplexEntropicPotential d) M.toEuclideanLin q
      (simplexNearVertexDualInit (d := d) ε)
    let x := fun t : ℝ ↦ softmaxVec (w t)
    (∃ K : ℝ≥0, LipschitzOnWith K w (Ici 0)) ∧
      w 0 = simplexNearVertexDualInit (d := d) ε ∧
      x 0 = simplexNearVertexPrimalInit (d := d) ε ∧
      (∀ t : ℝ, x t ∈ posProbSimplex d) ∧
      IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q w x := by
  intro w x
  obtain ⟨hLip, hw0, hx0, hpos, hflow, _⟩ :=
    simplex_existence_uniqueness_mirrorFlow (zero_lt_one.trans hd) hM hq
      (simplexNearVertexDualInit (d := d) ε)
  exact ⟨hLip, hw0, hx0.trans (softmaxVec_simplexNearVertexDualInit hd hε), hpos, hflow⟩

/-- **Limiting mirror flow on the probability simplex near $e_1$.**
For `d > 1`, positive semidefinite `M`, `q ∈ range M.toEuclideanLin`, `c : ℝ`, and any family
`(w_fam ε, x_fam ε)` of Lipschitz mirror-flow solutions for `simplexEntropicPotential d`
initialized at `simplexNearVertexDualInit ε` for small $\varepsilon > 0$, the rescaled trajectories
converge to the unique Lipschitz limiting mirror flow `wBar` on `probSimplex d` initialized at
`simplexLimitDualInit d`, with active-face simplex minimization
$\overline{x}(s) \in \mathrm{Argmin}\{\ell(y) \mid y \in \Delta_d,\,
\mathrm{supp}(y) \subseteq I(\overline{w}(s))\}$. -/
theorem simplex_limiting_mirrorFlow {d : ℕ} (hd : 1 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ)
    {w_fam x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = simplexNearVertexDualInit (d := d) ε ∧
        IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε)) :
    let μ : ℝ → ℝ := fun ε ↦ ‖simplexNearVertexDualInit (d := d) ε‖
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = simplexLimitDualInit d ∧
        IsMirrorFlow (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0),
          LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar' →
          wBar' 0 = simplexLimitDualInit d → EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = simplexLimitDualInit d →
      IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s)) 2
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * ‖gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s)) 1
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * |quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)|) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          xBar s ∈ argminSet {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}
            (quadLoss M.toEuclideanLin q c) ∧
          {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}.Nonempty ∧
          BddBelow (quadLoss M.toEuclideanLin q c ''
            {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}) ∧
          quadLoss M.toEuclideanLin q c (xBar s) = sInf (quadLoss M.toEuclideanLin q c ''
            {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)})) ∧
        (∀ {yBar : ℝ → EuclideanSpace ℝ (Fin d)} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal μ x_fam (ε_seq k) s) atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}
              (quadLoss M.toEuclideanLin q c)) := by
  intro μ
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hC_closed : IsClosed (effDom (simplexEntropicPotential d)) :=
    (effDom_simplexEntropicPotential d).symm ▸ isClosed_probSimplex d
  have hwBar₀ : simplexLimitDualInit d ∈
      subdiffDom (supportFun (effDom (simplexEntropicPotential d))) ∩
        (intrinsicInterior ℝ (effDom (supportFun (effDom (simplexEntropicPotential d)))) +
          (LinearMap.range M.toEuclideanLin : Set _)) := by
    rw [effDom_simplexEntropicPotential]
    exact mem_mirrorFlow_init_supportFun_probSimplex hd_pos M.toEuclideanLin _
  have haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖simplexNearVertexDualInit (d := d) ε‖⁻¹ • simplexNearVertexDualInit (d := d) ε -
        simplexLimitDualInit d ∈
          (affineSpan ℝ (effDom (supportFun (effDom (simplexEntropicPotential d)))) : Set _) := by
    rw [effDom_simplexEntropicPotential]
    exact eventually_sub_mem_affineSpan_of_eq_top
      (affineSpan_effDom_supportFun_probSimplex hd_pos) _ _ _
  have hmain := limiting_mirrorFlow_euclidean (isGammaZero_simplexEntropicPotential hd_pos)
    hC_closed (effDom_fenchelConj_simplexEntropicPotential hd_pos) hM hq c
    (tendsto_norm_simplexNearVertexDualInit_atTop hd) hflow_fam
    (tendsto_norm_inv_smul_simplexNearVertexDualInit hd) hwBar₀ haff
  rw [effDom_simplexEntropicPotential] at hmain
  refine ⟨hmain.1, fun {wBar xBar K_bar} hLip_bar hwBar0 hxBar {S} hS ↦ ?_⟩
  obtain ⟨ha, hb1, hb2, hb3, hb4, hc1, hc2, hc3, hc4, harg, hacc⟩ :=
    hmain.2 hLip_bar hwBar0 hxBar hS
  refine ⟨ha, hb1, hb2, hb3, hb4, hc1, hc2, hc3, hc4, ?_, fun hε_seq hpt ↦ ?_⟩
  · filter_upwards [harg] with s hs; rwa [subdiff_supportFun_probSimplex hd_pos (wBar s)] at hs
  · filter_upwards [hacc hε_seq hpt] with s hs
    rwa [subdiff_supportFun_probSimplex hd_pos (wBar s)] at hs

/-- **Positive-definite corollary for the limiting mirror flow on the probability simplex.**
When `M` is positive definite (`M.PosSemidef` and `LinearMap.ker M.toEuclideanLin = ⊥`), the
rescaled primal trajectories converge in $L^2([0, S], \mathbb{R}^d, s\,\mathrm{d}s)$ to `xBar`, and
`xBar s` is a.e. the strict unique minimizer on the active simplex face. -/
theorem simplex_limiting_mirrorFlow_of_ker_eq_bot {d : ℕ} (hd : 1 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (hker : LinearMap.ker M.toEuclideanLin = ⊥) (q : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {w_fam x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = simplexNearVertexDualInit (d := d) ε ∧
        IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε)) :
    let μ : ℝ → ℝ := fun ε ↦ ‖simplexNearVertexDualInit (d := d) ε‖
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = simplexLimitDualInit d →
      IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ rescaledPrimal μ x_fam ε s) 2 (weightedTimeMeasure S)) ∧
        MemLp xBar 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ rescaledPrimal μ x_fam ε s - xBar s) 2
            (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S, s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          ∀ y ∈ {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}, y ≠ xBar s →
            quadLoss M.toEuclideanLin q c (xBar s) < quadLoss M.toEuclideanLin q c y) := by
  intro μ
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hC_closed : IsClosed (effDom (simplexEntropicPotential d)) :=
    (effDom_simplexEntropicPotential d).symm ▸ isClosed_probSimplex d
  have hwBar₀ : simplexLimitDualInit d ∈
      subdiffDom (supportFun (effDom (simplexEntropicPotential d))) := by
    rw [effDom_simplexEntropicPotential, subdiffDom_supportFun_probSimplex hd_pos]; exact mem_univ _
  have haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖simplexNearVertexDualInit (d := d) ε‖⁻¹ • simplexNearVertexDualInit (d := d) ε -
        simplexLimitDualInit d ∈
          (affineSpan ℝ (effDom (supportFun (effDom (simplexEntropicPotential d)))) : Set _) := by
    rw [effDom_simplexEntropicPotential]
    exact eventually_sub_mem_affineSpan_of_eq_top
      (affineSpan_effDom_supportFun_probSimplex hd_pos) _ _ _
  have hcor := limiting_mirrorFlow_of_ker_eq_bot (isGammaZero_simplexEntropicPotential hd_pos)
    hC_closed (effDom_fenchelConj_simplexEntropicPotential hd_pos) (isSymmPSD_toEuclideanLin hM)
    hker q c (tendsto_norm_simplexNearVertexDualInit_atTop hd) hflow_fam
    (tendsto_norm_inv_smul_simplexNearVertexDualInit hd) hwBar₀ haff
  rw [effDom_simplexEntropicPotential] at hcor
  intro wBar xBar K_bar hLip_bar hwBar0 hxBar S hS
  obtain ⟨ha, hb1, hb2, hb3, hb4, hstrict⟩ := hcor.2 hLip_bar hwBar0 hxBar hS
  refine ⟨ha, hb1, hb2, hb3, hb4, ?_⟩
  filter_upwards [hstrict] with s hs; rwa [subdiff_supportFun_probSimplex hd_pos (wBar s)] at hs

/-- **End-to-end unconditional limiting mirror flow on the probability simplex.**
Instantiates `simplex_limiting_mirrorFlow` on the canonical finite-$\varepsilon$ trajectories
`w_ε = mirrorFlowTrajectory (simplexEntropicPotential d) M.toEuclideanLin q
(simplexNearVertexDualInit ε)` and `x_ε(t) = softmaxVec (w_ε(t))`. -/
theorem simplex_limiting_mirrorFlow_canonical {d : ℕ} (hd : 1 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ) :
    let w_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦
      mirrorFlowTrajectory (simplexEntropicPotential d) M.toEuclideanLin q
        (simplexNearVertexDualInit (d := d) ε)
    let x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε t ↦ softmaxVec (w_fam ε t)
    let μ : ℝ → ℝ := fun ε ↦ ‖simplexNearVertexDualInit (d := d) ε‖
    (∀ ε ∈ Ioo (0 : ℝ) 1,
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = simplexNearVertexDualInit (d := d) ε ∧
        x_fam ε 0 = simplexNearVertexPrimalInit (d := d) ε ∧
        (∀ t : ℝ, x_fam ε t ∈ posProbSimplex d) ∧
        IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε)) ∧
    (∃ (wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)) (K_bar : ℝ≥0),
      LipschitzOnWith K_bar wBar (Ici 0) ∧ wBar 0 = simplexLimitDualInit d ∧
        IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar xBar ∧
        ∀ {S : ℝ}, 0 < S →
          TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
          Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
              s * ‖gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s) -
                gradQuadLoss M.toEuclideanLin q (xBar s)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
              s * |quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s) -
                quadLoss M.toEuclideanLin q c (xBar s)|) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            xBar s ∈ argminSet {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}
              (quadLoss M.toEuclideanLin q c))) := by
  intro w_fam x_fam μ
  have hfin := fun ε (hε : ε ∈ Ioo (0 : ℝ) 1) ↦ simplex_nearVertex_mirrorFlow_exists hd hM hq hε
  have hflow_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = simplexNearVertexDualInit (d := d) ε ∧
        IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    obtain ⟨h1, h2, -, -, h5⟩ := hfin ε hε; exact ⟨h1, h2, h5⟩
  have hlim := simplex_limiting_mirrorFlow hd hM hq c hflow_ev
  obtain ⟨wBar, K_bar, hLip_bar, hwBar0, hmf_bar, -⟩ := hlim.1
  obtain ⟨xBar, hxBar⟩ := (isMirrorFlow_def _ _ _ _).1 hmf_bar
  refine ⟨hfin, ⟨wBar, xBar, K_bar, hLip_bar, hwBar0, hxBar, fun {S} hS ↦ ?_⟩⟩
  obtain ⟨ha, -, -, -, hb4, -, -, -, hc4, harg, -⟩ := hlim.2 hLip_bar hwBar0 hxBar hS
  exact ⟨ha, hb4, hc4, harg.mono fun s hs ↦ hs.1⟩

/-- Concrete non-degenerate positive-definite benchmark (`M = 1`, $\ell(x) = \frac{1}{2}\|x\|^2 -
\langle q, x\rangle + c$ on $\Delta_d$ for $d > 1$): witnesses joint satisfiability of the
hypotheses of `simplex_limiting_mirrorFlow` and `simplex_limiting_mirrorFlow_of_ker_eq_bot`. -/
theorem simplex_limiting_mirrorFlow_identity_exists {d : ℕ} (hd : 1 < d)
    (q : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    let M : Matrix (Fin d) (Fin d) ℝ := 1
    let w_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦
      mirrorFlowTrajectory (simplexEntropicPotential d) M.toEuclideanLin q
        (simplexNearVertexDualInit (d := d) ε)
    let x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε t ↦ softmaxVec (w_fam ε t)
    let μ : ℝ → ℝ := fun ε ↦ ‖simplexNearVertexDualInit (d := d) ε‖
    ∃ (wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)) (K_bar : ℝ≥0),
      LipschitzOnWith K_bar wBar (Ici 0) ∧ wBar 0 = simplexLimitDualInit d ∧
        IsMirrorFlowWithPrimal (indicatorFun (probSimplex d)) M.toEuclideanLin q wBar xBar ∧
        ∀ {S : ℝ}, 0 < S →
          TendstoUniformlyOn (rescaledDual μ w_fam) wBar (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
          Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S, s * ‖rescaledPrimal μ x_fam ε s - xBar s‖ ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            ∀ y ∈ {y ∈ probSimplex d | support (y ·) ⊆ simplexActiveCoords (wBar s)}, y ≠ xBar s →
              quadLoss M.toEuclideanLin q c (xBar s) < quadLoss M.toEuclideanLin q c y) := by
  intro M w_fam x_fam μ
  have hM : M.PosSemidef := Matrix.PosSemidef.one
  have hlin : M.toEuclideanLin = LinearMap.id := by ext x i; simp [M, Matrix.toEuclideanLin]
  have hker : LinearMap.ker M.toEuclideanLin = ⊥ := by rw [hlin, LinearMap.ker_id]
  have hq : q ∈ LinearMap.range M.toEuclideanLin := by rw [hlin]; exact ⟨q, rfl⟩
  obtain ⟨hfin, wBar, xBar, K_bar, hLip_bar, hwBar0, hxBar, -⟩ :=
    simplex_limiting_mirrorFlow_canonical hd hM hq c
  have hflow_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = simplexNearVertexDualInit (d := d) ε ∧
        IsMirrorFlowWithPrimal (simplexEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    obtain ⟨h1, h2, -, -, h5⟩ := hfin ε hε; exact ⟨h1, h2, h5⟩
  refine ⟨wBar, xBar, K_bar, hLip_bar, hwBar0, hxBar, fun {S} hS ↦ ?_⟩
  obtain ⟨ha, -, -, -, hb4, hstrict⟩ :=
    simplex_limiting_mirrorFlow_of_ker_eq_bot hd hM hker q c hflow_ev hLip_bar hwBar0 hxBar hS
  exact ⟨ha, hb4, hstrict⟩
end NearVertexLimitingFlow
end Papers.arxiv_2606_23198
end
end
