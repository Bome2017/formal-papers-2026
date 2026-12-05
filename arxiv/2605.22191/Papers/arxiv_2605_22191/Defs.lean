module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Shared Definitions for `arXiv:2605.22191v1`

Canonical Euclidean carriers, well-rounded convex decision sets, shrunken decision domains
$\mathcal{X}_\alpha = (1-\alpha)\mathcal{X}$, $L$-Lipschitz and $\beta$-smooth convex losses,
closed-ball clipped optimistic predictions $m_t = \Pi_{L\mathbb{B}}(\widetilde m_t)$, one-point and
two-point interaction spaces and filtrations, static and dynamic regret, path length $P_T$, and
cumulative prediction sensitivity $S_T$ / $\bar{S}_T$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Euclidean Decision Domain and Shrunk Feasibility -/

/-- Well-rounded closed convex decision domain `X ⊆ EuclideanSpace ℝ (Fin d)` containing the
origin, satisfying `closedBall 0 r ⊆ X ⊆ closedBall 0 R` with `0 < r ≤ R` and diameter
`D = Metric.diam X`. -/
structure BcoDomain (d : ℕ) where
  /-- Closed convex feasible domain in `ℝ^d`. -/
  X : Set (EuclideanSpace ℝ (Fin d))
  isClosed : IsClosed X
  convex : Convex ℝ X
  zero_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ X
  /-- Inner radius `r > 0` such that `closedBall 0 r ⊆ X`. -/
  r : ℝ
  /-- Outer radius `R ≥ r` such that `X ⊆ closedBall 0 R`. -/
  R : ℝ
  r_pos : 0 < r
  r_le_R : r ≤ R
  ball_subset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X
  subset_ball : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  /-- Euclidean diameter `Metric.diam X`. -/
  D : ℝ
  D_eq : D = Metric.diam X

namespace BcoDomain

variable {d : ℕ} (dom : BcoDomain d)

lemma nonempty : dom.X.Nonempty := ⟨0, dom.zero_mem⟩

lemma isBounded : Bornology.IsBounded dom.X :=
  Metric.isBounded_closedBall.subset dom.subset_ball

lemma isCompact : IsCompact dom.X :=
  Metric.isCompact_of_isClosed_isBounded dom.isClosed dom.isBounded

lemma D_nonneg : 0 ≤ dom.D := by
  rw [dom.D_eq]
  exact Metric.diam_nonneg

lemma norm_sub_le_D {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dom.X) (hy : y ∈ dom.X) :
    ‖x - y‖ ≤ dom.D := by
  rw [dom.D_eq, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem dom.isBounded hx hy

lemma norm_le_D {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dom.X) : ‖x‖ ≤ dom.D := by
  simpa using dom.norm_sub_le_D hx dom.zero_mem

lemma two_mul_r_le_D [NeZero d] : 2 * dom.r ≤ dom.D := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hp : dom.r • e ∈ dom.X := dom.ball_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg dom.r_pos.le,
      he, mul_one])
  have hm : (-dom.r) • e ∈ dom.X := dom.ball_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
      Real.norm_of_nonneg dom.r_pos.le, he, mul_one])
  have hdist := dom.norm_sub_le_D hp hm
  rw [show dom.r • e - (-dom.r) • e = (2 * dom.r) • e by module, norm_smul,
    Real.norm_of_nonneg (mul_nonneg two_pos.le dom.r_pos.le), he, mul_one] at hdist
  exact hdist

lemma D_pos [NeZero d] : 0 < dom.D :=
  lt_of_lt_of_le (mul_pos two_pos dom.r_pos) dom.two_mul_r_le_D

lemma diam_le_two_mul_R : dom.D ≤ 2 * dom.R := by
  rw [dom.D_eq]
  refine Metric.diam_le_of_forall_dist_le (by linarith [dom.r_pos, dom.r_le_R]) fun x hx y hy ↦ ?_
  have hx' := Metric.mem_closedBall.1 (dom.subset_ball hx)
  have hy' := Metric.mem_closedBall.1 (dom.subset_ball hy)
  rw [dist_zero_right] at hx' hy'
  rw [dist_eq_norm]
  exact (norm_sub_le x y).trans (by linarith)

/-- Shrunk decision set `X_α = (1 - α) • X`. -/
def shrunkSet (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x ↦ (1 - α) • x) '' dom.X

lemma mem_shrunkSet_iff {α : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ dom.shrunkSet α ↔ ∃ x ∈ dom.X, (1 - α) • x = y := Iff.rfl

lemma smul_mem_shrunkSet {α : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dom.X) :
    (1 - α) • x ∈ dom.shrunkSet α :=
  ⟨x, hx, rfl⟩

lemma zero_mem_shrunkSet (α : ℝ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ dom.shrunkSet α :=
  ⟨0, dom.zero_mem, smul_zero _⟩

lemma shrunkSet_nonempty (α : ℝ) : (dom.shrunkSet α).Nonempty :=
  ⟨0, dom.zero_mem_shrunkSet α⟩

lemma shrunkSet_convex (α : ℝ) : Convex ℝ (dom.shrunkSet α) :=
  dom.convex.smul (1 - α)

lemma shrunkSet_isCompact (α : ℝ) : IsCompact (dom.shrunkSet α) :=
  dom.isCompact.image (by fun_prop)

lemma shrunkSet_isClosed (α : ℝ) : IsClosed (dom.shrunkSet α) :=
  (dom.shrunkSet_isCompact α).isClosed

lemma shrunkSet_subset_X {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : dom.shrunkSet α ⊆ dom.X := by
  rintro y ⟨x, hx, rfl⟩
  have hmem := dom.convex.smul_mem_of_zero_mem dom.zero_mem hx ⟨sub_nonneg.2 h1, by linarith⟩
  exact hmem

lemma shrunkSet_mono {α₁ α₂ : ℝ} (h12 : α₁ ≤ α₂) (h2 : α₂ < 1) :
    dom.shrunkSet α₂ ⊆ dom.shrunkSet α₁ := by
  rintro y ⟨x, hx, rfl⟩
  have h1m1 : 0 < 1 - α₁ := sub_pos.2 (h12.trans_lt h2)
  have ht : (1 - α₂) / (1 - α₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 h2.le) h1m1.le, (div_le_one h1m1).2 (by linarith)⟩
  have hx' : ((1 - α₂) / (1 - α₁)) • x ∈ dom.X :=
    dom.convex.smul_mem_of_zero_mem dom.zero_mem hx ht
  refine ⟨((1 - α₂) / (1 - α₁)) • x, hx', ?_⟩
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ h1m1.ne']

lemma add_perturbation_mem_X {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ dom.r)
    {y v : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dom.shrunkSet (δ / dom.r)) (hv : ‖v‖ ≤ 1) :
    y + δ • v ∈ dom.X := by
  rcases hy with ⟨x, hx, rfl⟩
  set α : ℝ := δ / dom.r
  have hα0 : 0 ≤ α := div_nonneg hδ0 dom.r_pos.le
  have hα1 : α ≤ 1 := (div_le_one dom.r_pos).2 hδr
  rcases hα0.eq_or_lt with h0 | hpos
  · have hδzero : δ = 0 := by
      have : α * dom.r = 0 := by rw [← h0, zero_mul]
      simpa [α, div_mul_cancel₀ _ dom.r_pos.ne'] using this
    simpa [← h0, hδzero] using hx
  · have hmemBall : (dom.r • v) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) dom.r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg dom.r_pos.le]
      exact mul_le_of_le_one_right dom.r_pos.le hv
    have hrv : dom.r • v ∈ dom.X := dom.ball_subset hmemBall
    have hconv := dom.convex hx hrv (sub_nonneg.2 hα1) hpos.le (sub_add_cancel 1 α)
    have hid : (1 - α) • x + α • (dom.r • v) = (1 - α) • x + δ • v := by
      rw [smul_smul, show α * dom.r = δ by simp [α, div_mul_cancel₀ _ dom.r_pos.ne']]
    rwa [← hid]

lemma norm_shrunk_sub_le {α : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dom.X) :
    ‖(1 - α) • x - x‖ ≤ |α| * dom.D := by
  rw [show (1 - α) • x - x = (-α) • x by module, norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_left (dom.norm_le_D hx) (abs_nonneg α)

/-- Canonical Euclidean projection onto `dom.shrunkSet α`. -/
def projShrunk (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj (dom.shrunkSet α) x

lemma projShrunk_mem (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dom.projShrunk α x ∈ dom.shrunkSet α :=
  Optimization.metricProj_mem (dom.shrunkSet_nonempty α) (dom.shrunkSet_isClosed α)
    (dom.shrunkSet_convex α) x

lemma inner_sub_projShrunk_le_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dom.shrunkSet α) :
    ⟪x - dom.projShrunk α x, y - dom.projShrunk α x⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero (dom.shrunkSet_nonempty α) (dom.shrunkSet_isClosed α)
    (dom.shrunkSet_convex α) x hy

lemma lipschitzWith_one_projShrunk (α : ℝ) : LipschitzWith 1 (dom.projShrunk α) :=
  Optimization.lipschitzWith_one_metricProj (dom.shrunkSet α)

lemma norm_projShrunk_sub_le (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖dom.projShrunk α x - dom.projShrunk α y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (dom.lipschitzWith_one_projShrunk α).dist_le_mul x y

lemma measurable_projShrunk (α : ℝ) : Measurable (dom.projShrunk α) :=
  (Optimization.continuous_metricProj (dom.shrunkSet α)).measurable

end BcoDomain

/-- Canonical unit closed ball as a well-rounded `BcoDomain d` for `1 ≤ d`, witnessing joint
non-vacuity of the paper's domain assumptions with `r = R = 1` and `D = 2`. -/
def unitBallDomain (d : ℕ) [NeZero d] : BcoDomain d where
  X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  isClosed := Metric.isClosed_closedBall
  convex := convex_closedBall 0 1
  zero_mem := Metric.mem_closedBall_self zero_le_one
  r := 1
  R := 1
  r_pos := zero_lt_one
  r_le_R := le_rfl
  ball_subset := Subset.rfl
  subset_ball := Subset.rfl
  D := 2
  D_eq := by
    have hdiam_le : Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ 2 := by
      simpa using Metric.diam_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) zero_le_one
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hp : e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, he]
    have hm : -e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he]
    have hge : 2 ≤ Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have hdist := Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hp hm
      rw [dist_eq_norm, show e - -e = (2 : ℝ) • e by module, norm_smul, Real.norm_of_nonneg
        two_pos.le, he, mul_one] at hdist
      exact hdist
    exact (le_antisymm hdiam_le hge).symm

/-! ### Convex, `L`-Lipschitz, and `β`-Smooth Loss Functions -/

/-- A differentiable convex loss `f : EuclideanSpace ℝ (Fin d) → ℝ` with gradient `g`, Lipschitz
constant `L` on `X`, and smoothness constant `β` on `X`. -/
structure SmoothConvexLoss {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (L β : ℝ) where
  /-- Scalar loss function on `ℝ^d`. -/
  fn : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Euclidean gradient map of `fn`. -/
  grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  convex : ConvexOn ℝ X fn
  hasFDeriv : ∀ x, HasFDerivAt fn (innerSL ℝ (grad x)) x
  lipschitzOn : LipschitzOnWith L.toNNReal fn X
  grad_norm_le : ∀ x ∈ X, ‖grad x‖ ≤ L
  smoothOn : ∀ x ∈ X, ∀ y ∈ X, ‖grad x - grad y‖ ≤ β * ‖x - y‖

namespace SmoothConvexLoss

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}

lemma sub_le_of_mem (f : SmoothConvexLoss X L β) (hL : 0 ≤ L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    f.fn x - f.fn y ≤ L * ‖x - y‖ := by
  have hdist := f.lipschitzOn.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm] at hdist
  exact (le_abs_self _).trans hdist

lemma abs_sub_le_of_mem (f : SmoothConvexLoss X L β) (hL : 0 ≤ L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    |f.fn x - f.fn y| ≤ L * ‖x - y‖ := by
  have hdist := f.lipschitzOn.dist_le_mul x hx y hy
  rwa [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm] at hdist

lemma sub_le_inner_grad (f : SmoothConvexLoss X L β) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) (hy : y ∈ X) :
    f.fn x - f.fn y ≤ ⟪f.grad x, x - y⟫_ℝ := by
  have hmem : ∀ z ∈ X, ∀ w ∈ X, f.fn z + ⟪f.grad z, w - z⟫_ℝ ≤ f.fn w := by
    intro z hz w hw
    let φ : ℝ → ℝ := fun t ↦ f.fn (z + t • (w - z))
    have hpath : HasDerivAt (fun t : ℝ ↦ z + t • (w - z)) (w - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - z)).const_add z
    have hφ : HasDerivAt φ ⟪f.grad z, w - z⟫_ℝ 0 := by
      have hf0 : HasFDerivAt f.fn (innerSL ℝ (f.grad z)) (z + (0 : ℝ) • (w - z)) := by
        simpa using f.hasFDeriv z
      simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ t - φ 0) / t ≤ f.fn w - f.fn z := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt : z + t • (w - z) = (1 - t) • z + t • w := by module
      have hc := f.convex.2 hz hw (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hc' : φ t - f.fn z ≤ (f.fn w - f.fn z) * t := by
        dsimp [φ]
        rw [hpt]
        linarith [smul_eq_mul (1 - t) (f.fn z), smul_eq_mul t (f.fn w)]
      simpa [φ] using (div_le_iff₀ ht.1).2 hc'
    have hlim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 ⟪f.grad z, w - z⟫_ℝ) := by
      have hderiv := hφ.tendsto_slope_zero_right
      refine hderiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [zero_add, smul_eq_mul, div_eq_inv_mul]
    have hle := le_of_tendsto hlim hslope
    linarith
  have hxy := hmem x hx y hy
  rw [show y - x = -(x - y) by abel, inner_neg_right] at hxy
  linarith

end SmoothConvexLoss

/-! ### Clipped Predictions, Feedback Filtrations, Regret, and Difficulty Measures -/

/-- Closed-ball clipping `m_t = Π_{L B}(m̃_t)` onto `closedBall 0 L`. -/
def clipPred {d : ℕ} (L : ℝ) (mTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.projClosedBall 0 L mTilde

lemma norm_clipPred_le {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (mTilde : EuclideanSpace ℝ (Fin d)) :
    ‖clipPred L mTilde‖ ≤ L := by
  simpa [clipPred] using TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin d))) hL
    mTilde

lemma norm_sub_clipPred_le {d : ℕ} {L : ℝ} {g mTilde : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ ≤ L) :
    ‖g - clipPred L mTilde‖ ≤ ‖g - mTilde‖ := by
  rw [norm_sub_rev g (clipPred L mTilde), norm_sub_rev g mTilde]
  exact TauCeti.norm_projClosedBall_sub_le_norm_sub 0 L mTilde
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hg)

/-- Admissible history-measurable prediction policy: `m_t = clipPred L (mTilde_t)` where `mTilde_t`
is measurable with respect to the filtration `F t` (`H_t` = history after round `t`, so `t = 0` is
the initial σ-field `H_0` before round `1`). -/
structure AdmissiblePredictor (Ω : Type*) {mΩ : MeasurableSpace Ω} (d : ℕ) (L : ℝ)
    (F : Filtration ℕ mΩ) where
  /-- Unclipped predictable vector sequence `m̃_{t+1}` indexed by 0-based round `t`. -/
  raw : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  adapted : ∀ t : ℕ, Measurable[F t] (raw t)

/-- Clipped prediction vector `m_{t+1} = Π_{L B}(raw t)` used at 0-based round `t`. -/
def AdmissiblePredictor.clipped {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} {L : ℝ}
    {F : Filtration ℕ mΩ} (π : AdmissiblePredictor Ω d L F) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  clipPred L (π.raw t ω)

lemma AdmissiblePredictor.norm_clipped_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} {L : ℝ}
    (hL : 0 ≤ L) {F : Filtration ℕ mΩ} (π : AdmissiblePredictor Ω d L F)
    (t : ℕ) (ω : Ω) :
    ‖π.clipped t ω‖ ≤ L :=
  norm_clipPred_le hL (π.raw t ω)

/-- Static regret relative to a comparator `u` over `T` 0-based rounds `0, ..., T-1`. -/
def staticRegret {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t u)

/-- Worst-case static regret over all `u ∈ X`:
`sup_{u ∈ X} ∑_{t=0}^{T-1} (f_t(x_t) - f_t(u))`. For continuous `f_t` on compact `X`, this equals
`∑ f_t(x_t) - min_{u ∈ X} ∑ f_t(u)`. -/
def worstStaticRegret {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  sSup ((fun u ↦ staticRegret f x u T) '' X)

/-- Dynamic regret with respect to a comparator sequence `u : ℕ → EuclideanSpace ℝ (Fin d)` over
rounds `0, ..., T-1`. -/
def dynamicRegret {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t (u t))

/-- Dynamic regret over an arbitrary finite subset of rounds `J : Finset ℕ`. -/
def finsetDynamicRegret {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : ℕ → EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) : ℝ :=
  ∑ t ∈ J, (f t (x t) - f t (u t))

/-- Static regret over an arbitrary finite subset of rounds `J : Finset ℕ`. -/
def finsetStaticRegret {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) : ℝ :=
  ∑ t ∈ J, (f t (x t) - f t u)

/-- Comparator path length `P_T(u) = ∑_{t=0}^{T-2} ‖u_{t+1} - u_t‖` over `T` rounds. -/
def pathLength {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T - 1), ‖u (t + 1) - u t‖

lemma pathLength_zero {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) : pathLength u 0 = 0 := by
  simp [pathLength]

lemma pathLength_one {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) : pathLength u 1 = 0 := by
  simp [pathLength]

lemma pathLength_nonneg {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ pathLength u T :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

lemma pathLength_le_mul_diam {d : ℕ} (dom : BcoDomain d)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (hu : ∀ t, u t ∈ dom.X) (T : ℕ) :
    pathLength u T ≤ ((T - 1 : ℕ) : ℝ) * dom.D := by
  unfold pathLength
  calc ∑ t ∈ Finset.range (T - 1), ‖u (t + 1) - u t‖
      ≤ ∑ _ ∈ Finset.range (T - 1), dom.D :=
        Finset.sum_le_sum fun t _ ↦ dom.norm_sub_le_D (hu (t + 1)) (hu t)
    _ = ((T - 1 : ℕ) : ℝ) * dom.D := by simp [nsmul_eq_mul]

/-- Pathwise cumulative gradient-prediction error `S_T = ∑_{t=0}^{T-1} ‖∇f_t(x_t) - m_t‖^2`. -/
def predErrorSum {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ‖g t (x t) - m t‖ ^ 2

lemma predErrorSum_nonneg {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ predErrorSum g x m T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expected cumulative gradient-prediction error `S_bar_T = E[S_T]`. -/
def expectedPredError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∫ ω, predErrorSum g (fun t ↦ x t ω) (fun t ↦ m t ω) T ∂P

lemma expectedPredError_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ expectedPredError P g x m T :=
  MeasureTheory.integral_nonneg fun ω ↦ predErrorSum_nonneg g (fun t ↦ x t ω) (fun t ↦ m t ω) T

end Papers.arxiv_2605_22191

end
