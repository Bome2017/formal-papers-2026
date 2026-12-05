module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteGram
public import Papers.arxiv_2608_21122.DiscreteSignal

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Model Selection Space, Approximation Error, and Projected Noise Bounds for LABS

This module formalizes the strengthened Schwarz information criterion (sSIC) model-selection
framework and preparatory lemmas of Supplement Section S5 of Fryzlewicz (2026):

## Main declarations

- `obsVec`, `knotSubspace`, `rss`, `approxError`, `sSIC`, `nearestKnotDist`, `sSICKey`,
  `sSICMinimizer`: observation vector, knot subspace $\mathcal{M}(\mathcal{T})$, residual sum
  of squares $\mathrm{RSS}(\mathcal{T})$, approximation error $b(\mathcal{T})$, sSIC criterion,
  nearest-knot distance $\delta_j(\mathcal{T})$, and tie-broken sSIC minimizer.
- `approxError_le`, `approxError_ge_of_no_knot`, `approxError_ge_of_unique_knot`: two-sided
  approximation error bounds (Supplement Lemma S5.1 / `\ref{lem:approx}`).
- `projNoiseConst`, `projNoiseGoodEvent`, `tendsto_prob_projNoiseGoodEvent`,
  `exists_projNoiseGoodEvent_tendsto_one`: uniform Hanson--Wright control of projected
  sub-Gaussian noise over all knot subsets of size at most $n / 2$ (Supplement Lemma S5.2 /
  `\ref{lem:proj}`).
- `sSIC_min_eq_size_min`: reduction of sSIC minimization over a finite candidate family to
  one minimum-RSS candidate per model size (Supplement Lemma S5.3 / `\ref{lem:reduce}`).

## Source correspondence

Formalizes Supplement Sections S5.1 (`\ref{sup:ssicproc}`), S5.3 (`\ref{sup:ssiclem}`,
Lemmas `\ref{lem:approx}` and `\ref{lem:proj}`), and S5.6 (Lemma `\ref{lem:reduce}`) of
Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section ModelSpace

/-- Observation vector $(X_1, \ldots, X_n) \in \mathbb{R}^n$ formed by restricting a sequence
$X : \mathbb{N} \to \mathbb{R}$ to the observation grid $\{1, \ldots, n\}$. -/
def obsVec (n : ℕ) (X : ℕ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ X (i.1 + 1))

/-- Coordinate evaluation of `obsVec n X`. -/
@[simp]
theorem obsVec_apply (n : ℕ) (X : ℕ → ℝ) (i : Fin n) : obsVec n X i = X (i.1 + 1) := rfl

/-- Additivity of `obsVec n`. -/
theorem obsVec_add (n : ℕ) (X Y : ℕ → ℝ) :
    obsVec n (fun t ↦ X t + Y t) = obsVec n X + obsVec n Y := by
  ext i; simp

/-- Subtractivity of `obsVec n`. -/
theorem obsVec_sub (n : ℕ) (X Y : ℕ → ℝ) :
    obsVec n (fun t ↦ X t - Y t) = obsVec n X - obsVec n Y := by
  ext i; simp

/-- Scalar multiplication equivariance of `obsVec n`. -/
theorem obsVec_smul (n : ℕ) (c : ℝ) (X : ℕ → ℝ) :
    obsVec n (fun t ↦ c * X t) = c • obsVec n X := by
  ext i; simp

/-- Squared Euclidean norm of `obsVec n X`. -/
theorem obsVec_norm_sq (n : ℕ) (X : ℕ → ℝ) :
    ‖obsVec n X‖ ^ 2 = ∑ i : Fin n, X (i.1 + 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

/-- The continuous piecewise-linear model subspace
$\mathcal{M}(\mathcal{T}) = \mathrm{span}\{\mathbf{1}, t, (t - u)_+ : u \in \mathcal{T}\}$
in $\mathbb{R}^n$. -/
def knotSubspace (n : ℕ) (T : Finset ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    (({windowConstVec n, windowLinVec n} : Set (EuclideanSpace ℝ (Fin n))) ∪
      localHingeVec n '' (T : Set ℕ))

/-- Definitional unfolding lemma for `knotSubspace`. -/
theorem knotSubspace_def (n : ℕ) (T : Finset ℕ) :
    knotSubspace n T =
      Submodule.span ℝ
        (({windowConstVec n, windowLinVec n} : Set (EuclideanSpace ℝ (Fin n))) ∪
          localHingeVec n '' (T : Set ℕ)) :=
  rfl

/-- Monotonicity of `knotSubspace n` in the knot set $\mathcal{T}$. -/
theorem knotSubspace_mono {n : ℕ} {T₁ T₂ : Finset ℕ} (h : T₁ ⊆ T₂) :
    knotSubspace n T₁ ≤ knotSubspace n T₂ := by
  rw [knotSubspace_def, knotSubspace_def]
  exact Submodule.span_mono
    (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.mpr h)))

/-- The constant vector $\mathbf{1}$ belongs to `knotSubspace n T`. -/
theorem windowConstVec_mem_knotSubspace (n : ℕ) (T : Finset ℕ) :
    windowConstVec n ∈ knotSubspace n T := by
  rw [knotSubspace_def]; exact Submodule.subset_span (Or.inl (by simp))

/-- The linear trend vector $(1, \ldots, n)$ belongs to `knotSubspace n T`. -/
theorem windowLinVec_mem_knotSubspace (n : ℕ) (T : Finset ℕ) :
    windowLinVec n ∈ knotSubspace n T := by
  rw [knotSubspace_def]; exact Submodule.subset_span (Or.inl (by simp))

/-- Every hinge vector with knot $u \in \mathcal{T}$ belongs to `knotSubspace n T`. -/
theorem localHingeVec_mem_knotSubspace {n u : ℕ} {T : Finset ℕ} (hu : u ∈ T) :
    localHingeVec n u ∈ knotSubspace n T := by
  rw [knotSubspace_def]; exact Submodule.subset_span (Or.inr ⟨u, hu, rfl⟩)

/-- Any hinge vector with knot $u \in \mathcal{T} \cup \{0, n\}$ belongs to `knotSubspace n T`. -/
theorem localHingeVec_mem_knotSubspace_of_mem_endpoints {n u : ℕ} {T : Finset ℕ}
    (hu : u ∈ T ∪ {0, n}) : localHingeVec n u ∈ knotSubspace n T := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with huT | hu0 | hun
  · exact localHingeVec_mem_knotSubspace huT
  · rw [hu0]
    have h0 : localHingeVec n 0 = windowLinVec n := by
      ext i
      rw [localHingeVec_apply, windowLinVec_apply, Nat.cast_zero, sub_zero,
        max_eq_left (by positivity)]
    rw [h0]; exact windowLinVec_mem_knotSubspace n T
  · rw [hun]
    have hn : localHingeVec n n = 0 := by
      ext i
      rw [localHingeVec_apply, PiLp.zero_apply, max_eq_right]
      have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2
      linarith
    rw [hn]; exact Submodule.zero_mem _

/-- Dimension upper bound $\dim \mathcal{M}(\mathcal{T}) \le |\mathcal{T}| + 2$. -/
theorem finrank_knotSubspace_le (n : ℕ) (T : Finset ℕ) :
    Module.finrank ℝ (knotSubspace n T) ≤ T.card + 2 := by
  classical
  set G : Finset (EuclideanSpace ℝ (Fin n)) :=
    {windowConstVec n, windowLinVec n} ∪ T.image (localHingeVec n)
  have hG_coe :
      (G : Set (EuclideanSpace ℝ (Fin n))) =
        ({windowConstVec n, windowLinVec n} : Set (EuclideanSpace ℝ (Fin n))) ∪
          localHingeVec n '' (T : Set ℕ) := by
    ext x; simp [G, or_assoc]
  rw [knotSubspace_def, ← hG_coe]
  calc
    Module.finrank ℝ (Submodule.span ℝ (G : Set (EuclideanSpace ℝ (Fin n))))
      ≤ (G : Set (EuclideanSpace ℝ (Fin n))).toFinset.card :=
        finrank_span_le_card (G : Set (EuclideanSpace ℝ (Fin n)))
    _ = G.card := by simp
    _ ≤ ({windowConstVec n, windowLinVec n} : Finset (EuclideanSpace ℝ (Fin n))).card +
          (T.image (localHingeVec n)).card := Finset.card_union_le _ _
    _ ≤ 2 + T.card := by
        gcongr
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · exact Finset.card_image_le
    _ = T.card + 2 := Nat.add_comm 2 T.card

/-- Every continuous piecewise-linear signal whose true knots all lie in $\mathcal{T}$ has its
observation vector in `knotSubspace n T`. -/
theorem obsVec_mem_knotSubspace_of_isContinuousPiecewiseLinear
    {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ}
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {T : Finset ℕ} (hT : ∀ j : Fin N, τ j ∈ T) :
    obsVec n f ∈ knotSubspace n T := by
  have hvec :
      obsVec n f =
        θ₁ 0 • windowConstVec n + θ₂ 0 • windowLinVec n +
          ∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) • localHingeVec n (τ j) := by
    ext i
    rw [obsVec_apply, hf.eq_affine_add_hinges (by omega) i.2]
    simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply, WithLp.ofLp_sum,
      windowConstVec_apply, windowLinVec_apply, localHingeVec_apply, hinge_def, smul_eq_mul,
      mul_one]
  rw [hvec]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (windowConstVec_mem_knotSubspace n T)
  · exact Submodule.smul_mem _ _ (windowLinVec_mem_knotSubspace n T)
  · exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (localHingeVec_mem_knotSubspace (hT j))

/-- The residual sum of squares $\mathrm{RSS}(\mathcal{T}) = \|(I - P_{\mathcal{T}}) X\|^2$
of projecting `obsVec n X` onto `knotSubspace n T`. -/
def rss (n : ℕ) (X : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  ‖obsVec n X - (knotSubspace n T).starProjection (obsVec n X)‖ ^ 2

/-- Definitional unfolding lemma for `rss`. -/
theorem rss_def (n : ℕ) (X : ℕ → ℝ) (T : Finset ℕ) :
    rss n X T = ‖obsVec n X - (knotSubspace n T).starProjection (obsVec n X)‖ ^ 2 := rfl

/-- Non-negativity of `rss n X T`. -/
theorem rss_nonneg (n : ℕ) (X : ℕ → ℝ) (T : Finset ℕ) : 0 ≤ rss n X T := sq_nonneg _

/-- Best-approximation (Pythagorean) property of `rss`: for every $v \in \mathcal{M}(\mathcal{T})$,
$\mathrm{RSS}(\mathcal{T}) \le \|X - v\|^2$. -/
theorem rss_le_norm_sq_sub (n : ℕ) (X : ℕ → ℝ) (T : Finset ℕ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ knotSubspace n T) :
    rss n X T ≤ ‖obsVec n X - v‖ ^ 2 := by
  set x := obsVec n X
  set p := (knotSubspace n T).starProjection x
  have horth : inner ℝ (x - p) (p - v) = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal x (p - v)
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hv)
  rw [rss_def, show x - v = (x - p) + (p - v) by abel, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖p - v‖]

/-- Nested-model Pythagorean decomposition: if $\mathcal{T} \subseteq \mathcal{A}$, then
$\mathrm{RSS}(\mathcal{T}) = \mathrm{RSS}(\mathcal{A}) +
  \|(P_{\mathcal{A}} - P_{\mathcal{T}}) X\|^2$. -/
theorem rss_eq_add_proj_diff (n : ℕ) (X : ℕ → ℝ) {T A : Finset ℕ} (hTA : T ⊆ A) :
    rss n X T =
      rss n X A +
        ‖(knotSubspace n A).starProjection (obsVec n X) -
          (knotSubspace n T).starProjection (obsVec n X)‖ ^ 2 := by
  set x := obsVec n X
  set pA := (knotSubspace n A).starProjection x
  set pT := (knotSubspace n T).starProjection x
  have horth : inner ℝ (x - pA) (pA - pT) = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal x (pA - pT)
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (knotSubspace_mono hTA (Submodule.starProjection_apply_mem _ _)))
  rw [rss_def, rss_def, show x - pT = (x - pA) + (pA - pT) by abel, norm_add_sq_real, horth]
  ring

/-- Antitonicity of `rss` in the knot set: adding knots never increases the residual sum of
squares. -/
theorem rss_anti (n : ℕ) (X : ℕ → ℝ) {T₁ T₂ : Finset ℕ} (h : T₁ ⊆ T₂) :
    rss n X T₂ ≤ rss n X T₁ := by
  rw [rss_eq_add_proj_diff n X h]
  nlinarith [sq_nonneg ‖(knotSubspace n T₂).starProjection (obsVec n X) -
    (knotSubspace n T₁).starProjection (obsVec n X)‖]

/-- Pythagorean decomposition $\mathrm{RSS}(\mathcal{T}) = \|X\|^2 - \|P_{\mathcal{T}} X\|^2$. -/
theorem rss_eq_norm_sq_sub_proj (n : ℕ) (X : ℕ → ℝ) (T : Finset ℕ) :
    rss n X T = ‖obsVec n X‖ ^ 2 - ‖(knotSubspace n T).starProjection (obsVec n X)‖ ^ 2 := by
  set x := obsVec n X
  set p := (knotSubspace n T).starProjection x
  have horth : inner ℝ (x - p) p = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal x p (Submodule.starProjection_apply_mem _ _)
  have hnorm : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by
    conv_lhs => rw [show x = (x - p) + p by abel]
    rw [norm_add_sq_real, horth]; ring
  rw [rss_def]; linarith

/-- The noiseless approximation error $b(\mathcal{T}) = \|(I - P_{\mathcal{T}}) f\|^2$. -/
def approxError (n : ℕ) (f : ℕ → ℝ) (T : Finset ℕ) : ℝ := rss n f T

/-- Definitional unfolding lemma for `approxError`. -/
theorem approxError_def (n : ℕ) (f : ℕ → ℝ) (T : Finset ℕ) :
    approxError n f T = rss n f T := rfl

/-- Non-negativity of `approxError`. -/
theorem approxError_nonneg (n : ℕ) (f : ℕ → ℝ) (T : Finset ℕ) : 0 ≤ approxError n f T :=
  rss_nonneg n f T

/-- Best-approximation upper bound for `approxError`. -/
theorem approxError_le_norm_sq_sub (n : ℕ) (f : ℕ → ℝ) (T : Finset ℕ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ knotSubspace n T) :
    approxError n f T ≤ ‖obsVec n f - v‖ ^ 2 :=
  rss_le_norm_sq_sub n f T hv

/-- Antitonicity of `approxError` in the knot set. -/
theorem approxError_anti (n : ℕ) (f : ℕ → ℝ) {T₁ T₂ : Finset ℕ} (h : T₁ ⊆ T₂) :
    approxError n f T₂ ≤ approxError n f T₁ :=
  rss_anti n f h

/-- The strengthened Schwarz information criterion
$\mathrm{sSIC}(\mathcal{T}) = n \log(\mathrm{RSS}(\mathcal{T}) / n) +
  (2 |\mathcal{T}| + 3) (\log n)^\gamma$. -/
def sSIC (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  (n : ℝ) * Real.log (rss n X T / (n : ℝ)) +
    (2 * (T.card : ℝ) + 3) * (Real.log (n : ℝ)) ^ γ

/-- Definitional unfolding lemma for `sSIC`. -/
theorem sSIC_def (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) (T : Finset ℕ) :
    sSIC n γ X T =
      (n : ℝ) * Real.log (rss n X T / (n : ℝ)) +
        (2 * (T.card : ℝ) + 3) * (Real.log (n : ℝ)) ^ γ :=
  rfl

/-- For fixed cardinality and strictly positive RSS, `sSIC` is monotone in `rss`. -/
theorem sSIC_mono_rss {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) (X : ℕ → ℝ) {T₁ T₂ : Finset ℕ}
    (hcard : T₁.card = T₂.card) (hpos : 0 < rss n X T₁) (hle : rss n X T₁ ≤ rss n X T₂) :
    sSIC n γ X T₁ ≤ sSIC n γ X T₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [sSIC_def, sSIC_def, hcard]
  have hlog : Real.log (rss n X T₁ / (n : ℝ)) ≤ Real.log (rss n X T₂ / (n : ℝ)) :=
    Real.log_le_log (div_pos hpos hn_pos) (div_le_div_of_nonneg_right hle hn_pos.le)
  linarith [mul_le_mul_of_nonneg_left hlog hn_pos.le]

/-- Distance $\delta(\tau; \mathcal{T}) = \min\{|\tau - u| : u \in \mathcal{T} \cup \{0, n\}\}$
from a change-point $\tau$ to the nearest knot or boundary endpoint. -/
def nearestKnotDist (n : ℕ) (T : Finset ℕ) (τ : ℕ) : ℕ :=
  (T ∪ {0, n}).inf' ⟨0, Finset.mem_union_right _ (by simp)⟩ (fun u ↦ Nat.dist τ u)

/-- Definitional unfolding lemma for `nearestKnotDist`. -/
theorem nearestKnotDist_def (n : ℕ) (T : Finset ℕ) (τ : ℕ) :
    nearestKnotDist n T τ =
      (T ∪ {0, n}).inf' ⟨0, Finset.mem_union_right _ (by simp)⟩ (fun u ↦ Nat.dist τ u) :=
  rfl

/-- Upper bound `nearestKnotDist n T τ ≤ Nat.dist τ u` for all $u \in \mathcal{T} \cup \{0, n\}$. -/
theorem nearestKnotDist_le {n : ℕ} {T : Finset ℕ} {τ u : ℕ} (hu : u ∈ T ∪ {0, n}) :
    nearestKnotDist n T τ ≤ Nat.dist τ u :=
  Finset.inf'_le (fun u ↦ Nat.dist τ u) hu

/-- Existence of a point $u \in \mathcal{T} \cup \{0, n\}$ attaining `nearestKnotDist n T τ`. -/
theorem exists_mem_nearestKnotDist (n : ℕ) (T : Finset ℕ) (τ : ℕ) :
    ∃ u ∈ T ∪ {0, n}, Nat.dist τ u = nearestKnotDist n T τ := by
  have hne : (T ∪ {0, n}).Nonempty := ⟨0, by simp⟩
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hne (fun u ↦ Nat.dist τ u)
  exact ⟨u, hu, heq.symm⟩

/-- Lexicographic tie-breaking key
$(\mathrm{sSIC}(\mathcal{T}), |\mathcal{T}|, \mathrm{sort}(\mathcal{T}))$ implementing
Supplement Section S5.1: minimize `sSIC`, then cardinality, then sorted knot list. -/
def sSICKey (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) (T : Finset ℕ) : ℝ ×ₗ (ℕ ×ₗ List ℕ) :=
  toLex (sSIC n γ X T, toLex (T.card, T.sort (· ≤ ·)))

/-- Definitional unfolding lemma for `sSICKey`. -/
theorem sSICKey_def (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) (T : Finset ℕ) :
    sSICKey n γ X T = toLex (sSIC n γ X T, toLex (T.card, T.sort (· ≤ ·))) := rfl

/-- Injectivity of `sSICKey n γ X`: distinct candidate sets have distinct tie-breaking keys. -/
theorem sSICKey_injective (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) : Function.Injective (sSICKey n γ X) := by
  intro T₁ T₂ h
  simp only [sSICKey_def, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  ext x
  rw [← Finset.mem_sort (r := (· ≤ ·)), h.2.2, Finset.mem_sort]

/-- The unique tie-broken sSIC minimizer $\hat{\mathcal{T}}^{\mathrm{sSIC}}$ over a nonempty
finite collection `C` of candidate knot sets. -/
def sSICMinimizer (n : ℕ) (γ : ℝ) (X : ℕ → ℝ)
    (C : Finset (Finset ℕ)) (hC : C.Nonempty) : Finset ℕ :=
  Classical.choose (Finset.exists_min_image C (sSICKey n γ X) hC)

/-- The sSIC minimizer belongs to the candidate collection `C`. -/
theorem sSICMinimizer_mem (n : ℕ) (γ : ℝ) (X : ℕ → ℝ)
    {C : Finset (Finset ℕ)} (hC : C.Nonempty) :
    sSICMinimizer n γ X C hC ∈ C :=
  (Classical.choose_spec (Finset.exists_min_image C (sSICKey n γ X) hC)).1

/-- The sSIC minimizer minimizes the full tie-breaking key over `C`. -/
theorem sSICMinimizer_key_le (n : ℕ) (γ : ℝ) (X : ℕ → ℝ)
    {C : Finset (Finset ℕ)} (hC : C.Nonempty) {T : Finset ℕ} (hT : T ∈ C) :
    sSICKey n γ X (sSICMinimizer n γ X C hC) ≤ sSICKey n γ X T :=
  (Classical.choose_spec (Finset.exists_min_image C (sSICKey n γ X) hC)).2 T hT

/-- The sSIC minimizer achieves the minimum `sSIC` value over `C`. -/
theorem sSICMinimizer_le (n : ℕ) (γ : ℝ) (X : ℕ → ℝ)
    {C : Finset (Finset ℕ)} (hC : C.Nonempty) {T : Finset ℕ} (hT : T ∈ C) :
    sSIC n γ X (sSICMinimizer n γ X C hC) ≤ sSIC n γ X T := by
  have hkey := sSICMinimizer_key_le n γ X hC hT
  rw [sSICKey_def, sSICKey_def, Prod.Lex.toLex_le_toLex] at hkey
  rcases hkey with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Tie-breaking by cardinality: any candidate in `C` with the same `sSIC` value as
`sSICMinimizer` has at least as many knots. -/
theorem sSICMinimizer_card_le_of_eq (n : ℕ) (γ : ℝ) (X : ℕ → ℝ)
    {C : Finset (Finset ℕ)} (hC : C.Nonempty) {T : Finset ℕ} (hT : T ∈ C)
    (heq : sSIC n γ X T = sSIC n γ X (sSICMinimizer n γ X C hC)) :
    (sSICMinimizer n γ X C hC).card ≤ T.card := by
  have hkey := sSICMinimizer_key_le n γ X hC hT
  rw [sSICKey_def, sSICKey_def, Prod.Lex.toLex_le_toLex] at hkey
  rcases hkey with hlt | ⟨_, hlex2⟩
  · linarith
  · rw [Prod.Lex.toLex_le_toLex] at hlex2
    rcases hlex2 with hclt | ⟨hceq, _⟩
    · exact le_of_lt hclt
    · exact le_of_eq hceq

/-- Tie-breaking by lexicographic order: any candidate in `C` matching `sSICMinimizer` in both
`sSIC` and cardinality has lexicographically larger or equal sorted knot list. -/
theorem sSICMinimizer_sort_le_of_eq (n : ℕ) (γ : ℝ) (X : ℕ → ℝ)
    {C : Finset (Finset ℕ)} (hC : C.Nonempty) {T : Finset ℕ} (hT : T ∈ C)
    (heq : sSIC n γ X T = sSIC n γ X (sSICMinimizer n γ X C hC))
    (hcard : T.card = (sSICMinimizer n γ X C hC).card) :
    (sSICMinimizer n γ X C hC).sort (· ≤ ·) ≤ T.sort (· ≤ ·) := by
  have hkey := sSICMinimizer_key_le n γ X hC hT
  rw [sSICKey_def, sSICKey_def, Prod.Lex.toLex_le_toLex] at hkey
  rcases hkey with hlt | ⟨_, hlex2⟩
  · linarith
  · rw [Prod.Lex.toLex_le_toLex] at hlex2
    rcases hlex2 with hclt | ⟨_, hsort⟩
    · omega
    · exact hsort

end ModelSpace

section ApproxErrorBounds

private lemma cast_natDist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab, abs_of_nonpos]
    · ring
    · have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba, abs_of_nonneg]
    have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    linarith

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_le]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy, sub_self]
    exact ⟨by linarith [abs_nonneg (x - y)], abs_nonneg _⟩
  · rw [max_eq_right hx, max_eq_left hy]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · rw [max_eq_left hx, max_eq_right hy]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [max_eq_left hx, max_eq_left hy]
    exact ⟨neg_abs_le (x - y), le_abs_self (x - y)⟩

private lemma abs_hinge_sub_hinge_le (a b t : ℕ) :
    |hinge a t - hinge b t| ≤ (Nat.dist a b : ℝ) := by
  rw [hinge_def, hinge_def, cast_natDist]
  exact (abs_max_zero_sub_le ((t : ℝ) - (a : ℝ)) ((t : ℝ) - (b : ℝ))).trans_eq (by
    rw [show ((t : ℝ) - (a : ℝ)) - ((t : ℝ) - (b : ℝ)) = -((a : ℝ) - (b : ℝ)) by ring, abs_neg])

private lemma sq_sum_fin_le {N : ℕ} (a : Fin N → ℝ) :
    (∑ j : Fin N, a j) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, a j ^ 2 := by
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 a
  have hin : inner ℝ u w = ∑ j : Fin N, a j := by
    simp [u, w, PiLp.inner_apply]
  have hnu : ‖u‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [u]
  have hnw : ‖w‖ ^ 2 = ∑ j : Fin N, a j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u w) 2
  rw [sq_abs, hin, mul_pow, hnu, hnw] at hcs
  exact hcs

/-- **Supplement Lemma S5.1(a)** (`\ref{lem:approx}`): upper bound on the approximation error
$b(\mathcal{T}) \le N \bar d^2 n^{-1} \sum_{j=1}^N \delta_j(\mathcal{T})^2$. -/
theorem approxError_le {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ}
    {dBar : ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ j : Fin N, |θ₂ j.succ - θ₂ j.castSucc| ≤ dBar / (n : ℝ))
    (hdBar : 0 ≤ dBar) (hn : 1 ≤ n) (T : Finset ℕ) :
    approxError n f T ≤
      (N : ℝ) * dBar ^ 2 / (n : ℝ) * ∑ j : Fin N, (nearestKnotDist n T (τ j) : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  choose u hu_mem hu_dist using fun j : Fin N ↦ exists_mem_nearestKnotDist n T (τ j)
  set g : EuclideanSpace ℝ (Fin n) :=
    θ₁ 0 • windowConstVec n + θ₂ 0 • windowLinVec n +
      ∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) • localHingeVec n (u j)
  have hg_mem : g ∈ knotSubspace n T :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (windowConstVec_mem_knotSubspace n T))
      (Submodule.smul_mem _ _ (windowLinVec_mem_knotSubspace n T)))
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (localHingeVec_mem_knotSubspace_of_mem_endpoints (hu_mem j)))
  set B : ℝ := (dBar / (n : ℝ)) * ∑ j : Fin N, (nearestKnotDist n T (τ j) : ℝ)
  have hcoord : ∀ i : Fin n, |(obsVec n f - g) i| ≤ B := by
    intro i
    have hdiff : (obsVec n f - g) i =
        ∑ j : Fin N,
          (θ₂ j.succ - θ₂ j.castSucc) * (hinge (τ j) (i.1 + 1) - hinge (u j) (i.1 + 1)) := by
      simp only [PiLp.sub_apply, obsVec_apply, g, PiLp.add_apply, PiLp.smul_apply,
        Finset.sum_apply, WithLp.ofLp_sum, windowConstVec_apply, windowLinVec_apply,
        localHingeVec_apply, smul_eq_mul, mul_one]
      rw [hf.eq_affine_add_hinges (by omega) i.2]
      have hterm : ∀ j : Fin N,
          (θ₂ j.succ - θ₂ j.castSucc) * (hinge (τ j) (i.1 + 1) - hinge (u j) (i.1 + 1)) =
            (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) (i.1 + 1) -
              (θ₂ j.succ - θ₂ j.castSucc) * max (((i.1 + 1 : ℕ) : ℝ) - (u j : ℝ)) 0 :=
        fun j ↦ by rw [hinge_def (u j) (i.1 + 1)]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    calc
      |∑ j : Fin N,
          (θ₂ j.succ - θ₂ j.castSucc) * (hinge (τ j) (i.1 + 1) - hinge (u j) (i.1 + 1))|
        ≤ ∑ j : Fin N,
            |(θ₂ j.succ - θ₂ j.castSucc) * (hinge (τ j) (i.1 + 1) - hinge (u j) (i.1 + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, (dBar / (n : ℝ)) * (nearestKnotDist n T (τ j) : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, ← hu_dist j]
          exact mul_le_mul (hd j) (abs_hinge_sub_hinge_le (τ j) (u j) (i.1 + 1))
            (abs_nonneg _) (div_nonneg hdBar hn_pos.le)
      _ = B := by rw [← Finset.mul_sum]
  have hnorm_le : ‖obsVec n f - g‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin n, (obsVec n f - g) i ^ 2
        ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg ((obsVec n f - g) i), hcoord i]) (hcoord i)
      _ = (n : ℝ) * B ^ 2 := by simp
  calc
    approxError n f T ≤ ‖obsVec n f - g‖ ^ 2 := approxError_le_norm_sq_sub n f T hg_mem
    _ ≤ (n : ℝ) * B ^ 2 := hnorm_le
    _ = (dBar ^ 2 / (n : ℝ)) * (∑ j : Fin N, (nearestKnotDist n T (τ j) : ℝ)) ^ 2 := by
        dsimp [B]; field_simp [hn_pos.ne']
    _ ≤ (dBar ^ 2 / (n : ℝ)) * ((N : ℝ) * ∑ j : Fin N, (nearestKnotDist n T (τ j) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_sum_fin_le fun j ↦ (nearestKnotDist n T (τ j) : ℝ))
          (by positivity)
    _ = (N : ℝ) * dBar ^ 2 / (n : ℝ) * ∑ j : Fin N, (nearestKnotDist n T (τ j) : ℝ) ^ 2 := by
        ring

private def restrictWindow (n s e : ℕ) (he : e ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (e - s)) where
  toFun v := WithLp.toLp 2 (fun i : Fin (e - s) ↦ v ⟨s + i.1, by omega⟩)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma restrictWindow_apply (n s e : ℕ) (he : e ≤ n) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin (e - s)) : restrictWindow n s e he v i = v ⟨s + i.1, by omega⟩ := rfl

private lemma norm_sq_restrictWindow_le (n s e : ℕ) (he : e ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖restrictWindow n s e he v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let emb : Fin (e - s) ↪ Fin n :=
    ⟨fun i ↦ ⟨s + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  rw [show (∑ i : Fin (e - s), (restrictWindow n s e he v i) ^ 2) =
      ∑ k ∈ Finset.univ.map emb, (v k) ^ 2 by rw [Finset.sum_map]; rfl]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma windowConstVec_mem_affine (m : ℕ) : windowConstVec m ∈ windowAffineSubspace m :=
  Submodule.subset_span (by simp)

private lemma windowLinVec_mem_affine (m : ℕ) : windowLinVec m ∈ windowAffineSubspace m :=
  Submodule.subset_span (by simp)

private lemma restrictWindow_windowConstVec (n s e : ℕ) (he : e ≤ n) :
    restrictWindow n s e he (windowConstVec n) ∈ windowAffineSubspace (e - s) := by
  have heq : restrictWindow n s e he (windowConstVec n) = windowConstVec (e - s) := by
    ext i; simp [restrictWindow_apply]
  rw [heq]; exact windowConstVec_mem_affine (e - s)

private lemma restrictWindow_windowLinVec (n s e : ℕ) (he : e ≤ n) :
    restrictWindow n s e he (windowLinVec n) ∈ windowAffineSubspace (e - s) := by
  have heq :
      restrictWindow n s e he (windowLinVec n) =
        (s : ℝ) • windowConstVec (e - s) + windowLinVec (e - s) := by
    ext i
    simp only [restrictWindow_apply, windowLinVec_apply, PiLp.add_apply, PiLp.smul_apply,
      windowConstVec_apply, smul_eq_mul, mul_one]
    push_cast; ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (windowConstVec_mem_affine _))
    (windowLinVec_mem_affine _)

private lemma restrictWindow_localHingeVec_of_notMem {n s e u : ℕ} (he : e ≤ n)
    (hu : u ∉ plCandidateSet s e) :
    restrictWindow n s e he (localHingeVec n u) ∈ windowAffineSubspace (e - s) := by
  rw [mem_plCandidateSet] at hu
  rcases le_or_gt u (s + 1) with hle | hgt
  · have heq :
        restrictWindow n s e he (localHingeVec n u) =
          ((s : ℝ) - (u : ℝ)) • windowConstVec (e - s) + windowLinVec (e - s) := by
      ext i
      simp only [restrictWindow_apply, localHingeVec_apply, PiLp.add_apply, PiLp.smul_apply,
        windowConstVec_apply, windowLinVec_apply, smul_eq_mul, mul_one]
      have hge : (u : ℝ) ≤ ((s + i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : u ≤ s + i.1 + 1)
      rw [max_eq_left (by linarith)]; push_cast; ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (windowConstVec_mem_affine _))
      (windowLinVec_mem_affine _)
  · have heq : restrictWindow n s e he (localHingeVec n u) = 0 := by
      ext i
      simp only [restrictWindow_apply, localHingeVec_apply, PiLp.zero_apply]
      have hle' : ((s + i.1 + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast (by omega : s + i.1 + 1 ≤ u)
      rw [max_eq_right (by linarith)]
    rw [heq]; exact Submodule.zero_mem _

private lemma restrictWindow_localHingeVec_of_mem {n s e u : ℕ} (he : e ≤ n)
    (hu : u ∈ plCandidateSet s e) :
    restrictWindow n s e he (localHingeVec n u) = localHingeVec (e - s) (u - s) := by
  rw [mem_plCandidateSet] at hu
  ext i
  simp only [restrictWindow_apply, localHingeVec_apply]
  congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma restrictWindow_obsVec_single_kink {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {s e : ℕ} (he : e ≤ n) {j : Fin N} (hlive : liveKinks τ s e = {j}) :
    ∃ w ∈ windowAffineSubspace (e - s),
      restrictWindow n s e he (obsVec n f) =
        w + (θ₂ j.succ - θ₂ j.castSucc) • localHingeVec (e - s) (τ j - s) := by
  have hj_mem : τ j ∈ plCandidateSet s e :=
    mem_liveKinks.mp (by rw [hlive]; exact Finset.mem_singleton_self j)
  rw [mem_plCandidateSet] at hj_mem
  obtain ⟨a, c, hrep⟩ := signal_window_rep (s := s) hf he
  refine ⟨(a + c * (s : ℝ)) • windowConstVec (e - s) + c • windowLinVec (e - s),
    Submodule.add_mem _ (Submodule.smul_mem _ _ (windowConstVec_mem_affine _))
      (Submodule.smul_mem _ _ (windowLinVec_mem_affine _)), ?_⟩
  ext i
  have ht : s + i.1 + 1 ∈ windowSet s e := by rw [mem_windowSet]; omega
  simp only [restrictWindow_apply, obsVec_apply, PiLp.add_apply, PiLp.smul_apply,
    windowConstVec_apply, windowLinVec_apply, localHingeVec_apply, smul_eq_mul, mul_one]
  rw [hrep (s + i.1 + 1) ht, hlive, Finset.sum_singleton, hinge_def]
  have hcast : ((s + i.1 + 1 : ℕ) : ℝ) - (τ j : ℝ) =
      ((i.1 + 1 : ℕ) : ℝ) - ((τ j - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]; push_cast; ring

private lemma liveKinks_eq_singleton_of_isolated {N : ℕ} {τ : Fin N → ℕ} {s e : ℕ} {j : Fin N}
    (hτj : τ j ∈ plCandidateSet s e) (hiso : ∀ i : Fin N, i ≠ j → τ i ≤ s ∨ e < τ i) :
    liveKinks τ s e = {j} := by
  ext i
  rw [mem_liveKinks, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hτj⟩
  by_contra hne
  rw [mem_plCandidateSet] at hi
  rcases hiso i hne with h1 | h2 <;> omega

private lemma norm_sq_projHingeVec_center_ge {L τ₀ : ℕ} (hL2 : 2 ≤ L) (hL_le : L ≤ τ₀) :
    signalStrengthLowerConst ^ 2 * (L : ℝ) ^ 3 ≤
      ‖projHingeVec ((τ₀ + L) - (τ₀ - L)) (τ₀ - (τ₀ - L))‖ ^ 2 := by
  have h2s := (norm_projHingeVec_two_sided (m := (τ₀ + L) - (τ₀ - L))
    (k := τ₀ - (τ₀ - L)) (by omega) (by omega)).1
  have hmin : min (τ₀ - (τ₀ - L)) (((τ₀ + L) - (τ₀ - L)) - (τ₀ - (τ₀ - L)) + 1) = L := by omega
  rw [hmin] at h2s
  have hsq := pow_le_pow_left₀
    (mul_nonneg signalStrengthLowerConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h2s 2
  have hpow : ((L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (L : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((L : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg L)]
    norm_num
  rwa [mul_pow, hpow] at hsq

private lemma half_le_floor_of_two_le {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have h2 : (2 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast Nat.le_floor hx
  linarith

private lemma approxError_ge_of_no_live_knot {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {dUnder ϱ : ℝ}
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ i : Fin N, dUnder / (n : ℝ) ≤ |θ₂ i.succ - θ₂ i.castSucc|)
    (hdU : 0 ≤ dUnder) (hn : 1 ≤ n) (T : Finset ℕ) (j : Fin N)
    (hϱ : 0 < ϱ) (hϱn : 2 ≤ ϱ * (n : ℝ))
    (hL_le : Nat.floor (ϱ * (n : ℝ)) ≤ τ j)
    (hτL_le : τ j + Nat.floor (ϱ * (n : ℝ)) ≤ n)
    (hiso : ∀ i : Fin N, i ≠ j →
      τ i ≤ τ j - Nat.floor (ϱ * (n : ℝ)) ∨ τ j + Nat.floor (ϱ * (n : ℝ)) < τ i)
    (hT_none : ∀ u ∈ T, u ∉ plCandidateSet (τ j - Nat.floor (ϱ * (n : ℝ)))
      (τ j + Nat.floor (ϱ * (n : ℝ)))) :
    (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * ϱ ^ 3 * (n : ℝ) ≤
      approxError n f T := by
  set L : ℕ := Nat.floor (ϱ * (n : ℝ))
  set s : ℕ := τ j - L
  set e : ℕ := τ j + L
  have hL2 : 2 ≤ L := Nat.le_floor hϱn
  have hτj_cand : τ j ∈ plCandidateSet s e := by rw [mem_plCandidateSet]; omega
  obtain ⟨w_f, hw_f, hrf⟩ := restrictWindow_obsVec_single_kink hf hτL_le
    (liveKinks_eq_singleton_of_isolated hτj_cand hiso)
  set v := (knotSubspace n T).starProjection (obsVec n f)
  have hrv_mem : restrictWindow n s e hτL_le v ∈ windowAffineSubspace (e - s) := by
    have hmap : Submodule.map (restrictWindow n s e hτL_le) (knotSubspace n T) ≤
        windowAffineSubspace (e - s) := by
      rw [knotSubspace_def, Submodule.map_span_le]
      intro x hx
      rcases hx with hx_aff | ⟨u, huT, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_aff
        rcases hx_aff with rfl | rfl
        · exact restrictWindow_windowConstVec n s e hτL_le
        · exact restrictWindow_windowLinVec n s e hτL_le
      · exact restrictWindow_localHingeVec_of_notMem hτL_le (hT_none u huT)
    exact hmap ⟨v, Submodule.starProjection_apply_mem _ _, rfl⟩
  set Pperp := (windowAffineSubspace (e - s))ᗮ.starProjection
  have hkill : Pperp (w_f - restrictWindow n s e hτL_le v) = 0 := by
    dsimp [Pperp]
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.sub_mem _ hw_f hrv_mem), sub_self]
  have hproj_eq :
      Pperp (restrictWindow n s e hτL_le (obsVec n f - v)) =
        (θ₂ j.succ - θ₂ j.castSucc) • projHingeVec (e - s) (τ j - s) := by
    rw [map_sub, hrf, show w_f + (θ₂ j.succ - θ₂ j.castSucc) • localHingeVec (e - s) (τ j - s) -
        restrictWindow n s e hτL_le v = (w_f - restrictWindow n s e hτL_le v) +
        (θ₂ j.succ - θ₂ j.castSucc) • localHingeVec (e - s) (τ j - s) by abel,
      map_add, hkill, zero_add, map_smul, projHingeVec_def]
  have hnorm_bound :
      |θ₂ j.succ - θ₂ j.castSucc| ^ 2 * ‖projHingeVec (e - s) (τ j - s)‖ ^ 2 ≤
        approxError n f T := by
    have h1 := Submodule.norm_starProjection_apply_le (windowAffineSubspace (e - s))ᗮ
      (restrictWindow n s e hτL_le (obsVec n f - v))
    change ‖Pperp _‖ ≤ _ at h1
    rw [hproj_eq, norm_smul, Real.norm_eq_abs] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at h2
    exact h2.trans (norm_sq_restrictWindow_le n s e hτL_le (obsVec n f - v))
  have hL3 : (1 / 8 : ℝ) * (ϱ * (n : ℝ)) ^ 3 ≤ (L : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) (half_le_floor_of_two_le hϱn) 3
    linarith [show (ϱ * (n : ℝ) / 2) ^ 3 = (1 / 8 : ℝ) * (ϱ * (n : ℝ)) ^ 3 by ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΔ2 : (dUnder / (n : ℝ)) ^ 2 ≤ |θ₂ j.succ - θ₂ j.castSucc| ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hdU hn_pos.le) (hd j) 2
  calc
    (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * ϱ ^ 3 * (n : ℝ)
      = (dUnder / (n : ℝ)) ^ 2 *
          (signalStrengthLowerConst ^ 2 * ((1 / 8 : ℝ) * (ϱ * (n : ℝ)) ^ 3)) := by
          field_simp [hn_pos.ne']
    _ ≤ |θ₂ j.succ - θ₂ j.castSucc| ^ 2 * ‖projHingeVec (e - s) (τ j - s)‖ ^ 2 :=
        mul_le_mul hΔ2
          ((mul_le_mul_of_nonneg_left hL3 (sq_nonneg _)).trans
            (norm_sq_projHingeVec_center_ge hL2 hL_le))
          (by positivity) (sq_nonneg _)
    _ ≤ approxError n f T := hnorm_bound

/-- **Supplement Lemma S5.1(c)** (`\ref{lem:approx}`): if the isolated interval
$I_j = (\tau_j - \lfloor \varrho n \rfloor, \tau_j + \lfloor \varrho n \rfloor]$ contains no
point of $\mathcal{T} \cup \{0, n\}$, then
$b(\mathcal{T}) \ge \tfrac{1}{8} c_\ell^2 \underline{d}^2 \varrho^3 n$. -/
theorem approxError_ge_of_no_knot {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {dUnder ϱ : ℝ}
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ i : Fin N, dUnder / (n : ℝ) ≤ |θ₂ i.succ - θ₂ i.castSucc|)
    (hdU : 0 ≤ dUnder) (hn : 1 ≤ n) (T : Finset ℕ) (j : Fin N)
    (hϱ : 0 < ϱ) (hϱn : 2 ≤ ϱ * (n : ℝ))
    (hL_le : Nat.floor (ϱ * (n : ℝ)) ≤ τ j)
    (hτL_le : τ j + Nat.floor (ϱ * (n : ℝ)) ≤ n)
    (hiso : ∀ i : Fin N, i ≠ j →
      τ i ≤ τ j - Nat.floor (ϱ * (n : ℝ)) ∨ τ j + Nat.floor (ϱ * (n : ℝ)) < τ i)
    (hno : ∀ u ∈ T ∪ {0, n},
      u ≤ τ j - Nat.floor (ϱ * (n : ℝ)) ∨ τ j + Nat.floor (ϱ * (n : ℝ)) < u) :
    (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * ϱ ^ 3 * (n : ℝ) ≤
      approxError n f T := by
  refine approxError_ge_of_no_live_knot hf hd hdU hn T j hϱ hϱn hL_le hτL_le hiso ?_
  intro u huT hcand
  rw [mem_plCandidateSet] at hcand
  rcases hno u (Finset.mem_union_left _ huT) with h1 | h2 <;> omega

private lemma sum_contrastVec_mul_eq_inner_div {s e θ b : ℕ}
    (hθ : θ ∈ plCandidateSet s e) (hb : b ∈ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, contrastVec s e θ t * contrastVec s e b t =
      inner ℝ (projHingeVec (e - s) (θ - s)) (projHingeVec (e - s) (b - s)) /
        (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) := by
  rw [sum_windowSet_eq_sum_fin]
  have hterm : ∀ i : Fin (e - s),
      contrastVec s e θ (s + i.1 + 1) * contrastVec s e b (s + i.1 + 1) =
        (projHingeVec (e - s) (θ - s) i * projHingeVec (e - s) (b - s) i) /
          (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) := fun i ↦ by
    rw [contrastVec_eq_neg_unitProjHingeVec hθ i, contrastVec_eq_neg_unitProjHingeVec hb i]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  congr 1; simp [PiLp.inner_apply, mul_comm]

private lemma norm_projHingeVec_pos_of_mem {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    0 < ‖projHingeVec (e - s) (b - s)‖ := by
  rw [mem_plCandidateSet] at hb
  have hlow := (norm_projHingeVec_two_sided (m := e - s) (k := b - s) (by omega) (by omega)).1
  have hmin : (2 : ℝ) ≤ ((min (b - s) ((e - s) - (b - s) + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ min (b - s) ((e - s) - (b - s) + 1))
  have hpow : (0 : ℝ) < ((min (b - s) ((e - s) - (b - s) + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  linarith [mul_pos signalStrengthLowerConst_pos hpow]

/-- **Supplement Lemma S5.1(b)** (`\ref{lem:approx}`): if the isolated interval
$I_j = (\tau_j - \lfloor \varrho n \rfloor, \tau_j + \lfloor \varrho n \rfloor]$ contains at
most one point `uHat` of $\mathcal{T} \cup \{0, n\}$ and $\delta_j(\mathcal{T}) \le \varrho n / 2$,
then $b(\mathcal{T}) \ge \tfrac{1}{8} c_\ell^2 c_0 \underline{d}^2 \varrho
  \delta_j(\mathcal{T})^2 / n$. -/
theorem approxError_ge_of_unique_knot {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {dUnder ϱ : ℝ}
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ i : Fin N, dUnder / (n : ℝ) ≤ |θ₂ i.succ - θ₂ i.castSucc|)
    (hdU : 0 ≤ dUnder) (hn : 1 ≤ n) (T : Finset ℕ) (j : Fin N)
    (hϱ : 0 < ϱ) (hϱn : 2 ≤ ϱ * (n : ℝ))
    (hL_le : Nat.floor (ϱ * (n : ℝ)) ≤ τ j)
    (hτL_le : τ j + Nat.floor (ϱ * (n : ℝ)) ≤ n)
    (hiso : ∀ i : Fin N, i ≠ j →
      τ i ≤ τ j - Nat.floor (ϱ * (n : ℝ)) ∨ τ j + Nat.floor (ϱ * (n : ℝ)) < τ i)
    (uHat : ℕ)
    (huHat : ∀ u ∈ T ∪ {0, n},
      τ j - Nat.floor (ϱ * (n : ℝ)) < u → u ≤ τ j + Nat.floor (ϱ * (n : ℝ)) → u = uHat)
    (hδ : (nearestKnotDist n T (τ j) : ℝ) ≤ ϱ * (n : ℝ) / 2) :
    (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * sepLowerConst * dUnder ^ 2 * ϱ *
        (nearestKnotDist n T (τ j) : ℝ) ^ 2 / (n : ℝ) ≤
      approxError n f T := by
  set L : ℕ := Nat.floor (ϱ * (n : ℝ))
  set s : ℕ := τ j - L
  set e : ℕ := τ j + L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL2 : 2 ≤ L := Nat.le_floor hϱn
  by_cases hcase : uHat ∈ T ∪ {0, n} ∧ uHat ∈ plCandidateSet s e
  · rcases hcase with ⟨huHat_mem, huHat_cand⟩
    have hτj_cand : τ j ∈ plCandidateSet s e := by rw [mem_plCandidateSet]; omega
    obtain ⟨w_f, hw_f, hrf⟩ := restrictWindow_obsVec_single_kink hf hτL_le
      (liveKinks_eq_singleton_of_isolated hτj_cand hiso)
    set v := (knotSubspace n T).starProjection (obsVec n f)
    have hrv_mem :
        restrictWindow n s e hτL_le v ∈
          windowAffineSubspace (e - s) ⊔ Submodule.span ℝ {localHingeVec (e - s) (uHat - s)} := by
      have hmap :
          Submodule.map (restrictWindow n s e hτL_le) (knotSubspace n T) ≤
            windowAffineSubspace (e - s) ⊔
              Submodule.span ℝ {localHingeVec (e - s) (uHat - s)} := by
        rw [knotSubspace_def, Submodule.map_span_le]
        intro x hx
        rcases hx with hx_aff | ⟨u, huT, rfl⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_aff
          rcases hx_aff with rfl | rfl
          · exact Submodule.mem_sup_left (restrictWindow_windowConstVec n s e hτL_le)
          · exact Submodule.mem_sup_left (restrictWindow_windowLinVec n s e hτL_le)
        · by_cases hu_cand : u ∈ plCandidateSet s e
          · have hu_cand' := hu_cand
            rw [mem_plCandidateSet] at hu_cand'
            have hu_eq : u = uHat :=
              huHat u (Finset.mem_union_left _ huT) (by omega) (by omega)
            rw [hu_eq, restrictWindow_localHingeVec_of_mem hτL_le huHat_cand]
            exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          · exact Submodule.mem_sup_left (restrictWindow_localHingeVec_of_notMem hτL_le hu_cand)
      exact hmap ⟨v, Submodule.starProjection_apply_mem _ _, rfl⟩
    rcases Submodule.mem_sup.mp hrv_mem with ⟨w_v, hw_v, z, hz, hrv_eq⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨α, rfl⟩
    set Pperp := (windowAffineSubspace (e - s))ᗮ.starProjection
    set ψ₁ := projHingeVec (e - s) (τ j - s)
    set ψ₂ := projHingeVec (e - s) (uHat - s)
    set Δ := θ₂ j.succ - θ₂ j.castSucc
    have hkill : Pperp (w_f - w_v) = 0 := by
      dsimp [Pperp]
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.sub_mem _ hw_f hw_v), sub_self]
    have hproj_eq : Pperp (restrictWindow n s e hτL_le (obsVec n f - v)) = Δ • ψ₁ - α • ψ₂ := by
      rw [map_sub, hrf, ← hrv_eq,
        show w_f + Δ • localHingeVec (e - s) (τ j - s) -
            (w_v + α • localHingeVec (e - s) (uHat - s)) =
          (w_f - w_v) +
            (Δ • localHingeVec (e - s) (τ j - s) - α • localHingeVec (e - s) (uHat - s)) by abel,
        map_add, hkill, zero_add, map_sub, map_smul, map_smul]
      dsimp only [Pperp, ψ₁, ψ₂]
      rw [projHingeVec_def, projHingeVec_def]
    set ρ : ℝ := ∑ t ∈ windowSet s e, contrastVec s e (τ j) t * contrastVec s e uHat t
    have hρ_eq : ρ = inner ℝ ψ₁ ψ₂ / (‖ψ₁‖ * ‖ψ₂‖) :=
      sum_contrastVec_mul_eq_inner_div hτj_cand huHat_cand
    have hψ₁_pos : 0 < ‖ψ₁‖ := norm_projHingeVec_pos_of_mem hτj_cand
    have hψ₂_pos : 0 < ‖ψ₂‖ := norm_projHingeVec_pos_of_mem huHat_cand
    have hquad_low : Δ ^ 2 * ‖ψ₁‖ ^ 2 * (1 - ρ ^ 2) ≤ ‖Δ • ψ₁ - α • ψ₂‖ ^ 2 := by
      have hid : ‖Δ • ψ₁ - α • ψ₂‖ ^ 2 =
          (α * ‖ψ₂‖ - Δ * inner ℝ ψ₁ ψ₂ / ‖ψ₂‖) ^ 2 + Δ ^ 2 * ‖ψ₁‖ ^ 2 * (1 - ρ ^ 2) := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, hρ_eq]
        simp only [conj_trivial]
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        field_simp [hψ₁_pos.ne', hψ₂_pos.ne']; ring
      rw [hid]; nlinarith [sq_nonneg (α * ‖ψ₂‖ - Δ * inner ℝ ψ₁ ψ₂ / ‖ψ₂‖)]
    have happrox_ge : Δ ^ 2 * ‖ψ₁‖ ^ 2 * (1 - ρ ^ 2) ≤ approxError n f T := by
      have h1 := Submodule.norm_starProjection_apply_le (windowAffineSubspace (e - s))ᗮ
        (restrictWindow n s e hτL_le (obsVec n f - v))
      change ‖Pperp _‖ ≤ _ at h1
      rw [hproj_eq] at h1
      exact (hquad_low.trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)).trans
        (norm_sq_restrictWindow_le n s e hτL_le (obsVec n f - v))
    have hρ_pos : 0 < ρ := inner_contrastVec_pos hτj_cand huHat_cand
    have hρ_le : ρ ≤ 1 := by
      rw [hρ_eq]; exact div_le_one_of_le₀ (real_inner_le_norm ψ₁ ψ₂) (by positivity)
    have hdist_eq : nearestKnotDist n T (τ j) = Nat.dist (τ j) uHat := by
      have huHat_cand' := huHat_cand
      rw [mem_plCandidateSet] at huHat_cand'
      have huHat_le_L : Nat.dist (τ j) uHat ≤ L := by
        rcases le_total (τ j) uHat with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle]; omega
        · rw [Nat.dist_eq_sub_of_le_right hle]; omega
      refine le_antisymm (nearestKnotDist_le huHat_mem) ?_
      rw [nearestKnotDist_def]
      refine Finset.le_inf' _ _ fun u hu ↦ ?_
      by_cases heq : u = uHat
      · rw [heq]
      · have hout : u ≤ s ∨ e < u := by
          by_contra hnot; push Not at hnot; exact heq (huHat u hu hnot.1 hnot.2)
        refine huHat_le_L.trans ?_
        rcases hout with h1 | h2
        · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
        · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    have hsep := (discrete_two_sided_separation hτj_cand huHat_cand).1
    have hedge : edgeDist s e (τ j) = L := by rw [edgeDist_of_mem hτj_cand]; omega
    have hdiff_sq : ((uHat : ℝ) - (τ j : ℝ)) ^ 2 = (nearestKnotDist n T (τ j) : ℝ) ^ 2 := by
      rw [hdist_eq, cast_natDist, sq_abs]; ring
    have hL_half : ϱ * (n : ℝ) / 2 ≤ (L : ℝ) := half_le_floor_of_two_le hϱn
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hrat_le : (nearestKnotDist n T (τ j) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hL_pos)).mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hδ.trans hL_half) 2)
    have hsep' :
        sepLowerConst * ((nearestKnotDist n T (τ j) : ℝ) ^ 2 / (L : ℝ) ^ 2) ≤ 1 - ρ ^ 2 := by
      rw [hedge, hdiff_sq, min_eq_left hrat_le] at hsep
      nlinarith
    have hψ_low : signalStrengthLowerConst ^ 2 * (L : ℝ) ^ 3 ≤ ‖ψ₁‖ ^ 2 :=
      norm_sq_projHingeVec_center_ge hL2 hL_le
    have hΔ2 : (dUnder / (n : ℝ)) ^ 2 ≤ Δ ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg hdU hn_pos.le) (hd j) 2
      rwa [sq_abs] at h1
    have hL_ge : (1 / 8 : ℝ) * ϱ * (n : ℝ) ≤ (L : ℝ) := by nlinarith
    have hsep_pos : 0 ≤ sepLowerConst := sepLowerConst_pos.le
    calc
      (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * sepLowerConst * dUnder ^ 2 * ϱ *
          (nearestKnotDist n T (τ j) : ℝ) ^ 2 / (n : ℝ)
        = (dUnder / (n : ℝ)) ^ 2 *
            (signalStrengthLowerConst ^ 2 * sepLowerConst *
              ((1 / 8 : ℝ) * ϱ * (n : ℝ)) * (nearestKnotDist n T (τ j) : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']
      _ ≤ (dUnder / (n : ℝ)) ^ 2 *
            ((signalStrengthLowerConst ^ 2 * (L : ℝ) ^ 3) *
              (sepLowerConst * ((nearestKnotDist n T (τ j) : ℝ) ^ 2 / (L : ℝ) ^ 2))) := by
            rw [show (signalStrengthLowerConst ^ 2 * (L : ℝ) ^ 3) *
                (sepLowerConst * ((nearestKnotDist n T (τ j) : ℝ) ^ 2 / (L : ℝ) ^ 2)) =
                signalStrengthLowerConst ^ 2 * sepLowerConst * (L : ℝ) *
                  (nearestKnotDist n T (τ j) : ℝ) ^ 2 by field_simp [hL_pos.ne']]
            gcongr
      _ ≤ Δ ^ 2 * (‖ψ₁‖ ^ 2 * (1 - ρ ^ 2)) :=
            mul_le_mul hΔ2 (mul_le_mul hψ_low hsep' (by positivity) (sq_nonneg _))
              (by positivity) (sq_nonneg _)
      _ = Δ ^ 2 * ‖ψ₁‖ ^ 2 * (1 - ρ ^ 2) := by ring
      _ ≤ approxError n f T := happrox_ge
  · have hT_none : ∀ u ∈ T, u ∉ plCandidateSet s e := by
      intro u huT hcand
      have hcand' := hcand; rw [mem_plCandidateSet] at hcand'
      have hu_eq : u = uHat := huHat u (Finset.mem_union_left _ huT) (by omega) (by omega)
      exact hcase ⟨hu_eq ▸ Finset.mem_union_left _ huT, hu_eq ▸ hcand⟩
    have hno := approxError_ge_of_no_live_knot hf hd hdU hn T j hϱ hϱn hL_le hτL_le hiso hT_none
    have hc0_le : sepLowerConst ≤ 1 := by rw [sepLowerConst_def]; norm_num
    have hδ2 : (nearestKnotDist n T (τ j) : ℝ) ^ 2 ≤ (ϱ * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have hcmp :
        (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * sepLowerConst * dUnder ^ 2 * ϱ *
            (nearestKnotDist n T (τ j) : ℝ) ^ 2 / (n : ℝ) ≤
          (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * ϱ ^ 3 * (n : ℝ) := by
      rw [show (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * ϱ ^ 3 * (n : ℝ) =
          (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * 1 * dUnder ^ 2 * ϱ *
            (ϱ * (n : ℝ)) ^ 2 / (n : ℝ) by field_simp [hn_pos.ne']]
      gcongr
    exact hcmp.trans hno

end ApproxErrorBounds

section ProjectedNoiseBounds

open MeasureTheory NNReal
open scoped Matrix Matrix.Norms.L2Operator

/-- Explicit universal constant $C_P = 100$ in the uniform projected-noise bound of
Supplement Lemma S5.2. -/
def projNoiseConst : ℝ := 100

/-- Definitional unfolding lemma for `projNoiseConst`. -/
theorem projNoiseConst_def : projNoiseConst = 100 := rfl

/-- Strict positivity of `projNoiseConst`. -/
@[simp]
theorem projNoiseConst_pos : 0 < projNoiseConst := by rw [projNoiseConst_def]; norm_num

/-- Uniform projected-noise good event $F_n$ of Supplement Lemma S5.2: simultaneously controls
$\|P_{\mathcal{S}} \varepsilon\|^2 \le C_P \sigma^2 (|\mathcal{S}| + 2) \log n$ over all
knot subsets $\mathcal{S} \subseteq \{1, \ldots, n - 1\}$ with $|\mathcal{S}| \le n / 2$,
together with $|\|\varepsilon\|^2 - n \sigma^2| \le \tfrac{1}{2} n \sigma^2$. -/
def projNoiseGoodEvent {Ω : Type*} (C_P : ℝ) (n : ℕ) (σ : ℝ≥0) (ε : ℕ → Ω → ℝ) : Set Ω :=
  {ω | (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
      ‖(knotSubspace n S).starProjection (obsVec n (fun t ↦ ε t ω))‖ ^ 2 ≤
        C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
    |‖obsVec n (fun t ↦ ε t ω)‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤
      (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2}

/-- Definitional unfolding lemma for `projNoiseGoodEvent`. -/
theorem projNoiseGoodEvent_def {Ω : Type*} (C_P : ℝ) (n : ℕ) (σ : ℝ≥0) (ε : ℕ → Ω → ℝ) :
    projNoiseGoodEvent C_P n σ ε =
      {ω | (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
          ‖(knotSubspace n S).starProjection (obsVec n (fun t ↦ ε t ω))‖ ^ 2 ≤
            C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
        |‖obsVec n (fun t ↦ ε t ω)‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤
          (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2} :=
  rfl

private def projMatrix {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (W.starProjection (EuclideanSpace.single i 1))
      (W.starProjection (EuclideanSpace.single j 1))

private lemma sum_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  ext j
  simp [WithLp.ofLp_sum, Pi.single_apply]

private lemma projMatrix_mulVec_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (projMatrix W *ᵥ WithLp.ofLp v) = W.starProjection v := by
  ext i
  simp only [projMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h1 :
      (∑ j : Fin n,
          inner ℝ (W.starProjection (EuclideanSpace.single i 1))
            (W.starProjection (EuclideanSpace.single j 1)) * v j) =
        inner ℝ (W.starProjection (EuclideanSpace.single i 1))
          (W.starProjection (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ))) := by
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  rw [h1, sum_smul_single]
  have hself :
      inner ℝ (W.starProjection (EuclideanSpace.single i 1)) (W.starProjection v) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (W.starProjection v) := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (EuclideanSpace.single i (1 : ℝ))
      (W.starProjection v) (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_right] at horth
    rw [real_inner_comm (W.starProjection v), real_inner_comm (W.starProjection v)]
    linarith
  rw [hself, EuclideanSpace.inner_single_left]; simp

private lemma projMatrix_apply_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) :
    projMatrix W i j = W.starProjection (EuclideanSpace.single j 1) i := by
  have h := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
    (projMatrix_mulVec_eq W (EuclideanSpace.single j 1))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

private lemma quadForm_projMatrix_eq {Ω : Type*} {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.quadForm (projMatrix W) (fun i ω' ↦ ε (i.1 + 1) ω') ω =
      ‖W.starProjection (obsVec n (fun t ↦ ε t ω))‖ ^ 2 := by
  rw [ProbabilityTheory.quadForm_def, ← real_inner_self_eq_norm_sq]
  have hv : obsVec n (fun t ↦ ε t ω) =
      ∑ i : Fin n, ε (i.1 + 1) ω • EuclideanSpace.single i (1 : ℝ) := by
    simpa [obsVec_apply] using (sum_smul_single (obsVec n (fun t ↦ ε t ω))).symm
  conv_rhs => rw [hv, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
  simp only [projMatrix, Matrix.of_apply, conj_trivial]; ring

private lemma l2_opNorm_projMatrix_le_one {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ‖projMatrix W‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hto : (projMatrix W).toEuclideanLin v = W.starProjection v := by
    simpa [Matrix.toLpLin_apply] using projMatrix_mulVec_eq W v
  change ‖(projMatrix W).toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [hto, one_mul]; exact Submodule.norm_starProjection_apply_le W v

private lemma sum_sq_projMatrix_eq_trace {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i : Fin n, ∑ j : Fin n, projMatrix W i j ^ 2 = (projMatrix W).trace := by
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol :
      (∑ i : Fin n, projMatrix W i j ^ 2) = ‖W.starProjection (EuclideanSpace.single j 1)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [projMatrix_apply_eq]
  rw [hcol, ← real_inner_self_eq_norm_sq]; rfl

private lemma trace_projMatrix_eq_finrank {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (projMatrix W).trace = (Module.finrank ℝ W : ℝ) := by
  set b := stdOrthonormalBasis ℝ W
  have hdiag : ∀ j : Fin n,
      projMatrix W j j =
        ∑ k : Fin (Module.finrank ℝ W), ((b k : EuclideanSpace ℝ (Fin n)) j) ^ 2 := by
    intro j
    have hnorm : projMatrix W j j = ‖(⟨W.starProjection (EuclideanSpace.single j 1),
        Submodule.starProjection_apply_mem _ _⟩ : W)‖ ^ 2 :=
      real_inner_self_eq_norm_sq (W.starProjection (EuclideanSpace.single j 1))
    rw [hnorm, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hinner : inner ℝ (b k) (⟨W.starProjection (EuclideanSpace.single j 1),
        Submodule.starProjection_apply_mem _ _⟩ : W) = (b k : EuclideanSpace ℝ (Fin n)) j := by
      change inner ℝ (b k : EuclideanSpace ℝ (Fin n))
          (W.starProjection (EuclideanSpace.single j 1)) = _
      have horth := Submodule.sub_starProjection_mem_orthogonal (EuclideanSpace.single j (1 : ℝ))
        (b k : EuclideanSpace ℝ (Fin n)) (b k).2
      rw [inner_sub_right] at horth
      rw [show inner ℝ (b k : EuclideanSpace ℝ (Fin n))
          (W.starProjection (EuclideanSpace.single j 1)) =
          inner ℝ (b k : EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single j (1 : ℝ)) by linarith,
        EuclideanSpace.inner_single_right]; simp
    rw [hinner]
  rw [Matrix.trace]; simp_rw [Matrix.diag, hdiag]; rw [Finset.sum_comm]
  have hunit : ∀ k : Fin (Module.finrank ℝ W),
      ∑ j : Fin n, ((b k : EuclideanSpace ℝ (Fin n)) j) ^ 2 = 1 := fun k ↦ by
    have hn1 : ‖(b k : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 k
    rw [← EuclideanSpace.real_norm_sq_eq, hn1, one_pow]
  simp [hunit]

private lemma quadForm_one_eq_obsVec_norm_sq {Ω : Type*} {n : ℕ} (ε : ℕ → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.quadForm (1 : Matrix (Fin n) (Fin n) ℝ)
        (fun i ω' ↦ ε (i.1 + 1) ω') ω =
      ‖obsVec n (fun t ↦ ε t ω)‖ ^ 2 := by
  rw [ProbabilityTheory.quadForm_def, obsVec_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [sq]

private lemma l2_opNorm_one_le_one (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
  simp

private lemma choose_le_pow_self (m d : ℕ) : m.choose d ≤ m ^ d :=
  calc m.choose d ≤ m.choose d * d.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
    _ = m.descFactorial d := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ m ^ d := Nat.descFactorial_le_pow m d

private lemma aemeasurable_quadForm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i : Fin n, AEMeasurable (X i) μ) :
    AEMeasurable (ProbabilityTheory.quadForm A X) μ := by
  rw [show ProbabilityTheory.quadForm A X =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * X i ω * X j ω from
    funext fun ω ↦ ProbabilityTheory.quadForm_def A X ω]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      ((hX i).const_mul (A i j)).mul (hX j)

private lemma nullMeasurableSet_projNoiseGoodEvent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ≥0} {ε : ℕ → Ω → ℝ}
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (C_P : ℝ) (n : ℕ) :
    NullMeasurableSet (projNoiseGoodEvent C_P n σ ε) μ := by
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ ε (i.1 + 1) ω
  have hXn : ∀ i : Fin n, AEMeasurable (Xn i) μ := fun i ↦ (hsubG (i.1 + 1)).aemeasurable
  let 𝒮 : Finset (Finset ℕ) :=
    (Finset.Icc 1 (n - 1)).powerset.filter (fun S ↦ 2 * S.card ≤ n)
  have hset :
      projNoiseGoodEvent C_P n σ ε =
        (⋂ S ∈ 𝒮, {ω | ProbabilityTheory.quadForm (projMatrix (knotSubspace n S)) Xn ω ≤
            C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n}) ∩
        {ω | |ProbabilityTheory.quadForm (1 : Matrix (Fin n) (Fin n) ℝ) Xn ω -
            (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2} := by
    ext ω
    simp only [projNoiseGoodEvent_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      𝒮, Xn, Finset.mem_filter, Finset.mem_powerset, quadForm_projMatrix_eq,
      quadForm_one_eq_obsVec_norm_sq, and_imp]
  rw [hset]
  refine NullMeasurableSet.inter ?_ ?_
  · exact 𝒮.nullMeasurableSet_biInter fun S _ ↦
      (aemeasurable_quadForm (projMatrix (knotSubspace n S)) hXn).nullMeasurableSet_preimage
        measurableSet_Iic
  · exact (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_quadForm (1 : Matrix (Fin n) (Fin n) ℝ) hXn).sub_const
        _)).nullMeasurableSet_preimage measurableSet_Iic

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log n := by
  have he : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using Real.log_le_log (Real.exp_pos 1) (le_trans he.le h3)

private lemma measureReal_compl_projNoiseGoodEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ≥0} (hσ : 0 < (σ : ℝ))
    {ε : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (hvar : ∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2)
    {n : ℕ} (hn : 3 ≤ n) :
    μ.real (projNoiseGoodEvent projNoiseConst n σ ε)ᶜ ≤
      2 / (n : ℝ) ^ 5 + 2 * Real.exp (-(n : ℝ) / 4128) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : (1 : ℝ) ≤ Real.log n := one_le_log_of_three_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  set Xn : Fin n → Ω → ℝ := fun i ω ↦ ε (i.1 + 1) ω
  have hindep_n : ProbabilityTheory.iIndepFun Xn μ :=
    hindep.precomp (g := fun i : Fin n ↦ i.1 + 1) (fun i j h ↦ Fin.ext (by dsimp at h; omega))
  have hsubG_n : ∀ i : Fin n, ProbabilityTheory.HasSubgaussianMGF (Xn i) (σ ^ 2) μ :=
    fun i ↦ hsubG (i.1 + 1)
  have hint_n : ∀ i : Fin n, Integrable (Xn i) μ := fun i ↦ (hsubG_n i).integrable
  have hsq_n : ∀ i : Fin n, Integrable (fun ω ↦ Xn i ω ^ 2) μ :=
    fun i ↦ ((hsubG_n i).memLp 2).integrable_sq
  have hmean_n : ∀ i : Fin n, ∫ ω, Xn i ω ∂μ = 0 := fun i ↦ (hsubG_n i).integral_eq_zero
  have hvar_n : ∀ i : Fin n, ∫ ω, Xn i ω ^ 2 ∂μ = (σ : ℝ) ^ 2 := fun i ↦ hvar (i.1 + 1)
  set badProj : Finset ℕ → Set Ω := fun S ↦
    {ω | projNoiseConst * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n <
      ‖(knotSubspace n S).starProjection (obsVec n (fun t ↦ ε t ω))‖ ^ 2}
  set badNorm : Set Ω :=
    {ω | (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2 <
      |‖obsVec n (fun t ↦ ε t ω)‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2|}
  have hcompl_sub :
      (projNoiseGoodEvent projNoiseConst n σ ε)ᶜ ⊆
        (⋃ d ∈ Finset.range (n / 2 + 1),
          ⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S) ∪ badNorm := by
    intro ω hω
    rw [Set.mem_compl_iff, projNoiseGoodEvent_def, Set.mem_ofPred_eq, not_and_or] at hω
    rcases hω with h1 | h2
    · left; push Not at h1
      rcases h1 with ⟨S, hS_sub, hS_card, hlt⟩
      exact Set.mem_iUnion₂.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
        Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub, rfl⟩, hlt⟩⟩
    · right; exact lt_of_not_ge h2
  have hproj_single : ∀ (S : Finset ℕ),
      μ.real (badProj S) ≤ 2 / (n : ℝ) ^ (3 * (S.card + 2)) := by
    intro S
    set W := knotSubspace n S
    set P := projMatrix W
    set r : ℝ := (Module.finrank ℝ W : ℝ)
    have hr_le : r ≤ (S.card : ℝ) + 2 := by dsimp [r]; exact_mod_cast finrank_knotSubspace_le n S
    have hr_pos : 0 < r := by
      have hne : (⟨windowConstVec n, windowConstVec_mem_knotSubspace n S⟩ : W) ≠ 0 := fun h0 ↦ by
        have hc := congr_arg (fun w : W ↦ (w : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) h0
        simp at hc
      have : Nontrivial W := ⟨⟨_, 0, hne⟩⟩
      dsimp [r]; exact_mod_cast Module.finrank_pos (R := ℝ) (M := W)
    have htr : P.trace = r := trace_projMatrix_eq_finrank W
    have hfrob : ∑ i : Fin n, ∑ j : Fin n, P i j ^ 2 = r := by
      rw [sum_sq_projMatrix_eq_trace, htr]
    have hop : ‖P‖ ≤ 1 := l2_opNorm_projMatrix_le_one W
    have hint_P : ∫ ω, ProbabilityTheory.quadForm P Xn ω ∂μ = r * (σ : ℝ) ^ 2 := by
      rw [ProbabilityTheory.integral_quadForm_eq_sum_diag P hindep_n hint_n hsq_n hmean_n]
      simp_rw [hvar_n, ← Finset.sum_mul]
      change P.trace * (σ : ℝ) ^ 2 = r * (σ : ℝ) ^ 2; rw [htr]
    set t : ℝ := 99 * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n
    have ht_pos : 0 < t := by positivity
    have hsub_ev : badProj S ⊆ {ω | t ≤ |ProbabilityTheory.quadForm P Xn ω -
        ∫ ω', ProbabilityTheory.quadForm P Xn ω' ∂μ|} := by
      intro ω hω
      simp only [badProj, Set.mem_ofPred_eq] at hω ⊢
      rw [quadForm_projMatrix_eq, hint_P]
      have hmean_le : r * (σ : ℝ) ^ 2 ≤ (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n := by
        have h1 : r * (σ : ℝ) ^ 2 ≤ ((S.card : ℝ) + 2) * (σ : ℝ) ^ 2 := by gcongr
        have h2 := mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ ((S.card : ℝ) + 2) * (σ : ℝ) ^ 2 by
          positivity)
        linarith
      rw [projNoiseConst_def] at hω
      exact (show t ≤ _ by dsimp [t]; linarith).trans (le_abs_self _)
    have hhw := hindep_n.measureReal_abs_quadForm_sub_integral_ge_le hsubG_n P ht_pos.le
    rw [hfrob] at hhw
    have hden_pos :
        0 < 2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * r + 8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖P‖ * t) := by
      push_cast; positivity
    have hden_le :
        2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * r + 8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖P‖ * t) ≤
          2608 * (σ : ℝ) ^ 4 * ((S.card : ℝ) + 2) * Real.log n := by
      push_cast
      have h1 : r ≤ ((S.card : ℝ) + 2) * Real.log n :=
        hr_le.trans (by linarith [mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ (S.card : ℝ) + 2 by
          positivity)])
      have h2 : 8 * (σ : ℝ) ^ 2 * ‖P‖ * t ≤ 8 * (σ : ℝ) ^ 2 * 1 * t := by gcongr
      have h3 : 512 * ((σ : ℝ) ^ 2) ^ 2 * r ≤
          512 * (σ : ℝ) ^ 4 * (((S.card : ℝ) + 2) * Real.log n) := by
        rw [show ((σ : ℝ) ^ 2) ^ 2 = (σ : ℝ) ^ 4 by ring]; gcongr
      dsimp [t] at h2 ⊢; linarith
    have hexp_le :
        -t ^ 2 / (2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * r +
            8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖P‖ * t)) ≤
          -((3 * (S.card + 2) : ℕ) : ℝ) * Real.log n := by
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden_pos]
      refine (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans ?_
      push_cast; dsimp [t]
      nlinarith [show 0 ≤ (σ : ℝ) ^ 4 * ((S.card : ℝ) + 2) ^ 2 * (Real.log n) ^ 2 by positivity]
    have hexp_eq :
        Real.exp (-((3 * (S.card + 2) : ℕ) : ℝ) * Real.log n) =
          1 / (n : ℝ) ^ (3 * (S.card + 2)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    calc
      μ.real (badProj S)
        ≤ μ.real {ω | t ≤ |ProbabilityTheory.quadForm P Xn ω -
            ∫ ω', ProbabilityTheory.quadForm P Xn ω' ∂μ|} :=
          measureReal_mono hsub_ev (measure_ne_top μ _)
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * r +
            8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖P‖ * t))) := hhw
      _ ≤ 2 * Real.exp (-((3 * (S.card + 2) : ℕ) : ℝ) * Real.log n) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
      _ = 2 / (n : ℝ) ^ (3 * (S.card + 2)) := by rw [hexp_eq]; ring
  have hproj_union :
      μ.real (⋃ d ∈ Finset.range (n / 2 + 1),
          ⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S) ≤
        2 / (n : ℝ) ^ 5 := by
    have hcard_d : ∀ d : ℕ, (((Finset.Icc 1 (n - 1)).powersetCard d).card : ℝ) ≤ (n : ℝ) ^ d := by
      intro d
      rw [Finset.card_powersetCard, Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega]
      exact_mod_cast (choose_le_pow_self (n - 1) d).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) d)
    have hterm_d : ∀ d : ℕ,
        μ.real (⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S) ≤ 2 / (n : ℝ) ^ 6 := by
      intro d
      calc
        μ.real (⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S)
          ≤ ∑ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, μ.real (badProj S) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, 2 / (n : ℝ) ^ (3 * (d + 2)) :=
            Finset.sum_le_sum fun S hS ↦
              (hproj_single S).trans_eq (by rw [(Finset.mem_powersetCard.mp hS).2])
        _ = (((Finset.Icc 1 (n - 1)).powersetCard d).card : ℝ) *
              (2 / (n : ℝ) ^ (3 * (d + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ d * (2 / (n : ℝ) ^ (3 * (d + 2))) := by gcongr; exact hcard_d d
        _ = 2 / (n : ℝ) ^ (2 * d + 6) := by
            rw [show 3 * (d + 2) = d + (2 * d + 6) by omega, pow_add]; field_simp [hn_pos.ne']
        _ ≤ 2 / (n : ℝ) ^ 6 := div_le_div_of_nonneg_left zero_le_two (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
    calc
      μ.real (⋃ d ∈ Finset.range (n / 2 + 1),
          ⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S)
        ≤ ∑ d ∈ Finset.range (n / 2 + 1),
            μ.real (⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _d ∈ Finset.range (n / 2 + 1), 2 / (n : ℝ) ^ 6 :=
          Finset.sum_le_sum fun d _ ↦ hterm_d d
      _ = ((n / 2 + 1 : ℕ) : ℝ) * (2 / (n : ℝ) ^ 6) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 6) := by
          have hle : ((n / 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n / 2 + 1 ≤ n)
          gcongr
      _ = 2 / (n : ℝ) ^ 5 := by field_simp [hn_pos.ne']
  have hnorm_tail : μ.real badNorm ≤ 2 * Real.exp (-(n : ℝ) / 4128) := by
    set A : Matrix (Fin n) (Fin n) ℝ := 1
    have hint_A : ∫ ω, ProbabilityTheory.quadForm A Xn ω ∂μ = (n : ℝ) * (σ : ℝ) ^ 2 := by
      rw [ProbabilityTheory.integral_quadForm_eq_sum_diag A hindep_n hint_n hsq_n hmean_n]
      simp [A, hvar_n]
    have hfrob_A : ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 = (n : ℝ) := by
      have hrow : ∀ i : Fin n, (∑ j : Fin n, A i j ^ 2) = 1 := fun i ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [A, Matrix.one_apply_ne (Ne.symm hji)])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [A]
      simp [hrow]
    have hop_A : ‖A‖ ≤ 1 := l2_opNorm_one_le_one n
    set t : ℝ := (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2
    have ht_pos : 0 < t := by positivity
    have hsub_norm : badNorm ⊆ {ω | t ≤ |ProbabilityTheory.quadForm A Xn ω -
        ∫ ω', ProbabilityTheory.quadForm A Xn ω' ∂μ|} := by
      intro ω hω
      simp only [badNorm, Set.mem_ofPred_eq] at hω ⊢
      rw [quadForm_one_eq_obsVec_norm_sq, hint_A]; exact hω.le
    have hhw := hindep_n.measureReal_abs_quadForm_sub_integral_ge_le hsubG_n A ht_pos.le
    rw [hfrob_A] at hhw
    have hden_pos :
        0 < 2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * (n : ℝ) +
          8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖A‖ * t) := by push_cast; positivity
    have hden_le :
        2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * (n : ℝ) + 8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖A‖ * t) ≤
          1032 * (n : ℝ) * (σ : ℝ) ^ 4 := by
      push_cast
      have h1 : 8 * (σ : ℝ) ^ 2 * ‖A‖ * t ≤ 8 * (σ : ℝ) ^ 2 * 1 * t := by gcongr
      dsimp [t] at h1 ⊢; nlinarith
    have hexp_le :
        -t ^ 2 / (2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * (n : ℝ) +
            8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖A‖ * t)) ≤
          -(n : ℝ) / 4128 := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hden_pos]
      refine (mul_le_mul_of_nonneg_left hden_le hn_pos.le).trans ?_
      dsimp [t]; nlinarith [show 0 ≤ (n : ℝ) ^ 2 * (σ : ℝ) ^ 4 by positivity]
    calc
      μ.real badNorm
        ≤ μ.real {ω | t ≤ |ProbabilityTheory.quadForm A Xn ω -
            ∫ ω', ProbabilityTheory.quadForm A Xn ω' ∂μ|} :=
          measureReal_mono hsub_norm (measure_ne_top μ _)
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (512 * ((σ ^ 2 : ℝ≥0) : ℝ) ^ 2 * (n : ℝ) +
            8 * ((σ ^ 2 : ℝ≥0) : ℝ) * ‖A‖ * t))) := hhw
      _ ≤ 2 * Real.exp (-(n : ℝ) / 4128) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
  calc
    μ.real (projNoiseGoodEvent projNoiseConst n σ ε)ᶜ
      ≤ μ.real ((⋃ d ∈ Finset.range (n / 2 + 1),
            ⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S) ∪ badNorm) :=
        measureReal_mono hcompl_sub (measure_ne_top μ _)
    _ ≤ μ.real (⋃ d ∈ Finset.range (n / 2 + 1),
            ⋃ S ∈ (Finset.Icc 1 (n - 1)).powersetCard d, badProj S) + μ.real badNorm :=
        measureReal_union_le _ _
    _ ≤ 2 / (n : ℝ) ^ 5 + 2 * Real.exp (-(n : ℝ) / 4128) :=
        add_le_add hproj_union hnorm_tail

/-- Asymptotic certainty of `projNoiseGoodEvent projNoiseConst n σ ε` under independent
$\sigma$-sub-Gaussian errors with variance $\sigma^2$. -/
theorem tendsto_prob_projNoiseGoodEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {ε : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (hvar : ∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) :
    Filter.Tendsto (fun n : ℕ ↦ μ.real (projNoiseGoodEvent projNoiseConst n σ ε))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ 5) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) / 4128)) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / 4128) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4128)
    have harg : Filter.Tendsto (fun n : ℕ ↦ -(n : ℝ) / 4128) Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, ← neg_div] using Filter.tendsto_neg_atTop_atBot.comp hdiv
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 2
  have hcompl_zero :
      Filter.Tendsto (fun n : ℕ ↦ μ.real (projNoiseGoodEvent projNoiseConst n σ ε)ᶜ)
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h1.add h2)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact measureReal_compl_projNoiseGoodEvent_le hσ hindep hsubG hvar hn
  have hprob_eq : ∀ n : ℕ,
      μ.real (projNoiseGoodEvent projNoiseConst n σ ε) =
        1 - μ.real (projNoiseGoodEvent projNoiseConst n σ ε)ᶜ := fun n ↦ by
    rw [measureReal_compl₀ (nullMeasurableSet_projNoiseGoodEvent hsubG projNoiseConst n),
      probReal_univ]; ring
  simp_rw [hprob_eq]
  simpa using tendsto_const_nhds.sub hcompl_zero

/-- **Supplement Lemma S5.2** (`\ref{lem:proj}`): there exists a universal positive constant
$C_P$ such that for every probability space and independent $\sigma$-sub-Gaussian error
sequence with variance $\sigma^2 > 0$, the uniform projected-noise event $F_n$ holds with
probability tending to $1$. -/
theorem exists_projNoiseGoodEvent_tendsto_one :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {σ : ℝ≥0}, 0 < (σ : ℝ) → ∀ {ε : ℕ → Ω → ℝ},
        ProbabilityTheory.iIndepFun ε μ →
        (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) →
        (∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) →
        Filter.Tendsto (fun n : ℕ ↦ μ.real (projNoiseGoodEvent C_P n σ ε))
          Filter.atTop (nhds 1) := by
  refine ⟨projNoiseConst, projNoiseConst_pos, ?_⟩
  intro Ω _ μ _ σ hσ ε hindep hsubG hvar
  exact tendsto_prob_projNoiseGoodEvent hσ hindep hsubG hvar

end ProjectedNoiseBounds

section SizeReduction

/-- **Supplement Lemma S5.3** (`\ref{lem:reduce}`): minimizing `sSIC` over a finite nonempty
collection `C` of candidate models equals minimizing over one minimum-RSS representative per
model size, and every minimizer on the size-indexed side is a minimizer over `C`. -/
theorem sSIC_min_eq_size_min {C : Finset (Finset ℕ)} (hC : C.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) (X : ℕ → ℝ)
    (hpos : ∀ T ∈ C, 0 < rss n X T)
    (T_of_size : ℕ → Finset ℕ)
    (hmem : ∀ k ∈ C.image Finset.card, T_of_size k ∈ C)
    (hcard : ∀ k ∈ C.image Finset.card, (T_of_size k).card = k)
    (hmin_rss : ∀ k ∈ C.image Finset.card, ∀ T ∈ C, T.card = k →
      rss n X (T_of_size k) ≤ rss n X T) :
    C.inf' hC (sSIC n γ X) =
        (C.image Finset.card).inf' (hC.image Finset.card) (fun k ↦ sSIC n γ X (T_of_size k)) ∧
      ∀ kStar ∈ C.image Finset.card,
        (∀ k ∈ C.image Finset.card,
          sSIC n γ X (T_of_size kStar) ≤ sSIC n γ X (T_of_size k)) →
        T_of_size kStar ∈ C ∧ ∀ T ∈ C, sSIC n γ X (T_of_size kStar) ≤ sSIC n γ X T := by
  have hle_size : ∀ T ∈ C, sSIC n γ X (T_of_size T.card) ≤ sSIC n γ X T := by
    intro T hT
    have hk : T.card ∈ C.image Finset.card := Finset.mem_image_of_mem Finset.card hT
    exact sSIC_mono_rss hn γ X (hcard T.card hk) (hpos _ (hmem T.card hk))
      (hmin_rss T.card hk T hT rfl)
  refine ⟨le_antisymm ?_ ?_, fun kStar hkStar hmin_k ↦ ⟨hmem kStar hkStar, fun T hT ↦ ?_⟩⟩
  · exact Finset.le_inf' (hC.image Finset.card) _ fun k hk ↦
      Finset.inf'_le (sSIC n γ X) (hmem k hk)
  · exact Finset.le_inf' hC _ fun T hT ↦
      (Finset.inf'_le (fun k ↦ sSIC n γ X (T_of_size k))
        (Finset.mem_image_of_mem Finset.card hT)).trans (hle_size T hT)
  · exact (hmin_k T.card (Finset.mem_image_of_mem Finset.card hT)).trans (hle_size T hT)

end SizeReduction

end Papers.arxiv_2608_21122

end

end
