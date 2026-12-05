module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Papers.arxiv_2606_03553.Formulation
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational Eta-Trick Simplex Identity and Joint Risk Reformulation (`arXiv:2606.03553v1`)

This module formalizes the simplex variational $\eta$-trick identity and the joint variational
reformulation of the columnwise Adversarial PCA risk in David Vävinggren, Francis Bach,
André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro,
*A Robust Optimization Approach to Sparse Principal Component Analysis* (`arXiv:2606.03553v1`).

We prove the squared $\ell_1$-norm variational identity over the strictly positive open standard
simplex `posStdSimplex` (linked to `Convexity.StdSimplex`, `TauCeti.stdSimplexBoundary`, and
`Optimization.stdSimplex`), convexity of `posStdSimplex`, closed-form attainment and strict
uniqueness at `etaSimplexOpt`, unconditional $\varepsilon$-smoothed approximation via
`etaSimplexSmooth`, and the per-sample $(d+1)$-simplex joint reformulation `etaTrickJointObj` of
`advPCARisk` and `advPCAFixedAColObj` together with its closed-form and $\varepsilon$-smoothed
$\eta$-updates.

The induced weighted ridge regression subproblem, alternating minimization descent guarantees, and
complete outer-loop Adversarial PCA iteration are formalized in
`Papers.arxiv_2606_03553.WeightedRidge`.

## Main declarations

* `posStdSimplex`, `mem_posStdSimplex_iff_mem_range_weights`, `posStdSimplex_subset_range_weights`,
  `posStdSimplex_eq_range_weights_sdiff_boundary`, `mem_posStdSimplex_iff_mem_stdSimplex`,
  `posStdSimplex_image_toLp_subset_stdSimplex`, `convex_posStdSimplex`, `etaSimplexSmooth`,
  `etaSimplexOpt`, `sum_sq_div_sub_l1VecNorm_sq`, `l1VecNorm_sq_le_sum_sq_div`,
  `sInf_sum_sq_div_posStdSimplex_eq`, `etaSimplexOpt_mem_posStdSimplex`,
  `sum_sq_div_etaSimplexOpt_eq`, `sum_sq_div_eq_l1VecNorm_sq_iff_of_ne_zero`,
  `sum_sq_div_eq_l1VecNorm_sq_iff`, `isLeast_sum_sq_div_posStdSimplex`: simplex $\eta$-trick
  identity, canonical simplex bridges, attainment, and strict uniqueness.
* `posSimplexSplitSet`, `etaTrickSampleObj`, `etaTrickJointObj`, `etaOptZero`, `etaOptCoord`,
  `etaSmoothZero`, `etaSmoothCoord`, `advPCARisk_le_etaTrickJointObj`,
  `etaOpt_mem_posSimplexSplitSet`, `etaTrickJointObj_etaOpt_eq_advPCARisk`,
  `etaTrickJointObj_eq_advPCARisk_iff`, `etaSmooth_mem_posSimplexSplitSet`,
  `etaTrickJointObj_etaSmooth_le`, `sInf_etaTrickJointObj_eq_advPCARisk`,
  `sInf_etaTrickJointObj_eq_advPCAFixedAColObj`: joint variational reformulation, unique
  $\eta$-minimization, and $O(\varepsilon)$ smoothing bound.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`),
Section 4.2, Appendix A.3 (Algorithm 2), and Appendix B.7:
* Appendix B.7 simplex $\eta$-trick: `posStdSimplex`,
  `mem_posStdSimplex_iff_mem_range_weights`, `posStdSimplex_subset_range_weights`,
  `posStdSimplex_eq_range_weights_sdiff_boundary`, `mem_posStdSimplex_iff_mem_stdSimplex`,
  `posStdSimplex_image_toLp_subset_stdSimplex`, `convex_posStdSimplex`, `etaSimplexOpt`,
  `sum_sq_div_sub_l1VecNorm_sq`, `l1VecNorm_sq_le_sum_sq_div`, `sInf_sum_sq_div_posStdSimplex_eq`,
  `etaSimplexOpt_mem_posStdSimplex`, `sum_sq_div_etaSimplexOpt_eq`,
  `sum_sq_div_eq_l1VecNorm_sq_iff_of_ne_zero`, `sum_sq_div_eq_l1VecNorm_sq_iff`,
  `isLeast_sum_sq_div_posStdSimplex`.
* Appendix A.3 denominator stabilization: `etaSimplexSmooth`,
  `etaSimplexSmooth_mem_posStdSimplex`, `sum_sq_div_etaSimplexSmooth_le`, `etaSmoothZero`,
  `etaSmoothCoord`, `etaSmooth_mem_posSimplexSplitSet`, `etaTrickJointObj_etaSmooth_le`.
* Section 4.2, Algorithm 2, and Appendix B.7: `posSimplexSplitSet`, `etaTrickSampleObj`,
  `etaTrickJointObj`, `etaOptZero`, `etaOptCoord`, `advPCARisk_le_etaTrickJointObj`,
  `sInf_etaTrickJointObj_eq_advPCARisk`, `sInf_etaTrickJointObj_eq_advPCAFixedAColObj`,
  `etaOpt_mem_posSimplexSplitSet`, `etaTrickJointObj_etaOpt_eq_advPCARisk`,
  `etaTrickJointObj_eq_advPCARisk_iff`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Positive standard simplex and core variational `η`-trick -/

/-- Strictly positive open standard simplex $\Delta_m^\circ \subseteq \mathbb{R}^m$, defined as the
subset of weight vectors of `Convexity.StdSimplex ℝ (Fin m)` with strictly positive coordinates. -/
def posStdSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {η | (∃ s : Convexity.StdSimplex ℝ (Fin m), ⇑s.weights = η) ∧ ∀ ℓ : Fin m, 0 < η ℓ}

lemma posStdSimplex_def (m : ℕ) :
    posStdSimplex m =
      {η | (∃ s : Convexity.StdSimplex ℝ (Fin m), ⇑s.weights = η) ∧ ∀ ℓ : Fin m, 0 < η ℓ} := rfl

/-- Coordinatewise characterization of membership in `posStdSimplex m`. -/
@[simp, grind =]
lemma mem_posStdSimplex_iff {m : ℕ} {η : Fin m → ℝ} :
    η ∈ posStdSimplex m ↔ (∀ ℓ : Fin m, 0 < η ℓ) ∧ ∑ ℓ : Fin m, η ℓ = 1 := by
  rw [posStdSimplex_def]
  refine ⟨fun ⟨⟨s, hs⟩, hpos⟩ ↦ ⟨hpos, hs ▸ s.total_of_fintype⟩, fun ⟨hpos, hsum⟩ ↦ ?_⟩
  refine ⟨⟨{ weights := Finsupp.equivFunOnFinite.symm η
             nonneg := fun ℓ ↦ by simpa using (hpos ℓ).le
             total := by simpa [Finsupp.sum_fintype] using hsum }, ?_⟩, hpos⟩
  ext ℓ; simp

/-- Bridge identifying `posStdSimplex m` with the strictly positive weight vectors of
`Convexity.StdSimplex ℝ (Fin m)`. -/
theorem mem_posStdSimplex_iff_mem_range_weights {m : ℕ} {η : Fin m → ℝ} :
    η ∈ posStdSimplex m ↔
      η ∈ (Set.range fun s : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑s.weights) ∧
        ∀ ℓ : Fin m, 0 < η ℓ :=
  Iff.rfl

/-- Every point of `posStdSimplex m` lies in the weight-vector range of
`Convexity.StdSimplex ℝ (Fin m)`. -/
theorem posStdSimplex_subset_range_weights (m : ℕ) :
    posStdSimplex m ⊆ Set.range fun s : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑s.weights :=
  fun _ hη ↦ hη.1

/-- `posStdSimplex m` equals the standard simplex minus its relative boundary
`TauCeti.stdSimplexBoundary (Fin m)`. -/
theorem posStdSimplex_eq_range_weights_sdiff_boundary (m : ℕ) :
    posStdSimplex m =
      (Set.range fun s : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑s.weights) \
        TauCeti.stdSimplexBoundary (Fin m) := by
  ext η
  rw [Set.mem_sdiff, TauCeti.mem_stdSimplexBoundary, mem_posStdSimplex_iff,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun ℓ ↦ (hpos ℓ).le, hsum⟩, fun ⟨_, ℓ, h0⟩ ↦ (hpos ℓ).ne' h0⟩,
    fun ⟨⟨hnn, hsum⟩, hnb⟩ ↦ ⟨fun ℓ ↦ (hnn ℓ).lt_of_ne' fun h0 ↦ hnb ⟨⟨hnn, hsum⟩, ℓ, h0⟩, hsum⟩⟩

/-- Bridge identifying `posStdSimplex m` with the strictly positive interior of
`Optimization.stdSimplex (Fin m)` under `WithLp.toLp 2`. -/
theorem mem_posStdSimplex_iff_mem_stdSimplex {m : ℕ} {η : Fin m → ℝ} :
    η ∈ posStdSimplex m ↔
      WithLp.toLp 2 η ∈ Optimization.stdSimplex (Fin m) ∧ ∀ ℓ : Fin m, 0 < η ℓ := by
  rw [mem_posStdSimplex_iff, Optimization.mem_stdSimplex_iff]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun ℓ ↦ (hpos ℓ).le, hsum⟩, hpos⟩,
    fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩⟩

/-- Under `WithLp.toLp 2`, `posStdSimplex m` maps into `Optimization.stdSimplex (Fin m)`. -/
theorem posStdSimplex_image_toLp_subset_stdSimplex (m : ℕ) :
    WithLp.toLp 2 '' posStdSimplex m ⊆ Optimization.stdSimplex (Fin m) := by
  rintro _ ⟨η, hη, rfl⟩
  exact (mem_posStdSimplex_iff_mem_stdSimplex.mp hη).1

/-- `posStdSimplex m` is convex over `ℝ`. -/
theorem convex_posStdSimplex (m : ℕ) : Convex ℝ (posStdSimplex m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_posStdSimplex_iff] at hx hy ⊢
  refine ⟨fun ℓ ↦ ?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy.1 ℓ
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 ℓ)) (mul_nonneg hb (hy.1 ℓ).le)
  · simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    linarith

/-- For $m > 0$, the uniform barycenter vector $\ell \mapsto m^{-1}$ lies in `posStdSimplex m`. -/
theorem uniform_mem_posStdSimplex {m : ℕ} (hm : 0 < m) :
    (fun _ : Fin m ↦ (m : ℝ)⁻¹) ∈ posStdSimplex m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ⟨⟨Convexity.StdSimplex.barycenter, ?_⟩, fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hm)⟩
  ext ℓ; simpa using Convexity.StdSimplex.weights_barycenter_apply ℓ

/-- `posStdSimplex m` is nonempty if and only if $0 < m$. -/
@[simp, grind =]
theorem posStdSimplex_nonempty_iff {m : ℕ} : (posStdSimplex m).Nonempty ↔ 0 < m := by
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun hm ↦ ⟨_, uniform_mem_posStdSimplex hm⟩⟩
  rw [mem_posStdSimplex_iff] at hη
  by_contra hm; obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm; simpa using hη.2

/-- **Exact algebraic residual identity for the $\eta$-trick.** For $\eta \in \Delta_m^\circ$ and
$w \in \mathbb{R}^m$, $\sum_{\ell=1}^m w_\ell^2 / \eta_\ell - \|w\|_1^2 =
\sum_{\ell=1}^m \eta_\ell (|w_\ell| / \eta_\ell - \|w\|_1)^2$. -/
theorem sum_sq_div_sub_l1VecNorm_sq {m : ℕ} (w : Fin m → ℝ) {η : Fin m → ℝ}
    (hη : η ∈ posStdSimplex m) :
    (∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ) - l1VecNorm w ^ 2 =
      ∑ ℓ : Fin m, η ℓ * (|w ℓ| / η ℓ - l1VecNorm w) ^ 2 := by
  obtain ⟨hpos, hsum⟩ := mem_posStdSimplex_iff.mp hη
  have hterm : ∀ ℓ : Fin m, η ℓ * (|w ℓ| / η ℓ - l1VecNorm w) ^ 2 =
      w ℓ ^ 2 / η ℓ - 2 * l1VecNorm w * |w ℓ| + η ℓ * l1VecNorm w ^ 2 := fun ℓ ↦ by
    have hne : η ℓ ≠ 0 := (hpos ℓ).ne'
    have hsq : |w ℓ| ^ 2 = w ℓ ^ 2 := sq_abs (w ℓ)
    field_simp [hne]; linarith
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← l1VecNorm_def, hsum]
  ring

/-- **Variational lower bound for the squared $\ell_1$ norm.** For $\eta \in \Delta_m^\circ$ and
$w \in \mathbb{R}^m$, $\|w\|_1^2 \le \sum_{\ell=1}^m w_\ell^2 / \eta_\ell$. -/
theorem l1VecNorm_sq_le_sum_sq_div {m : ℕ} (w : Fin m → ℝ) {η : Fin m → ℝ}
    (hη : η ∈ posStdSimplex m) : l1VecNorm w ^ 2 ≤ ∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ := by
  have hpos := (mem_posStdSimplex_iff.mp hη).1
  have h0 : 0 ≤ ∑ ℓ : Fin m, η ℓ * (|w ℓ| / η ℓ - l1VecNorm w) ^ 2 :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hpos ℓ).le (sq_nonneg _)
  linarith [sum_sq_div_sub_l1VecNorm_sq w hη]

/-- Smoothed strictly positive simplex vector
$\eta_{\varepsilon,\ell}(w) = (|w_\ell| + \varepsilon) / (\|w\|_1 + m \varepsilon)$. -/
def etaSimplexSmooth {m : ℕ} (w : Fin m → ℝ) (ε : ℝ) : Fin m → ℝ :=
  fun ℓ ↦ (|w ℓ| + ε) / (l1VecNorm w + (m : ℝ) * ε)

@[simp, grind =]
lemma etaSimplexSmooth_apply {m : ℕ} (w : Fin m → ℝ) (ε : ℝ) (ℓ : Fin m) :
    etaSimplexSmooth w ε ℓ = (|w ℓ| + ε) / (l1VecNorm w + (m : ℝ) * ε) := rfl

/-- For $m > 0$ and $\varepsilon > 0$, `etaSimplexSmooth w ε` belongs to `posStdSimplex m`. -/
theorem etaSimplexSmooth_mem_posStdSimplex {m : ℕ} (w : Fin m → ℝ) {ε : ℝ}
    (hm : 0 < m) (hε : 0 < ε) : etaSimplexSmooth w ε ∈ posStdSimplex m := by
  rw [mem_posStdSimplex_iff]
  have hden : 0 < l1VecNorm w + (m : ℝ) * ε :=
    add_pos_of_nonneg_of_pos (l1VecNorm_nonneg w) (mul_pos (Nat.cast_pos.mpr hm) hε)
  refine ⟨fun ℓ ↦ div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hε) hden, ?_⟩
  simp_rw [etaSimplexSmooth_apply, ← Finset.sum_div, Finset.sum_add_distrib, ← l1VecNorm_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact div_self hden.ne'

/-- **Quantitative upper bound for `etaSimplexSmooth`.** For $\varepsilon > 0$ and
$w \in \mathbb{R}^m$,
$\sum_{\ell=1}^m w_\ell^2 / \eta_{\varepsilon,\ell}(w) \le \|w\|_1^2 + m \|w\|_1 \varepsilon$. -/
theorem sum_sq_div_etaSimplexSmooth_le {m : ℕ} (w : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∑ ℓ : Fin m, w ℓ ^ 2 / etaSimplexSmooth w ε ℓ ≤
      l1VecNorm w ^ 2 + (m : ℝ) * l1VecNorm w * ε := by
  set D : ℝ := l1VecNorm w + (m : ℝ) * ε
  have hle : ∑ ℓ : Fin m, w ℓ ^ 2 / etaSimplexSmooth w ε ℓ ≤ ∑ ℓ : Fin m, D * |w ℓ| := by
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hD : 0 < D :=
      add_pos_of_nonneg_of_pos (l1VecNorm_nonneg w) (mul_pos (Nat.cast_pos.mpr (Fin.pos ℓ)) hε)
    have hnum : 0 < |w ℓ| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    rw [etaSimplexSmooth_apply, div_div_eq_mul_div, mul_comm (w ℓ ^ 2) D, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    rw [div_le_iff₀ hnum, ← sq_abs]; nlinarith [abs_nonneg (w ℓ)]
  calc ∑ ℓ : Fin m, w ℓ ^ 2 / etaSimplexSmooth w ε ℓ
      ≤ ∑ ℓ : Fin m, D * |w ℓ| := hle
    _ = D * l1VecNorm w := by rw [← Finset.mul_sum, ← l1VecNorm_def]
    _ = l1VecNorm w ^ 2 + (m : ℝ) * l1VecNorm w * ε := by simp only [D]; ring

/-- **Variational $\eta$-trick infimum identity.** For $m > 0$ and any $w \in \mathbb{R}^m$,
$\inf_{\eta \in \Delta_m^\circ} \sum_{\ell=1}^m w_\ell^2 / \eta_\ell = \|w\|_1^2$. -/
theorem sInf_sum_sq_div_posStdSimplex_eq {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) :
    sInf ((fun η : Fin m → ℝ ↦ ∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ) '' posStdSimplex m) =
      l1VecNorm w ^ 2 := by
  set S : Set ℝ := (fun η : Fin m → ℝ ↦ ∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ) '' posStdSimplex m
  have hne : S.Nonempty := (posStdSimplex_nonempty_iff.mpr hm).image _
  have hlb : ∀ y ∈ S, l1VecNorm w ^ 2 ≤ y := by
    rintro y ⟨η, hη, rfl⟩; exact l1VecNorm_sq_le_sum_sq_div w hη
  refine le_antisymm (le_of_forall_pos_lt_add fun t ht ↦ ?_) (le_csInf hne hlb)
  have hc0 : 0 ≤ (m : ℝ) * l1VecNorm w := mul_nonneg (Nat.cast_nonneg m) (l1VecNorm_nonneg w)
  have hden : 0 < (m : ℝ) * l1VecNorm w + 1 := by linarith
  let ε : ℝ := t / ((m : ℝ) * l1VecNorm w + 1)
  have hε : 0 < ε := div_pos ht hden
  have hmem : (∑ ℓ : Fin m, w ℓ ^ 2 / etaSimplexSmooth w ε ℓ) ∈ S :=
    ⟨etaSimplexSmooth w ε, etaSimplexSmooth_mem_posStdSimplex w hm hε, rfl⟩
  have herr : (m : ℝ) * l1VecNorm w * ε < t := by
    dsimp [ε]; rw [← mul_div_assoc, div_lt_iff₀ hden]; linarith
  linarith [csInf_le ⟨l1VecNorm w ^ 2, hlb⟩ hmem, sum_sq_div_etaSimplexSmooth_le w hε]

/-- Closed-form variational simplex minimizer $\eta_\ell^*(w) = |w_\ell| / \|w\|_1$. -/
def etaSimplexOpt {m : ℕ} (w : Fin m → ℝ) : Fin m → ℝ := fun ℓ ↦ |w ℓ| / l1VecNorm w

@[simp, grind =]
lemma etaSimplexOpt_apply {m : ℕ} (w : Fin m → ℝ) (ℓ : Fin m) :
    etaSimplexOpt w ℓ = |w ℓ| / l1VecNorm w := rfl

private lemma l1VecNorm_pos_of_ne_zero {m : ℕ} {w : Fin m → ℝ} (hw : w ≠ 0) :
    0 < l1VecNorm w := by
  have hex : ∃ ℓ : Fin m, w ℓ ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
  obtain ⟨ℓ₀, hℓ₀⟩ := hex; rw [l1VecNorm_def]
  exact lt_of_lt_of_le (abs_pos.mpr hℓ₀)
    (Finset.single_le_sum (fun ℓ _ ↦ abs_nonneg (w ℓ)) (Finset.mem_univ ℓ₀))

/-- When $m > 0$ and every coordinate of $w$ is nonzero, `etaSimplexOpt w` lies in
`posStdSimplex m`. -/
theorem etaSimplexOpt_mem_posStdSimplex {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ ℓ : Fin m, w ℓ ≠ 0) : etaSimplexOpt w ∈ posStdSimplex m := by
  have hnorm : 0 < l1VecNorm w :=
    l1VecNorm_pos_of_ne_zero (fun h0 ↦ hw ⟨0, hm⟩ (congrFun h0 ⟨0, hm⟩))
  rw [mem_posStdSimplex_iff]
  refine ⟨fun ℓ ↦ div_pos (abs_pos.mpr (hw ℓ)) hnorm, ?_⟩
  simp_rw [etaSimplexOpt_apply, ← Finset.sum_div, ← l1VecNorm_def]; exact div_self hnorm.ne'

/-- When every coordinate of $w$ is nonzero, evaluating $\sum_{\ell=1}^m w_\ell^2 / \eta_\ell$ at
`etaSimplexOpt w` attains $\|w\|_1^2$. -/
theorem sum_sq_div_etaSimplexOpt_eq {m : ℕ} {w : Fin m → ℝ} (hw : ∀ ℓ : Fin m, w ℓ ≠ 0) :
    ∑ ℓ : Fin m, w ℓ ^ 2 / etaSimplexOpt w ℓ = l1VecNorm w ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [l1VecNorm_def]; simp
  · have hmem := etaSimplexOpt_mem_posStdSimplex hm hw
    have hnorm : l1VecNorm w ≠ 0 :=
      (l1VecNorm_pos_of_ne_zero (fun h0 ↦ hw ⟨0, hm⟩ (congrFun h0 ⟨0, hm⟩))).ne'
    have hgap := sum_sq_div_sub_l1VecNorm_sq w hmem
    have hrhs : ∑ ℓ : Fin m, etaSimplexOpt w ℓ *
        (|w ℓ| / etaSimplexOpt w ℓ - l1VecNorm w) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hwℓ : |w ℓ| ≠ 0 := abs_ne_zero.mpr (hw ℓ)
      rw [etaSimplexOpt_apply]
      have hdiv : |w ℓ| / (|w ℓ| / l1VecNorm w) = l1VecNorm w := by field_simp [hwℓ, hnorm]
      rw [hdiv, sub_self]; ring
    linarith

/-- **Strict uniqueness of the variational minimizer for nonzero $w$.** For $w \ne 0$ and
$\eta \in \Delta_m^\circ$, $\sum_{\ell=1}^m w_\ell^2 / \eta_\ell = \|w\|_1^2$ holds if and only if
$\eta = \mathrm{etaSimplexOpt}(w)$. -/
theorem sum_sq_div_eq_l1VecNorm_sq_iff_of_ne_zero {m : ℕ} {w η : Fin m → ℝ}
    (hw : w ≠ 0) (hη : η ∈ posStdSimplex m) :
    ∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ = l1VecNorm w ^ 2 ↔ η = etaSimplexOpt w := by
  have hpos := (mem_posStdSimplex_iff.mp hη).1
  have hnorm_ne : l1VecNorm w ≠ 0 := (l1VecNorm_pos_of_ne_zero hw).ne'
  rw [← sub_eq_zero, sum_sq_div_sub_l1VecNorm_sq w hη,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ mul_nonneg (hpos ℓ).le (sq_nonneg _))]
  constructor
  · intro hall; ext ℓ
    rcases mul_eq_zero.mp (hall ℓ (Finset.mem_univ ℓ)) with hη0 | hsq0
    · exact absurd hη0 (hpos ℓ).ne'
    · have hsub : |w ℓ| / η ℓ = l1VecNorm w := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hη_ne : η ℓ ≠ 0 := (hpos ℓ).ne'
      rw [etaSimplexOpt_apply]; field_simp [hη_ne, hnorm_ne] at hsub ⊢; linarith
  · rintro rfl ℓ _; rw [etaSimplexOpt_apply]
    have hη_pos : 0 < |w ℓ| / l1VecNorm w := hpos ℓ
    have hwℓ : |w ℓ| ≠ 0 := fun h0 ↦ by simp [h0] at hη_pos
    have hdiv : |w ℓ| / (|w ℓ| / l1VecNorm w) = l1VecNorm w := by field_simp [hwℓ, hnorm_ne]
    rw [hdiv, sub_self]; ring

/-- **Strict uniqueness of the variational minimizer when all coordinates are nonzero.** For any
$w \in \mathbb{R}^m$ with $w_\ell \ne 0$ for all $\ell$ and $\eta \in \Delta_m^\circ$, equality
$\sum_{\ell=1}^m w_\ell^2 / \eta_\ell = \|w\|_1^2$ holds iff $\eta = \mathrm{etaSimplexOpt}(w)$. -/
theorem sum_sq_div_eq_l1VecNorm_sq_iff {m : ℕ} {w η : Fin m → ℝ}
    (hw : ∀ ℓ : Fin m, w ℓ ≠ 0) (hη : η ∈ posStdSimplex m) :
    ∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ = l1VecNorm w ^ 2 ↔ η = etaSimplexOpt w := by
  have hm : 0 < m := posStdSimplex_nonempty_iff.mp ⟨η, hη⟩
  exact sum_sq_div_eq_l1VecNorm_sq_iff_of_ne_zero
    (fun h0 ↦ hw ⟨0, hm⟩ (congrFun h0 ⟨0, hm⟩)) hη

/-- When $m > 0$ and all coordinates of $w$ are nonzero, $\|w\|_1^2$ is the least element of the
image of $\Delta_m^\circ$ under $\eta \mapsto \sum_{\ell=1}^m w_\ell^2 / \eta_\ell$. -/
theorem isLeast_sum_sq_div_posStdSimplex {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ ℓ : Fin m, w ℓ ≠ 0) :
    IsLeast ((fun η : Fin m → ℝ ↦ ∑ ℓ : Fin m, w ℓ ^ 2 / η ℓ) '' posStdSimplex m)
      (l1VecNorm w ^ 2) :=
  ⟨⟨etaSimplexOpt w, etaSimplexOpt_mem_posStdSimplex hm hw, sum_sq_div_etaSimplexOpt_eq hw⟩,
    by rintro y ⟨η, hη, rfl⟩; exact l1VecNorm_sq_le_sum_sq_div w hη⟩

/-! ### 2. Joint variational reformulation of Adversarial PCA risk -/

/-- Samplewise strictly positive $(d+1)$-simplex variational families $(\eta_0, \eta)$ with
$\mathrm{cons}(\eta_0^{(i)}, \eta^{(i)}) \in \Delta_{d+1}^\circ$ for every sample $i$. -/
def posSimplexSplitSet (n d : ℕ) : Set ((Fin n → ℝ) × (Fin n → Fin d → ℝ)) :=
  {p | ∀ i : Fin n, Fin.cons (p.1 i) (p.2 i) ∈ posStdSimplex (d + 1)}

lemma posSimplexSplitSet_def (n d : ℕ) :
    posSimplexSplitSet n d =
      {p | ∀ i : Fin n, Fin.cons (p.1 i) (p.2 i) ∈ posStdSimplex (d + 1)} := rfl

@[simp, grind =]
lemma mem_posSimplexSplitSet_iff_cons {n d : ℕ} {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ} :
    (η₀, η) ∈ posSimplexSplitSet n d ↔
      ∀ i : Fin n, Fin.cons (η₀ i) (η i) ∈ posStdSimplex (d + 1) := Iff.rfl

/-- Explicit positivity and unit-sum characterization of `(η₀, η) ∈ posSimplexSplitSet n d`. -/
lemma mem_posSimplexSplitSet_iff {n d : ℕ} {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ} :
    (η₀, η) ∈ posSimplexSplitSet n d ↔
      ∀ i : Fin n, 0 < η₀ i ∧ (∀ ℓ : Fin d, 0 < η i ℓ) ∧ η₀ i + (∑ ℓ : Fin d, η i ℓ) = 1 := by
  rw [mem_posSimplexSplitSet_iff_cons]
  refine forall_congr' fun i ↦ ?_
  rw [mem_posStdSimplex_iff, Fin.forall_fin_succ, Fin.sum_univ_succ]; simp [and_assoc]

/-- `posSimplexSplitSet n d` is nonempty for all $n, d \in \mathbb{N}$. -/
theorem posSimplexSplitSet_nonempty (n d : ℕ) : (posSimplexSplitSet n d).Nonempty := by
  refine ⟨(fun _ ↦ ((d + 1 : ℕ) : ℝ)⁻¹, fun _ _ ↦ ((d + 1 : ℕ) : ℝ)⁻¹), fun i ↦ ?_⟩
  have hcons : (Fin.cons (((d + 1 : ℕ) : ℝ)⁻¹) (fun _ : Fin d ↦ ((d + 1 : ℕ) : ℝ)⁻¹) :
      Fin (d + 1) → ℝ) = fun _ : Fin (d + 1) ↦ ((d + 1 : ℕ) : ℝ)⁻¹ := by
    ext k; refine Fin.cases ?_ ?_ k <;> simp
  rw [hcons]; exact uniform_mem_posStdSimplex (Nat.succ_pos d)

/-- Single-sample variational $\eta$-trick objective
$(\alpha^\top x - \beta^\top x)^2 / \eta_0 + \delta^2 \sum_{\ell=1}^d \beta_\ell^2 / \eta_\ell$. -/
def etaTrickSampleObj {d : ℕ} (x α β : Fin d → ℝ) (δ η₀ : ℝ) (η : Fin d → ℝ) : ℝ :=
  (α ⬝ᵥ x - β ⬝ᵥ x) ^ 2 / η₀ + δ ^ 2 * ∑ ℓ : Fin d, β ℓ ^ 2 / η ℓ

lemma etaTrickSampleObj_def {d : ℕ} (x α β : Fin d → ℝ) (δ η₀ : ℝ) (η : Fin d → ℝ) :
    etaTrickSampleObj x α β δ η₀ η =
      (α ⬝ᵥ x - β ⬝ᵥ x) ^ 2 / η₀ + δ ^ 2 * ∑ ℓ : Fin d, β ℓ ^ 2 / η ℓ := rfl

/-- Empirical joint variational $\eta$-trick objective summed over all $n$ samples. -/
def etaTrickJointObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (η₀ : Fin n → ℝ) (η : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, etaTrickSampleObj (X i) α β δ (η₀ i) (η i)

lemma etaTrickJointObj_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (η₀ : Fin n → ℝ) (η : Fin n → Fin d → ℝ) :
    etaTrickJointObj X α δ β η₀ η =
      ∑ i : Fin n, etaTrickSampleObj (X i) α β δ (η₀ i) (η i) := rfl

private lemma l1VecNorm_cons_residual {d : ℕ} (x α β : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    l1VecNorm (Fin.cons (α ⬝ᵥ x - β ⬝ᵥ x) (fun ℓ : Fin d ↦ δ * β ℓ)) =
      |α ⬝ᵥ x - β ⬝ᵥ x| + δ * l1VecNorm β := by
  rw [l1VecNorm_def, Fin.sum_univ_succ, l1VecNorm_def, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, abs_mul, abs_of_nonneg hδ]

private lemma etaTrickSampleObj_eq_sum_cons {d : ℕ} (x α β : Fin d → ℝ) (δ η₀ : ℝ)
    (η : Fin d → ℝ) :
    etaTrickSampleObj x α β δ η₀ η =
      ∑ k : Fin (d + 1),
        (Fin.cons (α ⬝ᵥ x - β ⬝ᵥ x) (fun ℓ : Fin d ↦ δ * β ℓ) k) ^ 2 / Fin.cons η₀ η k := by
  rw [etaTrickSampleObj_def, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦ by ring)

/-- **Joint variational upper bound on `advPCARisk`.** For $\delta \ge 0$ and
$(\eta_0, \eta) \in \mathrm{posSimplexSplitSet}(n, d)$,
`advPCARisk X α δ β ≤ etaTrickJointObj X α δ β η₀ η`. -/
theorem advPCARisk_le_etaTrickJointObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ)
    {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ} (hη : (η₀, η) ∈ posSimplexSplitSet n d) :
    advPCARisk X α δ β ≤ etaTrickJointObj X α δ β η₀ η := by
  rw [advPCARisk_def, etaTrickJointObj_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← l1VecNorm_cons_residual (X i) α β hδ, etaTrickSampleObj_eq_sum_cons]
  exact l1VecNorm_sq_le_sum_sq_div _ (hη i)

/-- Closed-form residual variational update
$\eta_0^{(i)} = |\alpha^\top x_i - \beta^\top x_i| /
(|\alpha^\top x_i - \beta^\top x_i| + \delta \|\beta\|_1)$. -/
def etaOptZero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) : Fin n → ℝ :=
  fun i ↦ |α ⬝ᵥ X i - β ⬝ᵥ X i| / (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β)

@[simp, grind =]
lemma etaOptZero_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (i : Fin n) :
    etaOptZero X α δ β i =
      |α ⬝ᵥ X i - β ⬝ᵥ X i| / (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) := rfl

/-- Closed-form coordinate variational update
$\eta_\ell^{(i)} = \delta |\beta_\ell| /
(|\alpha^\top x_i - \beta^\top x_i| + \delta \|\beta\|_1)$. -/
def etaOptCoord {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun i ℓ ↦ (δ * |β ℓ|) / (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β)

@[simp, grind =]
lemma etaOptCoord_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (i : Fin n) (ℓ : Fin d) :
    etaOptCoord X α δ β i ℓ =
      (δ * |β ℓ|) / (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) := rfl

private lemma cons_etaOpt_eq_etaSimplexOpt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) (i : Fin n) :
    (Fin.cons (etaOptZero X α δ β i) (etaOptCoord X α δ β i) : Fin (d + 1) → ℝ) =
      etaSimplexOpt (Fin.cons (α ⬝ᵥ X i - β ⬝ᵥ X i) (fun ℓ : Fin d ↦ δ * β ℓ)) := by
  ext k; refine Fin.cases ?_ ?_ k
  · rw [Fin.cons_zero, etaOptZero_apply, etaSimplexOpt_apply, Fin.cons_zero,
      l1VecNorm_cons_residual (X i) α β hδ]
  · intro ℓ
    rw [Fin.cons_succ, etaOptCoord_apply, etaSimplexOpt_apply, Fin.cons_succ,
      l1VecNorm_cons_residual (X i) α β hδ, abs_mul, abs_of_nonneg hδ]

/-- **Feasibility of the closed-form $\eta$-updates.** When $\delta > 0$, all sample residuals are
nonzero, and all coordinates of $\beta$ are nonzero,
`(etaOptZero X α δ β, etaOptCoord X α δ β) ∈ posSimplexSplitSet n d`. -/
theorem etaOpt_mem_posSimplexSplitSet {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0) :
    (etaOptZero X α δ β, etaOptCoord X α δ β) ∈ posSimplexSplitSet n d := fun i ↦ by
  rw [cons_etaOpt_eq_etaSimplexOpt X α hδ.le β i]
  exact etaSimplexOpt_mem_posStdSimplex (Nat.succ_pos d)
    (Fin.forall_fin_succ.mpr ⟨sub_ne_zero.mpr (hres i), fun ℓ ↦ mul_ne_zero hδ.ne' (hβ ℓ)⟩)

/-- **Exact attainment of `advPCARisk` at the closed-form $\eta$-updates.** -/
theorem etaTrickJointObj_etaOpt_eq_advPCARisk {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0) :
    etaTrickJointObj X α δ β (etaOptZero X α δ β) (etaOptCoord X α δ β) = advPCARisk X α δ β := by
  rw [etaTrickJointObj_def, advPCARisk_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [etaTrickSampleObj_eq_sum_cons, cons_etaOpt_eq_etaSimplexOpt X α hδ.le β i,
    ← l1VecNorm_cons_residual (X i) α β hδ.le]
  exact sum_sq_div_etaSimplexOpt_eq
    (Fin.forall_fin_succ.mpr ⟨sub_ne_zero.mpr (hres i), fun ℓ ↦ mul_ne_zero hδ.ne' (hβ ℓ)⟩)

/-- **Uniqueness of the closed-form variational minimizer.** When $\delta > 0$, all sample residuals
are nonzero, and all coordinates of $\beta$ are nonzero,
$(\eta_0, \eta) \in \mathrm{posSimplexSplitSet}(n, d)$ attains `advPCARisk X α δ β` if and only if
`η₀ = etaOptZero X α δ β` and `η = etaOptCoord X α δ β`. -/
theorem etaTrickJointObj_eq_advPCARisk_iff {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0)
    {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ} (hη : (η₀, η) ∈ posSimplexSplitSet n d) :
    etaTrickJointObj X α δ β η₀ η = advPCARisk X α δ β ↔
      η₀ = etaOptZero X α δ β ∧ η = etaOptCoord X α δ β := by
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2 ≤
        etaTrickSampleObj (X i) α β δ (η₀ i) (η i) := fun i _ ↦ by
    rw [← l1VecNorm_cons_residual (X i) α β hδ.le, etaTrickSampleObj_eq_sum_cons]
    exact l1VecNorm_sq_le_sum_sq_div _ (hη i)
  rw [etaTrickJointObj_def, advPCARisk_def, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro hall
    have hcons : ∀ i : Fin n, (Fin.cons (η₀ i) (η i) : Fin (d + 1) → ℝ) =
        Fin.cons (etaOptZero X α δ β i) (etaOptCoord X α δ β i) := fun i ↦ by
      have hi := (hall i (Finset.mem_univ i)).symm
      rw [etaTrickSampleObj_eq_sum_cons, ← l1VecNorm_cons_residual (X i) α β hδ.le] at hi
      have hw : ∀ k : Fin (d + 1),
          (Fin.cons (α ⬝ᵥ X i - β ⬝ᵥ X i) (fun ℓ : Fin d ↦ δ * β ℓ) : Fin (d + 1) → ℝ) k ≠ 0 :=
        Fin.forall_fin_succ.mpr ⟨sub_ne_zero.mpr (hres i), fun ℓ ↦ mul_ne_zero hδ.ne' (hβ ℓ)⟩
      rw [cons_etaOpt_eq_etaSimplexOpt X α hδ.le β i]
      exact (sum_sq_div_eq_l1VecNorm_sq_iff hw (hη i)).mp hi
    exact ⟨funext fun i ↦ by simpa using congrFun (hcons i) 0,
      funext fun i ↦ funext fun ℓ ↦ by simpa using congrFun (hcons i) (Fin.succ ℓ)⟩
  · rintro ⟨rfl, rfl⟩ i _
    rw [etaTrickSampleObj_eq_sum_cons, cons_etaOpt_eq_etaSimplexOpt X α hδ.le β i,
      ← l1VecNorm_cons_residual (X i) α β hδ.le]
    exact (sum_sq_div_etaSimplexOpt_eq (Fin.forall_fin_succ.mpr
      ⟨sub_ne_zero.mpr (hres i), fun ℓ ↦ mul_ne_zero hδ.ne' (hβ ℓ)⟩)).symm

/-- Smoothed residual variational update
$\eta_{0,\varepsilon}^{(i)} = (|\alpha^\top x_i - \beta^\top x_i| + \varepsilon) /
(|\alpha^\top x_i - \beta^\top x_i| + \delta \|\beta\|_1 + (d + 1) \varepsilon)$. -/
def etaSmoothZero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (ε : ℝ) : Fin n → ℝ :=
  fun i ↦ (|α ⬝ᵥ X i - β ⬝ᵥ X i| + ε) /
    (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β + ((d + 1 : ℕ) : ℝ) * ε)

@[simp, grind =]
lemma etaSmoothZero_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (ε : ℝ) (i : Fin n) :
    etaSmoothZero X α δ β ε i = (|α ⬝ᵥ X i - β ⬝ᵥ X i| + ε) /
      (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β + ((d + 1 : ℕ) : ℝ) * ε) := rfl

/-- Smoothed coordinate variational update
$\eta_{\ell,\varepsilon}^{(i)} = (\delta |\beta_\ell| + \varepsilon) /
(|\alpha^\top x_i - \beta^\top x_i| + \delta \|\beta\|_1 + (d + 1) \varepsilon)$. -/
def etaSmoothCoord {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (ε : ℝ) : Fin n → Fin d → ℝ :=
  fun i ℓ ↦ (δ * |β ℓ| + ε) /
    (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β + ((d + 1 : ℕ) : ℝ) * ε)

@[simp, grind =]
lemma etaSmoothCoord_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) (ε : ℝ) (i : Fin n) (ℓ : Fin d) :
    etaSmoothCoord X α δ β ε i ℓ = (δ * |β ℓ| + ε) /
      (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β + ((d + 1 : ℕ) : ℝ) * ε) := rfl

private lemma cons_etaSmooth_eq_etaSimplexSmooth {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) (ε : ℝ) (i : Fin n) :
    (Fin.cons (etaSmoothZero X α δ β ε i) (etaSmoothCoord X α δ β ε i) : Fin (d + 1) → ℝ) =
      etaSimplexSmooth (Fin.cons (α ⬝ᵥ X i - β ⬝ᵥ X i) (fun ℓ : Fin d ↦ δ * β ℓ)) ε := by
  ext k; refine Fin.cases ?_ ?_ k
  · rw [Fin.cons_zero, etaSmoothZero_apply, etaSimplexSmooth_apply, Fin.cons_zero,
      l1VecNorm_cons_residual (X i) α β hδ]
  · intro ℓ
    rw [Fin.cons_succ, etaSmoothCoord_apply, etaSimplexSmooth_apply, Fin.cons_succ,
      l1VecNorm_cons_residual (X i) α β hδ, abs_mul, abs_of_nonneg hδ]

/-- **Unconditional feasibility of the $\varepsilon$-smoothed $\eta$-updates** for $\delta \ge 0$
and $\varepsilon > 0$. -/
theorem etaSmooth_mem_posSimplexSplitSet {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (etaSmoothZero X α δ β ε, etaSmoothCoord X α δ β ε) ∈ posSimplexSplitSet n d := fun i ↦ by
  rw [cons_etaSmooth_eq_etaSimplexSmooth X α hδ β ε i]
  exact etaSimplexSmooth_mem_posStdSimplex _ (Nat.succ_pos d) hε

/-- **Quantitative $O(\varepsilon)$ upper bound for the smoothed $\eta$-updates.** -/
theorem etaTrickJointObj_etaSmooth_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    etaTrickJointObj X α δ β (etaSmoothZero X α δ β ε) (etaSmoothCoord X α δ β ε) ≤
      advPCARisk X α δ β +
        ((d + 1 : ℕ) : ℝ) * (∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β)) * ε := by
  rw [etaTrickJointObj_def, advPCARisk_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [etaTrickSampleObj_eq_sum_cons, cons_etaSmooth_eq_etaSimplexSmooth X α hδ β ε i,
    ← l1VecNorm_cons_residual (X i) α β hδ]
  exact sum_sq_div_etaSimplexSmooth_le _ hε

/-- **Exact joint variational infimum for `advPCARisk`.** For $\delta \ge 0$ and arbitrary
$\beta \in \mathbb{R}^d$, the infimum of `etaTrickJointObj X α δ β` over `posSimplexSplitSet n d`
equals `advPCARisk X α δ β`. -/
theorem sInf_etaTrickJointObj_eq_advPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) :
    sInf ((fun p : (Fin n → ℝ) × (Fin n → Fin d → ℝ) ↦
      etaTrickJointObj X α δ β p.1 p.2) '' posSimplexSplitSet n d) = advPCARisk X α δ β := by
  set S : Set ℝ := (fun p : (Fin n → ℝ) × (Fin n → Fin d → ℝ) ↦
    etaTrickJointObj X α δ β p.1 p.2) '' posSimplexSplitSet n d
  have hne : S.Nonempty := (posSimplexSplitSet_nonempty n d).image _
  have hlb : ∀ y ∈ S, advPCARisk X α δ β ≤ y := by
    rintro y ⟨⟨η₀, η⟩, hη, rfl⟩; exact advPCARisk_le_etaTrickJointObj X α hδ β hη
  refine le_antisymm (le_of_forall_pos_lt_add fun t ht ↦ ?_) (le_csInf hne hlb)
  set C : ℝ := ((d + 1 : ℕ) : ℝ) * ∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β)
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg hδ (l1VecNorm_nonneg β)))
  have hden : 0 < C + 1 := by linarith
  let ε : ℝ := t / (C + 1)
  have hε : 0 < ε := div_pos ht hden
  have hmem : etaTrickJointObj X α δ β
      (etaSmoothZero X α δ β ε) (etaSmoothCoord X α δ β ε) ∈ S :=
    ⟨(etaSmoothZero X α δ β ε, etaSmoothCoord X α δ β ε),
      etaSmooth_mem_posSimplexSplitSet X α hδ β hε, rfl⟩
  have herr : C * ε < t := by dsimp [ε]; rw [← mul_div_assoc, div_lt_iff₀ hden]; linarith
  linarith [csInf_le ⟨advPCARisk X α δ β, hlb⟩ hmem, etaTrickJointObj_etaSmooth_le X α hδ β hε]

/-- **Joint variational infimum for `advPCAFixedAColObj`.** For $\delta \ge 0$, the variational
infimum over `posSimplexSplitSet n d` coincides with `advPCAFixedAColObj X α δ β`. -/
theorem sInf_etaTrickJointObj_eq_advPCAFixedAColObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin d → ℝ) :
    sInf ((fun p : (Fin n → ℝ) × (Fin n → Fin d → ℝ) ↦
      etaTrickJointObj X α δ β p.1 p.2) '' posSimplexSplitSet n d) =
        advPCAFixedAColObj X α δ β := by
  rw [sInf_etaTrickJointObj_eq_advPCARisk X α hδ β, advPCAFixedAColObj_eq_advPCARisk]

end Papers.arxiv_2606_03553

end
