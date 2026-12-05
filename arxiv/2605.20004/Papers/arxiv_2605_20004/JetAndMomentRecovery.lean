module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Two-Atom Jet Closure and Compactly Supported Moment Determinacy

This module establishes the algebraic-differential jet closure for two-atom mixtures of smooth
potentials on open subsets of $\mathbb{R}^n$, together with moment determinacy for two-atom
probability measures on $\mathbb{R}$ and for compactly supported Borel probability and finite
measures on $\mathbb{R}^d$.

## Main declarations

* `twoAtomMoment`, `twoAtomVariance`, `twoAtomJetProd`: pointwise moments $m_j$, variance
  $V = m_2 - m_1^2$, and weighted derivative products of a two-atom pair $(q_1, q_2)$.
* `twoAtomJet_quadratic_eq`, `twoAtomJet_two_eq`, `twoAtomJet_partial_mul_eq`: quadratic jet
  identity and explicit variance formula $\partial_i \mu\, \partial_j \mu + \partial_i V\,
  \partial_j V / (4 V)$ on $\{x \in U \mid V(x) > 0\}$.
* `twoAtomJetProd_eqOn_of_moments_eqOn`, `twoAtomJet_eq_of_moments_eqOn`,
  `twoAtomJet_module_eqOn_of_moments_eqOn`: determination of weighted jet products and finite
  scalar or module-valued linear combinations of degree $r \le d$ on $U$ from $m_1, \dots, m_d$.
* `twoAtomMeasure`, `twoAtomMeasure_eq_of_moments_eq`, `twoAtomMeasure_eq_of_integral_pow_eq`:
  two-atom Borel measure $\tau \delta_{a_1} + (1 - \tau) \delta_{a_2}$ and three-moment uniqueness.
* `measure_eq_of_compactSupport_mvMoments_eq`,
  `measure_eq_of_compactSupport_euclideanMoments_eq`: compactly supported multivariate moment
  determinacy on `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

* `\label{lem:two-atom-jet-closure}`: `twoAtomJetProd_eqOn_of_moments_eqOn`,
  `twoAtomJet_eq_of_moments_eqOn`, `twoAtomJet_module_eqOn_of_moments_eqOn`.
* `\label{eq:two-atom-quadratic-jets}`: `twoAtomJet_quadratic_eq`, `twoAtomJet_two_eq`,
  `twoAtomJet_partial_mul_eq`.
* `\label{prop:two-atom-Green-moments}`: `twoAtomMeasure`, `integral_pow_twoAtomMeasure`,
  `twoAtomMeasure_eq_of_moments_eq`, `twoAtomMeasure_eq_of_integral_pow_eq`,
  `twoAtomMeasure_eq_of_forall_moments_eq`.
* `\label{prop:finite-dimensional-Green-model}`: `measure_eq_of_compactSupport_mvMoments_eq`,
  `measure_eq_of_compactSupport_euclideanMoments_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2605_20004

/-! ### Local coordinate-derivative calculus on open sets -/

section LocalCoordinateDeriv

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma contDiffOn_coordinateDeriv (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (α : List (Fin n)) : ContDiffOn ℝ ∞ (TauCeti.coordinateDeriv α f) U := by
  induction α with
  | nil => simpa using hf
  | cons j js ih =>
    intro x hx
    rw [funext fun y ↦ TauCeti.coordinateDeriv_cons j js f y]
    exact (((ih.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt

private lemma coordinateDeriv_add_eqOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (α : List (Fin n)) :
    Set.EqOn (TauCeti.coordinateDeriv α (f + g))
      (TauCeti.coordinateDeriv α f + TauCeti.coordinateDeriv α g) U := by
  induction α with
  | nil => intro x _; simp
  | cons j js ih =>
    intro x hx
    have hev : TauCeti.coordinateDeriv js (f + g) =ᶠ[𝓝 x]
        (TauCeti.coordinateDeriv js f + TauCeti.coordinateDeriv js g) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ih hy
    have hdf := ((contDiffOn_coordinateDeriv hU hf js).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((contDiffOn_coordinateDeriv hU hg js).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [TauCeti.coordinateDeriv_cons, Pi.add_apply, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_cons, hev.fderiv_eq, fderiv_add hdf hdg]
    rfl

private lemma coordinateDeriv_sub_eqOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (α : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    TauCeti.coordinateDeriv α (fun y ↦ f y - g y) x =
      TauCeti.coordinateDeriv α f x - TauCeti.coordinateDeriv α g x := by
  have hneg : ContDiffOn ℝ ∞ (-g) U := hg.neg
  rw [show (fun y ↦ f y - g y) = f + (-g) from funext fun y ↦ sub_eq_add_neg (f y) (g y),
    coordinateDeriv_add_eqOn hU hf hneg α hx, Pi.add_apply, TauCeti.coordinateDeriv_neg,
    Pi.neg_apply, ← sub_eq_add_neg]

private lemma coordinateDeriv_linearComb_eqOn (hU : IsOpen U) (a b : ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (α : List (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    TauCeti.coordinateDeriv α (fun y ↦ a * f y + b * g y) x =
      a * TauCeti.coordinateDeriv α f x + b * TauCeti.coordinateDeriv α g x := by
  have hfa : ContDiffOn ℝ ∞ (a • f) U := hf.const_smul a
  have hgb : ContDiffOn ℝ ∞ (b • g) U := hg.const_smul b
  rw [show (fun y ↦ a * f y + b * g y) = a • f + b • g from rfl,
    coordinateDeriv_add_eqOn hU hfa hgb α hx, Pi.add_apply, TauCeti.coordinateDeriv_const_smul,
    TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma coordinateDeriv_singleton_sq {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    TauCeti.coordinateDeriv [i] (fun y ↦ g y ^ 2) x =
      2 * g x * TauCeti.coordinateDeriv [i] g x := by
  rw [show (fun y ↦ g y ^ 2) = g * g from funext fun y ↦ sq (g y), TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil, (hg.hasFDerivAt.mul hg.hasFDerivAt).fderiv,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change g x * fderiv ℝ g x (EuclideanSpace.single i 1) +
      g x * fderiv ℝ g x (EuclideanSpace.single i 1) =
    2 * g x * fderiv ℝ g x (EuclideanSpace.single i 1)
  ring

end LocalCoordinateDeriv

/-! ### Two-atom moments, variance, and weighted jet products -/

section TwoAtomDefs

variable {n : ℕ}

/-- Pointwise $j$-th moment $m_j(x) = \tau\, q_1(x)^j + (1 - \tau)\, q_2(x)^j$ of a two-atom
potential pair $(q_1, q_2)$ with weight $\tau \in \mathbb{R}$. -/
def twoAtomMoment (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  τ * q₁ x ^ j + (1 - τ) * q₂ x ^ j

theorem twoAtomMoment_def (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomMoment τ q₁ q₂ j x = τ * q₁ x ^ j + (1 - τ) * q₂ x ^ j := by rfl

@[simp]
theorem twoAtomMoment_zero (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : twoAtomMoment τ q₁ q₂ 0 x = 1 := by
  rw [twoAtomMoment_def]; ring

@[simp]
theorem twoAtomMoment_one (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : twoAtomMoment τ q₁ q₂ 1 x = τ * q₁ x + (1 - τ) * q₂ x := by
  rw [twoAtomMoment_def, pow_one, pow_one]

theorem twoAtomMoment_same (τ : ℝ) (q : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : twoAtomMoment τ q q j x = q x ^ j := by
  rw [twoAtomMoment_def]; ring

theorem twoAtomMoment_symm (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomMoment (1 - τ) q₂ q₁ j x = twoAtomMoment τ q₁ q₂ j x := by
  rw [twoAtomMoment_def, twoAtomMoment_def]; ring

/-- Pointwise variance $V(x) = m_2(x) - m_1(x)^2$ of a two-atom potential pair $(q_1, q_2)$
with weight $\tau \in \mathbb{R}$. -/
def twoAtomVariance (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  twoAtomMoment τ q₁ q₂ 2 x - (twoAtomMoment τ q₁ q₂ 1 x) ^ 2

theorem twoAtomVariance_def (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomVariance τ q₁ q₂ x = twoAtomMoment τ q₁ q₂ 2 x - (twoAtomMoment τ q₁ q₂ 1 x) ^ 2 := by
  rfl

/-- Algebraic factorization $V(x) = \tau (1 - \tau) (q_1(x) - q_2(x))^2$ of the two-atom
variance. -/
theorem twoAtomVariance_eq_mul_sq (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomVariance τ q₁ q₂ x = τ * (1 - τ) * (q₁ x - q₂ x) ^ 2 := by
  rw [twoAtomVariance_def, twoAtomMoment_def, twoAtomMoment_def]; ring

theorem twoAtomVariance_nonneg {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ twoAtomVariance τ q₁ q₂ x := by
  rw [twoAtomVariance_eq_mul_sq]
  exact mul_nonneg (mul_nonneg hτ₀ (sub_nonneg.mpr hτ₁)) (sq_nonneg _)

/-- For $0 < \tau < 1$, the two-atom variance vanishes at $x$ if and only if $q_1(x) = q_2(x)$. -/
theorem twoAtomVariance_eq_zero_iff {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomVariance τ q₁ q₂ x = 0 ↔ q₁ x = q₂ x := by
  rw [twoAtomVariance_eq_mul_sq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_right (mul_pos hτ₀ (sub_pos.mpr hτ₁)).ne'

/-- For $0 < \tau < 1$, the two-atom variance is strictly positive at $x$ if and only if
$q_1(x) \ne q_2(x)$. -/
theorem twoAtomVariance_pos_iff {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < twoAtomVariance τ q₁ q₂ x ↔ q₁ x ≠ q₂ x := by
  rw [lt_iff_le_and_ne, and_iff_right (twoAtomVariance_nonneg hτ₀.le hτ₁.le q₁ q₂ x), ne_comm,
    Ne, twoAtomVariance_eq_zero_iff hτ₀ hτ₁ q₁ q₂ x]

private lemma twoAtom_eq_of_mean_and_diff {τ a₁ a₂ b₁ b₂ : ℝ}
    (h1 : τ * a₁ + (1 - τ) * a₂ = τ * b₁ + (1 - τ) * b₂) (hd : a₁ - a₂ = b₁ - b₂) :
    a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨by calc a₁ = (τ * a₁ + (1 - τ) * a₂) + (1 - τ) * (a₁ - a₂) := by ring
     _ = (τ * b₁ + (1 - τ) * b₂) + (1 - τ) * (b₁ - b₂) := by rw [h1, hd]
     _ = b₁ := by ring,
   by calc a₂ = (τ * a₁ + (1 - τ) * a₂) - τ * (a₁ - a₂) := by ring
     _ = (τ * b₁ + (1 - τ) * b₂) - τ * (b₁ - b₂) := by rw [h1, hd]
     _ = b₂ := by ring⟩

private lemma twoAtom_eq_or_swap_of_moments_three {τ a₁ a₂ b₁ b₂ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (h1 : τ * a₁ + (1 - τ) * a₂ = τ * b₁ + (1 - τ) * b₂)
    (h2 : τ * a₁ ^ 2 + (1 - τ) * a₂ ^ 2 = τ * b₁ ^ 2 + (1 - τ) * b₂ ^ 2)
    (h3 : τ * a₁ ^ 3 + (1 - τ) * a₂ ^ 3 = τ * b₁ ^ 3 + (1 - τ) * b₂ ^ 3) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (τ = 1 / 2 ∧ a₁ = b₂ ∧ a₂ = b₁) := by
  have hc_pos : 0 < τ * (1 - τ) := mul_pos hτ₀ (sub_pos.mpr hτ₁)
  have hvar : τ * (1 - τ) * (a₁ - a₂) ^ 2 = τ * (1 - τ) * (b₁ - b₂) ^ 2 := by
    calc τ * (1 - τ) * (a₁ - a₂) ^ 2
        = (τ * a₁ ^ 2 + (1 - τ) * a₂ ^ 2) - (τ * a₁ + (1 - τ) * a₂) ^ 2 := by ring
      _ = (τ * b₁ ^ 2 + (1 - τ) * b₂ ^ 2) - (τ * b₁ + (1 - τ) * b₂) ^ 2 := by rw [h1, h2]
      _ = τ * (1 - τ) * (b₁ - b₂) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc_pos.ne' hvar) with hsame | hopp
  · exact Or.inl (twoAtom_eq_of_mean_and_diff h1 hsame)
  · by_cases hδ : b₁ - b₂ = 0
    · exact Or.inl (twoAtom_eq_of_mean_and_diff h1 (by rw [hopp, hδ, neg_zero]))
    · by_cases hτ_half : τ = 1 / 2
      · subst hτ_half
        exact Or.inr ⟨rfl, twoAtom_eq_of_mean_and_diff (τ := 1 / 2) (by linarith) (by linarith)⟩
      · exfalso
        have hc₃ : τ * (1 - τ) * (1 - 2 * τ) * (a₁ - a₂) ^ 3 =
            τ * (1 - τ) * (1 - 2 * τ) * (b₁ - b₂) ^ 3 := by
          calc τ * (1 - τ) * (1 - 2 * τ) * (a₁ - a₂) ^ 3
              = (τ * a₁ ^ 3 + (1 - τ) * a₂ ^ 3) -
                  3 * (τ * a₁ + (1 - τ) * a₂) * (τ * a₁ ^ 2 + (1 - τ) * a₂ ^ 2) +
                  2 * (τ * a₁ + (1 - τ) * a₂) ^ 3 := by ring
            _ = (τ * b₁ ^ 3 + (1 - τ) * b₂ ^ 3) -
                  3 * (τ * b₁ + (1 - τ) * b₂) * (τ * b₁ ^ 2 + (1 - τ) * b₂ ^ 2) +
                  2 * (τ * b₁ + (1 - τ) * b₂) ^ 3 := by rw [h1, h2, h3]
            _ = τ * (1 - τ) * (1 - 2 * τ) * (b₁ - b₂) ^ 3 := by ring
        have hcube : (a₁ - a₂) ^ 3 = (b₁ - b₂) ^ 3 :=
          mul_left_cancel₀ (mul_ne_zero hc_pos.ne' (fun h0 ↦ hτ_half (by linarith))) hc₃
        rw [hopp] at hcube
        exact mul_ne_zero two_ne_zero (pow_ne_zero 3 hδ)
          (by linarith [show (-(b₁ - b₂)) ^ 3 = -((b₁ - b₂) ^ 3) by ring])

/-- Weighted product of iterated coordinate derivatives
$\tau \prod_{\nu=1}^r \partial^{\alpha_\nu} q_1(x) +
(1 - \tau) \prod_{\nu=1}^r \partial^{\alpha_\nu} q_2(x)$ of a two-atom potential pair. -/
noncomputable def twoAtomJetProd (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℕ}
    (α : Fin r → List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  τ * (∏ ν : Fin r, TauCeti.coordinateDeriv (α ν) q₁ x) +
    (1 - τ) * (∏ ν : Fin r, TauCeti.coordinateDeriv (α ν) q₂ x)

theorem twoAtomJetProd_def (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℕ}
    (α : Fin r → List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomJetProd τ q₁ q₂ α x =
      τ * (∏ ν : Fin r, TauCeti.coordinateDeriv (α ν) q₁ x) +
        (1 - τ) * (∏ ν : Fin r, TauCeti.coordinateDeriv (α ν) q₂ x) := by rfl

@[simp]
theorem twoAtomJetProd_zero (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : Fin 0 → List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomJetProd τ q₁ q₂ α x = 1 := by
  rw [twoAtomJetProd_def, Fin.prod_univ_zero, Fin.prod_univ_zero]; ring

theorem twoAtomJetProd_same (τ : ℝ) (q : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℕ}
    (α : Fin r → List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomJetProd τ q q α x = ∏ ν : Fin r, TauCeti.coordinateDeriv (α ν) q x := by
  rw [twoAtomJetProd_def]; ring

theorem twoAtomJetProd_symm (τ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℕ}
    (α : Fin r → List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    twoAtomJetProd (1 - τ) q₂ q₁ α x = twoAtomJetProd τ q₁ q₂ α x := by
  rw [twoAtomJetProd_def, twoAtomJetProd_def]; ring

/-- Smoothness of two-atom moments on an open set. -/
theorem contDiffOn_twoAtomMoment {U : Set (EuclideanSpace ℝ (Fin n))} (τ : ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hq₁ : ContDiffOn ℝ ∞ q₁ U)
    (hq₂ : ContDiffOn ℝ ∞ q₂ U) (j : ℕ) : ContDiffOn ℝ ∞ (twoAtomMoment τ q₁ q₂ j) U :=
  ((hq₁.pow j).const_smul τ).add ((hq₂.pow j).const_smul (1 - τ))

/-- Smoothness of weighted two-atom jet products on an open set. -/
theorem contDiffOn_twoAtomJetProd {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (τ : ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hq₁ : ContDiffOn ℝ ∞ q₁ U)
    (hq₂ : ContDiffOn ℝ ∞ q₂ U) {r : ℕ} (α : Fin r → List (Fin n)) :
    ContDiffOn ℝ ∞ (twoAtomJetProd τ q₁ q₂ α) U :=
  ((contDiffOn_prod fun ν _ ↦ contDiffOn_coordinateDeriv hU hq₁ (α ν)).const_smul τ).add
    ((contDiffOn_prod fun ν _ ↦ contDiffOn_coordinateDeriv hU hq₂ (α ν)).const_smul (1 - τ))

end TwoAtomDefs

/-! ### Quadratic jet identity and two-atom jet closure -/

section TwoAtomJetClosure

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {q₁ q₂ qt₁ qt₂ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Quadratic two-atom jet decomposition: for smooth $q_1, q_2$ on an open set $U \subseteq
\mathbb{R}^n$, weight $\tau \in \mathbb{R}$, mean $\mu = m_1$, difference $\delta = q_1 - q_2$,
and arbitrary multi-indices $\alpha, \beta$, one has
$\tau (\partial^\alpha q_1)(\partial^\beta q_1) + (1 - \tau)(\partial^\alpha q_2)
(\partial^\beta q_2) = (\partial^\alpha \mu)(\partial^\beta \mu) + \tau(1 - \tau)
(\partial^\alpha \delta)(\partial^\beta \delta)$ on $U$. -/
theorem twoAtomJet_quadratic_eq (hU : IsOpen U) (τ : ℝ) (hq₁ : ContDiffOn ℝ ∞ q₁ U)
    (hq₂ : ContDiffOn ℝ ∞ q₂ U) (α β : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    τ * (TauCeti.coordinateDeriv α q₁ x * TauCeti.coordinateDeriv β q₁ x) +
        (1 - τ) * (TauCeti.coordinateDeriv α q₂ x * TauCeti.coordinateDeriv β q₂ x) =
      TauCeti.coordinateDeriv α (twoAtomMoment τ q₁ q₂ 1) x *
          TauCeti.coordinateDeriv β (twoAtomMoment τ q₁ q₂ 1) x +
        τ * (1 - τ) * (TauCeti.coordinateDeriv α (fun y ↦ q₁ y - q₂ y) x *
          TauCeti.coordinateDeriv β (fun y ↦ q₁ y - q₂ y) x) := by
  rw [show twoAtomMoment τ q₁ q₂ 1 = fun y ↦ τ * q₁ y + (1 - τ) * q₂ y from
      funext (twoAtomMoment_one τ q₁ q₂),
    coordinateDeriv_linearComb_eqOn hU τ (1 - τ) hq₁ hq₂ α hx,
    coordinateDeriv_linearComb_eqOn hU τ (1 - τ) hq₁ hq₂ β hx,
    coordinateDeriv_sub_eqOn hU hq₁ hq₂ α hx, coordinateDeriv_sub_eqOn hU hq₁ hq₂ β hx]
  ring

/-- Degree-two `twoAtomJetProd` formulation of the quadratic two-atom jet identity on an open set
$U \subseteq \mathbb{R}^n$. -/
theorem twoAtomJet_two_eq (hU : IsOpen U) (τ : ℝ) (hq₁ : ContDiffOn ℝ ∞ q₁ U)
    (hq₂ : ContDiffOn ℝ ∞ q₂ U) (α : Fin 2 → List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    twoAtomJetProd τ q₁ q₂ α x =
      TauCeti.coordinateDeriv (α 0) (twoAtomMoment τ q₁ q₂ 1) x *
          TauCeti.coordinateDeriv (α 1) (twoAtomMoment τ q₁ q₂ 1) x +
        τ * (1 - τ) * (TauCeti.coordinateDeriv (α 0) (fun y ↦ q₁ y - q₂ y) x *
          TauCeti.coordinateDeriv (α 1) (fun y ↦ q₁ y - q₂ y) x) := by
  rw [twoAtomJetProd_def, Fin.prod_univ_two, Fin.prod_univ_two]
  exact twoAtomJet_quadratic_eq hU τ hq₁ hq₂ (α 0) (α 1) hx

/-- Explicit first-order variance formula on $\{x \in U \mid V(x) > 0\}$: for $\mu = m_1$ and
$V = m_2 - \mu^2$, one has $\tau (\partial_i q_1)(\partial_j q_1) + (1 - \tau)(\partial_i q_2)
(\partial_j q_2) = \partial_i \mu\, \partial_j \mu + \partial_i V\, \partial_j V / (4 V)$ at
every point $x \in U$ where $V(x) > 0$. -/
theorem twoAtomJet_partial_mul_eq (hU : IsOpen U) (τ : ℝ) (hq₁ : ContDiffOn ℝ ∞ q₁ U)
    (hq₂ : ContDiffOn ℝ ∞ q₂ U) (i j : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hV : 0 < twoAtomMoment τ q₁ q₂ 2 x - (twoAtomMoment τ q₁ q₂ 1 x) ^ 2) :
    let μ := twoAtomMoment τ q₁ q₂ 1
    let V := fun y ↦ twoAtomMoment τ q₁ q₂ 2 y - (μ y) ^ 2
    τ * (TauCeti.coordinateDeriv [i] q₁ x * TauCeti.coordinateDeriv [j] q₁ x) +
        (1 - τ) * (TauCeti.coordinateDeriv [i] q₂ x * TauCeti.coordinateDeriv [j] q₂ x) =
      TauCeti.coordinateDeriv [i] μ x * TauCeti.coordinateDeriv [j] μ x +
        TauCeti.coordinateDeriv [i] V x * TauCeti.coordinateDeriv [j] V x / (4 * V x) := by
  intro μ V
  have hV_eq : V = (τ * (1 - τ)) • fun y ↦ (q₁ y - q₂ y) ^ 2 :=
    funext fun y ↦ twoAtomVariance_eq_mul_sq τ q₁ q₂ y
  have hδ_diff : DifferentiableAt ℝ (fun y ↦ q₁ y - q₂ y) x :=
    ((hq₁.sub hq₂).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hV_deriv (k : Fin n) : TauCeti.coordinateDeriv [k] V x =
      2 * (τ * (1 - τ)) * (q₁ x - q₂ x) *
        TauCeti.coordinateDeriv [k] (fun y ↦ q₁ y - q₂ y) x := by
    rw [hV_eq, TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
      coordinateDeriv_singleton_sq hδ_diff k]
    ring
  have hV_ne : 4 * V x ≠ 0 := mul_ne_zero (by norm_num) hV.ne'
  have hquot : τ * (1 - τ) * (TauCeti.coordinateDeriv [i] (fun y ↦ q₁ y - q₂ y) x *
        TauCeti.coordinateDeriv [j] (fun y ↦ q₁ y - q₂ y) x) =
      TauCeti.coordinateDeriv [i] V x * TauCeti.coordinateDeriv [j] V x / (4 * V x) := by
    rw [eq_div_iff hV_ne, hV_deriv i, hV_deriv j, show V x = _ from twoAtomVariance_eq_mul_sq ..]
    ring
  rw [twoAtomJet_quadratic_eq hU τ hq₁ hq₂ [i] [j] hx, hquot]

private lemma sign_const_on_preconnected {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsPreconnected B) {δ δt : EuclideanSpace ℝ (Fin n) → ℝ} (hδ : ContinuousOn δ B)
    (hδt : ContinuousOn δt B) (hnz : ∀ y ∈ B, δ y ≠ 0) (hsq : ∀ y ∈ B, δ y ^ 2 = δt y ^ 2) :
    (∀ y ∈ B, δ y = δt y) ∨ (∀ y ∈ B, δ y = -δt y) := by
  by_contra hnot; push Not at hnot
  obtain ⟨⟨y₁, hy₁, hne₁⟩, ⟨y₂, hy₂, hne₂⟩⟩ := hnot
  have hor (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ B) : δ y = δt y ∨ δ y = -δt y :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq y hy)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ δt y / δ y
  have hS : IsPreconnected (g '' B) := hB.image g (hδt.div hδ hnz)
  have hg_pos {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ B) (hp : δ y = δt y) : 0 < g y := by
    change 0 < δt y / δ y; rw [← hp, div_self (hnz y hy)]; exact zero_lt_one
  have hg_neg {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ B) (hn : δ y = -δt y) : g y < 0 := by
    change δt y / δ y < 0
    rw [(div_eq_iff (hnz y hy)).mpr (by linarith : δt y = -1 * δ y)]; norm_num
  have hsub : g '' B ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
    rintro _ ⟨y, hy, rfl⟩; exact (hor y hy).imp (hg_pos hy) (hg_neg hy)
  obtain ⟨z, -, hz_gt, hz_lt⟩ := hS _ _ isOpen_Ioi isOpen_Iio hsub
    ⟨g y₂, ⟨y₂, hy₂, rfl⟩, hg_pos hy₂ ((hor y₂ hy₂).resolve_right hne₂)⟩
    ⟨g y₁, ⟨y₁, hy₁, rfl⟩, hg_neg hy₁ ((hor y₁ hy₁).resolve_left hne₁)⟩
  exact lt_asymm hz_gt hz_lt

private lemma twoAtomJetProd_congr_of_eventuallyEq {τ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : q₁ =ᶠ[𝓝 x] qt₁) (h₂ : q₂ =ᶠ[𝓝 x] qt₂) {r : ℕ} (α : Fin r → List (Fin n)) :
    twoAtomJetProd τ q₁ q₂ α x = twoAtomJetProd τ qt₁ qt₂ α x := by
  rw [twoAtomJetProd_def, twoAtomJetProd_def]; congr 2
  · exact Finset.prod_congr rfl fun ν _ ↦ (h₁.coordinateDeriv (α ν)).eq_of_nhds
  · exact Finset.prod_congr rfl fun ν _ ↦ (h₂.coordinateDeriv (α ν)).eq_of_nhds

/-- **Two-atom jet closure** (monomial form): if $0 < \tau < 1$ and two smooth potential pairs
$(q_1, q_2)$ and $(\tilde q_1, \tilde q_2)$ on an open set $U \subseteq \mathbb{R}^n$ have equal
moments $m_j$ on $U$ for $1 \le j \le d$, then every weighted derivative product
$\tau \prod_{\nu=1}^r \partial^{\alpha_\nu} q_1 + (1 - \tau) \prod_{\nu=1}^r \partial^{\alpha_\nu}
q_2$ with $r \le d$ agrees on $U$ for the two pairs. -/
theorem twoAtomJetProd_eqOn_of_moments_eqOn (hU : IsOpen U) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hq₁ : ContDiffOn ℝ ∞ q₁ U) (hq₂ : ContDiffOn ℝ ∞ q₂ U) (hqt₁ : ContDiffOn ℝ ∞ qt₁ U)
    (hqt₂ : ContDiffOn ℝ ∞ qt₂ U) {d r : ℕ} (hr : r ≤ d) (α : Fin r → List (Fin n))
    (hm : ∀ j, 1 ≤ j → j ≤ d → Set.EqOn (twoAtomMoment τ q₁ q₂ j) (twoAtomMoment τ qt₁ qt₂ j) U) :
    Set.EqOn (twoAtomJetProd τ q₁ q₂ α) (twoAtomJetProd τ qt₁ qt₂ α) U := by
  rcases r with _ | r'
  · intro x _; rw [twoAtomJetProd_zero, twoAtomJetProd_zero]
  rcases r' with _ | r''
  · intro x hx
    have hev : twoAtomMoment τ q₁ q₂ 1 =ᶠ[𝓝 x] twoAtomMoment τ qt₁ qt₂ 1 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ hm 1 le_rfl hr hy
    have h_one (p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ)
        (hp₁ : ContDiffOn ℝ ∞ p₁ U) (hp₂ : ContDiffOn ℝ ∞ p₂ U) :
        twoAtomJetProd τ p₁ p₂ α x =
          TauCeti.coordinateDeriv (α 0) (twoAtomMoment τ p₁ p₂ 1) x := by
      rw [twoAtomJetProd_def, Fin.prod_univ_one, Fin.prod_univ_one,
        show twoAtomMoment τ p₁ p₂ 1 = fun y ↦ τ * p₁ y + (1 - τ) * p₂ y from
          funext (twoAtomMoment_one τ p₁ p₂),
        coordinateDeriv_linearComb_eqOn hU τ (1 - τ) hp₁ hp₂ (α 0) hx]
    rw [h_one q₁ q₂ hq₁ hq₂, h_one qt₁ qt₂ hqt₁ hqt₂, (hev.coordinateDeriv (α 0)).eq_of_nhds]
  · have hm₁ := hm 1 (by omega) (by omega)
    have hm₂ := hm 2 (by omega) (by omega)
    have hV_eq : ∀ y ∈ U, twoAtomVariance τ q₁ q₂ y = twoAtomVariance τ qt₁ qt₂ y := fun y hy ↦ by
      rw [twoAtomVariance_def, twoAtomVariance_def, hm₁ hy, hm₂ hy]
    have hδ_sq : ∀ y ∈ U, (q₁ y - q₂ y) ^ 2 = (qt₁ y - qt₂ y) ^ 2 := fun y hy ↦ by
      have h := hV_eq y hy
      rw [twoAtomVariance_eq_mul_sq, twoAtomVariance_eq_mul_sq] at h
      exact mul_left_cancel₀ (mul_pos hτ₀ (sub_pos.mpr hτ₁)).ne' h
    let Z : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ U | twoAtomVariance τ q₁ q₂ y = 0}
    have h_intZ : ∀ x₀ ∈ interior Z,
        twoAtomJetProd τ q₁ q₂ α x₀ = twoAtomJetProd τ qt₁ qt₂ α x₀ := by
      intro x₀ hx₀
      have hpair : ∀ᶠ y in 𝓝 x₀, q₁ y = qt₁ y ∧ q₂ y = qt₂ y := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hx₀] with y ⟨hyU, hyV⟩
        have hq_eq := (twoAtomVariance_eq_zero_iff hτ₀ hτ₁ q₁ q₂ y).mp hyV
        have hqt_eq := (twoAtomVariance_eq_zero_iff hτ₀ hτ₁ qt₁ qt₂ y).mp
          ((hV_eq y hyU).symm.trans hyV)
        exact twoAtom_eq_of_mean_and_diff (by simpa [twoAtomMoment_one] using hm₁ hyU)
          (by rw [hq_eq, hqt_eq, sub_self, sub_self])
      exact twoAtomJetProd_congr_of_eventuallyEq (hpair.mono fun _ h ↦ h.1)
        (hpair.mono fun _ h ↦ h.2) α
    have hV_cont : ContinuousOn (twoAtomVariance τ q₁ q₂) U :=
      ((contDiffOn_twoAtomMoment τ hq₁ hq₂ 2).sub
        ((contDiffOn_twoAtomMoment τ hq₁ hq₂ 1).pow 2)).continuousOn
    have h_posV : ∀ x₀ ∈ U, 0 < twoAtomVariance τ q₁ q₂ x₀ →
        twoAtomJetProd τ q₁ q₂ α x₀ = twoAtomJetProd τ qt₁ qt₂ α x₀ := by
      intro x₀ hx₀U hx₀V
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx₀U)
        ((hV_cont.continuousAt (hU.mem_nhds hx₀U)).eventually (isOpen_Ioi.mem_nhds hx₀V)))
      let B := Metric.ball x₀ ε
      have hB_nhds : B ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hε
      have hB_U : B ⊆ U := fun y hy ↦ (hball hy).1
      have hδ_nz : ∀ y ∈ B, q₁ y - q₂ y ≠ 0 := fun y hy ↦
        sub_ne_zero.mpr ((twoAtomVariance_pos_iff hτ₀ hτ₁ q₁ q₂ y).mp (hball hy).2)
      rcases sign_const_on_preconnected (convex_ball x₀ ε).isPreconnected
          ((hq₁.sub hq₂).continuousOn.mono hB_U) ((hqt₁.sub hqt₂).continuousOn.mono hB_U)
          hδ_nz (fun y hy ↦ hδ_sq y (hB_U hy)) with hsame | hopp
      · have hpair : ∀ᶠ y in 𝓝 x₀, q₁ y = qt₁ y ∧ q₂ y = qt₂ y := by
          filter_upwards [hB_nhds] with y hy using
            twoAtom_eq_of_mean_and_diff (by simpa [twoAtomMoment_one] using hm₁ (hB_U hy))
              (hsame y hy)
        exact twoAtomJetProd_congr_of_eventuallyEq (hpair.mono fun _ h ↦ h.1)
          (hpair.mono fun _ h ↦ h.2) α
      · rcases r'' with _ | r₃
        · have hμ_ev : twoAtomMoment τ q₁ q₂ 1 =ᶠ[𝓝 x₀] twoAtomMoment τ qt₁ qt₂ 1 :=
            Filter.eventuallyEq_of_mem (hU.mem_nhds hx₀U) fun y hy ↦ hm₁ hy
          have hδ_ev : (fun y ↦ q₁ y - q₂ y) =ᶠ[𝓝 x₀] -(fun y ↦ qt₁ y - qt₂ y) :=
            Filter.eventuallyEq_of_mem hB_nhds fun y hy ↦ hopp y hy
          rw [twoAtomJet_two_eq hU τ hq₁ hq₂ α hx₀U, twoAtomJet_two_eq hU τ hqt₁ hqt₂ α hx₀U]
          have hδ₀ : TauCeti.coordinateDeriv (α 0) (fun y ↦ q₁ y - q₂ y) x₀ =
              -TauCeti.coordinateDeriv (α 0) (fun y ↦ qt₁ y - qt₂ y) x₀ := by
            simpa using (hδ_ev.coordinateDeriv (α 0)).eq_of_nhds
          have hδ₁ : TauCeti.coordinateDeriv (α 1) (fun y ↦ q₁ y - q₂ y) x₀ =
              -TauCeti.coordinateDeriv (α 1) (fun y ↦ qt₁ y - qt₂ y) x₀ := by
            simpa using (hδ_ev.coordinateDeriv (α 1)).eq_of_nhds
          rw [(hμ_ev.coordinateDeriv (α 0)).eq_of_nhds,
            (hμ_ev.coordinateDeriv (α 1)).eq_of_nhds, hδ₀, hδ₁, neg_mul_neg]
        · rcases twoAtom_eq_or_swap_of_moments_three hτ₀ hτ₁
              (by simpa [twoAtomMoment_one] using hm₁ hx₀U)
              (by simpa [twoAtomMoment_def] using hm₂ hx₀U)
              (by simpa [twoAtomMoment_def] using hm 3 (by omega) (by omega) hx₀U) with
            ⟨heq₁, heq₂⟩ | ⟨rfl, -, -⟩
          · exfalso
            have hopp₀ := hopp x₀ (Metric.mem_ball_self hε)
            rw [heq₁, heq₂] at hopp₀
            exact hδ_nz x₀ (Metric.mem_ball_self hε) (by rw [heq₁, heq₂]; linarith)
          · have hswap : ∀ᶠ y in 𝓝 x₀, q₁ y = qt₂ y ∧ q₂ y = qt₁ y := by
              filter_upwards [hB_nhds] with y hy
              have hm₁_y := hm₁ (hB_U hy); simp only [twoAtomMoment_one] at hm₁_y
              exact twoAtom_eq_of_mean_and_diff (τ := 1 / 2) (by linarith) (by linarith [hopp y hy])
            rw [twoAtomJetProd_congr_of_eventuallyEq (hswap.mono fun _ h ↦ h.1)
              (hswap.mono fun _ h ↦ h.2) α]
            have hsym := twoAtomJetProd_symm (1 / 2 : ℝ) qt₁ qt₂ α x₀
            norm_num at hsym ⊢; exact hsym
    intro x hx
    by_contra hne
    have hF₁ := (contDiffOn_twoAtomJetProd hU τ hq₁ hq₂ α).continuousOn.continuousAt
      (hU.mem_nhds hx)
    have hF₂ := (contDiffOn_twoAtomJetProd hU τ hqt₁ hqt₂ α).continuousOn.continuousAt
      (hU.mem_nhds hx)
    let W : Set (EuclideanSpace ℝ (Fin n)) :=
      {y ∈ U | twoAtomJetProd τ q₁ q₂ α y ≠ twoAtomJetProd τ qt₁ qt₂ α y}
    have hW_nhds : W ∈ 𝓝 x := Filter.inter_mem (hU.mem_nhds hx)
      (((hF₁.sub hF₂).eventually_ne (sub_ne_zero.mpr hne)).mono fun _ hy ↦ sub_ne_zero.mp hy)
    by_cases hWZ : W ⊆ Z
    · exact hne (h_intZ x (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hW_nhds hWZ)))
    · obtain ⟨y, ⟨hyU, hy_ne⟩, hy_notZ⟩ := Set.not_subset.mp hWZ
      exact hy_ne (h_posV y hyU (lt_of_le_of_ne (twoAtomVariance_nonneg hτ₀.le hτ₁.le q₁ q₂ y)
        (Ne.symm fun h0 ↦ hy_notZ ⟨hyU, h0⟩)))

/-- **Two-atom jet closure** ($\mathbb{R}$-module coefficient form, covering $\mathbb{C}$-valued
symbolic polynomials): for any $\mathbb{R}$-module $M$ and $0 < \tau < 1$, equality of the
moments $m_1, \dots, m_d$ on an open set $U$ determines every finite $M$-valued linear
combination of weighted derivative products of degree at most $d$ on $U$. -/
theorem twoAtomJet_module_eqOn_of_moments_eqOn {ι M : Type*} [AddCommMonoid M] [Module ℝ M]
    (s : Finset ι) (hU : IsOpen U) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hq₁ : ContDiffOn ℝ ∞ q₁ U) (hq₂ : ContDiffOn ℝ ∞ q₂ U) (hqt₁ : ContDiffOn ℝ ∞ qt₁ U)
    (hqt₂ : ContDiffOn ℝ ∞ qt₂ U) {d : ℕ} (c : ι → EuclideanSpace ℝ (Fin n) → M) (r : ι → ℕ)
    (hr : ∀ i ∈ s, r i ≤ d) (α : (i : ι) → Fin (r i) → List (Fin n))
    (hm : ∀ j, 1 ≤ j → j ≤ d → Set.EqOn (twoAtomMoment τ q₁ q₂ j) (twoAtomMoment τ qt₁ qt₂ j) U) :
    Set.EqOn
      (fun x ↦ τ • ∑ i ∈ s, (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) q₁ x) • c i x +
        (1 - τ) • ∑ i ∈ s, (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) q₂ x) • c i x)
      (fun x ↦ τ • ∑ i ∈ s, (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) qt₁ x) • c i x +
        (1 - τ) • ∑ i ∈ s, (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) qt₂ x) • c i x)
      U := by
  intro x hx
  have hrew (p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
      τ • (∑ i ∈ s, (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) p₁ x) • c i x) +
          (1 - τ) • (∑ i ∈ s, (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) p₂ x) • c i x) =
        ∑ i ∈ s, twoAtomJetProd τ p₁ p₂ (α i) x • c i x := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [twoAtomJetProd_def, add_smul, mul_smul, mul_smul]
  dsimp only; rw [hrew q₁ q₂, hrew qt₁ qt₂]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [twoAtomJetProd_eqOn_of_moments_eqOn hU hτ₀ hτ₁ hq₁ hq₂ hqt₁ hqt₂ (hr i hi) (α i) hm hx]

/-- **Two-atom jet closure** (finite real linear combination form): for $0 < \tau < 1$, equality
of the pointwise moments $m_1, \dots, m_d$ on an open set $U \subseteq \mathbb{R}^n$ determines
every finite linear combination of weighted derivative products of degree at most $d$ on $U$. -/
theorem twoAtomJet_eq_of_moments_eqOn {ι : Type*} (s : Finset ι) (hU : IsOpen U) {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hq₁ : ContDiffOn ℝ ∞ q₁ U) (hq₂ : ContDiffOn ℝ ∞ q₂ U)
    (hqt₁ : ContDiffOn ℝ ∞ qt₁ U) (hqt₂ : ContDiffOn ℝ ∞ qt₂ U) {d : ℕ}
    (c : ι → EuclideanSpace ℝ (Fin n) → ℝ) (r : ι → ℕ) (hr : ∀ i ∈ s, r i ≤ d)
    (α : (i : ι) → Fin (r i) → List (Fin n))
    (hm : ∀ j, 1 ≤ j → j ≤ d → Set.EqOn (twoAtomMoment τ q₁ q₂ j) (twoAtomMoment τ qt₁ qt₂ j) U) :
    Set.EqOn
      (fun x ↦ τ * ∑ i ∈ s, c i x * (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) q₁ x) +
        (1 - τ) * ∑ i ∈ s, c i x * (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) q₂ x))
      (fun x ↦ τ * ∑ i ∈ s, c i x * (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) qt₁ x) +
        (1 - τ) * ∑ i ∈ s, c i x * (∏ ν : Fin (r i), TauCeti.coordinateDeriv (α i ν) qt₂ x))
      U := fun _ hx ↦ by
  simpa only [smul_eq_mul, mul_comm (c _ _)] using
    twoAtomJet_module_eqOn_of_moments_eqOn s hU hτ₀ hτ₁ hq₁ hq₂ hqt₁ hqt₂ c r hr α hm hx

end TwoAtomJetClosure

/-! ### Pointwise two-atom probability measure determinacy from moments -/

section TwoAtomMeasure

/-- Weighted two-atom Borel measure $\tau \delta_{a_1} + (1 - \tau) \delta_{a_2}$ on
$\mathbb{R}$. -/
noncomputable def twoAtomMeasure (τ a₁ a₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal τ • Measure.dirac a₁ + ENNReal.ofReal (1 - τ) • Measure.dirac a₂

theorem twoAtomMeasure_def (τ a₁ a₂ : ℝ) :
    twoAtomMeasure τ a₁ a₂ =
      ENNReal.ofReal τ • Measure.dirac a₁ + ENNReal.ofReal (1 - τ) • Measure.dirac a₂ := by rfl

/-- For $0 \le \tau \le 1$, `twoAtomMeasure τ a₁ a₂` is a Borel probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_twoAtomMeasure {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (a₁ a₂ : ℝ) :
    IsProbabilityMeasure (twoAtomMeasure τ a₁ a₂) where
  measure_univ := by simp [twoAtomMeasure_def, ← ENNReal.ofReal_add hτ₀ (sub_nonneg.mpr hτ₁)]

theorem twoAtomMeasure_same {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (a : ℝ) :
    twoAtomMeasure τ a a = Measure.dirac a := by
  rw [twoAtomMeasure_def, ← add_smul, ← ENNReal.ofReal_add hτ₀ (sub_nonneg.mpr hτ₁),
    add_sub_cancel, ENNReal.ofReal_one, one_smul]

theorem twoAtomMeasure_symm (τ a₁ a₂ : ℝ) :
    twoAtomMeasure (1 - τ) a₂ a₁ = twoAtomMeasure τ a₁ a₂ := by
  rw [twoAtomMeasure_def, twoAtomMeasure_def, sub_sub_cancel, add_comm]

/-- For $0 \le \tau \le 1$, the $k$-th power moment of `twoAtomMeasure τ a₁ a₂` is
$\tau a_1^k + (1 - \tau) a_2^k$. -/
theorem integral_pow_twoAtomMeasure {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (a₁ a₂ : ℝ) (k : ℕ) :
    ∫ y, y ^ k ∂(twoAtomMeasure τ a₁ a₂) = τ * a₁ ^ k + (1 - τ) * a₂ ^ k := by
  have hint (c a : ℝ) : Integrable (fun y : ℝ ↦ y ^ k) (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac (f := fun y : ℝ ↦ y ^ k) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoAtomMeasure_def, integral_add_measure (hint τ a₁) (hint (1 - τ) a₂),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hτ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ₁),
    smul_eq_mul, smul_eq_mul]

/-- **Two-atom probability measure determinacy**: for $0 < \tau < 1$, the weighted two-atom
measure $\tau \delta_{a_1} + (1 - \tau) \delta_{a_2}$ on $\mathbb{R}$ is uniquely determined by
its first three moments $k \in \{1, 2, 3\}$. -/
theorem twoAtomMeasure_eq_of_moments_eq {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {a₁ a₂ b₁ b₂ : ℝ}
    (hm : ∀ k ∈ ({1, 2, 3} : Set ℕ),
      τ * a₁ ^ k + (1 - τ) * a₂ ^ k = τ * b₁ ^ k + (1 - τ) * b₂ ^ k) :
    twoAtomMeasure τ a₁ a₂ = twoAtomMeasure τ b₁ b₂ := by
  rcases twoAtom_eq_or_swap_of_moments_three hτ₀ hτ₁ (by simpa using hm 1 (by simp))
      (hm 2 (by simp)) (hm 3 (by simp)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · have hsym := twoAtomMeasure_symm (1 / 2 : ℝ) a₂ a₁
    norm_num at hsym ⊢; exact hsym

/-- Measure-integral form of two-atom moment determinacy for $0 < \tau < 1$. -/
theorem twoAtomMeasure_eq_of_integral_pow_eq {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {a₁ a₂ b₁ b₂ : ℝ}
    (hm : ∀ k ∈ ({1, 2, 3} : Set ℕ),
      ∫ y, y ^ k ∂(twoAtomMeasure τ a₁ a₂) = ∫ y, y ^ k ∂(twoAtomMeasure τ b₁ b₂)) :
    twoAtomMeasure τ a₁ a₂ = twoAtomMeasure τ b₁ b₂ :=
  twoAtomMeasure_eq_of_moments_eq hτ₀ hτ₁ fun k hk ↦ by
    simpa only [integral_pow_twoAtomMeasure hτ₀.le hτ₁.le] using hm k hk

/-- Pointwise two-atom measure determinacy from the full sequence of positive-integer moments
$m_k(x)$ ($k \ge 1$). -/
theorem twoAtomMeasure_eq_of_forall_moments_eq {n : ℕ} {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {q₁ q₂ qt₁ qt₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hm : ∀ k, 1 ≤ k → twoAtomMoment τ q₁ q₂ k x = twoAtomMoment τ qt₁ qt₂ k x) :
    twoAtomMeasure τ (q₁ x) (q₂ x) = twoAtomMeasure τ (qt₁ x) (qt₂ x) := by
  refine twoAtomMeasure_eq_of_moments_eq hτ₀ hτ₁ fun k hk ↦ ?_
  rcases hk with rfl | rfl | rfl
  · simpa [twoAtomMoment_def] using hm 1 le_rfl
  · simpa [twoAtomMoment_def] using hm 2 (by omega)
  · simpa [twoAtomMoment_def] using hm 3 (by omega)

end TwoAtomMeasure

/-! ### Compactly supported multivariate moment determinacy -/

section MultivariateMomentDeterminacy

/-- **Compactly supported multivariate moment determinacy** on `Fin d → ℝ`: two finite Borel
measures supported in a common compact set $K \subseteq \mathbb{R}^d$ whose mixed moments
$\int x^\alpha\, d\mu$ agree for every multi-index $\alpha : \mathrm{Fin}\, d \to \mathbb{N}$ are
equal. -/
theorem measure_eq_of_compactSupport_mvMoments_eq {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {μ₁ μ₂ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ Kᶜ = 0) (hμ₂ : μ₂ Kᶜ = 0)
    (hmom : ∀ α : Fin d → ℕ, ∫ x, (∏ i, x i ^ α i) ∂μ₁ = ∫ x, (∏ i, x i ^ α i) ∂μ₂) :
    μ₁ = μ₂ :=
  TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK hμ₁ hμ₂ hmom

/-- **Compactly supported multivariate moment determinacy** on `EuclideanSpace ℝ (Fin d)`: two
finite Borel measures supported in a common compact set $K \subseteq \mathbb{R}^d$ whose mixed
moments $\int x^\alpha\, d\mu$ agree for every multi-index $\alpha : \mathrm{Fin}\, d \to
\mathbb{N}$ are equal. -/
theorem measure_eq_of_compactSupport_euclideanMoments_eq {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ Kᶜ = 0) (hμ₂ : μ₂ Kᶜ = 0)
    (hmom : ∀ α : Fin d → ℕ, ∫ x, (∏ i, x i ^ α i) ∂μ₁ = ∫ x, (∏ i, x i ^ α i) ∂μ₂) :
    μ₁ = μ₂ := by
  let h := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := h.toMeasurableEquiv
  have hK' : IsCompact (e '' K) := hK.image h.continuous
  have hpre : e ⁻¹' (e '' K)ᶜ = Kᶜ := by ext x; simp
  have hmap : μ₁.map e = μ₂.map e := by
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK' ?_ ?_ fun α ↦ ?_
    · rw [e.map_apply, hpre, hμ₁]
    · rw [e.map_apply, hpre, hμ₂]
    · rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
      exact hmom α
  simpa using congrArg (Measure.map e.symm) hmap

end MultivariateMomentDeterminacy

end Papers.arxiv_2605_20004
