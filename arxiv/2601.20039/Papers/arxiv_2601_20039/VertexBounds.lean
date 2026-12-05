module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2601_20039.TypicalVariance

import Papers.arxiv_2601_20039.AnalyticFkr
import Papers.arxiv_2601_20039.AnalyticOptimization
import Papers.arxiv_2601_20039.MeetingAndEdges
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Vertex Coverage Concentration and Pre-Rewiring Confinement Lower Bound (§5.2)

Formalization of the vertex-coverage concentration propositions and the bounded-degree/uniformity
confinement lower bound from §5.2 of Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers:
Typical and Worst Case Behavior* (`arXiv:2601.20039`):

1. Explicit §5.2 constants (`vertexBoundA_i`, `vertexBoundB_i`, `vertexBoundN_i`,
   `vertexBoundA_flip`, `vertexBoundB_flip`, `vertexBoundN_flip`, `preLowerBoundA`,
   `preLowerBoundB`, `preLowerBoundN`, `regUnifLowerBoundN`) and their domination relations.
2. Concentration of `|V_H(B)| / |V|` for a uniformly random `m_B`-element hyperedge subset
   (`prob_coveredVerts_uniform_le`, `prob_coveredVerts_uniform_le_grouped`).
3. Concentration of `|V_H(B)| / |V|` for a `γ`-Bernoulli random hyperedge subset in both finite
   `bernoulliWeight` (`sum_bernoulliWeight_coveredVerts_le`) and `ProbabilityTheory.setBernoulli`
   (`prob_coveredVerts_setBernoulli_le`, `prob_coveredVerts_setBernoulli_le_grouped`) forms.
4. The pre-rewiring worst-case confinement lower bound (`exists_subset_confinementProb_ge_pre`)
   and its specialization to regular `k`-uniform hypergraphs
   (`exists_subset_confinementProb_ge_reg_unif`).

## Main declarations

- `vertexBoundA_i`, `vertexBoundB_i`, `vertexBoundN_i`, `vertexBoundA_flip`, `vertexBoundB_flip`,
  `vertexBoundN_flip`, `preLowerBoundA`, `preLowerBoundB`, `preLowerBoundN`, `regUnifLowerBoundN`
- `vertexBoundA_flip_eq`, `preLowerBoundA_eq`, `vertexBoundN_i_le_vertexBoundN_flip`,
  `vertexBoundN_flip_le_preLowerBoundN`, `preLowerBoundN_zero_le_regUnifLowerBoundN`
- `sum_verts_one_sub_pow_degree_eq_grouped`, `prob_coveredVerts_uniform_le`,
  `prob_coveredVerts_uniform_le_grouped`
- `sum_bernoulliWeight_coveredVerts_le`, `prob_coveredVerts_setBernoulli_le`,
  `prob_coveredVerts_setBernoulli_le_grouped`
- `exists_subset_confinementProb_ge_pre`, `exists_subset_confinementProb_ge_reg_unif`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{PR:vertex-upper-bound-i}` (§5.2): `vertexBoundA_i`, `vertexBoundB_i`, `vertexBoundN_i`,
  `prob_coveredVerts_uniform_le`, `prob_coveredVerts_uniform_le_grouped`.
- `\label{PR:vertex-upper-bound-flip}` (§5.2): `vertexBoundA_flip`, `vertexBoundB_flip`,
  `vertexBoundN_flip`, `vertexBoundA_flip_eq`, `vertexBoundN_i_le_vertexBoundN_flip`,
  `sum_bernoulliWeight_coveredVerts_le`, `prob_coveredVerts_setBernoulli_le`,
  `prob_coveredVerts_setBernoulli_le_grouped`.
- `\label{TH:pre-lower-bound-i}` (§5.2): `preLowerBoundA`, `preLowerBoundB`, `preLowerBoundN`,
  `preLowerBoundA_eq`, `vertexBoundN_flip_le_preLowerBoundN`,
  `exists_subset_confinementProb_ge_pre`.
- `\label{CR:lower_bound_for_reg_unif}` (§5.2): `regUnifLowerBoundN`,
  `preLowerBoundN_zero_le_regUnifLowerBoundN`, `exists_subset_confinementProb_ge_reg_unif`.

## Formalization notes

1. In `\label{PR:vertex-upper-bound-i}`, and
   `\label{TH:pre-lower-bound-i}` of `arXiv:2601.20039`, the hypotheses `1 ≤ avgUniformity H`
   (used for `k ^ η ≤ k` in `\label{PR:vertex-upper-bound-i}` and Lipschitz continuity of `f_kr` in
   `\label{TH:pre-lower-bound-i}`) and `μ ≤ 1 - β - 2 * η` (propagated from `\label{cor:thm0}` when
   `1 - β - 2 * η < 0 < μ`, e.g. `α = 0, β = 7 / 10, η = 1 / 5`) are added explicitly; both hold
   automatically in `\label{CR:lower_bound_for_reg_unif}` and all downstream §4 and §5.3 results.
   Direct second-moment covariance estimation also proves `\label{PR:vertex-upper-bound-i}` and
   `\label{PR:vertex-upper-bound-flip}` without upper bounds on vertex degrees or lower bounds on
   `|V|`.
2. In `\label{CR:lower_bound_for_reg_unif}`, the displayed fraction `|E(A)| / |A|` is repaired to
   `confinementProb H A = |E(A)| / |E|`, and `regUnifLowerBoundN (sparsity H) k δ η ≤ |V|` is
   stated explicitly.
See `Papers/arxiv_2601_20039/README.md`.
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset ENNReal

noncomputable section

/-! ### Section 1: Explicit §5.2 constants and domination relations -/

section Constants

/-- Deviation constant `A_{PR:vertex-upper-bound-i}(k, r) = 2 k (r k)`. -/
def vertexBoundA_i (k r : ℝ) : ℝ := 2 * k * (r * k)

lemma vertexBoundA_i_def (k r : ℝ) : vertexBoundA_i k r = 2 * k * (r * k) := by rfl

/-- Tail-probability constant
`B_{PR:vertex-upper-bound-i}(k, r, γ) = 4 C_{cor:thm0} (r k) / (e² γ (log (1 - γ))²)`. -/
def vertexBoundB_i (k r γ : ℝ) : ℝ :=
  4 * corThm0Const * (r * k) / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)

lemma vertexBoundB_i_def (k r γ : ℝ) :
    vertexBoundB_i k r γ =
      4 * corThm0Const * (r * k) / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) := by rfl

/-- Vertex-count threshold
`N_{PR:vertex-upper-bound-i}(k, r, α, γ) = max(4 (r k) k, 2 k / (γ (1 - γ)))^((1 - 2 α)⁻¹)`. -/
def vertexBoundN_i (k r α γ : ℝ) : ℝ :=
  (max (4 * (r * k) * k) (2 * k / (γ * (1 - γ)))) ^ ((1 - 2 * α)⁻¹)

lemma vertexBoundN_i_def (k r α γ : ℝ) :
    vertexBoundN_i k r α γ =
      (max (4 * (r * k) * k) (2 * k / (γ * (1 - γ)))) ^ ((1 - 2 * α)⁻¹) := by rfl

/-- Deviation constant `A_{PR:vertex-upper-bound-flip}(k, r) = 2 k (r k) + r k`. -/
def vertexBoundA_flip (k r : ℝ) : ℝ := 2 * k * (r * k) + r * k

lemma vertexBoundA_flip_def (k r : ℝ) : vertexBoundA_flip k r = 2 * k * (r * k) + r * k := by rfl

/-- Tail-probability constant
`B_{PR:vertex-upper-bound-flip}(k, r, γ) = 8 C_{cor:thm0} (r k) / (e² γ (log (1 - γ/2))²) + 2`. -/
def vertexBoundB_flip (k r γ : ℝ) : ℝ :=
  8 * corThm0Const * (r * k) /
      (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) + 2

lemma vertexBoundB_flip_def (k r γ : ℝ) :
    vertexBoundB_flip k r γ =
      8 * corThm0Const * (r * k) /
          (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) + 2 := by rfl

/-- Vertex-count threshold `N_{PR:vertex-upper-bound-flip}(k, r, α, β, γ, η)`. -/
def vertexBoundN_flip (k r α β γ η : ℝ) : ℝ :=
  max (max ((4 * (r * k) * k) ^ ((1 - 2 * α)⁻¹))
      ((8 * k / (γ * (1 - γ))) ^ ((1 - 2 * α)⁻¹)))
    (max ((2 / (γ * (1 - γ))) ^ (η⁻¹))
      ((max (16 / (1 - 2 * η) ^ 2)
          (((1 - α - β - η) * (1 - 2 * η) - α) * k)) ^ (2 * (1 - 2 * η)⁻¹)))

lemma vertexBoundN_flip_def (k r α β γ η : ℝ) :
    vertexBoundN_flip k r α β γ η =
      max (max ((4 * (r * k) * k) ^ ((1 - 2 * α)⁻¹))
          ((8 * k / (γ * (1 - γ))) ^ ((1 - 2 * α)⁻¹)))
        (max ((2 / (γ * (1 - γ))) ^ (η⁻¹))
          ((max (16 / (1 - 2 * η) ^ 2)
              (((1 - α - β - η) * (1 - 2 * η) - α) * k)) ^ (2 * (1 - 2 * η)⁻¹))) := by rfl

/-- First error coefficient `A_{TH:pre-lower-bound-i}(k, r) = 2 (r k) k² + (r k) k`. -/
def preLowerBoundA (k r : ℝ) : ℝ := 2 * (r * k) * k ^ 2 + (r * k) * k

lemma preLowerBoundA_def (k r : ℝ) :
    preLowerBoundA k r = 2 * (r * k) * k ^ 2 + (r * k) * k := by rfl

/-- Second error coefficient
`B_{TH:pre-lower-bound-i}(k, r, δ) = 512 C_{cor:thm0} (r k)⁴ / (e² δ³) + 2`. -/
def preLowerBoundB (k r δ : ℝ) : ℝ :=
  512 * corThm0Const * (r * k) ^ 4 / (Real.exp 1 ^ 2 * δ ^ 3) + 2

lemma preLowerBoundB_def (k r δ : ℝ) :
    preLowerBoundB k r δ =
      512 * corThm0Const * (r * k) ^ 4 / (Real.exp 1 ^ 2 * δ ^ 3) + 2 := by rfl

/-- Vertex-count threshold
`N_{TH:pre-lower-bound-i}(k, r, δ, α, β, η) = max(N₁, N₂, N₃, N₄, N₅)`. -/
def preLowerBoundN (k r δ α β η : ℝ) : ℝ :=
  max (max ((16 * (r * k) * k / (δ * (1 - δ))) ^ ((1 - 2 * α)⁻¹))
      ((4 * (r * k) / (δ * (1 - δ))) ^ (η⁻¹)))
    (max (max ((max (16 / (1 - 2 * η) ^ 2)
          (((1 - α - β - η) * (1 - 2 * η) - α) * k)) ^ (2 * (1 - 2 * η)⁻¹))
        (((4 * (r * k) * k + 2 * (r * k)) / δ) ^ (η⁻¹)))
      (k ^ (2 * (1 - α - β)⁻¹)))

lemma preLowerBoundN_def (k r δ α β η : ℝ) :
    preLowerBoundN k r δ α β η =
      max (max ((16 * (r * k) * k / (δ * (1 - δ))) ^ ((1 - 2 * α)⁻¹))
          ((4 * (r * k) / (δ * (1 - δ))) ^ (η⁻¹)))
        (max (max ((max (16 / (1 - 2 * η) ^ 2)
              (((1 - α - β - η) * (1 - 2 * η) - α) * k)) ^ (2 * (1 - 2 * η)⁻¹))
            (((4 * (r * k) * k + 2 * (r * k)) / δ) ^ (η⁻¹)))
          (k ^ (2 * (1 - α - β)⁻¹))) := by rfl

/-- Vertex-count threshold `N(r, k, δ, η)` for regular `k`-uniform hypergraphs. -/
def regUnifLowerBoundN (r k δ η : ℝ) : ℝ :=
  max (max (16 * r * k ^ 2 / (δ * (1 - δ)))
      ((16 / (1 - 2 * η) ^ 2) ^ (2 * (1 - 2 * η)⁻¹)))
    (max ((r * (4 * k ^ 2 + 2 * k) / (δ * (1 - δ))) ^ (η⁻¹))
      (k ^ (2 * (1 - 2 * η)⁻¹)))

lemma regUnifLowerBoundN_def (r k δ η : ℝ) :
    regUnifLowerBoundN r k δ η =
      max (max (16 * r * k ^ 2 / (δ * (1 - δ)))
          ((16 / (1 - 2 * η) ^ 2) ^ (2 * (1 - 2 * η)⁻¹)))
        (max ((r * (4 * k ^ 2 + 2 * k) / (δ * (1 - δ))) ^ (η⁻¹))
          (k ^ (2 * (1 - 2 * η)⁻¹))) := by rfl

/-- Algebraic relation `vertexBoundA_flip k r = vertexBoundA_i k r + r * k`. -/
theorem vertexBoundA_flip_eq (k r : ℝ) :
    vertexBoundA_flip k r = vertexBoundA_i k r + r * k := by
  rw [vertexBoundA_flip_def, vertexBoundA_i_def]

/-- Algebraic relation `preLowerBoundA k r = k * vertexBoundA_flip k r`. -/
theorem preLowerBoundA_eq (k r : ℝ) :
    preLowerBoundA k r = k * vertexBoundA_flip k r := by
  rw [preLowerBoundA_def, vertexBoundA_flip_def]; ring

/-- Uniform domination of `vertexBoundN_i k r α lam` on `[γ / 2, 1 / 2 + γ / 2]` by
`vertexBoundN_flip k r α β γ η`. -/
theorem vertexBoundN_i_le_vertexBoundN_flip {k r α β γ η lam : ℝ}
    (hk : 0 ≤ k) (hα : α < 1 / 2) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (γ / 2) (1 / 2 + γ / 2)) :
    vertexBoundN_i k r α lam ≤ vertexBoundN_flip k r α β γ η := by
  have hp : 0 ≤ (1 - 2 * α)⁻¹ := inv_nonneg.mpr (by linarith)
  have hγ0 : 0 < γ := hγ.1
  have hγq : 0 < γ * (1 - γ) := mul_pos hγ0 (sub_pos.mpr hγ.2)
  have hprod : γ * (1 - γ) / 4 ≤ lam * (1 - lam) := by
    have := mul_le_mul hlam.1 (show (1 - γ) / 2 ≤ 1 - lam by linarith [hlam.2])
      (by linarith [hγ.2]) (by linarith [hlam.1])
    linarith
  rw [vertexBoundN_i_def, vertexBoundN_flip_def]
  refine le_trans ?_ (le_max_left _ _)
  rcases le_total (4 * (r * k) * k) (2 * k / (lam * (1 - lam))) with hmax | hmax
  · rw [max_eq_right hmax]
    refine le_trans (Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith)) ?_ hp)
      (le_max_right _ _)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod).trans_eq
      (by field_simp [hγq.ne']; ring)
  · rw [max_eq_left hmax]; exact le_max_left _ _

/-- Uniform domination of `vertexBoundN_flip k r α β γ η` on `[δ / (2 r k), δ]` by
`preLowerBoundN k r δ α β η`. -/
theorem vertexBoundN_flip_le_preLowerBoundN {k r δ α β γ η : ℝ}
    (hk : 0 ≤ k) (hd : 1 ≤ r * k) (hα : α < 1 / 2) (hη : 0 < η)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (δ / (2 * (r * k))) δ) :
    vertexBoundN_flip k r α β γ η ≤ preLowerBoundN k r δ α β η := by
  have hrk0 : 0 < r * k := by linarith
  have hδ0 : 0 < δ := hδ.1
  have hp : 0 ≤ (1 - 2 * α)⁻¹ := inv_nonneg.mpr (by linarith)
  have hηp : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  have hδq : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.mpr hδ.2)
  have hδq_lt1 : δ * (1 - δ) ≤ 1 := by nlinarith [hδ.1, hδ.2]
  have hγq_pos : 0 < δ * (1 - δ) / (2 * (r * k)) := by positivity
  have hγq : δ * (1 - δ) / (2 * (r * k)) ≤ γ * (1 - γ) := by
    have h2 := mul_le_mul hγ.1 (show 1 - δ ≤ 1 - γ by linarith [hγ.2])
      (sub_pos.mpr hδ.2).le (le_trans (by positivity) hγ.1)
    rwa [div_mul_eq_mul_div] at h2
  rw [vertexBoundN_flip_def, preLowerBoundN_def]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact (Real.rpow_le_rpow (by positivity)
      ((le_div_iff₀ hδq).mpr (by nlinarith [mul_nonneg hrk0.le hk])) hp).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (Real.rpow_le_rpow (div_nonneg (by positivity) (hγq_pos.le.trans hγq))
      ((div_le_div_of_nonneg_left (by positivity) hγq_pos hγq).trans_eq
        (by field_simp [hδq.ne', hrk0.ne']; ring)) hp).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (Real.rpow_le_rpow (div_nonneg zero_le_two (hγq_pos.le.trans hγq))
      ((div_le_div_of_nonneg_left zero_le_two hγq_pos hγq).trans_eq
        (by field_simp [hδq.ne', hrk0.ne']; ring)) hηp).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- At `α = β = 0` and `k ≥ 2`, `preLowerBoundN k r δ 0 0 η ≤ regUnifLowerBoundN r k δ η`. -/
theorem preLowerBoundN_zero_le_regUnifLowerBoundN {r k δ η : ℝ}
    (hr : 0 < r) (hk : 2 ≤ k) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    preLowerBoundN k r δ 0 0 η ≤ regUnifLowerBoundN r k δ η := by
  have hk0 : 0 < k := by linarith
  have hδ0 : 0 < δ := hδ.1
  have hδq : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.mpr hδ.2)
  have hηp : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.1.le
  have h2η : 0 < 1 - 2 * η := by linarith [hη.2]
  have hp2 : 0 ≤ 2 * (1 - 2 * η)⁻¹ := by positivity
  rw [preLowerBoundN_def, regUnifLowerBoundN_def]
  refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
  · simp only [mul_zero, sub_zero, inv_one, Real.rpow_one]
    exact (le_of_eq (by ring)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h4k : 4 * (r * k) ≤ r * (4 * k ^ 2 + 2 * k) := by
      have : 4 * k ≤ 4 * k ^ 2 + 2 * k := by nlinarith
      linarith [mul_le_mul_of_nonneg_left this hr.le]
    exact (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h4k hδq.le) hηp).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_total (16 / (1 - 2 * η) ^ 2) (((1 - 0 - 0 - η) * (1 - 2 * η) - 0) * k) with h | h
    · rw [max_eq_right h]
      have hc : (1 - 0 - 0 - η) * (1 - 2 * η) - 0 ≤ 1 := by nlinarith [hη.1, hη.2]
      have hnn : 0 ≤ (1 - 0 - 0 - η) * (1 - 2 * η) - 0 := by nlinarith [hη.1, hη.2]
      exact (Real.rpow_le_rpow (mul_nonneg hnn hk0.le) (mul_le_of_le_one_left hk0.le hc) hp2).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · rw [max_eq_left h]; exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (by positivity)
      ((le_of_eq (by ring : (4 * (r * k) * k + 2 * (r * k)) / δ =
          (r * (4 * k ^ 2 + 2 * k)) / δ)).trans
        (div_le_div_of_nonneg_left (by positivity) hδq (by nlinarith [hδ.1, hδ.2]))) hηp).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · simp only [sub_zero, inv_one, mul_one]
    have : (1 : ℝ) ≤ (1 - 2 * η)⁻¹ := (one_le_inv₀ h2η).mpr (by linarith [hη.1])
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Constants

/-! ### Section 2: Degree-grouping identities and covariance helpers -/

section Helpers

variable {V E : Type*}

private lemma sum_verts_eq_grouped {H : MultiHypergraph V E} {m : ℕ} {d : Fin m → ℕ}
    (hd_inj : Function.Injective d) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d i)
    (g : ℕ → ℝ) :
    (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, g (H.degree v)) =
      ∑ i : Fin m,
        ((#(H.verts.filter (fun v ↦ H.degree v = d i)) : ℝ) / (#H.verts : ℝ)) * g (d i) := by
  classical
  let fiber : Fin m → Finset V := fun i ↦ H.verts.filter (fun v ↦ H.degree v = d i)
  have hpart : H.verts = Finset.univ.biUnion fiber := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    exact ⟨fun hv ↦ let ⟨i, hi⟩ := hd_cover v hv; ⟨i, hv, hi⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fiber := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun v hvi hvj ↦
      hij (hd_inj ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2))
  have hsum_part : ∑ v ∈ H.verts, g (H.degree v) =
      ∑ i : Fin m, ∑ v ∈ fiber i, g (H.degree v) := by
    conv_lhs => rw [hpart]
    exact Finset.sum_biUnion hdisj
  rw [hsum_part, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
    Finset.sum_const, nsmul_eq_mul]
  dsimp only [fiber]; ring

/-- Grouping vertices of `H` by distinct degrees `d : Fin m → ℕ` rewrites the vertex-average
coverage `|V|⁻¹ ∑_{v ∈ V} (1 - (1 - γ)^deg(v))` as `∑ i, u i * (1 - (1 - γ)^(d i))`. -/
theorem sum_verts_one_sub_pow_degree_eq_grouped {H : MultiHypergraph V E} {m : ℕ} {d : Fin m → ℕ}
    (hd_inj : Function.Injective d) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d i) (γ : ℝ) :
    (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) =
      ∑ i : Fin m,
        ((#(H.verts.filter (fun v ↦ H.degree v = d i)) : ℝ) / (#H.verts : ℝ)) *
          (1 - (1 - γ) ^ (d i)) :=
  sum_verts_eq_grouped hd_inj hd_cover (fun deg ↦ 1 - (1 - γ) ^ deg)

private lemma one_sub_le_four_div_exp_sq_mul_log_sq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - γ ≤ 4 / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) := by
  have hγ0 : 0 < γ := hγ.1
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hlog_neg : Real.log (1 - γ) < 0 := Real.log_neg h1γ0 (by linarith)
  set t : ℝ := -Real.log (1 - γ) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_le : t ≤ Real.exp t / Real.exp 1 := by
    have h1 := Real.add_one_le_exp (t - 1)
    rwa [sub_add_cancel, Real.exp_sub] at h1
  have hsq := pow_le_pow_left₀ ht_pos.le ht_le 2
  have hexp2t : (Real.exp t) ^ 2 = (1 - γ)⁻¹ := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * t = -Real.log (1 - γ) by dsimp only [t]; ring,
      Real.exp_neg, Real.exp_log h1γ0]
  rw [div_pow (Real.exp t) (Real.exp 1) 2, hexp2t] at hsq
  have hmul : (1 - γ) * Real.log (1 - γ) ^ 2 ≤ 4 / Real.exp 1 ^ 2 := by
    rw [show Real.log (1 - γ) ^ 2 = 4 * t ^ 2 by dsimp only [t]; ring]
    calc (1 - γ) * (4 * t ^ 2) = 4 * (1 - γ) * t ^ 2 := by ring
      _ ≤ 4 * (1 - γ) * ((1 - γ)⁻¹ / Real.exp 1 ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 / Real.exp 1 ^ 2 := by field_simp [h1γ0.ne', (Real.exp_pos 1).ne']
  have hden1 : 0 < Real.exp 1 ^ 2 * Real.log (1 - γ) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero hlog_neg.ne)
  have hden2 : 0 < Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2 :=
    mul_pos (mul_pos (by positivity) hγ0) (sq_pos_of_ne_zero hlog_neg.ne)
  exact ((le_div_iff₀ hden1).mpr
    (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < Real.exp 1 ^ 2)).mp hmul])).trans
    (div_le_div_of_nonneg_left (by norm_num) hden2 (by nlinarith [hγ.2, hden1]))

private lemma card_intersecting_vert_pairs_le [DecidableEq E]
    {H : MultiHypergraph V E} {β : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    (#((H.verts ×ˢ H.verts).filter
        (fun p ↦ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2))) : ℝ) ≤
      avgDegree H * avgUniformity H * (#H.verts : ℝ) * (#H.verts : ℝ) ^ β := by
  classical
  have hsub : (H.verts ×ˢ H.verts).filter
        (fun p ↦ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2)) ⊆
      H.edges.biUnion (fun e ↦ H.inc e ×ˢ H.inc e) := fun p hp ↦ by
    obtain ⟨e, heu, hev⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
    rw [MultiHypergraph.mem_incEdges_iff] at heu hev
    exact Finset.mem_biUnion.mpr ⟨e, heu.1, Finset.mem_product.mpr ⟨heu.2, hev.2⟩⟩
  have hcard : (#((H.verts ×ˢ H.verts).filter
        (fun p ↦ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2))) : ℝ) ≤
      ∑ e ∈ H.edges, (#(H.inc e) : ℝ) * (#(H.inc e) : ℝ) := by
    exact_mod_cast (by simpa only [Finset.card_product] using
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  have hEne : (#H.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  have hsum : ∑ e ∈ H.edges, (#(H.inc e) : ℝ) = (#H.verts : ℝ) * avgDegree H := by
    have := card_edges_mul_avgUniformity_eq hV hE
    rwa [avgUniformity_def, mul_div_cancel₀ _ hEne] at this
  exact (hcard.trans (Finset.sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_right (hinc e he) (Nat.cast_nonneg _))).trans_eq
    (by rw [← Finset.mul_sum, hsum]; ring)

private lemma coveredVerts_div_sub_sq [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (m : V → ℝ) {B : Finset E} (hB : B ⊆ H.edges) :
    ((#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) -
        (1 / (#H.verts : ℝ)) * ∑ v ∈ H.verts, (1 - m v)) ^ 2 =
      (1 / (#H.verts : ℝ) ^ 2) * ∑ p ∈ H.verts ×ˢ H.verts,
        ((if Disjoint (H.incEdges p.1) B then (1 : ℝ) else 0) - m p.1) *
          ((if Disjoint (H.incEdges p.2) B then (1 : ℝ) else 0) - m p.2) := by
  have hcov : coveredVerts H B = H.verts.filter (fun v ↦ ¬ Disjoint (H.incEdges v) B) := by
    ext v
    simp only [mem_coveredVerts, Finset.mem_filter, Finset.not_disjoint_iff,
      MultiHypergraph.mem_incEdges_iff]
    exact ⟨fun ⟨e, heB, hve⟩ ↦ ⟨H.inc_subset_verts (hB heB) hve, e, ⟨hB heB, hve⟩, heB⟩,
      fun ⟨_, e, ⟨_, hve⟩, heB⟩ ↦ ⟨e, heB, hve⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := H.verts) (p := fun v ↦ Disjoint (H.incEdges v) B)
  rw [← hcov] at hpart
  have hcard : (#(coveredVerts H B) : ℝ) =
      ∑ v ∈ H.verts, (1 - if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
    have hreal : (#(H.verts.filter (fun v ↦ Disjoint (H.incEdges v) B)) : ℝ) +
        (#(coveredVerts H B) : ℝ) = (#H.verts : ℝ) := by exact_mod_cast hpart
    linarith
  have hdiff : (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) -
        (1 / (#H.verts : ℝ)) * ∑ v ∈ H.verts, (1 - m v) =
      -(1 / (#H.verts : ℝ)) * ∑ v ∈ H.verts,
        ((if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) - m v) := by
    have hsum_term : ∑ v ∈ H.verts, (1 - if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) -
          ∑ v ∈ H.verts, (1 - m v) =
        -∑ v ∈ H.verts, ((if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) - m v) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcard, ← one_div_mul_eq_div, ← mul_sub, hsum_term]
    ring
  rw [hdiff, mul_pow, sq (-(1 / (#H.verts : ℝ))), sq (∑ v ∈ H.verts, _),
    Finset.sum_mul_sum, Finset.sum_product]
  ring

private lemma div_sq_sum_vert_pairs_le
    {H : MultiHypergraph V E} {β C : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hC : 0 ≤ C) (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β)
    {c : V × V → ℝ}
    (hdisj : ∀ u ∈ H.verts, ∀ v ∈ H.verts, Disjoint (H.incEdges u) (H.incEdges v) → c (u, v) ≤ 0)
    (hint : ∀ u ∈ H.verts, ∀ v ∈ H.verts, ¬ Disjoint (H.incEdges u) (H.incEdges v) →
      c (u, v) ≤ C) :
    (1 / (#H.verts : ℝ) ^ 2) * (∑ p ∈ H.verts ×ˢ H.verts, c p) ≤
      C * avgDegree H * avgUniformity H * (#H.verts : ℝ) ^ (-(1 - β)) := by
  classical
  have hn0 : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  rw [← Finset.sum_filter_add_sum_filter_not (H.verts ×ˢ H.verts)
    (fun p ↦ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2))]
  have h1 : ∑ p ∈ (H.verts ×ˢ H.verts).filter
      (fun p ↦ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2)), c p ≤
      (#((H.verts ×ˢ H.verts).filter
        (fun p ↦ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2))) : ℝ) * C := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_filter.mp hp with ⟨hpV, hnd⟩
    rcases Finset.mem_product.mp hpV with ⟨hu, hv⟩
    exact hint p.1 hu p.2 hv hnd
  have h2 : ∑ p ∈ (H.verts ×ˢ H.verts).filter
      (fun p ↦ ¬ ¬ Disjoint (H.incEdges p.1) (H.incEdges p.2)), c p ≤ 0 := by
    refine Finset.sum_nonpos fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpV, hd⟩
    rcases Finset.mem_product.mp hpV with ⟨hu, hv⟩
    exact hdisj p.1 hu p.2 hv (not_not.mp hd)
  have htot := mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans
    (by simpa using mul_le_mul_of_nonneg_right (card_intersecting_vert_pairs_le hV hE hinc) hC))
    (by positivity : 0 ≤ 1 / (#H.verts : ℝ) ^ 2)
  refine htot.trans_eq ?_
  have hrp : (#H.verts : ℝ) ^ β / (#H.verts : ℝ) = (#H.verts : ℝ) ^ (-(1 - β)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
  calc (1 / (#H.verts : ℝ) ^ 2) *
          ((avgDegree H * avgUniformity H * (#H.verts : ℝ) * (#H.verts : ℝ) ^ β) * C)
      = C * avgDegree H * avgUniformity H * ((#H.verts : ℝ) ^ β / (#H.verts : ℝ)) := by
        field_simp [hn0.ne']
    _ = C * avgDegree H * avgUniformity H * (#H.verts : ℝ) ^ (-(1 - β)) := by rw [hrp]

private lemma choose_sub_add_mul_le {M a b m : ℕ} (hab : a + b ≤ M) :
    (M - a - b).choose m * M.choose m ≤ (M - a).choose m * (M - b).choose m := by
  by_cases hm : m ≤ M - a - b
  · refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m))
    have hrew : ∀ n₁ n₂ : ℕ, (m.factorial * m.factorial) * (n₁.choose m * n₂.choose m) =
        (m.factorial * n₁.choose m) * (m.factorial * n₂.choose m) := fun _ _ ↦ by ring
    rw [hrew, hrew, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    set x : ℕ := M - a - b - j
    rw [show M - j = x + a + b by omega, show M - a - j = x + b by omega,
      show M - b - j = x + a by omega]
    nlinarith
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hm), zero_mul]; exact Nat.zero_le _

private lemma choose_pred_mul_eq {M m : ℕ} (hM : 1 ≤ M) (hm : m ≤ M) :
    (M - 1).choose m * M = M.choose m * (M - m) := by
  rcases eq_or_lt_of_le hm with h_eq | hlt
  · rw [h_eq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < M), zero_mul, Nat.sub_self, mul_zero]
  · have hm1 : m ≤ M - 1 := by omega
    refine Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (M - 1 - m))) ?_
    calc (M - 1).choose m * M * (m.factorial * (M - 1 - m).factorial)
        = ((M - 1).choose m * m.factorial * (M - 1 - m).factorial) * M := by ring
      _ = (M - 1).factorial * M := by rw [Nat.choose_mul_factorial_mul_factorial hm1]
      _ = M.factorial := by rw [mul_comm, Nat.mul_factorial_pred (by omega)]
      _ = M.choose m * m.factorial * (M - m).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hm).symm
      _ = M.choose m * m.factorial * ((M - m) * (M - 1 - m).factorial) := by
          rw [← show M - m - 1 = M - 1 - m by omega, Nat.mul_factorial_pred (by omega)]
      _ = M.choose m * (M - m) * (m.factorial * (M - 1 - m).factorial) := by ring

end Helpers

/-! ### Section 3: Uniform edge-subset vertex coverage (`PR:vertex-upper-bound-i`) -/

section UniformVertexBound

variable {V E : Type*}

/-- **Proposition `PR:vertex-upper-bound-i`**: for a multi-hypergraph `H` with
`k = avgUniformity H ≥ 1`, `d = avgDegree H ≥ 1`, `r = sparsity H`, and `|e| ≤ k |V|^β` for all
`e ∈ H.edges`, if `B` is chosen uniformly among `m_B`-element subsets of `H.edges`
(`m_B = γ |E|`, `γ ∈ (0, 1)`), then for `η ∈ (0, 1 / 2)` and `μ ≤ 1 - β - 2 η`,
`P[|V_H(B)| / |V| ≤ |V|⁻¹ ∑_{v ∈ V} (1 - (1 - γ)^deg(v)) + vertexBoundA_i k r |V|^(-η)] ≥
1 - vertexBoundB_i k r γ |V|^(-μ)`. -/
theorem prob_coveredVerts_uniform_le [DecidableEq V] [MeasurableSpace (Finset E)]
    [MeasurableSingletonClass (Finset E)] {H : MultiHypergraph V E} {m_B : ℕ}
    {β γ η μ : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 ≤ avgUniformity H) (hd1 : 1 ≤ avgDegree H)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hμ_le : μ ≤ 1 - β - 2 * η) (hm_B : (m_B : ℝ) = γ * (#H.edges : ℝ))
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    1 - vertexBoundB_i (avgUniformity H) (sparsity H) γ * (#H.verts : ℝ) ^ (-μ) ≤
      (ProbabilityTheory.uniformOn (H.edges.powersetCard m_B : Set (Finset E))).real
        {B | (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) ≤
          (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) +
            vertexBoundA_i (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)} := by
  classical
  set n : ℝ := (#H.verts : ℝ)
  set M : ℕ := #H.edges
  set k : ℝ := avgUniformity H
  set r : ℝ := sparsity H
  set d : ℝ := avgDegree H
  set s : Finset (Finset E) := H.edges.powersetCard m_B
  have hγ0 : 0 < γ := hγ.1
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hn0 : 0 < n := by linarith
  have hM_pos : 0 < M := Finset.card_pos.mpr hE
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hdrk : d = r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE
  have hm_pos : 0 < m_B := by
    exact_mod_cast (show (0 : ℝ) < (m_B : ℝ) by rw [hm_B]; exact mul_pos hγ0 hMr_pos)
  have hm_lt : m_B < M := by
    exact_mod_cast (show (m_B : ℝ) < (M : ℝ) by rw [hm_B]; nlinarith [hγ.2])
  have hm_le : m_B ≤ M := hm_lt.le
  have hM2 : 2 ≤ M := by omega
  have hs_ne : s.Nonempty := Finset.powersetCard_nonempty.mpr hm_le
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
  have hs_choose : (#s : ℝ) = (M.choose m_B : ℝ) := by simp only [s, M, Finset.card_powersetCard]
  let Z : V → Finset E → ℝ := fun v B ↦ if Disjoint (H.incEdges v) B then 1 else 0
  let ez : V → ℝ := fun v ↦ (#s : ℝ)⁻¹ * ∑ B ∈ s, Z v B
  have hdisj_card : ∀ C ⊆ H.edges,
      ∑ B ∈ s, (if Disjoint C B then (1 : ℝ) else 0) = (((M - #C).choose m_B : ℕ) : ℝ) := by
    intro C hC
    rw [Finset.sum_boole]
    have hfilt : s.filter (fun B ↦ Disjoint C B) = (H.edges \ C).powersetCard m_B := by
      ext B; simp only [s, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
      exact ⟨fun ⟨⟨hBE, hBm⟩, hd⟩ ↦ ⟨⟨hBE, hd.symm⟩, hBm⟩,
        fun ⟨⟨hBE, hd⟩, hBm⟩ ↦ ⟨⟨hBE, hBm⟩, hd.symm⟩⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff_of_subset hC]
  let γI : unitInterval := ⟨γ, hγ.1.le, hγ.2.le⟩
  have hez_diff : ∀ v ∈ H.verts, |ez v - (1 - γ) ^ (H.degree v)| ≤ (H.degree v : ℝ) / (M : ℝ) := by
    intro v _
    rcases Nat.eq_zero_or_pos (H.degree v) with hdeg0 | hdeg_pos
    · have hemp : H.incEdges v = ∅ := Finset.card_eq_zero.mp (H.degree_def v ▸ hdeg0)
      have hez1 : ez v = 1 := by
        simp [ez, Z, hemp, inv_mul_cancel₀ hs_pos.ne']
      simp [hez1, hdeg0]
    · have hdeg_le : H.degree v ≤ M :=
        H.degree_def v ▸ Finset.card_le_card (H.incEdges_subset_edges v)
      have hez_hyp : ez v =
          (TauCeti.Probability.hypergeometricMeasure M m_B (H.degree v)).real {0} := by
        dsimp only [ez, Z]
        have h1 := avg_indicator_card_inter_eq H.edges (H.incEdges v)
          (H.incEdges_subset_edges v) m_B 0
        rw [H.degree_def]
        exact (congrArg ((#s : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun B _ ↦ by
          simp [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm])).trans h1
      rw [hez_hyp]
      have : IsProbabilityMeasure
          (TauCeti.Probability.hypergeometricMeasure M m_B (H.degree v)) :=
        TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hdeg_le
      have htv := (abs_measureReal_sub_le_distTV
          (TauCeti.Probability.hypergeometricMeasure M m_B (H.degree v))
          (ProbabilityTheory.binomial (H.degree v) γI) {0}).trans
        (distTV_hypergeometric_binomial_le hdeg_pos hdeg_le hm_le hM2 γI
          (by simp only [γI, M, hm_B, mul_div_cancel_right₀ _ hMr_pos.ne']))
      simp only [ProbabilityTheory.binomial_real_singleton, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, Nat.sub_zero, one_mul, γI] at htv
      have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith
      exact htv.trans ((div_le_div_iff₀ hM1 hMr_pos).mpr
        (by nlinarith [Nat.cast_le (α := ℝ).mpr hdeg_le]))
  set meanU : ℝ := (1 / n) * ∑ v ∈ H.verts, (1 - ez v)
  set meanB : ℝ := (1 / n) * ∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))
  have hmean_shift : meanU - meanB ≤ k * d * n ^ (-η) := by
    have h1 : meanU - meanB ≤ d / (M : ℝ) := by
      have hdiff : meanU - meanB = (1 / n) * ∑ v ∈ H.verts, ((1 - γ) ^ (H.degree v) - ez v) := by
        simp only [meanU, meanB, ← mul_sub, ← Finset.sum_sub_distrib]; ring_nf
      rw [hdiff]
      refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ by
        rw [abs_sub_comm]; exact le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hez_diff) (by positivity))).trans_eq ?_
      rw [← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm (M : ℝ) n, ← div_div,
        ← avgDegree_def]
    have hdM : d / (M : ℝ) = k / n := by
      rw [div_eq_div_iff hMr_pos.ne' hn0.ne']
      linarith [card_edges_mul_avgUniformity_eq hV hE]
    have hn_inv : 1 / n ≤ n ^ (-η) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hη.2])
    calc meanU - meanB ≤ k * (1 / n) := (h1.trans_eq hdM).trans_eq (div_eq_mul_one_div k n)
      _ ≤ k * n ^ (-η) := mul_le_mul_of_nonneg_left hn_inv (by linarith)
      _ = (k * n ^ (-η)) * 1 := (mul_one _).symm
      _ ≤ (k * n ^ (-η)) * d := mul_le_mul_of_nonneg_left hd1
          (mul_nonneg (by linarith) (Real.rpow_nonneg hn0.le _))
      _ = k * d * n ^ (-η) := by ring
  set Clog : ℝ := 4 / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)
  have hClog_nn : 0 ≤ Clog := (sub_pos.mpr hγ.2).le.trans (one_sub_le_four_div_exp_sq_mul_log_sq hγ)
  have hvar_le : (#s : ℝ)⁻¹ *
      (∑ B ∈ s, ((#(coveredVerts H B) : ℝ) / n - meanU) ^ 2) ≤
        Clog * d * k * n ^ (-(1 - β)) := by
    have hpt : ∀ B ∈ s, ((#(coveredVerts H B) : ℝ) / n - meanU) ^ 2 =
        (1 / n ^ 2) * ∑ p ∈ H.verts ×ˢ H.verts,
          (Z p.1 B - ez p.1) * (Z p.2 B - ez p.2) := fun B hB ↦
      coveredVerts_div_sub_sq ez (Finset.mem_powersetCard.mp hB).1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    have hpair : ∀ p ∈ H.verts ×ˢ H.verts,
        (#s : ℝ)⁻¹ * (∑ B ∈ s, (Z p.1 B - ez p.1) * (Z p.2 B - ez p.2)) =
          (#s : ℝ)⁻¹ * (∑ B ∈ s, Z p.1 B * Z p.2 B) - ez p.1 * ez p.2 := fun p _ ↦ by
      have hexp : ∀ B ∈ s, (Z p.1 B - ez p.1) * (Z p.2 B - ez p.2) =
          Z p.1 B * Z p.2 B - ez p.1 * Z p.2 B - Z p.1 B * ez p.2 + ez p.1 * ez p.2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      dsimp only [ez]; field_simp [hs_pos.ne']; ring
    rw [Finset.sum_congr rfl hpair]
    refine div_sq_sum_vert_pairs_le hV hE hClog_nn hinc ?_ ?_
    · intro u _ v _ hdisj
      have hprodZ : ∀ B ∈ s, Z u B * Z v B =
          if Disjoint (H.incEdges u ∪ H.incEdges v) B then 1 else 0 := fun B _ ↦ by
        simp only [Z, Finset.disjoint_union_left]
        by_cases h1 : Disjoint (H.incEdges u) B <;> by_cases h2 : Disjoint (H.incEdges v) B <;>
          simp [h1, h2]
      rw [Finset.sum_congr rfl hprodZ,
        hdisj_card _ (Finset.union_subset (H.incEdges_subset_edges u) (H.incEdges_subset_edges v)),
        Finset.card_union_of_disjoint hdisj, Nat.sub_add_eq]
      dsimp only [ez, Z]
      rw [hdisj_card _ (H.incEdges_subset_edges u), hdisj_card _ (H.incEdges_subset_edges v),
        hs_choose]
      have hmc_pos : (0 : ℝ) < (M.choose m_B : ℝ) := hs_choose ▸ hs_pos
      have hab : #(H.incEdges u) + #(H.incEdges v) ≤ M := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card
          (Finset.union_subset (H.incEdges_subset_edges u) (H.incEdges_subset_edges v))
      have hineq : (((M - #(H.incEdges u) - #(H.incEdges v)).choose m_B : ℝ) *
          (M.choose m_B : ℝ)) ≤
          ((M - #(H.incEdges u)).choose m_B : ℝ) * ((M - #(H.incEdges v)).choose m_B : ℝ) := by
        exact_mod_cast choose_sub_add_mul_le hab
      have hmul_ineq := mul_le_mul_of_nonneg_right hineq hmc_pos.le
      have hdiv : (((M - #(H.incEdges u) - #(H.incEdges v)).choose m_B : ℝ) / (M.choose m_B : ℝ)) ≤
          (((M - #(H.incEdges u)).choose m_B : ℝ) / (M.choose m_B : ℝ)) *
            (((M - #(H.incEdges v)).choose m_B : ℝ) / (M.choose m_B : ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hmc_pos (mul_pos hmc_pos hmc_pos)]
        linarith
      simp only [inv_mul_eq_div]; linarith
    · intro u _ v _ hndisj
      obtain ⟨e₀, he₀u, _⟩ := Finset.not_disjoint_iff.mp hndisj
      have he₀E : e₀ ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.mp he₀u).1
      have hle_single : ∑ B ∈ s, Z u B * Z v B ≤
          ∑ B ∈ s, if Disjoint ({e₀} : Finset E) B then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun B _ ↦ by
          simp only [Z, Finset.disjoint_singleton_left]
          by_cases h1 : Disjoint (H.incEdges u) B
          · have hnot : e₀ ∉ B := Finset.disjoint_left.mp h1 he₀u
            by_cases h2 : Disjoint (H.incEdges v) B <;> simp [h1, h2, hnot]
          · by_cases hnot : e₀ ∉ B <;> simp [h1, hnot]
      have hmc_pos : (0 : ℝ) < (M.choose m_B : ℝ) := hs_choose ▸ hs_pos
      have hsingle_val : (#s : ℝ)⁻¹ *
          (∑ B ∈ s, if Disjoint ({e₀} : Finset E) B then (1 : ℝ) else 0) = 1 - γ := by
        rw [hdisj_card _ (Finset.singleton_subset_iff.mpr he₀E), Finset.card_singleton,
          hs_choose, inv_mul_eq_div, div_eq_iff hmc_pos.ne']
        have hnat : (((M - 1).choose m_B : ℝ) * (M : ℝ)) =
            (M.choose m_B : ℝ) * ((M - m_B : ℕ) : ℝ) := by
          exact_mod_cast choose_pred_mul_eq hM_pos hm_le
        rw [Nat.cast_sub hm_le, hm_B] at hnat
        exact mul_right_cancel₀ hMr_pos.ne' (by linarith)
      have hez_nn : 0 ≤ ez u * ez v :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hs_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ by dsimp only [Z]; split_ifs <;> norm_num))
          (mul_nonneg (inv_nonneg.mpr hs_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ by dsimp only [Z]; split_ifs <;> norm_num))
      exact ((sub_le_self _ hez_nn).trans
        ((mul_le_mul_of_nonneg_left hle_single (inv_nonneg.mpr hs_pos.le)).trans_eq
          hsingle_val)).trans (one_sub_le_four_div_exp_sq_mul_log_sq hγ)
  let P : Finset E → Prop := fun B ↦
    (#(coveredVerts H B) : ℝ) / n ≤ meanB + vertexBoundA_i k r * n ^ (-η)
  rw [uniformOn_finset_real_eq_card_div]
  have hpart : (#(s.filter P) : ℝ) + (#(s.filter (fun B ↦ ¬ P B)) : ℝ) = (#s : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (p := P)
  have hgood_eq : (#(@Finset.filter (Finset E)
      (· ∈ {B | P B}) (Classical.decPred _) s) : ℝ) / (#s : ℝ) =
      1 - (#(s.filter (fun B ↦ ¬ P B)) : ℝ) / (#s : ℝ) := by
    have hfeq : @Finset.filter (Finset E) (· ∈ {B | P B}) (Classical.decPred _) s = s.filter P := by
      ext B; simp [P]
    rw [hfeq, eq_sub_iff_add_eq, ← add_div, hpart, div_self hs_pos.ne']
  change 1 - vertexBoundB_i k r γ * n ^ (-μ) ≤
    (#(@Finset.filter (Finset E) (· ∈ {B | P B}) (Classical.decPred _) s) : ℝ) / (#s : ℝ)
  rw [hgood_eq]
  suffices hbad : (#(s.filter (fun B ↦ ¬ P B)) : ℝ) / (#s : ℝ) ≤
      vertexBoundB_i k r γ * n ^ (-μ) by linarith
  set t : ℝ := k * d * n ^ (-η)
  have ht_pos : 0 < t := mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hn0 _)
  have hbad_le : (#(s.filter (fun B ↦ ¬ P B)) : ℝ) / (#s : ℝ) ≤
      ((#s : ℝ)⁻¹ * ∑ B ∈ s, ((#(coveredVerts H B) : ℝ) / n - meanU) ^ 2) / t ^ 2 := by
    rw [div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos ht_pos), mul_assoc, ← Finset.sum_boole]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    by_cases hBP : P B
    · simp only [hBP, not_true_eq_false, ↓reduceIte, zero_mul]
      exact sq_nonneg _
    · simp only [hBP, not_false_eq_true, ↓reduceIte, one_mul]
      have hgt : meanB + vertexBoundA_i k r * n ^ (-η) < (#(coveredVerts H B) : ℝ) / n :=
        not_le.mp hBP
      have hAi : vertexBoundA_i k r * n ^ (-η) = 2 * t := by
        dsimp only [t]; rw [vertexBoundA_i_def, ← hdrk]; ring
      exact pow_le_pow_left₀ ht_pos.le (by linarith [hmean_shift, hAi]) 2
  have hcomb : (Clog * d * k * n ^ (-(1 - β))) / t ^ 2 =
      (Clog / (k * d)) * n ^ (-(1 - β - 2 * η)) := by
    have htsq : t ^ 2 = k ^ 2 * d ^ 2 * n ^ (-2 * η) := by
      dsimp only [t]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (n ^ (-η)) 2, ← Real.rpow_mul hn0.le]
      congr 2; push_cast; ring
    have hrp : n ^ (-(1 - β)) / n ^ (-2 * η) = n ^ (-(1 - β - 2 * η)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; ring
    rw [htsq]
    calc (Clog * d * k * n ^ (-(1 - β))) / (k ^ 2 * d ^ 2 * n ^ (-2 * η))
        = (Clog * d * k / (k ^ 2 * d ^ 2)) * (n ^ (-(1 - β)) / n ^ (-2 * η)) := by ring
      _ = (Clog / (k * d)) * n ^ (-(1 - β - 2 * η)) := by
          rw [hrp]; congr 1; field_simp [(by linarith : k ≠ 0), (by linarith : d ≠ 0)]
  have hB_le : Clog / (k * d) ≤ vertexBoundB_i k r γ := by
    refine (div_le_self hClog_nn (one_le_mul_of_one_le_of_one_le hk1 hd1)).trans ?_
    dsimp only [Clog]; rw [vertexBoundB_i_def, ← hdrk, corThm0Const_def]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hn_exp : n ^ (-(1 - β - 2 * η)) ≤ n ^ (-μ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact hbad_le.trans (((div_le_div_of_nonneg_right hvar_le (sq_nonneg t)).trans_eq hcomb).trans
    (mul_le_mul hB_le hn_exp (Real.rpow_nonneg hn0.le _)
      ((div_nonneg hClog_nn (by linarith [one_le_mul_of_one_le_of_one_le hk1 hd1])).trans hB_le)))

/-- Grouped degree-distribution formulation of Proposition `PR:vertex-upper-bound-i`. -/
theorem prob_coveredVerts_uniform_le_grouped [DecidableEq V] [MeasurableSpace (Finset E)]
    [MeasurableSingletonClass (Finset E)] {H : MultiHypergraph V E} {m m_B : ℕ}
    {d_enum : Fin m → ℕ} {β γ η μ : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 ≤ avgUniformity H) (hd1 : 1 ≤ avgDegree H)
    (hd_inj : Function.Injective d_enum) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d_enum i)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hμ_le : μ ≤ 1 - β - 2 * η) (hm_B : (m_B : ℝ) = γ * (#H.edges : ℝ))
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    1 - vertexBoundB_i (avgUniformity H) (sparsity H) γ * (#H.verts : ℝ) ^ (-μ) ≤
      (ProbabilityTheory.uniformOn (H.edges.powersetCard m_B : Set (Finset E))).real
        {B | (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) ≤
          (∑ i : Fin m,
            ((#(H.verts.filter (fun v ↦ H.degree v = d_enum i)) : ℝ) / (#H.verts : ℝ)) *
              (1 - (1 - γ) ^ (d_enum i))) +
            vertexBoundA_i (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)} := by
  rw [← sum_verts_one_sub_pow_degree_eq_grouped hd_inj hd_cover γ]
  exact prob_coveredVerts_uniform_le hV hE hk1 hd1 hγ hη hμ_le hm_B hinc

end UniformVertexBound

/-! ### Section 4: Bernoulli edge-subset vertex coverage (`PR:vertex-upper-bound-flip`) -/

section BernoulliVertexBound

variable {V E : Type*}

private lemma sum_bernoulliWeight_coveredVerts_le_tight [DecidableEq V]
    {H : MultiHypergraph V E} {β γ η : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hd1 : 1 ≤ avgDegree H) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    1 - (1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)) *
        (#H.verts : ℝ) ^ (-(1 - β - 2 * η)) ≤
      ∑ B ∈ H.edges.powerset.filter (fun B ↦
          (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) ≤
            (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) +
              vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)),
        bernoulliWeight H.edges γ B := by
  classical
  set n : ℝ := (#H.verts : ℝ)
  set k : ℝ := avgUniformity H
  set r : ℝ := sparsity H
  set d : ℝ := avgDegree H
  have hγ0 : 0 < γ := hγ.1
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have hdrk : d = r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hk_pos : 0 < k := pos_of_mul_pos_right (hdrk ▸ hd0) hr_pos.le
  have hγ_icc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1.le, hγ.2.le⟩
  let Z : V → Finset E → ℝ := fun v B ↦ if Disjoint (H.incEdges v) B then 1 else 0
  let mz : V → ℝ := fun v ↦ (1 - γ) ^ (H.degree v)
  have hexpZ : ∀ v ∈ H.verts, bernoulliExpectation H.edges γ (Z v) = mz v := fun v _ ↦ by
    dsimp only [Z, mz]
    rw [bernoulliExpectation_indicator, sum_bernoulliWeight_filter_disjoint
      (H.incEdges_subset_edges v) γ, H.degree_def]
  set meanB : ℝ := (1 / n) * ∑ v ∈ H.verts, (1 - mz v)
  set Clog : ℝ := 4 / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)
  have hClog_nn : 0 ≤ Clog := (sub_pos.mpr hγ.2).le.trans (one_sub_le_four_div_exp_sq_mul_log_sq hγ)
  have hvar_le : bernoulliExpectation H.edges γ
      (fun B ↦ ((#(coveredVerts H B) : ℝ) / n - meanB) ^ 2) ≤
        Clog * d * k * n ^ (-(1 - β)) := by
    have hcongr : bernoulliExpectation H.edges γ
          (fun B ↦ ((#(coveredVerts H B) : ℝ) / n - meanB) ^ 2) =
        bernoulliExpectation H.edges γ
          (fun B ↦ (1 / n ^ 2) * ∑ p ∈ H.verts ×ˢ H.verts,
            (Z p.1 B - mz p.1) * (Z p.2 B - mz p.2)) := by
      rw [bernoulliExpectation_def, bernoulliExpectation_def]
      exact Finset.sum_congr rfl fun B hB ↦ congrArg (bernoulliWeight H.edges γ B * ·)
        (coveredVerts_div_sub_sq mz (Finset.mem_powerset.mp hB))
    rw [hcongr, bernoulliExpectation_mul_left, bernoulliExpectation_sum]
    have hpair : ∀ p ∈ H.verts ×ˢ H.verts,
        bernoulliExpectation H.edges γ (fun B ↦ (Z p.1 B - mz p.1) * (Z p.2 B - mz p.2)) =
          (1 - γ) ^ #(H.incEdges p.1 ∪ H.incEdges p.2) - mz p.1 * mz p.2 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
      have hexp_expand : (fun B ↦ (Z p.1 B - mz p.1) * (Z p.2 B - mz p.2)) =
          fun B ↦ (Z p.1 B * Z p.2 B - mz p.1 * Z p.2 B) + (-mz p.2 * Z p.1 B + mz p.1 * mz p.2) :=
        funext fun _ ↦ by ring
      have hprodZ : (fun B ↦ Z p.1 B * Z p.2 B) =
          fun B ↦ if Disjoint (H.incEdges p.1 ∪ H.incEdges p.2) B then (1 : ℝ) else 0 := by
        funext B; simp only [Z, Finset.disjoint_union_left]
        by_cases h1 : Disjoint (H.incEdges p.1) B <;> by_cases h2 : Disjoint (H.incEdges p.2) B <;>
          simp [h1, h2]
      rw [hexp_expand, bernoulliExpectation_add, bernoulliExpectation_sub, bernoulliExpectation_add,
        hprodZ, bernoulliExpectation_indicator,
        sum_bernoulliWeight_filter_disjoint
          (Finset.union_subset (H.incEdges_subset_edges p.1) (H.incEdges_subset_edges p.2)) γ,
        bernoulliExpectation_mul_left, bernoulliExpectation_mul_left, bernoulliExpectation_const,
        hexpZ p.1 hu, hexpZ p.2 hv]
      ring
    rw [Finset.sum_congr rfl hpair]
    refine div_sq_sum_vert_pairs_le hV hE hClog_nn hinc ?_ ?_
    · intro u _ v _ hd
      dsimp only [mz]
      rw [Finset.card_union_of_disjoint hd, H.degree_def, H.degree_def, pow_add, sub_self]
    · intro u _ v _ hnd
      obtain ⟨e₀, he₀u, _⟩ := Finset.not_disjoint_iff.mp hnd
      have hcard1 : 1 ≤ #(H.incEdges u ∪ H.incEdges v) :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_union_left _ he₀u⟩
      have hpow : (1 - γ) ^ #(H.incEdges u ∪ H.incEdges v) ≤ 1 - γ := by
        simpa using pow_le_pow_of_le_one (sub_pos.mpr hγ.2).le (by linarith) hcard1
      have hmz_nn : 0 ≤ mz u * mz v :=
        mul_nonneg (pow_nonneg (sub_pos.mpr hγ.2).le _) (pow_nonneg (sub_pos.mpr hγ.2).le _)
      exact ((sub_le_self _ hmz_nn).trans hpow).trans (one_sub_le_four_div_exp_sq_mul_log_sq hγ)
  let P : Finset E → Prop := fun B ↦
    (#(coveredVerts H B) : ℝ) / n ≤ meanB + vertexBoundA_flip k r * n ^ (-η)
  have hpart := Finset.sum_filter_add_sum_filter_not H.edges.powerset P (bernoulliWeight H.edges γ)
  rw [sum_bernoulliWeight_eq_one] at hpart
  set t : ℝ := vertexBoundA_flip k r * n ^ (-η)
  have hA_pos : 0 < vertexBoundA_flip k r := by rw [vertexBoundA_flip_def, ← hdrk]; nlinarith
  have ht_pos : 0 < t := mul_pos hA_pos (Real.rpow_pos_of_pos hn0 _)
  have hbad_le : ∑ B ∈ H.edges.powerset.filter (fun B ↦ ¬ P B), bernoulliWeight H.edges γ B ≤
      bernoulliExpectation H.edges γ
        (fun B ↦ ((#(coveredVerts H B) : ℝ) / n - meanB) ^ 2) / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht_pos), Finset.sum_mul, bernoulliExpectation_def,
      ← Finset.sum_filter_add_sum_filter_not H.edges.powerset P]
    have hgood_nn : 0 ≤ ∑ B ∈ H.edges.powerset.filter P,
        bernoulliWeight H.edges γ B * ((#(coveredVerts H B) : ℝ) / n - meanB) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (bernoulliWeight_nonneg hγ_icc) (sq_nonneg _)
    have hbad_pt : ∑ B ∈ H.edges.powerset.filter (fun B ↦ ¬ P B),
        bernoulliWeight H.edges γ B * t ^ 2 ≤
        ∑ B ∈ H.edges.powerset.filter (fun B ↦ ¬ P B),
          bernoulliWeight H.edges γ B * ((#(coveredVerts H B) : ℝ) / n - meanB) ^ 2 :=
      Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht_pos.le (by linarith [not_le.mp (Finset.mem_filter.mp hB).2]) 2)
        (bernoulliWeight_nonneg hγ_icc)
    linarith
  have hA_sq : 8 * d * k ≤ (vertexBoundA_flip k r) ^ 2 := by
    rw [vertexBoundA_flip_def, ← hdrk]
    have hid : (2 * k * d + d) ^ 2 - 8 * d * k =
        (d * (2 * k - 1)) ^ 2 + 8 * d * k * (d - 1) := by ring
    have hdk : 0 ≤ 8 * d * k * (d - 1) :=
      mul_nonneg (mul_nonneg (by positivity) hk_pos.le) (by linarith)
    linarith [sq_nonneg (d * (2 * k - 1)), hdk]
  have htsq_ge : 8 * d * k * n ^ (-2 * η) ≤ t ^ 2 := by
    dsimp only [t]
    rw [mul_pow, ← Real.rpow_natCast (n ^ (-η)) 2, ← Real.rpow_mul hn0.le,
      show -η * (2 : ℕ) = -2 * η by push_cast; ring]
    exact mul_le_mul_of_nonneg_right hA_sq (Real.rpow_nonneg hn0.le _)
  have hratio : (Clog * d * k * n ^ (-(1 - β))) / t ^ 2 ≤
      (1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)) * n ^ (-(1 - β - 2 * η)) := by
    have hlow_pos : 0 < 8 * d * k * n ^ (-2 * η) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hn0 _)
    refine (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg hClog_nn hd0.le) hk_pos.le)
        (Real.rpow_nonneg hn0.le _)) hlow_pos htsq_ge).trans_eq ?_
    have hrp : n ^ (-(1 - β)) / n ^ (-2 * η) = n ^ (-(1 - β - 2 * η)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; ring
    dsimp only [Clog]
    have hlog_ne : Real.log (1 - γ) ≠ 0 := (Real.log_neg (sub_pos.mpr hγ.2) (by linarith)).ne
    calc (4 / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) * d * k * n ^ (-(1 - β))) /
            (8 * d * k * n ^ (-2 * η))
        = (4 / (Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) * d * k / (8 * d * k)) *
            (n ^ (-(1 - β)) / n ^ (-2 * η)) := by ring
      _ = (1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)) * n ^ (-(1 - β - 2 * η)) := by
          rw [hrp]; congr 1
          field_simp [(Real.exp_pos 1).ne', hγ0.ne', hlog_ne, hd0.ne', hk_pos.ne']; ring
  linarith [hbad_le.trans ((div_le_div_of_nonneg_right hvar_le (sq_nonneg t)).trans hratio)]

private lemma inv_two_exp_log_sq_le_vertexBoundB_flip {k r γ : ℝ}
    (hd1 : 1 ≤ r * k) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) ≤ vertexBoundB_flip k r γ := by
  have hγ0 : 0 < γ := hγ.1
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hhalf0 : 0 < 1 - (1 / 2 : ℝ) * γ := by linarith [hγ.2]
  have hlog_le : Real.log (1 - γ) ≤ Real.log (1 - (1 / 2 : ℝ) * γ) :=
    Real.log_le_log h1γ0 (by linarith)
  have hlog_half_neg : Real.log (1 - (1 / 2 : ℝ) * γ) < 0 := Real.log_neg hhalf0 (by linarith)
  have hlog_sq : Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2 ≤ Real.log (1 - γ) ^ 2 := by
    simpa using pow_le_pow_left₀ (by linarith)
      (show -Real.log (1 - (1 / 2 : ℝ) * γ) ≤ -Real.log (1 - γ) by linarith) 2
  have hden1 : 0 < Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2 :=
    mul_pos (mul_pos (by positivity) hγ0) (sq_pos_of_ne_zero hlog_half_neg.ne)
  have hden_le : 2 * (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) ≤
      2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2 := by
    rw [show 2 * (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) =
        (2 * Real.exp 1 ^ 2 * γ) * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  rw [vertexBoundB_flip_def, corThm0Const_def]
  calc 1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)
      ≤ 1 / (2 * (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos hden1) hden_le
    _ = (1 / 2 : ℝ) / (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) := by ring
    _ ≤ 8 * 114 * (r * k) / (Real.exp 1 ^ 2 * γ * Real.log (1 - (1 / 2 : ℝ) * γ) ^ 2) + 2 :=
        (div_le_div_of_nonneg_right (show (1 / 2 : ℝ) ≤ 8 * 114 * (r * k) by linarith)
          hden1.le).trans (by linarith)

/-- **Proposition `PR:vertex-upper-bound-flip` (finite `bernoulliWeight` form)**: for a
multi-hypergraph `H` with `d = avgDegree H ≥ 1` and `|e| ≤ avgUniformity H * |V|^β` for all
`e ∈ H.edges`, the `γ`-Bernoulli weight of edge subsets `B ⊆ H.edges` with
`|V_H(B)| / |V| ≤ |V|⁻¹ ∑_{v ∈ V} (1 - (1 - γ)^deg(v)) + vertexBoundA_flip k r |V|^(-η)`
is at least `1 - vertexBoundB_flip k r γ |V|^(-μ)` whenever `μ ≤ 1 - β - 2 η`. -/
theorem sum_bernoulliWeight_coveredVerts_le [DecidableEq V]
    {H : MultiHypergraph V E} {β γ η μ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hd1 : 1 ≤ avgDegree H) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ_le : μ ≤ 1 - β - 2 * η)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    1 - vertexBoundB_flip (avgUniformity H) (sparsity H) γ * (#H.verts : ℝ) ^ (-μ) ≤
      ∑ B ∈ H.edges.powerset.filter (fun B ↦
          (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) ≤
            (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) +
              vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)),
        bernoulliWeight H.edges γ B := by
  have hγ0 : 0 < γ := hγ.1
  have hn1 : (1 : ℝ) ≤ (#H.verts : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hdrk : 1 ≤ sparsity H * avgUniformity H :=
    (avgDegree_eq_sparsity_mul_avgUniformity hV hE) ▸ hd1
  have htight := sum_bernoulliWeight_coveredVerts_le_tight hV hE hd1 hγ hinc (η := η)
  have hB := inv_two_exp_log_sq_le_vertexBoundB_flip hdrk hγ
  have hn_exp : (#H.verts : ℝ) ^ (-(1 - β - 2 * η)) ≤ (#H.verts : ℝ) ^ (-μ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  linarith [mul_le_mul hB hn_exp (Real.rpow_nonneg (by linarith) _) (le_trans (by positivity) hB)]

/-- **Proposition `PR:vertex-upper-bound-flip` (canonical `ProbabilityTheory.setBernoulli` form)**:
under `ProbabilityTheory.setBernoulli (H.edges : Set E) γ`, the vertex coverage fraction of
`restrictFinset H.edges B` concentrates below its expected value plus
`vertexBoundA_flip k r |V|^(-η)` with probability at least
`1 - vertexBoundB_flip k r γ |V|^(-μ)`. -/
theorem prob_coveredVerts_setBernoulli_le [DecidableEq V]
    {H : MultiHypergraph V E} {γ : unitInterval} {β η μ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hd1 : 1 ≤ avgDegree H) (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hμ_le : μ ≤ 1 - β - 2 * η)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    1 - vertexBoundB_flip (avgUniformity H) (sparsity H) (γ : ℝ) * (#H.verts : ℝ) ^ (-μ) ≤
      (ProbabilityTheory.setBernoulli (H.edges : Set E) γ).real
        {B : Set E | (#(coveredVerts H (restrictFinset H.edges B)) : ℝ) / (#H.verts : ℝ) ≤
          (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v))) +
            vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)} := by
  classical
  rw [setBernoulli_real_eq_sum_bernoulliWeight H.edges γ
    (fun B ↦ (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) ≤
      (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v))) +
        vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η))]
  exact sum_bernoulliWeight_coveredVerts_le hV hE hd1 hγ hμ_le hinc

/-- Grouped degree-distribution formulation of Proposition `PR:vertex-upper-bound-flip` under
`ProbabilityTheory.setBernoulli`. -/
theorem prob_coveredVerts_setBernoulli_le_grouped [DecidableEq V]
    {H : MultiHypergraph V E} {m : ℕ} {d_enum : Fin m → ℕ} {γ : unitInterval} {β η μ : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hd1 : 1 ≤ avgDegree H)
    (hd_inj : Function.Injective d_enum) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d_enum i)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hμ_le : μ ≤ 1 - β - 2 * η)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) :
    1 - vertexBoundB_flip (avgUniformity H) (sparsity H) (γ : ℝ) * (#H.verts : ℝ) ^ (-μ) ≤
      (ProbabilityTheory.setBernoulli (H.edges : Set E) γ).real
        {B : Set E | (#(coveredVerts H (restrictFinset H.edges B)) : ℝ) / (#H.verts : ℝ) ≤
          (∑ i : Fin m,
            ((#(H.verts.filter (fun v ↦ H.degree v = d_enum i)) : ℝ) / (#H.verts : ℝ)) *
               (1 - (1 - (γ : ℝ)) ^ (d_enum i))) +
            vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)} := by
  rw [← sum_verts_one_sub_pow_degree_eq_grouped hd_inj hd_cover (γ : ℝ)]
  exact prob_coveredVerts_setBernoulli_le hV hE hd1 hγ hμ_le hinc

end BernoulliVertexBound

/-! ### Section 5: Pre-rewiring confinement lower bound (`TH:pre-lower-bound-i`) and regular-uniform
corollary (`CR:lower_bound_for_reg_unif`) -/

section PreLowerBound

variable {V E : Type*}

private lemma bernoulliExpectation_card_div_edges {H : MultiHypergraph V E}
    (hE : H.edges.Nonempty) (γ : ℝ) :
    bernoulliExpectation H.edges γ (fun B ↦ (#B : ℝ) / (#H.edges : ℝ)) = γ := by
  classical
  have hEne : (#H.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  have hcongr : ∑ B ∈ H.edges.powerset, bernoulliWeight H.edges γ B * ((#B : ℝ) / (#H.edges : ℝ)) =
      ∑ B ∈ H.edges.powerset, bernoulliWeight H.edges γ B *
        ((#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, if ({e} : Finset E) ⊆ B then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun B hB ↦ congrArg (bernoulliWeight H.edges γ B * ·) ?_
    have hBsub : B ⊆ H.edges := Finset.mem_powerset.mp hB
    have hcardB : (#B : ℝ) = ∑ e ∈ H.edges, if ({e} : Finset E) ⊆ B then (1 : ℝ) else 0 := by
      simp only [Finset.singleton_subset_iff, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hBsub]
    rw [div_eq_inv_mul, hcardB]
  rw [bernoulliExpectation_def, hcongr, ← bernoulliExpectation_def, bernoulliExpectation_mul_left,
    bernoulliExpectation_sum]
  have hterm : ∀ e ∈ H.edges,
      bernoulliExpectation H.edges γ (fun B ↦ if ({e} : Finset E) ⊆ B then (1 : ℝ) else 0) =
        γ := fun e he ↦ by
    rw [bernoulliExpectation_indicator,
      sum_bernoulliWeight_filter_subset (Finset.singleton_subset_iff.mpr he) γ,
      Finset.card_singleton, pow_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hEne, one_mul]

private lemma inv_two_exp_log_sq_le_sharp {k r δ γ : ℝ}
    (hd1 : 1 ≤ r * k) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ0 : δ / (2 * (r * k)) ≤ γ) (hγ1 : γ < 1) :
    1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) ≤
      256 * corThm0Const * (r * k) ^ 4 / (Real.exp 1 ^ 2 * δ ^ 3) := by
  set d : ℝ := r * k
  have hd0 : 0 < d := by linarith
  have hδ0 : 0 < δ := hδ.1
  have hγ_pos : 0 < γ := (div_pos hδ0 (by positivity)).trans_le hγ0
  have hneg_log : γ ≤ -Real.log (1 - γ) := by
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hγ1)]
  have hlog_sq : γ ^ 2 ≤ Real.log (1 - γ) ^ 2 := by
    simpa using pow_le_pow_left₀ hγ_pos.le hneg_log 2
  have hγ3 : (δ / (2 * d)) ^ 3 ≤ γ * Real.log (1 - γ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hγ0 3).trans
      (by linarith [mul_le_mul_of_nonneg_left hlog_sq hγ_pos.le, show γ * γ ^ 2 = γ ^ 3 by ring])
  have hlow_pos : 0 < 2 * Real.exp 1 ^ 2 * (δ / (2 * d)) ^ 3 := by positivity
  have hden_le : 2 * Real.exp 1 ^ 2 * (δ / (2 * d)) ^ 3 ≤
      2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2 := by
    rw [mul_assoc (2 * Real.exp 1 ^ 2) γ]
    exact mul_le_mul_of_nonneg_left hγ3 (by positivity)
  have hd_coef : 4 * d ^ 3 ≤ 256 * 114 * d ^ 4 := by
    have hd34 : d ^ 3 ≤ d ^ 4 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd0.le 3)
    linarith [pow_nonneg hd0.le 3, hd34]
  rw [corThm0Const_def]
  calc 1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)
      ≤ 1 / (2 * Real.exp 1 ^ 2 * (δ / (2 * d)) ^ 3) :=
        div_le_div_of_nonneg_left zero_le_one hlow_pos hden_le
    _ = 4 * d ^ 3 / (Real.exp 1 ^ 2 * δ ^ 3) := by
        field_simp [(Real.exp_pos 1).ne', hδ0.ne', hd0.ne']; ring
    _ ≤ 256 * 114 * d ^ 4 / (Real.exp 1 ^ 2 * δ ^ 3) :=
        div_le_div_of_nonneg_right hd_coef (by positivity)

private lemma exists_gamma_confinement_expectation_ge [DecidableEq V]
    {H : MultiHypergraph V E} {δt : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 ≤ avgUniformity H) (hd1 : 1 ≤ avgDegree H)
    (hδt_mem : δt ∈ Set.Ioo (0 : ℝ) 1)
    (hsum_deg_lt : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg)) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      δt / avgDegree H ≤ γ ∧
      (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) = δt ∧
      f_kr (avgUniformity H) (sparsity H) δt ≤
        bernoulliExpectation H.edges γ (fun B ↦ confinementProb H (coveredVerts H B)) := by
  classical
  set n : ℝ := (#H.verts : ℝ)
  set k : ℝ := avgUniformity H
  set r : ℝ := sparsity H
  set d : ℝ := avgDegree H
  have hn0 : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := by linarith
  have hdrk : d = r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE
  have hr_eq : r = d / k := (sparsity_def H).trans (card_edges_div_card_verts_eq hV hE hk0.ne')
  have hdeg_ge1 : ∀ v ∈ H.verts, 1 ≤ H.degree v := by
    rcases hmin_or_reg with hmin3 | ⟨d_reg, hreg⟩
    · exact fun v hv ↦ le_trans (by norm_num) (hmin3 v hv)
    · have hd_eq := avgDegree_of_isRegular hV hreg
      have hd_reg1 : 1 ≤ d_reg := by exact_mod_cast (hd_eq ▸ hd1 : (1 : ℝ) ≤ (d_reg : ℝ))
      exact fun v hv ↦ hreg v hv ▸ hd_reg1
  let Dset : Finset ℕ := H.verts.image H.degree
  let m : ℕ := #Dset
  let φ : Fin m ≃ Dset := (Fintype.equivFinOfCardEq (Fintype.card_coe Dset)).symm
  let d_enum : Fin m → ℕ := fun i ↦ (φ i).1
  let x : Fin m → ℝ := fun i ↦ (d_enum i : ℝ)
  let u : Fin m → ℝ := fun i ↦ (#(H.verts.filter (fun v ↦ H.degree v = d_enum i)) : ℝ) / n
  have hd_inj : Function.Injective d_enum := Subtype.val_injective.comp φ.injective
  have hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d_enum i := fun v hv ↦
    ⟨φ.symm ⟨H.degree v, Finset.mem_image_of_mem _ hv⟩, by simp [d_enum]⟩
  have hd_mem : ∀ i : Fin m, ∃ v ∈ H.verts, H.degree v = d_enum i := fun i ↦
    Finset.mem_image.mp (φ i).2
  have hu_nn : ∀ i, 0 ≤ u i := fun _ ↦ div_nonneg (Nat.cast_nonneg _) hn0.le
  have hu_sum : ∑ i, u i = 1 := by
    have h1 := sum_verts_eq_grouped hd_inj hd_cover (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    dsimp only [u, n]
    rw [← h1, one_div_mul_cancel hn0.ne']
  have hx1 : ∀ i, 1 ≤ x i := fun i ↦ by
    obtain ⟨v, hv, hdv⟩ := hd_mem i
    dsimp only [x]; exact_mod_cast hdv ▸ hdeg_ge1 v hv
  have hd_sum : d = ∑ i, x i * u i := by
    have h1 := sum_verts_eq_grouped hd_inj hd_cover (fun deg ↦ (deg : ℝ))
    rw [one_div_mul_eq_div, ← avgDegree_def] at h1
    exact h1.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  obtain ⟨γ, ⟨hγ_mem, hγ_eq⟩, _⟩ :=
    existsUnique_gamma hu_nn hu_sum (fun i ↦ lt_of_lt_of_le zero_lt_one (hx1 i)) hδt_mem
  have hγ_verts : (1 / n) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) = δt := by
    rw [sum_verts_one_sub_pow_degree_eq_grouped hd_inj hd_cover γ]
    exact (Finset.sum_congr rfl fun i _ ↦ by dsimp only [u, x]; rw [Real.rpow_natCast]).trans hγ_eq
  have hgb := gamma_bounds hu_nn hu_sum zero_lt_one hx1 hd_sum hγ_mem hγ_eq
  have hγ_lo : δt / d ≤ γ := by
    have hlow1 : δt / d ≤ 1 - (1 - δt) ^ (1 / d) := by
      rcases eq_or_lt_of_le hd1 with hd_eq1 | hd_gt1
      · simp only [← hd_eq1, div_one, Real.rpow_one, sub_sub_cancel, le_refl]
      · have hlt := mul_lt_one_sub_rpow (one_div_pos.mpr hd0) ((div_lt_one hd0).mpr hd_gt1)
          hδt_mem.1 hδt_mem.2
        rw [mul_one_div] at hlt; exact hlt.le
    exact hlow1.trans hgb.1
  refine ⟨γ, hγ_mem, hγ_lo, hγ_verts, ?_⟩
  simp only [confinementProb_def]
  let γI : unitInterval := ⟨γ, hγ_mem.1.le, hγ_mem.2.le⟩
  rcases hmin_or_reg with hmin3 | ⟨d_reg, hreg⟩
  · have hdeg2 : ∀ v ∈ H.verts, 2 ≤ H.degree v :=
      fun v hv ↦ le_trans (by norm_num) (hmin3 v hv)
    have hx3 : ∀ i, 3 ≤ x i := fun i ↦ by
      obtain ⟨v, hv, hdv⟩ := hd_mem i
      dsimp only [x]; exact_mod_cast hdv ▸ hmin3 v hv
    have hgrp := bernoulliExpectation_confinedEdges_div_ge_grouped hV hE hdeg2 hsum_deg_lt
      hd_inj hd_cover (γ := γI) hγ_mem
    have hopt := (hard_optimization hu_nn hu_sum hk0 hx3 hd_sum hr_eq hγ_mem hγ_eq).1
    have hopt_eq : optF u x r γ =
        γ + (1 - γ) * ∏ i : Fin m, (1 - (1 - γ) ^ (d_enum i - 1)) ^ (u i * x i / r) := by
      rw [optF_def]; congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
      obtain ⟨v, hv, hdv⟩ := hd_mem i
      have hd1_i : 1 ≤ d_enum i := hdv ▸ hdeg_ge1 v hv
      have h1 : x i - 1 = ((d_enum i - 1 : ℕ) : ℝ) := by
        dsimp only [x]; rw [Nat.cast_sub hd1_i, Nat.cast_one]
      rw [h1, Real.rpow_natCast]
    exact hopt.trans (hopt_eq.trans_le hgrp)
  · have hd_eq := avgDegree_of_isRegular hV hreg
    have hd_reg1 : 1 ≤ d_reg := by exact_mod_cast (hd_eq ▸ hd1 : (1 : ℝ) ≤ (d_reg : ℝ))
    rcases eq_or_lt_of_le hd_reg1 with hd_eq1 | hd_gt1
    · subst hd_eq1
      push_cast at hd_eq
      have hdrk1 : r * k = 1 := by linarith [hdrk, hd_eq]
      rw [f_kr_eq_self_of_mul_eq_one hk0.ne' hdrk1]
      have hγ_δt : γ = δt := by
        have h1 : (1 / n) * (n * (1 - (1 - γ) ^ 1)) = δt := by
          rw [← hγ_verts, Finset.sum_congr rfl fun v hv ↦ by rw [hreg v hv],
            Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc, one_div_mul_cancel hn0.ne', one_mul, pow_one, sub_sub_cancel] at h1
        exact h1
      conv_lhs => rw [← hγ_δt, ← bernoulliExpectation_card_div_edges hE γ]
      exact bernoulliExpectation_mono ⟨hγ_mem.1.le, hγ_mem.2.le⟩ fun B hB ↦
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card
            (subset_confinedEdges_coveredVerts (Finset.mem_powerset.mp hB))))
          (Nat.cast_nonneg _)
    · have hd_reg2 : 2 ≤ d_reg := hd_gt1
      have hd_gt1' : 1 < d := by
        have : (2 : ℝ) ≤ (d_reg : ℝ) := by exact_mod_cast hd_reg2
        linarith [hd_eq]
      have hsum_reg : ∀ e ∈ H.edges, #(H.inc e) * (d_reg - 1) < #H.edges := fun e he ↦ by
        have := hsum_deg_lt e he
        rwa [Finset.sum_congr rfl fun v hv ↦ by rw [hreg v (H.inc_subset_verts he hv)],
          Finset.sum_const, smul_eq_mul] at this
      have hreg_exp := bernoulliExpectation_confinedEdges_div_ge_regular hV hE hreg hd_reg2
        hsum_reg (γ := γI) hγ_mem
      have hγ_rpow : γ = 1 - (1 - δt) ^ (1 / d) := by
        have h1 : 1 - (1 - γ) ^ d_reg = δt := by
          have h2 : (1 / n) * (n * (1 - (1 - γ) ^ d_reg)) = δt := by
            rw [← hγ_verts, Finset.sum_congr rfl fun v hv ↦ by rw [hreg v hv],
              Finset.sum_const, nsmul_eq_mul]
          rwa [← mul_assoc, one_div_mul_cancel hn0.ne', one_mul] at h2
        have hpow : (1 - γ) ^ d = 1 - δt := by
          rw [show d = (d_reg : ℝ) from hd_eq, Real.rpow_natCast]; linarith
        have hinv : 1 - γ = (1 - δt) ^ (1 / d) := by
          rw [← hpow, ← Real.rpow_mul (sub_pos.mpr hγ_mem.2).le,
            mul_one_div_cancel hd0.ne', Real.rpow_one]
        linarith
      have hconst := hard_optimization_const_eval (m := 1) (u := fun _ ↦ (1 : ℝ))
        (Fin.sum_univ_one _) hd_gt1' hk0 hr_eq hδt_mem hγ_rpow
      have hopt1 : optF (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ d) r γ =
          γ + (1 - γ) * (1 - (1 - γ) ^ (d_reg - 1)) ^ ((d_reg : ℝ) / r) := by
        rw [optF_def, Fin.prod_univ_one, one_mul, show d = (d_reg : ℝ) from hd_eq,
          show ((d_reg : ℝ) - 1) = ((d_reg - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hd_reg1, Nat.cast_one],
          Real.rpow_natCast]
      rw [← hconst, hopt1]; exact hreg_exp

/-- Sharp-constant form of `TH:pre-lower-bound-i` without the `+ 2` slack term in
`preLowerBoundB`, yielding the exact `2^{12} C_{cor:thm0} / e²` coefficient in §5.3. -/
theorem exists_subset_confinementProb_ge_pre_sharp [DecidableEq V]
    {H : MultiHypergraph V E} {α β δ η : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 ≤ avgUniformity H) (hd1 : 1 ≤ avgDegree H)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hμ_pos : 0 < (1 - α - β - η) * (1 - 2 * η) - α)
    (hμ_le : (1 - α - β - η) * (1 - 2 * η) - α ≤ 1 - β - 2 * η)
    (hdeg : ∀ v ∈ H.verts, (H.degree v : ℝ) ≤ avgDegree H * (#H.verts : ℝ) ^ α)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : preLowerBoundN (avgUniformity H) (sparsity H) δ α β η ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          preLowerBoundA (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η) -
          (512 * corThm0Const * (sparsity H * avgUniformity H) ^ 4 /
            (Real.exp 1 ^ 2 * δ ^ 3)) *
            (#H.verts : ℝ) ^ (-((1 - α - β - η) * (1 - 2 * η) - α)) ≤
        confinementProb H A := by
  classical
  set n : ℝ := (#H.verts : ℝ)
  set k : ℝ := avgUniformity H
  set r : ℝ := sparsity H
  set d : ℝ := avgDegree H
  set μ : ℝ := (1 - α - β - η) * (1 - 2 * η) - α
  set Bsharp : ℝ := 512 * corThm0Const * (r * k) ^ 4 / (Real.exp 1 ^ 2 * δ ^ 3)
  have hδ0 : 0 < δ := hδ.1
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := by linarith
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hdrk : d = r * k := avgDegree_eq_sparsity_mul_avgUniformity hV hE
  have hr_ge : 1 / k ≤ r := (div_le_iff₀ hk0).mpr (hdrk ▸ hd1)
  by_cases hB_big : 1 ≤ Bsharp * n ^ (-μ)
  · refine ⟨∅, Finset.empty_subset _, by simp [mul_nonneg hδ0.le hn0.le], ?_⟩
    have hf1 : f_kr k r δ ≤ 1 := (f_kr_mem_Icc hk0 hr_ge ⟨hδ0.le, hδ.2.le⟩).2
    have hA_nn : 0 ≤ preLowerBoundA k r * n ^ (-η) :=
      mul_nonneg (by rw [preLowerBoundA_def, ← hdrk]; positivity) (Real.rpow_nonneg hn0.le _)
    linarith [confinementProb_nonneg H ∅]
  push Not at hB_big
  rw [preLowerBoundN_def] at hn
  set ε : ℝ := vertexBoundA_flip k r * n ^ (-η)
  have hAf_pos : 0 < vertexBoundA_flip k r := by rw [vertexBoundA_flip_def, ← hdrk]; nlinarith
  have hε_pos : 0 < ε := mul_pos hAf_pos (Real.rpow_pos_of_pos hn0 _)
  have hε_le : ε ≤ δ / 2 := by
    have hN4 : (2 * vertexBoundA_flip k r / δ) ^ (η⁻¹) ≤ n := by
      rw [← show (4 * (r * k) * k + 2 * (r * k)) / δ = 2 * vertexBoundA_flip k r / δ by
        rw [vertexBoundA_flip_def]; ring]
      exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
    have hbase_pos : 0 < 2 * vertexBoundA_flip k r / δ := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hN4 hη.1.le
    rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hη.1.ne', Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn0.le (-η))
    rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero] at hmul
    have hdiv1 : 2 * ε / δ ≤ 1 := by
      dsimp only [ε]; linarith [hmul, show 2 * (vertexBoundA_flip k r * n ^ (-η)) / δ =
        2 * vertexBoundA_flip k r / δ * n ^ (-η) by ring]
    linarith [(div_le_one hδ0).mp hdiv1]
  set δt : ℝ := δ - ε
  have hδt_half : δ / 2 ≤ δt := by dsimp only [δt]; linarith
  have hδt_mem : δt ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by dsimp only [δt]; linarith [hδ.2]⟩
  have hdeg_ge1 : ∀ v ∈ H.verts, 1 ≤ H.degree v := by
    rcases hmin_or_reg with hmin3 | ⟨d_reg, hreg⟩
    · exact fun v hv ↦ le_trans (by norm_num) (hmin3 v hv)
    · have hd_eq := avgDegree_of_isRegular hV hreg
      have hd_reg1 : 1 ≤ d_reg := by exact_mod_cast (hd_eq ▸ hd1 : (1 : ℝ) ≤ (d_reg : ℝ))
      exact fun v hv ↦ hreg v hv ▸ hd_reg1
  have hsum_deg_lt : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges := by
    have h1αβ : 0 < 1 - α - β := by
      have h2η : 0 < 1 - 2 * η := by linarith [hη.2]
      have : 0 < 1 - α - β - η := pos_of_mul_pos_left (by linarith [hμ_pos, hα.1]) h2η.le
      linarith [hη.1]
    have hN5 : k ^ (2 * (1 - α - β)⁻¹) ≤ n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hk2_le : k ^ 2 ≤ n ^ (1 - α - β) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hk0.le _) hN5 h1αβ.le
      rwa [← Real.rpow_mul hk0.le, mul_assoc, inv_mul_cancel₀ h1αβ.ne', mul_one,
        Real.rpow_two] at hpow
    have hrk2 : r * k ^ 2 * n ^ (α + β) ≤ (#H.edges : ℝ) := by
      have hrn : r * n = (#H.edges : ℝ) := by
        dsimp only [r]; rw [sparsity_def, div_mul_cancel₀ _ hn0.ne']
      calc r * k ^ 2 * n ^ (α + β) = (r * n ^ (α + β)) * k ^ 2 := by ring
        _ ≤ (r * n ^ (α + β)) * n ^ (1 - α - β) :=
            mul_le_mul_of_nonneg_left hk2_le
              (mul_nonneg hr_pos.le (Real.rpow_nonneg hn0.le _))
        _ = r * (n ^ (α + β) * n ^ (1 - α - β)) := by ring
        _ = r * n := by
            rw [← Real.rpow_add hn0, show α + β + (1 - α - β) = 1 by ring, Real.rpow_one]
        _ = (#H.edges : ℝ) := hrn
    intro e he
    rcases (H.inc e).eq_empty_or_nonempty with hemp | hinc_ne
    · rw [hemp, Finset.sum_empty]; exact Finset.card_pos.mpr hE
    · suffices hreal : ((∑ v ∈ H.inc e, (H.degree v - 1) : ℕ) : ℝ) < (#H.edges : ℝ) by
        exact_mod_cast hreal
      rw [Nat.cast_sum]
      calc ∑ v ∈ H.inc e, ((H.degree v - 1 : ℕ) : ℝ)
          < ∑ _v ∈ H.inc e, (d * n ^ α) := Finset.sum_lt_sum_of_nonempty hinc_ne fun v hv ↦ by
            have hvV := H.inc_subset_verts he hv
            rw [Nat.cast_sub (hdeg_ge1 v hvV), Nat.cast_one]; linarith [hdeg v hvV]
        _ = (#(H.inc e) : ℝ) * (d * n ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k * n ^ β) * (d * n ^ α) :=
            mul_le_mul_of_nonneg_right (hinc e he) (mul_nonneg hd0.le (Real.rpow_nonneg hn0.le _))
        _ = r * k ^ 2 * n ^ (α + β) := by
            rw [hdrk]
            calc (k * n ^ β) * (r * k * n ^ α) = r * k ^ 2 * (n ^ β * n ^ α) := by ring
              _ = r * k ^ 2 * n ^ (α + β) := by rw [← Real.rpow_add hn0, add_comm]
        _ ≤ (#H.edges : ℝ) := hrk2
  obtain ⟨γ, hγ_mem, hγ_lo0, hγ_verts, hexp_ge⟩ :=
    exists_gamma_confinement_expectation_ge hV hE hk1 hd1 hδt_mem hsum_deg_lt hmin_or_reg
  have hγ_lo : δ / (2 * d) ≤ γ :=
    ((le_of_eq (by ring : δ / (2 * d) = (δ / 2) / d)).trans
      (div_le_div_of_nonneg_right hδt_half hd0.le)).trans hγ_lo0
  let γI : unitInterval := ⟨γ, hγ_mem.1.le, hγ_mem.2.le⟩
  set b : ℝ := (1 / 2 : ℝ) * Bsharp * n ^ (-μ)
  have hb_coef_nn : 0 ≤ Bsharp := by dsimp only [Bsharp]; rw [corThm0Const_def, ← hdrk]; positivity
  have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) hb_coef_nn) (Real.rpow_nonneg hn0.le _)
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have htight := sum_bernoulliWeight_coveredVerts_le_tight hV hE hd1 hγ_mem hinc (η := η)
  rw [show (1 / n) * (∑ v ∈ H.verts, (1 - (1 - γ) ^ (H.degree v))) + ε = δ by
    rw [hγ_verts]; dsimp only [δt]; ring] at htight
  have hcoef_b : (1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2)) *
      n ^ (-(1 - β - 2 * η)) ≤ b := by
    have hγ0 : 0 < γ := hγ_mem.1
    have h1 : 1 / (2 * Real.exp 1 ^ 2 * γ * Real.log (1 - γ) ^ 2) ≤ (1 / 2 : ℝ) * Bsharp :=
      (inv_two_exp_log_sq_le_sharp (hdrk ▸ hd1) hδ (hdrk ▸ hγ_lo) hγ_mem.2).trans_eq
        (by dsimp only [Bsharp]; ring)
    have h2 : n ^ (-(1 - β - 2 * η)) ≤ n ^ (-μ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact (mul_le_mul h1 h2 (Real.rpow_nonneg hn0.le _)
      (le_trans (by positivity) h1)).trans_eq (by dsimp only [b])
  have hP_ge : 1 - b ≤ ∑ B ∈ H.edges.powerset.filter
      (fun B ↦ (#(coveredVerts H B) : ℝ) / n ≤ δ), bernoulliWeight H.edges γ B := by
    linarith [htight, hcoef_b]
  obtain ⟨B, _, hBP, hBX⟩ := exists_bernoulli_ge_expectation_sub_two_mul
    (U := H.edges) (γ := γI)
    (X := fun B ↦ confinementProb H (coveredVerts H B))
    (P := fun B ↦ (#(coveredVerts H B) : ℝ) / n ≤ δ)
    (fun B _ ↦ ⟨confinementProb_nonneg H _, confinementProb_le_one H _⟩)
    hb0 hb1 hP_ge
  refine ⟨coveredVerts H B, coveredVerts_subset_verts H B, (div_le_iff₀ hn0).mp hBP, ?_⟩
  have hlip := abs_f_kr_sub_f_kr_le hk1 hr_ge ⟨hδ0.le, hδ.2.le⟩ ⟨hδt_mem.1.le, hδt_mem.2.le⟩
  rw [show |δ - δt| = ε by dsimp only [δt]; rw [sub_sub_cancel, abs_of_pos hε_pos]] at hlip
  have hA_eq : k * ε = preLowerBoundA k r * n ^ (-η) := by
    dsimp only [ε]; rw [← mul_assoc, ← preLowerBoundA_eq]
  have h2b : 2 * b = Bsharp * n ^ (-μ) := by dsimp only [b]; ring
  linarith [le_abs_self (f_kr k r δ - f_kr k r δt), hlip, hA_eq, hexp_ge, hBX, h2b]

/-- **Theorem `TH:pre-lower-bound-i`**: for a multi-hypergraph `H` with `k = avgUniformity H ≥ 1`,
`d = avgDegree H ≥ 1`, `r = sparsity H`, vertex degrees bounded by `d |V|^α`, hyperedge sizes
bounded by `k |V|^β`, and either minimum vertex degree at least `3` or regularity, if
`preLowerBoundN k r δ α β η ≤ |V|` (`α ∈ [0, 1 / 2)`, `δ ∈ (0, 1)`, `η ∈ (0, 1 / 2)`,
`0 < μ ≤ 1 - β - 2 η` where `μ = (1 - α - β - η)(1 - 2 η) - α`), there exists `A ⊆ H.verts` with
`#A ≤ δ |V|` and
`f_kr k r δ - preLowerBoundA k r |V|^(-η) - preLowerBoundB k r δ |V|^(-μ)` at most
`confinementProb H A`. -/
theorem exists_subset_confinementProb_ge_pre [DecidableEq V]
    {H : MultiHypergraph V E} {α β δ η : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk1 : 1 ≤ avgUniformity H) (hd1 : 1 ≤ avgDegree H)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hμ_pos : 0 < (1 - α - β - η) * (1 - 2 * η) - α)
    (hμ_le : (1 - α - β - η) * (1 - 2 * η) - α ≤ 1 - β - 2 * η)
    (hdeg : ∀ v ∈ H.verts, (H.degree v : ℝ) ≤ avgDegree H * (#H.verts : ℝ) ^ α)
    (hinc : ∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β)
    (hmin_or_reg : (∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg))
    (hn : preLowerBoundN (avgUniformity H) (sparsity H) δ α β η ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (avgUniformity H) (sparsity H) δ -
          preLowerBoundA (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η) -
          preLowerBoundB (avgUniformity H) (sparsity H) δ *
            (#H.verts : ℝ) ^ (-((1 - α - β - η) * (1 - 2 * η) - α)) ≤
        confinementProb H A := by
  obtain ⟨A, hAsub, hAcard, hAconf⟩ := exists_subset_confinementProb_ge_pre_sharp hV hE hk1 hd1
    hα hδ hη hμ_pos hμ_le hdeg hinc hmin_or_reg hn
  refine ⟨A, hAsub, hAcard, le_trans ?_ hAconf⟩
  have hnn : 0 ≤ (#H.verts : ℝ) ^ (-((1 - α - β - η) * (1 - 2 * η) - α)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [preLowerBoundB_def]
  linarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hnn]

/-- **Corollary `CR:lower_bound_for_reg_unif`**: for any `d_reg`-regular `k`-uniform
multi-hypergraph `H` (`k ≥ 2`) with at least one edge, `δ ∈ (0, 1)`, `η ∈ (0, 1 / 2)`, and
`regUnifLowerBoundN (sparsity H) k δ η ≤ |V|`, there exists `A ⊆ H.verts` with `#A ≤ δ |V|` and
`f_kr k (sparsity H) δ - preLowerBoundA k (sparsity H) |V|^(-η) -
preLowerBoundB k (sparsity H) δ |V|^(-(1 - η)(1 - 2 η)) ≤ confinementProb H A`. -/
theorem exists_subset_confinementProb_ge_reg_unif [DecidableEq V]
    {H : MultiHypergraph V E} {k d_reg : ℕ} {δ η : ℝ}
    (hE : H.edges.Nonempty) (hk : 2 ≤ k)
    (hunif : H.IsUniform k) (hreg : H.IsRegular d_reg)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn : regUnifLowerBoundN (sparsity H) (k : ℝ) δ η ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, (#A : ℝ) ≤ δ * (#H.verts : ℝ) ∧
      f_kr (k : ℝ) (sparsity H) δ -
          preLowerBoundA (k : ℝ) (sparsity H) * (#H.verts : ℝ) ^ (-η) -
          preLowerBoundB (k : ℝ) (sparsity H) δ *
            (#H.verts : ℝ) ^ (-(1 - η) * (1 - 2 * η)) ≤
        confinementProb H A := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < #(H.inc e₀))
  have hv₀V : v₀ ∈ H.verts := H.inc_subset_verts he₀ hv₀
  have hV : H.verts.Nonempty := ⟨v₀, hv₀V⟩
  have hk_eq : avgUniformity H = (k : ℝ) := avgUniformity_of_isUniform ⟨e₀, he₀⟩ hunif
  have hd_eq : avgDegree H = (d_reg : ℝ) := avgDegree_of_isRegular hV hreg
  have hd_reg1 : 1 ≤ d_reg := by
    rw [← hreg v₀ hv₀V, H.degree_def]
    exact Finset.card_pos.mpr ⟨e₀, MultiHypergraph.mem_incEdges_iff.mpr ⟨he₀, hv₀⟩⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ avgUniformity H := by rw [hk_eq]; linarith
  have hd1 : 1 ≤ avgDegree H := by rw [hd_eq]; exact_mod_cast hd_reg1
  have hμ_pos : 0 < (1 - (0 : ℝ) - 0 - η) * (1 - 2 * η) - 0 := by
    linarith [mul_pos (show 0 < 1 - η by linarith [hη.2]) (show 0 < 1 - 2 * η by linarith [hη.2])]
  have hμ_le : (1 - (0 : ℝ) - 0 - η) * (1 - 2 * η) - 0 ≤ 1 - 0 - 2 * η := by
    nlinarith [hη.1, hη.2]
  have hn_pre : preLowerBoundN (avgUniformity H) (sparsity H) δ 0 0 η ≤ (#H.verts : ℝ) := by
    rw [hk_eq]
    exact (preLowerBoundN_zero_le_regUnifLowerBoundN
      (sparsity_pos hV ⟨e₀, he₀⟩) hk2 hδ hη).trans hn
  have hpre := exists_subset_confinementProb_ge_pre hV ⟨e₀, he₀⟩ hk1 hd1
    (by norm_num : (0 : ℝ) ∈ Set.Ico 0 (1 / 2)) hδ hη hμ_pos hμ_le
    (fun v hv ↦ by simp [hd_eq, hreg v hv])
    (fun e he ↦ by simp [hk_eq, hunif e he])
    (Or.inr ⟨d_reg, hreg⟩) hn_pre
  rwa [hk_eq, show -((1 - (0 : ℝ) - 0 - η) * (1 - 2 * η) - 0) = -(1 - η) * (1 - 2 * η) by ring]
    at hpre

end PreLowerBound

end

end Papers.arxiv_2601_20039
