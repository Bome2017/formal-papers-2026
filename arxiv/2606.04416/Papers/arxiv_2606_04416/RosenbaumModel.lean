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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2606_04416.MatchedDesign

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rosenbaum Odds Sensitivity Model and Sensitivity Polyhedron

Formalization of the Rosenbaum odds sensitivity model, uniform randomization at $\Gamma = 1$,
pre-conditioning logistic odds bounds and matched-design conditioning equivalence, and the
polyhedral sensitivity set $\mathcal{P}_\Gamma$ from Sections 2.1--2.2 and 3.2 of Bekerman, Mehta,
Hasson, Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Exponentially tilted and uniform randomization laws** (`tiltedAssignmentProb`, `tiltedMarginal`,
  `tiltedAssignmentProb_one`, `tiltedMarginal_one`, `productAssignmentProb`,
  `tiltedAssignmentProb_eq_prod_tiltedMarginal`, `tailProb_tilted_le_sharpNull_of_compositeNull`):
  Rosenbaum exponential tilt, reduction at $\Gamma = 1$ to uniform randomization $1 / |\Omega|$ and
  marginal probability $1 / n_i$, product factorization, and worst-case sharp-null tail dominance.
- **Pre-conditioning odds-ratio equivalence** (`preMatchedProb`, `preMatchedProb_oddsRatio_bounds`,
  `condMatchedProb_eq_tiltedAssignmentProb`): logistic treatment assignment bounds
  $\Gamma^{-1} \le \text{odds ratio} \le \Gamma$ and exact conditioning identity recovering the
  matched-set tilt independently of stratum intercepts.
- **Sensitivity polyhedron $\mathcal{P}_\Gamma$** (`sensitivityPolyhedron`,
  `tiltedMarginal_mem_sensitivityPolyhedron`, `exists_unitCube_tiltedMarginal_eq`,
  `sensitivityPolyhedron_nonempty`, `convex_sensitivityPolyhedron`,
  `isCompact_sensitivityPolyhedron`, `sensitivityPolyhedron_mono`): exact characterization of
  marginal probabilities induced by unit-cube confounders $u \in [0, 1]^N$, together with
  nonemptiness, convexity, compactness, and monotonicity in $\Gamma$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`):
  - Section 2.1 (line 213, uniform randomization): `tiltedAssignmentProb_one`,
    `tiltedMarginal_one`.
  - Section 2.2 (`\eqref{sensitivity-model1}`, `\eqref{sensitivity-model2}`,
    `\eqref{null-distribution}`): `preMatchedProb`, `preMatchedProb_oddsRatio_bounds`,
    `condMatchedProb_eq_tiltedAssignmentProb`, `tiltedAssignmentProb`, `tiltedMarginal`,
    `tiltedAssignmentProb_eq_prod_tiltedMarginal`, `tailProb_tilted_le_sharpNull_of_compositeNull`.
  - Section 3.2 (`subsec:weighted-stats`): `sensitivityPolyhedron`,
    `tiltedMarginal_mem_sensitivityPolyhedron`, `exists_unitCube_tiltedMarginal_eq`,
    `sensitivityPolyhedron_nonempty`, `convex_sensitivityPolyhedron`,
    `isCompact_sensitivityPolyhedron`, `sensitivityPolyhedron_mono`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

open Finset
open scoped BigOperators

@[expose] public section

private lemma continuous_sum_finset_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exp_log_mul_sub_bounds {Γ a b : ℝ} (hΓ : 1 ≤ Γ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    1 / Γ ≤ Real.exp (Real.log Γ * (a - b)) ∧ Real.exp (Real.log Γ * (a - b)) ≤ Γ := by
  have hΓpos : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ
  have hlog_nonneg : 0 ≤ Real.log Γ := Real.log_nonneg hΓ
  have hdiff_le : a - b ≤ 1 := by linarith [ha.2, hb.1]
  have hdiff_ge : -1 ≤ a - b := by linarith [ha.1, hb.2]
  constructor
  · have hexp_ge : Real.exp (-Real.log Γ) ≤ Real.exp (Real.log Γ * (a - b)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hinv : Real.exp (-Real.log Γ) = 1 / Γ := by
      rw [Real.exp_neg, Real.exp_log hΓpos, one_div]
    rwa [hinv] at hexp_ge
  · have hexp_le : Real.exp (Real.log Γ * (a - b)) ≤ Real.exp (Real.log Γ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rwa [Real.exp_log hΓpos] at hexp_le

section RosenbaumSensitivity

variable {I : ℕ} {n : Fin I → ℕ}

/-- Rosenbaum exponentially tilted treatment assignment probability
`\pi_\Gamma(u)(z) = \exp(\log \Gamma \cdot z^\top u) / \sum_b \exp(\log \Gamma \cdot b^\top u)`. -/
noncomputable def tiltedAssignmentProb (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) : ℝ :=
  Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), z i j * u i j) /
    ∑ b : MatchedAssignment I n,
      Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j)

/-- Definitional equality for `tiltedAssignmentProb`. -/
theorem tiltedAssignmentProb_def (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    tiltedAssignmentProb Γ u z =
      Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), z i j * u i j) /
        ∑ b : MatchedAssignment I n,
          Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j) := rfl

/-- Marginal conditional treatment assignment probability in matched set `i` under the Rosenbaum
exponential tilt: `\exp(\log \Gamma \cdot u_{ij}) / \sum_{j'} \exp(\log \Gamma \cdot u_{ij'})`. -/
noncomputable def tiltedMarginal (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (i : Fin I) (j : Fin (n i)) : ℝ :=
  Real.exp (Real.log Γ * u i j) / ∑ j' : Fin (n i), Real.exp (Real.log Γ * u i j')

/-- Definitional equality for `tiltedMarginal`. -/
theorem tiltedMarginal_def (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (i : Fin I) (j : Fin (n i)) :
    tiltedMarginal Γ u i j =
      Real.exp (Real.log Γ * u i j) / ∑ j' : Fin (n i), Real.exp (Real.log Γ * u i j') := rfl

/-- At `\Gamma = 1`, the Rosenbaum assignment probability reduces to the uniform randomization
distribution `1 / |\Omega|` on `MatchedAssignment I n`. -/
@[simp]
theorem tiltedAssignmentProb_one (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    tiltedAssignmentProb 1 u z = 1 / (Fintype.card (MatchedAssignment I n) : ℝ) := by
  simp [tiltedAssignmentProb]

/-- At `\Gamma = 1`, the marginal treatment assignment probability in matched set `i` reduces to
the uniform stratum probability `1 / n_i`. -/
@[simp]
theorem tiltedMarginal_one (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (i : Fin I) (j : Fin (n i)) :
    tiltedMarginal 1 u i j = 1 / (n i : ℝ) := by
  simp [tiltedMarginal]

/-- Product assignment probability
`\pi(\varrho)(z) = \prod_{i=1}^I \sum_{j=1}^{n_i} z_{ij} \varrho_{ij}`
induced by stratum-level marginal probabilities `\varrho`. -/
def productAssignmentProb (ϱ : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) : ℝ :=
  ∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j

/-- Definitional equality for `productAssignmentProb`. -/
theorem productAssignmentProb_def (ϱ : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    productAssignmentProb ϱ z = ∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j := rfl

@[simp, grind =]
theorem productAssignmentProb_apply (ϱ : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    productAssignmentProb ϱ z = ∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j := rfl

/-- `productAssignmentProb ϱ z` equals the product over strata of `ϱ i (treatedIndex z i)`. -/
theorem productAssignmentProb_eq_prod_treatedIndex (ϱ : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    productAssignmentProb ϱ z = ∏ i : Fin I, ϱ i (treatedIndex z i) := by
  rw [productAssignmentProb_apply]
  exact Finset.prod_congr rfl fun i _ ↦ sum_mul_eq_treatedIndex z i (ϱ i)

private lemma sum_prod_treatedIndex (g : ∀ i : Fin I, Fin (n i) → ℝ) :
    (∑ z : MatchedAssignment I n, ∏ i : Fin I, g i (treatedIndex z i)) =
      ∏ i : Fin I, ∑ j : Fin (n i), g i j := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (matchedAssignmentEquiv I n)
    (fun z : MatchedAssignment I n ↦ ∏ i : Fin I, g i (treatedIndex z i))
    (fun f : (i : Fin I) → Fin (n i) ↦ ∏ i : Fin I, g i (f i))
    fun _ ↦ by simp only [matchedAssignmentEquiv_apply]

/-- Every tilted assignment probability `tiltedAssignmentProb Γ u z` is strictly positive. -/
theorem tiltedAssignmentProb_pos (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) : 0 < tiltedAssignmentProb Γ u z :=
  div_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) (Finset.single_le_sum
    (fun b _ ↦ (Real.exp_pos (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j)).le)
    (Finset.mem_univ z)))

/-- Every tilted assignment probability `tiltedAssignmentProb Γ u z` is nonnegative. -/
theorem tiltedAssignmentProb_nonneg (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) : 0 ≤ tiltedAssignmentProb Γ u z :=
  (tiltedAssignmentProb_pos Γ u z).le

/-- When `MatchedAssignment I n` is nonempty, `tiltedAssignmentProb Γ u` sums to `1`. -/
theorem sum_tiltedAssignmentProb_eq_one_of_nonempty [Nonempty (MatchedAssignment I n)]
    (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ) :
    ∑ z : MatchedAssignment I n, tiltedAssignmentProb Γ u z = 1 := by
  obtain ⟨z₀⟩ := ‹Nonempty (MatchedAssignment I n)›
  have hpos : 0 < ∑ b : MatchedAssignment I n,
      Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j) :=
    lt_of_lt_of_le (Real.exp_pos _) (Finset.single_le_sum
      (fun b _ ↦ (Real.exp_pos (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j)).le)
      (Finset.mem_univ z₀))
  simp_rw [tiltedAssignmentProb]; rw [← Finset.sum_div, div_self hpos.ne']

/-- When every matched set has positive size `0 < n i`, `tiltedAssignmentProb Γ u` sums to `1`. -/
theorem sum_tiltedAssignmentProb_eq_one (hn : ∀ i, 0 < n i)
    (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ) :
    ∑ z : MatchedAssignment I n, tiltedAssignmentProb Γ u z = 1 :=
  @sum_tiltedAssignmentProb_eq_one_of_nonempty I n (nonempty_matchedAssignment_of_pos hn) Γ u

/-- For `0 < Γ`, `tiltedAssignmentProb Γ u z` equals the `Γ`-power ratio
`\Gamma^{z^\top u} / \sum_{b \in \Omega} \Gamma^{b^\top u}`. -/
theorem tiltedAssignmentProb_eq_rpow_div {Γ : ℝ} (hΓ : 0 < Γ)
    (u : ∀ i : Fin I, Fin (n i) → ℝ) (z : MatchedAssignment I n) :
    tiltedAssignmentProb Γ u z =
      Γ ^ (∑ i : Fin I, ∑ j : Fin (n i), z i j * u i j) /
        ∑ b : MatchedAssignment I n, Γ ^ (∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j) := by
  simp_rw [tiltedAssignmentProb, Real.rpow_def_of_pos hΓ]

/-- Every marginal tilted probability `tiltedMarginal Γ u i j` is strictly positive. -/
theorem tiltedMarginal_pos (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (i : Fin I) (j : Fin (n i)) : 0 < tiltedMarginal Γ u i j :=
  div_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) (Finset.single_le_sum
    (fun j' _ ↦ (Real.exp_pos (Real.log Γ * u i j')).le) (Finset.mem_univ j)))

/-- Every marginal tilted probability `tiltedMarginal Γ u i j` is nonnegative. -/
theorem tiltedMarginal_nonneg (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (i : Fin I) (j : Fin (n i)) : 0 ≤ tiltedMarginal Γ u i j :=
  (tiltedMarginal_pos Γ u i j).le

/-- Within any inhabited matched set `i`, the marginal tilted probabilities sum to `1`. -/
theorem sum_tiltedMarginal_eq_one (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (i : Fin I) (j₀ : Fin (n i)) :
    ∑ j : Fin (n i), tiltedMarginal Γ u i j = 1 := by
  have hpos : 0 < ∑ j' : Fin (n i), Real.exp (Real.log Γ * u i j') :=
    lt_of_lt_of_le (Real.exp_pos _) (Finset.single_le_sum
      (fun j' _ ↦ (Real.exp_pos (Real.log Γ * u i j')).le) (Finset.mem_univ j₀))
  simp_rw [tiltedMarginal]; rw [← Finset.sum_div, div_self hpos.ne']

/-- When `∀ i, 0 < n i`, the marginal tilted probabilities in each stratum `i` sum to `1`. -/
theorem sum_tiltedMarginal_eq_one_of_pos (hn : ∀ i, 0 < n i)
    (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ) (i : Fin I) :
    ∑ j : Fin (n i), tiltedMarginal Γ u i j = 1 :=
  sum_tiltedMarginal_eq_one Γ u i ⟨0, hn i⟩

/-- For `0 < Γ`, `tiltedMarginal Γ u i j` equals `\Gamma^{u_{ij}} / \sum_{j'} \Gamma^{u_{ij'}}`. -/
theorem tiltedMarginal_eq_rpow_div {Γ : ℝ} (hΓ : 0 < Γ)
    (u : ∀ i : Fin I, Fin (n i) → ℝ) (i : Fin I) (j : Fin (n i)) :
    tiltedMarginal Γ u i j = Γ ^ u i j / ∑ j' : Fin (n i), Γ ^ u i j' := by
  simp_rw [tiltedMarginal, Real.rpow_def_of_pos hΓ]

/-- Product factorization of the tilted assignment distribution across matched sets:
`\pi_\Gamma(u)(z) = \prod_{i=1}^I \sum_{j=1}^{n_i} z_{ij} \varrho_{ij}(\Gamma, u)`. -/
theorem tiltedAssignmentProb_eq_prod_tiltedMarginal (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    tiltedAssignmentProb Γ u z =
      ∏ i : Fin I, ∑ j : Fin (n i), z i j * tiltedMarginal Γ u i j := by
  have hprod : ∀ b : MatchedAssignment I n,
      Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j) =
      ∏ i : Fin I, Real.exp (Real.log Γ * u i (treatedIndex b i)) := fun b ↦ by
    have hsum : ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j =
        ∑ i : Fin I, u i (treatedIndex b i) :=
      Finset.sum_congr rfl fun i _ ↦ sum_mul_eq_treatedIndex b i (u i)
    rw [hsum, Finset.mul_sum, Real.exp_sum]
  have hden :
      (∑ b : MatchedAssignment I n,
        Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j)) =
      ∏ i : Fin I, ∑ j' : Fin (n i), Real.exp (Real.log Γ * u i j') := by
    simp_rw [hprod]
    exact sum_prod_treatedIndex (fun i j ↦ Real.exp (Real.log Γ * u i j))
  rw [tiltedAssignmentProb, hprod z, hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sum_mul_eq_treatedIndex z i (tiltedMarginal Γ u i), tiltedMarginal]

/-- Product-measure form of `tiltedAssignmentProb_eq_prod_tiltedMarginal`. -/
theorem tiltedAssignmentProb_eq_productAssignmentProb (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    tiltedAssignmentProb Γ u z = productAssignmentProb (tiltedMarginal Γ u) z :=
  tiltedAssignmentProb_eq_prod_tiltedMarginal Γ u z

/-- Under any product assignment law `\pi(\varrho)` with `\forall i, \sum_j \varrho_{ij} = 1`,
the total probability mass over `\Omega` equals `1`. -/
theorem sum_productAssignmentProb_eq_one {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hsum : ∀ i, ∑ j, ϱ i j = 1) :
    ∑ z : MatchedAssignment I n, productAssignmentProb ϱ z = 1 := by
  simp_rw [productAssignmentProb_eq_prod_treatedIndex, sum_prod_treatedIndex]
  exact Finset.prod_eq_one fun i _ ↦ hsum i

/-- Under any product assignment law `\pi(\varrho)` with `\forall i, \sum_j \varrho_{ij} = 1`,
the expected value of `z i j` equals `\varrho i j`. -/
theorem sum_mul_productAssignmentProb_eq {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hsum : ∀ i, ∑ j, ϱ i j = 1) (i : Fin I) (j : Fin (n i)) :
    ∑ z : MatchedAssignment I n, z i j * productAssignmentProb ϱ z = ϱ i j := by
  classical
  let g : ∀ i' : Fin I, Fin (n i') → ℝ :=
    fun i' j' ↦ if hi : i' = i then (if j' = hi ▸ j then ϱ i j else 0) else ϱ i' j'
  have hterm : ∀ z : MatchedAssignment I n,
      z i j * productAssignmentProb ϱ z = ∏ i' : Fin I, g i' (treatedIndex z i') := by
    intro z; rw [productAssignmentProb_eq_prod_treatedIndex]
    by_cases hzi : j = treatedIndex z i
    · rw [(eq_one_iff_treatedIndex z i j).mpr hzi, one_mul]
      refine Finset.prod_congr rfl fun i' _ ↦ ?_
      by_cases hi : i' = i
      · subst hi; simp [g, hzi]
      · simp [g, hi]
    · rw [eq_zero_of_ne_treatedIndex z hzi, zero_mul]; symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hne : treatedIndex z i ≠ j := fun h ↦ hzi h.symm
      simp [g, hne]
  simp_rw [hterm, sum_prod_treatedIndex]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro i' _ hi
    have hrow : ∑ j' : Fin (n i'), g i' j' = ∑ j' : Fin (n i'), ϱ i' j' :=
      Finset.sum_congr rfl fun j' _ ↦ by simp [g, hi]
    rw [hrow, hsum i']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Summing `tiltedAssignmentProb Γ u z` over assignments where subject `(i, j)` is treated
(`z i j = 1`) recovers `tiltedMarginal Γ u i j`. -/
theorem sum_tiltedAssignmentProb_filter_eq_tiltedMarginal (hn : ∀ i', 0 < n i')
    (Γ : ℝ) (u : ∀ i' : Fin I, Fin (n i') → ℝ) (i : Fin I) (j : Fin (n i)) :
    ∑ z ∈ Finset.univ.filter (fun z : MatchedAssignment I n ↦ z i j = 1),
      tiltedAssignmentProb Γ u z = tiltedMarginal Γ u i j := by
  classical
  have hfilter :
      (∑ z ∈ Finset.univ.filter (fun z : MatchedAssignment I n ↦ z i j = 1),
        tiltedAssignmentProb Γ u z) =
      ∑ z : MatchedAssignment I n, z i j * tiltedAssignmentProb Γ u z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases z.apply_zero_or_one i j with h0 | h1 <;> [simp [h0]; simp [h1]]
  rw [hfilter]
  simp_rw [tiltedAssignmentProb_eq_productAssignmentProb]
  exact sum_mul_productAssignmentProb_eq (sum_tiltedMarginal_eq_one_of_pos hn Γ u) i j

/-- Weighted expectation of `z i j` under `tiltedAssignmentProb Γ u` equals
`tiltedMarginal Γ u i j`. -/
theorem sum_mul_tiltedAssignmentProb_eq_tiltedMarginal (hn : ∀ i', 0 < n i')
    (Γ : ℝ) (u : ∀ i' : Fin I, Fin (n i') → ℝ) (i : Fin I) (j : Fin (n i)) :
    ∑ z : MatchedAssignment I n, z i j * tiltedAssignmentProb Γ u z =
      tiltedMarginal Γ u i j := by
  simp_rw [tiltedAssignmentProb_eq_productAssignmentProb]
  exact sum_mul_productAssignmentProb_eq (sum_tiltedMarginal_eq_one_of_pos hn Γ u) i j

/-- Worst-case sharp-null tail-probability bound (`\eqref{null-distribution}`) specialized to the
Rosenbaum exponentially tilted assignment distribution `tiltedAssignmentProb Γ u`. -/
theorem tailProb_tilted_le_sharpNull_of_compositeNull {K : ℕ}
    {po : MatchedPotentialOutcomes I K n} {k : Fin K} (hnull : CompositeOneSidedNull po k)
    {q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ}
    (hq : IsEffectIncreasing q) (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ) (v : ℝ) :
    ∑ z : MatchedAssignment I n,
      {z' : MatchedAssignment I n |
        v ≤ ∑ i, ∑ j, z' i j * q (fun i j ↦ realizedResponse po z' i j k) i j}.indicator
        (tiltedAssignmentProb Γ u) z ≤
    ∑ z : MatchedAssignment I n,
      {z' : MatchedAssignment I n |
        v ≤ ∑ i, ∑ j, z' i j * q (fun i j ↦ po.control i j k) i j}.indicator
        (tiltedAssignmentProb Γ u) z :=
  tailProb_le_sharpNull_of_compositeNull hnull hq (tiltedAssignmentProb_nonneg Γ u) v

/-- The Rosenbaum sensitivity polyhedron `\mathcal{P}_\Gamma` consisting of stratum-wise
probability vectors `\varrho` satisfying `\sum_j \varrho_{ij} = 1`, `0 \le \varrho_{ij}`, and
`\varrho_{ij} \le \Gamma \varrho_{ij'}` for all `i, j, j'`. -/
def sensitivityPolyhedron (I : ℕ) (n : Fin I → ℕ) (Γ : ℝ) :
    Set (∀ i : Fin I, Fin (n i) → ℝ) :=
  { ϱ | (∀ i, ∑ j, ϱ i j = 1) ∧ (∀ i j, 0 ≤ ϱ i j) ∧ (∀ i j j', ϱ i j ≤ Γ * ϱ i j') }

/-- Definitional equality for `sensitivityPolyhedron`. -/
theorem sensitivityPolyhedron_def (I : ℕ) (n : Fin I → ℕ) (Γ : ℝ) :
    sensitivityPolyhedron I n Γ =
      { ϱ | (∀ i, ∑ j, ϱ i j = 1) ∧ (∀ i j, 0 ≤ ϱ i j) ∧ (∀ i j j', ϱ i j ≤ Γ * ϱ i j') } :=
  rfl

@[simp, grind =]
theorem mem_sensitivityPolyhedron_iff (I : ℕ) (n : Fin I → ℕ) (Γ : ℝ)
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    ϱ ∈ sensitivityPolyhedron I n Γ ↔
      (∀ i, ∑ j, ϱ i j = 1) ∧ (∀ i j, 0 ≤ ϱ i j) ∧ (∀ i j j', ϱ i j ≤ Γ * ϱ i j') :=
  Iff.rfl

/-- Any element `\varrho \in \mathcal{P}_\Gamma` forces every matched set size `n i` to be
positive. -/
theorem pos_of_mem_sensitivityPolyhedron {Γ : ℝ} {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hϱ : ϱ ∈ sensitivityPolyhedron I n Γ) (i : Fin I) : 0 < n i := by
  by_contra hle
  have h0 : n i = 0 := Nat.eq_zero_of_not_pos hle
  have hsum := hϱ.1 i; simp [h0] at hsum

/-- Every coordinate `\varrho i j` of a point `\varrho \in \mathcal{P}_\Gamma` is strictly
positive. -/
theorem sensitivityPolyhedron_pos_of_mem {Γ : ℝ} {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hϱ : ϱ ∈ sensitivityPolyhedron I n Γ) (i : Fin I) (j : Fin (n i)) :
    0 < ϱ i j := by
  by_contra hle; push Not at hle
  have hj0 : ϱ i j = 0 := le_antisymm hle (hϱ.2.1 i j)
  have hall0 : ∀ j', ϱ i j' = 0 := fun j' ↦ by
    have h1 := hϱ.2.2 i j' j; rw [hj0, mul_zero] at h1
    exact le_antisymm h1 (hϱ.2.1 i j')
  have hsum := hϱ.1 i; simp [hall0] at hsum

/-- Every coordinate `\varrho i j` of a point `\varrho \in \mathcal{P}_\Gamma` is at most `1`. -/
theorem sensitivityPolyhedron_le_one_of_mem {Γ : ℝ} {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hϱ : ϱ ∈ sensitivityPolyhedron I n Γ) (i : Fin I) (j : Fin (n i)) :
    ϱ i j ≤ 1 := by
  have hle : ϱ i j ≤ ∑ j' : Fin (n i), ϱ i j' :=
    Finset.single_le_sum (fun j' _ ↦ hϱ.2.1 i j') (Finset.mem_univ j)
  simpa [hϱ.1 i] using hle

/-- For `1 ≤ Γ` and `u ∈ [0, 1]^N`, the ratio of conditional treatment probabilities within any
matched set `i` lies in `[1 / Γ, Γ]`. -/
theorem tiltedMarginal_ratio_bounds {Γ : ℝ} (hΓ : 1 ≤ Γ)
    {u : ∀ i : Fin I, Fin (n i) → ℝ} (hu : ∀ i j, u i j ∈ Set.Icc 0 1)
    (i : Fin I) (j j' : Fin (n i)) :
    1 / Γ ≤ tiltedMarginal Γ u i j / tiltedMarginal Γ u i j' ∧
      tiltedMarginal Γ u i j / tiltedMarginal Γ u i j' ≤ Γ := by
  have hden_pos : 0 < ∑ j'' : Fin (n i), Real.exp (Real.log Γ * u i j'') :=
    lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum
        (fun j'' _ ↦ (Real.exp_pos (Real.log Γ * u i j'')).le) (Finset.mem_univ j))
  have hratio : tiltedMarginal Γ u i j / tiltedMarginal Γ u i j' =
      Real.exp (Real.log Γ * (u i j - u i j')) := by
    rw [tiltedMarginal, tiltedMarginal, div_div_div_cancel_right₀ hden_pos.ne',
      ← Real.exp_sub, mul_sub]
  rw [hratio]
  exact exp_log_mul_sub_bounds hΓ (hu i j) (hu i j')

/-- For `∀ i, 0 < n i`, `1 ≤ Γ`, and `u ∈ [0, 1]^N`, `tiltedMarginal Γ u` belongs to
`sensitivityPolyhedron I n Γ`. -/
theorem tiltedMarginal_mem_sensitivityPolyhedron (hn : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    {u : ∀ i : Fin I, Fin (n i) → ℝ} (hu : ∀ i j, u i j ∈ Set.Icc 0 1) :
    tiltedMarginal Γ u ∈ sensitivityPolyhedron I n Γ := by
  refine ⟨fun i ↦ sum_tiltedMarginal_eq_one_of_pos hn Γ u i,
    fun i j ↦ tiltedMarginal_nonneg Γ u i j, fun i j j' ↦ ?_⟩
  exact (div_le_iff₀ (tiltedMarginal_pos Γ u i j')).mp (tiltedMarginal_ratio_bounds hΓ hu i j j').2

private lemma sum_eq_add_of_card_two {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 2) {a b : α} (hab : a ≠ b) (f : α → ℝ) :
    ∑ x : α, f x = f a + f b := by
  classical
  have huniv : ({a, b} : Finset α) = Finset.univ :=
    Finset.eq_univ_of_card {a, b} (by rw [Finset.card_pair hab, hcard])
  rw [← huniv, Finset.sum_pair hab]

/-- In a matched pair (`n i = 2`) with distinct subjects `j ≠ j'`, the conditional odds ratio of
`tiltedMarginal Γ u` equals the square of the conditional probability ratio. -/
theorem tiltedMarginal_pair_oddsRatio_eq_sq (Γ : ℝ) (u : ∀ i : Fin I, Fin (n i) → ℝ)
    {i : Fin I} (hni : n i = 2) {j j' : Fin (n i)} (hjj' : j ≠ j') :
    (tiltedMarginal Γ u i j * (1 - tiltedMarginal Γ u i j')) /
        (tiltedMarginal Γ u i j' * (1 - tiltedMarginal Γ u i j)) =
      (tiltedMarginal Γ u i j / tiltedMarginal Γ u i j') ^ 2 := by
  classical
  have hsum : tiltedMarginal Γ u i j + tiltedMarginal Γ u i j' = 1 := by
    rw [← sum_eq_add_of_card_two (by simp [hni]) hjj' (tiltedMarginal Γ u i)]
    exact sum_tiltedMarginal_eq_one Γ u i j
  have h1 : 1 - tiltedMarginal Γ u i j' = tiltedMarginal Γ u i j := by linarith
  have h2 : 1 - tiltedMarginal Γ u i j = tiltedMarginal Γ u i j' := by linarith
  rw [h1, h2]; ring

/-- In a matched pair (`n i = 2`) with `1 ≤ Γ` and `u ∈ [0, 1]^N`, the conditional odds ratio of
`tiltedMarginal Γ u` lies in `[1 / Γ^2, Γ^2]`. -/
theorem tiltedMarginal_pair_oddsRatio_bounds {Γ : ℝ} (hΓ : 1 ≤ Γ)
    {u : ∀ i : Fin I, Fin (n i) → ℝ} (hu : ∀ i j, u i j ∈ Set.Icc 0 1)
    {i : Fin I} (hni : n i = 2) {j j' : Fin (n i)} (hjj' : j ≠ j') :
    1 / Γ ^ 2 ≤
        (tiltedMarginal Γ u i j * (1 - tiltedMarginal Γ u i j')) /
          (tiltedMarginal Γ u i j' * (1 - tiltedMarginal Γ u i j)) ∧
      (tiltedMarginal Γ u i j * (1 - tiltedMarginal Γ u i j')) /
          (tiltedMarginal Γ u i j' * (1 - tiltedMarginal Γ u i j)) ≤ Γ ^ 2 := by
  rw [tiltedMarginal_pair_oddsRatio_eq_sq Γ u hni hjj']
  obtain ⟨hlo, hhi⟩ := tiltedMarginal_ratio_bounds hΓ hu i j j'
  have hinv : 0 ≤ 1 / Γ := by positivity
  refine ⟨?_, pow_le_pow_left₀ (le_trans hinv hlo) hhi 2⟩
  simpa [one_div, inv_pow] using pow_le_pow_left₀ hinv hlo 2

/-- Pre-conditioning Rosenbaum logistic assignment probability
`\exp(\kappa_i + \log \Gamma \cdot u_{ij}) / (1 + \exp(\kappa_i + \log \Gamma \cdot u_{ij}))`
prior to conditioning on the matched-set event `\mathcal{Z}`. -/
noncomputable def preMatchedProb (Γ : ℝ) (κ : Fin I → ℝ)
    (u : ∀ i : Fin I, Fin (n i) → ℝ) (i : Fin I) (j : Fin (n i)) : ℝ :=
  Real.exp (κ i + Real.log Γ * u i j) / (1 + Real.exp (κ i + Real.log Γ * u i j))

/-- Every pre-conditioning probability `preMatchedProb Γ κ u i j` is strictly positive. -/
theorem preMatchedProb_pos (Γ : ℝ) (κ : Fin I → ℝ)
    (u : ∀ i : Fin I, Fin (n i) → ℝ) (i : Fin I) (j : Fin (n i)) :
    0 < preMatchedProb Γ κ u i j := div_pos (Real.exp_pos _) (by positivity)

/-- Every pre-conditioning probability `preMatchedProb Γ κ u i j` is strictly less than `1`. -/
theorem preMatchedProb_lt_one (Γ : ℝ) (κ : Fin I → ℝ)
    (u : ∀ i : Fin I, Fin (n i) → ℝ) (i : Fin I) (j : Fin (n i)) :
    preMatchedProb Γ κ u i j < 1 := by
  rw [preMatchedProb, div_lt_one (by positivity)]; linarith

/-- Pre-conditioning Rosenbaum odds-ratio bound: for `1 ≤ Γ` and `u ∈ [0, 1]^N`, the unconditional
odds ratio between any two subjects `j, j'` in matched set `i` lies in `[1 / Γ, Γ]`. -/
theorem preMatchedProb_oddsRatio_bounds {Γ : ℝ} (hΓ : 1 ≤ Γ) (κ : Fin I → ℝ)
    {u : ∀ i : Fin I, Fin (n i) → ℝ} (hu : ∀ i j, u i j ∈ Set.Icc 0 1)
    (i : Fin I) (j j' : Fin (n i)) :
    1 / Γ ≤
        (preMatchedProb Γ κ u i j * (1 - preMatchedProb Γ κ u i j')) /
          (preMatchedProb Γ κ u i j' * (1 - preMatchedProb Γ κ u i j)) ∧
      (preMatchedProb Γ κ u i j * (1 - preMatchedProb Γ κ u i j')) /
          (preMatchedProb Γ κ u i j' * (1 - preMatchedProb Γ κ u i j)) ≤ Γ := by
  have hodds : ∀ m : Fin (n i),
      preMatchedProb Γ κ u i m / (1 - preMatchedProb Γ κ u i m) =
        Real.exp (κ i + Real.log Γ * u i m) := fun m ↦ by
    have hden : 1 + Real.exp (κ i + Real.log Γ * u i m) ≠ 0 := by positivity
    rw [preMatchedProb]; field_simp [hden]; ring
  have hdiv :
      (preMatchedProb Γ κ u i j * (1 - preMatchedProb Γ κ u i j')) /
        (preMatchedProb Γ κ u i j' * (1 - preMatchedProb Γ κ u i j)) =
      (preMatchedProb Γ κ u i j / (1 - preMatchedProb Γ κ u i j)) /
        (preMatchedProb Γ κ u i j' / (1 - preMatchedProb Γ κ u i j')) := by
    field_simp [sub_ne_zero.mpr (preMatchedProb_lt_one Γ κ u i j).ne',
      sub_ne_zero.mpr (preMatchedProb_lt_one Γ κ u i j').ne',
      (preMatchedProb_pos Γ κ u i j').ne']
  rw [show (preMatchedProb Γ κ u i j * (1 - preMatchedProb Γ κ u i j')) /
      (preMatchedProb Γ κ u i j' * (1 - preMatchedProb Γ κ u i j)) =
      Real.exp (Real.log Γ * (u i j - u i j')) by
    rw [hdiv, hodds j, hodds j', ← Real.exp_sub]; ring_nf]
  exact exp_log_mul_sub_bounds hΓ (hu i j) (hu i j')

/-- Conditioning independent Bernoulli assignments with probabilities `preMatchedProb Γ κ u i j`
on the matched-set event `\Omega` yields `tiltedAssignmentProb Γ u z` independently of `\kappa`. -/
theorem condMatchedProb_eq_tiltedAssignmentProb (Γ : ℝ) (κ : Fin I → ℝ)
    (u : ∀ i : Fin I, Fin (n i) → ℝ) (z : MatchedAssignment I n) :
    (∏ i : Fin I, ∏ j : Fin (n i),
        if z i j = 1 then preMatchedProb Γ κ u i j else 1 - preMatchedProb Γ κ u i j) /
      (∑ b : MatchedAssignment I n, ∏ i : Fin I, ∏ j : Fin (n i),
        if b i j = 1 then preMatchedProb Γ κ u i j else 1 - preMatchedProb Γ κ u i j) =
      tiltedAssignmentProb Γ u z := by
  let C : ℝ := ∏ i : Fin I, ∏ j : Fin (n i), (1 - preMatchedProb Γ κ u i j)
  have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (preMatchedProb_lt_one Γ κ u i j)
  let K : ℝ := ∏ i : Fin I, Real.exp (κ i)
  have hK_pos : 0 < K := Finset.prod_pos fun i _ ↦ Real.exp_pos (κ i)
  have hterm : ∀ b : MatchedAssignment I n,
      (∏ i : Fin I, ∏ j : Fin (n i),
        if b i j = 1 then preMatchedProb Γ κ u i j else 1 - preMatchedProb Γ κ u i j) =
      (C * K) * Real.exp (Real.log Γ * ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j) := by
    intro b
    have hinner : ∀ i : Fin I,
        (∏ j : Fin (n i),
          if b i j = 1 then preMatchedProb Γ κ u i j else 1 - preMatchedProb Γ κ u i j) =
        (∏ j : Fin (n i), (1 - preMatchedProb Γ κ u i j)) *
          (Real.exp (κ i) * Real.exp (Real.log Γ * u i (treatedIndex b i))) := by
      intro i
      have hfactor : ∀ j : Fin (n i),
          (if b i j = 1 then preMatchedProb Γ κ u i j else 1 - preMatchedProb Γ κ u i j) =
          (1 - preMatchedProb Γ κ u i j) *
            (if b i j = 1 then Real.exp (κ i + Real.log Γ * u i j) else 1) := by
        intro j; have hden : 1 + Real.exp (κ i + Real.log Γ * u i j) ≠ 0 := by positivity
        split_ifs
        · rw [preMatchedProb]; field_simp [hden]; ring
        · ring
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single (treatedIndex b i)]
      · simp [Real.exp_add]
      · intro j _ hj; simp [eq_zero_of_ne_treatedIndex b hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hinner, Finset.prod_mul_distrib]
    have hsum : ∑ i : Fin I, ∑ j : Fin (n i), b i j * u i j =
        ∑ i : Fin I, u i (treatedIndex b i) :=
      Finset.sum_congr rfl fun i _ ↦ sum_mul_eq_treatedIndex b i (u i)
    rw [hsum, Finset.mul_sum, Real.exp_sum]; simp only [C, K]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (mul_pos hC_pos hK_pos).ne', tiltedAssignmentProb]

/-- Converse of `tiltedMarginal_mem_sensitivityPolyhedron`: for `1 ≤ Γ` and any
`\varrho \in \mathcal{P}_\Gamma`, there exists a unit-cube confounder `u ∈ [0, 1]^N` inducing
`tiltedMarginal Γ u = \varrho` and
`tiltedAssignmentProb Γ u z = \prod_i \sum_j z_{ij} \varrho_{ij}`. -/
theorem exists_unitCube_tiltedMarginal_eq {Γ : ℝ} (hΓ : 1 ≤ Γ)
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ} (hϱ : ϱ ∈ sensitivityPolyhedron I n Γ) :
    ∃ u : ∀ i : Fin I, Fin (n i) → ℝ,
      (∀ i j, u i j ∈ Set.Icc 0 1) ∧ tiltedMarginal Γ u = ϱ ∧
      ∀ z : MatchedAssignment I n,
        tiltedAssignmentProb Γ u z = ∏ i : Fin I, ∑ j : Fin (n i), z i j * ϱ i j := by
  by_cases hΓ1 : Γ = 1
  · subst hΓ1
    have hϱ_eq : ∀ i j, ϱ i j = 1 / (n i : ℝ) := fun i j ↦ by
      have hne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_sensitivityPolyhedron hϱ i).ne'
      have hconst : ∀ j', ϱ i j' = ϱ i j :=
        fun j' ↦ by linarith [hϱ.2.2 i j' j, hϱ.2.2 i j j']
      exact eq_div_of_mul_eq hne (by have hs := hϱ.1 i; simpa [hconst, mul_comm] using hs)
    have htm : tiltedMarginal 1 (fun _ _ ↦ 0) = ϱ := by
      ext i j; simp [tiltedMarginal, hϱ_eq i j]
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, htm, fun z ↦ ?_⟩
    rw [tiltedAssignmentProb_eq_prod_tiltedMarginal, htm]
  · have hlogΓ_pos : 0 < Real.log Γ := Real.log_pos (lt_of_le_of_ne hΓ (Ne.symm hΓ1))
    have hex_min : ∀ i : Fin I, ∃ j₀ : Fin (n i), ∀ j' : Fin (n i), ϱ i j₀ ≤ ϱ i j' := fun i ↦ by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (ϱ i)
        ⟨⟨0, pos_of_mem_sensitivityPolyhedron hϱ i⟩, Finset.mem_univ _⟩
      exact ⟨j₀, fun j' ↦ hj₀ j' (Finset.mem_univ j')⟩
    let jMin : ∀ i : Fin I, Fin (n i) := fun i ↦ (hex_min i).choose
    have hjMin_spec : ∀ i j, ϱ i (jMin i) ≤ ϱ i j := fun i ↦ (hex_min i).choose_spec
    let u : ∀ i : Fin I, Fin (n i) → ℝ :=
      fun i j ↦ Real.log (ϱ i j / ϱ i (jMin i)) / Real.log Γ
    have hu_mem : ∀ i j, u i j ∈ Set.Icc 0 1 := fun i j ↦ by
      have hm_pos : 0 < ϱ i (jMin i) := sensitivityPolyhedron_pos_of_mem hϱ i (jMin i)
      have hratio_ge : 1 ≤ ϱ i j / ϱ i (jMin i) := (one_le_div hm_pos).mpr (hjMin_spec i j)
      have hratio_le : ϱ i j / ϱ i (jMin i) ≤ Γ :=
        (div_le_iff₀ hm_pos).mpr (hϱ.2.2 i j (jMin i))
      exact ⟨div_nonneg (Real.log_nonneg hratio_ge) hlogΓ_pos.le,
        (div_le_one hlogΓ_pos).mpr
          (Real.log_le_log (lt_of_lt_of_le zero_lt_one hratio_ge) hratio_le)⟩
    have htm : tiltedMarginal Γ u = ϱ := by
      ext i j
      have hm_pos : 0 < ϱ i (jMin i) := sensitivityPolyhedron_pos_of_mem hϱ i (jMin i)
      have hexp_eq : ∀ j' : Fin (n i),
          Real.exp (Real.log Γ * u i j') = ϱ i j' / ϱ i (jMin i) := fun j' ↦ by
        rw [mul_div_cancel₀ _ hlogΓ_pos.ne',
          Real.exp_log (div_pos (sensitivityPolyhedron_pos_of_mem hϱ i j') hm_pos)]
      rw [tiltedMarginal]; simp_rw [hexp_eq]; rw [← Finset.sum_div, hϱ.1 i]
      field_simp [hm_pos.ne']
    refine ⟨u, hu_mem, htm, fun z ↦ ?_⟩
    rw [tiltedAssignmentProb_eq_prod_tiltedMarginal, htm]

/-- When `1 ≤ Γ` and every matched set is nonempty (`∀ i, 0 < n i`), the sensitivity polyhedron
`\mathcal{P}_\Gamma` is nonempty (containing the uniform assignment probabilities `1 / n i`). -/
theorem sensitivityPolyhedron_nonempty {Γ : ℝ} (hΓ : 1 ≤ Γ) (hn : ∀ i, 0 < n i) :
    (sensitivityPolyhedron I n Γ).Nonempty := by
  refine ⟨fun i _ ↦ 1 / (n i : ℝ), fun i ↦ ?_, fun i _ ↦ by positivity,
    fun i _ _ ↦ le_mul_of_one_le_left (by positivity) hΓ⟩
  simp [(Nat.cast_ne_zero.mpr (hn i).ne')]

/-- The Rosenbaum sensitivity polyhedron `\mathcal{P}_\Gamma` is convex for every `Γ : ℝ`. -/
theorem convex_sensitivityPolyhedron (Γ : ℝ) : Convex ℝ (sensitivityPolyhedron I n Γ) := by
  intro ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i j ↦ add_nonneg (mul_nonneg ha (hϱ₁.2.1 i j))
    (mul_nonneg hb (hϱ₂.2.1 i j)), fun i j j' ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hϱ₁.1 i, hϱ₂.1 i, mul_one, hab]
  · calc a * ϱ₁ i j + b * ϱ₂ i j
        ≤ a * (Γ * ϱ₁ i j') + b * (Γ * ϱ₂ i j') :=
          add_le_add (mul_le_mul_of_nonneg_left (hϱ₁.2.2 i j j') ha)
            (mul_le_mul_of_nonneg_left (hϱ₂.2.2 i j j') hb)
      _ = Γ * (a * ϱ₁ i j' + b * ϱ₂ i j') := by ring

/-- The Rosenbaum sensitivity polyhedron `\mathcal{P}_\Gamma` is compact in the product topology
on `∀ i : Fin I, Fin (n i) → ℝ`. -/
theorem isCompact_sensitivityPolyhedron (Γ : ℝ) :
    IsCompact (sensitivityPolyhedron I n Γ) := by
  let box : Set (∀ i : Fin I, Fin (n i) → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ : Fin (n i) ↦ Set.Icc (0 : ℝ) 1
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun i ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : sensitivityPolyhedron I n Γ ⊆ box :=
    fun ϱ hϱ i _ j _ ↦ ⟨hϱ.2.1 i j, sensitivityPolyhedron_le_one_of_mem hϱ i j⟩
  have hclosed_sum : IsClosed (⋂ i : Fin I, {ϱ : ∀ i : Fin I, Fin (n i) → ℝ |
      ∑ j : Fin (n i), ϱ i j = 1}) :=
    isClosed_iInter fun i ↦ isClosed_singleton.preimage
      (continuous_sum_finset_real Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_apply i))
  have hclosed_nonneg : IsClosed (⋂ i : Fin I, ⋂ j : Fin (n i),
      {ϱ : ∀ i : Fin I, Fin (n i) → ℝ | 0 ≤ ϱ i j}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Ici.preimage (f := fun ϱ : ∀ i : Fin I, Fin (n i) → ℝ ↦ ϱ i j)
        ((continuous_apply j).comp (continuous_apply i))
  have hclosed_ratio : IsClosed (⋂ i : Fin I, ⋂ j : Fin (n i), ⋂ j' : Fin (n i),
      {ϱ : ∀ i : Fin I, Fin (n i) → ℝ | ϱ i j - Γ * ϱ i j' ≤ 0}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun j' ↦
      isClosed_Iic.preimage (f := fun ϱ : ∀ i : Fin I, Fin (n i) → ℝ ↦ ϱ i j - Γ * ϱ i j')
        (((continuous_apply j).comp (continuous_apply i)).sub
          ((continuous_const (X := ∀ i : Fin I, Fin (n i) → ℝ)).mul
            ((continuous_apply j').comp (continuous_apply i))))
  have heq : sensitivityPolyhedron I n Γ =
      (⋂ i : Fin I, {ϱ | ∑ j : Fin (n i), ϱ i j = 1}) ∩
        ((⋂ i : Fin I, ⋂ j : Fin (n i), {ϱ | 0 ≤ ϱ i j}) ∩
          (⋂ i : Fin I, ⋂ j : Fin (n i), ⋂ j' : Fin (n i), {ϱ | ϱ i j - Γ * ϱ i j' ≤ 0})) := by
    ext ϱ; simp [sensitivityPolyhedron]
  exact hbox_compact.of_isClosed_subset
    (heq ▸ hclosed_sum.inter (hclosed_nonneg.inter hclosed_ratio)) hsub

/-- Monotonicity of `\mathcal{P}_\Gamma` in `\Gamma`: if `\Gamma_1 \le \Gamma_2`, then
`\mathcal{P}_{\Gamma_1} \subseteq \mathcal{P}_{\Gamma_2}`. -/
theorem sensitivityPolyhedron_mono {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ ≤ Γ₂) :
    sensitivityPolyhedron I n Γ₁ ⊆ sensitivityPolyhedron I n Γ₂ :=
  fun _ hϱ ↦ ⟨hϱ.1, hϱ.2.1, fun i j j' ↦
    le_trans (hϱ.2.2 i j j') (mul_le_mul_of_nonneg_right hΓ (hϱ.2.1 i j'))⟩

end RosenbaumSensitivity

end

end Papers.arxiv_2606_04416
