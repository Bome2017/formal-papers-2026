module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Panahi, Amirhossein Nazerian, Ali
   Pezeshki, "Dynamics to decision: A mathematical theory of Lyapunov spectra and decision
   boundaries in deep classifiers", arXiv:2609.39190 (v1), https://arxiv.org/abs/2609.39190v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39190.MulticlassSpectral
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Regular-Simplex Multiclass Normal-Ridge Criterion and Three-Class Transition

Formalization of `thm:cclass-criterion` and `cor:threeclass-transition` in Section 3.2
(`sec:multiclass-probability`) and Appendix C (`app:multiclass-core`) of Panahi, Nazerian, and
Pezeshki, *Dynamics to decision: A mathematical theory of Lyapunov spectra and decision boundaries
in deep classifiers* (`arXiv:2609.39190v1`).

## Main declarations

* `cclassTransitionCoeff`, `boundarySlicePosterior`,
  `RegularSimplexGaussianModel.simplex_posterior_normal_slice`,
  `rawExpansion_softmaxCovMatrix_boundarySlice_isBigO`,
  `RegularSimplexGaussianModel.rawExpansion_softmaxCovMatrix_normal_slice_isBigO`,
  `RegularSimplexGaussianModel.thm_cclass_criterion_max`,
  `RegularSimplexGaussianModel.thm_cclass_criterion_min` — second-order expansion along the
  facet normal and sign criterion separating strict normal FTMLE maxima from minima
  (`thm:cclass-criterion`, `eq:cclass-expansion`).
* `threeClassCriticalProb`, `threeClass_cclassTransitionCoeff_eq`,
  `RegularSimplexGaussianModel.cor_threeclass_transition_min`,
  `RegularSimplexGaussianModel.cor_threeclass_transition_max`,
  `RegularSimplexGaussianModel.cor_threeclass_transition_critical_max` — three-class critical
  posterior `a_c = (√57 - 3) / 12` and fourth-order critical maximum (`cor:threeclass-transition`).

## Source correspondence

* Section 3.2 (`sec:multiclass-probability`, `thm:cclass-criterion`, `cor:threeclass-transition`)
* Appendix C (`app:multiclass-core`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology Matrix

namespace Papers.arxiv_2609_39190

/-! ### Normal-slice second-order expansion and sign criterion (`thm:cclass-criterion`) -/

section CClassCriterion

/-- Second-order transition criterion function `ψ_{ij}(x₀)` along the normal to an active
pairwise Bayes facet `mathring{B}_{ij}⋆` (`thm:cclass-criterion`). -/
def cclassTransitionCoeff (C : ℕ) (p : Fin C → ℝ) (i j : Fin C) : ℝ :=
  1 - 6 * p i + ∑ r ∈ (Finset.univ.erase i).erase j, p r * ((1 - 2 * p i) + 2 * p r) / (p i - p r)

/-- Exact Bayes posterior along the normal slice `x(s) = x₀ + s n_{ij}` parameterized by
`t = d_μ s / (2 σ²)`, where `p = η(x₀)` satisfies `p_i = p_j = a` (`app:multiclass-core`). -/
def boundarySlicePosterior {C : ℕ} (p : Fin C → ℝ) (i j : Fin C) (t : ℝ) (r : Fin C) : ℝ :=
  (if r = i then p i * Real.exp t else if r = j then p i * Real.exp (-t) else p r) /
    (2 * p i * Real.cosh t + (1 - 2 * p i))

private lemma boundarySlicePosterior_denom_pos {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j) (t : ℝ) :
    0 < 2 * p i * Real.cosh t + (1 - 2 * p i) := by
  have hb : 1 - 2 * p i = ∑ r ∈ (Finset.univ.erase i).erase j, p r := by
    rw [← hsum, sum_fin_erase_two hij, ← heq]; ring
  have hrem_nn : 0 ≤ 1 - 2 * p i := by rw [hb]; exact Finset.sum_nonneg fun r _ => (hp r).le
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t; have hpi := hp i; positivity

private lemma boundarySlicePosterior_pos {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (t : ℝ) (r : Fin C) : 0 < boundarySlicePosterior p i j t r := by
  unfold boundarySlicePosterior;
  refine div_pos ?_ (boundarySlicePosterior_denom_pos hij hp hsum heq t)
  split_ifs; exacts [mul_pos (hp i) (Real.exp_pos t), mul_pos (hp i) (Real.exp_pos (-t)), hp r]

private lemma sum_boundarySliceNum {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (hsum : ∑ r, p r = 1) (heq : p i = p j) (t : ℝ) :
    (∑ r : Fin C, if r = i then p i * Real.exp t else if r = j then p i * Real.exp (-t) else p r) =
      2 * p i * Real.cosh t + (1 - 2 * p i) := by
  rw [sum_fin_erase_two hij]; simp only [↓reduceIte, hij.symm]
  have hrem : ∑ r ∈ (Finset.univ.erase i).erase j,
      (if r = i then p i * Real.exp t else if r = j then p i * Real.exp (-t) else p r) =
      1 - 2 * p i := by
    rw [Finset.sum_congr rfl fun r hr => by
      rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hr).1],
      ← hsum, sum_fin_erase_two hij, ← heq]; ring
  rw [hrem, Real.cosh_eq]; ring

private lemma sum_boundarySlicePosterior {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j) (t : ℝ) :
    ∑ r : Fin C, boundarySlicePosterior p i j t r = 1 := by
  unfold boundarySlicePosterior; rw [← Finset.sum_div, sum_boundarySliceNum hij hsum heq t,
    div_self (boundarySlicePosterior_denom_pos hij hp hsum heq t).ne']

/-- Exact Bayes posterior along `x(s) = x₀ + s n_{ij}` for `x₀ ∈ mathring{B}_{ij}⋆`
(`app:multiclass-core`). -/
theorem RegularSimplexGaussianModel.simplex_posterior_normal_slice
    {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j) (s : ℝ) (r : Fin C) :
    m.bayesPosterior (x₀ + s • m.pairwiseNormal i j) r =
      boundarySlicePosterior (m.bayesPosterior x₀) i j
        (m.pairwiseDist * s / (2 * m.sigma ^ 2)) r := by
  rcases hx₀ with ⟨hij, heq, _⟩; set t := m.pairwiseDist * s / (2 * m.sigma ^ 2)
  set Z₀ := ∑ u : Fin C, Real.exp (⟪m.nu u, x₀ - m.center⟫ / m.sigma ^ 2)
  have hZ₀ : 0 < Z₀ := Finset.sum_pos (fun u _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  have hshift : ∀ u : Fin C,
      Real.exp (⟪m.nu u, x₀ + s • m.pairwiseNormal i j - m.center⟫ / m.sigma ^ 2) =
        Z₀ * (if u = i then m.bayesPosterior x₀ i * Real.exp t
              else if u = j then m.bayesPosterior x₀ i * Real.exp (-t)
              else m.bayesPosterior x₀ u) := by
    intro u; rw [show ⟪m.nu u, x₀ + s • m.pairwiseNormal i j - m.center⟫ / m.sigma ^ 2 =
        ⟪m.nu u, x₀ - m.center⟫ / m.sigma ^ 2 + s * ⟪m.nu u, m.pairwiseNormal i j⟫ / m.sigma ^ 2 by
      rw [show x₀ + s • m.pairwiseNormal i j - m.center = (x₀ - m.center) + s • m.pairwiseNormal i j
        by abel, inner_add_right, inner_smul_right]; ring,
      Real.exp_add, show Real.exp (⟪m.nu u, x₀ - m.center⟫ / m.sigma ^ 2) =
        Z₀ * m.bayesPosterior x₀ u by
        rw [m.simplex_posterior]; exact (mul_div_cancel₀ _ hZ₀.ne').symm]
    by_cases hui : u = i
    · subst hui; rw [m.inner_nu_pairwiseNormal_self_left hij,
        show s * (m.pairwiseDist / 2) / m.sigma ^ 2 = t by dsimp [t]; ring]
      simp only [↓reduceIte]; ring
    · by_cases huj : u = j
      · subst huj; rw [m.inner_nu_pairwiseNormal_self_right hij,
          show s * -(m.pairwiseDist / 2) / m.sigma ^ 2 = -t by dsimp [t]; ring]
        simp only [hui, ↓reduceIte, heq]; ring
      · rw [m.inner_nu_pairwiseNormal_of_ne hij hui huj]; simp [hui, huj]
  rw [m.simplex_posterior, hshift r]; simp_rw [hshift]
  rw [← Finset.mul_sum, sum_boundarySliceNum hij (m.sum_bayesPosterior x₀) heq t,
    mul_div_mul_left _ _ hZ₀.ne', boundarySlicePosterior]

/-- Exact evenness of `Λ(G(p(t)))` along the normal slice `t ↦ -t` (`app:multiclass-core`). -/
theorem rawExpansion_softmaxCovMatrix_boundarySlice_neg {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (heq : p i = p j) (t : ℝ) :
    rawExpansion (softmaxCovMatrix C
        (boundarySlicePosterior p i j (-t))).toEuclideanLin.toContinuousLinearMap =
      rawExpansion (softmaxCovMatrix C
        (boundarySlicePosterior p i j t)).toEuclideanLin.toContinuousLinearMap := by
  let σ : Equiv.Perm (Fin C) := Equiv.swap i j
  have hp_swap : ∀ t₀ r, boundarySlicePosterior p i j (-t₀) (σ r) =
      boundarySlicePosterior p i j t₀ r := by
    intro t₀ r; simp only [boundarySlicePosterior, Real.cosh_neg, σ]; congr 1
    by_cases hri : r = i
    · subst hri; simp [Equiv.swap_apply_left, hij.symm, heq]
    · by_cases hrj : r = j
      · subst hrj; simp [Equiv.swap_apply_right, hij.symm, heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hri hrj, hri, hrj]
  let swapV : EuclideanSpace ℝ (Fin C) → EuclideanSpace ℝ (Fin C) :=
    fun u => WithLp.toLp 2 (fun r => u (σ r))
  have hnorm_swap : ∀ u, ‖swapV u‖ = ‖u‖ := fun u =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [euclideanSpace_norm_sq_sum, euclideanSpace_norm_sq_sum]
          exact Equiv.sum_comp σ fun r => u r ^ 2)
  let G := fun t₀ => softmaxCovOp (boundarySlicePosterior p i j t₀)
  have hconj : ∀ t₀ u, G (-t₀) u = swapV (G t₀ (swapV u)) := by
    intro t₀ u; ext r
    change ((softmaxCovMatrix C (boundarySlicePosterior p i j (-t₀))).mulVec u.ofLp) r =
      ((softmaxCovMatrix C (boundarySlicePosterior p i j t₀)).mulVec (swapV u).ofLp) (σ r)
    simp only [Matrix.mulVec, dotProduct, softmaxCovMatrix_apply, swapV]
    rw [← Equiv.sum_comp σ (fun c => ((if r = c then boundarySlicePosterior p i j (-t₀) r else 0) -
        boundarySlicePosterior p i j (-t₀) r * boundarySlicePosterior p i j (-t₀) c) * u c)]
    exact Finset.sum_congr rfl fun c _ => by
      have h1 : boundarySlicePosterior p i j (-t₀) r = boundarySlicePosterior p i j t₀ (σ r) := by
        simpa [σ, Equiv.swap_apply_self] using hp_swap t₀ (σ r)
      have h2 : (r = σ c) ↔ (σ r = c) := by
        constructor <;> (rintro rfl; simp [σ, Equiv.swap_apply_self])
      simp [h1, hp_swap t₀ c, h2]
  have hle : ∀ t₀, rawExpansion (G (-t₀)) ≤ rawExpansion (G t₀) := fun t₀ => by
    rw [rawExpansion_eq_opNorm, rawExpansion_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    rw [hconj t₀ u, hnorm_swap, ← hnorm_swap u]; exact (G t₀).le_opNorm (swapV u)
  exact le_antisymm (hle t) (by simpa using hle (-t))

private lemma isBigO_pow_of_le {m n : ℕ} (h : n ≤ m) :
    (fun t : ℝ => t ^ m) =O[nhds 0] fun t => t ^ n := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul,
    show m = n + (m - n) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) n) (pow_le_one₀ (abs_nonneg t) ht1)

private lemma exp_taylor4_isBigO :
    (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) =O[nhds 0] fun t => t ^ 4 :=
  (Real.exp_sub_sum_range_isBigO_pow 4).congr'
    (Eventually.of_forall fun t => by simp [Finset.sum_range_succ]; ring)
    (Eventually.of_forall fun _ => rfl)

private lemma exp_taylor2_isBigO :
    (fun t : ℝ => Real.exp t - (1 + t)) =O[nhds 0] fun t => t ^ 2 :=
  (Real.exp_sub_sum_range_isBigO_pow 2).congr'
    (Eventually.of_forall fun t => by
      simp [Finset.sum_range_succ]) (Eventually.of_forall fun _ => rfl)

private lemma continuous_isBigO_one {g : ℝ → ℝ} (hg : Continuous g) :
    g =O[nhds 0] fun _ => (1 : ℝ) := by
  refine IsBigO.of_bound (|g 0| + 1) ?_
  filter_upwards [hg.continuousAt (Metric.ball_mem_nhds (g 0) zero_lt_one)] with t ht
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  linarith [abs_sub_abs_le_abs_sub (g t) (g 0)]

private lemma isBigO_mul_cont {k : ℕ} {f : ℝ → ℝ} (hf : f =O[nhds 0] fun t => t ^ k)
    {g : ℝ → ℝ} (hg : Continuous g) : (fun t => f t * g t) =O[nhds 0] fun t => t ^ k :=
  (hf.mul (continuous_isBigO_one hg)).congr' (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => mul_one _)

private lemma isBigO_mul_sub {k : ℕ} {f f₀ g g₀ : ℝ → ℝ}
    (hf : (fun t => f t - f₀ t) =O[nhds 0] fun t => t ^ k)
    (hg : (fun t => g t - g₀ t) =O[nhds 0] fun t => t ^ k)
    (hgC : Continuous g) (hf₀C : Continuous f₀) :
    (fun t => f t * g t - f₀ t * g₀ t) =O[nhds 0] fun t => t ^ k :=
  ((hf.mul (continuous_isBigO_one hgC)).add (hg.mul (continuous_isBigO_one hf₀C))).congr'
    (Eventually.of_forall fun _ => by ring)
    (Eventually.of_forall fun _ => mul_one _)

private lemma isBigO_poly4 (c₄ c₅ c₆ : ℝ) :
    (fun t : ℝ => c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) =O[nhds 0] fun t => t ^ 4 :=
  (((IsBigO.const_mul_left (isBigO_pow_of_le (le_refl 4)) c₄).add
    (IsBigO.const_mul_left (isBigO_pow_of_le (by omega : 4 ≤ 5)) c₅)).add
      (IsBigO.const_mul_left (isBigO_pow_of_le (by omega : 4 ≤ 6)) c₆)).congr'
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma boundarySlice_coercivity {C : ℕ} (hC3 : 3 ≤ C)
    {p : Fin C → ℝ} {i j : Fin C} (hij : i ≠ j)
    (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i) :
    ∃ γ > 0, ∀ r : EuclideanSpace ℝ (Fin C), ⟪facetEigenvector C i j, r⟫ = 0 →
      γ * ‖r‖ ^ 2 ≤ ⟪r, p i • r - (softmaxCovMatrix C p).toEuclideanLin r⟫ := by
  have ha : 0 < p i := hp i
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrem_ne := card_fin_erase_two_nonempty hC3 hij
  set δ₀ := Finset.inf' ((Finset.univ.erase i).erase j) hrem_ne (fun r => p i - p r)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hrem_ne).mpr fun r hr =>
    sub_pos.mpr (hlt r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      (Finset.mem_erase.mp hr).1)
  refine ⟨min (2 * δ₀ * p j ^ 2 / (2 + δ₀)) (δ₀ / 2),
    lt_min (by rw [← heq]; positivity) (by positivity), fun r hqr => ?_⟩
  have hrij : r i = r j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hqr
    simp only [dotProduct] at hqr
    rw [sum_mul_facetEigenvector hij] at hqr
    rcases mul_eq_zero.mp hqr with h0 | hsub0
    · exact absurd h0 (inv_ne_zero hsqrt2_ne)
    · exact sub_eq_zero.mp hsub0
  have hH0 : ⟪r, p i • r - (softmaxCovMatrix C p).toEuclideanLin r⟫ =
      (∑ s, (p i - p s) * r s ^ 2) + (∑ s, p s * r s) ^ 2 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, euclideanSpace_norm_sq_sum,
      euclideanSpace_inner_mulVec, dotProduct_softmaxCovMatrix_mulVec]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hH0, sum_fin_erase_two hij (fun s => (p i - p s) * r s ^ 2),
    sum_fin_erase_two hij (fun s => p s * r s), hrij, heq]
  set B := ∑ s ∈ (Finset.univ.erase i).erase j, p s * r s
  set R2 := ∑ s ∈ (Finset.univ.erase i).erase j, r s ^ 2
  have hB_sq : B ^ 2 ≤ R2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ.erase i).erase j) p r
    have hp2_le : ∑ s ∈ (Finset.univ.erase i).erase j, p s ^ 2 ≤ 1 := by
      calc ∑ s ∈ (Finset.univ.erase i).erase j, p s ^ 2
          ≤ ∑ s ∈ (Finset.univ.erase i).erase j, p s := Finset.sum_le_sum fun s _ => by
            have hle1 : p s ≤ 1 :=
              hsum ▸ Finset.single_le_sum (fun u _ => (hp u).le) (Finset.mem_univ s)
            nlinarith [hp s]
        _ ≤ ∑ s : Fin C, p s := Finset.sum_le_univ_sum_of_nonneg fun s => (hp s).le
        _ = 1 := hsum
    nlinarith [Finset.sum_nonneg (s := (Finset.univ.erase i).erase j) (f := fun s => r s ^ 2)
      fun s _ => sq_nonneg (r s)]
  have hrem_lb : δ₀ * R2 ≤ ∑ s ∈ (Finset.univ.erase i).erase j, (p i - p s) * r s ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ hs) (sq_nonneg _)
  have hamgm : (2 * δ₀ * p j ^ 2 / (2 + δ₀)) * (2 * r j ^ 2) ≤
      (p j * r j + p j * r j + B) ^ 2 + (δ₀ / 2) * B ^ 2 := by
    have hsq : 0 ≤ 2 * (2 * (p j * r j) + (1 + δ₀ / 2) * B) ^ 2 := by positivity
    have h2δ : (0 : ℝ) < 2 + δ₀ := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h2δ]; nlinarith [hsq]
  have hr_norm : ‖r‖ ^ 2 = 2 * r j ^ 2 + R2 := by
    rw [euclideanSpace_norm_sq_sum, sum_fin_erase_two hij, hrij]; ring
  set γ := min (2 * δ₀ * p j ^ 2 / (2 + δ₀)) (δ₀ / 2)
  have hγ1 : γ ≤ 2 * δ₀ * p j ^ 2 / (2 + δ₀) := min_le_left _ _
  have hγ2 : γ ≤ δ₀ / 2 := min_le_right _ _
  have hR2_nn : 0 ≤ R2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  rw [hr_norm]
  have h1 : γ * (2 * r j ^ 2) ≤ (2 * δ₀ * p j ^ 2 / (2 + δ₀)) * (2 * r j ^ 2) :=
    mul_le_mul_of_nonneg_right hγ1 (by positivity)
  have h2 : γ * R2 ≤ (δ₀ / 2) * R2 := mul_le_mul_of_nonneg_right hγ2 hR2_nn
  have h3 : (δ₀ / 2) * B ^ 2 ≤ (δ₀ / 2) * R2 := mul_le_mul_of_nonneg_left hB_sq (by positivity)
  rw [heq] at hrem_lb
  calc γ * (2 * r j ^ 2 + R2) = γ * (2 * r j ^ 2) + γ * R2 := by ring
    _ ≤ ((p j * r j + p j * r j + B) ^ 2 + (δ₀ / 2) * B ^ 2) + (δ₀ / 2) * R2 :=
        add_le_add (h1.trans hamgm) h2
    _ ≤ (p j * r j + p j * r j + B) ^ 2 + δ₀ * R2 := by linarith
    _ ≤ (p j - p j) * r j ^ 2 + (p j - p j) * r j ^ 2 +
          (∑ s ∈ (Finset.univ.erase i).erase j, (p j - p s) * r s ^ 2) +
          (p j * r j + p j * r j + B) ^ 2 := by linarith

private def boundarySliceRayleighCoeff {C : ℕ} (p : Fin C → ℝ) (i j : Fin C) : ℝ :=
  ((1 - 2 * p i) + ∑ r ∈ (Finset.univ.erase i).erase j, p r ^ 2 / (p i - p r)) /
    (2 * Real.sqrt 2 * p i)

private def boundarySliceAnsatzDir {C : ℕ} (p : Fin C → ℝ) (i j : Fin C) :
    EuclideanSpace ℝ (Fin C) :=
  WithLp.toLp 2 fun r => if r = i ∨ r = j then boundarySliceRayleighCoeff p i j
    else -p r / (Real.sqrt 2 * (p i - p r))

private lemma boundarySliceAnsatzDir_props {C : ℕ} {p : Fin C → ℝ} {i j : Fin C} (hij : i ≠ j)
    (hp : ∀ r, 0 < p r) (_hsum : ∑ r, p r = 1) (_heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i) :
  let y := boundarySliceAnsatzDir p i j
    let y₀ := boundarySliceRayleighCoeff p i j
    let S := ∑ r ∈ (Finset.univ.erase i).erase j, p r ^ 2 / (p i - p r)
    ⟪facetEigenvector C i j, y⟫ = 0 ∧ ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r =
        (1 - 2 * p i) / Real.sqrt 2 - 2 * p i * y₀ ∧
      ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r ^ 2 =
        p i * ‖y‖ ^ 2 - 2 * p i * y₀ ^ 2 - S / 2 := by
  intro y y₀ S; have ha : 0 < p i := hp i
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hqy : ⟪facetEigenvector C i j, y⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct]
    rw [sum_mul_facetEigenvector hij]; simp [y, boundarySliceAnsatzDir]
  have hSy : ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r =
      (1 - 2 * p i) / Real.sqrt 2 - 2 * p i * y₀ := by
    have h1 : ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r = -S / Real.sqrt 2 := by
      have hcongr : ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r =
          ∑ r ∈ (Finset.univ.erase i).erase j, -(p r ^ 2 / (p i - p r)) / Real.sqrt 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : p i - p r ≠ 0 := (sub_pos.mpr (hlt r
          (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1)).ne'
        simp only [y, boundarySliceAnsatzDir,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1,
          or_self, ↓reduceIte]
        field_simp [hsqrt2_ne, hne]
      rw [hcongr, ← Finset.sum_div]; simp only [Finset.sum_neg_distrib, neg_div]; dsimp only [S]
    rw [h1]; dsimp [y₀, boundarySliceRayleighCoeff]; field_simp [hsqrt2_ne, ha.ne']; ring
  have hSy2 : ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r ^ 2 =
      p i * ‖y‖ ^ 2 - 2 * p i * y₀ ^ 2 - S / 2 := by
    have hyn : ‖y‖ ^ 2 = 2 * y₀ ^ 2 + ∑ r ∈ (Finset.univ.erase i).erase j, y r ^ 2 := by
      rw [euclideanSpace_norm_sq_sum, sum_fin_erase_two hij]; simp [y, boundarySliceAnsatzDir]; ring
    have hdiff : ∑ r ∈ (Finset.univ.erase i).erase j, (p i - p r) * y r ^ 2 = S / 2 := by
      have hcongr : ∑ r ∈ (Finset.univ.erase i).erase j, (p i - p r) * y r ^ 2 =
          ∑ r ∈ (Finset.univ.erase i).erase j, p r ^ 2 / (p i - p r) / 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : p i - p r ≠ 0 := (sub_pos.mpr (hlt r
          (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1)).ne'
        simp only [y, boundarySliceAnsatzDir, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
          (Finset.mem_erase.mp hr).1, or_self, ↓reduceIte]
        field_simp [hsqrt2_ne, hne]; rw [hsq2]
      rw [hcongr, ← Finset.sum_div]
    rw [hyn]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiff; linarith
  exact ⟨hqy, hSy, hSy2⟩

private lemma boundarySlice_numS1_eq {C : ℕ} {p : Fin C → ℝ} {i j : Fin C} (hij : i ≠ j)
    (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i) (t : ℝ) :
    let a := p i; let b := 1 - 2 * a; let y₀ := boundarySliceRayleighCoeff p i j
    let u := fun s : ℝ => facetEigenvector C i j + s • boundarySliceAnsatzDir p i j
    let numV : ℝ → Fin C → ℝ := fun s r =>
      if r = i then a * Real.exp s else if r = j then a * Real.exp (-s) else p r
    ∑ r, numV t r * u t r = a * ((Real.sqrt 2)⁻¹ + t * y₀) * Real.exp t +
      a * (-(Real.sqrt 2)⁻¹ + t * y₀) * Real.exp (-t) + t * (b / Real.sqrt 2 - 2 * a * y₀) := by
  intro a b y₀ u numV; obtain ⟨_, hSy, _⟩ := boundarySliceAnsatzDir_props hij hp hsum heq hlt
  rw [sum_fin_erase_two hij]; simp only [numV, u, facetEigenvector_apply, boundarySliceAnsatzDir,
    PiLp.add_apply, PiLp.smul_apply, ↓reduceIte, hij, hij.symm, or_true, true_or, smul_eq_mul,
    mul_one, mul_neg, sub_zero, zero_sub]
  have hrem : ∑ r ∈ (Finset.univ.erase i).erase j,
      (if r = i then a * Real.exp t else if r = j then a * Real.exp (-t) else p r) *
        ((Real.sqrt 2)⁻¹ * ((if r = i then 1 else 0) - if r = j then 1 else 0) +
          t * if r = i ∨ r = j then y₀ else -p r / (Real.sqrt 2 * (a - p r))) =
      t * ∑ r ∈ (Finset.univ.erase i).erase j, p r * boundarySliceAnsatzDir p i j r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
    simp only [boundarySliceAnsatzDir, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
      (Finset.mem_erase.mp hr).1, or_self, ↓reduceIte]; ring
  rw [hrem, hSy]; ring

private lemma boundarySlice_rayleigh_isBigO {C : ℕ} {p : Fin C → ℝ} {i j : Fin C} (hij : i ≠ j)
    (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i) :
    (fun t => ⟪facetEigenvector C i j + t • boundarySliceAnsatzDir p i j,
        softmaxCovOp (boundarySlicePosterior p i j t)
          (facetEigenvector C i j + t • boundarySliceAnsatzDir p i j)⟫ /
        ‖facetEigenvector C i j + t • boundarySliceAnsatzDir p i j‖ ^ 2 -
      (p i + (p i / 2) * cclassTransitionCoeff C p i j * t ^ 2)) =O[nhds 0] fun t => t ^ 4 := by
  set u := fun t : ℝ => facetEigenvector C i j + t • boundarySliceAnsatzDir p i j
  set G := fun t : ℝ => softmaxCovOp (boundarySlicePosterior p i j t)
  set a := p i; set b := 1 - 2 * a; set κ₂ := (a / 2) * cclassTransitionCoeff C p i j
  set y := boundarySliceAnsatzDir p i j; set y₀ := boundarySliceRayleighCoeff p i j
  set S := ∑ r ∈ (Finset.univ.erase i).erase j, p r ^ 2 / (a - p r)
  have ha : 0 < a := hp i; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hsqrt2_ne
  obtain ⟨hqy, _, hSy2⟩ := boundarySliceAnsatzDir_props hij hp hsum heq hlt
  have hb_sum : b = ∑ r ∈ (Finset.univ.erase i).erase j, p r := by
    dsimp only [a, b]; rw [← hsum, sum_fin_erase_two hij, ← heq]; ring
  have hκ₂_eq : κ₂ = (a / 2) * (1 - 6 * a) + b ^ 2 / 2 + S / 2 := by
    have hsum_id : a * ∑ r ∈ (Finset.univ.erase i).erase j, p r * (b + 2 * p r) / (a - p r) =
        b ^ 2 + S := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ (Finset.univ.erase i).erase j, a * (p r * (b + 2 * p r) / (a - p r))
          = ∑ r ∈ (Finset.univ.erase i).erase j, (b * p r + p r ^ 2 / (a - p r)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hne : a - p r ≠ 0 := (sub_pos.mpr (hlt r
              (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              (Finset.mem_erase.mp hr).1)).ne'
            field_simp [hne]; dsimp [b]; ring
        _ = b * (∑ r ∈ (Finset.univ.erase i).erase j, p r) + S := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = b ^ 2 + S := by rw [← hb_sum]; ring
    have hcoeff : κ₂ = (a / 2) * (1 - 6 * a) +
        (a * ∑ r ∈ (Finset.univ.erase i).erase j, p r * (b + 2 * p r) / (a - p r)) / 2 := by
      dsimp only [κ₂, cclassTransitionCoeff, a, b]; field_simp [ha.ne']
    rw [hcoeff, hsum_id]; ring
  have h2y0 : 2 * a * y₀ = (b + S) / Real.sqrt 2 := by
    dsimp [y₀, boundarySliceRayleighCoeff]; field_simp [hsqrt2_ne, (hp i).ne']
    dsimp only [a, b, S]
  have hu_norm : ∀ t, ‖u t‖ ^ 2 = 1 + ‖y‖ ^ 2 * t ^ 2 := fun t => by
    have hqy' : ⟪boundarySliceAnsatzDir p i j, facetEigenvector C i j⟫ = 0 := by
      rw [real_inner_comm]; exact hqy
    rw [← real_inner_self_eq_norm_sq]; simp only [u, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hqy, hqy', norm_facetEigenvector hij]
    dsimp only [y]; ring
  let numV : ℝ → Fin C → ℝ := fun t r =>
    if r = i then a * Real.exp t else if r = j then a * Real.exp (-t) else p r
  let Z : ℝ → ℝ := fun t => a * Real.exp t + a * Real.exp (-t) + b
  have hZ_eq : ∀ t, 2 * a * Real.cosh t + b = Z t := fun t => by rw [Real.cosh_eq]; dsimp [Z]; ring
  have hZ_ge : ∀ t, 1 ≤ Z t := fun t => by
    have hcosh : 1 ≤ Real.cosh t := by
      rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    rw [← hZ_eq]; dsimp [b]; nlinarith
  have hinner_num : ∀ t, ⟪u t, G t (u t)⟫ =
      (Z t * ∑ r, numV t r * u t r ^ 2 - (∑ r, numV t r * u t r) ^ 2) / Z t ^ 2 := fun t => by
    have hZ0 : Z t ≠ 0 := (zero_lt_one.trans_le (hZ_ge t)).ne'
    dsimp [G]; rw [euclideanSpace_inner_mulVec, dotProduct_softmaxCovMatrix_mulVec]
    have hpv : ∀ r, boundarySlicePosterior p i j t r = numV t r / Z t := fun r => by
      simp only [boundarySlicePosterior, numV]; dsimp only [a, b]; rw [hZ_eq]
    simp_rw [hpv, div_mul_eq_mul_div, ← Finset.sum_div]; field_simp [hZ0]
  have he4_neg : (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) =O[nhds 0]
      fun t => t ^ 4 :=
    (exp_taylor4_isBigO.comp_tendsto (by simpa using continuous_neg.tendsto (0 : ℝ))).congr'
      (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)
      (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)
  have hZ4 : (fun t => Z t - (1 + a * t ^ 2)) =O[nhds 0] fun t => t ^ 4 :=
    (IsBigO.add (IsBigO.const_mul_left exp_taylor4_isBigO a)
      (IsBigO.const_mul_left he4_neg a)).congr'
      (Eventually.of_forall fun _ => by simp only [Z, b, a]; ring)
      (Eventually.of_forall fun _ => rfl)
  have hS1_eq := boundarySlice_numS1_eq hij hp hsum heq hlt
  have hS2_eq : ∀ t, ∑ r, numV t r * u t r ^ 2 = a * ((Real.sqrt 2)⁻¹ + t * y₀) ^ 2 * Real.exp t +
      a * (-(Real.sqrt 2)⁻¹ + t * y₀) ^ 2 * Real.exp (-t) +
      t ^ 2 * (a * ‖y‖ ^ 2 - 2 * a * y₀ ^ 2 - S / 2) := fun t => by
    rw [sum_fin_erase_two hij]; simp only [numV, u, y, facetEigenvector_apply,
      boundarySliceAnsatzDir, PiLp.add_apply, PiLp.smul_apply, ↓reduceIte, hij, hij.symm, or_true,
      true_or, smul_eq_mul, mul_one, mul_neg, sub_zero, zero_sub]
    have hrem : ∑ r ∈ (Finset.univ.erase i).erase j,
        (if r = i then a * Real.exp t else if r = j then a * Real.exp (-t) else p r) *
          ((Real.sqrt 2)⁻¹ * ((if r = i then 1 else 0) - if r = j then 1 else 0) +
            t * if r = i ∨ r = j then y₀ else -p r / (Real.sqrt 2 * (a - p r))) ^ 2 =
        t ^ 2 * ∑ r ∈ (Finset.univ.erase i).erase j, p r * y r ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      simp only [y, boundarySliceAnsatzDir, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1, or_self, ↓reduceIte]; ring
    rw [hrem, hSy2]
    simp only [y₀, S, a, boundarySliceAnsatzDir, div_eq_mul_inv, mul_sub, mul_comm (Real.sqrt 2)]
    ring
  set S1_0 : ℝ → ℝ := fun t =>
    (Real.sqrt 2 * a + b / Real.sqrt 2) * t + (Real.sqrt 2 * a / 6 + a * y₀) * t ^ 3
  set S2_0 : ℝ → ℝ := fun t =>
    a + (a / 2 + 2 * Real.sqrt 2 * a * y₀ + a * ‖y‖ ^ 2 - S / 2) * t ^ 2
  have hS1_4 : (fun t => (∑ r, numV t r * u t r) - S1_0 t) =O[nhds 0] fun t => t ^ 4 := by
    have h1 := ((IsBigO.const_mul_left exp_taylor4_isBigO (a * (Real.sqrt 2)⁻¹)).add
      (isBigO_mul_cont (IsBigO.const_mul_left exp_taylor4_isBigO (a *
        y₀)) continuous_id)).add
      ((IsBigO.const_mul_left he4_neg (a * -(Real.sqrt 2)⁻¹)).add
        (isBigO_mul_cont (IsBigO.const_mul_left he4_neg (a * y₀)) continuous_id))
    refine h1.congr'
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [Function.id_def]; rw [hS1_eq]; simp only [S1_0]
    have hrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by field_simp [hsqrt2_ne]; rw [hsq2]
    linear_combination -(a * t + a * t ^ 3 / 6) * hrt
  have hS2_4 : (fun t => (∑ r, numV t r * u t r ^ 2) - S2_0 t) =O[nhds 0] fun t => t ^ 4 := by
    refine (((isBigO_mul_cont exp_taylor4_isBigO (by fun_prop : Continuous fun t : ℝ =>
        a * ((Real.sqrt 2)⁻¹ + t * y₀) ^ 2)).add
      (isBigO_mul_cont he4_neg (by fun_prop : Continuous fun t : ℝ =>
        a * (-(Real.sqrt 2)⁻¹ + t * y₀) ^ 2))).add
      (isBigO_poly4 ((2 / 3) * a * (Real.sqrt 2)⁻¹ * y₀ + a * y₀ ^ 2) 0 0)).congr'
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only; rw [hS2_eq]; simp only [S2_0]
    have hrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by field_simp [hsqrt2_ne]; rw [hsq2]
    have hrt2 : (Real.sqrt 2)⁻¹ ^ 2 * 2 = 1 := by rw [inv_pow, hsq2]; norm_num
    linear_combination -a * (1 + t ^ 2 / 2) * hrt2 - 2 * a * y₀ * t ^ 2 * hrt
  have hcZ : Continuous Z := by unfold Z; fun_prop
  have hcS1 : Continuous fun t => ∑ r, numV t r * u t r := by rw [funext hS1_eq]; fun_prop
  have hcS2 : Continuous fun t => ∑ r, numV t r * u t r ^ 2 := by rw [funext hS2_eq]; fun_prop
  have hnum_4 : (fun t => (Z t * ∑ r, numV t r * u t r ^ 2 - (∑ r, numV t r * u t r) ^ 2) -
      Z t ^ 2 * (1 + ‖y‖ ^ 2 * t ^ 2) * (a + κ₂ * t ^ 2)) =O[nhds 0] fun t => t ^ 4 := by
    have hm1 := isBigO_mul_sub hZ4 hS2_4 hcS2 (by fun_prop)
    have hm2 := isBigO_mul_sub hS1_4 hS1_4 hcS1 (by unfold S1_0; fun_prop)
    have hZsq4 : (fun t => Z t ^ 2 - (1 + a * t ^ 2) ^ 2) =O[nhds 0] fun t => t ^ 4 := by
      simpa [sq] using isBigO_mul_sub hZ4 hZ4 hcZ (by fun_prop)
    set R0 : ℝ → ℝ := fun t => (1 + ‖y‖ ^ 2 * t ^ 2) * (a + κ₂ * t ^ 2)
    have hcR0 : Continuous R0 := by unfold R0; fun_prop
    have hm3 := isBigO_mul_cont hZsq4 hcR0
    have h0_poly : (fun t => ((1 + a * t ^ 2) * S2_0 t - S1_0 t ^ 2) -
        (1 + a * t ^ 2) ^ 2 * R0 t) =O[nhds 0] fun t => t ^ 4 := by
      let c4 := a * (a / 2 + 2 * Real.sqrt 2 * a * y₀ + a * ‖y‖ ^ 2 - S / 2) -
        2 * (Real.sqrt 2 * a + b / Real.sqrt 2) * (Real.sqrt 2 * a / 6 + a * y₀) -
        (a ^ 2 * a + 2 * a * (a * ‖y‖ ^ 2 + κ₂) + ‖y‖ ^ 2 * κ₂)
      let c6 := -(Real.sqrt 2 * a / 6 + a * y₀) ^ 2 -
        (a ^ 2 * (a * ‖y‖ ^ 2 + κ₂) + 2 * a * ‖y‖ ^ 2 * κ₂)
      let c8 := -a ^ 2 * ‖y‖ ^ 2 * κ₂
      have hid0 : ∀ t, ((1 + a * t ^ 2) * S2_0 t - S1_0 t ^ 2) - (1 + a * t ^ 2) ^ 2 * R0 t =
          c4 * t ^ 4 + c6 * t ^ 6 + c8 * t ^ 8 := by
        intro t; have h_t1 : 2 * Real.sqrt 2 * a * y₀ = b + S := by
          calc 2 * Real.sqrt 2 * a * y₀ = (2 * a * y₀) * Real.sqrt 2 := by ring
            _ = ((b + S) * (Real.sqrt 2)⁻¹) * Real.sqrt 2 := by rw [h2y0, div_eq_mul_inv]
            _ = (b + S) * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
            _ = b + S := by rw [hrt_inv, mul_one]
        have h_t2 : (a / 2 + 2 * Real.sqrt 2 * a * y₀ + a * ‖y‖ ^ 2 - S / 2) + a ^ 2 -
            (Real.sqrt 2 * a + b / Real.sqrt 2) ^ 2 - (2 * a ^ 2 + a * ‖y‖ ^ 2 + κ₂) = 0 := by
          rw [hκ₂_eq]; dsimp only [b]
          have hb_sq : (b / Real.sqrt 2) ^ 2 = b ^ 2 / 2 := by rw [div_pow, hsq2]
          have hcross : 2 * (Real.sqrt 2 * a) * (b / Real.sqrt 2) =
              2 * a * b * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by rw [div_eq_mul_inv]; ring
          rw [hrt_inv, mul_one] at hcross
          have h2a : (Real.sqrt 2 * a) ^ 2 = 2 * a ^ 2 := by rw [mul_pow, hsq2]
          dsimp only [b] at hb_sq hcross; linear_combination h_t1 - hb_sq - hcross - h2a
        dsimp only [c4, c6, c8, κ₂] at h_t2 ⊢; linear_combination t ^ 2 * h_t2
      rw [funext hid0]
      exact ((isBigO_poly4 c4 0 c6).add
        (IsBigO.const_mul_left (isBigO_pow_of_le (by omega : 4 ≤ 8)) c8)).congr'
        (Eventually.of_forall fun _ => by ring) (Eventually.of_forall fun _ => rfl)
    refine ((hm1.sub hm2).add (h0_poly.sub hm3)).congr'
      (Eventually.of_forall fun _ => by ring) (Eventually.of_forall fun _ => rfl)
  obtain ⟨C0, hC0⟩ := hnum_4.bound; refine IsBigO.of_bound C0 ?_
  filter_upwards [hC0] with t ht
  have hden1 : 1 ≤ Z t ^ 2 * ‖u t‖ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hZ_ge t))
    (by rw [hu_norm]; linarith [mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg t)])
  have hden_pos : 0 < Z t ^ 2 * ‖u t‖ ^ 2 := zero_lt_one.trans_le hden1
  have hden_pos' : 0 < Z t ^ 2 * (1 + ‖y‖ ^ 2 * t ^ 2) := by rwa [← hu_norm]
  have hrew : ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2) =
      ((Z t * ∑ r, numV t r * u t r ^ 2 - (∑ r, numV t r * u t r) ^ 2) -
        Z t ^ 2 * (1 + ‖y‖ ^ 2 * t ^ 2) * (a + κ₂ * t ^ 2)) / (Z t ^ 2 * ‖u t‖ ^ 2) := by
    rw [hinner_num, hu_norm, div_div]; exact (div_sub' hden_pos'.ne').trans (by ring)
  rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  exact (div_le_self (abs_nonneg _) hden1).trans ht

private lemma boundarySlice_residual_isBigO {C : ℕ} {p : Fin C → ℝ} {i j : Fin C} (hij : i ≠ j)
    (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i) (r : Fin C) :
    (fun t => (p i • (facetEigenvector C i j + t • boundarySliceAnsatzDir p i j) -
      softmaxCovOp (boundarySlicePosterior p i j t)
        (facetEigenvector C i j + t • boundarySliceAnsatzDir p i j)) r) =O[nhds 0]
      fun t => t ^ 2 := by
  set u := fun t : ℝ => facetEigenvector C i j + t • boundarySliceAnsatzDir p i j
  set G := fun t : ℝ => softmaxCovOp (boundarySlicePosterior p i j t)
  set a := p i; set b := 1 - 2 * a
  set y := boundarySliceAnsatzDir p i j; set y₀ := boundarySliceRayleighCoeff p i j
  have ha : 0 < a := hp i; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hsqrt2_ne
  have h2y0 : 2 * a * y₀ =
      (b + ∑ s ∈ (Finset.univ.erase i).erase j, p s ^ 2 / (a - p s)) / Real.sqrt 2 := by
    simp only [y₀, boundarySliceRayleighCoeff]
    change 2 * a * ((b + ∑ s ∈ (Finset.univ.erase i).erase j, p s ^ 2 / (a - p s)) /
      (2 * Real.sqrt 2 * a)) = _
    field_simp [hsqrt2_ne, ha.ne']
  dsimp [b] at h2y0; let numV : ℝ → Fin C → ℝ := fun t s =>
    if s = i then a * Real.exp t else if s = j then a * Real.exp (-t) else p s
  let Z : ℝ → ℝ := fun t => a * Real.exp t + a * Real.exp (-t) + b
  have hZ_eq : ∀ t, 2 * a * Real.cosh t + b = Z t := fun t => by rw [Real.cosh_eq]; dsimp [Z]; ring
  have hZ_ge : ∀ t, 1 ≤ Z t := fun t => by
    have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcosh1 : 1 ≤ Real.cosh t := by
      rw [Real.cosh_eq]; have hsq : 0 ≤ (Real.exp t - 1) ^ 2 * Real.exp (-t) := by positivity
      have hid : (Real.exp t - 1) ^ 2 * Real.exp (-t) =
          Real.exp t ^ 2 * Real.exp (-t) - 2 * (Real.exp t * Real.exp (-t)) + Real.exp (-t) := by
        ring
      have hterm1 : Real.exp t ^ 2 * Real.exp (-t) = Real.exp t := by
        rw [sq, mul_assoc, hexp_mul, mul_one]
      rw [hid, hterm1, hexp_mul] at hsq; linarith
    rw [← hZ_eq]; dsimp [b]; nlinarith
  have he2_neg : (fun t : ℝ => Real.exp (-t) - (1 - t)) =O[nhds 0] fun t => t ^ 2 :=
    (exp_taylor2_isBigO.comp_tendsto (by simpa using continuous_neg.tendsto (0 : ℝ))).congr'
      (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)
      (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)
  have hZ2 : (fun t => Z t - 1) =O[nhds 0] fun t => t ^ 2 :=
    (IsBigO.add (IsBigO.const_mul_left exp_taylor2_isBigO a)
      (IsBigO.const_mul_left he2_neg a)).congr'
      (Eventually.of_forall fun _ => by simp only [Z, b, a]; ring)
      (Eventually.of_forall fun _ => rfl)
  have hS1_eq := boundarySlice_numS1_eq hij hp hsum heq hlt
  have hS1_2 : (fun t => (∑ s,
    numV t s * u t s) - (Real.sqrt 2 * a + b / Real.sqrt 2) * t) =O[nhds 0]
      fun t => t ^ 2 := by
    have h1 := ((IsBigO.const_mul_left exp_taylor2_isBigO (a * (Real.sqrt 2)⁻¹)).add
      (isBigO_mul_cont (IsBigO.const_mul_left exp_taylor2_isBigO (a *
        y₀)) continuous_id)).add
      ((IsBigO.const_mul_left he2_neg (a * -(Real.sqrt 2)⁻¹)).add
        (isBigO_mul_cont (IsBigO.const_mul_left he2_neg (a * y₀)) continuous_id))
    refine h1.congr' (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [id_eq]; rw [hS1_eq]
    have hrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by field_simp [hsqrt2_ne]; rw [hsq2]
    linear_combination -a * t * hrt
  have hcZ : Continuous Z := by unfold Z; fun_prop
  have hcS1 : Continuous fun t => ∑ s, numV t s * u t s := by rw [funext hS1_eq]; fun_prop
  have hnum_r_2 : (fun t => Z t ^ 2 * (a • u t - G t (u t)) r) =O[nhds 0] fun t => t ^ 2 := by
    have hid_r : ∀ t, Z t ^ 2 * (a • u t - G t (u t)) r =
        a * Z t ^ 2 * u t r - Z t * numV t r * u t r + numV t r * ∑ s, numV t s * u t s := by
      intro t; have hZ0 : Z t ≠ 0 := (zero_lt_one.trans_le (hZ_ge t)).ne'
      have hGr : (G t (u t)) r = (numV t r * u t r * Z t - numV t r * ∑ s, numV t s * u t s) /
          Z t ^ 2 := by
        change ((softmaxCovMatrix C (boundarySlicePosterior p i j t)).mulVec (u t).ofLp) r = _
        simp only [Matrix.mulVec, dotProduct, softmaxCovMatrix_apply]
        have hpv : ∀ s, boundarySlicePosterior p i j t s = numV t s / Z t := fun s => by
          dsimp only [boundarySlicePosterior, numV, a, b]; rw [hZ_eq]
        simp_rw [hpv, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [show ∑ s, numV t r / Z t * (numV t s / Z t) * u t s =
          numV t r * (∑ s, numV t s * u t s) / Z t ^ 2 by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring]
        field_simp [hZ0]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hGr]; field_simp [hZ0]; ring
    rw [funext hid_r]; have hZsq2 : (fun t => Z t ^ 2 - 1) =O[nhds 0] fun t => t ^ 2 := by
      simpa [sq] using isBigO_mul_sub hZ2 hZ2 hcZ continuous_const
    have hur : Continuous fun t => u t r := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have m1 := isBigO_mul_cont hZsq2 hur
    have h_endpoint (sgn : ℝ) (hnr : (fun t => numV t r - a * (1 +
      sgn * t)) =O[nhds 0] fun t => t ^ 2)
        (hcnr : Continuous fun t => numV t r) :
        (fun t => Z t * numV t r * u t r - a * (1 + sgn * t) * u t r) =O[nhds 0] fun t => t ^ 2 :=
      ((isBigO_mul_cont hZ2 (hcnr.mul hur)).add (isBigO_mul_cont hnr hur)).congr'
        (Eventually.of_forall fun _ => by dsimp; ring) (Eventually.of_forall fun _ => rfl)
    have h_quad_y0 : (fun t : ℝ => -a * y₀ * t ^ 2) =O[nhds 0] fun t => t ^ 2 :=
      IsBigO.const_mul_left (isBigO_pow_of_le (le_refl 2)) (-a * y₀)
    have h_quad_y0_pos : (fun t : ℝ => a * y₀ * t ^ 2) =O[nhds 0] fun t => t ^ 2 :=
      IsBigO.const_mul_left (isBigO_pow_of_le (le_refl 2)) (a * y₀)
    have h_quad_s1 : (fun t : ℝ => a * (Real.sqrt 2 * a + b / Real.sqrt 2) * t ^ 2) =O[nhds 0]
        fun t => t ^ 2 :=
      IsBigO.const_mul_left (isBigO_pow_of_le (le_refl 2)) _
    have hrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by field_simp [hsqrt2_ne]; rw [hsq2]
    by_cases hri : r = i
    · subst hri
      have hnr : (fun t => numV t r - a * (1 + 1 * t)) =O[nhds 0] fun t => t ^ 2 := by
        simpa [numV, mul_sub] using IsBigO.const_mul_left exp_taylor2_isBigO a
      refine ((((IsBigO.const_mul_left m1 a).sub
        (h_endpoint 1 hnr (by simp only [numV, ↓reduceIte]; fun_prop))).add
          (isBigO_mul_sub hnr hS1_2 hcS1 (by fun_prop))).add (h_quad_y0.add h_quad_s1)).congr'
        (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
      simp only [u, facetEigenvector_apply, boundarySliceAnsatzDir, PiLp.add_apply,
        PiLp.smul_apply, ↓reduceIte, hij, true_or, smul_eq_mul, mul_one, sub_zero]
      linear_combination a ^ 2 * t * hrt
    · by_cases hrj : r = j
      · subst hrj
        have hnr : (fun t => numV t r - a * (1 + (-1) * t)) =O[nhds 0] fun t => t ^ 2 :=
          (IsBigO.const_mul_left he2_neg a).congr'
            (Eventually.of_forall fun _ => by simp only [numV, hri, ↓reduceIte]; ring)
            (Eventually.of_forall fun _ => rfl)
        refine ((((IsBigO.const_mul_left m1 a).sub
          (h_endpoint (-1) hnr (by simp only [numV, hri, ↓reduceIte]; fun_prop))).add
            (isBigO_mul_sub hnr hS1_2 hcS1 (by fun_prop))).add
            (h_quad_y0_pos.sub h_quad_s1)).congr'
          (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
        simp only [u, facetEigenvector_apply, boundarySliceAnsatzDir, PiLp.add_apply,
          PiLp.smul_apply, hri, ↓reduceIte, or_true, smul_eq_mul, zero_sub, mul_neg, mul_one]
        linear_combination a ^ 2 * t * hrt
      · refine ((IsBigO.const_mul_left m1 a).sub
          (IsBigO.const_mul_left (isBigO_mul_cont hZ2 hur) (p r)) |>.add
            (IsBigO.const_mul_left hS1_2 (p r))).congr'
          (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
        dsimp only; have hne : a - p r ≠ 0 := (sub_pos.mpr (hlt r hri hrj)).ne'
        have hsum_rt : Real.sqrt 2 * a + b / Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
          field_simp [hsqrt2_ne]; dsimp [b]; linear_combination a * hsq2
        have hnum_r : numV t r = p r := by simp [numV, hri, hrj]
        have hu_r : u t r = t * (-p r / (Real.sqrt 2 * (a - p r))) := by
          dsimp only [a]; simp [u, facetEigenvector_apply, boundarySliceAnsatzDir, hri, hrj]
        rw [hnum_r, hu_r, hsum_rt]; field_simp [hne, hsqrt2_ne]; ring
  obtain ⟨C0, hC0⟩ := hnum_r_2.bound; refine IsBigO.of_bound C0 ?_
  filter_upwards [hC0] with t ht
  have hZ1 : 1 ≤ Z t ^ 2 := one_le_pow₀ (hZ_ge t)
  have hZpos : 0 < Z t ^ 2 := zero_lt_one.trans_le hZ1
  calc ‖(p i • (facetEigenvector C i j + t • boundarySliceAnsatzDir p i j) -
        softmaxCovOp (boundarySlicePosterior p i j t)
          (facetEigenvector C i j + t • boundarySliceAnsatzDir p i j)) r‖
      = |(a • u t - G t (u t)) r| := Real.norm_eq_abs _
    _ ≤ |(a • u t - G t (u t)) r| * Z t ^ 2 := le_mul_of_one_le_right (abs_nonneg _) hZ1
    _ = ‖Z t ^ 2 * (a • u t - G t (u t)) r‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hZpos, mul_comm]
    _ ≤ C0 * ‖t ^ 2‖ := ht

private lemma rayleigh_eig_upper_bound {a κ₂ γ C_quad C3 y_norm α r_norm q_val h_norm raw t : ℝ}
    (ha : 0 ≤ a) (hh_nn : 0 ≤ h_norm) (hγ : 0 < γ) (hα_sq : α ^ 2 ≤ 1)
    (hδ_bound : |a - q_val| ≤ (|κ₂| + |C_quad|) * t ^ 2)
    (hr_lb : (1 - α ^ 2) / 2 ≤ r_norm ^ 2 + y_norm ^ 2 * t ^ 2)
    (ht_H : h_norm ≤ C3 * t ^ 2)
    (hraw_ub : raw ≤ a - (α ^ 2 * ((1 + y_norm ^ 2 * t ^ 2) * (a - q_val)) +
      (γ / 4) * r_norm ^ 2 - (4 / γ) * h_norm ^ 2)) :
    let K_bnd := |κ₂| + |C_quad| + a * y_norm ^ 2
    let C_upper := (4 * y_norm ^ 2 * K_bnd + (16 / γ) * K_bnd ^ 2) +
      y_norm ^ 2 * (|κ₂| + |C_quad|) + (4 / γ) * C3 ^ 2
    raw ≤ q_val + C_upper * t ^ 4 := by
  intro K_bnd C_upper; have hK_nn : 0 ≤ K_bnd := by dsimp [K_bnd]; positivity
  have h1α : 0 ≤ 1 - α ^ 2 := by linarith
  have hsplit : (1 - α ^ 2) * (a - q_val + a * y_norm ^ 2 * t ^ 2) - (γ / 4) * r_norm ^ 2 ≤
      (4 * y_norm ^ 2 * K_bnd + (16 / γ) * K_bnd ^ 2) * t ^ 4 := by
    have hterm_le : a - q_val + a * y_norm ^ 2 * t ^ 2 ≤ K_bnd * t ^ 2 := by
      have := (abs_le.mp hδ_bound).2; dsimp [K_bnd]; linarith
    by_cases hsmall : 1 - α ^ 2 ≤ 4 * y_norm ^ 2 * t ^ 2
    · calc (1 - α ^ 2) * (a - q_val + a * y_norm ^ 2 * t ^ 2) - (γ / 4) * r_norm ^ 2
          ≤ (1 - α ^ 2) * (K_bnd * t ^ 2) - 0 := sub_le_sub
              (mul_le_mul_of_nonneg_left hterm_le h1α)
              (mul_nonneg (by positivity) (sq_nonneg r_norm))
        _ ≤ (4 * y_norm ^ 2 * t ^ 2) * (K_bnd * t ^ 2) := by
            rw [sub_zero]; exact mul_le_mul_of_nonneg_right hsmall (mul_nonneg hK_nn (sq_nonneg t))
        _ ≤ (4 * y_norm ^ 2 * K_bnd + (16 / γ) * K_bnd ^ 2) * t ^ 4 := by
            have : 0 ≤ (16 / γ) * K_bnd ^ 2 * t ^ 4 := by positivity
            nlinarith [show (4 * y_norm ^ 2 * t ^ 2) * (K_bnd * t ^ 2) =
              4 * y_norm ^ 2 * K_bnd * t ^ 4 by ring]
    · push Not at hsmall; have hr4 : (1 - α ^ 2) / 4 ≤ r_norm ^ 2 := by linarith
      by_cases htiny : a - q_val + a * y_norm ^ 2 * t ^ 2 ≤ γ / 16
      · exact (show (1 - α ^ 2) * (a - q_val + a * y_norm ^ 2 * t ^ 2) -
          (γ / 4) * r_norm ^ 2 ≤ 0 by nlinarith).trans (by positivity)
      · push Not at htiny; have ht_ge : γ / 16 < K_bnd * t ^ 2 := by linarith
        have h1 : (1 - α ^ 2) * (a - q_val + a * y_norm ^ 2 * t ^ 2) -
            (γ / 4) * r_norm ^ 2 ≤ K_bnd * t ^ 2 := by
          have hmul1 : (1 - α ^ 2) * (a - q_val + a * y_norm ^ 2 * t ^ 2) ≤ 1 * (K_bnd * t ^ 2) :=
            mul_le_mul (by linarith [sq_nonneg α]) hterm_le (by linarith) zero_le_one
          have hgr : 0 ≤ (γ / 4) * r_norm ^ 2 := mul_nonneg (by positivity) (sq_nonneg r_norm)
          linarith
        have h4_bound : K_bnd * t ^ 2 ≤ (16 / γ) * K_bnd ^ 2 * t ^ 4 := by
          have hsq_k : (K_bnd * t ^ 2) * (γ / 16) ≤ (K_bnd * t ^ 2) ^ 2 := by
            conv_rhs => rw [sq]
            exact mul_le_mul_of_nonneg_left ht_ge.le (mul_nonneg hK_nn (sq_nonneg t))
          field_simp [hγ.ne']; nlinarith
        have : 0 ≤ 4 * y_norm ^ 2 * K_bnd * t ^ 4 := by positivity
        linarith [show (4 * y_norm ^ 2 * K_bnd + (16 / γ) * K_bnd ^ 2) * t ^ 4 =
          4 * y_norm ^ 2 * K_bnd * t ^ 4 + (16 / γ) * K_bnd ^ 2 * t ^ 4 by ring]
  have hrem_quad : α ^ 2 * y_norm ^ 2 * t ^ 2 * (q_val - a) ≤
      y_norm ^ 2 * (|κ₂| + |C_quad|) * t ^ 4 := by
    by_cases hsign : 0 ≤ q_val - a
    · have hqa : q_val - a ≤ (|κ₂| + |C_quad|) * t ^ 2 := by linarith [(abs_le.mp hδ_bound).1]
      have h1 : y_norm ^ 2 * t ^ 2 * (q_val - a) ≤
          y_norm ^ 2 * t ^ 2 * ((|κ₂| + |C_quad|) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hqa (by positivity)
      have h2 : α ^ 2 * (y_norm ^ 2 * t ^ 2 * (q_val - a)) ≤
          1 * (y_norm ^ 2 * t ^ 2 * ((|κ₂| + |C_quad|) * t ^ 2)) :=
        mul_le_mul hα_sq h1 (mul_nonneg (by positivity) hsign) zero_le_one
      linarith [show α ^ 2 * y_norm ^ 2 * t ^ 2 * (q_val - a) =
        α ^ 2 * (y_norm ^ 2 * t ^ 2 * (q_val - a)) by ring,
        show 1 * (y_norm ^ 2 * t ^ 2 * ((|κ₂| + |C_quad|) * t ^ 2)) =
        y_norm ^ 2 * (|κ₂| + |C_quad|) * t ^ 4 by ring]
    · push Not at hsign
      have hneg : α ^ 2 * y_norm ^ 2 * t ^ 2 * (q_val - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign.le
      exact hneg.trans
        (mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (by positivity))
  have hH_sq : (4 / γ) * h_norm ^ 2 ≤ (4 / γ) * C3 ^ 2 * t ^ 4 := by
    have h1 : h_norm ^ 2 ≤ (C3 * t ^ 2) ^ 2 := pow_le_pow_left₀ hh_nn ht_H 2
    have : (C3 * t ^ 2) ^ 2 = C3 ^ 2 * t ^ 4 := by ring
    nlinarith [show (0 : ℝ) < 4 / γ by positivity]
  have hay : 0 ≤ (1 - α ^ 2) * (a * y_norm ^ 2 * t ^ 2) := mul_nonneg h1α (by positivity)
  have hdecomp : a - (α ^ 2 * ((1 + y_norm ^ 2 * t ^ 2) * (a - q_val)) +
      (γ / 4) * r_norm ^ 2 - (4 / γ) * h_norm ^ 2) =
      q_val + ((1 - α ^ 2) * (a - q_val) - (γ / 4) * r_norm ^ 2) +
        α ^ 2 * y_norm ^ 2 * t ^ 2 * (q_val - a) + (4 / γ) * h_norm ^ 2 := by ring
  dsimp [C_upper]; linarith

/-- Second-order asymptotic expansion of `Λ(G(p(t)))` along the boundary-normal slice
`t = d_μ s / (2 σ²)` (`thm:cclass-criterion`, `eq:cclass-expansion`). -/
theorem rawExpansion_softmaxCovMatrix_boundarySlice_isBigO {C : ℕ} (hC3 : 3 ≤ C)
    {p : Fin C → ℝ} {i j : Fin C} (hij : i ≠ j)
    (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i) :
    (fun t => rawExpansion (softmaxCovMatrix C
        (boundarySlicePosterior p i j t)).toEuclideanLin.toContinuousLinearMap -
      (p i + (p i / 2) * cclassTransitionCoeff C p i j * t ^ 2)) =O[nhds 0] fun t => t ^ 4 := by
  set a := p i; set κ₂ := (a / 2) * cclassTransitionCoeff C p i j
  let y := boundarySliceAnsatzDir p i j; let q := facetEigenvector C i j
  let u : ℝ → EuclideanSpace ℝ (Fin C) := fun t => q + t • y
  let G := fun t => softmaxCovOp (boundarySlicePosterior p i j t)
  let H : ℝ → EuclideanSpace ℝ (Fin C) → EuclideanSpace ℝ (Fin C) := fun t v => a • v - G t v
  have hqy : ⟪q, y⟫ = 0 := (boundarySliceAnsatzDir_props hij hp hsum heq hlt).1
  have hu_norm : ∀ t, ‖u t‖ ^ 2 = 1 + ‖y‖ ^ 2 * t ^ 2 := fun t => by
    rw [← real_inner_self_eq_norm_sq]; simp only [u, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    rw [real_inner_comm q y]; have hqy' : ⟪q, y⟫ = 0 := hqy
    have hqn' : ‖q‖ = 1 := norm_facetEigenvector hij; rw [hqy', hqn']; ring
  have hu_quad_4 := boundarySlice_rayleigh_isBigO hij hp hsum heq hlt
  have hHu_2 := boundarySlice_residual_isBigO hij hp hsum heq hlt
  obtain ⟨γ, hγ, hcoerc⟩ := boundarySlice_coercivity hC3 hij hp hsum heq hlt
  have hC : 0 < C := by omega
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  let C3 : ℝ := ∑ r : Fin C, (|Classical.choose (hHu_2 r).bound| + 1)
  have hC3_pos : 0 < C3 := Finset.sum_pos (fun r _ => by positivity) Finset.univ_nonempty
  have hHu_norm_2 : ∀ᶠ t in nhds 0, ‖H t (u t)‖ ≤ C3 * t ^ 2 := by
    have hall : ∀ᶠ t in nhds 0, ∀ r : Fin C, |(H t (u t)) r| ≤
        (|Classical.choose (hHu_2 r).bound| + 1) * t ^ 2 := by
      rw [Filter.eventually_all]; intro r
      filter_upwards [Classical.choose_spec (hHu_2 r).bound] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg t))
    filter_upwards [hall] with t ht; have hsq : ‖H t (u t)‖ ^ 2 ≤ (C3 * t ^ 2) ^ 2 := by
      rw [euclideanSpace_norm_sq_sum]
      calc ∑ r : Fin C, (H t (u t)) r ^ 2
          ≤ ∑ r : Fin C, ((|Classical.choose (hHu_2 r).bound| + 1) * t ^ 2) ^ 2 :=
            Finset.sum_le_sum fun r _ => sq_le_sq.mpr (by
              rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg t))]; exact ht r)
        _ ≤ (∑ r : Fin C, (|Classical.choose (hHu_2 r).bound| + 1) * t ^ 2) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun r _ => mul_nonneg (by positivity) (sq_nonneg t)
        _ = (C3 * t ^ 2) ^ 2 := by rw [← Finset.sum_mul]
    exact (abs_le.mp (sq_le_sq.mp hsq)).2.trans_eq
      (abs_of_nonneg (mul_nonneg hC3_pos.le (sq_nonneg t)))
  have hG_pert : ∀ᶠ t in nhds 0, ∀ v : EuclideanSpace ℝ (Fin C),
      ‖(G 0 - G t) v‖ ≤ (γ / 2) * ‖v‖ := by
    let errSq : ℝ → ℝ := fun t => ∑ r : Fin C, ∑ s : Fin C,
      (softmaxCovMatrix C (boundarySlicePosterior p i j 0) r s -
        softmaxCovMatrix C (boundarySlicePosterior p i j t) r s) ^ 2
    have hp_cont : ∀ r, Continuous fun t => boundarySlicePosterior p i j t r := fun r => by
      unfold boundarySlicePosterior
      refine Continuous.div ?_ ?_ fun t => (boundarySlicePosterior_denom_pos hij hp hsum heq t).ne'
      · split_ifs <;> fun_prop
      · fun_prop
    have hentry_cont : ∀ r s, Continuous fun t =>
        softmaxCovMatrix C (boundarySlicePosterior p i j t) r s := fun r s => by
      simp only [softmaxCovMatrix_apply]
      by_cases hrs : r = s <;> simp only [hrs, ↓reduceIte] <;> fun_prop
    have herr_cont : Continuous errSq := by dsimp [errSq]; fun_prop
    have hev : ∀ᶠ t in nhds 0, errSq t ≤ (γ / 2) ^ 2 :=
      herr_cont.continuousAt (Iic_mem_nhds (by
        simp only [errSq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        positivity))
    filter_upwards [hev] with t ht v; have hsq : ‖(G 0 - G t) v‖ ^ 2 ≤ ((γ / 2) * ‖v‖) ^ 2 := by
      rw [euclideanSpace_norm_sq_sum]
      calc ∑ r : Fin C, ((G 0 - G t) v) r ^ 2 ≤ ∑ r : Fin C, (∑ s : Fin C,
              (softmaxCovMatrix C (boundarySlicePosterior p i j 0) r s -
                softmaxCovMatrix C (boundarySlicePosterior p i j t) r s) ^ 2) *
              (∑ s : Fin C, v s ^ 2) := Finset.sum_le_sum fun r _ => by
            have hGr : ((G 0 - G t) v) r = ∑ s : Fin C,
                (softmaxCovMatrix C (boundarySlicePosterior p i j 0) r s -
                  softmaxCovMatrix C (boundarySlicePosterior p i j t) r s) * v s := by
              simp [G, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
            rw [hGr]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = errSq t * ‖v‖ ^ 2 := by rw [← Finset.sum_mul, euclideanSpace_norm_sq_sum]
        _ ≤ (γ / 2) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
        _ = ((γ / 2) * ‖v‖) ^ 2 := by ring
    exact (abs_le.mp (sq_le_sq.mp hsq)).2.trans_eq
      (abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg v)))
  obtain ⟨C_quad, hC_quad⟩ := hu_quad_4.bound; set K_bnd : ℝ := |κ₂| + |C_quad| + a * ‖y‖ ^ 2
  set C_upper : ℝ :=
    (4 * ‖y‖ ^ 2 * K_bnd + (16 / γ) * K_bnd ^ 2) + ‖y‖ ^ 2 * (|κ₂| + |C_quad|) + (4 / γ) * C3 ^ 2
  refine IsBigO.of_bound (|C_quad| + C_upper) ?_
  filter_upwards [hC_quad, hHu_norm_2, hG_pert,
    Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht_q ht_H ht_G ht_ball
  have ht1 : |t| ≤ 1 := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball; exact ht_ball.le
  have habs4 : |t| ^ 4 = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, habs4] at ht_q ⊢
  have hq_bound : |⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2)| ≤ |C_quad| * t ^ 4 :=
    ht_q.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hδ_bound : |a - ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2| ≤ (|κ₂| + |C_quad|) * t ^ 2 := by
    have htri : |a - ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2| ≤
        |⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2)| + |κ₂| * t ^ 2 := by
      rw [show a - ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 =
        -(⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2)) - κ₂ * t ^ 2 by ring]
      have hsub := abs_sub (-(⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2))) (κ₂ * t ^ 2)
      rwa [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)] at hsub
    have ht2_le : t ^ 2 ≤ 1 := by
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht1 2
        _ = 1 := one_pow 2
    have ht4_le : t ^ 4 ≤ t ^ 2 := by
      calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2_le (sq_nonneg t)
        _ = t ^ 2 := mul_one _
    have hCq : |C_quad| * t ^ 4 ≤ |C_quad| *
      t ^ 2 := mul_le_mul_of_nonneg_left ht4_le (abs_nonneg _)
    linarith only [htri, hq_bound, hCq]
  have hH_symm : ∀ s v₁ v₂, ⟪v₁, H s v₂⟫ = ⟪H s v₁, v₂⟫ := fun s v₁ v₂ => by
    change ⟪v₁, a • v₂ - (softmaxCovMatrix C (boundarySlicePosterior p i j s)).toEuclideanLin v₂⟫ =
      ⟪a • v₁ - (softmaxCovMatrix C (boundarySlicePosterior p i j s)).toEuclideanLin v₁, v₂⟫
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm _) v₁ v₂]
  obtain ⟨v, hv_norm, hv_ev⟩ := exists_unit_eigenvector_rawExpansion_softmaxCovMatrix hC
    (fun r => (boundarySlicePosterior_pos hij hp hsum heq t r).le)
    (sum_boundarySlicePosterior hij hp hsum heq t)
  have hraw_v : rawExpansion (G t) = ⟪v, G t v⟫ := by
    change rawExpansion (G t) =
      ⟪v, (softmaxCovMatrix C (boundarySlicePosterior p i j t)).toEuclideanLin v⟫
    rw [hv_ev, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
  set α := ⟪q, v⟫; set r := v - α • u t; have hα_abs : |α| ≤ 1 :=
    (abs_real_inner_le_norm q v).trans_eq (by rw [norm_facetEigenvector hij, hv_norm, mul_one])
  have hα_sq : α ^ 2 ≤ 1 := by
    calc α ^ 2 = |α| ^ 2 := (sq_abs α).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg α) hα_abs 2
      _ = 1 := one_pow 2
  have hqr : ⟪q, r⟫ = 0 := by
    simp only [r, u, α, inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; rw [norm_facetEigenvector hij, hqy]; ring
  have hr_lb : (1 - α ^ 2) / 2 ≤ ‖r‖ ^ 2 + ‖y‖ ^ 2 * t ^ 2 := by
    have horth : ⟪α • q, r + (α * t) • y⟫ = 0 := by
      simp only [inner_smul_left, inner_add_right, inner_smul_right, RCLike.conj_to_real, hqr, hqy]
      ring
    have hpyth : 1 = α ^ 2 + ‖r + (α * t) • y‖ ^ 2 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [show v = α • q + (r + (α * t) • y) by simp only [r, u, smul_add, smul_smul]; abel,
        norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_facetEigenvector hij] at h1; linarith only [h1]
    have htri : ‖r + (α * t) • y‖ ≤ ‖r‖ + |t| * ‖y‖ := by
      calc ‖r + (α * t) • y‖ ≤ ‖r‖ + ‖(α * t) • y‖ := norm_add_le _ _
        _ = ‖r‖ + |α| * |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
        _ ≤ ‖r‖ + 1 * |t| * ‖y‖ := by gcongr
        _ = ‖r‖ + |t| * ‖y‖ := by ring
    have hsq1 : ‖r + (α * t) • y‖ ^ 2 ≤ 2 * ‖r‖ ^ 2 + 2 * ‖y‖ ^ 2 * t ^ 2 := by
      have hsq_nn : 0 ≤ (‖r‖ - |t| * ‖y‖) ^ 2 := sq_nonneg _
      have h2 : (‖r‖ + |t| * ‖y‖) ^ 2 ≤ 2 * ‖r‖ ^ 2 + 2 * (|t| * ‖y‖) ^ 2 := by
        linarith only [hsq_nn, show (‖r‖ - |t| * ‖y‖) ^ 2 =
          2 * ‖r‖ ^ 2 + 2 * (|t| * ‖y‖) ^ 2 - (‖r‖ + |t| * ‖y‖) ^ 2 by ring]
      have h3 : ‖r + (α * t) • y‖ ^ 2 ≤ (‖r‖ + |t| * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h4 : (|t| * ‖y‖) ^ 2 = ‖y‖ ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith only [h2, h3, h4]
    linarith only [hpyth, hsq1]
  have hr_coerc : (γ / 2) * ‖r‖ ^ 2 ≤ ⟪r, H t r⟫ := by
    have hp0 : boundarySlicePosterior p i j 0 = p := by
      ext s; simp only [boundarySlicePosterior, Real.exp_neg, Real.exp_zero, inv_one, mul_one,
        Real.cosh_zero, add_sub_cancel, div_one]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; exact heq
      · rfl
    have hdiff_H : (a • r - (softmaxCovMatrix C p).toEuclideanLin r) - H t r = (G t - G 0) r := by
      ext s; simp [H, G, hp0]
    have hpert : |⟪r, (a • r - (softmaxCovMatrix C p).toEuclideanLin r) - H t r⟫| ≤
        (γ / 2) * ‖r‖ ^ 2 := by
      calc |⟪r, (a • r - (softmaxCovMatrix C p).toEuclideanLin r) - H t r⟫|
          ≤ ‖r‖ * ‖(a • r - (softmaxCovMatrix C p).toEuclideanLin r) - H t r‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖r‖ * ‖(G 0 - G t) r‖ := by
            rw [hdiff_H, show (G t - G 0) r = -((G 0 - G t) r) by simp [sub_eq_add_neg], norm_neg]
        _ ≤ ‖r‖ * ((γ / 2) * ‖r‖) := mul_le_mul_of_nonneg_left (ht_G r) (norm_nonneg r)
        _ = (γ / 2) * ‖r‖ ^ 2 := by ring
    have h1 : γ * ‖r‖ ^ 2 ≤ ⟪r, a • r - (softmaxCovMatrix C p).toEuclideanLin r⟫ := hcoerc r hqr
    rw [inner_sub_right] at hpert; linarith only [(abs_le.mp hpert).2, h1]
  have hv_H : α ^ 2 * ⟪u t, H t (u t)⟫ + (γ / 4) * ‖r‖ ^ 2 - (4 / γ) * ‖H t (u t)‖ ^ 2 ≤
      ⟪v, H t v⟫ := by
    have hv_exp : ⟪v, H t v⟫ =
        α ^ 2 * ⟪u t, H t (u t)⟫ + 2 * α * ⟪r, H t (u t)⟫ + ⟪r, H t r⟫ := by
      have hH_add : ∀ v₁ v₂, H t (v₁ + v₂) = H t v₁ + H t v₂ := fun v₁ v₂ => by
        simp only [H, smul_add, map_add]; abel
      have hH_smul : ∀ (c : ℝ) (v₁ : EuclideanSpace ℝ (Fin C)), H t (c • v₁) = c • H t v₁ :=
        fun c v₁ => by simp only [H, smul_comm a c, map_smul, smul_sub]
      conv_lhs => rw [show v = α • u t + r by simp [r], hH_add, hH_smul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]; rw [hH_symm t (u t) r, real_inner_comm (H t (u t)) r]; ring
    have hcross : -(γ / 4) * ‖r‖ ^ 2 - (4 / γ) * ‖H t (u t)‖ ^ 2 ≤ 2 * α * ⟪r, H t (u t)⟫ := by
      have hcs : |2 * α * ⟪r, H t (u t)⟫| ≤ 2 * ‖r‖ * ‖H t (u t)‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |α| * |⟪r, H t (u t)⟫| ≤ 2 * 1 * (‖r‖ * ‖H t (u t)‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hα_abs (by norm_num))
                (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)
          _ = 2 * ‖r‖ * ‖H t (u t)‖ := by ring
      have hsq : 0 ≤ (γ * ‖r‖ - 4 * ‖H t (u t)‖) ^ 2 := sq_nonneg _
      have hγ4 : (0 : ℝ) < 4 * γ := by positivity
      have ham : 2 * ‖r‖ * ‖H t (u t)‖ ≤ (γ / 4) * ‖r‖ ^ 2 + (4 / γ) * ‖H t (u t)‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_add_div _ _ (by norm_num) hγ.ne', le_div_iff₀ hγ4]
        linarith only [hsq, show (γ * ‖r‖ - 4 * ‖H t (u t)‖) ^ 2 =
          (γ * ‖r‖ ^ 2 * γ + 4 * (4 * ‖H t (u t)‖ ^ 2)) - (2 * ‖r‖ * ‖H t (u t)‖) * (4 * γ) by ring]
      calc -(γ / 4) * ‖r‖ ^ 2 - (4 / γ) * ‖H t (u t)‖ ^ 2
          = -((γ / 4) * ‖r‖ ^ 2 + (4 / γ) * ‖H t (u t)‖ ^ 2) := by ring
        _ ≤ -(2 * ‖r‖ * ‖H t (u t)‖) := neg_le_neg ham
        _ ≤ 2 * α * ⟪r, H t (u t)⟫ := (abs_le.mp hcs).1
    calc α ^ 2 * ⟪u t, H t (u t)⟫ + (γ / 4) * ‖r‖ ^ 2 - (4 / γ) * ‖H t (u t)‖ ^ 2
        = (α ^ 2 * ⟪u t, H t (u t)⟫ +
            (-(γ / 4) * ‖r‖ ^ 2 - (4 / γ) * ‖H t (u t)‖ ^ 2)) + (γ / 2) * ‖r‖ ^ 2 := by ring
      _ ≤ (α ^ 2 * ⟪u t, H t (u t)⟫ + 2 * α * ⟪r, H t (u t)⟫) + ⟪r, H t r⟫ :=
          add_le_add (add_le_add le_rfl hcross) hr_coerc
      _ = ⟪v, H t v⟫ := hv_exp.symm
  have hv_G : rawExpansion (G t) = a - ⟪v, H t v⟫ := by
    rw [hraw_v]; simp only [H, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hv_norm]; ring
  have hu_pos : 0 < ‖u t‖ ^ 2 := by rw [hu_norm]; positivity
  have hu_H : ⟪u t, H t (u t)⟫ = ‖u t‖ ^ 2 * (a - ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2) := by
    simp only [H, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [mul_sub, mul_div_cancel₀ _ hu_pos.ne']; ring
  have hraw_ub : rawExpansion (G t) ≤ a - (α ^ 2 * ((1 + ‖y‖ ^ 2 * t ^ 2) *
      (a - ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2)) + (γ / 4) * ‖r‖ ^ 2 - (4 / γ) * ‖H t (u t)‖ ^ 2) := by
    rw [hv_G, ← hu_norm, ← hu_H]; exact sub_le_sub_left hv_H a
  have hlow : ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 ≤ rawExpansion (G t) := by
    have hu_ne : ‖u t‖ ≠ 0 := fun h0 => by rw [h0, sq, zero_mul] at hu_pos; exact lt_irrefl 0 hu_pos
    have hunit : ‖‖u t‖⁻¹ • u t‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_ne]
    have h1 := inner_self_le_rawExpansion (G t) (‖u t‖⁻¹ • u t) hunit
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq,
      inv_pow, inv_mul_eq_div] at h1; exact h1
  have hup : rawExpansion (G t) ≤ ⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 + C_upper * t ^ 4 :=
    rayleigh_eig_upper_bound (hp i).le (norm_nonneg _) hγ hα_sq hδ_bound hr_lb ht_H hraw_ub
  rw [abs_le]
  change -((|C_quad| + C_upper) * t ^ 4) ≤ rawExpansion (G t) - (a + κ₂ * t ^ 2) ∧
    rawExpansion (G t) - (a + κ₂ * t ^ 2) ≤ (|C_quad| + C_upper) * t ^ 4
  have ht4_nn : 0 ≤ t ^ 4 := by
    calc (0 : ℝ) ≤ (t ^ 2) ^ 2 := sq_nonneg _
      _ = t ^ 4 := by ring
  have hK_nn : 0 ≤ K_bnd := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (hp i).le (sq_nonneg _))
  have hCu_nn : 0 ≤ C_upper := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK_nn)
    (mul_nonneg (div_nonneg (by norm_num) hγ.le) (sq_nonneg _)))
    (mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))))
    (mul_nonneg (div_nonneg (by norm_num) hγ.le) (sq_nonneg _))
  refine ⟨?_, ?_⟩
  · have hCu : 0 ≤ C_upper * t ^ 4 := mul_nonneg hCu_nn ht4_nn
    calc -((|C_quad| + C_upper) * t ^ 4) = -(|C_quad| * t ^ 4) - C_upper * t ^ 4 := by ring
      _ ≤ (⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2)) - 0 :=
          sub_le_sub (abs_le.mp hq_bound).1 hCu
      _ ≤ rawExpansion (G t) - (a + κ₂ * t ^ 2) := by rw [sub_zero]; exact sub_le_sub_right hlow _
  · calc rawExpansion (G t) - (a + κ₂ * t ^ 2)
        ≤ (⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 + C_upper * t ^ 4) - (a + κ₂ * t ^ 2) :=
          sub_le_sub_right hup _
      _ = (⟪u t, G t (u t)⟫ / ‖u t‖ ^ 2 - (a + κ₂ * t ^ 2)) + C_upper * t ^ 4 := by ring
      _ ≤ |C_quad| * t ^ 4 + C_upper * t ^ 4 := add_le_add (abs_le.mp hq_bound).2 le_rfl
      _ = (|C_quad| + C_upper) * t ^ 4 := by ring

/-- Second-order asymptotic expansion along `x(s) = x₀ + s n_{ij}` on `RegularSimplexGaussianModel`
(`thm:cclass-criterion`, `eq:cclass-expansion`). -/
theorem RegularSimplexGaussianModel.rawExpansion_softmaxCovMatrix_normal_slice_isBigO
    {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j) :
    (fun t => rawExpansion (softmaxCovMatrix C
        (boundarySlicePosterior (m.bayesPosterior x₀) i j t)).toEuclideanLin.toContinuousLinearMap -
      (m.bayesPosterior x₀ i +
        (m.bayesPosterior x₀ i / 2) * cclassTransitionCoeff C (m.bayesPosterior x₀) i j * t ^ 2))
      =O[nhds 0] fun t => t ^ 4 :=
  rawExpansion_softmaxCovMatrix_boundarySlice_isBigO m.three_le_classes hx₀.1
    (m.bayesPosterior_pos x₀) (m.sum_bayesPosterior x₀) hx₀.2.1 hx₀.2.2

private lemma rawExpansion_softmaxCovMatrix_boundarySlice_pos {C : ℕ} {p : Fin C → ℝ}
    {i j : Fin C} (hij : i ≠ j) (hp : ∀ r, 0 < p r) (hsum : ∑ r, p r = 1) (heq : p i = p j)
    (t : ℝ) : 0 < rawExpansion (softmaxCovOp (boundarySlicePosterior p i j t)) := by
  let q := facetEigenvector C i j; set pt := boundarySlicePosterior p i j t
  have hq_pos : 0 < dotProduct q.ofLp ((softmaxCovMatrix C pt).mulVec q.ofLp) := by
    rw [dotProduct_softmaxCovMatrix_mulVec, sum_mul_facetEigenvector hij,
      sum_mul_facetEigenvector_sq hij]
    have hpi := boundarySlicePosterior_pos hij hp hsum heq t i
    have hpj := boundarySlicePosterior_pos hij hp hsum heq t j
    have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hle1 : pt i + pt j ≤ 1 := by
      have hs := sum_boundarySlicePosterior hij hp hsum heq t
      have hnn : 0 ≤ ∑ r ∈ (Finset.univ.erase i).erase j, pt r :=
        Finset.sum_nonneg fun r _ => (boundarySlicePosterior_pos hij hp hsum heq t r).le
      rw [sum_fin_erase_two hij] at hs; linarith
    have hdiff : (1 / 2) * (pt i + pt j) - ((Real.sqrt 2)⁻¹ * (pt i - pt j)) ^ 2 =
        (1 / 2) * (pt i + pt j) * (1 - (pt i + pt j)) + 2 * pt i * pt j := by
      rw [show ((Real.sqrt 2)⁻¹ * (pt i - pt j)) ^ 2 = ((Real.sqrt 2)⁻¹ ^ 2) * (pt i -
        pt j) ^ 2 by ring,
        hsq2]; ring
    rw [hdiff]; positivity
  have hinner_pos : 0 < ⟪q, softmaxCovOp pt q⟫ := by
    rw [softmaxCovOp_apply]; rwa [euclideanSpace_inner_mulVec]
  exact hinner_pos.trans_le
    (inner_self_le_rawExpansion (softmaxCovOp pt) q (norm_facetEigenvector hij))

private lemma boundarySlice_quad_rem_bound {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hrem : (fun t => rawExpansion (softmaxCovOp (boundarySlicePosterior p i j t)) -
      (p i + (p i / 2) * cclassTransitionCoeff C p i j * t ^ 2)) =O[nhds 0] fun t => t ^ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → t ≠ 0 →
      |rawExpansion (softmaxCovOp (boundarySlicePosterior p i j t)) -
        (p i + (p i / 2) * cclassTransitionCoeff C p i j * t ^ 2)| < ε * t ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := hrem.bound
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hC₀; set B := |C₀| + 1
  refine ⟨min δ₁ (Real.sqrt (ε / B)), lt_min hδ₁ (Real.sqrt_pos.mpr (by positivity)),
    fun t ht ht_ne => ?_⟩
  have h1 := hball (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht (min_le_left _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
    show |t| ^ 4 = t ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at h1
  have hlt_rt : |t| < Real.sqrt (ε / B) := lt_of_lt_of_le ht (min_le_right _ _)
  have hsq_lt : t ^ 2 < ε / B := by
    have hsq := sq_lt_sq.mpr
      (by rwa [abs_of_pos (Real.sqrt_pos.mpr (by positivity))] : |t| < |Real.sqrt (ε / B)|)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hBt : B * t ^ 2 < ε := by rw [lt_div_iff₀' (by positivity)] at hsq_lt; linarith
  have hC0_le : C₀ * t ^ 4 ≤ B * t ^ 4 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)
  have ht4 : B * t ^ 4 = (B * t ^ 2) * t ^ 2 := by ring
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne; nlinarith

private lemma regularSimplex_normal_slice_quad_rem {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
      let t := (m.pairwiseDist / (2 * m.sigma ^ 2)) * s
      m.bayesPosterior (x₀ + s • m.pairwiseNormal i j) =
        boundarySlicePosterior (m.bayesPosterior x₀) i j t ∧
      |rawExpansion (softmaxCovOp (boundarySlicePosterior (m.bayesPosterior x₀) i j t)) -
        (m.bayesPosterior x₀ i + (m.bayesPosterior x₀ i / 2) *
          cclassTransitionCoeff C (m.bayesPosterior x₀) i j * t ^ 2)| < ε * t ^ 2 := by
  obtain ⟨δ, hδ, hrem⟩ :=
    boundarySlice_quad_rem_bound (m.rawExpansion_softmaxCovMatrix_normal_slice_isBigO hx₀) hε
  set α := m.pairwiseDist / (2 * m.sigma ^ 2)
  have hα : 0 < α := by have hd := m.pairwiseDist_pos; have hσ := m.sigma_pos; positivity
  refine ⟨δ / α, div_pos hδ hα, fun s hs hs_ne => ?_⟩
  set t := α * s
  have ht_ne : t ≠ 0 := mul_ne_zero hα.ne' hs_ne
  have ht_abs : |t| < δ := by
    rw [abs_mul, abs_of_pos hα, ← lt_div_iff₀' hα]
    exact abs_lt.mpr hs
  refine ⟨funext fun r => by
      rw [m.simplex_posterior_normal_slice hx₀ s r]; congr 1; dsimp [t]; ring,
    hrem t ht_abs ht_ne⟩

/-- Strict normal FTMLE maximum criterion (`thm:cclass-criterion`): when `ψ_{ij}(x₀) < 0`,
`x₀` is a strict normal FTMLE maximum along `n_{ij}`. -/
theorem RegularSimplexGaussianModel.thm_cclass_criterion_max
    {C d : ℕ} (m : RegularSimplexGaussianModel C d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j)
    (hψ : cclassTransitionCoeff C (m.bayesPosterior x₀) i j < 0) :
    IsStrictNormalFTMLEMax (probFTMLE K pStar) x₀ (m.pairwiseNormal i j) := by
  set a := m.bayesPosterior x₀ i
  set κ₂ := (a / 2) * cclassTransitionCoeff C (m.bayesPosterior x₀) i j
  have hκ₂ : κ₂ < 0 := mul_neg_of_pos_of_neg (by have := m.bayesPosterior_pos x₀ i; positivity) hψ
  obtain ⟨δ, hδ, hslice⟩ := regularSimplex_normal_slice_quad_rem m hx₀ (neg_pos.mpr hκ₂)
  refine ⟨δ, hδ, fun s hs hs_ne => ?_⟩; obtain ⟨hpost_eq, hrem⟩ := hslice s hs hs_ne
  set t := (m.pairwiseDist / (2 * m.sigma ^ 2)) * s
  have hraw_lt : rawExpansion (softmaxCovOp (boundarySlicePosterior (m.bayesPosterior x₀) i j t)) <
      a := by have := (abs_lt.mp hrem).2; dsimp [κ₂] at this; linarith
  have hc_pos : 0 < m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2) := by
    have hd := m.pairwiseDist_pos; have hσ := m.sigma_pos; positivity
  change probFTMLE K pStar (x₀ + s • m.pairwiseNormal i j) < probFTMLE K pStar x₀
  refine ftmle_lt_ftmle_of_rawExpansion_lt (by omega) ?_ ?_
  · change 0 < probExpansion pStar (x₀ + s • m.pairwiseNormal i j)
    rw [m.simplex_probExpansion_eq hpDiff hpEq, hpost_eq]
    exact mul_pos hc_pos (rawExpansion_softmaxCovMatrix_boundarySlice_pos hx₀.1
      (m.bayesPosterior_pos x₀) (m.sum_bayesPosterior x₀) hx₀.2.1 t)
  · change probExpansion pStar (x₀ + s • m.pairwiseNormal i j) < probExpansion pStar x₀
    rw [m.simplex_probExpansion_eq hpDiff hpEq (x₀ + s • m.pairwiseNormal i j), hpost_eq,
      (m.prop_cclass_direction K hpDiff hpEq hx₀).2.1]
    calc (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * rawExpansion _
        < (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * a :=
          mul_lt_mul_of_pos_left hraw_lt hc_pos
      _ = m.pairwiseDist * a / (Real.sqrt 2 * m.sigma ^ 2) := by ring

/-- Strict normal FTMLE minimum criterion (`thm:cclass-criterion`): when `0 < ψ_{ij}(x₀)`,
`x₀` is a strict normal FTMLE minimum along `n_{ij}`. -/
theorem RegularSimplexGaussianModel.thm_cclass_criterion_min
    {C d : ℕ} (m : RegularSimplexGaussianModel C d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j)
    (hψ : 0 < cclassTransitionCoeff C (m.bayesPosterior x₀) i j) :
    IsStrictNormalFTMLEMin (probFTMLE K pStar) x₀ (m.pairwiseNormal i j) := by
  set a := m.bayesPosterior x₀ i
  set κ₂ := (a / 2) * cclassTransitionCoeff C (m.bayesPosterior x₀) i j
  have hκ₂ : 0 < κ₂ := mul_pos (by have := m.bayesPosterior_pos x₀ i; positivity) hψ
  obtain ⟨δ, hδ, hslice⟩ := regularSimplex_normal_slice_quad_rem m hx₀ hκ₂
  refine ⟨δ, hδ, fun s hs hs_ne => ?_⟩; obtain ⟨hpost_eq, hrem⟩ := hslice s hs hs_ne
  set t := (m.pairwiseDist / (2 * m.sigma ^ 2)) * s; have ha_lt :
      a < rawExpansion (softmaxCovOp (boundarySlicePosterior (m.bayesPosterior x₀) i j t)) := by
    have := (abs_lt.mp hrem).1; dsimp [κ₂] at this; linarith
  have hd := m.pairwiseDist_pos; have hσ := m.sigma_pos
  have ha_pos : 0 < a := m.bayesPosterior_pos x₀ i
  have hc_pos : 0 < m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2) := by positivity
  change probFTMLE K pStar x₀ < probFTMLE K pStar (x₀ + s • m.pairwiseNormal i j)
  refine ftmle_lt_ftmle_of_rawExpansion_lt (by omega) (by
      change 0 < probExpansion pStar x₀; rw [(m.prop_cclass_direction K hpDiff hpEq hx₀).2.1]
      positivity) ?_
  change probExpansion pStar x₀ < probExpansion pStar (x₀ + s • m.pairwiseNormal i j)
  rw [m.simplex_probExpansion_eq hpDiff hpEq (x₀ + s • m.pairwiseNormal i j), hpost_eq,
    (m.prop_cclass_direction K hpDiff hpEq hx₀).2.1]
  calc m.pairwiseDist * a / (Real.sqrt 2 * m.sigma ^ 2)
      = (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * a := by ring
    _ < (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * rawExpansion _ :=
        mul_lt_mul_of_pos_left ha_lt hc_pos

end CClassCriterion

/-! ### Three-class normal-ridge transition (`cor:threeclass-transition`) -/

section ThreeClassTransition

/-- Critical tied posterior probability `a_c = (√57 - 3) / 12` at which the three-class normal
ridge transitions from a strict local maximum (`a > a_c`) to a strict local minimum (`a < a_c`)
(`cor:threeclass-transition`). -/
def threeClassCriticalProb : ℝ := (Real.sqrt 57 - 3) / 12

private lemma threeClassCriticalProb_sq_eq :
    6 * threeClassCriticalProb ^ 2 + 3 * threeClassCriticalProb - 2 = 0 := by
  have h57 : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  unfold threeClassCriticalProb; linear_combination (1 / 24 : ℝ) * h57

private lemma threeClassCriticalProb_bounds :
    1 / 3 < threeClassCriticalProb ∧ threeClassCriticalProb < 1 / 2 := by
  have h7 : (7 : ℝ) < Real.sqrt 57 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h8 : Real.sqrt 57 < 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold threeClassCriticalProb; constructor <;> linarith

private lemma threeClass_quad_factor (a : ℝ) : 6 * a ^ 2 + 3 * a - 2 =
      6 * (a - threeClassCriticalProb) * (a + threeClassCriticalProb + 1 / 2) := by
  have h0 := threeClassCriticalProb_sq_eq; linear_combination h0

/-- Closed-form three-class transition coefficient (`cor:threeclass-transition`):
`ψ_{ij}(x₀) = -(6 a² + 3 a - 2) / (3 a - 1)`. -/
theorem threeClass_cclassTransitionCoeff_eq {p : Fin 3 → ℝ} {i j : Fin 3}
    (hij : i ≠ j) (hsum : ∑ r, p r = 1) (heq : p i = p j) (hne : p i ≠ 1 / 3) :
    cclassTransitionCoeff 3 p i j = -(6 * p i ^ 2 + 3 * p i - 2) / (3 * p i - 1) := by
  have hcard : ((Finset.univ.erase i).erase j).card = 1 := by
    have hc1 := Finset.card_erase_of_mem (Finset.mem_univ i)
    have hc2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hc1; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard; have hpk : p k = 1 - 2 * p i := by
    rw [sum_fin_erase_two hij, hk, Finset.sum_singleton, ← heq] at hsum; linarith
  have hden : 3 * p i - 1 ≠ 0 := fun h0 => hne (by linarith)
  unfold cclassTransitionCoeff; rw [hk, Finset.sum_singleton, hpk,
    show p i - (1 - 2 * p i) = 3 * p i - 1 by ring]
  apply mul_right_cancel₀ hden
  calc (1 - 6 * p i + (1 - 2 * p i) * (1 - 2 * p i + 2 * (1 - 2 * p i)) / (3 * p i - 1)) *
          (3 * p i - 1)
      = (1 - 6 * p i) * (3 * p i - 1) + (1 - 2 * p i) * (1 - 2 * p i + 2 * (1 - 2 * p i)) := by
        rw [add_mul, div_mul_cancel₀ _ hden]
    _ = -(6 * p i ^ 2 + 3 * p i - 2) := by ring
    _ = (-(6 * p i ^ 2 + 3 * p i - 2) / (3 * p i - 1)) * (3 * p i - 1) := by
        rw [div_mul_cancel₀ _ hden]

/-- Three-class strict normal minimum regime `1 / 3 < a < a_c` (`cor:threeclass-transition`). -/
theorem RegularSimplexGaussianModel.cor_threeclass_transition_min
    {d : ℕ} (m : RegularSimplexGaussianModel 3 d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin 3}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j)
    (hlt : m.bayesPosterior x₀ i < threeClassCriticalProb) :
    IsStrictNormalFTMLEMin (probFTMLE K pStar) x₀ (m.pairwiseNormal i j) := by
  have hgt : 1 / 3 < m.bayesPosterior x₀ i := by
    simpa using (m.activeBoundaryFacet_prob_bounds hx₀).1
  set a := m.bayesPosterior x₀ i; have hnum_neg : 6 * a ^ 2 + 3 * a - 2 < 0 := by
    rw [threeClass_quad_factor]; have := threeClassCriticalProb_bounds.1; nlinarith
  exact m.thm_cclass_criterion_min K hpDiff hpEq hx₀
    (by rw [threeClass_cclassTransitionCoeff_eq hx₀.1 (m.sum_bayesPosterior x₀) hx₀.2.1
      (by linarith)]; exact div_pos (neg_pos.mpr hnum_neg) (by linarith))

/-- Three-class strict normal maximum regime `a_c < a < 1 / 2` (`cor:threeclass-transition`). -/
theorem RegularSimplexGaussianModel.cor_threeclass_transition_max
    {d : ℕ} (m : RegularSimplexGaussianModel 3 d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin 3}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j)
    (hgt : threeClassCriticalProb < m.bayesPosterior x₀ i) :
    IsStrictNormalFTMLEMax (probFTMLE K pStar) x₀ (m.pairwiseNormal i j) := by
  have h13 : 1 / 3 < m.bayesPosterior x₀ i := by
    simpa using (m.activeBoundaryFacet_prob_bounds hx₀).1
  set a := m.bayesPosterior x₀ i; have hnum_pos : 0 < 6 * a ^ 2 + 3 * a - 2 := by
    rw [threeClass_quad_factor]; have := threeClassCriticalProb_bounds.1; nlinarith
  exact m.thm_cclass_criterion_max K hpDiff hpEq hx₀
    (by rw [threeClass_cclassTransitionCoeff_eq hx₀.1 (m.sum_bayesPosterior x₀) hx₀.2.1
      (by linarith)]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) (by linarith))

private lemma threeClass_critical_eig_lt {a t lam pi pj pk wi wj wk : ℝ}
    (ha_sq : 6 * a ^ 2 + 3 * a - 2 = 0) (ha13 : 1 / 3 < a) (ha12 : a < 1 / 2) (ht : t ≠ 0)
    (hsum_p : pi + pj + pk = 1) (hsum_w : wi + wj + wk = 0)
    (hnorm_w : wi ^ 2 + wj ^ 2 + wk ^ 2 = 1)
    (hei : pi * (wi - (pi * wi + pj * wj + pk * wk)) = lam * wi)
    (hej : pj * (wj - (pi * wi + pj * wj + pk * wk)) = lam * wj)
    (hek : pk * (wk - (pi * wi + pj * wj + pk * wk)) = lam * wk)
    (hpi : pi = a * Real.exp t / (2 * a * Real.cosh t + (1 - 2 * a)))
    (hpj : pj = a * Real.exp (-t) / (2 * a * Real.cosh t + (1 - 2 * a)))
    (hpk : pk = (1 - 2 * a) / (2 * a * Real.cosh t + (1 - 2 * a))) : lam < a := by
  have hcosh2 : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
    rw [two_mul, Real.cosh_add, ← sq, ← sq, Real.sinh_sq]; ring
  have hexp_sq : Real.exp t ^ 2 + Real.exp (-t) ^ 2 = 2 * Real.cosh (2 * t) := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
  have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc_pos : 0 < Real.cosh t - 1 := by
    have hexp_ne : Real.exp t ≠ 1 := fun h => ht (Real.exp_injective (h.trans Real.exp_zero.symm))
    have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne)
    have hid : Real.cosh t - 1 = (Real.exp t - 1) ^ 2 * Real.exp (-t) / 2 := by
      rw [Real.cosh_eq]
      calc (Real.exp t + Real.exp (-t)) / 2 - 1
          = (Real.exp t * (Real.exp t * Real.exp (-t)) + Real.exp (-t) -
              2 * (Real.exp t * Real.exp (-t))) / 2 := by rw [hexp_mul]; ring
        _ = (Real.exp t - 1) ^ 2 * Real.exp (-t) / 2 := by ring
    rw [hid]; positivity
  have hZ_pos : 0 < 2 * a * Real.cosh t + (1 - 2 * a) := by
    have : 2 * a * Real.cosh t + (1 - 2 * a) = 1 + 2 * a * (Real.cosh t - 1) := by ring
    rw [this]; positivity
  have hchar_eq : lam ^ 2 - (1 - (pi ^ 2 + pj ^ 2 + pk ^ 2)) * lam + 3 * (pi * pj * pk) = 0 := by
    set μ := pi * wi + pj * wj + pk * wk
    have hi' : (pi - lam) * wi = pi * μ := by linear_combination hei
    have hj' : (pj - lam) * wj = pj * μ := by linear_combination hej
    have hk' : (pk - lam) * wk = pk * μ := by linear_combination hek
    have hpoly : pi * (pj - lam) * (pk - lam) + pj * (pk - lam) * (pi - lam) +
        pk * (pi - lam) * (pj - lam) = 0 := by
      by_cases hμ : μ = 0
      · rw [hμ, mul_zero] at hi' hj' hk'
        have h1 : (pi - lam) * (pj - lam) = 0 := by
          rcases mul_eq_zero.mp hi' with hpi0 | hwi0
          · exact mul_eq_zero_of_left hpi0 _
          · rcases mul_eq_zero.mp hj' with hpj0 | hwj0
            · exact mul_eq_zero_of_right _ hpj0
            · exfalso; have hwk0 : wk = 0 := by linarith
              rw [hwi0, hwj0, hwk0] at hnorm_w; norm_num at hnorm_w
        have h2 : (pj - lam) * (pk - lam) = 0 := by
          rcases mul_eq_zero.mp hj' with hpj0 | hwj0
          · exact mul_eq_zero_of_left hpj0 _
          · rcases mul_eq_zero.mp hk' with hpk0 | hwk0
            · exact mul_eq_zero_of_right _ hpk0
            · exfalso; have hwi0 : wi = 0 := by linarith
              rw [hwi0, hwj0, hwk0] at hnorm_w; norm_num at hnorm_w
        have h3 : (pk - lam) * (pi - lam) = 0 := by
          rcases mul_eq_zero.mp hk' with hpk0 | hwk0
          · exact mul_eq_zero_of_left hpk0 _
          · rcases mul_eq_zero.mp hi' with hpi0 | hwi0
            · exact mul_eq_zero_of_right _ hpi0
            · exfalso; have hwj0 : wj = 0 := by linarith
              rw [hwi0, hwj0, hwk0] at hnorm_w; norm_num at hnorm_w
        linear_combination pi * h2 + pj * h3 + pk * h1
      · have hmul0 : (pi * (pj - lam) * (pk - lam) + pj * (pk - lam) * (pi - lam) +
            pk * (pi - lam) * (pj - lam)) * μ = 0 := by
          calc _ = (pj - lam) * (pk - lam) * ((pi - lam) * wi) +
                  (pk - lam) * (pi - lam) * ((pj - lam) * wj) +
                  (pi - lam) * (pj - lam) * ((pk - lam) * wk) := by
                rw [hi', hj', hk']; ring
            _ = (pi - lam) * (pj - lam) * (pk - lam) * (wi + wj + wk) := by ring
            _ = 0 := by rw [hsum_w, mul_zero]
        exact (mul_eq_zero.mp hmul0).resolve_right hμ
    linear_combination hpoly + lam * (pi + pj + pk + 1 - lam) * hsum_p
  have hsq_sum : pi ^ 2 + pj ^ 2 + pk ^ 2 = (a ^ 2 * (2 * Real.cosh (2 * t)) + (1 - 2 * a) ^ 2) /
        (2 * a * Real.cosh t + (1 - 2 * a)) ^ 2 := by
    rw [hpi, hpj, hpk, div_pow, div_pow, div_pow, ← add_div, ← add_div,
      show (a * Real.exp t) ^ 2 + (a * Real.exp (-t)) ^ 2 =
        a ^ 2 * (Real.exp t ^ 2 + Real.exp (-t) ^ 2) by ring, hexp_sq]
  have hprod : pi * pj * pk = (a ^ 2 * (1 - 2 * a)) / (2 * a * Real.cosh t + (1 - 2 * a)) ^ 3 := by
    rw [hpi, hpj, hpk, div_mul_div_comm, div_mul_div_comm]; congr 1
    · calc a * Real.exp t * (a * Real.exp (-t)) * (1 - 2 * a)
          = a ^ 2 * (1 - 2 * a) * (Real.exp t * Real.exp (-t)) := by ring
        _ = a ^ 2 * (1 - 2 * a) := by rw [hexp_mul, mul_one]
    · ring
  have hS_lt : 1 - (pi ^ 2 + pj ^ 2 + pk ^ 2) < 2 * a := by
    have hnum : (2 * a * Real.cosh t + (1 - 2 * a)) ^ 2 *
        (2 * a - (1 - (pi ^ 2 + pj ^ 2 + pk ^ 2))) =
        2 * a * (3 * a - 1) + 4 * a * (4 * a - 1) * (Real.cosh t - 1) +
          8 * a ^ 3 * (Real.cosh t - 1) ^ 2 := by
      rw [hsq_sum]; field_simp [hZ_pos.ne']; rw [hcosh2]; ring
    have : 0 < 3 * a - 1 := by linarith
    have : 0 < 4 * a - 1 := by linarith
    have : 0 < 2 * a - (1 - (pi ^ 2 + pj ^ 2 + pk ^ 2)) :=
      pos_of_mul_pos_right (by rw [hnum]; positivity) (sq_nonneg _)
    linarith
  have hP_pos : 0 < a ^ 2 - (1 - (pi ^ 2 + pj ^ 2 + pk ^ 2)) * a + 3 * (pi * pj * pk) := by
    have hnum : (2 * a * Real.cosh t + (1 - 2 * a)) ^ 3 *
        (a ^ 2 - (1 - (pi ^ 2 + pj ^ 2 + pk ^ 2)) * a + 3 * (pi * pj * pk)) =
        (Real.cosh t - 1) ^ 2 * (4 * a ^ 3 * (7 * a - 2) + 8 * a ^ 5 * (Real.cosh t - 1)) +
          2 * a ^ 2 * (Real.cosh t - 1) * (6 * a ^ 2 + 3 * a - 2) := by
      rw [hsq_sum, hprod]; field_simp [hZ_pos.ne']; rw [hcosh2]; ring
    have : 0 < 7 * a - 2 := by linarith
    exact pos_of_mul_pos_right (by rw [hnum, ha_sq]; positivity) (pow_nonneg hZ_pos.le 3)
  by_contra hge; push Not at hge; nlinarith

/-- Critical three-class boundary point `a = a_c = (√57 - 3) / 12` remains a strict normal FTMLE
maximum (`cor:threeclass-transition`). -/
theorem RegularSimplexGaussianModel.cor_threeclass_transition_critical_max
    {d : ℕ} (m : RegularSimplexGaussianModel 3 d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin 3}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j)
    (hcrit : m.bayesPosterior x₀ i = threeClassCriticalProb) :
    IsStrictNormalFTMLEMax (probFTMLE K pStar) x₀ (m.pairwiseNormal i j) := by
  refine ⟨1, zero_lt_one, fun s _ hs_ne => ?_⟩
  have ha_sq : 6 * m.bayesPosterior x₀ i ^ 2 + 3 * m.bayesPosterior x₀ i - 2 = 0 := by
    rw [hcrit]; exact threeClassCriticalProb_sq_eq
  have ha13 : 1 / 3 < m.bayesPosterior x₀ i := by rw [hcrit]; exact threeClassCriticalProb_bounds.1
  have ha12 : m.bayesPosterior x₀ i < 1 / 2 := by rw [hcrit]; exact threeClassCriticalProb_bounds.2
  have hα : 0 < m.pairwiseDist / (2 * m.sigma ^ 2) := by
    have hd := m.pairwiseDist_pos; have hσ := m.sigma_pos; positivity
  set t := (m.pairwiseDist / (2 * m.sigma ^ 2)) * s
  have ht_ne : t ≠ 0 := mul_ne_zero hα.ne' hs_ne
  set pt := boundarySlicePosterior (m.bayesPosterior x₀) i j t
  have hcard : ((Finset.univ.erase i).erase j).card = 1 := by
    have hc1 := Finset.card_erase_of_mem (Finset.mem_univ i)
    have hc2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₀.1.symm, Finset.mem_univ j⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hc1; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard; have hki : k ≠ i := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hk ▸ Finset.mem_singleton_self k)).2).1 h
  have hkj : k ≠ j := fun h => (Finset.mem_erase.mp (hk ▸ Finset.mem_singleton_self k)).1 h
  have hpk : m.bayesPosterior x₀ k = 1 - 2 * m.bayesPosterior x₀ i := by
    have hs := m.sum_bayesPosterior x₀
    rw [sum_fin_erase_two hx₀.1, hk, Finset.sum_singleton, ← hx₀.2.1] at hs; linarith
  have hsum_pt : pt i + pt j + pt k = 1 := by
    have hs := sum_boundarySlicePosterior hx₀.1 (m.bayesPosterior_pos x₀)
      (m.sum_bayesPosterior x₀) hx₀.2.1 t
    rw [sum_fin_erase_two hx₀.1, hk, Finset.sum_singleton] at hs; exact hs
  obtain ⟨w, hw_norm, hw_ev⟩ := exists_unit_eigenvector_rawExpansion_softmaxCovMatrix (by omega)
    (fun r => (boundarySlicePosterior_pos hx₀.1 (m.bayesPosterior_pos x₀)
      (m.sum_bayesPosterior x₀) hx₀.2.1 t r).le)
    (sum_boundarySlicePosterior hx₀.1 (m.bayesPosterior_pos x₀) (m.sum_bayesPosterior x₀) hx₀.2.1 t)
  set lam := rawExpansion (softmaxCovOp pt)
  have hlam_pos : 0 < lam := rawExpansion_softmaxCovMatrix_boundarySlice_pos hx₀.1
    (m.bayesPosterior_pos x₀) (m.sum_bayesPosterior x₀) hx₀.2.1 t
  have hmul_comp : ∀ r : Fin 3, ((softmaxCovMatrix 3 pt).mulVec w.ofLp) r =
      pt r * (w r - (pt i * w i + pt j * w j + pt k * w k)) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, softmaxCovMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    have hdiag : (∑ x : Fin 3, (if r = x then pt r else 0) * w.ofLp x) = pt r * w r := by
      rw [Finset.sum_eq_single r (fun x _ hxr => by simp [Ne.symm hxr])
        (fun h => absurd (Finset.mem_univ r) h)]
      simp only [↓reduceIte]
    have hoff : (∑ x : Fin 3, pt r * pt x * w.ofLp x) =
        pt r * (pt i * w i + pt j * w j + pt k * w k) := by
      simp_rw [mul_assoc (pt r), ← Finset.mul_sum, sum_fin_erase_two hx₀.1, hk,
        Finset.sum_singleton]
    rw [hdiag, hoff, ← mul_sub]
  have hw_ev' : (softmaxCovMatrix 3 pt).mulVec w.ofLp = lam • w.ofLp := congr_arg WithLp.ofLp hw_ev
  have hev_comp : ∀ r : Fin 3,
      pt r * (w r - (pt i * w i + pt j * w j + pt k * w k)) = lam * w r := fun r => by
    rw [← hmul_comp r, congr_fun hw_ev' r]; rfl
  have hw_sum0 : w i + w j + w k = 0 := by
    have hsum1 : ∑ r : Fin 3, ((softmaxCovMatrix 3 pt).mulVec w.ofLp) r = 0 := by
      have hdot : dotProduct (1 : Fin 3 → ℝ) ((softmaxCovMatrix 3 pt).mulVec w.ofLp) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, softmaxCovMatrix_isSymm,
          softmaxCovMatrix_mulVec_one (sum_boundarySlicePosterior hx₀.1 (m.bayesPosterior_pos x₀)
            (m.sum_bayesPosterior x₀) hx₀.2.1 t), zero_dotProduct]
      simpa [dotProduct] using hdot
    have hev_sum : ∑ r : Fin 3, ((softmaxCovMatrix 3 pt).mulVec w.ofLp) r =
        lam * (w i + w j + w k) := by
      simp_rw [congr_fun hw_ev', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        sum_fin_erase_two hx₀.1, hk, Finset.sum_singleton]
    rcases mul_eq_zero.mp (hev_sum.symm.trans hsum1) with h0 | hsum0
    · exact absurd h0 hlam_pos.ne'
    · exact hsum0
  have hw_norm3 : w i ^ 2 + w j ^ 2 + w k ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rw [euclideanSpace_norm_sq_sum, sum_fin_erase_two hx₀.1, hk, Finset.sum_singleton] at h1
    exact h1
  have hlam_lt : lam < m.bayesPosterior x₀ i :=
    threeClass_critical_eig_lt ha_sq ha13 ha12 ht_ne hsum_pt hw_sum0 hw_norm3
      (hev_comp i) (hev_comp j) (hev_comp k)
      (by simp [pt, boundarySlicePosterior])
      (by simp [pt, boundarySlicePosterior, hx₀.1.symm])
      (by simp [pt, boundarySlicePosterior, hki, hkj, hpk])
  have hc_pos : 0 < m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2) := by
    have hd := m.pairwiseDist_pos; have hσ := m.sigma_pos; positivity
  have hpt_eq : boundarySlicePosterior (m.bayesPosterior x₀) i j
      (m.pairwiseDist * s / (2 * m.sigma ^ 2)) = pt := by dsimp [pt, t]; congr 1; ring
  change probFTMLE K pStar (x₀ + s • m.pairwiseNormal i j) < probFTMLE K pStar x₀
  refine ftmle_lt_ftmle_of_rawExpansion_lt (by omega) ?_ ?_
  · change 0 < probExpansion pStar (x₀ + s • m.pairwiseNormal i j)
    rw [m.simplex_probExpansion_eq hpDiff hpEq,
      funext fun r => m.simplex_posterior_normal_slice hx₀ s r, hpt_eq]
    exact mul_pos hc_pos hlam_pos
  · change probExpansion pStar (x₀ + s • m.pairwiseNormal i j) < probExpansion pStar x₀
    rw [m.simplex_probExpansion_eq hpDiff hpEq (x₀ + s • m.pairwiseNormal i j),
      funext fun r => m.simplex_posterior_normal_slice hx₀ s r, hpt_eq,
      (m.prop_cclass_direction K hpDiff hpEq hx₀).2.1]
    calc (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * lam
        < (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * m.bayesPosterior x₀ i :=
          mul_lt_mul_of_pos_left hlam_lt hc_pos
      _ = m.pairwiseDist * m.bayesPosterior x₀ i / (Real.sqrt 2 * m.sigma ^ 2) := by ring

end ThreeClassTransition

end Papers.arxiv_2609_39190
