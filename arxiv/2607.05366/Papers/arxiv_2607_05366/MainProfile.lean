module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.EdgeworthProfile

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli

/-!
# Main Depth-Profile Scaling Limit, Maximal Depth, Typical Vertex Depth, and Remark 3.14

This module completes Section 3.4 and proves the main theorems of Section 1 of Emmanuel Kammerer
(`arXiv:2607.05366v1`) under standard Lean axioms:

1. **Theorem 1.1 (`\label{theoreme profil}`)**: under bounded weights (`IsBoundedWeight f c`) and
   centered ergodic log-weights (`HasErgodicLogWeight f 0`), almost surely:
   - $W_\infty(0) > 0$ and the real zero set $\mathcal{Z} = \{z < 1 : W_\infty(z) = 0\} \subset
     (-\infty, 1) \setminus \{0\}$ is at most countable with isolated points;
   - the local Gaussian scaling limit of $\mathbb{L}_n(k)$ holds uniformly over $k \in \mathbb{N}$;
   - for every compact $K \subset (-\infty, 1)$ disjoint from $\mathcal{Z}$,
     $\mathbb{L}_n(\lfloor e^z \mathrm{h}_n \rfloor) = \exp(S_{\lfloor e^z \mathrm{h}_n \rfloor} +
     (1 - z)e^z \mathrm{h}_n - \frac{1}{2}\log \mathrm{h}_n + O(1))$ uniformly in $z \in K$;
   - $\mathrm{h}_n / \log n \to 1$ and $d(\mathcal{T}_n) / \log n \to e$ almost surely.
2. **Theorem 1.3 (`\label{th hauteur sommet typique}`)**: for every $\varepsilon > 0$, almost
   surely $\sum_{(1 - \varepsilon)\log n \le k \le (1 + \varepsilon)\log n} \mathbb{L}_n(k) \sim n$,
   and the depth $d(V_n)$ of a conditionally uniform random vertex $V_n$ of $\mathcal{T}_n$
   satisfies $d(V_n) / \log n \to 1$ in probability.
3. **Remark 3.14 (`\label{more precise behaviour of h n}`)**: existence of a deterministic sequence
   $\varepsilon_n \downarrow 0$ along which both $\mathcal{L}_n(0)$ and $n$ concentrate on
   $[(1 - \varepsilon_n)\log n, (1 + \varepsilon_n)\log n]$ almost surely, implying
   $\mathrm{h}_n = \log n - S_{\lfloor \log n \rfloor} + O(1) + o(|S_{\lfloor \log n \rfloor}|)$
   under slow oscillation of $S$.

## Main declarations

* `Papers.«arxiv-2607.05366».profileZeroSet`: random real zero set
  $\mathcal{Z}(\omega) = \{z < 1 : W_\infty(\omega, z) = 0\}$.
* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_tendsto_treeDepth_div_log`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.theorem_profile`:
  Theorem 1.1 (`\label{theoreme profil}`).
* `Papers.«arxiv-2607.05366».uniformVertexDepthProb`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_tendsto_typical_depth_count_div`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.tendsto_uniform_vertex_depth_prob`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.tendstoInMeasure_uniform_vertex_depth`:
  Theorem 1.3 (`\label{th hauteur sommet typique}`).
* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_tendsto_weighted_profile_window_div`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.exists_shrinking_window_profile_equiv`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_invWeightSum_sub_log_add_logWeightSum`:
  Remark 3.14 (`\label{more precise behaviour of h n}`).

## Source correspondence

* Section 1, Theorem 1.1 & Section 3.4 (`depth_weighted_trees.tex`, `\label{theoreme profil}`,
  lines 225–237 and 914–943): `profileZeroSet`, `ae_tendsto_treeDepth_div_log`, `theorem_profile`.
* Section 1, Theorem 1.3 & Section 3.4 (`depth_weighted_trees.tex`,
  `\label{th hauteur sommet typique}`, lines 243–249 and 945–965):
  `uniformVertexDepthProb`, `ae_tendsto_typical_depth_count_div`,
  `tendsto_uniform_vertex_depth_prob`, `tendstoInMeasure_uniform_vertex_depth`.
* Section 3.4, Remark 3.14 (`depth_weighted_trees.tex`, `\label{more precise behaviour of h n}`,
  lines 966–970): `ae_tendsto_weighted_profile_window_div`,
  `exists_shrinking_window_profile_equiv`, `ae_invWeightSum_sub_log_add_logWeightSum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Elementary Chernoff exponent inequalities -/

private lemma exp_sub_mul_one_add_lt_one {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Real.exp x - x * (1 + ε) ≤ 1 - x * (ε / 2) := by
  let x : ℝ := min (ε / 4) (1 / 2)
  have hx_pos : 0 < x := lt_min (by positivity) (by norm_num)
  have hx_le_half : x ≤ 1 / 2 := min_le_right _ _
  have hx_le_ε4 : x ≤ ε / 4 := min_le_left _ _
  have hexp_x : Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
    have h1 : Real.exp x ≤ 1 / (1 - x) := by
      have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      exact (le_div_iff₀' (by linarith)).mpr (by linarith)
    have h2 : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg x]
    exact h1.trans h2
  exact ⟨x, hx_pos, by linarith, by nlinarith⟩

private lemma exp_neg_add_mul_one_sub_lt_one {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℝ, 0 < y ∧ Real.exp (-y) + y * (1 - ε) ≤ 1 - y * (ε / 2) := by
  let y : ℝ := min (ε / 4) (1 / 2)
  have hy_pos : 0 < y := lt_min (by positivity) (by norm_num)
  have hy_le_ε4 : y ≤ ε / 4 := min_le_left _ _
  have hexp_neg : Real.exp (-y) ≤ 1 - y + (3 / 4) * y ^ 2 := by
    have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have hsq : (1 + y / 2) ^ 2 ≤ Real.exp y := by
      calc (1 + y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
        _ = Real.exp y := by rw [sq, ← Real.exp_add, add_halves]
    have hprod : 1 ≤ Real.exp y * (1 - y + (3 / 4) * y ^ 2) := by
      have hnn : 0 ≤ 1 - y + (3 / 4) * y ^ 2 := by nlinarith [sq_nonneg (y - 2 / 3)]
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy_pos.le 3
      have hy4 : 0 ≤ y ^ 4 := pow_nonneg hy_pos.le 4
      calc (1 : ℝ) ≤ 1 + (1 / 2) * y ^ 3 + (3 / 16) * y ^ 4 := by linarith
        _ = (1 + y / 2) ^ 2 * (1 - y + (3 / 4) * y ^ 2) := by ring
        _ ≤ Real.exp y * (1 - y + (3 / 4) * y ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos y)).mpr hprod
  exact ⟨y, hy_pos, by nlinarith⟩

/-! ### Random zero set $\mathcal{Z}$ and uniform vertex-depth law -/

/-- Random set of real zeros $\mathcal{Z}(\omega) = \{z \in (-\infty, 1) : W_\infty(\omega, z) =
0\}$ from Theorem 1.1. -/
def profileZeroSet (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) : Set ℝ :=
  {z : ℝ | z < 1 ∧ profileScaledLimit f c T ω (z : ℂ) = 0}

theorem mem_profileZeroSet_iff {f : ℕ → ℝ} {c : ℝ} {Ω : Type*}
    {T : (k : ℕ) → Ω → RecursiveTree k} {ω : Ω} {z : ℝ} :
    z ∈ profileZeroSet f c T ω ↔ z < 1 ∧ profileScaledLimit f c T ω (z : ℂ) = 0 :=
  Iff.rfl

/-- Conditional probability that a uniformly chosen vertex of `T : RecursiveTree n` has depth in
`s ⊆ ℝ`. -/
noncomputable def uniformVertexDepthProb {n : ℕ} (T : RecursiveTree n) (s : Set ℝ) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun v : Fin (n + 1) ↦ (T.depth v : ℝ) ∈ s).card : ℝ) / ((n : ℝ) + 1)

theorem uniformVertexDepthProb_def {n : ℕ} (T : RecursiveTree n) (s : Set ℝ) :
    uniformVertexDepthProb T s =
      by
        classical
        exact ((Finset.univ.filter fun v : Fin (n + 1) ↦ (T.depth v : ℝ) ∈ s).card : ℝ) /
          ((n : ℝ) + 1) := by
  rfl

namespace IsDepthWeightedTreeProcess

section MainResults

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

/-- Almost-sure maximal depth scaling limit $d(\mathcal{T}_n) / \log n \to e$ (last assertion of
Theorem 1.1). -/
theorem ae_tendsto_treeDepth_div_log (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds (Real.exp 1)) := by
  obtain ⟨_, _, hC₁⟩ := normProd_ofReal_asymptotic_O1 hf 1
  filter_upwards [hT.ae_tendsto_profileMartingale_real hf (by norm_num : (1 : ℝ) < 2),
    hT.ae_tendsto_invWeightSum_div_log hf h_erg,
    hT.ae_countable_isolated_zeros_limit hf h_erg,
    hT.ae_universal_large_deviation_profile hf h_erg] with
    ω ⟨L₁, hL₁_nn, hM₁_lim⟩ hh_lim ⟨_, h0_not_Z, _, hiso_Z⟩ hld_univ
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Upper bound: `d(T_n) / log n < e + ε` eventually via `ℒ_n(1) = C_n(1) M_n(1)`
  let δ_u : ℝ := min (1 / 4) (ε / (8 * Real.exp 1))
  have hδu_pos : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu_le : δ_u ≤ 1 / 4 := min_le_left _ _
  obtain ⟨C_u, hCu_ge1, hCu⟩ := h_erg.exp_neg_logWeightSum_bounds hδu_pos
  have hCu_pos : 0 < C_u := zero_lt_one.trans_le hCu_ge1
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_const_div : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (C_u * (L₁ + 1)) / ((1 - δ_u) * Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (ht_log.const_mul_atTop (by linarith))
  have hev_ub : ∀ᶠ (n : ℕ) in Filter.atTop,
      ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ) < Real.exp 1 + ε := by
    filter_upwards [Filter.eventually_ge_atTop (max (baseStep c) 3),
      (tendsto_order.mp hM₁_lim).2 (L₁ + 1) (by linarith),
      (tendsto_order.mp hh_lim).2 (1 + δ_u) (by linarith),
      (tendsto_order.mp ht_const_div).2 (ε / 2) (half_pos hε)] with
      n hn hM_lt hh_lt hrem_lt
    have hn_bs : baseStep c ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let d_n : ℕ := (T n ω).treeDepth
    have hexp_d : C_u⁻¹ * Real.exp ((1 - δ_u) * (d_n : ℝ)) ≤
        ((T n ω).profileLaplace f 1).re := by
      have h1 : C_u⁻¹ * Real.exp ((1 - δ_u) * (d_n : ℝ)) ≤
          Real.exp (1 * (d_n : ℝ) - logWeightSum f d_n) := by
        calc C_u⁻¹ * Real.exp ((1 - δ_u) * (d_n : ℝ))
            = Real.exp (1 * (d_n : ℝ)) * (C_u⁻¹ * Real.exp (-δ_u * (d_n : ℝ))) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (1 * (d_n : ℝ)) * Real.exp (-logWeightSum f d_n) :=
              mul_le_mul_of_nonneg_left (hCu d_n).1 (Real.exp_pos _).le
          _ = Real.exp (1 * (d_n : ℝ) - logWeightSum f d_n) := by
              rw [← Real.exp_add, sub_eq_add_neg]
      exact h1.trans (by simpa using (T n ω).exp_treeDepth_le_profileLaplace_ofReal_re f 1)
    obtain ⟨r₁, _, hr₁_np, hC₁_eq⟩ := hC₁ T ω hn_bs 1 le_rfl
    have hC₁_ub : (normProd f c T n ω 1).re ≤ Real.exp (Real.exp 1 * invWeightSum f c T n ω) := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, hC₁_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hL₁_eq : ((T n ω).profileLaplace f 1).re =
        (normProd f c T n ω 1).re * (profileMartingale f c T n ω 1).re := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
        mul_div_cancel₀ _ (normProd_real_pos hf.pos c T n ω 1).ne']
    have hM₁_pos : 0 < (profileMartingale f c T n ω 1).re := by
      simpa using profileMartingale_real_pos hf.pos c T n ω 1
    have hh_ub : invWeightSum f c T n ω ≤ (1 + δ_u) * Real.log (n : ℝ) :=
      ((div_lt_iff₀ hlog_pos).mp hh_lt).le
    have hcomb : Real.exp ((1 - δ_u) * (d_n : ℝ)) ≤
        C_u * (L₁ + 1) * Real.exp (Real.exp 1 * (1 + δ_u) * Real.log (n : ℝ)) := by
      have hprod_ub : ((T n ω).profileLaplace f 1).re ≤
          Real.exp (Real.exp 1 * (1 + δ_u) * Real.log (n : ℝ)) * (L₁ + 1) := by
        rw [hL₁_eq]
        exact mul_le_mul
          (hC₁_ub.trans (Real.exp_le_exp.mpr (by
            have hm := mul_le_mul_of_nonneg_left hh_ub (Real.exp_pos 1).le
            linarith)))
          (by simpa using hM_lt.le) hM₁_pos.le (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left (hexp_d.trans hprod_ub) hCu_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hCu_pos.ne', one_mul] at hm
      exact hm.trans_eq (by ring)
    have hlog_ineq : (1 - δ_u) * (d_n : ℝ) ≤
        Real.log (C_u * (L₁ + 1)) + Real.exp 1 * (1 + δ_u) * Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hcomb
      rwa [Real.log_exp,
        Real.log_mul (mul_pos hCu_pos (by linarith)).ne' (Real.exp_pos _).ne',
        Real.log_exp] at h
    have hdiv_ineq : (d_n : ℝ) / Real.log (n : ℝ) ≤
        Real.exp 1 * (1 + δ_u) / (1 - δ_u) +
          Real.log (C_u * (L₁ + 1)) / ((1 - δ_u) * Real.log (n : ℝ)) := by
      have hden_pos : 0 < (1 - δ_u) * Real.log (n : ℝ) := mul_pos (by linarith) hlog_pos
      have hd := (div_le_div_iff_of_pos_right hden_pos).mpr hlog_ineq
      have lhs_eq : ((1 - δ_u) * (d_n : ℝ)) / ((1 - δ_u) * Real.log (n : ℝ)) =
          (d_n : ℝ) / Real.log (n : ℝ) := by
        field_simp [(by linarith : (1 - δ_u) ≠ 0), hlog_pos.ne']
      have rhs_eq : (Real.log (C_u * (L₁ + 1)) +
            Real.exp 1 * (1 + δ_u) * Real.log (n : ℝ)) /
            ((1 - δ_u) * Real.log (n : ℝ)) =
          Real.exp 1 * (1 + δ_u) / (1 - δ_u) +
            Real.log (C_u * (L₁ + 1)) / ((1 - δ_u) * Real.log (n : ℝ)) := by
        field_simp [(by linarith : (1 - δ_u) ≠ 0), hlog_pos.ne']; ring
      rwa [lhs_eq, rhs_eq] at hd
    have hgap_δ : Real.exp 1 * (1 + δ_u) / (1 - δ_u) ≤ Real.exp 1 + ε / 2 := by
      have h1 : δ_u ≤ ε / (8 * Real.exp 1) := min_le_right _ _
      have h2 : 8 * Real.exp 1 * δ_u ≤ ε := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.exp 1)
        rwa [mul_div_cancel₀ _ (by positivity : (8 * Real.exp 1) ≠ 0)] at hm
      have h3 : (ε / 2) * δ_u ≤ ε / 8 := by
        have hm := mul_le_mul_of_nonneg_left hδu_le (half_pos hε).le
        linarith
      rw [div_le_iff₀ (by linarith : 0 < 1 - δ_u)]
      have hd1 : Real.exp 1 * (1 + δ_u) = Real.exp 1 + Real.exp 1 * δ_u := by ring
      have hd2 : (Real.exp 1 + ε / 2) * (1 - δ_u) =
          Real.exp 1 - Real.exp 1 * δ_u + ε / 2 - (ε / 2) * δ_u := by ring
      linarith [Real.exp_pos 1]
    linarith
  -- Lower bound: `e - ε < d(T_n) / log n` eventually via occupied depth `⌊e^z h_n⌋`
  let δ_l : ℝ := min (1 / 2) (ε / (4 * Real.exp 1))
  have hδl_pos : 0 < δ_l := lt_min (by norm_num) (by positivity)
  let x₀ : ℝ := 1 - δ_l
  have hx₀_lt1 : x₀ < 1 := by dsimp only [x₀]; linarith
  let Z_M : Set ℝ := {x : ℝ | x < 1 ∧ profileMartingaleLimit f c T ω (x : ℂ) = 0}
  have hz_ex : ∃ z : ℝ, x₀ ≤ z ∧ z < 1 ∧ profileScaledLimit f c T ω (z : ℂ) ≠ 0 := by
    by_cases hx0 : x₀ ∈ Z_M
    · obtain ⟨r, hr_pos, hiso⟩ := hiso_Z x₀ hx0
      let z : ℝ := x₀ + min (r / 2) (δ_l / 2)
      have hz_gt : x₀ < z := by
        dsimp only [z]; linarith [lt_min (half_pos hr_pos) (half_pos hδl_pos)]
      have hz_lt1 : z < 1 := by
        dsimp only [z, x₀]; linarith [min_le_right (r / 2) (δ_l / 2)]
      have hz_not_Z : z ∉ Z_M := fun hzZ ↦ by
        have hmem : z ∈ Set.Ioo (x₀ - r) (x₀ + r) ∩ Z_M :=
          ⟨⟨by dsimp only [z]; linarith [hr_pos],
            by dsimp only [z]; linarith [min_le_left (r / 2) (δ_l / 2), hr_pos]⟩, hzZ⟩
        rw [hiso, Set.mem_singleton_iff] at hmem
        linarith
      refine ⟨z, hz_gt.le, hz_lt1, (profileScaledLimit_ne_zero_iff f c T ω (z : ℂ)).mpr ?_⟩
      intro h0; exact hz_not_Z ⟨hz_lt1, h0⟩
    · refine ⟨x₀, le_rfl, hx₀_lt1, (profileScaledLimit_ne_zero_iff f c T ω (x₀ : ℂ)).mpr ?_⟩
      intro h0; exact hx0 ⟨hx₀_lt1, h0⟩
  obtain ⟨z, hxz, hz_lt1, hWz_ne⟩ := hz_ex
  have hexp_z_ge : Real.exp 1 - ε / 4 ≤ Real.exp z := by
    have h1 : Real.exp (1 - δ_l) ≤ Real.exp z := Real.exp_le_exp.mpr hxz
    have h2 : Real.exp 1 * (1 - δ_l) ≤ Real.exp (1 - δ_l) := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-δ_l)]) (Real.exp_pos 1).le
    have h3 : Real.exp 1 * δ_l ≤ ε / 4 := by
      have hle : δ_l ≤ ε / (4 * Real.exp 1) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le
      calc Real.exp 1 * δ_l ≤ Real.exp 1 * (ε / (4 * Real.exp 1)) := hm
        _ = ε / 4 := by field_simp [(Real.exp_pos 1).ne']
    linarith
  obtain ⟨_, _, N_ld, hN_ld⟩ := hld_univ isCompact_singleton
    (Set.singleton_subset_iff.mpr hz_lt1)
    (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hWz_ne)
  let δ_h : ℝ := ε / (4 * Real.exp 1)
  have hδh_pos : 0 < δ_h := by dsimp only [δ_h]; positivity
  have ht_inv_log : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_log
  have hev_lb : ∀ᶠ (n : ℕ) in Filter.atTop,
      Real.exp 1 - ε < ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max N_ld 3),
      (tendsto_order.mp hh_lim).1 (1 - δ_h) (by linarith),
      (tendsto_order.mp ht_inv_log).2 (ε / 4) (by positivity)] with
      n hn hh_gt hinv_lt
    have hn_N : N_ld ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hocc := (hN_ld n hn_N z (Set.mem_singleton z)).1
    have hd_ge_floor : ⌊Real.exp z * invWeightSum f c T n ω⌋₊ ≤ (T n ω).treeDepth :=
      ((T n ω).one_le_levelCount_iff_le_treeDepth _).mp hocc
    have hd_gt : Real.exp z * invWeightSum f c T n ω - 1 < ((T n ω).treeDepth : ℝ) :=
      (Nat.sub_one_lt_floor _).trans_le (Nat.cast_le.mpr hd_ge_floor)
    have hh_lb : (1 - δ_h) * Real.log (n : ℝ) < invWeightSum f c T n ω :=
      (lt_div_iff₀ hlog_pos).mp hh_gt
    have hexp_z_le_e : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr hz_lt1.le
    have hprod_lb : (Real.exp 1 - ε / 2) * Real.log (n : ℝ) ≤
        Real.exp z * invWeightSum f c T n ω := by
      have h1 : Real.exp z * ((1 - δ_h) * Real.log (n : ℝ)) ≤
          Real.exp z * invWeightSum f c T n ω :=
        mul_le_mul_of_nonneg_left hh_lb.le (Real.exp_pos z).le
      have h2 : Real.exp z * δ_h ≤ ε / 4 := by
        calc Real.exp z * δ_h
            ≤ Real.exp 1 * δ_h := mul_le_mul_of_nonneg_right hexp_z_le_e hδh_pos.le
          _ = ε / 4 := by dsimp only [δ_h]; field_simp [(Real.exp_pos 1).ne']
      have hm1 := mul_le_mul_of_nonneg_right hexp_z_ge hlog_pos.le
      have hm2 := mul_le_mul_of_nonneg_right h2 hlog_pos.le
      linarith
    have hdiv_gt := (div_lt_div_iff_of_pos_right hlog_pos).mpr
      (show (Real.exp 1 - ε / 2) * Real.log (n : ℝ) - 1 < ((T n ω).treeDepth : ℝ) by linarith)
    have hsplit : ((Real.exp 1 - ε / 2) * Real.log (n : ℝ) - 1) / Real.log (n : ℝ) =
        Real.exp 1 - ε / 2 - 1 / Real.log (n : ℝ) := by
      field_simp [hlog_pos.ne']
    rw [hsplit] at hdiv_gt
    linarith
  filter_upwards [hev_lb, hev_ub] with n hlb hub
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 1.1 (`\label{theoreme profil}`)**: complete depth-profile scaling limit,
large-deviation asymptotic on compact subsets disjoint from $\mathcal{Z}$, and almost-sure limits
$\mathrm{h}_n / \log n \to 1$ and $d(\mathcal{T}_n) / \log n \to e$ for depth-weighted recursive
trees with bounded centered-ergodic weights. -/
theorem theorem_profile (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P,
      0 < (profileScaledLimit f c T ω 0).re ∧
      profileZeroSet f c T ω ⊆ Set.Iio 1 \ {0} ∧
      (profileZeroSet f c T ω).Countable ∧
      (∀ z ∈ profileZeroSet f c T ω,
        ∃ r > 0, Set.Ioo (z - r) (z + r) ∩ profileZeroSet f c T ω = {z}) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ k : ℕ,
        |((T n ω).levelCount k : ℝ) -
            ((profileScaledLimit f c T ω 0).re * Real.exp (invWeightSum f c T n ω) /
                Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)) *
              Real.exp (logWeightSum f k -
                (((k : ℝ) - invWeightSum f c T n ω) /
                  Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2)| ≤
          ε * Real.exp (logWeightSum f k) *
            (Real.exp (invWeightSum f c T n ω) / Real.sqrt (invWeightSum f c T n ω))) ∧
      (∀ {K : Set ℝ}, IsCompact K → K ⊆ Set.Iio 1 →
        Disjoint K (profileZeroSet f c T ω) →
        ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
          1 ≤ (T n ω).levelCount ⌊Real.exp z * invWeightSum f c T n ω⌋₊ ∧
          ∃ R : ℝ, |R| ≤ C ∧
            ((T n ω).levelCount ⌊Real.exp z * invWeightSum f c T n ω⌋₊ : ℝ) =
              Real.exp (logWeightSum f ⌊Real.exp z * invWeightSum f c T n ω⌋₊ +
                (1 - z) * Real.exp z * invWeightSum f c T n ω -
                (1 / 2) * Real.log (invWeightSum f c T n ω) + R)) ∧
      Filter.Tendsto (fun n : ℕ ↦ invWeightSum f c T n ω / Real.log (n : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds (Real.exp 1)) := by
  filter_upwards [hT.ae_local_limit_profile hf h_erg,
    hT.ae_countable_isolated_zeros_limit hf h_erg,
    hT.ae_universal_large_deviation_profile hf h_erg,
    hT.ae_tendsto_invWeightSum_div_log hf h_erg,
    hT.ae_tendsto_treeDepth_div_log hf h_erg] with
    ω ⟨hW0_pos, hloc⟩ ⟨_, h0_not_ZM, hZM_cnt, hZM_iso⟩ hld hh_lim hd_lim
  have hZ_eq : profileZeroSet f c T ω =
      {z : ℝ | z < 1 ∧ profileMartingaleLimit f c T ω (z : ℂ) = 0} := by
    ext z; simp [profileZeroSet]
  refine ⟨hW0_pos, ?_, hZ_eq ▸ hZM_cnt, hZ_eq ▸ hZM_iso, hloc, ?_, hh_lim, hd_lim⟩
  · intro z hz
    rw [hZ_eq] at hz
    exact ⟨Set.mem_Iio.mpr hz.1, fun h0 ↦ h0_not_ZM ((Set.mem_singleton_iff.mp h0) ▸ hz)⟩
  · intro K hK hK_sub hdisj
    refine hld hK hK_sub fun z hzK hWz0 ↦ Set.disjoint_left.mp hdisj hzK ?_
    exact ⟨Set.mem_Iio.mp (hK_sub hzK), hWz0⟩

/-! ### Theorem 1.3 and Remark 3.14 -/

private lemma sum_weighted_profile_outside_window_le {f : ℕ → ℝ} {c : ℝ}
    (hf : IsBoundedWeight f c) {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω)
    {n : ℕ} {ε x_u y_l L_u L_l δ_h γ : ℝ} (hn1 : (1 : ℝ) ≤ n) (hn_pos : (0 : ℝ) < n)
    (hx_u_pos : 0 < x_u) (hy_l_pos : 0 < y_l)
    (hexp_u : Real.exp x_u - x_u * (1 + ε) ≤ 1 - x_u * (ε / 2))
    (hexp_l : Real.exp (-y_l) + y_l * (1 - ε) ≤ 1 - y_l * (ε / 2))
    (hγ_u : γ ≤ x_u * (ε / 2)) (hγ_l : γ ≤ y_l * (ε / 2))
    (hδh_pos : 0 < δ_h) (hδ_prod : (Real.exp x_u + 1) * δ_h = γ / 4)
    (hh_ub : invWeightSum f c T n ω ≤ (1 + δ_h) * Real.log (n : ℝ))
    {r_u r_l : ℝ} (hru_np : r_u ≤ 0) (hrl_np : r_l ≤ 0)
    (hCu_eq : (normProd f c T n ω (x_u : ℂ)).re =
      Real.exp (Real.exp x_u * invWeightSum f c T n ω + r_u))
    (hCl_eq : (normProd f c T n ω ((-y_l : ℝ) : ℂ)).re =
      Real.exp (Real.exp (-y_l) * invWeightSum f c T n ω + r_l))
    (hMu_lt : (profileMartingale f c T n ω (x_u : ℂ)).re < L_u + 1)
    (hMl_lt : (profileMartingale f c T n ω ((-y_l : ℝ) : ℂ)).re < L_l + 1) :
    (by
      classical
      exact ∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ ↦ ¬((1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
            (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ))),
        ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) ≤
      (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) := by
  classical
  let P_win : ℕ → Prop := fun k ↦
    (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)
  let g_k : ℕ → ℝ := fun k ↦ ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)
  let F_hi := (Finset.range (n + 1)).filter fun k : ℕ ↦ (1 + ε) * Real.log (n : ℝ) < (k : ℝ)
  let F_lo := (Finset.range (n + 1)).filter fun k : ℕ ↦ (k : ℝ) < (1 - ε) * Real.log (n : ℝ)
  have hsub_union : (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k) ⊆ F_hi ∪ F_lo :=
    fun k hk ↦ by
      obtain ⟨hkr, hnot⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_union]
      by_cases h1 : (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hkr, lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hkr, lt_of_not_ge h1⟩)
  have hhi_bd : ∑ k ∈ F_hi, g_k k ≤ (L_u + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) := by
    have h1 : ∑ k ∈ F_hi, g_k k ≤
        (n : ℝ) ^ (-x_u * (1 + ε)) * ((T n ω).profileLaplace f (x_u : ℂ)).re := by
      rw [RecursiveTree.profileLaplace_ofReal_re_eq_sum_levelCount, Finset.mul_sum]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity)
      have hgt := (Finset.mem_filter.mp hk).2
      dsimp only [g_k]; rw [Real.rpow_def_of_pos hn_pos]
      calc ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)
          = ((T n ω).levelCount k : ℝ) *
              (Real.exp (Real.log (n : ℝ) * (-x_u * (1 + ε))) *
                Real.exp (x_u * (1 + ε) * Real.log (n : ℝ) - logWeightSum f k)) := by
              rw [← Real.exp_add]; congr 2; ring
        _ ≤ ((T n ω).levelCount k : ℝ) *
              (Real.exp (Real.log (n : ℝ) * (-x_u * (1 + ε))) *
                Real.exp (x_u * (k : ℝ) - logWeightSum f k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                  have hm := mul_le_mul_of_nonneg_left hgt.le hx_u_pos.le; linarith))
                (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
        _ = Real.exp (Real.log (n : ℝ) * (-x_u * (1 + ε))) *
              (((T n ω).levelCount k : ℝ) *
                Real.exp (x_u * (k : ℝ) - logWeightSum f k)) := by ring
    have hLu1_nn : 0 ≤ L_u + 1 :=
      (lt_of_lt_of_le (profileMartingale_real_pos hf.pos c T n ω x_u) hMu_lt.le).le
    have hLu_ub : ((T n ω).profileLaplace f (x_u : ℂ)).re ≤
        (L_u + 1) * (n : ℝ) ^ (Real.exp x_u * (1 + δ_h)) := by
      rw [show ((T n ω).profileLaplace f (x_u : ℂ)).re =
          (profileMartingale f c T n ω (x_u : ℂ)).re * (normProd f c T n ω (x_u : ℂ)).re by
        rw [profileMartingale_ofReal_re,
          div_mul_cancel₀ _ (normProd_real_pos hf.pos c T n ω x_u).ne']]
      exact mul_le_mul hMu_lt.le (by
          rw [hCu_eq, Real.rpow_def_of_pos hn_pos]
          exact Real.exp_le_exp.mpr (by
            have hm := mul_le_mul_of_nonneg_left hh_ub (Real.exp_pos x_u).le; linarith))
        (normProd_real_pos hf.pos c T n ω x_u).le hLu1_nn
    have hexp_hi : -x_u * (1 + ε) + Real.exp x_u * (1 + δ_h) ≤ 1 - δ_h - γ / 2 := by
      have hd0 : 0 ≤ Real.exp x_u * δ_h := mul_nonneg (Real.exp_pos x_u).le hδh_pos.le
      have hd1 : Real.exp x_u * δ_h + δ_h = γ / 4 := by
        calc Real.exp x_u * δ_h + δ_h = (Real.exp x_u + 1) * δ_h := by ring
          _ = γ / 4 := hδ_prod
      have hd2 : Real.exp x_u * (1 + δ_h) = Real.exp x_u + Real.exp x_u * δ_h := by ring
      have hd3 : -x_u * (1 + ε) = -(x_u * (1 + ε)) := neg_mul _ _
      linarith
    calc ∑ k ∈ F_hi, g_k k
        ≤ (n : ℝ) ^ (-x_u * (1 + ε)) * ((L_u + 1) * (n : ℝ) ^ (Real.exp x_u * (1 + δ_h))) :=
          h1.trans (mul_le_mul_of_nonneg_left hLu_ub (by positivity))
      _ = (L_u + 1) * (n : ℝ) ^ (-x_u * (1 + ε) + Real.exp x_u * (1 + δ_h)) := by
          rw [← mul_left_comm, ← Real.rpow_add hn_pos]
      _ ≤ (L_u + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_hi) hLu1_nn
  have hlo_bd : ∑ k ∈ F_lo, g_k k ≤ (L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) := by
    have h1 : ∑ k ∈ F_lo, g_k k ≤
        (n : ℝ) ^ (y_l * (1 - ε)) * ((T n ω).profileLaplace f ((-y_l : ℝ) : ℂ)).re := by
      rw [RecursiveTree.profileLaplace_ofReal_re_eq_sum_levelCount, Finset.mul_sum]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity)
      have hlt := (Finset.mem_filter.mp hk).2
      dsimp only [g_k]; rw [Real.rpow_def_of_pos hn_pos]
      calc ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)
          = ((T n ω).levelCount k : ℝ) *
              (Real.exp (Real.log (n : ℝ) * (y_l * (1 - ε))) *
                Real.exp (-y_l * (1 - ε) * Real.log (n : ℝ) - logWeightSum f k)) := by
              rw [← Real.exp_add]; congr 2; ring
        _ ≤ ((T n ω).levelCount k : ℝ) *
              (Real.exp (Real.log (n : ℝ) * (y_l * (1 - ε))) *
                Real.exp ((-y_l) * (k : ℝ) - logWeightSum f k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                  have hm := mul_le_mul_of_nonneg_left hlt.le hy_l_pos.le; linarith))
                (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
        _ = Real.exp (Real.log (n : ℝ) * (y_l * (1 - ε))) *
              (((T n ω).levelCount k : ℝ) *
                Real.exp ((-y_l) * (k : ℝ) - logWeightSum f k)) := by ring
    have hLl1_nn : 0 ≤ L_l + 1 :=
      (lt_of_lt_of_le (profileMartingale_real_pos hf.pos c T n ω (-y_l)) hMl_lt.le).le
    have hLl_ub : ((T n ω).profileLaplace f ((-y_l : ℝ) : ℂ)).re ≤
        (L_l + 1) * (n : ℝ) ^ (Real.exp (-y_l) * (1 + δ_h)) := by
      rw [show ((T n ω).profileLaplace f ((-y_l : ℝ) : ℂ)).re =
          (profileMartingale f c T n ω ((-y_l : ℝ) : ℂ)).re *
            (normProd f c T n ω ((-y_l : ℝ) : ℂ)).re by
        rw [profileMartingale_ofReal_re,
          div_mul_cancel₀ _ (normProd_real_pos hf.pos c T n ω (-y_l)).ne']]
      exact mul_le_mul hMl_lt.le (by
          rw [hCl_eq, Real.rpow_def_of_pos hn_pos]
          exact Real.exp_le_exp.mpr (by
            have hm := mul_le_mul_of_nonneg_left hh_ub (Real.exp_pos (-y_l)).le; linarith))
        (normProd_real_pos hf.pos c T n ω (-y_l)).le hLl1_nn
    have hexp_lo : y_l * (1 - ε) + Real.exp (-y_l) * (1 + δ_h) ≤ 1 - δ_h - γ / 2 := by
      have hd0 : 0 ≤ Real.exp x_u * δ_h := mul_nonneg (Real.exp_pos x_u).le hδh_pos.le
      have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : -y_l ≤ x_u))
        hδh_pos.le
      have hd1 : Real.exp x_u * δ_h + δ_h = γ / 4 := by
        calc Real.exp x_u * δ_h + δ_h = (Real.exp x_u + 1) * δ_h := by ring
          _ = γ / 4 := hδ_prod
      have hd2 : Real.exp (-y_l) * (1 + δ_h) = Real.exp (-y_l) + Real.exp (-y_l) * δ_h := by ring
      linarith
    calc ∑ k ∈ F_lo, g_k k
        ≤ (n : ℝ) ^ (y_l * (1 - ε)) * ((L_l + 1) * (n : ℝ) ^ (Real.exp (-y_l) * (1 + δ_h))) :=
          h1.trans (mul_le_mul_of_nonneg_left hLl_ub (by positivity))
      _ = (L_l + 1) * (n : ℝ) ^ (y_l * (1 - ε) + Real.exp (-y_l) * (1 + δ_h)) := by
          rw [← mul_left_comm, ← Real.rpow_add hn_pos]
      _ ≤ (L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_lo) hLl1_nn
  have hsum_u : ∑ k ∈ F_hi ∪ F_lo, g_k k ≤ ∑ k ∈ F_hi, g_k k + ∑ k ∈ F_lo, g_k k := by
    have hnn_int : 0 ≤ ∑ k ∈ F_hi ∩ F_lo, g_k k :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp only [g_k]; positivity
    linarith [Finset.sum_union_inter (s₁ := F_hi) (s₂ := F_lo) (f := g_k)]
  calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k), g_k k
      ≤ ∑ k ∈ F_hi ∪ F_lo, g_k k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by
          dsimp only [g_k]; positivity
    _ ≤ ∑ k ∈ F_hi, g_k k + ∑ k ∈ F_lo, g_k k := hsum_u
    _ ≤ (L_u + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) +
          (L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) := add_le_add hhi_bd hlo_bd
    _ = (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) := by ring

/-- Remark 3.14 (first equivalence): for every $\varepsilon > 0$, almost surely,
$$\frac{1}{\mathcal{L}_n(0)}
  \sum_{(1 - \varepsilon)\log n \le k \le (1 + \varepsilon)\log n}
    \mathbb{L}_n(k) e^{-S_k} \longrightarrow 1.$$ -/
theorem ae_tendsto_weighted_profile_window_div (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦
        (by
          classical
          exact ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
              (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)),
            ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) /
          ((T n ω).profileLaplace f 0).re)
      Filter.atTop (nhds 1) := by
  obtain ⟨x_u, hx_u_pos, hx_u_lt1, hexp_u⟩ := exp_sub_mul_one_add_lt_one hε
  obtain ⟨y_l, hy_l_pos, hexp_l⟩ := exp_neg_add_mul_one_sub_lt_one hε
  obtain ⟨_, _, hCu⟩ := normProd_ofReal_asymptotic_O1 hf x_u
  obtain ⟨_, _, hCl⟩ := normProd_ofReal_asymptotic_O1 hf (-y_l)
  obtain ⟨B_0, hB0_nn, hC0⟩ := normProd_ofReal_asymptotic_O1 hf 0
  have hae_Mu := hT.ae_tendsto_profileMartingale_real hf (hx_u_lt1.trans one_lt_two)
  have hae_Ml := hT.ae_tendsto_profileMartingale_real hf (by linarith : -y_l < 2)
  have hae_M0 := hT.ae_tendsto_profileMartingaleLimit_ofReal hf (x := 0) (by norm_num)
  filter_upwards [hae_Mu, hae_Ml, hae_M0, hT.ae_pos_profileMartingaleLimit_zero hf h_erg,
    hT.ae_tendsto_invWeightSum_div_log hf h_erg] with
    ω ⟨L_u, _, hMu_lim⟩ ⟨L_l, _, hMl_lim⟩ hM0_tend hM0_pos hh_lim
  classical
  have ht_re0 : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (profileMartingaleLimit f c T ω 0).re) :=
    (Complex.continuous_re.tendsto _).comp hM0_tend
  let γ_u : ℝ := x_u * (ε / 2)
  let γ_l : ℝ := y_l * (ε / 2)
  let γ : ℝ := min γ_u γ_l
  have hγ_pos : 0 < γ := lt_min (by dsimp only [γ_u]; positivity) (by dsimp only [γ_l]; positivity)
  let δ_h : ℝ := γ / (4 * (Real.exp x_u + 1))
  have hδh_pos : 0 < δ_h := by dsimp only [δ_h]; positivity
  have ht_tail : Filter.Tendsto
      (fun n : ℕ ↦ ((L_u + 1 + L_l + 1) * Real.exp B_0 /
        ((profileMartingaleLimit f c T ω 0).re / 2)) * (n : ℝ) ^ (-(γ / 2)))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos hγ_pos)).comp
      tendsto_natCast_atTop_atTop).const_mul _
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop (max (baseStep c) 3),
    (tendsto_order.mp hMu_lim).2 (L_u + 1) (by linarith),
    (tendsto_order.mp hMl_lim).2 (L_l + 1) (by linarith),
    (tendsto_order.mp ht_re0).1 ((profileMartingaleLimit f c T ω 0).re / 2)
      (half_lt_self hM0_pos),
    (tendsto_order.mp hh_lim).1 (1 - δ_h) (by linarith),
    (tendsto_order.mp hh_lim).2 (1 + δ_h) (by linarith),
    (tendsto_order.mp ht_tail).2 η hη] with
    n hn hMu_lt hMl_lt hM0_gt hh_gt hh_lt htail_lt
  have hn_bs : baseStep c ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hh_lb : (1 - δ_h) * Real.log (n : ℝ) ≤ invWeightSum f c T n ω :=
    ((lt_div_iff₀ hlog_pos).mp hh_gt).le
  have hh_ub : invWeightSum f c T n ω ≤ (1 + δ_h) * Real.log (n : ℝ) :=
    ((div_lt_iff₀ hlog_pos).mp hh_lt).le
  have hL0_pos : 0 < ((T n ω).profileLaplace f 0).re := by
    simpa using (T n ω).profileLaplace_real_pos f 0
  obtain ⟨r₀, hr₀_lb, _, hC0_eq⟩ := hC0 T ω hn_bs 0 le_rfl
  rw [Real.exp_zero, one_mul, Complex.ofReal_zero] at hC0_eq
  have hL0_lb : ((profileMartingaleLimit f c T ω 0).re / 2) * Real.exp (-B_0) *
      (n : ℝ) ^ (1 - δ_h) ≤ ((T n ω).profileLaplace f 0).re := by
    have hL0_eq : ((T n ω).profileLaplace f 0).re =
        (normProd f c T n ω 0).re * (profileMartingale f c T n ω 0).re := by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
        mul_div_cancel₀ _ (normProd_real_pos hf.pos c T n ω 0).ne']
    have hC0_lb : Real.exp (-B_0) * (n : ℝ) ^ (1 - δ_h) ≤ (normProd f c T n ω 0).re := by
      rw [hC0_eq, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hL0_eq]
    calc ((profileMartingaleLimit f c T ω 0).re / 2) * Real.exp (-B_0) * (n : ℝ) ^ (1 - δ_h)
        = (Real.exp (-B_0) * (n : ℝ) ^ (1 - δ_h)) *
            ((profileMartingaleLimit f c T ω 0).re / 2) := by ring
      _ ≤ (normProd f c T n ω 0).re * (profileMartingale f c T n ω 0).re :=
          mul_le_mul hC0_lb hM0_gt.le (half_pos hM0_pos).le
            (by simpa using (normProd_real_pos hf.pos c T n ω 0).le)
  let P_win : ℕ → Prop := fun k ↦
    (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)
  let g_k : ℕ → ℝ := fun k ↦ ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)
  have hsum_all : ∑ k ∈ Finset.range (n + 1), g_k k = ((T n ω).profileLaplace f 0).re := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp,
      RecursiveTree.profileLaplace_ofReal_re_eq_sum_levelCount]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [g_k]; rw [zero_mul, zero_sub]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) P_win g_k
  obtain ⟨r_u, _, hru_np, hCu_eq⟩ := hCu T ω hn_bs x_u le_rfl
  obtain ⟨r_l, _, hrl_np, hCl_eq⟩ := hCl T ω hn_bs (-y_l) le_rfl
  have hδ_prod : (Real.exp x_u + 1) * δ_h = γ / 4 := by
    dsimp only [δ_h]; field_simp [(by positivity : (0 : ℝ) < Real.exp x_u + 1).ne']
  have hnot_le : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k), g_k k ≤
      (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2) :=
    sum_weighted_profile_outside_window_le hf T ω hn1 hn_pos hx_u_pos hy_l_pos hexp_u hexp_l
      (min_le_left _ _) (min_le_right _ _) hδh_pos hδ_prod hh_ub hru_np hrl_np
      hCu_eq hCl_eq hMu_lt hMl_lt
  rw [hsum_all] at hsplit
  have hdist_eq : |(∑ k ∈ (Finset.range (n + 1)).filter P_win, g_k k) /
        ((T n ω).profileLaplace f 0).re - 1| =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k), g_k k) /
        ((T n ω).profileLaplace f 0).re := by
    have hdiff : (∑ k ∈ (Finset.range (n + 1)).filter P_win, g_k k) /
          ((T n ω).profileLaplace f 0).re - 1 =
        -((∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k), g_k k) /
          ((T n ω).profileLaplace f 0).re) := by
      field_simp [hL0_pos.ne']; linarith
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by dsimp only [g_k]; positivity) hL0_pos.le)]
  rw [Real.dist_eq, hdist_eq]
  calc (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k), g_k k) /
          ((T n ω).profileLaplace f 0).re
      ≤ ((L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2)) /
          (((profileMartingaleLimit f c T ω 0).re / 2) * Real.exp (-B_0) *
            (n : ℝ) ^ (1 - δ_h)) :=
        div_le_div₀ (by positivity) hnot_le (by positivity) hL0_lb
    _ = ((L_u + 1 + L_l + 1) * Real.exp B_0 /
          ((profileMartingaleLimit f c T ω 0).re / 2)) * (n : ℝ) ^ (-(γ / 2)) := by
        have hrp_div : (n : ℝ) ^ (1 - δ_h - γ / 2) / (n : ℝ) ^ (1 - δ_h) =
            (n : ℝ) ^ (-(γ / 2)) := by
          rw [← Real.rpow_sub hn_pos]; congr 1; ring
        have hexp_inv : (Real.exp (-B_0))⁻¹ = Real.exp B_0 := by
          rw [Real.exp_neg, inv_inv]
        calc ((L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - δ_h - γ / 2)) /
              (((profileMartingaleLimit f c T ω 0).re / 2) * Real.exp (-B_0) *
                (n : ℝ) ^ (1 - δ_h))
            = ((L_u + 1 + L_l + 1) * (Real.exp (-B_0))⁻¹ /
                ((profileMartingaleLimit f c T ω 0).re / 2)) *
                ((n : ℝ) ^ (1 - δ_h - γ / 2) / (n : ℝ) ^ (1 - δ_h)) := by
              field_simp [(Real.exp_pos (-B_0)).ne', hM0_pos.ne',
                (Real.rpow_pos_of_pos hn_pos (1 - δ_h)).ne']
          _ = _ := by rw [hexp_inv, hrp_div]
    _ < η := htail_lt

/-- **Theorem 1.3 (`\label{th hauteur sommet typique}`), almost-sure profile concentration**:
for every $\varepsilon > 0$, almost surely as $n \to \infty$,
$$\frac{1}{n} \sum_{(1 - \varepsilon)\log n \le k \le (1 + \varepsilon)\log n}
  \mathbb{L}_n(k) \longrightarrow 1.$$ -/
theorem ae_tendsto_typical_depth_count_div (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦
        (by
          classical
          exact ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
              (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)),
            ((T n ω).levelCount k : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨x_u, hx_u_pos, hx_u_lt1, hexp_u⟩ := exp_sub_mul_one_add_lt_one hε
  obtain ⟨y_l, hy_l_pos, hexp_l⟩ := exp_neg_add_mul_one_sub_lt_one hε
  obtain ⟨_, _, hCu⟩ := normProd_ofReal_asymptotic_O1 hf x_u
  obtain ⟨_, _, hCl⟩ := normProd_ofReal_asymptotic_O1 hf (-y_l)
  let γ : ℝ := min (x_u * (ε / 2)) (y_l * (ε / 2))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  let δ_S : ℝ := γ / 16
  have hδS_pos : 0 < δ_S := by dsimp only [δ_S]; positivity
  obtain ⟨C_S, hCS_ge1, hCS⟩ := h_erg.exp_neg_logWeightSum_bounds hδS_pos
  have hCS_pos : 0 < C_S := zero_lt_one.trans_le hCS_ge1
  let δ_h : ℝ := γ / (4 * (Real.exp x_u + 1))
  have hδh_pos : 0 < δ_h := by dsimp only [δ_h]; positivity
  have hae_Mu := hT.ae_tendsto_profileMartingale_real hf (hx_u_lt1.trans one_lt_two)
  have hae_Ml := hT.ae_tendsto_profileMartingale_real hf (by linarith : -y_l < 2)
  filter_upwards [hae_Mu, hae_Ml, hT.ae_tendsto_invWeightSum_div_log hf h_erg,
    hT.ae_tendsto_treeDepth_div_log hf h_erg] with
    ω ⟨L_u, hLu_nn, hMu_lim⟩ ⟨L_l, hLl_nn, hMl_lim⟩ hh_lim hd_lim
  classical
  have ht_err : Filter.Tendsto
      (fun n : ℕ ↦ 1 / (n : ℝ) + C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (-(γ / 4)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (-(γ / 4)))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < γ / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul (C_S * (L_u + 1 + L_l + 1))
    simpa using h1.add h2
  have hexp1_lt4 : Real.exp 1 < 4 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have h2 : (9 / 16 : ℝ) ≤ Real.exp (-1 / 2) := by
      calc (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
        _ ≤ (Real.exp (-1 / 4)) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp (-1 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
    have h3 : (81 / 256 : ℝ) ≤ Real.exp (-1) := by
      calc (81 / 256 : ℝ) = (9 / 16) ^ 2 := by norm_num
        _ ≤ (Real.exp (-1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ = Real.exp (-1) := by rw [sq, ← Real.exp_add]; ring_nf
    have hm := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    linarith
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop (max (baseStep c) 3),
    (tendsto_order.mp hMu_lim).2 (L_u + 1) (by linarith),
    (tendsto_order.mp hMl_lim).2 (L_l + 1) (by linarith),
    (tendsto_order.mp hh_lim).2 (1 + δ_h) (by linarith),
    (tendsto_order.mp hd_lim).2 4 hexp1_lt4,
    (tendsto_order.mp ht_err).2 η hη] with
    n hn hMu_lt hMl_lt hh_lt hd_lt herr_lt
  have hn_bs : baseStep c ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hh_ub : invWeightSum f c T n ω ≤ (1 + δ_h) * Real.log (n : ℝ) :=
    ((div_lt_iff₀ hlog_pos).mp hh_lt).le
  have hd_ub : ((T n ω).treeDepth : ℝ) ≤ 4 * Real.log (n : ℝ) :=
    ((div_lt_iff₀ hlog_pos).mp hd_lt).le
  let P_win : ℕ → Prop := fun k ↦
    (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)
  have hsum_all : ∑ k ∈ Finset.range (n + 1), ((T n ω).levelCount k : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (T n ω).sum_levelCount
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) P_win
    (fun k ↦ ((T n ω).levelCount k : ℝ))
  rw [hsum_all] at hsplit
  have hnot_le : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
      ((T n ω).levelCount k : ℝ) ≤
      C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - γ / 4) := by
    have hterm_S : ∀ k : ℕ, ((T n ω).levelCount k : ℝ) ≤
        C_S * (n : ℝ) ^ (4 * δ_S) *
          (((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) := fun k ↦ by
      by_cases hk_le : k ≤ (T n ω).treeDepth
      · have hk_ub : (k : ℝ) ≤ 4 * Real.log (n : ℝ) :=
          (Nat.cast_le.mpr hk_le).trans hd_ub
        have hexp1 : 1 ≤ C_S * (n : ℝ) ^ (4 * δ_S) * Real.exp (-logWeightSum f k) := by
          have hlb := (hCS k).1
          have hm := mul_le_mul_of_nonneg_left hlb hCS_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hCS_pos.ne', one_mul] at hm
          have hpow : Real.exp (δ_S * (k : ℝ)) ≤ (n : ℝ) ^ (4 * δ_S) := by
            rw [Real.rpow_def_of_pos hn_pos]
            exact Real.exp_le_exp.mpr (by
              have hm' := mul_le_mul_of_nonneg_left hk_ub hδS_pos.le; linarith)
          have hm2 := mul_le_mul hm hpow (Real.exp_pos _).le (by positivity)
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at hm2
          exact hm2.trans_eq (by ring)
        calc ((T n ω).levelCount k : ℝ) = ((T n ω).levelCount k : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((T n ω).levelCount k : ℝ) *
                (C_S * (n : ℝ) ^ (4 * δ_S) * Real.exp (-logWeightSum f k)) :=
              mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)
          _ = _ := by ring
      · push Not at hk_le
        rw [(T n ω).levelCount_eq_zero_of_treeDepth_lt hk_le]
        simp
    obtain ⟨_, _, hru_np, hCu_eq⟩ := hCu T ω hn_bs x_u le_rfl
    obtain ⟨_, _, hrl_np, hCl_eq⟩ := hCl T ω hn_bs (-y_l) le_rfl
    have hδ_prod : (Real.exp x_u + 1) * δ_h = γ / 4 := by
      dsimp only [δ_h]; field_simp [(by positivity : (0 : ℝ) < Real.exp x_u + 1).ne']
    have hsum_w : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
          ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k) ≤
        (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - γ / 2) := by
      have hw := sum_weighted_profile_outside_window_le hf T ω hn1 hn_pos hx_u_pos hy_l_pos
        hexp_u hexp_l (min_le_left _ _) (min_le_right _ _) hδh_pos hδ_prod hh_ub hru_np hrl_np
        hCu_eq hCl_eq hMu_lt hMl_lt
      exact hw.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity))
    calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
            ((T n ω).levelCount k : ℝ)
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
            C_S * (n : ℝ) ^ (4 * δ_S) *
              (((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) :=
          Finset.sum_le_sum fun k _ ↦ hterm_S k
      _ = C_S * (n : ℝ) ^ (4 * δ_S) *
            ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
              ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k) := by
          rw [← Finset.mul_sum]
      _ ≤ C_S * (n : ℝ) ^ (4 * δ_S) *
            ((L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - γ / 2)) :=
          mul_le_mul_of_nonneg_left hsum_w (by positivity)
      _ = C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - γ / 4) := by
          have hexp_eq : 4 * δ_S + (1 - γ / 2) = 1 - γ / 4 := by dsimp only [δ_S]; ring
          calc _ = C_S * (L_u + 1 + L_l + 1) *
                ((n : ℝ) ^ (4 * δ_S) * (n : ℝ) ^ (1 - γ / 2)) := by ring
            _ = _ := by rw [← Real.rpow_add hn_pos, hexp_eq]
  have hdiff_abs : |(∑ k ∈ (Finset.range (n + 1)).filter P_win, ((T n ω).levelCount k : ℝ)) /
        (n : ℝ) - 1| ≤
      1 / (n : ℝ) + C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (-(γ / 4)) := by
    have hrew : (∑ k ∈ (Finset.range (n + 1)).filter P_win, ((T n ω).levelCount k : ℝ)) /
          (n : ℝ) - 1 =
        (1 - ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
          ((T n ω).levelCount k : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; linarith
    rw [hrew, sub_div, abs_le]
    have hnn_not : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
        ((T n ω).levelCount k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hdiv_not : (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬P_win k),
          ((T n ω).levelCount k : ℝ)) / (n : ℝ) ≤
        C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (-(γ / 4)) := by
      calc _ ≤ (C_S * (L_u + 1 + L_l + 1) * (n : ℝ) ^ (1 - γ / 4)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hnot_le hn_pos.le
        _ = C_S * (L_u + 1 + L_l + 1) * ((n : ℝ) ^ (1 - γ / 4) / (n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_div_assoc]
        _ = _ := by rw [← Real.rpow_sub hn_pos]; congr 2; ring
    exact ⟨by linarith [div_nonneg zero_le_one hn_pos.le],
      by linarith [div_nonneg hnn_not hn_pos.le]⟩
  rw [Real.dist_eq]
  exact hdiff_abs.trans_lt herr_lt

/-- **Theorem 1.3 (`\label{th hauteur sommet typique}`), annealed uniform vertex-depth law**:
for every $\varepsilon > 0$, the probability that a conditionally uniform random vertex $V_n$ of
$\mathcal{T}_n$ satisfies $|d(V_n) / \log n - 1| > \varepsilon$ converges to `0` as $n \to \infty$:
$$\mathbb{E}\bigl[\mathbb{P}(|d(V_n) / \log n - 1| > \varepsilon \mid \mathcal{T}_n)\bigr]
  \longrightarrow 0.$$ -/
theorem tendsto_uniform_vertex_depth_prob (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, uniformVertexDepthProb (T n ω)
        {d : ℝ | ε < |d / Real.log (n : ℝ) - 1|} ∂P)
      Filter.atTop (nhds 0) := by
  classical
  have hae_zero : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ uniformVertexDepthProb (T n ω)
        {d : ℝ | ε < |d / Real.log (n : ℝ) - 1|})
      Filter.atTop (nhds 0) := by
    filter_upwards [hT.ae_tendsto_typical_depth_count_div hf h_erg hε] with ω hcnt
    have ht_n : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      refine h1.congr fun n ↦ ?_
      field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']; ring
    have ht_prod := (hcnt.mul ht_n)
    rw [mul_one] at ht_prod
    have ht_one_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub ht_prod
    rw [sub_self] at ht_one_sub
    refine squeeze_zero_norm' ?_ ht_one_sub
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [uniformVertexDepthProb_def, Real.norm_of_nonneg (by positivity)]
    let F_in := (Finset.range (n + 1)).filter
      fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)
    let V_out := Finset.univ.filter fun v : Fin (n + 1) ↦
      ε < |((T n ω).depth v : ℝ) / Real.log (n : ℝ) - 1|
    let V_in := Finset.univ.filter fun v : Fin (n + 1) ↦
      (1 - ε) * Real.log (n : ℝ) ≤ ((T n ω).depth v : ℝ) ∧
        ((T n ω).depth v : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)
    have hdisj : Disjoint V_out V_in := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      have h1 := (Finset.mem_filter.mp hv1).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hv2).2
      have habs : |((T n ω).depth v : ℝ) / Real.log (n : ℝ) - 1| ≤ ε := by
        rw [abs_le]
        exact ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hlog_pos]; linarith,
          by rw [sub_le_iff_le_add, div_le_iff₀ hlog_pos]; linarith⟩
      exact h1.not_ge habs
    have hcard_le : V_out.card + V_in.card ≤ n + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1))
    have hVin_eq : (V_in.card : ℝ) = ∑ k ∈ F_in, ((T n ω).levelCount k : ℝ) := by
      let g_ind : ℕ → ℝ := fun k ↦
        if (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ) then 1
        else 0
      have h1 := (T n ω).sum_levelCount_mul g_ind
      have hlhs : ∑ k ∈ Finset.range (n + 1), ((T n ω).levelCount k : ℝ) * g_ind k =
          ∑ k ∈ F_in, ((T n ω).levelCount k : ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [g_ind]; split_ifs <;> ring
      have hrhs : ∑ v : Fin (n + 1), g_ind ((T n ω).depth v) = (V_in.card : ℝ) := by
        dsimp only [V_in, g_ind]
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      linarith
    have hcast_le : (V_out.card : ℝ) ≤ ((n : ℝ) + 1) - (V_in.card : ℝ) := by
      have : (V_out.card : ℝ) + (V_in.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    calc (V_out.card : ℝ) / ((n : ℝ) + 1)
        ≤ (((n : ℝ) + 1) - (V_in.card : ℝ)) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hcast_le (by positivity)
      _ = 1 - ((∑ k ∈ F_in, ((T n ω).levelCount k : ℝ)) / (n : ℝ)) *
            ((n : ℝ) / ((n : ℝ) + 1)) := by
          rw [hVin_eq]
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn_ne, (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
  have hm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω ↦ uniformVertexDepthProb (T n ω) {d : ℝ | ε < |d / Real.log (n : ℝ) - 1|}) P :=
    fun n ↦ ((measurable_of_countable fun t : RecursiveTree n ↦
      uniformVertexDepthProb t {d : ℝ | ε < |d / Real.log (n : ℝ) - 1|}).comp
        (hT.measurable_tree n)).stronglyMeasurable.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ‖uniformVertexDepthProb (T n ω) {d : ℝ | ε < |d / Real.log (n : ℝ) - 1|}‖ ≤ 1 :=
    fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [uniformVertexDepthProb_def, Real.norm_of_nonneg (by positivity)]
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1))
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hm
    (integrable_const 1) hbound hae_zero

/-- **Theorem 1.3 (`\label{th hauteur sommet typique}`), `TendstoInMeasure` formulation**:
if `(V n)_{n ∈ ℕ}` is a sequence of random vertices `V n : Ω → Fin (n + 1)` chosen conditionally
uniformly given `T n`, then `d(V_n) / log n → 1` in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_uniform_vertex_depth (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {V : (n : ℕ) → Ω → Fin (n + 1)} (hV_meas : ∀ n, Measurable (V n))
    (hV_unif : ∀ (n : ℕ) (t : RecursiveTree n) (v : Fin (n + 1)),
      P.real (T n ⁻¹' {t} ∩ V n ⁻¹' {v}) = P.real (T n ⁻¹' {t}) / ((n : ℝ) + 1)) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦ ((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ))
      Filter.atTop (fun _ ↦ (1 : ℝ)) := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht := hT.tendsto_uniform_vertex_depth_prob hf h_erg (half_pos hε)
  have heq_prob : ∀ n : ℕ,
      P.real {ω | ε ≤ ‖((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ) - 1‖} ≤
        ∫ ω, uniformVertexDepthProb (T n ω)
          {d : ℝ | ε / 2 < |d / Real.log (n : ℝ) - 1|} ∂P := fun n ↦ by
    let A_n : Set ℝ := {d : ℝ | ε / 2 < |d / Real.log (n : ℝ) - 1|}
    let S_ev : Set Ω := {ω | ((T n ω).depth (V n ω) : ℝ) ∈ A_n}
    have hsub : {ω | ε ≤ ‖((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ) - 1‖} ⊆ S_ev :=
      fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
        change ε / 2 < |((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ) - 1|
        linarith
    have hm_t : ∀ t : RecursiveTree n, MeasurableSet (T n ⁻¹' {t}) :=
      fun t ↦ hT.measurable_tree n (measurableSet_singleton t)
    have hm_v : ∀ v : Fin (n + 1), MeasurableSet (V n ⁻¹' {v}) :=
      fun v ↦ hV_meas n (measurableSet_singleton v)
    have hS_meas : MeasurableSet S_ev := by
      have hS_eq : S_ev = ⋃ (t : RecursiveTree n) (v : Fin (n + 1))
          (_ : (t.depth v : ℝ) ∈ A_n), (T n ⁻¹' {t} ∩ V n ⁻¹' {v}) := by
        ext ω
        simp only [S_ev, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
        exact ⟨fun h ↦ ⟨T n ω, V n ω, h, rfl, rfl⟩,
          fun ⟨t, v, h, ht_eq, hv_eq⟩ ↦ by rwa [ht_eq, hv_eq]⟩
      rw [hS_eq]
      exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun v ↦
        MeasurableSet.iUnion fun _ ↦ (hm_t t).inter (hm_v v)
    have hlhs : P.real S_ev = ∑ t : RecursiveTree n,
        P.real (T n ⁻¹' {t}) * uniformVertexDepthProb t A_n := by
      have hpart : S_ev = ⋃ t ∈ (Finset.univ : Finset (RecursiveTree n)),
          (T n ⁻¹' {t} ∩ S_ev) := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff, exists_true_left]
        exact ⟨fun h ↦ ⟨T n ω, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      have hdisj_t : Set.PairwiseDisjoint (↑(Finset.univ : Finset (RecursiveTree n)))
          (fun t : RecursiveTree n ↦ T n ⁻¹' {t} ∩ S_ev) :=
        fun t₁ _ t₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
          hne ((Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1))
      rw [hpart, measureReal_biUnion_finset hdisj_t (fun t _ ↦ (hm_t t).inter hS_meas)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      let F_t := Finset.univ.filter fun v : Fin (n + 1) ↦ (t.depth v : ℝ) ∈ A_n
      have ht_eq : T n ⁻¹' {t} ∩ S_ev = ⋃ v ∈ F_t, (T n ⁻¹' {t} ∩ V n ⁻¹' {v}) := by
        ext ω
        simp only [S_ev, F_t, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨ht_ω, hA⟩ ↦ ⟨V n ω, ht_ω ▸ hA, ht_ω, rfl⟩,
          fun ⟨v, hA, ht_ω, hv_ω⟩ ↦ ⟨ht_ω, by rwa [ht_ω, hv_ω]⟩⟩
      have hdisj_v : Set.PairwiseDisjoint (F_t : Set (Fin (n + 1)))
          (fun v ↦ T n ⁻¹' {t} ∩ V n ⁻¹' {v}) :=
        fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
          hne ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
      rw [ht_eq, measureReal_biUnion_finset hdisj_v (fun v _ ↦ (hm_t t).inter (hm_v v))]
      simp_rw [hV_unif n t]
      rw [Finset.sum_const, nsmul_eq_mul, uniformVertexDepthProb_def]
      ring
    have hrhs : ∫ ω, uniformVertexDepthProb (T n ω) A_n ∂P =
        ∑ t : RecursiveTree n, P.real (T n ⁻¹' {t}) * uniformVertexDepthProb t A_n := by
      have hind : (fun ω ↦ uniformVertexDepthProb (T n ω) A_n) =
          fun ω ↦ ∑ t : RecursiveTree n,
            (T n ⁻¹' {t}).indicator (fun _ ↦ uniformVertexDepthProb t A_n) ω := by
        ext ω
        rw [Finset.sum_eq_single (T n ω)]
        · simp
        · intro t _ hne; simp [Set.indicator, hne.symm]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hind, integral_finsetSum _ fun t _ ↦ (integrable_const _).indicator (hm_t t)]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [integral_indicator_const _ (hm_t t), smul_eq_mul]
    exact (measureReal_mono hsub (measure_ne_top P _)).trans_eq (hlhs.trans hrhs.symm)
  have hreal_zero : Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | ε ≤ ‖((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ) - 1‖})
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ measureReal_nonneg) heq_prob
  have henn_eq : (fun n : ℕ ↦
        P {ω | ε ≤ ‖((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ) - 1‖}) =
      fun n : ℕ ↦ ENNReal.ofReal
        (P.real {ω | ε ≤ ‖((T n ω).depth (V n ω) : ℝ) / Real.log (n : ℝ) - 1‖}) :=
    funext fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [henn_eq]
  have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
  rw [ENNReal.ofReal_zero] at hcomp
  exact hcomp

/-- **Remark 3.14 (`\label{more precise behaviour of h n}`), shrinking concentration window**:
by the Borel–Cantelli lemma, there exists a deterministic strictly positive antitone sequence
`ε_seq : ℕ → ℝ` converging to `0` such that almost surely, both
$\mathcal{L}_n(0) \sim \sum_{(1 - \varepsilon_n)\log n \le k \le (1 + \varepsilon_n)\log n}
\mathbb{L}_n(k) e^{-S_k}$ and
$n \sim \sum_{(1 - \varepsilon_n)\log n \le k \le (1 + \varepsilon_n)\log n} \mathbb{L}_n(k)$
as $n \to \infty$. -/
theorem exists_shrinking_window_profile_equiv (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∃ ε_seq : ℕ → ℝ, (∀ n, 0 < ε_seq n) ∧ Antitone ε_seq ∧
      Filter.Tendsto ε_seq Filter.atTop (nhds 0) ∧
      ∀ᵐ ω ∂P,
        Filter.Tendsto
          (fun n : ℕ ↦
            (by
              classical
              exact ∑ k ∈ (Finset.range (n + 1)).filter
                (fun k : ℕ ↦ (1 - ε_seq n) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ (1 + ε_seq n) * Real.log (n : ℝ)),
                ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) /
              ((T n ω).profileLaplace f 0).re)
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (by
              classical
              exact ∑ k ∈ (Finset.range (n + 1)).filter
                (fun k : ℕ ↦ (1 - ε_seq n) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ (1 + ε_seq n) * Real.log (n : ℝ)),
                ((T n ω).levelCount k : ℝ)) / (n : ℝ))
          Filter.atTop (nhds 1) := by
  classical
  let R₁ : ℝ → ℕ → Ω → ℝ := fun ε n ω ↦
    (∑ k ∈ (Finset.range (n + 1)).filter
        (fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)),
      ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) /
      ((T n ω).profileLaplace f 0).re
  let R₂ : ℝ → ℕ → Ω → ℝ := fun ε n ω ↦
    (∑ k ∈ (Finset.range (n + 1)).filter
        (fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)),
      ((T n ω).levelCount k : ℝ)) / (n : ℝ)
  have hR₁_meas : ∀ (ε : ℝ) (n : ℕ), Measurable (R₁ ε n) := fun ε n ↦
    (measurable_of_countable fun t : RecursiveTree n ↦
      (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
            (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)),
        (t.levelCount k : ℝ) * Real.exp (-logWeightSum f k)) /
        (t.profileLaplace f 0).re).comp (hT.measurable_tree n)
  have hR₂_meas : ∀ (ε : ℝ) (n : ℕ), Measurable (R₂ ε n) := fun ε n ↦
    (measurable_of_countable fun t : RecursiveTree n ↦
      (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ ↦ (1 - ε) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
            (k : ℝ) ≤ (1 + ε) * Real.log (n : ℝ)),
        (t.levelCount k : ℝ)) / (n : ℝ)).comp (hT.measurable_tree n)
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by dsimp only [δ]; positivity
  have hδ_anti : Antitone δ := fun m₁ m₂ hm ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  let badStep : ℕ → ℕ → Set Ω := fun m n ↦
    {ω | δ m < |R₁ (δ m) n ω - 1|} ∪ {ω | δ m < |R₂ (δ m) n ω - 1|}
  have hbad_meas : ∀ m n : ℕ, MeasurableSet (badStep m n) := fun m n ↦
    (measurableSet_lt (measurable_const (a := δ m))
      (continuous_abs.measurable.comp
        ((hR₁_meas (δ m) n).sub (measurable_const (a := (1 : ℝ)))))).union
      (measurableSet_lt (measurable_const (a := δ m))
        (continuous_abs.measurable.comp
          ((hR₂_meas (δ m) n).sub (measurable_const (a := (1 : ℝ))))))
  let Bad : ℕ → ℕ → Set Ω := fun m K ↦ ⋃ n ≥ K, badStep m n
  have hBad_meas : ∀ m K : ℕ, MeasurableSet (Bad m K) := fun m K ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hbad_meas m n
  have hBad_anti : ∀ m : ℕ, Antitone (Bad m) := fun m K₁ K₂ hK ω hω ↦ by
    simp only [Bad, Set.mem_iUnion] at hω ⊢
    obtain ⟨n, hn, h⟩ := hω
    exact ⟨n, hK.trans hn, h⟩
  have hBad_lim : ∀ m : ℕ, ∃ K : ℕ, P (Bad m K) ≤ (2⁻¹ : ℝ≥0∞) ^ m := fun m ↦ by
    have hae_m : ∀ᵐ ω ∂P,
        Filter.Tendsto (fun n ↦ R₁ (δ m) n ω) Filter.atTop (nhds 1) ∧
          Filter.Tendsto (fun n ↦ R₂ (δ m) n ω) Filter.atTop (nhds 1) :=
      (hT.ae_tendsto_weighted_profile_window_div hf h_erg (hδ_pos m)).and
        (hT.ae_tendsto_typical_depth_count_div hf h_erg (hδ_pos m))
    have hinter_zero : P (⋂ K : ℕ, Bad m K) = 0 := by
      refine measure_mono_null (fun ω hω ↦ show ¬ _ from fun hgood ↦ ?_) (ae_iff.mp hae_m)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hgood.1 (δ m) (hδ_pos m)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hgood.2 (δ m) (hδ_pos m)
      have hmem := Set.mem_iInter.mp hω (max K₁ K₂)
      simp only [Bad, badStep, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at hmem
      obtain ⟨n, hn, h1 | h2⟩ := hmem
      · have hd := hK₁ n ((le_max_left _ _).trans hn)
        rw [Real.dist_eq] at hd
        exact h1.not_ge hd.le
      · have hd := hK₂ n ((le_max_right _ _).trans hn)
        rw [Real.dist_eq] at hd
        exact h2.not_ge hd.le
    have ht_zero : Filter.Tendsto (fun K : ℕ ↦ P (Bad m K)) Filter.atTop (nhds 0) := by
      have ht := tendsto_measure_iInter_atTop
        (fun K ↦ (hBad_meas m K).nullMeasurableSet) (hBad_anti m) ⟨0, measure_ne_top P _⟩
      rwa [hinter_zero] at ht
    have hpow_pos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ m := ENNReal.pow_pos (by norm_num) m
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht_zero).2 _ hpow_pos)
    exact ⟨K, (hK K le_rfl).le⟩
  choose K_raw hK_raw using hBad_lim
  let N : ℕ → ℕ := fun m ↦ Nat.rec (K_raw 0) (fun j prev ↦ max (prev + 1) (K_raw (j + 1))) m
  have hN_ge_K : ∀ m : ℕ, K_raw m ≤ N m
    | 0 => le_rfl
    | m + 1 => le_max_right _ _
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N m)) (le_max_left _ _)
  have hN_ge_id : ∀ m : ℕ, m ≤ N m := hN_strict.id_le
  let S_idx : ℕ → Finset ℕ := fun n ↦
    @Finset.filter ℕ (fun m ↦ N m ≤ n) (fun m ↦ Nat.decLe (N m) n) (Finset.range (n + 1))
  let idx : ℕ → ℕ := fun n ↦
    if h : (S_idx n).Nonempty then (S_idx n).max' h else 0
  have hS_sub : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → S_idx n₁ ⊆ S_idx n₂ := fun {n₁ n₂} hn m hm ↦ by
    obtain ⟨hmr, hmN⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hmr; omega), hmN.trans hn⟩
  have hidx_mono : Monotone idx := fun n₁ n₂ hn ↦ by
    dsimp only [idx]
    by_cases h1 : (S_idx n₁).Nonempty
    · have h2 : (S_idx n₂).Nonempty := h1.mono (hS_sub hn)
      simp only [h1, h2, ↓reduceDIte]
      exact Finset.max'_subset h1 (hS_sub hn)
    · simp only [h1, ↓reduceDIte]
      exact Nat.zero_le _
  have hidx_ge : ∀ {M n : ℕ}, N M ≤ n → M ≤ idx n := fun {M n} hNM ↦ by
    have hmem : M ∈ S_idx n := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_ge_id M).trans hNM)), hNM⟩
    have hne : (S_idx n).Nonempty := ⟨M, hmem⟩
    dsimp only [idx]
    simp only [hne, ↓reduceDIte]
    exact Finset.le_max' (S_idx n) M hmem
  have hN_idx_le : ∀ {n : ℕ}, N 0 ≤ n → N (idx n) ≤ n := fun {n} hn0 ↦ by
    have hmem0 : 0 ∈ S_idx n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hn0⟩
    have hne : (S_idx n).Nonempty := ⟨0, hmem0⟩
    dsimp only [idx]
    simp only [hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem (S_idx n) hne)).2
  let ε_seq : ℕ → ℝ := fun n ↦ δ (idx n)
  have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n ↦ hδ_pos (idx n)
  have hε_anti : Antitone ε_seq := fun _ _ hn ↦ hδ_anti (hidx_mono hn)
  have hε_zero : Filter.Tendsto ε_seq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
    refine ⟨N M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)]
    exact (hδ_anti (hidx_ge hn)).trans_lt hM
  have hsum_ne_top : (∑' m : ℕ, P (Bad m (N m))) ≠ ⊤ := by
    have hle : (∑' m : ℕ, P (Bad m (N m))) ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m :=
      tsum_le_tsum fun m ↦
        (measure_mono (hBad_anti m (hN_ge_K m))).trans (hK_raw m)
    rw [ENNReal.tsum_geometric_two] at hle
    exact (hle.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  refine ⟨ε_seq, hε_pos, hε_anti, hε_zero, ?_⟩
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hω
  have hconv : ∀ b : Bool,
      Filter.Tendsto (fun n ↦ if b then R₁ (ε_seq n) n ω else R₂ (ε_seq n) n ω)
        Filter.atTop (nhds 1) := fun b ↦ by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hη
    let M : ℕ := max M₀ M₁
    refine ⟨N M, fun n hn ↦ ?_⟩
    have hn0 : N 0 ≤ n := (hN_strict.monotone (Nat.zero_le M)).trans hn
    have hm_ge_M0 : M₀ ≤ idx n := (le_max_left _ _).trans (hidx_ge hn)
    have hm_ge_M1 : M₁ ≤ idx n := (le_max_right _ _).trans (hidx_ge hn)
    have hnot_bad : ω ∉ Bad (idx n) (N (idx n)) := hM₀ (idx n) hm_ge_M0
    have hnot_step : ω ∉ badStep (idx n) n := fun hs ↦
      hnot_bad (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hN_idx_le hn0, hs⟩⟩)
    simp only [badStep, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot_step
    rw [Real.dist_eq]
    cases b
    · simpa using hnot_step.2.trans_lt ((hδ_anti hm_ge_M1).trans_lt hM₁)
    · simpa using hnot_step.1.trans_lt ((hδ_anti hm_ge_M1).trans_lt hM₁)
  exact ⟨by simpa using hconv true, by simpa using hconv false⟩

/-- **Remark 3.14 (`\label{more precise behaviour of h n}`), refined expansion of
$\mathrm{h}_n$**: if `ε_seq : ℕ → ℝ` is a concentration window sequence (as provided by
`exists_shrinking_window_profile_equiv`) and $S_k = \sum_{j < k} \log f(j)$ oscillates slowly
around $\lfloor \log n \rfloor$ on $[(1 - \varepsilon_n)\log n, (1 + \varepsilon_n)\log n]$ with
relative error $u_n \to 0$, then almost surely
$\mathrm{h}_n = \log n - S_{\lfloor \log n \rfloor} + O(1) + o(|S_{\lfloor \log n \rfloor}|)$. -/
theorem ae_invWeightSum_sub_log_add_logWeightSum (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε_seq u_seq : ℕ → ℝ}
    (hwin : ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n : ℕ ↦
          (by
            classical
            exact ∑ k ∈ (Finset.range (n + 1)).filter
              (fun k : ℕ ↦ (1 - ε_seq n) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (1 + ε_seq n) * Real.log (n : ℝ)),
              ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) /
            ((T n ω).profileLaplace f 0).re)
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (by
            classical
            exact ∑ k ∈ (Finset.range (n + 1)).filter
              (fun k : ℕ ↦ (1 - ε_seq n) * Real.log (n : ℝ) ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (1 + ε_seq n) * Real.log (n : ℝ)),
              ((T n ω).levelCount k : ℝ)) / (n : ℝ))
        Filter.atTop (nhds 1))
    (hu_zero : Filter.Tendsto u_seq Filter.atTop (nhds 0))
    (hosc : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ k : ℕ,
      (1 - ε_seq n) * Real.log (n : ℝ) ≤ (k : ℝ) →
      (k : ℝ) ≤ (1 + ε_seq n) * Real.log (n : ℝ) →
      |logWeightSum f k - logWeightSum f ⌊Real.log (n : ℝ)⌋₊| ≤
        |u_seq n| * |logWeightSum f ⌊Real.log (n : ℝ)⌋₊|) :
    ∃ v_seq : ℕ → ℝ, Filter.Tendsto v_seq Filter.atTop (nhds 0) ∧
      ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c,
        |invWeightSum f c T n ω - (Real.log (n : ℝ) - logWeightSum f ⌊Real.log (n : ℝ)⌋₊)| ≤
          C + v_seq n * |logWeightSum f ⌊Real.log (n : ℝ)⌋₊| := by
  classical
  let v_seq : ℕ → ℝ := fun n ↦ |u_seq n|
  have hv_zero : Filter.Tendsto v_seq Filter.atTop (nhds 0) := by
    simpa [v_seq] using hu_zero.abs
  refine ⟨v_seq, hv_zero, ?_⟩
  obtain ⟨B_0, hB0_nn, hC0⟩ := normProd_ofReal_asymptotic_O1 hf 0
  filter_upwards [hwin, hT.ae_tendsto_profileMartingaleLimit_ofReal hf (x := 0) (by norm_num),
    hT.ae_pos_profileMartingaleLimit_zero hf h_erg] with ω ⟨hW1, hW2⟩ hM0_tend hM0_pos
  have ht_re0 : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (profileMartingaleLimit f c T ω 0).re) :=
    (Complex.continuous_re.tendsto _).comp hM0_tend
  set M_lim := (profileMartingaleLimit f c T ω 0).re
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max (baseStep c) 2)).and
      (hosc.and (((tendsto_order.mp hW1).1 (1 / 2) (by norm_num)).and
        (((tendsto_order.mp hW2).1 (1 / 2) (by norm_num)).and
          (((tendsto_order.mp ht_re0).1 (M_lim / 2) (half_lt_self hM0_pos)).and
            ((tendsto_order.mp ht_re0).2 (2 * M_lim) (by linarith)))))))
  let N_cut : ℕ := max N₀ 1
  have hN_cut_pos : 0 < N_cut := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  let err_fn : ℕ → ℝ := fun m ↦
    |invWeightSum f c T m ω - (Real.log (m : ℝ) - logWeightSum f ⌊Real.log (m : ℝ)⌋₊)|
  let C_pref : ℝ := (Finset.range N_cut).sup' ⟨0, Finset.mem_range.mpr hN_cut_pos⟩ err_fn
  have hC_pref_nn : 0 ≤ C_pref := le_trans (abs_nonneg _)
    (Finset.le_sup' err_fn (Finset.mem_range.mpr hN_cut_pos))
  let C_tail : ℝ := max 0 (max (Real.log 2 + Real.log (2 * M_lim))
    (B_0 - Real.log (M_lim / 4) + Real.log 2))
  refine ⟨max C_pref C_tail, le_max_of_le_left hC_pref_nn, fun n hn_bs ↦ ?_⟩
  have hv_nn : 0 ≤ v_seq n * |logWeightSum f ⌊Real.log (n : ℝ)⌋₊| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases hn_lt : n < N_cut
  · calc err_fn n ≤ C_pref := Finset.le_sup' err_fn (Finset.mem_range.mpr hn_lt)
      _ ≤ max C_pref C_tail := le_max_left _ _
      _ ≤ max C_pref C_tail + v_seq n * |logWeightSum f ⌊Real.log (n : ℝ)⌋₊| :=
          le_add_of_nonneg_right hv_nn
  · push Not at hn_lt
    have hn_N0 : N₀ ≤ n := (le_max_left _ _).trans hn_lt
    obtain ⟨hn_max, hosc_n, hW1_gt, hW2_gt, hM_gt, hM_lt⟩ := hN₀ n hn_N0
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn_max
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let F_win := (Finset.range (n + 1)).filter fun k : ℕ ↦
      (1 - ε_seq n) * Real.log (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε_seq n) * Real.log (n : ℝ)
    set S_fl := logWeightSum f ⌊Real.log (n : ℝ)⌋₊
    set E_osc := v_seq n * |S_fl|
    have hL0_pos : 0 < ((T n ω).profileLaplace f 0).re := by
      simpa using (T n ω).profileLaplace_real_pos f 0
    have hL0_eq : ((T n ω).profileLaplace f 0).re =
        (normProd f c T n ω 0).re * (profileMartingale f c T n ω 0).re := by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
        mul_div_cancel₀ _ (normProd_real_pos hf.pos c T n ω 0).ne']
    obtain ⟨r₀, hr₀_lb, hr₀_ub, hC0_eq⟩ := hC0 T ω hn_bs 0 le_rfl
    rw [Real.exp_zero, one_mul, Complex.ofReal_zero] at hC0_eq
    have hW1_le_L0 : (∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) ≤
        ((T n ω).profileLaplace f 0).re := by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp,
        RecursiveTree.profileLaplace_ofReal_re_eq_sum_levelCount]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans_eq ?_
      exact Finset.sum_congr rfl fun k _ ↦ by rw [zero_mul, zero_sub]
    have hW1_ge_L0 : (1 / 2) * ((T n ω).profileLaplace f 0).re ≤
        ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k) :=
      ((lt_div_iff₀ hL0_pos).mp hW1_gt).le
    have hW2_ge_n : (1 / 2) * (n : ℝ) ≤ ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) :=
      ((lt_div_iff₀ hn_pos).mp hW2_gt).le
    have hW2_le_2n : ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) ≤ 2 * (n : ℝ) := by
      have hall : ∑ k ∈ Finset.range (n + 1), ((T n ω).levelCount k : ℝ) = (n : ℝ) + 1 := by
        exact_mod_cast (T n ω).sum_levelCount
      have hsub : ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) ≤
          ∑ k ∈ Finset.range (n + 1), ((T n ω).levelCount k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ ↦ Nat.cast_nonneg ((T n ω).levelCount k))
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      exact hsub.trans (hall.trans_le hn1_le)
    have hW_lb : Real.exp (-S_fl - E_osc) * ((1 / 2) * (n : ℝ)) ≤
        ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k) := by
      calc Real.exp (-S_fl - E_osc) * ((1 / 2) * (n : ℝ))
          ≤ Real.exp (-S_fl - E_osc) * ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) :=
            mul_le_mul_of_nonneg_left hW2_ge_n (Real.exp_pos _).le
        _ = ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-S_fl - E_osc) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
            have habs := hosc_n k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
            linarith [(abs_le.mp habs).2]
    have hW_ub : ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k) ≤
        Real.exp (-S_fl + E_osc) * (2 * (n : ℝ)) := by
      calc ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)
          ≤ ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) * Real.exp (-S_fl + E_osc) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
            have habs := hosc_n k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
            linarith [(abs_le.mp habs).1]
        _ = Real.exp (-S_fl + E_osc) * ∑ k ∈ F_win, ((T n ω).levelCount k : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ Real.exp (-S_fl + E_osc) * (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hW2_le_2n (Real.exp_pos _).le
    have hL0_ub_h : ((T n ω).profileLaplace f 0).re ≤
        Real.exp (invWeightSum f c T n ω) * (2 * M_lim) := by
      rw [hL0_eq, hC0_eq]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hM_lt.le
        (by simpa using (profileMartingale_real_pos hf.pos c T n ω 0).le) (Real.exp_pos _).le
    have hL0_lb_h : Real.exp (invWeightSum f c T n ω - B_0) * (M_lim / 2) ≤
        ((T n ω).profileLaplace f 0).re := by
      rw [hL0_eq, hC0_eq]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hM_gt.le (by positivity)
        (Real.exp_pos _).le
    have hlog_lb : -(C_tail + E_osc) ≤
        invWeightSum f c T n ω - (Real.log (n : ℝ) - S_fl) := by
      have hchain := hW_lb.trans (hW1_le_L0.trans hL0_ub_h)
      have hlog := Real.log_le_log (by positivity) hchain
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul (by norm_num) hn_pos.ne', show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv,
        Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
      have hC_ge : Real.log 2 + Real.log (2 * M_lim) ≤ C_tail :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hlog_ub : invWeightSum f c T n ω - (Real.log (n : ℝ) - S_fl) ≤ C_tail + E_osc := by
      have hchain : Real.exp (invWeightSum f c T n ω - B_0) * (M_lim / 4) ≤
          Real.exp (-S_fl + E_osc) * (2 * (n : ℝ)) := by
        calc Real.exp (invWeightSum f c T n ω - B_0) * (M_lim / 4)
            = (1 / 2) * (Real.exp (invWeightSum f c T n ω - B_0) * (M_lim / 2)) := by ring
          _ ≤ (1 / 2) * ((T n ω).profileLaplace f 0).re :=
              mul_le_mul_of_nonneg_left hL0_lb_h (by norm_num)
          _ ≤ Real.exp (-S_fl + E_osc) * (2 * (n : ℝ)) := hW1_ge_L0.trans hW_ub
      have hlog := Real.log_le_log (by positivity) hchain
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul two_ne_zero hn_pos.ne'] at hlog
      have hC_ge : B_0 - Real.log (M_lim / 4) + Real.log 2 ≤ C_tail :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have habs : err_fn n ≤ C_tail + E_osc := abs_le.mpr ⟨hlog_lb, hlog_ub⟩
    exact habs.trans (add_le_add (le_max_right _ _) le_rfl)

end MainResults

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
