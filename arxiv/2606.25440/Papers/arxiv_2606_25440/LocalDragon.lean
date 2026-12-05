module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Oren Yakir, "Dragon curves
   in Littlewood roots", arXiv:2606.25440, https://arxiv.org/abs/2606.25440. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25440.Defs
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Local Convergence of Littlewood Extension Roots to Dragon Curves

This module formalizes Section 1, Theorem 1, and the uniform finite-degree Remark following
Theorem 1 of
Marcus Michelen and Oren Yakir, *"Dragon curves in Littlewood roots"* (`arXiv:2606.25440`):

- Hurwitz root-counting and multiplicity preservation for degree-$n$ Littlewood prefixes $P_n$
  converging locally uniformly on $\mathbb{D}$ to a Littlewood power series $P$
  (`hurwitz_prefix_order_eq`, `hurwitz_prefix_order_eq_ball`, `hurwitz_prefix_root_multiplicity`).
- Rouché existence, uniqueness, and uniform exponential proximity
  $|\alpha - \beta_{n,f}| \le (|\alpha| e^{1 - |\alpha|})^{n+1}$ for extension roots of
  $G_{P_n, f}(z) = P_n(z) + z^{n+1} f(z)$ near a $\kappa$-good root $\alpha \in K$
  (`exists_unique_extension_root_near`).
- Quantitative prefix root approximation $|\alpha_n - \alpha| \le C(K) \kappa^{-1} |\alpha|^{n+1}$
  (`exists_prefix_root_dist_le`).
- Uniform convergence $\sup_{f \in \mathcal{L}_\infty} |T_{n,\alpha_n}(\beta_{n,f}) +
  f(\alpha)/P'(\alpha)| \to 0$ under the magnifying affine chart $T_{n,\alpha_n}(z) =
  (z - \alpha_n)/\alpha_n^{n+1}$ (`tendsto_magnifyMap_extension_root_uniform`), local Hausdorff
  convergence $d_{\mathrm{H}}(T_{n,\alpha_n}(R(P_n) \cap \mathbb{D}(\alpha, r_0)),
  \mathcal{D}_\alpha) \to 0$ (`tendsto_hausdorffDist_magnifyMap_local_roots`), and the uniform
  finite-degree Hausdorff approximation around $\alpha_n \in K$ assuming only
  $|P_n'(\alpha_n)| \ge \kappa$ (`hausdorffDist_magnifyMap_local_roots_uniform_finite_degree`).

## Main declarations

* `Papers.arxiv_2606_25440.hurwitz_prefix_order_eq`
* `Papers.arxiv_2606_25440.hurwitz_prefix_order_eq_ball`
* `Papers.arxiv_2606_25440.hurwitz_prefix_root_multiplicity`
* `Papers.arxiv_2606_25440.exists_unique_extension_root_near`
* `Papers.arxiv_2606_25440.exists_prefix_root_dist_le`
* `Papers.arxiv_2606_25440.tendsto_magnifyMap_extension_root_uniform`
* `Papers.arxiv_2606_25440.tendsto_hausdorffDist_magnifyMap_local_roots`
* `Papers.arxiv_2606_25440.hausdorffDist_magnifyMap_local_roots_uniform_finite_degree`

## Source correspondence

- `main.tex` (`arXiv:2606.25440`):
  - Fact `\label{fact:almost_sure_convergence_of_roots}` (L361–L364): `hurwitz_prefix_order_eq`,
    `hurwitz_prefix_order_eq_ball`, `hurwitz_prefix_root_multiplicity`.
  - Lemma `\label{lemma:Rouche_for_littlewood_poly_and_remainder}` (L367–L396):
    `exists_unique_extension_root_near`.
  - Claim `\label{claim:distance_between_littlewood_roots}` (L399–L418):
    `exists_prefix_root_dist_le`.
  - Theorem `\label{thm:main_deter_result}` and Proof (L228–L240, L419–L460):
    `tendsto_magnifyMap_extension_root_uniform`,
    `tendsto_hausdorffDist_magnifyMap_local_roots`.
  - Remark following Theorem `\label{thm:main_deter_result}` (L243–L246):
    `hausdorffDist_magnifyMap_local_roots_uniform_finite_degree`.

## Formalization Notes

In `thm:main_deter_result` (`main.tex:228–230`), see `README.md#formalization-notes` and
`Papers/arxiv_2606_25440/Errata.lean` regarding $\alpha_n \in \mathbb{D}$ (with $\alpha_n \in K$
eventually when $\alpha \in \mathrm{interior}(K)$).
-/

public section

namespace Papers.arxiv_2606_25440

open Filter Function Metric Set Topology TopologicalSpace

/-! ### 1. Analytic Bounds, Compactness Exhaustion, and Quadratic Taylor Remainder -/

/-- Majorant $\sum_{k=0}^\infty (k + j)_j R^k$ for the $j$-th derivative on $\|z\| \le R < 1$. -/
private noncomputable def seriesDerivBound (j : ℕ) (R : ℝ) : ℝ :=
  ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k

private theorem seriesDerivBound_pos (j : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    0 < seriesDerivBound j R := by
  rw [seriesDerivBound, (summable_descFactorial_mul_pow j hR0 hR1).tsum_eq_zero_add]
  have h0 : 0 < (Nat.descFactorial (0 + j) j : ℝ) * R ^ 0 := by
    simp only [zero_add, pow_zero, mul_one]
    exact_mod_cast Nat.descFactorial_pos.mpr le_rfl
  have htail : 0 ≤ ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ (k + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  linarith

private theorem norm_iteratedDeriv_littlewoodSeriesEval_le (j : ℕ) (c : ℕ → Bool) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖iteratedDeriv j (littlewoodSeriesEval c) z‖ ≤ seriesDerivBound j R := by
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hzD : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact hzR.trans_lt hR1
  rw [iteratedDeriv_littlewoodSeriesEval j c z hzD, seriesDerivBound]
  have hterm : ∀ k : ℕ,
      ‖littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * z ^ k‖ ≤
        (Nat.descFactorial (k + j) j : ℝ) * R ^ k := fun k ↦ by
    rw [norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR _) (Nat.cast_nonneg _)
  have hsum : Summable fun k : ℕ ↦
      ‖littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * z ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      (summable_descFactorial_mul_pow j hR0 hR1)
  exact (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum hterm hsum (summable_descFactorial_mul_pow j hR0 hR1))

private theorem norm_iteratedDeriv_littlewoodPolyEval_le (j n : ℕ) (c : ℕ → Bool) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖iteratedDeriv j (littlewoodPolyEval n c) z‖ ≤ seriesDerivBound j R := by
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  rw [iteratedDeriv_littlewoodPolyEval j n c z]
  calc
    ‖∑ k ∈ Finset.range (n + 1),
        littlewoodSign (c k) * (Nat.descFactorial k j : ℂ) * z ^ (k - j)‖
      ≤ ∑ k ∈ Finset.range (n + 1), (Nat.descFactorial k j : ℝ) * R ^ (k - j) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR _)
          (Nat.cast_nonneg _)
    _ ≤ ∑ m ∈ Finset.range (n + 1), (Nat.descFactorial (m + j) j : ℝ) * R ^ m := by
        have hsplit : ∑ k ∈ Finset.range (n + 1), (Nat.descFactorial k j : ℝ) * R ^ (k - j) =
            ∑ m ∈ Finset.range (n + 1 - j), (Nat.descFactorial (m + j) j : ℝ) * R ^ m := by
          rcases lt_or_ge (n + 1) j with hlt | hge
          · rw [Nat.sub_eq_zero_of_le hlt.le, Finset.sum_range_zero]
            exact Finset.sum_eq_zero fun k hk ↦ by
              simp [Nat.descFactorial_of_lt ((Finset.mem_range.mp hk).trans hlt)]
          · have hadd : n + 1 = j + (n + 1 - j) := (Nat.add_sub_of_le hge).symm
            conv_lhs => rw [hadd, Finset.sum_range_add]
            have hfirst : ∑ x ∈ Finset.range j, (Nat.descFactorial x j : ℝ) * R ^ (x - j) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hx)]
            rw [hfirst, zero_add]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [add_comm j m, Nat.add_sub_cancel]
        rw [hsplit]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
          fun _ _ _ ↦ by positivity
    _ ≤ seriesDerivBound j R :=
        (summable_descFactorial_mul_pow j hR0 hR1).sum_le_tsum (Finset.range (n + 1))
          fun _ _ ↦ by positivity

private theorem norm_deriv_littlewoodSeriesEval_le (c : ℕ → Bool) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖deriv (littlewoodSeriesEval c) z‖ ≤ seriesDerivBound 1 R := by
  rw [← iteratedDeriv_one]
  exact norm_iteratedDeriv_littlewoodSeriesEval_le 1 c hR0 hR1 hz

private theorem analyticOnNhd_littlewoodExtensionEval (n : ℕ) (p f : ℕ → Bool) :
    AnalyticOnNhd ℂ (littlewoodExtensionEval n p f) (Metric.ball (0 : ℂ) 1) := by
  rw [littlewoodExtensionEval_def]
  exact ((analyticOnNhd_littlewoodPolyEval n p).mono (subset_univ _)).add
    ((analyticOnNhd_id.pow (n + 1)).mul (analyticOnNhd_littlewoodSeriesEval f))

private theorem norm_littlewoodExtensionEval_sub_series_le (n : ℕ) (c f : ℕ → Bool) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖littlewoodExtensionEval n c f z - littlewoodSeriesEval c z‖ ≤
      2 * ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ := by
  have heq : littlewoodExtensionEval n c f z - littlewoodSeriesEval c z =
      z ^ (n + 1) *
        (littlewoodSeriesEval f z - littlewoodSeriesEval (fun k ↦ c (k + (n + 1))) z) := by
    rw [littlewoodSeriesEval_eq_littlewoodExtensionEval n c hz, littlewoodExtensionEval_apply,
      littlewoodExtensionEval_apply]
    ring
  rw [heq, norm_mul, norm_pow]
  have hsum : ‖littlewoodSeriesEval f z - littlewoodSeriesEval (fun k ↦ c (k + (n + 1))) z‖ ≤
      2 * (1 - ‖z‖)⁻¹ := by
    linarith [norm_sub_le (littlewoodSeriesEval f z)
      (littlewoodSeriesEval (fun k ↦ c (k + (n + 1))) z),
      norm_littlewoodSeriesEval_le (c := f) hz,
      norm_littlewoodSeriesEval_le (c := fun k ↦ c (k + (n + 1))) hz]
  exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg (norm_nonneg z) _)).trans_eq (by ring)

private theorem norm_littlewoodExtensionEval_sub_poly_le (n : ℕ) (p f : ℕ → Bool) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖littlewoodExtensionEval n p f z - littlewoodPolyEval n p z‖ ≤
      ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ := by
  have heq : littlewoodExtensionEval n p f z - littlewoodPolyEval n p z =
      z ^ (n + 1) * littlewoodSeriesEval f z := by
    rw [littlewoodExtensionEval_apply]; ring
  rw [heq, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_littlewoodSeriesEval_le hz) (pow_nonneg (norm_nonneg z) _)

private theorem norm_deriv_littlewoodSeriesEval_sub_poly_le (n : ℕ) (c : ℕ → Bool) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖deriv (littlewoodSeriesEval c) z - deriv (littlewoodPolyEval n c) z‖ ≤
      (n + 1 : ℝ) * R ^ n * (1 - R)⁻¹ + R ^ (n + 1) * seriesDerivBound 1 R := by
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
  have hzD : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz1
  let c' : ℕ → Bool := fun k ↦ c (k + (n + 1))
  have hfg : (fun w ↦ littlewoodSeriesEval c w - littlewoodPolyEval n c w) =ᶠ[𝓝 z]
      (fun w ↦ w ^ (n + 1) * littlewoodSeriesEval c' w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzD] with w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    rw [littlewoodSeriesEval_eq_littlewoodExtensionEval n c hw1, littlewoodExtensionEval_apply]
    ring
  have hd_series : DifferentiableAt ℂ (littlewoodSeriesEval c) z :=
    (analyticOnNhd_littlewoodSeriesEval c z hzD).differentiableAt
  have hd_poly : DifferentiableAt ℂ (littlewoodPolyEval n c) z :=
    (analyticOnNhd_littlewoodPolyEval n c z (mem_univ z)).differentiableAt
  have hd_tail : DifferentiableAt ℂ (littlewoodSeriesEval c') z :=
    (analyticOnNhd_littlewoodSeriesEval c' z hzD).differentiableAt
  have hsub_deriv : deriv (littlewoodSeriesEval c) z - deriv (littlewoodPolyEval n c) z =
      deriv (fun w ↦ littlewoodSeriesEval c w - littlewoodPolyEval n c w) z :=
    (hd_series.hasDerivAt.sub hd_poly.hasDerivAt).deriv.symm
  have hprod : HasDerivAt (fun w : ℂ ↦ w ^ (n + 1) * littlewoodSeriesEval c' w)
      (((n + 1 : ℕ) : ℂ) * z ^ n * littlewoodSeriesEval c' z +
        z ^ (n + 1) * deriv (littlewoodSeriesEval c') z) z := by
    convert (hasDerivAt_pow (n + 1) z).mul hd_tail.hasDerivAt using 2
    simp
  rw [hsub_deriv, hfg.deriv_eq, hprod.deriv]
  have h1 : ‖((n + 1 : ℕ) : ℂ) * z ^ n * littlewoodSeriesEval c' z‖ ≤
      (n + 1 : ℝ) * R ^ n * (1 - R)⁻¹ := by
    rw [norm_mul, norm_mul, norm_natCast, norm_pow, Nat.cast_add, Nat.cast_one]
    have hpow : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hzR n
    have hval : ‖littlewoodSeriesEval c' z‖ ≤ (1 - R)⁻¹ :=
      (norm_littlewoodSeriesEval_le hz1).trans (inv_anti₀ (by linarith) (by linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hval
      (norm_nonneg _) (by positivity)
  have h2 : ‖z ^ (n + 1) * deriv (littlewoodSeriesEval c') z‖ ≤
      R ^ (n + 1) * seriesDerivBound 1 R := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzR _)
      (norm_deriv_littlewoodSeriesEval_le c' hR0 hR1 hz) (norm_nonneg _)
      (pow_nonneg hR0 _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem exists_radius_of_isCompact_subset_unitBall {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ R : ℝ, 1 / 2 ≤ R ∧ R < 1 ∧ K ⊆ Metric.closedBall (0 : ℂ) R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, le_rfl, by norm_num, empty_subset _⟩
  · obtain ⟨z₀, hz₀K, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hz₀1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball] using hKD hz₀K
    refine ⟨max (1 / 2) ‖z₀‖, le_max_left _ _, max_lt (by norm_num) hz₀1, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (hmax hz).trans (le_max_right _ _)

private theorem littlewoodSeriesEval_not (f : ℕ → Bool) {z : ℂ} :
    littlewoodSeriesEval (fun k ↦ !(f k)) z = -littlewoodSeriesEval f z := by
  simp_rw [littlewoodSeriesEval_apply, littlewoodSign_not, neg_mul]
  exact tsum_neg

private theorem littlewoodSeriesEval_zero_ne_zero (c : ℕ → Bool) :
    littlewoodSeriesEval c 0 ≠ 0 := by
  rw [littlewoodSeriesEval_zero]; intro h; simpa [h] using norm_littlewoodSign (c 0)

private theorem littlewoodPolyEval_zero_ne_zero (n : ℕ) (c : ℕ → Bool) :
    littlewoodPolyEval n c 0 ≠ 0 := by
  rw [littlewoodPolyEval_zero]; intro h; simpa [h] using norm_littlewoodSign (c 0)

private theorem norm_taylor_two_le {g : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s) {M : ℝ}
    (hM : 0 ≤ M) (hg1 : ∀ u ∈ s, DifferentiableAt ℂ g u)
    (hg2 : ∀ u ∈ s, DifferentiableAt ℂ (deriv g) u)
    (hbound : ∀ u ∈ s, ‖deriv (deriv g) u‖ ≤ M) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖g y - g x - (y - x) * deriv g x‖ ≤ M * ‖y - x‖ ^ 2 := by
  let S : Set ℂ := s ∩ Metric.closedBall x ‖y - x‖
  have hconvS : Convex ℝ S := hs.inter (convex_closedBall x ‖y - x‖)
  let φ : ℂ → ℂ := fun u ↦ g u - g x - (u - x) * deriv g x
  have hφd : ∀ u ∈ S, HasDerivAt φ (deriv g u - deriv g x) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ (w - x) * deriv g x) (deriv g x) u := by
      simpa using ((hasDerivAt_id u).sub_const x).mul_const (deriv g x)
    exact ((hg1 u hu.1).hasDerivAt.sub_const (g x)).sub hlin
  have hφb : ∀ u ∈ S, ‖deriv φ u‖ ≤ M * ‖y - x‖ := fun u hu ↦ by
    rw [(hφd u hu).deriv]
    exact (hs.norm_image_sub_le_of_norm_deriv_le hg2 hbound hx hu.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.2) hM)
  have hmv := hconvS.norm_image_sub_le_of_norm_deriv_le (fun u hu ↦ (hφd u hu).differentiableAt)
    hφb ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
    ⟨hy, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  simpa [φ, sq, mul_assoc] using hmv

private theorem norm_taylor_two_analyticOnNhd_le {g : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s)
    (hg : AnalyticOnNhd ℂ g s) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ s, ‖iteratedDeriv 2 g u‖ ≤ M) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖g y - g x - (y - x) * deriv g x‖ ≤ M * ‖y - x‖ ^ 2 := by
  refine norm_taylor_two_le hs hM (fun u hu ↦ (hg u hu).differentiableAt)
    (fun u hu ↦ (hg u hu).deriv.differentiableAt) (fun u hu ↦ ?_) hx hy
  rw [show deriv (deriv g) u = iteratedDeriv 2 g u by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hbound u hu

private theorem exists_mul_sub_eq_and_norm_sub_deriv_le {g : ℂ → ℂ} {s : Set ℂ}
    (hs : Convex ℝ s) (hg : AnalyticOnNhd ℂ g s) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ s, ‖iteratedDeriv 2 g u‖ ≤ M) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s)
    (hgx : g x = 0) :
    ∃ D : ℂ, (y - x) * D = g y ∧ ‖D - deriv g x‖ ≤ M * ‖y - x‖ := by
  by_cases hxy : y = x
  · subst hxy
    exact ⟨deriv g y, by simp [hgx], by simp⟩
  · have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy
    refine ⟨g y / (y - x), mul_div_cancel₀ _ hsub_ne, ?_⟩
    rw [show g y / (y - x) - deriv g x = (g y - g x - (y - x) * deriv g x) / (y - x) by
      rw [hgx, sub_zero]; field_simp [hsub_ne], norm_div, div_le_iff₀ (norm_pos_iff.mpr hsub_ne)]
    exact (norm_taylor_two_analyticOnNhd_le hs hg hM hbound hx hy).trans_eq (by ring)

private theorem norm_pow_sub_one_le_mul_exp (z : ℂ) (m : ℕ) :
    ‖z ^ m - 1‖ ≤ (m : ℝ) * ‖z - 1‖ * Real.exp ((m : ℝ) * ‖z - 1‖) := by
  rw [← geom_sum_mul z m, norm_mul]
  calc
    ‖∑ i ∈ Finset.range m, z ^ i‖ * ‖z - 1‖
      ≤ (∑ i ∈ Finset.range m, ‖z‖ ^ i) * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_right
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by simp [norm_pow]))
          (norm_nonneg _)
    _ ≤ (∑ _i ∈ Finset.range m, Real.exp ((m : ℝ) * ‖z - 1‖)) * ‖z - 1‖ := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg _)
        have him : i ≤ m := (Finset.mem_range.mp hi).le
        have h1 : ‖z‖ ≤ Real.exp ‖z - 1‖ :=
          (by simpa using (norm_add_le (z - 1) 1).trans_eq' (by ring_nf) : ‖z‖ ≤ ‖z - 1‖ + 1).trans
            (Real.add_one_le_exp ‖z - 1‖)
        calc
          ‖z‖ ^ i ≤ (Real.exp ‖z - 1‖) ^ i := pow_le_pow_left₀ (norm_nonneg z) h1 i
          _ = Real.exp ((i : ℝ) * ‖z - 1‖) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((m : ℝ) * ‖z - 1‖) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr him) (norm_nonneg _))
    _ = (m : ℝ) * ‖z - 1‖ * Real.exp ((m : ℝ) * ‖z - 1‖) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem tendsto_succ_mul_pow_succ_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * q ^ (n + 1)) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa [add_mul, one_mul] using (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  simpa [mul_comm, mul_left_comm, mul_assoc, pow_succ] using h3.mul_const q

private theorem tendsto_seriesDeriv_sub_poly_bound {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * R ^ n * (1 - R)⁻¹ + R ^ (n + 1) * seriesDerivBound 1 R)
      atTop (𝓝 0) := by
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1
  have h3 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * R ^ n) atTop (𝓝 0) := by
    simpa [add_mul, one_mul] using (tendsto_self_mul_const_pow_of_lt_one hR0 hR1).add h2
  simpa using (h3.mul_const (1 - R)⁻¹).add
    ((h2.comp (tendsto_add_atTop_nat 1)).mul_const (seriesDerivBound 1 R))

/-! ### 2. Hurwitz Root-Counting for Littlewood Prefixes (Fact 4) -/

private theorem tendstoUniformlyOn_littlewoodPolyEval_of_isCompact (c : ℕ → Bool) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n ↦ littlewoodPolyEval n c) (littlewoodSeriesEval c) atTop K := by
  obtain ⟨R, hRhalf, hR1, hKR⟩ := exists_radius_of_isCompact_subset_unitBall hK hKD
  have hR0 : 0 ≤ R := by linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ R ^ (n + 1) * (1 - R)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ R ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.mul_const (1 - R)⁻¹
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn z hzK
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hKR hzK
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
  rw [dist_eq_norm]
  calc
    ‖littlewoodSeriesEval c z - littlewoodPolyEval n c z‖
      ≤ ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ := norm_littlewoodSeriesEval_sub_poly_le n c hz1
    _ ≤ R ^ (n + 1) * (1 - R)⁻¹ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzR _)
        (inv_anti₀ (by linarith) (by linarith)) (by positivity) (by positivity)
    _ < ε := hn

private theorem finsum_analyticOrderNatAt_eq_of_unique_zero {g : ℂ → ℂ} {z₀ β : ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r)) (hβ : β ∈ Metric.ball z₀ r) (hβ0 : g β = 0)
    (hsph : ∀ z ∈ Metric.sphere z₀ r, g z ≠ 0)
    (huniq : ∀ z ∈ Metric.ball z₀ r, z ≠ β → g z ≠ 0) :
    (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt g z) = analyticOrderNatAt g β := by
  have hr : 0 < r := pos_of_mem_ball hβ
  obtain ⟨w, hw, hwne⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr.le hsph
  obtain ⟨S, hS, hsum⟩ := hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hw hwne
  have hS_eq : S = {β} := by
    ext z
    rw [hS, Finset.mem_singleton]
    exact ⟨fun ⟨hzb, hgz⟩ ↦ by_contra fun hne ↦ huniq z hzb hne hgz,
      fun h ↦ h ▸ ⟨hβ, hβ0⟩⟩
  rw [hsum, hS_eq, Finset.sum_singleton]

private theorem unique_zero_of_finsum_analyticOrderNatAt_eq_one {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hsph : ∀ z ∈ Metric.sphere z₀ r, g z ≠ 0)
    (hcount : (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt g z) = 1)
    {β₁ β₂ : ℂ} (hβ₁ : β₁ ∈ Metric.ball z₀ r) (hβ₂ : β₂ ∈ Metric.ball z₀ r)
    (hg₁ : g β₁ = 0) (hg₂ : g β₂ = 0) :
    β₁ = β₂ := by
  by_contra hne
  obtain ⟨w, hw, hwne⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr.le hsph
  obtain ⟨S, hS, hsum⟩ := hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hw hwne
  have hpos : ∀ z ∈ S, 1 ≤ analyticOrderNatAt g z := fun z hzS ↦ by
    obtain ⟨hzb, hgz⟩ := (hS z).mp hzS
    have htop : analyticOrderAt g z ≠ ⊤ :=
      hg.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ r).isPreconnected hw
        (ball_subset_closedBall hzb) (by simp [(hg w hw).analyticOrderAt_eq_zero.2 hwne])
    have hne0 : analyticOrderAt g z ≠ 0 := by
      rwa [ne_eq, (hg z (ball_subset_closedBall hzb)).analyticOrderAt_eq_zero, not_not]
    by_contra hlt
    exact (ENat.toNat_eq_zero.mp (by omega : analyticOrderNatAt g z = 0)).elim hne0 htop
  have hsub : ({β₁, β₂} : Finset ℂ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨(hS β₁).mpr ⟨hβ₁, hg₁⟩,
      Finset.singleton_subset_iff.mpr ((hS β₂).mpr ⟨hβ₂, hg₂⟩)⟩
  have hge2 := (Finset.sum_pair hne (f := analyticOrderNatAt g)).symm.trans_le
    (Finset.sum_le_sum_of_subset hsub)
  have := hpos β₁ ((hS β₁).mpr ⟨hβ₁, hg₁⟩)
  have := hpos β₂ ((hS β₂).mpr ⟨hβ₂, hg₂⟩)
  omega

private theorem finsum_analyticOrderNatAt_eq_sum_ball {g : ℂ → ℂ} {K : Set ℂ} {S : Finset ℂ}
    {ρ : ℝ} (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1)) (hg0 : g 0 ≠ 0) (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) (hsub : ∀ z ∈ S, Metric.ball z ρ ⊆ K)
    (hdisj : (S : Set ℂ).PairwiseDisjoint fun z ↦ Metric.ball z ρ)
    (hout : ∀ w ∈ K \ ⋃ z ∈ S, Metric.ball z ρ, g w ≠ 0) :
    (∑ᶠ w ∈ K, analyticOrderNatAt g w) =
      ∑ z ∈ S, ∑ᶠ w ∈ Metric.ball z ρ, analyticOrderNatAt g w := by
  have hfin0 : {w ∈ K | g w = 0}.Finite :=
    hg.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self zero_lt_one) hg0 hK hKD
  have hfin : (K ∩ Function.support (analyticOrderNatAt g)).Finite :=
    hfin0.subset fun w hw ↦ ⟨hw.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero hw.2⟩
  let U : Set ℂ := ⋃ z ∈ S, Metric.ball z ρ
  have hsplit := finsum_mem_add_sdiff' (iUnion₂_subset hsub : U ⊆ K) hfin
  rw [TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hout, add_zero] at hsplit
  rw [← hsplit]
  have hbiUnion : ∀ T : Finset ℂ, T ⊆ S →
      (∑ᶠ w ∈ ⋃ z ∈ T, Metric.ball z ρ, analyticOrderNatAt g w) =
        ∑ z ∈ T, ∑ᶠ w ∈ Metric.ball z ρ, analyticOrderNatAt g w := by
    intro T
    induction T using Finset.cons_induction with
    | empty => intro _; simp
    | cons a T' ha ih =>
      intro hTS
      have haS : a ∈ S := hTS (Finset.mem_cons_self a T')
      have hT'S : T' ⊆ S := fun z hz ↦ hTS (Finset.mem_cons.mpr (Or.inr hz))
      have hunion : (⋃ z ∈ Finset.cons a T' ha, Metric.ball z ρ) =
          Metric.ball a ρ ∪ ⋃ z ∈ T', Metric.ball z ρ := by
        simp [iUnion_or, iUnion_union_distrib]
      have hd : Disjoint (Metric.ball a ρ) (⋃ z ∈ T', Metric.ball z ρ) :=
        disjoint_iUnion₂_right.mpr fun z hz ↦ hdisj haS (hT'S hz) fun h ↦ ha (h ▸ hz)
      have hfa : (Metric.ball a ρ ∩ Function.support (analyticOrderNatAt g)).Finite :=
        hfin.subset (inter_subset_inter_left _ (hsub a haS))
      have hfT' : ((⋃ z ∈ T', Metric.ball z ρ) ∩ Function.support (analyticOrderNatAt g)).Finite :=
        hfin.subset (inter_subset_inter_left _ (iUnion₂_subset fun z hz ↦ hsub z (hT'S hz)))
      rw [hunion, finsum_mem_union' hd hfa hfT', ih hT'S, Finset.sum_cons]
  exact hbiUnion S Finset.Subset.rfl

/-- Hurwitz's root-counting theorem for Littlewood prefixes on balls: on any closed disk
$\overline{\mathbb{D}(z_0, r)} \subset \mathbb{D}$ on whose bounding circle $P$ does not vanish,
$P_n$ and $P$ have the same number of roots (counted with multiplicity) in $\mathbb{D}(z_0, r)$ for
all sufficiently large $n$. -/
theorem hurwitz_prefix_order_eq_ball (c : ℕ → Bool) {z₀ : ℂ} {r : ℝ}
    (hr : Metric.closedBall z₀ r ⊆ Metric.ball (0 : ℂ) 1)
    (hne : ∀ z ∈ Metric.sphere z₀ r, littlewoodSeriesEval c z ≠ 0) :
    ∀ᶠ n in atTop,
      (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt (littlewoodPolyEval n c) z) =
        ∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt (littlewoodSeriesEval c) z :=
  TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    ((analyticOnNhd_littlewoodSeriesEval c).mono hr)
    (Eventually.of_forall fun n ↦ (analyticOnNhd_littlewoodPolyEval n c).mono (subset_univ _))
    (tendstoUniformlyOn_littlewoodPolyEval_of_isCompact c (isCompact_sphere z₀ r)
      (sphere_subset_closedBall.trans hr))
    hne

/-- Hurwitz's root-counting theorem for Littlewood prefixes: for any compact $K \subset
\mathbb{D}$ on whose
boundary $\partial K$ the Littlewood series $P$ does not vanish, $P_n$ and $P$ have the same number
of roots (counted with multiplicity) in $K$ for all sufficiently large $n$. -/
theorem hurwitz_prefix_order_eq (c : ℕ → Bool) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1)
    (hne : ∀ z ∈ frontier K, littlewoodSeriesEval c z ≠ 0) :
    ∀ᶠ n in atTop,
      (∑ᶠ z ∈ K, analyticOrderNatAt (littlewoodPolyEval n c) z) =
        ∑ᶠ z ∈ K, analyticOrderNatAt (littlewoodSeriesEval c) z := by
  classical
  have hP : AnalyticOnNhd ℂ (littlewoodSeriesEval c) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_littlewoodSeriesEval c
  have hfinZ : {z ∈ K | littlewoodSeriesEval c z = 0}.Finite :=
    hP.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self zero_lt_one) (littlewoodSeriesEval_zero_ne_zero c) hK hKD
  let S : Finset ℂ := hfinZ.toFinset
  have hS_int : ∀ z ∈ S, z ∈ interior K := fun z hz ↦ by
    obtain ⟨hzK, hz0⟩ := hfinZ.mem_toFinset.mp hz
    exact by_contra fun hz_nint ↦ hne z ⟨subset_closure hzK, hz_nint⟩ hz0
  have hev_int : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ S, Metric.closedBall z r ⊆ interior K := by
    rw [Finset.eventually_all]
    intro z hz
    obtain ⟨δ, hδ, hcb⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds (hS_int z hz))
    filter_upwards [Ioc_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
    exact (closedBall_subset_closedBall hrδ).trans hcb
  have hev_sep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → 2 * r < dist z₁ z₂ := by
    simp_rw [Finset.eventually_all]
    intro z₁ _ z₂ _
    by_cases h12 : z₁ = z₂
    · exact Eventually.of_forall fun _ hne' ↦ absurd h12 hne'
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr h12))] with r ⟨_, hr⟩
      intro _; linarith
  have hev_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ρ, hρ_pos, hρ_int, hρ_sep⟩ := (hev_pos.and (hev_int.and hev_sep)).exists
  have hρ_K : ∀ z ∈ S, Metric.ball z ρ ⊆ K := fun z hz ↦
    ball_subset_closedBall.trans ((hρ_int z hz).trans interior_subset)
  have hρ_cbD : ∀ z ∈ S, Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦
    (hρ_int z hz).trans (interior_subset.trans hKD)
  have hρ_disj : (S : Set ℂ).PairwiseDisjoint fun z ↦ Metric.ball z ρ := fun z₁ hz₁ z₂ hz₂ h12 ↦
    Metric.ball_disjoint_ball (by linarith [hρ_sep z₁ hz₁ z₂ hz₂ h12])
  have hρ_sph : ∀ z ∈ S, ∀ w ∈ Metric.sphere z ρ, littlewoodSeriesEval c w ≠ 0 :=
    fun z hz w hw h0 ↦ by
      have hwK : w ∈ K := interior_subset (hρ_int z hz (sphere_subset_closedBall hw))
      have hlt := hρ_sep z hz w (hfinZ.mem_toFinset.mpr ⟨hwK, h0⟩)
        (ne_of_mem_sphere hw hρ_pos.ne').symm
      rw [dist_comm, Metric.mem_sphere.mp hw] at hlt; linarith
  let U : Set ℂ := ⋃ z ∈ S, Metric.ball z ρ
  have hP_out : ∀ w ∈ K \ U, littlewoodSeriesEval c w ≠ 0 := fun w ⟨hwK, hwU⟩ h0 ↦
    hwU (mem_iUnion₂.mpr ⟨w, hfinZ.mem_toFinset.mpr ⟨hwK, h0⟩, mem_ball_self hρ_pos⟩)
  have hPn_out : ∀ᶠ n in atTop, ∀ w ∈ K \ U, littlewoodPolyEval n c w ≠ 0 := by
    rcases (K \ U).eq_empty_or_nonempty with h_emp | h_ne
    · exact Eventually.of_forall fun _ w hw ↦ by simp [h_emp] at hw
    · have hL : IsCompact (K \ U) := hK.diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      obtain ⟨w₀, hw₀L, hmin⟩ :=
        hL.exists_isMinOn h_ne ((hP.mono hKD).continuousOn.mono sdiff_subset).norm
      have hδ : 0 < ‖littlewoodSeriesEval c w₀‖ := norm_pos_iff.mpr (hP_out w₀ hw₀L)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_littlewoodPolyEval_of_isCompact c hK hKD) _ hδ] with n hn w hwL h0
      have hlt := hn w hwL.1
      rw [h0, dist_zero_right] at hlt
      exact lt_irrefl _ ((hmin hwL).trans_lt hlt)
  have hev_balls : ∀ᶠ n in atTop, ∀ z ∈ S,
      (∑ᶠ w ∈ Metric.ball z ρ, analyticOrderNatAt (littlewoodPolyEval n c) w) =
        ∑ᶠ w ∈ Metric.ball z ρ, analyticOrderNatAt (littlewoodSeriesEval c) w := by
    rw [Finset.eventually_all]
    exact fun z hz ↦ hurwitz_prefix_order_eq_ball c (hρ_cbD z hz) (hρ_sph z hz)
  filter_upwards [hev_balls, hPn_out] with n hballs hout_n
  rw [finsum_analyticOrderNatAt_eq_sum_ball
    ((analyticOnNhd_littlewoodPolyEval n c).mono (subset_univ _))
    (littlewoodPolyEval_zero_ne_zero n c) hK hKD hρ_K hρ_disj hout_n,
    finsum_analyticOrderNatAt_eq_sum_ball hP (littlewoodSeriesEval_zero_ne_zero c) hK hKD hρ_K
      hρ_disj hP_out]
  exact Finset.sum_congr rfl hballs

/-- Hurwitz local multiplicity preservation for Littlewood prefixes: if $\beta \in \mathbb{D}$ is a
root of $P$, then for all sufficiently small $\varepsilon > 0$ and all sufficiently large $n$, the
number of roots of $P_n$ in $\mathbb{D}(\beta, \varepsilon)$ (counted with multiplicity) equals the
multiplicity of $\beta$ as a root of $P$. -/
theorem hurwitz_prefix_root_multiplicity (c : ℕ → Bool) {β : ℂ}
    (hβD : β ∈ Metric.ball (0 : ℂ) 1) (hβ0 : littlewoodSeriesEval c β = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      (∑ᶠ z ∈ Metric.ball β ε, analyticOrderNatAt (littlewoodPolyEval n c) z) =
        analyticOrderNatAt (littlewoodSeriesEval c) β := by
  have hA : AnalyticOnNhd ℂ (littlewoodSeriesEval c) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_littlewoodSeriesEval c
  have h0D : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp [Metric.mem_ball]
  have hnc : ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, littlewoodSeriesEval c z = 0 := fun h ↦
    littlewoodSeriesEval_zero_ne_zero c (h 0 h0D)
  have hpunct : ∀ᶠ z in 𝓝[≠] β, littlewoodSeriesEval c z ≠ 0 :=
    not_frequently.mp fun h ↦ hnc fun z hz ↦
      hA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_ball (0 : ℂ) 1).isPreconnected hβD h hz
  obtain ⟨δ, hδ, hzf⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((Metric.isOpen_ball.eventually_mem hβD).and (eventually_nhdsWithin_iff.mp hpunct))
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε ⟨hε0, hεδ⟩
  have hsub : Metric.closedBall β ε ⊆ Metric.closedBall β δ := closedBall_subset_closedBall hεδ
  have hcbD : Metric.closedBall β ε ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ (hzf (hsub hz)).1
  have hsph : ∀ z ∈ Metric.sphere β ε, littlewoodSeriesEval c z ≠ 0 := fun z hz ↦
    (hzf (hsub (sphere_subset_closedBall hz))).2 (ne_of_mem_sphere hz hε0.ne')
  have huniq : ∀ z ∈ Metric.ball β ε, z ≠ β → littlewoodSeriesEval c z ≠ 0 := fun z hz hne ↦
    (hzf (hsub (ball_subset_closedBall hz))).2 hne
  filter_upwards [hurwitz_prefix_order_eq_ball c hcbD hsph] with n hn
  rw [hn, finsum_analyticOrderNatAt_eq_of_unique_zero (hA.mono hcbD) (mem_ball_self hε0) hβ0 hsph
    huniq]

/-! ### 3. Rouché Proximity and Uniqueness for Extension Roots (Lemma 5 & Claim 6) -/

private noncomputable def midRadius (R : ℝ) : ℝ := (1 + R) / 2

private noncomputable def localRoucheRadius (R κ : ℝ) : ℝ :=
  min ((1 - R) / 4) (κ / (4 * seriesDerivBound 2 (midRadius R)))

private theorem midRadius_nonneg {R : ℝ} (hR : 1 / 2 ≤ R) : 0 ≤ midRadius R := by
  rw [midRadius]; linarith

private theorem midRadius_lt_one {R : ℝ} (hR1 : R < 1) : midRadius R < 1 := by
  rw [midRadius]; linarith

private theorem localRoucheRadius_pos {R κ : ℝ} (hRhalf : 1 / 2 ≤ R) (hR1 : R < 1) (hκ : 0 < κ) :
    0 < localRoucheRadius R κ := by
  have hM₂ : 0 < seriesDerivBound 2 (midRadius R) :=
    seriesDerivBound_pos 2 (midRadius_nonneg hRhalf) (midRadius_lt_one hR1)
  exact lt_min (by linarith) (div_pos hκ (by positivity))

private theorem localRoucheRadius_le_quarter (R κ : ℝ) :
    localRoucheRadius R κ ≤ (1 - R) / 4 :=
  min_le_left _ _

private theorem localRoucheRadius_le_deriv (R κ : ℝ) :
    localRoucheRadius R κ ≤ κ / (4 * seriesDerivBound 2 (midRadius R)) :=
  min_le_right _ _

private theorem closedBall_localRoucheRadius_subset {R κ : ℝ} (hR1 : R < 1) {ξ : ℂ}
    (hξR : ‖ξ‖ ≤ R) :
    Metric.closedBall ξ (localRoucheRadius R κ) ⊆ Metric.closedBall (0 : ℂ) (midRadius R) := by
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  have hr₀_le := localRoucheRadius_le_quarter R κ
  have hdist : ‖z - ξ‖ ≤ localRoucheRadius R κ := by simpa [dist_eq_norm] using hz
  have hnorm : ‖z‖ ≤ ‖ξ‖ + ‖z - ξ‖ := by
    simpa using (norm_add_le ξ (z - ξ)).trans_eq' (by ring_nf)
  rw [midRadius]
  linarith

private theorem mul_exp_one_sub_le {a R : ℝ} (ha0 : 0 ≤ a) (haR : a ≤ R) (hR1 : R < 1) :
    a * Real.exp (1 - a) ≤ R * Real.exp (1 - R) := by
  have hexp : Real.exp (1 - a) = Real.exp (1 - R) * Real.exp (R - a) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - (R - a)) * Real.exp (R - a) ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(R - a)))
      (Real.exp_pos (R - a)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, show -(R - a) + 1 = 1 - (R - a) by ring]
      at hle
  have ha_le : a ≤ R * (1 - (R - a)) := by nlinarith
  have hle : a * Real.exp (R - a) ≤ R := by
    nlinarith [ha0.trans haR, Real.exp_pos (R - a),
      mul_le_mul_of_nonneg_right ha_le (Real.exp_pos (R - a)).le]
  rw [hexp]
  nlinarith [Real.exp_pos (1 - R)]

private theorem mul_exp_one_sub_lt_one {R : ℝ} (hR1 : R < 1) :
    R * Real.exp (1 - R) < 1 := by
  have hlt : R < Real.exp (R - 1) := by linarith [Real.add_one_lt_exp (by linarith : R - 1 ≠ 0)]
  calc
    R * Real.exp (1 - R) < Real.exp (R - 1) * Real.exp (1 - R) :=
      mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private theorem rouche_extension_master {R κ : ℝ} (hRhalf : 1 / 2 ≤ R) (hR1 : R < 1)
    (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {F G : ℂ → ℂ} {ξ : ℂ},
      1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ R →
      AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) (midRadius R)) →
      (∀ w ∈ Metric.closedBall (0 : ℂ) (midRadius R),
        ‖iteratedDeriv 2 F w‖ ≤ seriesDerivBound 2 (midRadius R)) →
      F ξ = 0 → κ ≤ ‖deriv F ξ‖ →
      AnalyticOnNhd ℂ G (Metric.closedBall ξ (localRoucheRadius R κ)) →
      (∀ z ∈ Metric.closedBall ξ (localRoucheRadius R κ),
        ‖G z - F z‖ ≤ 2 * ‖z‖ ^ (n + 1) * (1 - midRadius R)⁻¹) →
      (∃ β ∈ Metric.ball ξ (localRoucheRadius R κ),
        G β = 0 ∧ ‖ξ - β‖ ≤ (‖ξ‖ * Real.exp (1 - ‖ξ‖)) ^ (n + 1)) ∧
      (∀ β₁ ∈ Metric.ball ξ (localRoucheRadius R κ),
        ∀ β₂ ∈ Metric.ball ξ (localRoucheRadius R κ), G β₁ = 0 → G β₂ = 0 → β₁ = β₂) := by
  have hR'0 : 0 ≤ midRadius R := midRadius_nonneg hRhalf
  have hR'1 : midRadius R < 1 := midRadius_lt_one hR1
  have hM₂ : 0 < seriesDerivBound 2 (midRadius R) := seriesDerivBound_pos 2 hR'0 hR'1
  have hr₀_pos : 0 < localRoucheRadius R κ := localRoucheRadius_pos hRhalf hR1 hκ
  let q := R * Real.exp (1 - R)
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hq1 : q < 1 := mul_exp_one_sub_lt_one hR1
  let s := Real.exp (-(1 - R) / 2)
  have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend_r0 :
      Tendsto (fun n : ℕ ↦ 2 * (midRadius R) ^ (n + 1) * (1 - midRadius R)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (midRadius R) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR'0 hR'1).comp (tendsto_add_atTop_nat 1)
    simpa [mul_assoc] using (hpow.const_mul 2).mul_const (1 - midRadius R)⁻¹
  have htend_q : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
  have htend_s : Tendsto (fun n : ℕ ↦ 2 * (1 - midRadius R)⁻¹ * s ^ (n + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ s ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.const_mul (2 * (1 - midRadius R)⁻¹)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    ((tendsto_order.mp htend_r0).2 _ (mul_pos (half_pos hκ) hr₀_pos)).and
      (((tendsto_order.mp htend_q).2 (localRoucheRadius R κ) hr₀_pos).and
        ((tendsto_order.mp htend_s).2 _ (half_pos hκ)))
  refine ⟨N₀, fun n hn F G ξ hξ_half hξ_R hFA hF2 hF0 hFderiv hGA hGF ↦ ?_⟩
  obtain ⟨hr0_lt, hq_lt, hs_lt⟩ := hN₀ n hn
  have hcb_sub := closedBall_localRoucheRadius_subset (κ := κ) hR1 hξ_R
  have hξ_mem : ξ ∈ Metric.closedBall (0 : ℂ) (midRadius R) :=
    hcb_sub (mem_closedBall_self hr₀_pos.le)
  have hF_lower : ∀ z ∈ Metric.closedBall ξ (localRoucheRadius R κ),
      (κ / 2) * ‖z - ξ‖ ≤ ‖F z‖ := by
    intro z hz
    have htay := norm_taylor_two_analyticOnNhd_le (convex_closedBall (0 : ℂ) (midRadius R))
      hFA hM₂.le hF2 hξ_mem (hcb_sub hz)
    rw [hF0, sub_zero] at htay
    have hlin : ‖z - ξ‖ * κ ≤ ‖(z - ξ) * deriv F ξ‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hFderiv (norm_nonneg _)
    have htri : ‖(z - ξ) * deriv F ξ‖ - ‖F z‖ ≤ ‖F z - (z - ξ) * deriv F ξ‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hd_le : ‖z - ξ‖ ≤ κ / (4 * seriesDerivBound 2 (midRadius R)) :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz :
        ‖z - ξ‖ ≤ localRoucheRadius R κ).trans (localRoucheRadius_le_deriv R κ)
    have hM2d : seriesDerivBound 2 (midRadius R) * ‖z - ξ‖ ≤ κ / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hd_le hM₂.le
      have hcancel : seriesDerivBound 2 (midRadius R) *
          (κ / (4 * seriesDerivBound 2 (midRadius R))) = κ / 4 := by field_simp [hM₂.ne']
      linarith
    have hsq : seriesDerivBound 2 (midRadius R) * ‖z - ξ‖ ^ 2 ≤ (κ / 4) * ‖z - ξ‖ := by
      nlinarith [norm_nonneg (z - ξ)]
    nlinarith
  -- Uniqueness in `ball ξ (localRoucheRadius R κ)` via Rouché
  have hF_ord_ξ : analyticOrderNatAt F ξ = 1 := by
    have hderiv_ne : deriv F ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hFderiv; linarith
    simp [analyticOrderNatAt,
      (hFA ξ hξ_mem).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hF0 hderiv_ne]
  have hsph_r0_F : ∀ z ∈ Metric.sphere ξ (localRoucheRadius R κ), F z ≠ 0 := fun z hz h0 ↦ by
    have hlow := hF_lower z (sphere_subset_closedBall hz)
    have hdist : ‖z - ξ‖ = localRoucheRadius R κ := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [hdist, h0, norm_zero] at hlow; nlinarith
  have huniq_F : ∀ z ∈ Metric.ball ξ (localRoucheRadius R κ), z ≠ ξ → F z ≠ 0 :=
    fun z hz hne h0 ↦ by
      have hlow := hF_lower z (ball_subset_closedBall hz)
      have hpos : 0 < ‖z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [h0, norm_zero] at hlow; nlinarith
  have hcount_F_r0 :
      (∑ᶠ z ∈ Metric.ball ξ (localRoucheRadius R κ), analyticOrderNatAt F z) = 1 := by
    rw [finsum_analyticOrderNatAt_eq_of_unique_zero (hFA.mono hcb_sub) (mem_ball_self hr₀_pos)
      hF0 hsph_r0_F huniq_F, hF_ord_ξ]
  have hrouche_r0 : ∀ z ∈ Metric.sphere ξ (localRoucheRadius R κ), ‖G z - F z‖ < ‖F z‖ := by
    intro z hz
    have hcb := sphere_subset_closedBall hz
    have hzR' : ‖z‖ ≤ midRadius R := by simpa [Metric.mem_closedBall] using hcb_sub hcb
    have hdist : ‖z - ξ‖ = localRoucheRadius R κ := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    calc
      ‖G z - F z‖ ≤ 2 * ‖z‖ ^ (n + 1) * (1 - midRadius R)⁻¹ := hGF z hcb
      _ ≤ 2 * (midRadius R) ^ (n + 1) * (1 - midRadius R)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR' _) (by positivity))
          (by positivity)
      _ < (κ / 2) * localRoucheRadius R κ := hr0_lt
      _ = (κ / 2) * ‖z - ξ‖ := by rw [hdist]
      _ ≤ ‖F z‖ := hF_lower z hcb
  have hcount_G_r0 :
      (∑ᶠ z ∈ Metric.ball ξ (localRoucheRadius R κ), analyticOrderNatAt G z) = 1 := by
    have hr := TauCeti.rouche (hFA.mono hcb_sub) hGA fun z hz ↦ by
      rw [norm_sub_rev]; exact hrouche_r0 z hz
    omega
  have hsph_r0_G : ∀ z ∈ Metric.sphere ξ (localRoucheRadius R κ), G z ≠ 0 := fun z hz h0 ↦ by
    have hlt := hrouche_r0 z hz
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hG_uniq : ∀ β₁ ∈ Metric.ball ξ (localRoucheRadius R κ),
      ∀ β₂ ∈ Metric.ball ξ (localRoucheRadius R κ), G β₁ = 0 → G β₂ = 0 → β₁ = β₂ :=
    fun β₁ hβ₁ β₂ hβ₂ hg₁ hg₂ ↦
      unique_zero_of_finsum_analyticOrderNatAt_eq_one hr₀_pos hGA hsph_r0_G hcount_G_r0
        hβ₁ hβ₂ hg₁ hg₂
  -- Existence in `ball ξ ρ` where `ρ = (‖ξ‖ * exp(1 - ‖ξ‖)) ^ (n + 1)`
  let ρ := (‖ξ‖ * Real.exp (1 - ‖ξ‖)) ^ (n + 1)
  have hρ_pos : 0 < ρ := pow_pos (mul_pos (by linarith) (Real.exp_pos _)) _
  have hρ_le_q : ρ ≤ q ^ (n + 1) :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg ξ) (Real.exp_pos _).le)
      (mul_exp_one_sub_le (norm_nonneg ξ) hξ_R hR1) _
  have hρ_lt_r0 : ρ < localRoucheRadius R κ := hρ_le_q.trans_lt hq_lt
  have hρ_lt_quarter : ρ < (1 - R) / 4 :=
    hρ_lt_r0.trans_le (localRoucheRadius_le_quarter R κ)
  have hcb_ρ : Metric.closedBall ξ ρ ⊆ Metric.closedBall ξ (localRoucheRadius R κ) :=
    closedBall_subset_closedBall hρ_lt_r0.le
  have hrouche_ρ : ∀ z ∈ Metric.sphere ξ ρ, ‖G z - F z‖ < ‖F z‖ := by
    intro z hz
    have hcb := hcb_ρ (sphere_subset_closedBall hz)
    have hdist : ‖z - ξ‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_norm : ‖z‖ ≤ ‖ξ‖ + ρ := by
      simpa [hdist] using (norm_add_le ξ (z - ξ)).trans_eq' (by ring_nf)
    have h_add_exp : ‖ξ‖ + ρ ≤ ‖ξ‖ * Real.exp ((1 - ‖ξ‖) / 2) := by
      nlinarith [Real.add_one_le_exp ((1 - ‖ξ‖) / 2)]
    have hpow_le : ‖z‖ ^ (n + 1) ≤ s ^ (n + 1) * ρ := by
      calc
        ‖z‖ ^ (n + 1) ≤ (‖ξ‖ * Real.exp ((1 - ‖ξ‖) / 2)) ^ (n + 1) :=
            pow_le_pow_left₀ (norm_nonneg z) (hz_norm.trans h_add_exp) _
        _ = (Real.exp (-(1 - ‖ξ‖) / 2)) ^ (n + 1) * ρ := by
            rw [← mul_pow]
            congr 1
            have hexp : Real.exp ((1 - ‖ξ‖) / 2) =
                Real.exp (-(1 - ‖ξ‖) / 2) * Real.exp (1 - ‖ξ‖) := by
              rw [← Real.exp_add]; ring_nf
            rw [hexp]; ring
        _ ≤ s ^ (n + 1) * ρ :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) _)
              hρ_pos.le
    calc
      ‖G z - F z‖ ≤ 2 * ‖z‖ ^ (n + 1) * (1 - midRadius R)⁻¹ := hGF z hcb
      _ ≤ 2 * (s ^ (n + 1) * ρ) * (1 - midRadius R)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          (by positivity)
      _ = (2 * (1 - midRadius R)⁻¹ * s ^ (n + 1)) * ρ := by ring
      _ < (κ / 2) * ρ := mul_lt_mul_of_pos_right hs_lt hρ_pos
      _ = (κ / 2) * ‖z - ξ‖ := by rw [hdist]
      _ ≤ ‖F z‖ := hF_lower z hcb
  obtain ⟨β, hβρ, hGβ⟩ := (TauCeti.rouche_exists_eq_zero_iff
    (hFA.mono (hcb_ρ.trans hcb_sub)) (hGA.mono hcb_ρ) fun z hz ↦ by
      rw [norm_sub_rev]; exact hrouche_ρ z hz).mp ⟨ξ, mem_ball_self hρ_pos, hF0⟩
  refine ⟨⟨β, ball_subset_ball hρ_lt_r0.le hβρ, hGβ, ?_⟩, hG_uniq⟩
  rw [norm_sub_rev]
  exact (by simpa [Metric.mem_ball, dist_eq_norm] using hβρ : ‖β - ξ‖ < ρ).le

private theorem exists_unique_extension_root_near_strong {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (c : ℕ → Bool) {α : ℂ}, α ∈ K →
      littlewoodSeriesEval c α = 0 → κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ →
      Metric.closedBall α r₀ ⊆ Metric.ball (0 : ℂ) 1 ∧
      ∀ f : ℕ → Bool,
        (∃ β ∈ Metric.ball α r₀, littlewoodExtensionEval n c f β = 0 ∧
          ‖α - β‖ ≤ (‖α‖ * Real.exp (1 - ‖α‖)) ^ (n + 1)) ∧
        (∀ β₁ ∈ Metric.ball α r₀, ∀ β₂ ∈ Metric.ball α r₀,
          littlewoodExtensionEval n c f β₁ = 0 →
          littlewoodExtensionEval n c f β₂ = 0 → β₁ = β₂) := by
  obtain ⟨R, hRhalf, hR1, hKR⟩ := exists_radius_of_isCompact_subset_unitBall hK hKD
  have hR'0 : 0 ≤ midRadius R := midRadius_nonneg hRhalf
  have hR'1 : midRadius R < 1 := midRadius_lt_one hR1
  have hR'_sub : Metric.closedBall (0 : ℂ) (midRadius R) ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR'1
  obtain ⟨N₀, hmaster⟩ := rouche_extension_master hRhalf hR1 hκ
  refine ⟨localRoucheRadius R κ, localRoucheRadius_pos hRhalf hR1 hκ, N₀,
    fun n hn c {α} hαK hα0 hακ ↦ ?_⟩
  have hα_ann : 1 / 2 ≤ ‖α‖ ∧ ‖α‖ < 1 :=
    littlewoodSeriesRoots_subset_annulus ⟨hKD hαK, c, hα0⟩
  have hαR : ‖α‖ ≤ R := by simpa [Metric.mem_closedBall] using hKR hαK
  have hcb_sub := closedBall_localRoucheRadius_subset (κ := κ) hR1 hαR
  refine ⟨hcb_sub.trans hR'_sub, fun f ↦ hmaster n hn hα_ann.1 hαR
    ((analyticOnNhd_littlewoodSeriesEval c).mono hR'_sub)
    (fun w hw ↦ norm_iteratedDeriv_littlewoodSeriesEval_le 2 c hR'0 hR'1 hw) hα0 hακ
    ((analyticOnNhd_littlewoodExtensionEval n c f).mono (hcb_sub.trans hR'_sub))
    (fun z hz ↦ ?_)⟩
  have hzR' : ‖z‖ ≤ midRadius R := by simpa [Metric.mem_closedBall] using hcb_sub hz
  have hz1 : ‖z‖ < 1 := hzR'.trans_lt hR'1
  exact (norm_littlewoodExtensionEval_sub_series_le n c f hz1).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by positivity))

/-- Rouché existence, uniqueness, and exponential proximity for Littlewood extension roots: for any
compact $K \subset \mathbb{D}$ and $\kappa > 0$, there exists $r_0 > 0$ such that for any Littlewood
series $P$ and root $\alpha \in K$ with $|P'(\alpha)| \ge \kappa$, eventually in $n$ every extension
$G_{P_n, f}$ has a unique root $\beta_{n,f} \in \mathbb{D}(\alpha, r_0)$, and every root of
$G_{P_n, f}$ in $\mathbb{D}(\alpha, r_0)$ satisfies
$|\alpha - \beta_{n,f}| \le (|\alpha| e^{1 - |\alpha|})^{n+1}$. -/
theorem exists_unique_extension_root_near {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ (c : ℕ → Bool) {α : ℂ}, α ∈ K →
      littlewoodSeriesEval c α = 0 → κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ →
      Metric.closedBall α r₀ ⊆ Metric.ball (0 : ℂ) 1 ∧
      ∀ᶠ n in atTop, ∀ f : ℕ → Bool,
        (∃! β, β ∈ Metric.ball α r₀ ∧ littlewoodExtensionEval n c f β = 0) ∧
          ∀ β ∈ Metric.ball α r₀, littlewoodExtensionEval n c f β = 0 →
            ‖α - β‖ ≤ (‖α‖ * Real.exp (1 - ‖α‖)) ^ (n + 1) := by
  obtain ⟨r₀, hr₀, N₀, hstrong⟩ := exists_unique_extension_root_near_strong hK hKD hκ
  refine ⟨r₀, hr₀, fun c {α} hαK hα0 hακ ↦ ⟨(hstrong N₀ le_rfl c hαK hα0 hακ).1, ?_⟩⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn f
  obtain ⟨⟨β, hβr0, hβ0, hβdist⟩, huniq⟩ := (hstrong n hn c hαK hα0 hακ).2 f
  exact ⟨⟨β, ⟨hβr0, hβ0⟩, fun β' ⟨hβ'r0, hβ'0⟩ ↦ huniq β' hβ'r0 β hβr0 hβ'0 hβ0⟩,
    fun β' hβ'r0 hβ'0 ↦ huniq β' hβ'r0 β hβr0 hβ'0 hβ0 ▸ hβdist⟩

/-- Quantitative distance bound between a $\kappa$-good root $\alpha \in K$ of $P$ and a nearby
root $\alpha_n$ of its $n$-th prefix $P_n$:
$|\alpha_n - \alpha| \le C(K) \kappa^{-1} |\alpha|^{n+1}$ with $C(K) > 0$ depending only on $K$. -/
theorem exists_prefix_root_dist_le {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ C > 0, ∀ {κ : ℝ}, 0 < κ → ∀ (c : ℕ → Bool) {α : ℂ}, α ∈ K →
      littlewoodSeriesEval c α = 0 → κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ →
      ∀ᶠ n in atTop, ∃ α_n ∈ Metric.ball (0 : ℂ) 1,
        littlewoodPolyEval n c α_n = 0 ∧ ‖α_n - α‖ ≤ C * κ⁻¹ * ‖α‖ ^ (n + 1) := by
  obtain ⟨R, hRhalf, hR1, hKR⟩ := exists_radius_of_isCompact_subset_unitBall hK hKD
  have hR'0 : 0 ≤ midRadius R := midRadius_nonneg hRhalf
  have hR'1 : midRadius R < 1 := midRadius_lt_one hR1
  have hR'_sub : Metric.closedBall (0 : ℂ) (midRadius R) ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR'1
  refine ⟨2 * (1 - R)⁻¹, by positivity, fun {κ} hκ c {α} hαK hα0 hακ ↦ ?_⟩
  have hα_ann : 1 / 2 ≤ ‖α‖ ∧ ‖α‖ < 1 :=
    littlewoodSeriesRoots_subset_annulus ⟨hKD hαK, c, hα0⟩
  have hαR : ‖α‖ ≤ R := by simpa [Metric.mem_closedBall] using hKR hαK
  have hM₂ : 0 < seriesDerivBound 2 (midRadius R) := seriesDerivBound_pos 2 hR'0 hR'1
  have hr₀_pos : 0 < localRoucheRadius R κ := localRoucheRadius_pos hRhalf hR1 hκ
  obtain ⟨N₀, hmaster⟩ := rouche_extension_master hRhalf hR1 hκ
  have hcb_sub := closedBall_localRoucheRadius_subset (κ := κ) hR1 hαR
  have hα_mem : α ∈ Metric.closedBall (0 : ℂ) (midRadius R) :=
    hcb_sub (mem_closedBall_self hr₀_pos.le)
  filter_upwards [eventually_ge_atTop N₀,
    (tendsto_order.mp (tendsto_seriesDeriv_sub_poly_bound hR'0 hR'1)).2 (κ / 4) (by positivity)]
    with n hn hderiv_lt
  obtain ⟨⟨α_n, hα_n_ball, hα_n0, _⟩, _⟩ := hmaster n hn
    (F := littlewoodSeriesEval c) (G := littlewoodPolyEval n c) hα_ann.1 hαR
    ((analyticOnNhd_littlewoodSeriesEval c).mono hR'_sub)
    (fun w hw ↦ norm_iteratedDeriv_littlewoodSeriesEval_le 2 c hR'0 hR'1 hw) hα0 hακ
    ((analyticOnNhd_littlewoodPolyEval n c).mono (subset_univ _))
    (fun z hz ↦ by
      have hzR' : ‖z‖ ≤ midRadius R := by simpa [Metric.mem_closedBall] using hcb_sub hz
      have hz1 : ‖z‖ < 1 := hzR'.trans_lt hR'1
      rw [norm_sub_rev]
      have h1 := norm_littlewoodSeriesEval_sub_poly_le n c hz1
      have hinv : (1 - ‖z‖)⁻¹ ≤ (1 - midRadius R)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have hpow : 0 ≤ ‖z‖ ^ (n + 1) := pow_nonneg (norm_nonneg z) _
      have hinv0 : 0 ≤ (1 - midRadius R)⁻¹ := by positivity
      nlinarith)
  have hα_n_R' : α_n ∈ Metric.closedBall (0 : ℂ) (midRadius R) :=
    hcb_sub (ball_subset_closedBall hα_n_ball)
  refine ⟨α_n, hR'_sub hα_n_R', hα_n0, ?_⟩
  have htay := norm_taylor_two_analyticOnNhd_le (convex_closedBall (0 : ℂ) (midRadius R))
    ((analyticOnNhd_littlewoodPolyEval n c).mono (subset_univ _)) hM₂.le
    (fun w hw ↦ norm_iteratedDeriv_littlewoodPolyEval_le 2 n c hR'0 hR'1 hw)
    hα_mem hα_n_R'
  rw [hα_n0, zero_sub] at htay
  have hderiv_diff : ‖deriv (littlewoodSeriesEval c) α - deriv (littlewoodPolyEval n c) α‖ <
      κ / 4 :=
    (norm_deriv_littlewoodSeriesEval_sub_poly_le n c hR'0 hR'1 hα_mem).trans_lt hderiv_lt
  have hderiv_poly_ge : (3 / 4) * κ ≤ ‖deriv (littlewoodPolyEval n c) α‖ := by
    have htri := norm_sub_norm_le (deriv (littlewoodSeriesEval c) α)
      (deriv (littlewoodPolyEval n c) α)
    linarith
  have hd_le : ‖α_n - α‖ ≤ κ / (4 * seriesDerivBound 2 (midRadius R)) :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hα_n_ball :
      ‖α_n - α‖ < localRoucheRadius R κ).le.trans (localRoucheRadius_le_deriv R κ)
  have hM2d : seriesDerivBound 2 (midRadius R) * ‖α_n - α‖ ≤ κ / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hd_le hM₂.le
    have hcancel : seriesDerivBound 2 (midRadius R) *
        (κ / (4 * seriesDerivBound 2 (midRadius R))) = κ / 4 := by field_simp [hM₂.ne']
    linarith
  have hlow_Pn : (κ / 2) * ‖α_n - α‖ ≤ ‖littlewoodPolyEval n c α‖ := by
    have htri : ‖(α_n - α) * deriv (littlewoodPolyEval n c) α‖ -
        ‖littlewoodPolyEval n c α‖ ≤
        ‖-littlewoodPolyEval n c α - (α_n - α) * deriv (littlewoodPolyEval n c) α‖ := by
      have heq : -littlewoodPolyEval n c α - (α_n - α) * deriv (littlewoodPolyEval n c) α =
          -(littlewoodPolyEval n c α + (α_n - α) * deriv (littlewoodPolyEval n c) α) := by ring
      rw [heq, norm_neg, ← norm_neg (littlewoodPolyEval n c α)]
      exact (norm_sub_norm_le _ _).trans_eq (by ring_nf)
    have hlin : ‖α_n - α‖ * ((3 / 4) * κ) ≤ ‖(α_n - α) * deriv (littlewoodPolyEval n c) α‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hderiv_poly_ge (norm_nonneg _)
    have hsq : seriesDerivBound 2 (midRadius R) * ‖α_n - α‖ ^ 2 ≤ (κ / 4) * ‖α_n - α‖ := by
      nlinarith [norm_nonneg (α_n - α)]
    nlinarith
  have hup_Pn : ‖littlewoodPolyEval n c α‖ ≤ (1 - R)⁻¹ * ‖α‖ ^ (n + 1) := by
    rw [show ‖littlewoodPolyEval n c α‖ = ‖littlewoodSeriesEval c α - littlewoodPolyEval n c α‖ by
      rw [hα0, zero_sub, norm_neg], mul_comm]
    exact (norm_littlewoodSeriesEval_sub_poly_le n c hα_ann.2).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith))
        (pow_nonneg (norm_nonneg α) _))
  have hmul := mul_le_mul_of_nonneg_left (hlow_Pn.trans hup_Pn) (by positivity : 0 ≤ 2 * κ⁻¹)
  have hleft : (2 * κ⁻¹) * ((κ / 2) * ‖α_n - α‖) = ‖α_n - α‖ := by field_simp [hκ.ne']
  have hright : (2 * κ⁻¹) * ((1 - R)⁻¹ * ‖α‖ ^ (n + 1)) =
      2 * (1 - R)⁻¹ * κ⁻¹ * ‖α‖ ^ (n + 1) := by ring
  linarith

/-! ### 4. Uniform Magnified Convergence and Local Dragon Curve Limit (Theorem 1 & Remark) -/

/-- Non-asymptotic quantitative bound on `‖magnifyMap n ξ β + littlewoodSeriesEval f α / A‖` for
any root `ξ` of `P_n` and root `β` of `G_{P_n, f}` in `closedBall 0 R'`. -/
private theorem norm_magnifyMap_add_div_le {n : ℕ} {p f : ℕ → Bool} {ξ α β A : ℂ} {R' κ : ℝ}
    (hR'0 : 0 ≤ R') (hR'1 : R' < 1) (hκ : 0 < κ) (hA : κ ≤ ‖A‖) (hξ0 : ξ ≠ 0)
    (hξ_mem : ξ ∈ Metric.closedBall (0 : ℂ) R') (hα_mem : α ∈ Metric.closedBall (0 : ℂ) R')
    (hβ_mem : β ∈ Metric.closedBall (0 : ℂ) R') (hPξ : littlewoodPolyEval n p ξ = 0)
    (hGβ : littlewoodExtensionEval n p f β = 0)
    (hηD_le : seriesDerivBound 2 R' * ‖β - ξ‖ + ‖deriv (littlewoodPolyEval n p) ξ - A‖ ≤ κ / 2) :
    let ηD := seriesDerivBound 2 R' * ‖β - ξ‖ + ‖deriv (littlewoodPolyEval n p) ξ - A‖
    let ηpow := (n + 1 : ℝ) * (‖β - ξ‖ / ‖ξ‖) * Real.exp ((n + 1 : ℝ) * (‖β - ξ‖ / ‖ξ‖))
    ‖magnifyMap n ξ β + littlewoodSeriesEval f α / A‖ ≤
      ηpow * ((1 - R')⁻¹ * (κ / 2)⁻¹) +
        (seriesDerivBound 1 R' * ‖β - α‖) * (κ / 2)⁻¹ +
        (1 - R')⁻¹ * (ηD / ((κ / 2) * κ)) := by
  intro ηD ηpow
  have hM₁ : 0 < seriesDerivBound 1 R' := seriesDerivBound_pos 1 hR'0 hR'1
  have hM₂ : 0 ≤ seriesDerivBound 2 R' := (seriesDerivBound_pos 2 hR'0 hR'1).le
  obtain ⟨D, hD_eq, hD_dist⟩ := exists_mul_sub_eq_and_norm_sub_deriv_le
    (convex_closedBall (0 : ℂ) R') ((analyticOnNhd_littlewoodPolyEval n p).mono (subset_univ _))
    hM₂ (fun w hw ↦ norm_iteratedDeriv_littlewoodPolyEval_le 2 n p hR'0 hR'1 hw)
    hξ_mem hβ_mem hPξ
  have hDA : ‖D - A‖ ≤ ηD :=
    (norm_sub_le_norm_sub_add_norm_sub D (deriv (littlewoodPolyEval n p) ξ) A).trans
      (add_le_add hD_dist le_rfl)
  have hηD_nonneg : 0 ≤ ηD := (norm_nonneg (D - A)).trans hDA
  have hD_norm : κ / 2 ≤ ‖D‖ := by
    linarith [norm_sub_norm_le A D, norm_sub_rev A D]
  have hD_ne : D ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hD_norm; linarith
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hA; linarith
  have hξ_pow_ne : ξ ^ (n + 1) ≠ 0 := pow_ne_zero _ hξ0
  have hmag_eq : magnifyMap n ξ β =
      -((β / ξ) ^ (n + 1) * (littlewoodSeriesEval f β * D⁻¹)) := by
    rw [magnifyMap_apply]
    have hrel : (β - ξ) * D = -(β ^ (n + 1) * littlewoodSeriesEval f β) := by
      rw [hD_eq]; rw [littlewoodExtensionEval_apply] at hGβ; linear_combination hGβ
    rw [div_pow]; field_simp [hξ_pow_ne, hD_ne]; linear_combination hrel
  let u₁ : ℂ := (β / ξ) ^ (n + 1)
  let u₂ : ℂ := littlewoodSeriesEval f β
  let v₂ : ℂ := littlewoodSeriesEval f α
  let u₃ : ℂ := D⁻¹
  let v₃ : ℂ := A⁻¹
  have hdiff_id : magnifyMap n ξ β + littlewoodSeriesEval f α / A =
      -(u₁ * (u₂ * u₃) - v₂ * v₃) := by
    rw [hmag_eq, div_eq_mul_inv]; dsimp [u₁, u₂, v₂, u₃, v₃]; ring
  have hsplit : u₁ * (u₂ * u₃) - v₂ * v₃ =
      (u₁ - 1) * (u₂ * u₃) + (u₂ - v₂) * u₃ + v₂ * (u₃ - v₃) := by ring
  rw [hdiff_id, norm_neg, hsplit]
  have hu₁ : ‖u₁ - 1‖ ≤ ηpow := by
    have hquot : ‖β / ξ - 1‖ = ‖β - ξ‖ / ‖ξ‖ := by
      rw [show β / ξ - 1 = (β - ξ) / ξ by field_simp [hξ0], norm_div]
    simpa [u₁, ηpow, hquot, Nat.cast_add, Nat.cast_one] using
      norm_pow_sub_one_le_mul_exp (β / ξ) (n + 1)
  have hβR' : ‖β‖ ≤ R' := by simpa [Metric.mem_closedBall] using hβ_mem
  have hαR' : ‖α‖ ≤ R' := by simpa [Metric.mem_closedBall] using hα_mem
  have hu₂ : ‖u₂‖ ≤ (1 - R')⁻¹ :=
    (norm_littlewoodSeriesEval_le (hβR'.trans_lt hR'1)).trans
      (inv_anti₀ (by linarith) (by linarith))
  have hv₂ : ‖v₂‖ ≤ (1 - R')⁻¹ :=
    (norm_littlewoodSeriesEval_le (hαR'.trans_lt hR'1)).trans
      (inv_anti₀ (by linarith) (by linarith))
  have hu₂v₂ : ‖u₂ - v₂‖ ≤ seriesDerivBound 1 R' * ‖β - α‖ :=
    (convex_closedBall (0 : ℂ) R').norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (analyticOnNhd_littlewoodSeriesEval f w
        (closedBall_subset_ball hR'1 hw)).differentiableAt)
      (fun w hw ↦ norm_deriv_littlewoodSeriesEval_le f hR'0 hR'1 hw) hα_mem hβ_mem
  have hu₃ : ‖u₃‖ ≤ (κ / 2)⁻¹ := by
    dsimp [u₃]; rw [norm_inv]; exact inv_anti₀ (half_pos hκ) hD_norm
  have hu₃v₃ : ‖u₃ - v₃‖ ≤ ηD / ((κ / 2) * κ) := by
    dsimp [u₃, v₃]
    rw [show D⁻¹ - A⁻¹ = (A - D) / (D * A) by field_simp [hD_ne, hA_ne],
      norm_div, norm_mul, norm_sub_rev]
    exact div_le_div₀ hηD_nonneg hDA (mul_pos (half_pos hκ) hκ)
      (mul_le_mul hD_norm hA hκ.le (norm_nonneg D))
  have ht1 : ‖(u₁ - 1) * (u₂ * u₃)‖ ≤ ηpow * ((1 - R')⁻¹ * (κ / 2)⁻¹) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul hu₁ (mul_le_mul hu₂ hu₃ (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have ht2 : ‖(u₂ - v₂) * u₃‖ ≤ (seriesDerivBound 1 R' * ‖β - α‖) * (κ / 2)⁻¹ := by
    rw [norm_mul]
    exact mul_le_mul hu₂v₂ hu₃ (norm_nonneg _) (by positivity)
  have ht3 : ‖v₂ * (u₃ - v₃)‖ ≤ (1 - R')⁻¹ * (ηD / ((κ / 2) * κ)) := by
    rw [norm_mul]
    exact mul_le_mul hv₂ hu₃v₃ (norm_nonneg _) (by positivity)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ht1 ht2) ht3)

/-- Uniform magnified convergence of Littlewood extension roots: for any $\kappa$-good Littlewood
series $P$, root $\alpha \in K$, and prefix root sequence $\alpha_n$ with
$|\alpha_n - \alpha| = O(|\alpha|^{n+1})$,
$\sup_{f \in \mathcal{L}_\infty} |T_{n,\alpha_n}(\beta_{n,f}) + f(\alpha)/P'(\alpha)| \to 0$. -/
theorem tendsto_magnifyMap_extension_root_uniform {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ (p : ℕ → Bool), IsKappaGood K κ p →
      ∀ {α : ℂ}, α ∈ K → littlewoodSeriesEval p α = 0 →
      ∀ (α_n : ℕ → ℂ), (∀ᶠ n in atTop, littlewoodPolyEval n p (α_n n) = 0) →
      (∃ C > 0, ∀ᶠ n in atTop, ‖α_n n - α‖ ≤ C * ‖α‖ ^ (n + 1)) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ f : ℕ → Bool, ∀ β ∈ Metric.ball α r₀,
        littlewoodExtensionEval n p f β = 0 →
        ‖magnifyMap n (α_n n) β +
          littlewoodSeriesEval f α / deriv (littlewoodSeriesEval p) α‖ < ε := by
  obtain ⟨R, hRhalf, hR1, hKR⟩ := exists_radius_of_isCompact_subset_unitBall hK hKD
  let R' := midRadius R
  have hR'0 : 0 ≤ R' := midRadius_nonneg hRhalf
  have hR'1 : R' < 1 := midRadius_lt_one hR1
  have hR'_sub : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR'1
  have hr₀_pos : 0 < localRoucheRadius R κ := localRoucheRadius_pos hRhalf hR1 hκ
  obtain ⟨N₀, hmaster⟩ := rouche_extension_master hRhalf hR1 hκ
  refine ⟨localRoucheRadius R κ, hr₀_pos,
    fun p hp {α} hαK hα0 α_n hα_n_zero ⟨C₁, hC₁_pos, hα_n_dist⟩ ε hε ↦ ?_⟩
  have hακ : κ ≤ ‖deriv (littlewoodSeriesEval p) α‖ := hp α hαK hα0
  have hα_ann : 1 / 2 ≤ ‖α‖ ∧ ‖α‖ < 1 :=
    littlewoodSeriesRoots_subset_annulus ⟨hKD hαK, p, hα0⟩
  have hαR : ‖α‖ ≤ R := by simpa [Metric.mem_closedBall] using hKR hαK
  have hcb_sub := closedBall_localRoucheRadius_subset (κ := κ) hR1 hαR
  have hα_mem : α ∈ Metric.closedBall (0 : ℂ) R' := hcb_sub (mem_closedBall_self hr₀_pos.le)
  let q := R * Real.exp (1 - R)
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hq1 : q < 1 := mul_exp_one_sub_lt_one hR1
  have hα_le_q : ‖α‖ ≤ q :=
    (by nlinarith [Real.add_one_le_exp (1 - ‖α‖), hα_ann.2, norm_nonneg α] :
      ‖α‖ ≤ ‖α‖ * Real.exp (1 - ‖α‖)).trans (mul_exp_one_sub_le (norm_nonneg α) hαR hR1)
  let δ_βξ : ℕ → ℝ := fun n ↦ (1 + C₁) * q ^ (n + 1)
  have htend_q : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
  have htend_βξ : Tendsto δ_βξ atTop (𝓝 0) := by simpa [δ_βξ] using htend_q.const_mul (1 + C₁)
  have htend_nq : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (4 * δ_βξ n)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (n + 1 : ℝ) * (4 * δ_βξ n)) =
        fun n : ℕ ↦ (4 * (1 + C₁)) * ((n + 1 : ℝ) * q ^ (n + 1)) := by
      funext n; dsimp [δ_βξ]; ring
    rw [heq]
    simpa using (tendsto_succ_mul_pow_succ_of_lt_one hq0 hq1).const_mul (4 * (1 + C₁))
  have htend_pow : Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℝ) * (4 * δ_βξ n)) * Real.exp ((n + 1 : ℝ) * (4 * δ_βξ n)))
      atTop (𝓝 0) := by
    simpa using htend_nq.mul ((Real.continuous_exp.tendsto 0).comp htend_nq)
  let ηD_up : ℕ → ℝ := fun n ↦
    seriesDerivBound 2 R' * δ_βξ n +
      (((n + 1 : ℝ) * R' ^ n * (1 - R')⁻¹ + R' ^ (n + 1) * seriesDerivBound 1 R') +
        seriesDerivBound 2 R' * (C₁ * q ^ (n + 1)))
  have htend_ηD : Tendsto ηD_up atTop (𝓝 0) := by
    have hd := (tendsto_seriesDeriv_sub_poly_bound hR'0 hR'1).add
      ((htend_q.const_mul C₁).const_mul (seriesDerivBound 2 R'))
    simpa [ηD_up] using (htend_βξ.const_mul (seriesDerivBound 2 R')).add hd
  let total_up : ℕ → ℝ := fun n ↦
    (((n + 1 : ℝ) * (4 * δ_βξ n)) * Real.exp ((n + 1 : ℝ) * (4 * δ_βξ n))) *
        ((1 - R')⁻¹ * (κ / 2)⁻¹) +
      (seriesDerivBound 1 R' * q ^ (n + 1)) * (κ / 2)⁻¹ +
      (1 - R')⁻¹ * (ηD_up n / ((κ / 2) * κ))
  have htend_total : Tendsto total_up atTop (𝓝 0) := by
    simpa [total_up] using ((htend_pow.mul_const ((1 - R')⁻¹ * (κ / 2)⁻¹)).add
      ((htend_q.const_mul (seriesDerivBound 1 R')).mul_const (κ / 2)⁻¹)).add
      ((htend_ηD.div_const ((κ / 2) * κ)).const_mul (1 - R')⁻¹)
  have htend_αn_zero : Tendsto (fun n : ℕ ↦ C₁ * q ^ (n + 1)) atTop (𝓝 0) := by
    simpa using htend_q.const_mul C₁
  filter_upwards [eventually_ge_atTop N₀, hα_n_zero, hα_n_dist,
    (tendsto_order.mp htend_αn_zero).2 (min (1 / 4) (localRoucheRadius R κ))
      (lt_min (by norm_num) hr₀_pos),
    (tendsto_order.mp htend_ηD).2 (κ / 2) (half_pos hκ),
    (tendsto_order.mp htend_total).2 ε hε]
    with n hn hPn0 hαn_le hαn_small hηD_small htotal_lt f β hβ_ball hGβ
  obtain ⟨⟨β₀, hβ₀_ball, hGβ₀, hβ₀_dist⟩, huniq⟩ := hmaster n hn
    (F := littlewoodSeriesEval p) (G := littlewoodExtensionEval n p f) hα_ann.1 hαR
    ((analyticOnNhd_littlewoodSeriesEval p).mono hR'_sub)
    (fun w hw ↦ norm_iteratedDeriv_littlewoodSeriesEval_le 2 p hR'0 hR'1 hw) hα0 hακ
    ((analyticOnNhd_littlewoodExtensionEval n p f).mono (hcb_sub.trans hR'_sub))
    (fun z hz ↦ by
      have hzR' : ‖z‖ ≤ midRadius R := by simpa [Metric.mem_closedBall] using hcb_sub hz
      have hz1 : ‖z‖ < 1 := hzR'.trans_lt hR'1
      exact (norm_littlewoodExtensionEval_sub_series_le n p f hz1).trans
        (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by positivity)))
  have hβ_eq : β = β₀ := huniq β hβ_ball β₀ hβ₀_ball hGβ hGβ₀
  have hβα_le : ‖β - α‖ ≤ q ^ (n + 1) := by
    rw [hβ_eq, norm_sub_rev]
    exact hβ₀_dist.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg α) (Real.exp_pos _).le)
      (mul_exp_one_sub_le (norm_nonneg α) hαR hR1) _)
  have hξα_le : ‖α_n n - α‖ ≤ C₁ * q ^ (n + 1) :=
    hαn_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg α) hα_le_q _) hC₁_pos.le)
  have hξ_quarter : 1 / 4 ≤ ‖α_n n‖ := by
    have hlt : ‖α_n n - α‖ < 1 / 4 := hξα_le.trans_lt (hαn_small.trans_le (min_le_left _ _))
    have htri := norm_sub_norm_le α (α_n n)
    rw [norm_sub_rev] at htri
    linarith [hα_ann.1]
  have hξ_ne : α_n n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ_quarter; linarith
  have hξ_mem : α_n n ∈ Metric.closedBall (0 : ℂ) R' := by
    refine hcb_sub ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hξα_le.trans (hαn_small.le.trans (min_le_right _ _))
  have hβ_mem : β ∈ Metric.closedBall (0 : ℂ) R' := hcb_sub (ball_subset_closedBall hβ_ball)
  have hβξ_le : ‖β - α_n n‖ ≤ δ_βξ n := by
    have htri := norm_sub_le_norm_sub_add_norm_sub β α (α_n n)
    rw [norm_sub_rev α (α_n n)] at htri
    dsimp [δ_βξ]; linarith
  have hderiv_ξ_A : ‖deriv (littlewoodPolyEval n p) (α_n n) -
      deriv (littlewoodSeriesEval p) α‖ ≤
      ((n + 1 : ℝ) * R' ^ n * (1 - R')⁻¹ + R' ^ (n + 1) * seriesDerivBound 1 R') +
        seriesDerivBound 2 R' * (C₁ * q ^ (n + 1)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv (littlewoodSeriesEval p) (α_n n)) _).trans
      (add_le_add ?_ ?_)
    · rw [norm_sub_rev]
      exact norm_deriv_littlewoodSeriesEval_sub_poly_le n p hR'0 hR'1 hξ_mem
    · refine ((convex_closedBall (0 : ℂ) R').norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ (analyticOnNhd_littlewoodSeriesEval p w (hR'_sub hw)).deriv.differentiableAt)
        (fun w hw ↦ ?_) hα_mem hξ_mem).trans
        (mul_le_mul_of_nonneg_left hξα_le (seriesDerivBound_pos 2 hR'0 hR'1).le)
      rw [show deriv (deriv (littlewoodSeriesEval p)) w =
        iteratedDeriv 2 (littlewoodSeriesEval p) w by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact norm_iteratedDeriv_littlewoodSeriesEval_le 2 p hR'0 hR'1 hw
  have hηD_le_up : seriesDerivBound 2 R' * ‖β - α_n n‖ +
      ‖deriv (littlewoodPolyEval n p) (α_n n) - deriv (littlewoodSeriesEval p) α‖ ≤ ηD_up n :=
    add_le_add (mul_le_mul_of_nonneg_left hβξ_le (seriesDerivBound_pos 2 hR'0 hR'1).le) hderiv_ξ_A
  have hmain := norm_magnifyMap_add_div_le hR'0 hR'1 hκ hακ hξ_ne hξ_mem hα_mem hβ_mem hPn0 hGβ
    (hηD_le_up.trans hηD_small.le)
  have hquot_le : ‖β - α_n n‖ / ‖α_n n‖ ≤ 4 * δ_βξ n :=
    (div_le_div₀ (by positivity) hβξ_le (by norm_num) hξ_quarter).trans_eq (by ring)
  have hpow_le : (n + 1 : ℝ) * (‖β - α_n n‖ / ‖α_n n‖) *
      Real.exp ((n + 1 : ℝ) * (‖β - α_n n‖ / ‖α_n n‖)) ≤
      ((n + 1 : ℝ) * (4 * δ_βξ n)) * Real.exp ((n + 1 : ℝ) * (4 * δ_βξ n)) := by
    have hmul_le : (n + 1 : ℝ) * (‖β - α_n n‖ / ‖α_n n‖) ≤ (n + 1 : ℝ) * (4 * δ_βξ n) :=
      mul_le_mul_of_nonneg_left hquot_le (by positivity)
    exact mul_le_mul hmul_le (Real.exp_le_exp.mpr hmul_le) (Real.exp_pos _).le (by positivity)
  refine (hmain.trans (add_le_add (add_le_add ?_ ?_) ?_)).trans_lt htotal_lt
  · exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβα_le (seriesDerivBound_pos 1 hR'0 hR'1).le) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hηD_le_up (by positivity)) (by positivity)

private theorem hausdorffEDist_ne_top_and_hausdorffDist_le {s t : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (H1 : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) (H2 : ∀ x ∈ t, ∃ y ∈ s, dist x y ≤ r) :
    Metric.hausdorffEDist s t ≠ ⊤ ∧ Metric.hausdorffDist s t ≤ r := by
  have hed : Metric.hausdorffEDist s t ≤ ENNReal.ofReal r :=
    Metric.hausdorffEDist_le_of_mem_edist
      (fun x hx ↦ let ⟨y, hy, hxy⟩ := H1 x hx
        ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩)
      (fun x hx ↦ let ⟨y, hy, hxy⟩ := H2 x hx
        ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed,
    Metric.hausdorffDist_le_of_mem_dist hr H1 H2⟩

/-- Local Hausdorff convergence of magnified Littlewood extension roots to rescaled dragon curves:
for any compact $K \subset \mathbb{D}$ and $\kappa > 0$, there exists $r_0 > 0$ such that for every
$\kappa$-good Littlewood series $P$ and every root $\alpha \in K$ of $P$, there exists a sequence of
prefix roots $\alpha_n \in \mathbb{D}$ of $P_n$ (with $\alpha_n \in K$ eventually whenever
$\alpha \in \mathrm{interior}(K)$) converging to $\alpha$ such that the local extension root set
$R(P_n) \cap \mathbb{D}(\alpha, r_0)$ is eventually nonempty and its magnified image
$T_{n,\alpha_n}(R(P_n) \cap \mathbb{D}(\alpha, r_0))$ has finite extended Hausdorff distance to and
converges in Hausdorff distance to $\mathcal{D}_\alpha = P'(\alpha)^{-1} D_\alpha$. -/
theorem tendsto_hausdorffDist_magnifyMap_local_roots {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ (p : ℕ → Bool), IsKappaGood K κ p →
      ∀ {α : ℂ} (hαK : α ∈ K),
      littlewoodSeriesEval p α = 0 →
      ∃ (α_n : ℕ → ℂ),
        (∀ᶠ n in atTop, α_n n ∈ Metric.ball (0 : ℂ) 1 ∧ littlewoodPolyEval n p (α_n n) = 0) ∧
        (α ∈ interior K → ∀ᶠ n in atTop, α_n n ∈ K) ∧
        Tendsto α_n atTop (𝓝 α) ∧
        (∀ᶠ n in atTop, (extensionRootSet n p ∩ Metric.ball α r₀).Nonempty ∧
          Metric.hausdorffEDist
            (magnifyMap n (α_n n) '' (extensionRootSet n p ∩ Metric.ball α r₀))
            (scaledDragonCurve p (α := α) (by simpa [Metric.mem_ball] using hKD hαK) : Set ℂ) ≠
              ⊤) ∧
        Tendsto (fun n ↦ Metric.hausdorffDist
          (magnifyMap n (α_n n) '' (extensionRootSet n p ∩ Metric.ball α r₀))
          (scaledDragonCurve p (α := α) (by simpa [Metric.mem_ball] using hKD hαK) : Set ℂ))
          atTop (𝓝 0) := by
  obtain ⟨r₁, hr₁, N₁, hstrong⟩ := exists_unique_extension_root_near_strong hK hKD hκ
  obtain ⟨r₂, hr₂, hunif⟩ := tendsto_magnifyMap_extension_root_uniform hK hKD hκ
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  obtain ⟨C₀, hC₀_pos, hprefix⟩ := exists_prefix_root_dist_le hK hKD
  refine ⟨r₀, hr₀, fun p hp {α} hαK hα0 ↦ ?_⟩
  have hακ : κ ≤ ‖deriv (littlewoodSeriesEval p) α‖ := hp α hαK hα0
  have hα1 : ‖α‖ < 1 := by simpa [Metric.mem_ball] using hKD hαK
  have hex := hprefix hκ p hαK hα0 hακ
  let P_pred (n : ℕ) (z : ℂ) : Prop :=
    z ∈ Metric.ball (0 : ℂ) 1 ∧
      littlewoodPolyEval n p z = 0 ∧ ‖z - α‖ ≤ C₀ * κ⁻¹ * ‖α‖ ^ (n + 1)
  classical
  let α_n : ℕ → ℂ := fun n ↦ if h : ∃ z, P_pred n z then Classical.choose h else α
  have hα_n_ev : ∀ᶠ n in atTop, P_pred n (α_n n) := by
    filter_upwards [hex] with n ⟨z, hzD, hz0, hzdist⟩
    have hex_n : ∃ w, P_pred n w := ⟨z, hzD, hz0, hzdist⟩
    simpa [α_n, hex_n] using Classical.choose_spec hex_n
  have hα_n_zero : ∀ᶠ n in atTop,
      α_n n ∈ Metric.ball (0 : ℂ) 1 ∧ littlewoodPolyEval n p (α_n n) = 0 :=
    hα_n_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  have hα_n_dist : ∀ᶠ n in atTop, ‖α_n n - α‖ ≤ (C₀ * κ⁻¹) * ‖α‖ ^ (n + 1) :=
    hα_n_ev.mono fun _ h ↦ h.2.2
  have hα_n_tendsto : Tendsto α_n atTop (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun n : ℕ ↦ ‖α‖ ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα1).comp (tendsto_add_atTop_nat 1)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hα_n_dist
      (by simpa using hpow.const_mul (C₀ * κ⁻¹))
  have hα_n_int : α ∈ interior K → ∀ᶠ n in atTop, α_n n ∈ K := fun hα_int ↦
    hα_n_tendsto.eventually (mem_nhds_iff.mpr ⟨interior K, interior_subset, isOpen_interior,
      hα_int⟩)
  have htend_qα : Tendsto (fun n : ℕ ↦ (‖α‖ * Real.exp (1 - ‖α‖)) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (norm_nonneg α) (Real.exp_pos _).le) (mul_exp_one_sub_lt_one hα1)).comp
      (tendsto_add_atTop_nat 1)
  have h_all : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop,
      (extensionRootSet n p ∩ Metric.ball α r₀).Nonempty ∧
        Metric.hausdorffEDist
          (magnifyMap n (α_n n) '' (extensionRootSet n p ∩ Metric.ball α r₀))
          (scaledDragonCurve p hα1 : Set ℂ) ≠ ⊤ ∧
        Metric.hausdorffDist
          (magnifyMap n (α_n n) '' (extensionRootSet n p ∩ Metric.ball α r₀))
          (scaledDragonCurve p hα1 : Set ℂ) < ε := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [eventually_ge_atTop N₁, (tendsto_order.mp htend_qα).2 r₀ hr₀,
      hunif p hp hαK hα0 α_n (hα_n_zero.mono fun _ h ↦ h.2) ⟨C₀ * κ⁻¹, by positivity, hα_n_dist⟩
        (ε / 2) hε2] with n hn hq_r0 hclose
    have hcb_D : Metric.closedBall α r₁ ⊆ Metric.ball (0 : ℂ) 1 := (hstrong n hn p hαK hα0 hακ).1
    have H1 : ∀ x ∈ magnifyMap n (α_n n) '' (extensionRootSet n p ∩ Metric.ball α r₀),
        ∃ y ∈ (scaledDragonCurve p hα1 : Set ℂ), dist x y ≤ ε / 2 := by
      rintro x ⟨β, ⟨⟨_, f, hGβ⟩, hβr0⟩, rfl⟩
      refine ⟨(deriv (littlewoodSeriesEval p) α)⁻¹ *
        littlewoodSeriesEval (fun k ↦ !(f k)) α, ?_, ?_⟩
      · rw [coe_scaledDragonCurve_eq]; exact ⟨fun k ↦ !(f k), rfl⟩
      · rw [dist_eq_norm, littlewoodSeriesEval_not, show magnifyMap n (α_n n) β -
            (deriv (littlewoodSeriesEval p) α)⁻¹ * (-littlewoodSeriesEval f α) =
            magnifyMap n (α_n n) β +
              littlewoodSeriesEval f α / deriv (littlewoodSeriesEval p) α by
          rw [div_eq_mul_inv]; ring]
        exact (hclose f β (ball_subset_ball (min_le_right r₁ r₂) hβr0) hGβ).le
    have H2 : ∀ y ∈ (scaledDragonCurve p hα1 : Set ℂ),
        ∃ x ∈ magnifyMap n (α_n n) '' (extensionRootSet n p ∩ Metric.ball α r₀),
          dist y x ≤ ε / 2 := by
      intro y hy
      rw [coe_scaledDragonCurve_eq] at hy
      obtain ⟨g, rfl⟩ := hy
      let f : ℕ → Bool := fun k ↦ !(g k)
      obtain ⟨⟨β, hβr1, hGβ, hβdist⟩, _⟩ := (hstrong n hn p hαK hα0 hακ).2 f
      have hβr0 : β ∈ Metric.ball α r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hβdist.trans_lt hq_r0
      refine ⟨magnifyMap n (α_n n) β,
        ⟨β, ⟨⟨hcb_D (ball_subset_closedBall hβr1), f, hGβ⟩, hβr0⟩, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_norm, show magnifyMap n (α_n n) β -
          (deriv (littlewoodSeriesEval p) α)⁻¹ * littlewoodSeriesEval g α =
          magnifyMap n (α_n n) β +
            littlewoodSeriesEval f α / deriv (littlewoodSeriesEval p) α by
        rw [littlewoodSeriesEval_not g, div_eq_mul_inv]; ring]
      exact (hclose f β (ball_subset_ball (min_le_right r₁ r₂) hβr0) hGβ).le
    have hy₀ : (deriv (littlewoodSeriesEval p) α)⁻¹ *
        littlewoodSeriesEval (fun _ ↦ false) α ∈ (scaledDragonCurve p hα1 : Set ℂ) := by
      rw [coe_scaledDragonCurve_eq]; exact ⟨fun _ ↦ false, rfl⟩
    obtain ⟨_, ⟨β₀, hβ₀, _⟩, _⟩ := H2 _ hy₀
    obtain ⟨hed, hhd⟩ := hausdorffEDist_ne_top_and_hausdorffDist_le hε2.le H1 H2
    exact ⟨⟨β₀, hβ₀⟩, hed, by linarith⟩
  refine ⟨α_n, hα_n_zero, hα_n_int, hα_n_tendsto,
    (h_all zero_lt_one).mono fun _ h ↦ ⟨h.1, h.2.1⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [h_all hε] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact hn.2.2

/-- Uniform finite-degree local dragon curve approximation: given compact $K \subset \mathbb{D}$ and
$\kappa > 0$, there exists $r_0 > 0$ depending only on $(K, \kappa)$ such that for every
$\varepsilon > 0$ there exists $n_0 \in \mathbb{N}$ such that for all $n \ge n_0$, every degree-$n$
Littlewood polynomial $P_n$ with root $\alpha_n \in K$ satisfying $|P_n'(\alpha_n)| \ge \kappa$ has
nonempty local extension root set $R(P_n) \cap \mathbb{D}(\alpha_n, r_0)$ whose magnified image has
finite extended Hausdorff distance and satisfies
$d_{\mathrm{H}}(T_{n,\alpha_n}(R(P_n) \cap \mathbb{D}(\alpha_n, r_0)), P_n'(\alpha_n)^{-1}
D_{\alpha_n}) \le \varepsilon$. -/
theorem hausdorffDist_magnifyMap_local_roots_uniform_finite_degree {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ {ε : ℝ}, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (p : ℕ → Bool) {α_n : ℂ}
      (hα_nK : α_n ∈ K),
      littlewoodPolyEval n p α_n = 0 → κ ≤ ‖deriv (littlewoodPolyEval n p) α_n‖ →
      (extensionRootSet n p ∩ Metric.ball α_n r₀).Nonempty ∧
        Metric.hausdorffEDist
          (magnifyMap n α_n '' (extensionRootSet n p ∩ Metric.ball α_n r₀))
          ((fun w ↦ (deriv (littlewoodPolyEval n p) α_n)⁻¹ * w) ''
            (dragonCurve (α := α_n) (by simpa [Metric.mem_ball] using hKD hα_nK) :
              Set ℂ)) ≠ ⊤ ∧
        Metric.hausdorffDist
          (magnifyMap n α_n '' (extensionRootSet n p ∩ Metric.ball α_n r₀))
          ((fun w ↦ (deriv (littlewoodPolyEval n p) α_n)⁻¹ * w) ''
            (dragonCurve (α := α_n) (by simpa [Metric.mem_ball] using hKD hα_nK) :
              Set ℂ)) ≤ ε := by
  obtain ⟨R, hRhalf, hR1, hKR⟩ := exists_radius_of_isCompact_subset_unitBall hK hKD
  let R' := midRadius R
  have hR'0 : 0 ≤ R' := midRadius_nonneg hRhalf
  have hR'1 : R' < 1 := midRadius_lt_one hR1
  have hR'_sub : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR'1
  have hr₀_pos : 0 < localRoucheRadius R κ := localRoucheRadius_pos hRhalf hR1 hκ
  obtain ⟨N₀, hmaster⟩ := rouche_extension_master hRhalf hR1 hκ
  let q := R * Real.exp (1 - R)
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hq1 : q < 1 := mul_exp_one_sub_lt_one hR1
  have htend_q : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
  have htend_nq : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (2 * q ^ (n + 1))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (n + 1 : ℝ) * (2 * q ^ (n + 1))) =
        fun n : ℕ ↦ 2 * ((n + 1 : ℝ) * q ^ (n + 1)) := by funext n; ring
    rw [heq]
    simpa using (tendsto_succ_mul_pow_succ_of_lt_one hq0 hq1).const_mul 2
  have htend_pow : Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℝ) * (2 * q ^ (n + 1))) *
        Real.exp ((n + 1 : ℝ) * (2 * q ^ (n + 1)))) atTop (𝓝 0) := by
    simpa using htend_nq.mul ((Real.continuous_exp.tendsto 0).comp htend_nq)
  let ηD_up : ℕ → ℝ := fun n ↦ seriesDerivBound 2 R' * q ^ (n + 1)
  have htend_ηD : Tendsto ηD_up atTop (𝓝 0) := by
    simpa [ηD_up] using htend_q.const_mul (seriesDerivBound 2 R')
  let total_up : ℕ → ℝ := fun n ↦
    (((n + 1 : ℝ) * (2 * q ^ (n + 1))) * Real.exp ((n + 1 : ℝ) * (2 * q ^ (n + 1)))) *
        ((1 - R')⁻¹ * (κ / 2)⁻¹) +
      (seriesDerivBound 1 R' * q ^ (n + 1)) * (κ / 2)⁻¹ +
      (1 - R')⁻¹ * (ηD_up n / ((κ / 2) * κ))
  have htend_total : Tendsto total_up atTop (𝓝 0) := by
    simpa [total_up] using ((htend_pow.mul_const ((1 - R')⁻¹ * (κ / 2)⁻¹)).add
      ((htend_q.const_mul (seriesDerivBound 1 R')).mul_const (κ / 2)⁻¹)).add
      ((htend_ηD.div_const ((κ / 2) * κ)).const_mul (1 - R')⁻¹)
  refine ⟨localRoucheRadius R κ, hr₀_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop N₀).and
      (((tendsto_order.mp htend_ηD).2 (κ / 2) (half_pos hκ)).and
        ((tendsto_order.mp htend_total).2 ε hε))
  refine ⟨n₀, fun n hn p {α_n} hα_nK hPn0 hPnκ ↦ ?_⟩
  obtain ⟨hn_N0, hηD_lt, htotal_lt⟩ := hn₀ n hn
  have hα_nD : α_n ∈ Metric.ball (0 : ℂ) 1 := hKD hα_nK
  have hα_n1 : ‖α_n‖ < 1 := by simpa [Metric.mem_ball] using hα_nD
  have hα_n_ann : 1 / 2 ≤ ‖α_n‖ ∧ ‖α_n‖ < 1 :=
    littlewoodSeriesRoots_subset_annulus
      (littlewoodPolyRoots_subset_littlewoodSeriesRoots n ⟨hα_nD, p, hPn0⟩)
  have hα_nR : ‖α_n‖ ≤ R := by simpa [Metric.mem_closedBall] using hKR hα_nK
  have hα_n_ne : α_n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hα_n_ann; linarith
  have hcb_sub := closedBall_localRoucheRadius_subset (κ := κ) hR1 hα_nR
  have hα_n_mem : α_n ∈ Metric.closedBall (0 : ℂ) R' := hcb_sub (mem_closedBall_self hr₀_pos.le)
  have hroot : ∀ f : ℕ → Bool,
      (∃ β ∈ Metric.ball α_n (localRoucheRadius R κ), littlewoodExtensionEval n p f β = 0 ∧
        ‖α_n - β‖ ≤ (‖α_n‖ * Real.exp (1 - ‖α_n‖)) ^ (n + 1)) ∧
      (∀ β₁ ∈ Metric.ball α_n (localRoucheRadius R κ),
        ∀ β₂ ∈ Metric.ball α_n (localRoucheRadius R κ),
        littlewoodExtensionEval n p f β₁ = 0 →
        littlewoodExtensionEval n p f β₂ = 0 → β₁ = β₂) := fun f ↦
    hmaster n hn_N0 (F := littlewoodPolyEval n p) (G := littlewoodExtensionEval n p f)
      hα_n_ann.1 hα_nR ((analyticOnNhd_littlewoodPolyEval n p).mono (subset_univ _))
      (fun w hw ↦ norm_iteratedDeriv_littlewoodPolyEval_le 2 n p hR'0 hR'1 hw) hPn0 hPnκ
      ((analyticOnNhd_littlewoodExtensionEval n p f).mono (hcb_sub.trans hR'_sub))
      (fun z hz ↦ by
        have hzR' : ‖z‖ ≤ midRadius R := by simpa [Metric.mem_closedBall] using hcb_sub hz
        have h1 := norm_littlewoodExtensionEval_sub_poly_le n p f (hzR'.trans_lt hR'1)
        have hinv : (1 - ‖z‖)⁻¹ ≤ (1 - midRadius R)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        nlinarith [pow_nonneg (norm_nonneg z) (n + 1),
          inv_nonneg.mpr (sub_nonneg.mpr hR'1.le)])
  have hclose : ∀ f : ℕ → Bool, ∀ β ∈ Metric.ball α_n (localRoucheRadius R κ),
      littlewoodExtensionEval n p f β = 0 →
      ‖magnifyMap n α_n β +
        littlewoodSeriesEval f α_n / deriv (littlewoodPolyEval n p) α_n‖ ≤ ε := by
    intro f β hβr0 hGβ
    obtain ⟨⟨β₀, hβ₀r0, hGβ₀, hβ₀dist⟩, huniq⟩ := hroot f
    have hβ_eq : β = β₀ := huniq β hβr0 β₀ hβ₀r0 hGβ hGβ₀
    have hβα_le : ‖β - α_n‖ ≤ q ^ (n + 1) := by
      rw [hβ_eq, norm_sub_rev]
      exact hβ₀dist.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg α_n) (Real.exp_pos _).le)
        (mul_exp_one_sub_le (norm_nonneg α_n) hα_nR hR1) _)
    have hβ_mem : β ∈ Metric.closedBall (0 : ℂ) R' := hcb_sub (ball_subset_closedBall hβr0)
    have hηD_le : seriesDerivBound 2 R' * ‖β - α_n‖ +
        ‖deriv (littlewoodPolyEval n p) α_n - deriv (littlewoodPolyEval n p) α_n‖ ≤ ηD_up n := by
      rw [sub_self, norm_zero, add_zero]
      exact mul_le_mul_of_nonneg_left hβα_le (seriesDerivBound_pos 2 hR'0 hR'1).le
    have hmain := norm_magnifyMap_add_div_le hR'0 hR'1 hκ hPnκ hα_n_ne hα_n_mem hα_n_mem hβ_mem
      hPn0 hGβ (hηD_le.trans hηD_lt.le)
    have hquot_le : ‖β - α_n‖ / ‖α_n‖ ≤ 2 * q ^ (n + 1) :=
      (div_le_div₀ (by positivity) hβα_le (by norm_num) hα_n_ann.1).trans_eq (by ring)
    have hpow_le : (n + 1 : ℝ) * (‖β - α_n‖ / ‖α_n‖) *
        Real.exp ((n + 1 : ℝ) * (‖β - α_n‖ / ‖α_n‖)) ≤
        ((n + 1 : ℝ) * (2 * q ^ (n + 1))) * Real.exp ((n + 1 : ℝ) * (2 * q ^ (n + 1))) := by
      have hmul_le : (n + 1 : ℝ) * (‖β - α_n‖ / ‖α_n‖) ≤ (n + 1 : ℝ) * (2 * q ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hquot_le (by positivity)
      exact mul_le_mul hmul_le (Real.exp_le_exp.mpr hmul_le) (Real.exp_pos _).le (by positivity)
    refine (hmain.trans (add_le_add (add_le_add ?_ ?_) ?_)).trans htotal_lt.le
    · exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hβα_le (seriesDerivBound_pos 1 hR'0 hR'1).le) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hηD_le (by positivity)) (by positivity)
  have H1 : ∀ x ∈ magnifyMap n α_n '' (extensionRootSet n p ∩ Metric.ball α_n
      (localRoucheRadius R κ)),
      ∃ y ∈ (fun w ↦ (deriv (littlewoodPolyEval n p) α_n)⁻¹ * w) '' (dragonCurve hα_n1 : Set ℂ),
        dist x y ≤ ε := by
    rintro x ⟨β, ⟨⟨_, f, hGβ⟩, hβr0⟩, rfl⟩
    refine ⟨(deriv (littlewoodPolyEval n p) α_n)⁻¹ *
      littlewoodSeriesEval (fun k ↦ !(f k)) α_n, ⟨_, ?_, rfl⟩, ?_⟩
    · rw [coe_dragonCurve_eq_range_littlewoodSeriesEval]; exact ⟨fun k ↦ !(f k), rfl⟩
    · rw [dist_eq_norm, littlewoodSeriesEval_not, show magnifyMap n α_n β -
          (deriv (littlewoodPolyEval n p) α_n)⁻¹ * (-littlewoodSeriesEval f α_n) =
          magnifyMap n α_n β +
            littlewoodSeriesEval f α_n / deriv (littlewoodPolyEval n p) α_n by
        rw [div_eq_mul_inv]; ring]
      exact hclose f β hβr0 hGβ
  have H2 : ∀ y ∈ (fun w ↦ (deriv (littlewoodPolyEval n p) α_n)⁻¹ * w) ''
      (dragonCurve hα_n1 : Set ℂ),
      ∃ x ∈ magnifyMap n α_n '' (extensionRootSet n p ∩ Metric.ball α_n (localRoucheRadius R κ)),
        dist y x ≤ ε := by
    rintro y ⟨w, hw, rfl⟩
    rw [coe_dragonCurve_eq_range_littlewoodSeriesEval] at hw
    obtain ⟨g, rfl⟩ := hw
    let f : ℕ → Bool := fun k ↦ !(g k)
    obtain ⟨⟨β, hβr0, hGβ, _⟩, _⟩ := hroot f
    refine ⟨magnifyMap n α_n β,
      ⟨β, ⟨⟨hR'_sub (hcb_sub (ball_subset_closedBall hβr0)), f, hGβ⟩, hβr0⟩, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, show magnifyMap n α_n β -
        (deriv (littlewoodPolyEval n p) α_n)⁻¹ * littlewoodSeriesEval g α_n =
        magnifyMap n α_n β +
          littlewoodSeriesEval f α_n / deriv (littlewoodPolyEval n p) α_n by
      rw [littlewoodSeriesEval_not g, div_eq_mul_inv]; ring]
    exact hclose f β hβr0 hGβ
  have hy₀ : (deriv (littlewoodPolyEval n p) α_n)⁻¹ *
      littlewoodSeriesEval (fun _ ↦ false) α_n ∈
      (fun w ↦ (deriv (littlewoodPolyEval n p) α_n)⁻¹ * w) '' (dragonCurve hα_n1 : Set ℂ) :=
    ⟨_, by rw [coe_dragonCurve_eq_range_littlewoodSeriesEval]; exact ⟨fun _ ↦ false, rfl⟩, rfl⟩
  obtain ⟨_, ⟨β₀, hβ₀, _⟩, _⟩ := H2 _ hy₀
  exact ⟨⟨β₀, hβ₀⟩, hausdorffEDist_ne_top_and_hausdorffDist_le hε.le H1 H2⟩

end Papers.arxiv_2606_25440
