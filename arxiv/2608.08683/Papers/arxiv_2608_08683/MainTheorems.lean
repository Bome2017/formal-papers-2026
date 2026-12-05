module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08683.LowerBound
public import Papers.arxiv_2608_08683.OscillatoryBound
public import Papers.arxiv_2608_08683.TripleSumRegionII

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Sharp $L^2$ Estimates, Newton Distance Identity, and Concrete Specializations

This module combines the dyadic operator-norm decomposition (`DyadicLocalization`), the size and
oscillatory dyadic bounds (`DyadicLocalization`, `OscillatoryBound`), the discrete triple-sum
asymptotics (`TripleSumRegions`, `TripleSumRegionII`), and the Knapp-type lower bound
(`LowerBound`) to establish the main results and geometric remarks of Cho--Lee--Yang
(`arXiv:2608.08683`):

1. Homogeneous dilation identity $\Phi(rx, ry, rt) = r^k \Phi(x, y, t)$ (`binomialPhase_homog`).
2. Sharp $L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)$ upper bound (`upperBound_main_C2`,
   `upperBound_main`, `upperBound_main_exists_lam0`) and size-dominated simplification for
   $k < 2 k_P$ (`upperBound_of_lt_two_mul`).
3. Geometric characterization of $\rho_* = \frac{1}{2 d_{\mathcal{N}}}$ in terms of the Newton
   polyhedron and Newton distance of $\Phi$ (`binomialNewtonPolyhedron`, `binomialNewtonDist`,
   `rhoStar_eq_inv_two_mul_binomialNewtonDist`).
4. Combined two-sided sharp $L^2$ bounds (`sharp_L2_bounds`) and the cubic $(k, k_P, k_Q) =
   (3, 1, 2)$ specialization recovering $\rho_* = 3/8$ with zero logarithmic loss
   (`cubic_3_1_2_sharp_L2_bounds`).
5. Concrete smooth compactly supported witness `unitCubeBumpAmp` jointly inhabiting all hypotheses
   across non-borderline, critical $(1.5)$, critical $(1.6)$, and $k < 2 k_P$ regimes.

## Main declarations

* `Papers.arxiv_2608_08683.binomialPhase_homog`: degree-$k$ homogeneity of `binomialPhase`.
* `Papers.arxiv_2608_08683.upperBound_main_C2`, `Papers.arxiv_2608_08683.upperBound_main`,
  `Papers.arxiv_2608_08683.upperBound_main_exists_lam0`: sharp $L^2$ upper bound
  $\|T_\lambda\|_{2 \to 2} \le C \lambda^{-\rho_*} (\log \lambda)^\gamma$.
* `Papers.arxiv_2608_08683.binomialNewtonPolyhedron`,
  `Papers.arxiv_2608_08683.binomialNewtonDist`,
  `Papers.arxiv_2608_08683.rhoStar_eq_inv_two_mul_binomialNewtonDist`: Newton polyhedron, Newton
  distance $d_{\mathcal{N}}$, and geometric identity $\rho_* = \frac{1}{2 d_{\mathcal{N}}}$.
* `Papers.arxiv_2608_08683.sharp_L2_bounds`,
  `Papers.arxiv_2608_08683.cubic_3_1_2_sharp_L2_bounds`: two-sided sharp $L^2$ estimates and
  cubic $(3, 1, 2)$ specialization.
* `Papers.arxiv_2608_08683.unitCubeBumpAmp`,
  `Papers.arxiv_2608_08683.joint_witness_all_regimes`: smooth intended-domain amplitude witness
  verifying non-vacuity across all parameter regimes.

## Source correspondence

* `L2-estimate.tex`:
  * Homogeneity display (lines 205--207): `binomialPhase_homog`.
  * `\label{thm:main}`, `\label{eq:upperbound_main}`, `\label{eq:gamma_def}` (lines 277--295,
    810--816): `upperBound_main_C2`, `upperBound_main`, `upperBound_main_exists_lam0`,
    `upperBound_of_lt_two_mul`.
  * Newton distance remark (lines 300--309): `binomialNewtonPolyhedron`, `binomialNewtonDist`,
    `diag_mem_binomialNewtonPolyhedron_iff`, `rhoStar_eq_inv_two_mul_binomialNewtonDist`.
  * `\label{thm:lbound}`, `\label{eq:lowerbound_main}` combined with `\label{thm:main}`
    (lines 341--352): `sharp_L2_bounds`.
  * Cubic $(3, 1, 2)$ remark (lines 356--374): `binomialPhase_cubic_3_1_2`,
    `cubic_3_1_2_sharp_L2_bounds`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_08683

/-! ### Homogeneity and Compact-Support Helper -/

section Homogeneity

/-- Degree-$k$ homogeneity of the binomial phase:
$\Phi(rx, ry, rt) = r^k \Phi(x, y, t)$ whenever $k_P < k_Q < k$. -/
theorem binomialPhase_homog {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k)
    (r x y t : ℝ) :
    binomialPhase k kP kQ (r * x) (r * y) (r * t) =
      r ^ k * binomialPhase k kP kQ x y t := by
  have hPk : kP ≤ k := (hPQ.trans hQk).le
  have hQk_le : kQ ≤ k := hQk.le
  rw [binomialPhase_def, binomialPhase_def, mul_pow, mul_pow, mul_pow, mul_pow]
  have h1 : r ^ (k - kP) * x ^ (k - kP) * (r ^ kP * t ^ kP) =
      r ^ k * (x ^ (k - kP) * t ^ kP) := by
    calc r ^ (k - kP) * x ^ (k - kP) * (r ^ kP * t ^ kP)
        = (r ^ (k - kP) * r ^ kP) * (x ^ (k - kP) * t ^ kP) := by ring
      _ = r ^ k * (x ^ (k - kP) * t ^ kP) := by rw [← pow_add, Nat.sub_add_cancel hPk]
  have h2 : r ^ (k - kQ) * y ^ (k - kQ) * (r ^ kQ * t ^ kQ) =
      r ^ k * (y ^ (k - kQ) * t ^ kQ) := by
    calc r ^ (k - kQ) * y ^ (k - kQ) * (r ^ kQ * t ^ kQ)
        = (r ^ (k - kQ) * r ^ kQ) * (y ^ (k - kQ) * t ^ kQ) := by ring
      _ = r ^ k * (y ^ (k - kQ) * t ^ kQ) := by rw [← pow_add, Nat.sub_add_cancel hQk_le]
  rw [h1, h2, mul_add]

/-- Any function whose topological support is contained in $[-1, 1]^3$ has compact support. -/
lemma hasCompactSupport_of_tsupport_unitCube {a : ℝ × ℝ × ℝ → ℂ}
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :
    HasCompactSupport a :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))))
    ((subset_tsupport a).trans hsupp)

end Homogeneity

/-! ### Sharp $L^2$ Upper Bound -/

section UpperBound

/-- Sharp $L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)$ upper bound for $C^2$ amplitudes supported in
$[-1, 1]^3$: for $k \ge 3$ and $1 \le k_P < k_Q < k$, there exists $C > 0$ such that
$\|T_\lambda\|_{2 \to 2} \le C \lambda^{-\rho_*} (\log \lambda)^\gamma$ for all
$\lambda \ge 2$. -/
theorem upperBound_main_C2 {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :
    ∃ C > 0, ∀ lam ≥ 2,
      ‖binomialOscOp k kP kQ a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ≤
        C * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
  obtain ⟨C_sz, hC_sz_pos, hC_sz⟩ := norm_dyadicOscOp_le_size k kP kQ ha.continuous
  obtain ⟨C_osc, hC_osc_pos, hC_osc⟩ := norm_dyadicOscOp_le_osc hkP hPQ hQk ha
  obtain ⟨C_sum, hC_sum_pos, hC_sum⟩ := tripleSum_bound hk hkP hPQ hQk
  set C₁ : ℝ := max C_sz C_osc
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_sz_pos (le_max_left _ _)
  refine ⟨C₁ * C_sum, mul_pos hC₁_pos hC_sum_pos, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  have hpiece : ∀ p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
      ‖dyadicOscOp k kP kQ a lam ha.continuous p.1.1 p.2.1.1 p.2.2.1‖ ≤
        C₁ * dyadicMin k kP kQ lam p.1.1 p.2.1.1 p.2.2.1 := by
    intro p
    have hℓ1 : p.1.1 ≤ 1 := p.1.2.trans zero_le_one
    have hm1 : p.2.1.1 ≤ 1 := p.2.1.2.trans zero_le_one
    have hn1 : p.2.2.1 ≤ 1 := p.2.2.2.trans zero_le_one
    have hA : ‖dyadicOscOp k kP kQ a lam ha.continuous p.1.1 p.2.1.1 p.2.2.1‖ ≤
        C₁ * dyadicA p.1.1 p.2.1.1 p.2.2.1 :=
      (hC_sz lam hℓ1 hm1 hn1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (dyadicA_pos _ _ _).le)
    have hBC_nn : 0 ≤ min (dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1)
        (dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) :=
      le_min (dyadicB_pos k kP hlam0 _ _ _).le (dyadicC_pos k kQ hlam0 _ _ _).le
    have hBC : ‖dyadicOscOp k kP kQ a lam ha.continuous p.1.1 p.2.1.1 p.2.2.1‖ ≤
        C₁ * min (dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1)
          (dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) :=
      (hC_osc hlam0 hℓ1 hm1 hn1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hBC_nn)
    rw [dyadicMin_def, mul_min_of_nonneg _ _ hC₁_pos.le]
    exact le_min hA hBC
  have htsum :
      (∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        ‖dyadicOscOp k kP kQ a lam ha.continuous p.1.1 p.2.1.1 p.2.2.1‖) ≤
      C₁ * tripleSum k kP kQ lam := by
    rw [tripleSum_def, ← tsum_mul_left]
    exact tsum_le_of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpiece
      ((summable_dyadicMin k kP kQ hlam0).mul_left C₁)
  calc ‖binomialOscOp k kP kQ a lam ha.continuous (hasCompactSupport_of_tsupport_unitCube hsupp)‖
      ≤ ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
          ‖dyadicOscOp k kP kQ a lam ha.continuous p.1.1 p.2.1.1 p.2.2.1‖ :=
        norm_binomialOscOp_le_tsum_le_zero k kP kQ lam ha.continuous hsupp
    _ ≤ C₁ * tripleSum k kP kQ lam := htsum
    _ ≤ C₁ * (C_sum * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ)) :=
        mul_le_mul_of_nonneg_left (hC_sum lam hlam) hC₁_pos.le
    _ = C₁ * C_sum * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
        ring

/-- **Main sharp $L^2$ upper bound**: for $k \ge 3$, $1 \le k_P < k_Q < k$, and smooth
$a \in C_c^\infty(\mathbb{R}^3; \mathbb{C})$ supported in $[-1, 1]^3$, there exists $C > 0$ such
that
\[
  \|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)}
  \le C\,\lambda^{-\rho_*}\,(\log \lambda)^\gamma
\]
for all $\lambda \ge 2$. -/
theorem upperBound_main {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :
    ∃ C > 0, ∀ lam ≥ 2,
      ‖binomialOscOp k kP kQ a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ≤
        C * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by simp)
  exact upperBound_main_C2 hk hkP hPQ hQk ha2 hsupp

/-- Asymptotic $\lambda \gg 1$ formulation of `upperBound_main`: there exist $C > 0$ and
$\lambda_0 \ge 2$ such that $\|T_\lambda\|_{2 \to 2} \le C \lambda^{-\rho_*} (\log \lambda)^\gamma$
for all $\lambda \ge \lambda_0$. -/
theorem upperBound_main_exists_lam0 {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :
    ∃ C > 0, ∃ lam0 ≥ 2, ∀ lam ≥ lam0,
      ‖binomialOscOp k kP kQ a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ≤
        C * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_main hk hkP hPQ hQk ha hsupp
  exact ⟨C, hC, 2, le_rfl, hbound⟩

/-- In the strictly size-dominated regime $k < 2 k_P$, the logarithmic exponent vanishes and the
sharp $L^2$ upper bound simplifies to $C \lambda^{-1/(2k_P)}$. -/
theorem upperBound_of_lt_two_mul {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) (hlt : k < 2 * kP)
    {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :
    ∃ C > 0, ∀ lam ≥ 2,
      ‖binomialOscOp k kP kQ a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ≤
        C * lam ^ (-(1 / (2 * (kP : ℝ)))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_main hk hkP hPQ hQk ha hsupp
  have hr : rhoStar k kP kQ = 1 / (2 * (kP : ℝ)) := by
    rw [rhoStar_eq_rho3_of_le_two_mul hkP hPQ hQk hlt.le, rho3_def]
  have hgam : gammaExp k kP kQ = 0 := by
    refine gammaExp_eq_zero_of_ne (Nat.ne_of_lt hlt) ?_
    rintro ⟨_, hA⟩
    exact not_isBorderlineA_of_le_two_mul hPQ hQk hlt.le hA
  refine ⟨C, hC, fun lam hlam ↦ ?_⟩
  have hb := hbound lam hlam
  rwa [hr, hgam, pow_zero, mul_one] at hb

end UpperBound

/-! ### Geometric Interpretation via the Newton Polyhedron and Newton Distance -/

section NewtonDistance

/-- The Newton polyhedron $\mathcal{N}(\Phi) \subseteq \mathbb{R}_{\ge 0}^3$ of the homogeneous
binomial phase $\Phi(x, y, t) = x^{k - k_P} t^{k_P} + y^{k - k_Q} t^{k_Q}$, given by the Minkowski
sum of the convex hull of the exponent vectors $(k - k_P, 0, k_P)$ and $(0, k - k_Q, k_Q)$ with
$\mathbb{R}_{\ge 0}^3$. -/
def binomialNewtonPolyhedron (k kP kQ : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {u | ∃ θ ∈ Set.Icc (0 : ℝ) 1,
    (1 - θ) * ((k : ℝ) - kP) ≤ u.1 ∧
    θ * ((k : ℝ) - kQ) ≤ u.2.1 ∧
    (1 - θ) * (kP : ℝ) + θ * (kQ : ℝ) ≤ u.2.2}

lemma mem_binomialNewtonPolyhedron_iff (k kP kQ : ℕ) (u : ℝ × ℝ × ℝ) :
    u ∈ binomialNewtonPolyhedron k kP kQ ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ) * ((k : ℝ) - kP) ≤ u.1 ∧
        θ * ((k : ℝ) - kQ) ≤ u.2.1 ∧
        (1 - θ) * (kP : ℝ) + θ * (kQ : ℝ) ≤ u.2.2 := by
  rw [binomialNewtonPolyhedron]
  rfl

/-- The Newton distance $d_{\mathcal{N}} = \inf\{d \in \mathbb{R} \mid (d, d, d) \in
\mathcal{N}(\Phi)\}$ where the diagonal ray $\{(d, d, d)\}$ meets $\mathcal{N}(\Phi)$. -/
def binomialNewtonDist (k kP kQ : ℕ) : ℝ :=
  sInf {d : ℝ | (d, d, d) ∈ binomialNewtonPolyhedron k kP kQ}

lemma binomialNewtonDist_def (k kP kQ : ℕ) :
    binomialNewtonDist k kP kQ =
      sInf {d : ℝ | (d, d, d) ∈ binomialNewtonPolyhedron k kP kQ} := by
  rw [binomialNewtonDist]

/-- Characterization of the diagonal ray intersection with $\mathcal{N}(\Phi)$:
$(d, d, d) \in \mathcal{N}(\Phi) \iff \frac{1}{2 \rho_*} \le d$. -/
theorem diag_mem_binomialNewtonPolyhedron_iff {k kP kQ : ℕ} (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) (d : ℝ) :
    (d, d, d) ∈ binomialNewtonPolyhedron k kP kQ ↔
      1 / (2 * rhoStar k kP kQ) ≤ d := by
  have haP : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have haQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hΔ : (0 : ℝ) < (kQ : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ)
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hrStar : 0 < rhoStar k kP kQ := rhoStar_pos hkP hPQ hQk
  rw [mem_binomialNewtonPolyhedron_iff]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, h1, h2, h3⟩
    rw [div_le_iff₀ (by positivity : 0 < 2 * rhoStar k kP kQ)]
    have h1' : 1 - θ ≤ d / ((k : ℝ) - kP) := (le_div_iff₀ haP).mpr h1
    have h2' : θ ≤ d / ((k : ℝ) - kQ) := (le_div_iff₀ haQ).mpr h2
    have h3_lin : (kP : ℝ) + θ * ((kQ : ℝ) - kP) ≤ d := by linarith
    have h3' : θ ≤ (d - kP) / ((kQ : ℝ) - kP) :=
      (le_div_iff₀ hΔ).mpr (by linarith)
    have hr1 : 1 ≤ 2 * rho1 k kP kQ * d := by
      have hsum : 1 ≤ d / ((k : ℝ) - kP) + d / ((k : ℝ) - kQ) := by linarith
      have heq : 2 * rho1 k kP kQ * d = d / ((k : ℝ) - kP) + d / ((k : ℝ) - kQ) := by
        rw [rho1_def]; field_simp
      linarith
    have hr2 : 1 ≤ 2 * rho2 k kP kQ * d := by
      have hsum : 1 ≤ d / ((k : ℝ) - kP) + (d - kP) / ((kQ : ℝ) - kP) := by linarith
      have hmul : ((k : ℝ) - kP) * ((kQ : ℝ) - kP) ≤
          (d / ((k : ℝ) - kP) + (d - kP) / ((kQ : ℝ) - kP)) *
            (((k : ℝ) - kP) * ((kQ : ℝ) - kP)) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsum (mul_pos haP hΔ).le
      have hsimp : (d / ((k : ℝ) - kP) + (d - kP) / ((kQ : ℝ) - kP)) *
          (((k : ℝ) - kP) * ((kQ : ℝ) - kP)) =
          d * ((kQ : ℝ) + k - 2 * kP) - (kP : ℝ) * ((k : ℝ) - kP) := by
        field_simp; ring
      have hprod : (kQ : ℝ) * ((k : ℝ) - kP) ≤ d * ((kQ : ℝ) + k - 2 * kP) := by
        linarith
      rw [rho2_eq k kP kQ hPQ hQk]
      have hdiv : 1 ≤ d * ((kQ : ℝ) + k - 2 * kP) / ((kQ : ℝ) * ((k : ℝ) - kP)) :=
        (one_le_div (mul_pos hkQ0 haP)).mpr hprod
      have heq : 2 * (((kQ : ℝ) + k - 2 * kP) / (2 * (kQ : ℝ) * ((k : ℝ) - kP))) * d =
          d * ((kQ : ℝ) + k - 2 * kP) / ((kQ : ℝ) * ((k : ℝ) - kP)) := by
        field_simp
      linarith
    have hr3 : 1 ≤ 2 * rho3 kP * d := by
      have hkPd : (kP : ℝ) ≤ d := by nlinarith
      rw [rho3_def]
      have heq : 2 * (1 / (2 * (kP : ℝ))) * d = d / (kP : ℝ) := by field_simp
      rw [heq, one_le_div hkP0]
      exact hkPd
    rcases min_choice (rho1 k kP kQ) (min (rho2 k kP kQ) (rho3 kP)) with hmin1 | hmin23
    · rw [rhoStar_def, hmin1]; linarith
    · rw [rhoStar_def, hmin23]
      rcases min_choice (rho2 k kP kQ) (rho3 kP) with hmin2 | hmin3
      · rw [hmin2]; linarith
      · rw [hmin3]; linarith
  · intro hd
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
    have hd_mul' := (div_le_iff₀ (by positivity : 0 < 2 * rhoStar k kP kQ)).mp hd
    have hd_mul : 1 ≤ 2 * rhoStar k kP kQ * d := by linarith
    have hr1 : 1 ≤ 2 * rho1 k kP kQ * d :=
      hd_mul.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rhoStar_le_rho1 k kP kQ) (by norm_num)) hd_pos.le)
    have hr2 : 1 ≤ 2 * rho2 k kP kQ * d :=
      hd_mul.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rhoStar_le_rho2 k kP kQ) (by norm_num)) hd_pos.le)
    have hr3 : 1 ≤ 2 * rho3 kP * d :=
      hd_mul.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rhoStar_le_rho3 k kP kQ) (by norm_num)) hd_pos.le)
    set θ : ℝ := max 0 (1 - d / ((k : ℝ) - kP))
    refine ⟨θ, ⟨le_max_left 0 _, max_le zero_le_one ?_⟩, ?_, ?_, ?_⟩
    · have hdiv_nn : 0 ≤ d / ((k : ℝ) - kP) := div_nonneg hd_pos.le haP.le
      linarith
    · have hθ_ge : 1 - d / ((k : ℝ) - kP) ≤ θ := le_max_right 0 _
      have h1' : 1 - θ ≤ d / ((k : ℝ) - kP) := by linarith
      exact (le_div_iff₀ haP).mp h1'
    · have h_r1_eq : 2 * rho1 k kP kQ * d = d / ((k : ℝ) - kP) + d / ((k : ℝ) - kQ) := by
        rw [rho1_def]; field_simp
      have hθ_le : θ ≤ d / ((k : ℝ) - kQ) :=
        max_le (div_nonneg hd_pos.le haQ.le) (by linarith)
      exact (le_div_iff₀ haQ).mp hθ_le
    · have hkP_le_d : (kP : ℝ) ≤ d := by
        rw [rho3_def] at hr3
        have heq : 2 * (1 / (2 * (kP : ℝ))) * d = d / (kP : ℝ) := by field_simp
        rw [heq, one_le_div hkP0] at hr3
        exact hr3
      have h_r2_prod : (kQ : ℝ) * ((k : ℝ) - kP) ≤ d * ((kQ : ℝ) + k - 2 * kP) := by
        rw [rho2_eq k kP kQ hPQ hQk] at hr2
        have heq : 2 * (((kQ : ℝ) + k - 2 * kP) / (2 * (kQ : ℝ) * ((k : ℝ) - kP))) * d =
            d * ((kQ : ℝ) + k - 2 * kP) / ((kQ : ℝ) * ((k : ℝ) - kP)) := by
          field_simp
        rw [heq, one_le_div (mul_pos hkQ0 haP)] at hr2
        exact hr2
      have h_cross : (1 - d / ((k : ℝ) - kP)) * ((kQ : ℝ) - kP) ≤ d - kP := by
        have hmul : (1 - d / ((k : ℝ) - kP)) * ((kQ : ℝ) - kP) * ((k : ℝ) - kP) ≤
            (d - kP) * ((k : ℝ) - kP) := by
          have lhs_eq : (1 - d / ((k : ℝ) - kP)) * ((kQ : ℝ) - kP) * ((k : ℝ) - kP) =
              ((k : ℝ) - kP - d) * ((kQ : ℝ) - kP) := by
            field_simp
          rw [lhs_eq]
          linarith
        exact le_of_mul_le_mul_right hmul haP
      have hθ_le : θ ≤ (d - kP) / ((kQ : ℝ) - kP) :=
        max_le (div_nonneg (sub_nonneg.mpr hkP_le_d) hΔ.le) ((le_div_iff₀ hΔ).mpr h_cross)
      have hθΔ : θ * ((kQ : ℝ) - kP) ≤ d - kP := (le_div_iff₀ hΔ).mp hθ_le
      linarith

/-- Explicit formula $d_{\mathcal{N}} = \frac{1}{2 \rho_*}$ for the Newton distance of $\Phi$. -/
theorem binomialNewtonDist_eq {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) :
    binomialNewtonDist k kP kQ = 1 / (2 * rhoStar k kP kQ) := by
  have hset : {d : ℝ | (d, d, d) ∈ binomialNewtonPolyhedron k kP kQ} =
      Set.Ici (1 / (2 * rhoStar k kP kQ)) := by
    ext d
    exact diag_mem_binomialNewtonPolyhedron_iff hkP hPQ hQk d
  rw [binomialNewtonDist_def, hset, csInf_Ici]

/-- Positivity of the Newton distance $d_{\mathcal{N}} > 0$. -/
theorem binomialNewtonDist_pos {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) :
    0 < binomialNewtonDist k kP kQ := by
  rw [binomialNewtonDist_eq hkP hPQ hQk]
  have hr : 0 < rhoStar k kP kQ := rhoStar_pos hkP hPQ hQk
  positivity

/-- Geometric characterization of the sharp decay exponent:
\[
  \rho_* = \frac{1}{2 d_{\mathcal{N}}}.
\] -/
theorem rhoStar_eq_inv_two_mul_binomialNewtonDist {k kP kQ : ℕ} (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) :
    rhoStar k kP kQ = 1 / (2 * binomialNewtonDist k kP kQ) := by
  have hr : (rhoStar k kP kQ : ℝ) ≠ 0 := (rhoStar_pos hkP hPQ hQk).ne'
  rw [binomialNewtonDist_eq hkP hPQ hQk]
  field_simp

end NewtonDistance

/-! ### Two-Sided Sharp Bounds and Cubic $(3, 1, 2)$ Specialization -/

section CombinedAndCubic

/-- **Combined two-sided sharp $L^2$ bounds**: for $k \ge 3$, $1 \le k_P < k_Q < k$, and smooth
$a \in C_c^\infty(\mathbb{R}^3; \mathbb{C})$ supported in $[-1, 1]^3$ with $a(0, 0, 0) \neq 0$,
there exist constants $0 < c \le C$ such that for all $\lambda \ge 2$,
\[
  c\,\lambda^{-\rho_*}
  \le \|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)}
  \le C\,\lambda^{-\rho_*}\,(\log \lambda)^\gamma.
\] -/
theorem sharp_L2_bounds {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    (ha0 : a (0, 0, 0) ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam ≥ 2,
      c * lam ^ (-rhoStar k kP kQ) ≤
        ‖binomialOscOp k kP kQ a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ∧
      ‖binomialOscOp k kP kQ a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ≤
        C * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
  obtain ⟨c, hc, hlo⟩ := lowerBound_main hk hkP hPQ hQk ha.continuous
    (hasCompactSupport_of_tsupport_unitCube hsupp) ha0
  obtain ⟨C, hC, hhi⟩ := upperBound_main hk hkP hPQ hQk ha hsupp
  exact ⟨c, C, hc, hC, fun lam hlam ↦ ⟨hlo lam hlam, hhi lam hlam⟩⟩

/-- When $(k, k_P, k_Q) = (3, 1, 2)$, the binomial phase reduces to the cubic phase
$S(x, y, t) = x^2 t + y t^2$. -/
lemma binomialPhase_cubic_3_1_2 (x y t : ℝ) :
    binomialPhase 3 1 2 x y t = x ^ 2 * t + y * t ^ 2 := by
  rw [binomialPhase_def]
  ring

/-- Cubic specialization $(k, k_P, k_Q) = (3, 1, 2)$: the sharp
$L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)$ decay exponent is $\rho_* = 3/8$ with zero logarithmic
loss ($\gamma = 0$). -/
theorem cubic_3_1_2_sharp_L2_bounds {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hsupp : tsupport a ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    (ha0 : a (0, 0, 0) ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam ≥ 2,
      c * lam ^ (-(3 / 8 : ℝ)) ≤
        ‖binomialOscOp 3 1 2 a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ∧
      ‖binomialOscOp 3 1 2 a lam ha.continuous
          (hasCompactSupport_of_tsupport_unitCube hsupp)‖ ≤
        C * lam ^ (-(3 / 8 : ℝ)) := by
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    sharp_L2_bounds (k := 3) (kP := 1) (kQ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hsupp ha0
  obtain ⟨hr, hgam⟩ := rhoStar_cubic_3_1_2
  refine ⟨c, C, hc, hC, fun lam hlam ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbounds lam hlam
  rw [hr] at hlo
  rw [hr, hgam, pow_zero, mul_one] at hhi
  exact ⟨hlo, hhi⟩

end CombinedAndCubic

/-! ### Concrete Intended-Domain Amplitude Witness Across All Regimes -/

section Witness

private def halfBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma tsupport_halfBump_subset_unit :
    tsupport halfBump ⊆ Set.Icc (-1 : ℝ) 1 := by
  refine (closure_minimal (fun s hs ↦ ?_) isClosed_Icc).trans
    (Set.Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  by_contra hnot
  have habs : (1 / 2 : ℝ) ≤ |s| := by
    rcases le_or_gt (1 / 2) |s| with h | h
    · exact h
    · exact False.elim (hnot (abs_le.mp h.le))
  apply hs
  exact halfBump.zero_of_le_dist (by simpa [halfBump, dist_zero_right, Real.norm_eq_abs] using habs)

/-- Concrete smooth complex amplitude $a_0 \in C_c^\infty(\mathbb{R}^3; \mathbb{C})$ supported in
$[-1, 1]^3$ with $a_0(0, 0, 0) = 1$, formed as the tensor product of three smooth radial bump
functions on $\mathbb{R}$. -/
def unitCubeBumpAmp (q : ℝ × ℝ × ℝ) : ℂ :=
  ((halfBump q.1 * halfBump q.2.1 * halfBump q.2.2 : ℝ) : ℂ)

lemma contDiff_unitCubeBumpAmp : ContDiff ℝ (⊤ : ℕ∞) unitCubeBumpAmp := by
  have hreal : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ ↦ halfBump q.1 * halfBump q.2.1 * halfBump q.2.2) :=
    ((halfBump.contDiff.comp contDiff_fst).mul
      (halfBump.contDiff.comp (contDiff_fst.comp contDiff_snd))).mul
      (halfBump.contDiff.comp (contDiff_snd.comp contDiff_snd))
  exact Complex.ofRealCLM.contDiff.comp hreal

lemma tsupport_unitCubeBumpAmp_subset :
    tsupport unitCubeBumpAmp ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  refine closure_minimal (fun q hq ↦ ?_) (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
  have hne1 : halfBump q.1 ≠ 0 := by
    intro h0
    apply hq
    simp [unitCubeBumpAmp, h0]
  have hne2 : halfBump q.2.1 ≠ 0 := by
    intro h0
    apply hq
    simp [unitCubeBumpAmp, h0]
  have hne3 : halfBump q.2.2 ≠ 0 := by
    intro h0
    apply hq
    simp [unitCubeBumpAmp, h0]
  exact ⟨tsupport_halfBump_subset_unit (subset_tsupport _ hne1),
    tsupport_halfBump_subset_unit (subset_tsupport _ hne2),
    tsupport_halfBump_subset_unit (subset_tsupport _ hne3)⟩

@[simp]
lemma unitCubeBumpAmp_zero : unitCubeBumpAmp (0, 0, 0) = 1 := by
  have h0 : halfBump 0 = 1 :=
    halfBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [halfBump]))
  simp [unitCubeBumpAmp, h0]

lemma unitCubeBumpAmp_zero_ne_zero : unitCubeBumpAmp (0, 0, 0) ≠ 0 := by
  rw [unitCubeBumpAmp_zero]
  exact one_ne_zero

/-- Joint intended-domain non-vacuity check: `unitCubeBumpAmp` simultaneously satisfies all
smoothness, support, and origin non-vanishing hypotheses of `sharp_L2_bounds` across all four
qualitative parameter regimes:
1. Non-borderline intermediate regime $(3, 1, 2)$ ($\rho_* = 3/8$, $\gamma = 0$),
2. First critical configuration $(20, 5, 8)$ (`IsBorderlineA 20 5 8`, $\rho_* = 3/40$,
   $\gamma = 1$),
3. Second critical configuration $(4, 2, 3)$ (`IsBorderlineB 4 2`, $\rho_* = 1/4$, $\gamma = 1$),
4. Strictly size-dominated configuration $(5, 3, 4)$ ($k < 2 k_P$, $\rho_* = 1/6$,
   $\gamma = 0$). -/
theorem joint_witness_all_regimes :
    (IsBorderlineA 20 5 8 ∧ gammaExp 20 5 8 = 1 ∧ rhoStar 20 5 8 = 3 / 40) ∧
    (IsBorderlineB 4 2 ∧ gammaExp 4 2 3 = 1 ∧ rhoStar 4 2 3 = 1 / 4) ∧
    (gammaExp 5 3 4 = 0 ∧ rhoStar 5 3 4 = 1 / 6) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam ≥ 2,
      c * lam ^ (-(3 / 8 : ℝ)) ≤
        ‖binomialOscOp 3 1 2 unitCubeBumpAmp lam contDiff_unitCubeBumpAmp.continuous
          (hasCompactSupport_of_tsupport_unitCube tsupport_unitCubeBumpAmp_subset)‖ ∧
      ‖binomialOscOp 3 1 2 unitCubeBumpAmp lam contDiff_unitCubeBumpAmp.continuous
          (hasCompactSupport_of_tsupport_unitCube tsupport_unitCubeBumpAmp_subset)‖ ≤
        C * lam ^ (-(3 / 8 : ℝ))) := by
  have hA : IsBorderlineA 20 5 8 := by
    rw [isBorderlineA_iff]
    norm_num
  have hgamA : gammaExp 20 5 8 = 1 :=
    gammaExp_eq_one_of_borderlineA (by norm_num) (by norm_num) (by norm_num) hA
  have hrA : rhoStar 20 5 8 = 3 / 40 := by
    rw [rhoStar_def, rho1_def, rho2_def, rho3_def]
    norm_num
  have hB : IsBorderlineB 4 2 := by
    rw [isBorderlineB_iff]
  have hgamB : gammaExp 4 2 3 = 1 :=
    gammaExp_eq_one_of_eq_two_mul rfl
  have hrB : rhoStar 4 2 3 = 1 / 4 := by
    rw [rhoStar_eq_rho3_of_le_two_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      rho3_def]
    norm_num
  have hrC : rhoStar 5 3 4 = 1 / 6 := by
    rw [rhoStar_eq_rho3_of_le_two_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      rho3_def]
    norm_num
  have hgamC : gammaExp 5 3 4 = 0 := by
    refine gammaExp_eq_zero_of_ne (by norm_num) ?_
    rintro ⟨_, hA'⟩
    exact not_isBorderlineA_of_le_two_mul (by norm_num) (by norm_num) (by norm_num) hA'
  refine ⟨⟨hA, hgamA, hrA⟩, ⟨hB, hgamB, hrB⟩, ⟨hgamC, hrC⟩,
    cubic_3_1_2_sharp_L2_bounds contDiff_unitCubeBumpAmp tsupport_unitCubeBumpAmp_subset
      unitCubeBumpAmp_zero_ne_zero⟩

end Witness

end Papers.arxiv_2608_08683
