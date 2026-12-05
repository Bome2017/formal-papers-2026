module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.SmoothFrenetRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniform $C^6$ Taylor and Chord-Tangent Asymptotic Expansions

This module establishes the uniform $O(h^5)$ unit-vector normalization expansion and the uniform
$O(h^5)$ and $O(h^4)$ asymptotic expansions for the discrete unit chord tangent
`chordUnitTangent` along a unit-speed $C^6$ curve $\gamma : I \to \mathbb{R}^3$ on a compact
subinterval $J = [a, b] \subset \mathrm{int}(I)$ with $\kappa \ge \kappa_0 > 0$. The
turning-tan-half, binormal, and torsion expansions build on this in subsequent modules.

## Main declarations

- `Papers.«arxiv-2609.00673».normInv_smul_add_o5_expansion`: uniform $O(h^5)$ unit-vector
  normalization expansion for perturbations of the form $e + h^2 v_2 + h^4 v_4 + O(h^5)$ with
  $\|e\| = 1$.
- `Papers.«arxiv-2609.00673».chordUnitTangentCoeff4`: explicit $O(h^4)$ vector coefficient in
  the refined expansion of $T_i^h$ about its midpoint $m_i = s_i + h/2$.
- `Papers.«arxiv-2609.00673».chordUnitTangent_expansion_o5`: uniform $O(h^5)$ expansion of
  `chordUnitTangent` about $m_i = s_i + h/2$.
- `Papers.«arxiv-2609.00673».chordUnitTangent_expansion`: uniform $O(h^4)$ expansion of
  `chordUnitTangent` about $m_i = s_i + h/2$:
  $T_i^h = T(m_i) + \frac{h^2}{24}(\kappa'(m_i) N(m_i) + \kappa(m_i)\tau(m_i) B(m_i)) + O(h^4)$.

## Source correspondence

- Smooth consistency asymptotic expansions: unit-vector normalization and the discrete chord
  tangent expansion `(chord expansion)` with its $O(h^5)$ refinement; turning-tan-half,
  binormal, and torsion expansions build on this in subsequent modules.

-/

@[expose] public section

open Set Filter WithLp
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section HigherOrderNormalization

/-- Monotonicity of powers on `[0, 1]`: `h ^ m ≤ h ^ k` whenever `0 ≤ h ≤ 1` and `k ≤ m`. -/
private lemma h_pow_le_pow {h : ℝ} {m k : ℕ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hk : k ≤ m) :
    h ^ m ≤ h ^ k :=
  pow_le_pow_of_le_one hh0 hh1 hk

/-- Third-order inverse square root bound:
`|(√(1 + u))⁻¹ - (1 - u / 2 + 3 * u ^ 2 / 8)| ≤ 2 * |u| ^ 3` when `|u| ≤ 1 / 2`. -/
private lemma abs_inv_sqrt_one_add_sub_sq_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(√(1 + u))⁻¹ - (1 - u / 2 + 3 * u ^ 2 / 8)| ≤ 2 * |u| ^ 3 := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  have h1u : 1 / 2 ≤ 1 + u := by linarith
  have hs_gt : (1 / 2 : ℝ) < √(1 + u) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hp_lo : 3 / 4 ≤ 1 - u / 2 + 3 * u ^ 2 / 8 := by nlinarith [sq_nonneg u]
  have hfac_gt : 11 / 8 < 1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8) := by nlinarith
  have hden_pos : 11 / 16 < √(1 + u) * (1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8)) := by
    nlinarith
  have hs0 : √(1 + u) ≠ 0 := by linarith
  have h1 : 1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8) ≠ 0 := by linarith
  have hsq : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hdiff : (√(1 + u))⁻¹ - (1 - u / 2 + 3 * u ^ 2 / 8) =
      u ^ 3 * (-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64) /
        (√(1 + u) * (1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8))) := by
    rw [eq_div_iff (mul_ne_zero hs0 h1)]
    calc ((√(1 + u))⁻¹ - (1 - u / 2 + 3 * u ^ 2 / 8)) *
            (√(1 + u) * (1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8)))
        = (1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8)) -
            (1 - u / 2 + 3 * u ^ 2 / 8) * √(1 + u) -
            (1 - u / 2 + 3 * u ^ 2 / 8) ^ 2 * √(1 + u) ^ 2 := by
          rw [sub_mul, inv_mul_cancel_left₀ hs0]; ring
      _ = 1 - (1 - u / 2 + 3 * u ^ 2 / 8) ^ 2 * (1 + u) := by rw [hsq]; ring
      _ = u ^ 3 * (-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64) := by ring
  have hnum : |-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
  rw [hdiff, abs_div, abs_mul, abs_pow,
    abs_of_pos (by linarith : 0 < √(1 + u) * (1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8)))]
  calc |u| ^ 3 * |-5 / 8 + 15 * u / 64 - 9 * u ^ 2 / 64| /
          (√(1 + u) * (1 + √(1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8)))
      ≤ |u| ^ 3 * 1 / (1 / 2) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
          (by norm_num) (by linarith)
    _ = 2 * |u| ^ 3 := by ring

/-- Order-5 scalar inverse-norm expansion helper. -/
private lemma abs_inv_norm_sub_quad_le {w : ℝ³} {h ev₂ u₄ A M₂ K : ℝ}
    (hK : 0 ≤ K) (hM2 : 0 ≤ M₂) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hsmall : K * h ^ 2 ≤ 1 / 2)
    (hudiff : |(‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)| ≤ A * h ^ 5)
    (hule : |‖w‖ ^ 2 - 1| ≤ K * h ^ 2)
    (hu1_le : |2 * h ^ 2 * ev₂ + h ^ 4 * u₄| ≤ 1 / 2)
    (h_u4 : |u₄| ≤ A) (h_ev2 : |ev₂| ≤ M₂) :
    |‖w‖⁻¹ - (1 - h ^ 2 * ev₂ + h ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))| ≤
      (2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * h ^ 5 := by
  have heq : ‖w‖ = √(1 + (‖w‖ ^ 2 - 1)) := by
    rw [show 1 + (‖w‖ ^ 2 - 1) = ‖w‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
  have hinv : |‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2 + 3 * (‖w‖ ^ 2 - 1) ^ 2 / 8)| ≤
      2 * |‖w‖ ^ 2 - 1| ^ 3 := by
    have hs := abs_inv_sqrt_one_add_sub_sq_le (hule.trans hsmall)
    rwa [← heq] at hs
  have hh6_le : h ^ 6 ≤ h ^ 5 := h_pow_le_pow hh0.le hh1 (by omega)
  have hh8_le : h ^ 8 ≤ h ^ 5 := h_pow_le_pow hh0.le hh1 (by omega)
  have hucub : |‖w‖ ^ 2 - 1| ^ 3 ≤ K ^ 3 * h ^ 5 := by
    calc |‖w‖ ^ 2 - 1| ^ 3 ≤ (K * h ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hule 3
      _ = K ^ 3 * h ^ 6 := by ring
      _ ≤ K ^ 3 * h ^ 5 := mul_le_mul_of_nonneg_left hh6_le (pow_nonneg hK 3)
  have husq1 : |(‖w‖ ^ 2 - 1) ^ 2 - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄) ^ 2| ≤ A * h ^ 5 := by
    have hsum1 : |‖w‖ ^ 2 - 1 + (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)| ≤ 1 := by
      calc |‖w‖ ^ 2 - 1 + (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)|
          ≤ |‖w‖ ^ 2 - 1| + |2 * h ^ 2 * ev₂ + h ^ 4 * u₄| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (hule.trans hsmall) hu1_le
        _ = 1 := by norm_num
    have hfac : (‖w‖ ^ 2 - 1) ^ 2 - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄) ^ 2 =
        ((‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)) *
          (‖w‖ ^ 2 - 1 + (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)) := by ring
    rw [hfac, abs_mul]
    exact (mul_le_mul hudiff hsum1 (abs_nonneg _)
      (le_trans (abs_nonneg _) hudiff)).trans_eq (mul_one _)
  have husq2 : |(2 * h ^ 2 * ev₂ + h ^ 4 * u₄) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2| ≤
      (4 * M₂ * A + A ^ 2) * h ^ 5 := by
    have hfac : (2 * h ^ 2 * ev₂ + h ^ 4 * u₄) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2 =
        4 * h ^ 6 * (ev₂ * u₄) + h ^ 8 * u₄ ^ 2 := by ring
    have ha : |4 * h ^ 6 * (ev₂ * u₄)| ≤ 4 * M₂ * A * h ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (pow_nonneg hh0.le 6), abs_mul]
      calc 4 * h ^ 6 * (|ev₂| * |u₄|) ≤ 4 * h ^ 5 * (M₂ * A) := by gcongr
        _ = 4 * M₂ * A * h ^ 5 := by ring
    have hb : |h ^ 8 * u₄ ^ 2| ≤ A ^ 2 * h ^ 5 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 8), abs_of_nonneg (sq_nonneg _)]
      have hu4sq : u₄ ^ 2 ≤ A ^ 2 := by
        obtain ⟨h1, h2⟩ := abs_le.mp h_u4
        exact sq_le_sq' h1 h2
      exact (mul_le_mul hh8_le hu4sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hfac]
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have husq : |(‖w‖ ^ 2 - 1) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2| ≤
      (A + 4 * M₂ * A + A ^ 2) * h ^ 5 := by
    have heq2 : (‖w‖ ^ 2 - 1) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2 =
        ((‖w‖ ^ 2 - 1) ^ 2 - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄) ^ 2) +
          ((2 * h ^ 2 * ev₂ + h ^ 4 * u₄) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2) := by ring
    rw [heq2]
    exact (abs_add_le _ _).trans ((add_le_add husq1 husq2).trans_eq (by ring))
  have hpoly : (1 - (‖w‖ ^ 2 - 1) / 2 + 3 * (‖w‖ ^ 2 - 1) ^ 2 / 8) -
      (1 - h ^ 2 * ev₂ + h ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) =
      -((‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)) / 2 +
        3 / 8 * ((‖w‖ ^ 2 - 1) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2) := by ring
  have hrem1 : |-((‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ev₂ + h ^ 4 * u₄)) / 2| ≤ A / 2 * h ^ 5 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right hudiff (by norm_num)).trans_eq (by ring)
  have hrem2 : |3 / 8 * ((‖w‖ ^ 2 - 1) ^ 2 - 4 * h ^ 4 * ev₂ ^ 2)| ≤
      3 / 8 * (A + 4 * M₂ * A + A ^ 2) * h ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    exact (mul_le_mul_of_nonneg_left husq (by norm_num)).trans_eq (by ring)
  have hsplit : ‖w‖⁻¹ - (1 - h ^ 2 * ev₂ + h ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) =
      (‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2 + 3 * (‖w‖ ^ 2 - 1) ^ 2 / 8)) +
        ((1 - (‖w‖ ^ 2 - 1) / 2 + 3 * (‖w‖ ^ 2 - 1) ^ 2 / 8) -
          (1 - h ^ 2 * ev₂ + h ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))) := by ring
  calc |‖w‖⁻¹ - (1 - h ^ 2 * ev₂ + h ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))|
      ≤ |‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2 + 3 * (‖w‖ ^ 2 - 1) ^ 2 / 8)| +
          |(1 - (‖w‖ ^ 2 - 1) / 2 + 3 * (‖w‖ ^ 2 - 1) ^ 2 / 8) -
            (1 - h ^ 2 * ev₂ + h ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ 2 * |‖w‖ ^ 2 - 1| ^ 3 +
          (A / 2 * h ^ 5 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2) * h ^ 5) := by
        refine add_le_add hinv ?_
        rw [hpoly]
        exact (abs_add_le _ _).trans (add_le_add hrem1 hrem2)
    _ ≤ 2 * (K ^ 3 * h ^ 5) +
          (A / 2 * h ^ 5 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2) * h ^ 5) :=
        add_le_add (mul_le_mul_of_nonneg_left hucub (by norm_num)) le_rfl
    _ = (2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * h ^ 5 := by ring

/-- Algebraic vector splitting for order-5 unit-vector normalization. -/
private lemma smul_inv_o5_split {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α h₂ ev₂ u₄ : ℝ) (w e v₂ v₄ : E) :
    α • w - (e + h₂ • (v₂ - ev₂ • e) +
        (h₂ ^ 2) • (v₄ - ev₂ • v₂ + (3 / 2 * ev₂ ^ 2 - u₄ / 2) • e)) =
      (α - (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))) • w +
        (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) •
          (w - (e + h₂ • v₂ + (h₂ ^ 2) • v₄)) +
        (h₂ ^ 3 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • v₂ -
        (h₂ ^ 3 * ev₂ - h₂ ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • v₄ := by
  have hs1 : (α - (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))) • w =
      α • w - (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • w := sub_smul _ _ _
  have hs2 : (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) •
        (w - (e + h₂ • v₂ + (h₂ ^ 2) • v₄)) =
      (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • w -
        (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • (e + h₂ • v₂ + (h₂ ^ 2) • v₄) :=
    smul_sub _ _ _
  have hs3 : (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • (e + h₂ • v₂ + (h₂ ^ 2) • v₄) =
      (1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • e +
        ((1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) * h₂) • v₂ +
        ((1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) * h₂ ^ 2) • v₄ := by
    rw [smul_add, smul_add, smul_smul, smul_smul]
  have hs4 : ((1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) * h₂) • v₂ =
      (h₂ - h₂ ^ 2 * ev₂ + h₂ ^ 3 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • v₂ := by
    congr 1; ring
  have hs5 : ((1 - h₂ * ev₂ + h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) * h₂ ^ 2) • v₄ =
      (h₂ ^ 2 - (h₂ ^ 3 * ev₂ - h₂ ^ 4 * (3 / 2 * ev₂ ^ 2 - u₄ / 2))) • v₄ := by
    congr 1; ring
  have hs6 : h₂ ^ 2 • (v₄ - ev₂ • v₂ + (3 / 2 * ev₂ ^ 2 - u₄ / 2) • e) =
      h₂ ^ 2 • v₄ - (h₂ ^ 2 * ev₂) • v₂ + (h₂ ^ 2 * (3 / 2 * ev₂ ^ 2 - u₄ / 2)) • e := by
    rw [smul_add, smul_sub, smul_smul, smul_smul]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, smul_sub, smul_smul]
  simp only [add_smul, sub_smul, one_smul]
  module

/-- Helper: `‖p‖ ≤ 1 + M₂ + M₄` and `‖w‖ ≤ 1 + M₂ + M₄ + R` for `p = e + h^2 • v₂ + h^4 • v₄`. -/
private lemma norm_o5_carrier_bounds {e v₂ v₄ w : ℝ³} {h M₂ M₄ R : ℝ}
    (he : ‖e‖ = 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    (hv2 : ‖v₂‖ ≤ M₂) (hv4 : ‖v₄‖ ≤ M₄)
    (hw : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ≤ R * h ^ 5) :
    ‖e + h ^ 2 • v₂ + h ^ 4 • v₄‖ ≤ 1 + M₂ + M₄ ∧ ‖w‖ ≤ 1 + M₂ + M₄ + R := by
  have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith) hh1).trans_eq (one_pow 2)
  have hh4_le : h ^ 4 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hh5_le : h ^ 5 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hh2v2 : ‖h ^ 2 • v₂‖ ≤ M₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    exact (mul_le_mul hh2_le hv2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hh4v4 : ‖h ^ 4 • v₄‖ ≤ M₄ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0.le 4)]
    exact (mul_le_mul hh4_le hv4 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp : ‖e + h ^ 2 • v₂ + h ^ 4 • v₄‖ ≤ 1 + M₂ + M₄ := by
    have h1 := norm_add_le (e + h ^ 2 • v₂) (h ^ 4 • v₄)
    have h2 := norm_add_le e (h ^ 2 • v₂)
    rw [he] at h2
    linarith [h1, h2, hh2v2, hh4v4]
  have hρ : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ≤ R :=
    hw.trans ((mul_le_mul_of_nonneg_left hh5_le hR).trans_eq (mul_one _))
  have hw_eq : w = (e + h ^ 2 • v₂ + h ^ 4 • v₄) + (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)) := by
    abel
  refine ⟨hp, ?_⟩
  calc ‖w‖ = ‖(e + h ^ 2 • v₂ + h ^ 4 • v₄) + (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄))‖ := by
        rw [← hw_eq]
    _ ≤ ‖e + h ^ 2 • v₂ + h ^ 4 • v₄‖ + ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ := norm_add_le _ _
    _ ≤ (1 + M₂ + M₄) + R := add_le_add hp hρ
    _ = 1 + M₂ + M₄ + R := rfl

/-- Helper: algebraic difference `(‖w‖^2 - 1) - (2 h^2 ⟪e, v₂⟫ + h^4 (‖v₂‖^2 + 2 ⟪e, v₄⟫))`. -/
private lemma norm_sq_o5_diff_identity {e v₂ v₄ w : ℝ³} {h : ℝ} (he : ‖e‖ = 1) (hh0 : 0 ≤ h) :
    (‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)) =
      2 * h ^ 6 * ⟪v₂, v₄⟫ + h ^ 8 * ‖v₄‖ ^ 2 +
        2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫ +
        ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2 := by
  have hp1 : ‖e + h ^ 2 • v₂‖ ^ 2 = 1 + 2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * ‖v₂‖ ^ 2 := by
    rw [norm_add_sq_real, he, one_pow, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg h)]
    ring
  have hp2 : ‖e + h ^ 2 • v₂ + h ^ 4 • v₄‖ ^ 2 =
      ‖e + h ^ 2 • v₂‖ ^ 2 + 2 * ⟪e + h ^ 2 • v₂, h ^ 4 • v₄⟫ + ‖h ^ 4 • v₄‖ ^ 2 :=
    norm_add_sq_real _ _
  have hp3 : ⟪e + h ^ 2 • v₂, h ^ 4 • v₄⟫ = h ^ 4 * ⟪e, v₄⟫ + h ^ 6 * ⟪v₂, v₄⟫ := by
    rw [inner_add_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hp4 : ‖h ^ 4 • v₄‖ ^ 2 = h ^ 8 * ‖v₄‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0 4)]; ring
  have hw_eq : w = (e + h ^ 2 • v₂ + h ^ 4 • v₄) + (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)) := by
    abel
  have hw2 : ‖w‖ ^ 2 = ‖e + h ^ 2 • v₂ + h ^ 4 • v₄‖ ^ 2 +
      2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫ +
      ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2 := by
    conv_lhs => rw [hw_eq]
    rw [norm_add_sq_real]
  linarith [hw2, hp1, hp2, hp3, hp4]

/-- Bounds on `‖w‖^2 - 1` for order-5 normalization. -/
private lemma norm_sq_o5_bounds {e v₂ v₄ w : ℝ³} {h M₂ M₄ R A : ℝ}
    (hA_def : A = (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2)
    (he : ‖e‖ = 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hM2 : 0 ≤ M₂) (hM4 : 0 ≤ M₄) (hR : 0 ≤ R)
    (hv2 : ‖v₂‖ ≤ M₂) (hv4 : ‖v₄‖ ≤ M₄)
    (hw : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ≤ R * h ^ 5)
    (hsmall : (2 * M₂ + 2 * A) * h ^ 2 ≤ 1 / 2) :
    ‖w‖ ≤ 1 + M₂ + M₄ + R ∧
      |(‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫))| ≤ A * h ^ 5 ∧
      |‖w‖ ^ 2 - 1| ≤ (2 * M₂ + 2 * A) * h ^ 2 ∧
      |2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)| ≤ 1 / 2 ∧
      |‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫| ≤ A := by
  subst hA_def
  obtain ⟨hp_norm, hw_norm⟩ := norm_o5_carrier_bounds he hh0 hh1 hR hv2 hv4 hw
  have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
  have hh4_nn : 0 ≤ h ^ 4 := pow_nonneg hh0.le 4
  have hh5_nn : 0 ≤ h ^ 5 := pow_nonneg hh0.le 5
  have hh4_le_h2 : h ^ 4 ≤ h ^ 2 := h_pow_le_pow hh0.le hh1 (by omega)
  have hh5_le_h2 : h ^ 5 ≤ h ^ 2 := h_pow_le_pow hh0.le hh1 (by omega)
  have hh6_le : h ^ 6 ≤ h ^ 5 := h_pow_le_pow hh0.le hh1 (by omega)
  have hh8_le : h ^ 8 ≤ h ^ 5 := h_pow_le_pow hh0.le hh1 (by omega)
  have hinner_ev2 : |⟪e, v₂⟫| ≤ M₂ :=
    (abs_real_inner_le_norm e v₂).trans (by rw [he, one_mul]; exact hv2)
  have hinner_ev4 : |⟪e, v₄⟫| ≤ M₄ :=
    (abs_real_inner_le_norm e v₄).trans (by rw [he, one_mul]; exact hv4)
  have hinner_v24 : |⟪v₂, v₄⟫| ≤ M₂ * M₄ :=
    (abs_real_inner_le_norm v₂ v₄).trans (mul_le_mul hv2 hv4 (norm_nonneg _) hM2)
  have hinner_pρ : |⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫| ≤
      (1 + M₂ + M₄) * (R * h ^ 5) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hp_norm hw (norm_nonneg _) (by positivity))
  have hv2_sq : ‖v₂‖ ^ 2 ≤ M₂ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v₂]) hv2
  have hv4_sq : ‖v₄‖ ^ 2 ≤ M₄ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v₄]) hv4
  have hρ_sq : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2 ≤ R ^ 2 * h ^ 5 := by
    have h1 : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2 ≤ (R * h ^ 5) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄))]) hw
    have h2 : (R * h ^ 5) ^ 2 ≤ R ^ 2 * h ^ 5 := by
      calc (R * h ^ 5) ^ 2 = R ^ 2 * h ^ 5 * h ^ 5 := by ring
        _ ≤ R ^ 2 * h ^ 5 * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hh0.le hh1) (by positivity)
        _ = R ^ 2 * h ^ 5 := mul_one _
    exact h1.trans h2
  have hudiff : |(‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫))| ≤
      ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 5 := by
    have h1 := abs_add_le (2 * h ^ 6 * ⟪v₂, v₄⟫ + h ^ 8 * ‖v₄‖ ^ 2 +
        2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫)
      (‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2)
    have h2 := abs_add_le (2 * h ^ 6 * ⟪v₂, v₄⟫ + h ^ 8 * ‖v₄‖ ^ 2)
      (2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫)
    have h3 := abs_add_le (2 * h ^ 6 * ⟪v₂, v₄⟫) (h ^ 8 * ‖v₄‖ ^ 2)
    have ha : |2 * h ^ 6 * ⟪v₂, v₄⟫| ≤ 2 * M₂ * M₄ * h ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (pow_nonneg hh0.le 6)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hh6_le (by norm_num)) hinner_v24
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb : |h ^ 8 * ‖v₄‖ ^ 2| ≤ M₄ ^ 2 * h ^ 5 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 8), abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul hh8_le hv4_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hc : |2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫| ≤
        2 * (1 + M₂ + M₄) * R * h ^ 5 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left hinner_pρ (by norm_num)).trans_eq (by ring)
    have hd : |‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2| ≤ R ^ 2 * h ^ 5 := by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hρ_sq
    have hcoeff : 2 * M₂ * M₄ + M₄ ^ 2 + 2 * (1 + M₂ + M₄) * R + R ^ 2 ≤
        (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2 := by
      nlinarith [sq_nonneg M₂]
    rw [norm_sq_o5_diff_identity he hh0.le]
    calc |2 * h ^ 6 * ⟪v₂, v₄⟫ + h ^ 8 * ‖v₄‖ ^ 2 +
            2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫ +
            ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2|
        ≤ (|2 * h ^ 6 * ⟪v₂, v₄⟫| + |h ^ 8 * ‖v₄‖ ^ 2|) +
            |2 * ⟪e + h ^ 2 • v₂ + h ^ 4 • v₄, w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)⟫| +
            |‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ^ 2| :=
          h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
      _ ≤ 2 * M₂ * M₄ * h ^ 5 + M₄ ^ 2 * h ^ 5 + 2 * (1 + M₂ + M₄) * R * h ^ 5 +
            R ^ 2 * h ^ 5 := by gcongr
      _ = (2 * M₂ * M₄ + M₄ ^ 2 + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 5 := by ring
      _ ≤ ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 5 :=
          mul_le_mul_of_nonneg_right hcoeff hh5_nn
  have hu4_bd : |‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫| ≤
      (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2 := by
    have h1 := abs_add_le (‖v₂‖ ^ 2) (2 * ⟪e, v₄⟫)
    have ha : |‖v₂‖ ^ 2| ≤ M₂ ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; exact hv2_sq
    have hb : |2 * ⟪e, v₄⟫| ≤ 2 * M₄ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hc : M₂ ^ 2 + 2 * M₄ ≤ (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2 := by
      nlinarith [sq_nonneg M₄, mul_nonneg hM2 hM4,
        mul_nonneg (by positivity : 0 ≤ 1 + M₂ + M₄) hR, sq_nonneg R]
    linarith
  have hu1_bd : |2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)| ≤
      2 * M₂ * h ^ 2 + ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 4 := by
    have ha : |2 * h ^ 2 * ⟪e, v₂⟫| ≤ 2 * M₂ * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hh2_nn]
      exact (mul_le_mul_of_nonneg_left hinner_ev2 (by positivity)).trans_eq (by ring)
    have hb : |h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)| ≤
        ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg hh4_nn]
      exact (mul_le_mul_of_nonneg_left hu4_bd hh4_nn).trans_eq (by ring)
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hA_nn : 0 ≤ (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2 := by positivity
  have hc4 : ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 4 ≤
      ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2 :=
    mul_le_mul_of_nonneg_left hh4_le_h2 hA_nn
  have hc5 : ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 5 ≤
      ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2 :=
    mul_le_mul_of_nonneg_left hh5_le_h2 hA_nn
  have hu1_le : |2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)| ≤ 1 / 2 := by
    have h2A : ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2 ≤
        2 * ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2 := by
      linarith [mul_nonneg hA_nn hh2_nn]
    calc |2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)|
        ≤ 2 * M₂ * h ^ 2 +
            ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 4 := hu1_bd
      _ ≤ 2 * M₂ * h ^ 2 +
            ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2 :=
          add_le_add le_rfl hc4
      _ ≤ (2 * M₂ + 2 * ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2)) * h ^ 2 := by
          linarith
      _ ≤ 1 / 2 := hsmall
  have hule : |‖w‖ ^ 2 - 1| ≤
      (2 * M₂ + 2 * ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2)) * h ^ 2 := by
    have heq : ‖w‖ ^ 2 - 1 =
        ((‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫))) +
          (2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)) := by ring
    calc |‖w‖ ^ 2 - 1|
        ≤ |(‖w‖ ^ 2 - 1) - (2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫))| +
            |2 * h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫)| := by
          conv_lhs => rw [heq]
          exact abs_add_le _ _
      _ ≤ ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 5 +
            (2 * M₂ * h ^ 2 +
              ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 4) :=
          add_le_add hudiff hu1_bd
      _ ≤ ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2 +
            (2 * M₂ * h ^ 2 +
              ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2) * h ^ 2) :=
          add_le_add hc5 (add_le_add le_rfl hc4)
      _ = (2 * M₂ + 2 * ((M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2)) * h ^ 2 := by
          ring
  exact ⟨hw_norm, hudiff, hule, hu1_le, hu4_bd⟩

/-- Helper: bound on the four error terms after splitting `‖w‖⁻¹ • w`. -/
private lemma normInv_smul_o5_terms_bound {e v₂ v₄ w : ℝ³} {h M₂ M₄ R A K α : ℝ}
    (hw_norm : ‖w‖ ≤ 1 + M₂ + M₄ + R)
    (hinv : |α - (1 - h ^ 2 * ⟪e, v₂⟫ +
        h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))| ≤
      (2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * h ^ 5)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hM2 : 0 ≤ M₂) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (he : ‖e‖ = 1) (hv2 : ‖v₂‖ ≤ M₂) (hv4 : ‖v₄‖ ≤ M₄)
    (hw : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ≤ R * h ^ 5)
    (hu4_bd : |‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫| ≤ A) :
    ‖α • w - (e + h ^ 2 • (v₂ - ⟪e, v₂⟫ • e) +
        (h ^ 2) ^ 2 • (v₄ - ⟪e, v₂⟫ • v₂ +
          (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2) • e))‖ ≤
      ((2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * (1 + M₂ + M₄ + R) +
        (1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * R +
        (3 / 2 * M₂ ^ 2 + A / 2) * M₂ + (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * M₄) * h ^ 5 := by
  have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
  have hh6_le : h ^ 6 ≤ h ^ 5 := h_pow_le_pow hh0.le hh1 (by omega)
  have hh8_le : h ^ 8 ≤ h ^ 5 := h_pow_le_pow hh0.le hh1 (by omega)
  have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith) hh1).trans_eq (one_pow 2)
  have hh4_le : h ^ 4 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hinner_ev2 : |⟪e, v₂⟫| ≤ M₂ :=
    (abs_real_inner_le_norm e v₂).trans (by rw [he, one_mul]; exact hv2)
  have hc4_bd : |3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2| ≤ 3 / 2 * M₂ ^ 2 + A / 2 := by
    have h1 := abs_sub (3 / 2 * ⟪e, v₂⟫ ^ 2) ((‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)
    have ha : |3 / 2 * ⟪e, v₂⟫ ^ 2| ≤ 3 / 2 * M₂ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_sq]
      obtain ⟨h2a, h2b⟩ := abs_le.mp hinner_ev2
      exact mul_le_mul_of_nonneg_left (sq_le_sq' h2a h2b) (by norm_num)
    have hb : |(‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2| ≤ A / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hu4_bd (by norm_num)
    exact h1.trans (add_le_add ha hb)
  have hcoeff_bd :
      |1 - h ^ 2 * ⟪e, v₂⟫ + h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)| ≤
        1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2) := by
    have h1 := abs_add_le (1 - h ^ 2 * ⟪e, v₂⟫)
      (h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))
    have h2 := abs_sub 1 (h ^ 2 * ⟪e, v₂⟫)
    have ha : |h ^ 2 * ⟪e, v₂⟫| ≤ M₂ := by
      rw [abs_mul, abs_of_nonneg hh2_nn]
      exact (mul_le_mul hh2_le hinner_ev2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hb : |h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)| ≤
        3 / 2 * M₂ ^ 2 + A / 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 4)]
      exact (mul_le_mul hh4_le hc4_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [abs_one] at h2
    linarith
  have ht1 : ‖(α - (1 - h ^ 2 * ⟪e, v₂⟫ +
        h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))) • w‖ ≤
      (2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * (1 + M₂ + M₄ + R) * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hinv hw_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : ‖(1 - h ^ 2 * ⟪e, v₂⟫ +
        h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) •
        (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄))‖ ≤
      (1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * R * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hcoeff_bd hw (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : ‖(h ^ 6 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₂‖ ≤
      (3 / 2 * M₂ ^ 2 + A / 2) * M₂ * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hh0.le 6)]
    calc h ^ 6 * |3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2| * ‖v₂‖
        ≤ h ^ 5 * (3 / 2 * M₂ ^ 2 + A / 2) * M₂ :=
          mul_le_mul (mul_le_mul hh6_le hc4_bd (abs_nonneg _) (by positivity)) hv2
            (norm_nonneg _) (by positivity)
      _ = (3 / 2 * M₂ ^ 2 + A / 2) * M₂ * h ^ 5 := by ring
  have ht4 : ‖(h ^ 6 * ⟪e, v₂⟫ -
        h ^ 8 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₄‖ ≤
      (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * M₄ * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hbd : |h ^ 6 * ⟪e, v₂⟫ -
          h ^ 8 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)| ≤
        (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * h ^ 5 := by
      have ha : |h ^ 6 * ⟪e, v₂⟫| ≤ M₂ * h ^ 5 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 6)]
        exact (mul_le_mul hh6_le hinner_ev2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hb : |h ^ 8 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)| ≤
          (3 / 2 * M₂ ^ 2 + A / 2) * h ^ 5 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 8)]
        exact (mul_le_mul hh8_le hc4_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    exact (mul_le_mul hbd hv4 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [smul_inv_o5_split α (h ^ 2) ⟪e, v₂⟫ (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) w e v₂ v₄,
    show (h ^ 2) ^ 2 = h ^ 4 by ring, show (h ^ 2) ^ 3 = h ^ 6 by ring,
    show (h ^ 2) ^ 4 = h ^ 8 by ring]
  have hn1 := norm_sub_le ((α - (1 - h ^ 2 * ⟪e, v₂⟫ +
      h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))) • w +
    (1 - h ^ 2 * ⟪e, v₂⟫ +
      h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) •
      (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)) +
    (h ^ 6 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₂)
    ((h ^ 6 * ⟪e, v₂⟫ -
      h ^ 8 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₄)
  have hn2 := norm_add_le ((α - (1 - h ^ 2 * ⟪e, v₂⟫ +
      h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))) • w +
    (1 - h ^ 2 * ⟪e, v₂⟫ +
      h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) •
      (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)))
    ((h ^ 6 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₂)
  have hn3 := norm_add_le ((α - (1 - h ^ 2 * ⟪e, v₂⟫ +
      h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))) • w)
    ((1 - h ^ 2 * ⟪e, v₂⟫ +
      h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) •
      (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)))
  have hsum := hn1.trans (add_le_add (hn2.trans (add_le_add hn3 le_rfl)) le_rfl)
  refine hsum.trans ?_
  calc ‖(α - (1 - h ^ 2 * ⟪e, v₂⟫ +
            h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2))) • w‖ +
          ‖(1 - h ^ 2 * ⟪e, v₂⟫ +
            h ^ 4 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) •
            (w - (e + h ^ 2 • v₂ + h ^ 4 • v₄))‖ +
          ‖(h ^ 6 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₂‖ +
          ‖(h ^ 6 * ⟪e, v₂⟫ -
            h ^ 8 * (3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2)) • v₄‖
      ≤ (2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * (1 + M₂ + M₄ + R) * h ^ 5 +
          (1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * R * h ^ 5 +
          (3 / 2 * M₂ ^ 2 + A / 2) * M₂ * h ^ 5 +
          (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * M₄ * h ^ 5 :=
        add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ = ((2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * (1 + M₂ + M₄ + R) +
          (1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * R +
          (3 / 2 * M₂ ^ 2 + A / 2) * M₂ + (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * M₄) * h ^ 5 := by
        ring

/-- Order-5 normalization expansion: if `w = e + h^2 • v₂ + h^4 • v₄ + O(h^5)` with `‖e‖ = 1`,
then `‖w‖⁻¹ • w = e + h^2 • (v₂ - ⟪e, v₂⟫ • e) + h^4 • C₄ + O(h^5)` uniformly. -/
lemma normInv_smul_add_o5_expansion {e v₂ v₄ w : ℝ³} {h M₂ M₄ R A K : ℝ}
    (hA_def : A = (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2)
    (hK_def : K = 2 * M₂ + 2 * A)
    (he : ‖e‖ = 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hM2 : 0 ≤ M₂) (hM4 : 0 ≤ M₄) (hR : 0 ≤ R)
    (hv2 : ‖v₂‖ ≤ M₂) (hv4 : ‖v₄‖ ≤ M₄)
    (hw : ‖w - (e + h ^ 2 • v₂ + h ^ 4 • v₄)‖ ≤ R * h ^ 5)
    (hsmall : K * h ^ 2 ≤ 1 / 2) :
    ‖‖w‖⁻¹ • w -
        (e + h ^ 2 • (v₂ - ⟪e, v₂⟫ • e) +
          h ^ 4 • (v₄ - ⟪e, v₂⟫ • v₂ +
            (3 / 2 * ⟪e, v₂⟫ ^ 2 - ‖v₂‖ ^ 2 / 2 - ⟪e, v₄⟫) • e))‖ ≤
      ((2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * (1 + M₂ + M₄ + R) +
        (1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * R +
        (3 / 2 * M₂ ^ 2 + A / 2) * M₂ + (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * M₄) * h ^ 5 := by
  subst hK_def
  obtain ⟨hw_norm, hudiff, hule, hu1_le, hu4_bd⟩ :=
    norm_sq_o5_bounds hA_def he hh0 hh1 hM2 hM4 hR hv2 hv4 hw hsmall
  have hA : 0 ≤ A := by rw [hA_def]; positivity
  have hK : 0 ≤ 2 * M₂ + 2 * A := by positivity
  have hinner_ev2 : |⟪e, v₂⟫| ≤ M₂ :=
    (abs_real_inner_le_norm e v₂).trans (by rw [he, one_mul]; exact hv2)
  have hinv_approx := abs_inv_norm_sub_quad_le hK hM2 hh0 hh1 hsmall hudiff hule hu1_le
    hu4_bd hinner_ev2
  have hres := normInv_smul_o5_terms_bound hw_norm hinv_approx hh0 hh1 hM2 hA hK he hv2
    hv4 hw hu4_bd
  have hc4_eq : 3 / 2 * ⟪e, v₂⟫ ^ 2 - (‖v₂‖ ^ 2 + 2 * ⟪e, v₄⟫) / 2 =
      3 / 2 * ⟪e, v₂⟫ ^ 2 - ‖v₂‖ ^ 2 / 2 - ⟪e, v₄⟫ := by ring
  have hp4_eq : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rwa [← hc4_eq, ← hp4_eq]

end HigherOrderNormalization

section ChordAndTurningTanHalfExpansions

/-- Helper: `ContinuousAt (iteratedDeriv k f) x` from `ContDiffAt ℝ n f x` with `k ≤ n`. -/
private lemma continuousAt_iteratedDeriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} {n : WithTop ℕ∞} {k : ℕ}
    (hf : ContDiffAt ℝ n f x) (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousAt (iteratedDeriv k f) x := by
  have hc := hf.continuousAt_iteratedFDeriv hk
  have hnorm : ContinuousAt (fun t ↦
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) E (fun _ ↦ (1 : ℝ))
        (iteratedFDeriv ℝ k f t)) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) E
      (fun _ ↦ (1 : ℝ))).continuous.continuousAt.comp hc
  simpa only [ContinuousMultilinearMap.apply_apply, ← iteratedDeriv_eq_iteratedFDeriv]
    using hnorm

/-- Symmetric Taylor remainder of `f` about `m`:
`f(m + d) - f(m - d) = 2 (d f'(m) + d^3 f'''(m) / 6 + d^5 f^{(5)}(m) / 120) + O(d^6)`. -/
private lemma symmetric_diff_taylor6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b m d C : ℝ}
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 6 f y)
    (hm1 : m - d ∈ Icc a b) (hm2 : m + d ∈ Icc a b) (hd : 0 ≤ d)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv 6 f y‖ ≤ C) :
    ‖f (m + d) - f (m - d) -
        ((2 * d) • deriv f m + (d ^ 3 / 3) • iteratedDeriv 3 f m +
          (d ^ 5 / 60) • iteratedDeriv 5 f m)‖ ≤
      (C / 60) * d ^ 6 := by
  have hm : m ∈ Icc a b := ⟨by linarith [hm1.1, hm2.1], by linarith [hm1.2, hm2.2]⟩
  have h1 := uniform_taylor_remainder_bound (n := 5) hf hm hm2 hC
  have h2 := uniform_taylor_remainder_bound (n := 5) hf hm hm1 hC
  have habs1 : |m + d - m| ^ 6 = d ^ 6 := by
    rw [add_sub_cancel_left, abs_of_nonneg hd]
  have habs2 : |m - d - m| ^ 6 = d ^ 6 := by
    rw [show m - d - m = -d by ring, abs_neg, abs_of_nonneg hd]
  rw [habs1] at h1
  rw [habs2] at h2
  have hsum1 : ∑ k ∈ Finset.range 6,
        ((Nat.factorial k : ℝ)⁻¹ * (m + d - m) ^ k) • iteratedDeriv k f m =
      f m + d • deriv f m + (d ^ 2 / 2) • iteratedDeriv 2 f m +
        (d ^ 3 / 6) • iteratedDeriv 3 f m + (d ^ 4 / 24) • iteratedDeriv 4 f m +
        (d ^ 5 / 120) • iteratedDeriv 5 f m := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    norm_num
    module
  have hsum2 : ∑ k ∈ Finset.range 6,
        ((Nat.factorial k : ℝ)⁻¹ * (m - d - m) ^ k) • iteratedDeriv k f m =
      f m - d • deriv f m + (d ^ 2 / 2) • iteratedDeriv 2 f m -
        (d ^ 3 / 6) • iteratedDeriv 3 f m + (d ^ 4 / 24) • iteratedDeriv 4 f m -
        (d ^ 5 / 120) • iteratedDeriv 5 f m := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      show m - d - m = -d by ring, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    norm_num
    module
  rw [hsum1] at h1
  rw [hsum2] at h2
  have hsplit : f (m + d) - f (m - d) -
        ((2 * d) • deriv f m + (d ^ 3 / 3) • iteratedDeriv 3 f m +
          (d ^ 5 / 60) • iteratedDeriv 5 f m) =
      (f (m + d) - (f m + d • deriv f m + (d ^ 2 / 2) • iteratedDeriv 2 f m +
        (d ^ 3 / 6) • iteratedDeriv 3 f m + (d ^ 4 / 24) • iteratedDeriv 4 f m +
        (d ^ 5 / 120) • iteratedDeriv 5 f m)) -
      (f (m - d) - (f m - d • deriv f m + (d ^ 2 / 2) • iteratedDeriv 2 f m -
        (d ^ 3 / 6) • iteratedDeriv 3 f m + (d ^ 4 / 24) • iteratedDeriv 4 f m -
        (d ^ 5 / 120) • iteratedDeriv 5 f m)) := by
    module
  rw [hsplit]
  have hle := (norm_sub_le _ _).trans (add_le_add h1 h2)
  refine hle.trans_eq ?_
  norm_num [Nat.factorial]
  ring

/-- The $O(h^4)$ vector coefficient in the expansion of `chordUnitTangent γ s h` about `m`. -/
noncomputable def chordUnitTangentCoeff4 (γ : ℝ → ℝ³) (m : ℝ) : ℝ³ :=
  let v₂ : ℝ³ := (1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) m
  let v₄ : ℝ³ := (1 / 1920 : ℝ) • iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) m
  v₄ - ⟪InnerProductGeometry.curveTangent γ m, v₂⟫ • v₂ +
    (3 / 2 * ⟪InnerProductGeometry.curveTangent γ m, v₂⟫ ^ 2 -
      ‖v₂‖ ^ 2 / 2 - ⟪InnerProductGeometry.curveTangent γ m, v₄⟫) •
      InnerProductGeometry.curveTangent γ m

/-- Uniform $O(h^5)$ expansion of `chordUnitTangent γ s h` about `m = s + h / 2`. -/
theorem chordUnitTangent_expansion_o5 {γ : ℝ → ℝ³} {I : Set ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖chordUnitTangent γ s h -
            (InnerProductGeometry.curveTangent γ (s + h / 2) +
              h ^ 2 • ((1 / 24 : ℝ) •
                (iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2) -
                  ⟪InnerProductGeometry.curveTangent γ (s + h / 2),
                    iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)⟫ •
                    InnerProductGeometry.curveTangent γ (s + h / 2))) +
              h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2))‖ ≤ C * h ^ 5 := by
  have hcont6 : ∀ y ∈ Icc a b, ContinuousAt (iteratedDeriv 6 γ) y := fun y hy ↦
    continuousAt_iteratedDeriv_of_contDiffAt (contDiffAt_of_mem_interior hγ (hJ hy)) (by norm_num)
  have hcont5 : ∀ y ∈ Icc a b, ContinuousAt (iteratedDeriv 5 γ) y := fun y hy ↦
    continuousAt_iteratedDeriv_of_contDiffAt (contDiffAt_of_mem_interior hγ (hJ hy)) (by norm_num)
  have hcont3 : ∀ y ∈ Icc a b, ContinuousAt (iteratedDeriv 3 γ) y := fun y hy ↦
    continuousAt_iteratedDeriv_of_contDiffAt (contDiffAt_of_mem_interior hγ (hJ hy)) (by norm_num)
  obtain ⟨M6, hM6_nn, hM6⟩ := uniform_norm_bound_on_Icc hab hcont6
  obtain ⟨M5, hM5_nn, hM5⟩ := uniform_norm_bound_on_Icc hab hcont5
  obtain ⟨M3, hM3_nn, hM3⟩ := uniform_norm_bound_on_Icc hab hcont3
  let M₂ := (1 / 24 : ℝ) * M3
  let M₄ := (1 / 1920 : ℝ) * M5
  let R := M6 / 3840
  let A := (M₂ + M₄) ^ 2 + 2 * M₄ + 2 * (1 + M₂ + M₄) * R + R ^ 2
  let K := 2 * M₂ + 2 * A
  have hM2_nn : 0 ≤ M₂ := by positivity
  have hM4_nn : 0 ≤ M₄ := by positivity
  have hR_nn : 0 ≤ R := by positivity
  have hK_pos : 0 < 2 * K + 1 := by positivity
  let h₀ := min 1 (1 / √(2 * K + 1))
  have hh0_pos : 0 < h₀ := lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hK_pos))
  refine ⟨h₀, (2 * K ^ 3 + A / 2 + 3 / 8 * (A + 4 * M₂ * A + A ^ 2)) * (1 + M₂ + M₄ + R) +
      (1 + M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * R + (3 / 2 * M₂ ^ 2 + A / 2) * M₂ +
      (M₂ + (3 / 2 * M₂ ^ 2 + A / 2)) * M₄, hh0_pos, by positivity, ?_⟩
  intro s h hh_pos hh_lt hs hsh
  have hh_le1 : h ≤ 1 := (hh_lt.le).trans (min_le_left _ _)
  have hh_sq_lt : h ^ 2 ≤ (1 / √(2 * K + 1)) ^ 2 := by
    have h1 : h ≤ 1 / √(2 * K + 1) := (hh_lt.le).trans (min_le_right _ _)
    exact sq_le_sq' (by linarith) h1
  have hsmall : K * h ^ 2 ≤ 1 / 2 := by
    have hsq : (1 / √(2 * K + 1)) ^ 2 = 1 / (2 * K + 1) := by
      rw [div_pow, one_pow, Real.sq_sqrt hK_pos.le]
    rw [hsq] at hh_sq_lt
    calc K * h ^ 2 ≤ K * (1 / (2 * K + 1)) := mul_le_mul_of_nonneg_left hh_sq_lt (by positivity)
      _ = K / (2 * K + 1) := by ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hm_mem : s + h / 2 ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hsh.2]⟩
  have hm_sub : (s + h / 2) - h / 2 ∈ Icc a b := by
    simpa [add_sub_cancel_right] using hs
  have hm_add : (s + h / 2) + h / 2 ∈ Icc a b := by
    simpa [show s + h / 2 + h / 2 = s + h by ring] using hsh
  have hγ6 : ∀ y ∈ Icc a b, ContDiffAt ℝ 6 γ y := fun y hy ↦
    contDiffAt_of_mem_interior hγ (hJ hy)
  have htay := symmetric_diff_taylor6 hγ6 hm_sub hm_add (by linarith) hM6
  have hT_ev : deriv γ =ᶠ[nhds (s + h / 2)] InnerProductGeometry.curveTangent γ := by
    filter_upwards [isOpen_interior.mem_nhds (hJ hm_mem)] with t ht
    rw [InnerProductGeometry.curveTangent_def, hunit t (interior_subset ht), inv_one, one_smul]
  have hid3 : iteratedDeriv 3 γ (s + h / 2) =
      iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2) := by
    change iteratedDeriv (2 + 1) γ (s + h / 2) = _
    rw [iteratedDeriv_succ', hT_ev.iteratedDeriv_eq]
  have hid5 : iteratedDeriv 5 γ (s + h / 2) =
      iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) (s + h / 2) := by
    change iteratedDeriv (4 + 1) γ (s + h / 2) = _
    rw [iteratedDeriv_succ', hT_ev.iteratedDeriv_eq]
  have hscale : ‖h⁻¹ • (γ (s + h) - γ s) -
        (InnerProductGeometry.curveTangent γ (s + h / 2) +
          h ^ 2 • ((1 / 24 : ℝ) •
            iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)) +
          h ^ 4 • ((1 / 1920 : ℝ) •
            iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) (s + h / 2)))‖ ≤
      R * h ^ 5 := by
    have heq1 : (s + h / 2) + h / 2 = s + h := by ring
    have heq2 : (s + h / 2) - h / 2 = s := by ring
    rw [heq1, heq2] at htay
    have hunit_m := hunit (s + h / 2) (interior_subset (hJ hm_mem))
    have hsm := norm_smul h⁻¹
      (γ (s + h) - γ s -
        ((2 * (h / 2)) • deriv γ (s + h / 2) + ((h / 2) ^ 3 / 3) • iteratedDeriv 3 γ (s + h / 2) +
          ((h / 2) ^ 5 / 60) • iteratedDeriv 5 γ (s + h / 2)))
    have hle := mul_le_mul_of_nonneg_left htay (norm_nonneg h⁻¹)
    rw [← hsm] at hle
    have hvec : h⁻¹ • (γ (s + h) - γ s -
          ((2 * (h / 2)) • deriv γ (s + h / 2) + ((h / 2) ^ 3 / 3) • iteratedDeriv 3 γ (s + h / 2) +
            ((h / 2) ^ 5 / 60) • iteratedDeriv 5 γ (s + h / 2))) =
        h⁻¹ • (γ (s + h) - γ s) -
          (InnerProductGeometry.curveTangent γ (s + h / 2) +
            h ^ 2 • ((1 / 24 : ℝ) •
              iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)) +
            h ^ 4 • ((1 / 1920 : ℝ) •
              iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) (s + h / 2))) := by
      have hderiv_eq : deriv γ (s + h / 2) = InnerProductGeometry.curveTangent γ (s + h / 2) := by
        rw [InnerProductGeometry.curveTangent_def, hunit_m, inv_one, one_smul]
      rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        hderiv_eq, hid3, hid5]
      have ha : h⁻¹ * (2 * (h / 2)) = 1 := by field_simp [hh_pos.ne']
      have hb : h⁻¹ * ((h / 2) ^ 3 / 3) = h ^ 2 * (1 / 24) := by field_simp [hh_pos.ne']; ring
      have hc : h⁻¹ * ((h / 2) ^ 5 / 60) = h ^ 4 * (1 / 1920) := by field_simp [hh_pos.ne']; ring
      rw [ha, hb, hc, one_smul]
    rw [hvec] at hle
    refine hle.trans_eq ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos]
    dsimp only [R]
    field_simp [hh_pos.ne']
    ring
  have hchord_eq : chordUnitTangent γ s h =
      ‖h⁻¹ • (γ (s + h) - γ s)‖⁻¹ • (h⁻¹ • (γ (s + h) - γ s)) := by
    rw [chordUnitTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos,
      mul_inv, inv_inv, smul_smul, mul_right_comm, mul_inv_cancel₀ hh_pos.ne', one_mul]
  have he_norm : ‖InnerProductGeometry.curveTangent γ (s + h / 2)‖ = 1 := by
    rw [InnerProductGeometry.curveTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      hunit (s + h / 2) (interior_subset (hJ hm_mem)), inv_one, mul_one]
  have hv2_bd : ‖(1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)‖ ≤
      M₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← hid3]
    exact mul_le_mul_of_nonneg_left (hM3 (s + h / 2) hm_mem) (by norm_num)
  have hv4_bd :
      ‖(1 / 1920 : ℝ) • iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) (s + h / 2)‖ ≤
        M₄ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← hid5]
    exact mul_le_mul_of_nonneg_left (hM5 (s + h / 2) hm_mem) (by norm_num)
  have hnorm_res := normInv_smul_add_o5_expansion rfl rfl he_norm hh_pos hh_le1 hM2_nn hM4_nn hR_nn
    hv2_bd hv4_bd hscale hsmall
  rw [← hchord_eq] at hnorm_res
  have hlin : (1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2) -
        ⟪InnerProductGeometry.curveTangent γ (s + h / 2),
          (1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)⟫ •
          InnerProductGeometry.curveTangent γ (s + h / 2) =
      (1 / 24 : ℝ) • (iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2) -
        ⟪InnerProductGeometry.curveTangent γ (s + h / 2),
          iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)⟫ •
          InnerProductGeometry.curveTangent γ (s + h / 2)) := by
    rw [real_inner_smul_right, smul_sub, smul_smul]
  rw [hlin, ← chordUnitTangentCoeff4] at hnorm_res
  exact hnorm_res

/-- Helper: continuity of `chordUnitTangentCoeff4 γ` at any interior point `y`. -/
private lemma continuousAt_chordUnitTangentCoeff4 {γ : ℝ → ℝ³} {I : Set ℝ} {y : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hy : y ∈ interior I) :
    ContinuousAt (chordUnitTangentCoeff4 γ) y := by
  have hT5 : ContDiffAt ℝ 5 (InnerProductGeometry.curveTangent γ) y :=
    contDiffAt_curveTangent_of_mem_interior hγ hunit hy
  have hT2 : ContinuousAt (fun t ↦ (1 / 24 : ℝ) •
      iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) t) y :=
    continuousAt_const.fun_smul
      (continuousAt_iteratedDeriv_of_contDiffAt (k := 2) hT5 (by norm_num))
  have hT4 : ContinuousAt (fun t ↦ (1 / 1920 : ℝ) •
      iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) t) y :=
    continuousAt_const.fun_smul
      (continuousAt_iteratedDeriv_of_contDiffAt (k := 4) hT5 (by norm_num))
  have hT0 : ContinuousAt (InnerProductGeometry.curveTangent γ) y := hT5.continuousAt
  have hdot2 : ContinuousAt (fun t ↦
      ⟪InnerProductGeometry.curveTangent γ t,
        (1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) t⟫) y :=
    hT0.inner hT2
  have hdot4 : ContinuousAt (fun t ↦
      ⟪InnerProductGeometry.curveTangent γ t,
        (1 / 1920 : ℝ) • iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) t⟫) y :=
    hT0.inner hT4
  have hnorm2 : ContinuousAt (fun t ↦
      ‖(1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) t‖ ^ 2) y :=
    hT2.norm.pow 2
  have hcoeff : ContinuousAt (fun t ↦
      3 / 2 * ⟪InnerProductGeometry.curveTangent γ t,
        (1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) t⟫ ^ 2 -
        ‖(1 / 24 : ℝ) • iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) t‖ ^ 2 / 2 -
        ⟪InnerProductGeometry.curveTangent γ t,
          (1 / 1920 : ℝ) • iteratedDeriv 4 (InnerProductGeometry.curveTangent γ) t⟫) y :=
    ((continuousAt_const.fun_mul (hdot2.pow 2)).sub (hnorm2.div_const 2)).sub hdot4
  exact (hT4.sub (hdot2.smul hT2)).add (hcoeff.smul hT0)

/-- Uniform $O(h^4)$ expansion of `chordUnitTangent γ s h` about `m = s + h / 2`:
$T_i^h = T(m) + \frac{h^2}{24}(\kappa'(m) N(m) + \kappa(m)\tau(m) B(m)) + O(h^4)$. -/
theorem chordUnitTangent_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖chordUnitTangent γ s h -
            (InnerProductGeometry.curveTangent γ (s + h / 2) +
              h ^ 2 • ((1 / 24 : ℝ) •
                (deriv (InnerProductGeometry.frenetCurvature γ) (s + h / 2) •
                  InnerProductGeometry.principalNormal γ (s + h / 2) +
                (InnerProductGeometry.frenetCurvature γ (s + h / 2) *
                  InnerProductGeometry.frenetTorsion γ (s + h / 2)) •
                  InnerProductGeometry.curveBinormal γ (s + h / 2))))‖ ≤ C * h ^ 4 := by
  obtain ⟨h₀, C₅, hh0, hC5, h5⟩ := chordUnitTangent_expansion_o5 hγ hunit hJ hab
  obtain ⟨M₄, hM4_nn, hM4⟩ := uniform_norm_bound_on_Icc hab
    (fun y hy ↦ continuousAt_chordUnitTangentCoeff4 hγ hunit (hJ hy))
  refine ⟨min h₀ 1, C₅ + M₄, lt_min hh0 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hs hsh
  have hh_lt0 : h < h₀ := hh_lt.trans_le (min_le_left _ _)
  have hh_le1 : h ≤ 1 := (hh_lt.le).trans (min_le_right _ _)
  have hm_mem : s + h / 2 ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hsh.2]⟩
  have h5s := h5 hh_pos hh_lt0 hs hsh
  have hT2_eq := iteratedDeriv_two_curveTangent_unitSpeed hγ hunit (hJ hm_mem)
    ((hκ₀.trans_le (hκ (s + h / 2) hm_mem)).ne')
  have hf := InnerProductGeometry.isRightHandedFrame3_frenetFrame
    (γ := γ) (t := s + h / 2)
    (by
      intro h0
      have := hunit (s + h / 2) (interior_subset (hJ hm_mem))
      rw [h0, norm_zero] at this; norm_num at this)
    ((InnerProductGeometry.frenetCurvature_pos_iff.mp
      (hκ₀.trans_le (hκ (s + h / 2) hm_mem))).2)
  have hperp : iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2) -
        ⟪InnerProductGeometry.curveTangent γ (s + h / 2),
          iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) (s + h / 2)⟫ •
          InnerProductGeometry.curveTangent γ (s + h / 2) =
      deriv (InnerProductGeometry.frenetCurvature γ) (s + h / 2) •
          InnerProductGeometry.principalNormal γ (s + h / 2) +
        (InnerProductGeometry.frenetCurvature γ (s + h / 2) *
          InnerProductGeometry.frenetTorsion γ (s + h / 2)) •
          InnerProductGeometry.curveBinormal γ (s + h / 2) := by
    rw [hT2_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, mul_one, mul_zero,
      mul_zero, add_zero, add_zero]
    module
  rw [hperp] at h5s
  have hsplit : chordUnitTangent γ s h -
        (InnerProductGeometry.curveTangent γ (s + h / 2) +
          h ^ 2 • ((1 / 24 : ℝ) •
            (deriv (InnerProductGeometry.frenetCurvature γ) (s + h / 2) •
              InnerProductGeometry.principalNormal γ (s + h / 2) +
            (InnerProductGeometry.frenetCurvature γ (s + h / 2) *
              InnerProductGeometry.frenetTorsion γ (s + h / 2)) •
              InnerProductGeometry.curveBinormal γ (s + h / 2)))) =
      (chordUnitTangent γ s h -
        (InnerProductGeometry.curveTangent γ (s + h / 2) +
          h ^ 2 • ((1 / 24 : ℝ) •
            (deriv (InnerProductGeometry.frenetCurvature γ) (s + h / 2) •
              InnerProductGeometry.principalNormal γ (s + h / 2) +
            (InnerProductGeometry.frenetCurvature γ (s + h / 2) *
              InnerProductGeometry.frenetTorsion γ (s + h / 2)) •
              InnerProductGeometry.curveBinormal γ (s + h / 2))) +
          h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2))) +
        h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2) := by
    module
  rw [hsplit]
  have hn := norm_add_le
    (chordUnitTangent γ s h -
      (InnerProductGeometry.curveTangent γ (s + h / 2) +
        h ^ 2 • ((1 / 24 : ℝ) •
          (deriv (InnerProductGeometry.frenetCurvature γ) (s + h / 2) •
            InnerProductGeometry.principalNormal γ (s + h / 2) +
          (InnerProductGeometry.frenetCurvature γ (s + h / 2) *
            InnerProductGeometry.frenetTorsion γ (s + h / 2)) •
            InnerProductGeometry.curveBinormal γ (s + h / 2))) +
        h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2)))
    (h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2))
  have hh5_le : h ^ 5 ≤ h ^ 4 := h_pow_le_pow hh_pos.le hh_le1 (by omega)
  have hterm4 : ‖h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2)‖ ≤ M₄ * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh_pos.le 4)]
    exact (mul_le_mul_of_nonneg_left (hM4 (s + h / 2) hm_mem) (pow_nonneg hh_pos.le 4)).trans_eq
      (mul_comm _ _)
  calc ‖_‖ ≤ C₅ * h ^ 5 + M₄ * h ^ 4 := hn.trans (add_le_add h5s hterm4)
    _ ≤ C₅ * h ^ 4 + M₄ * h ^ 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hh5_le hC5) le_rfl
    _ = (C₅ + M₄) * h ^ 4 := by ring

end ChordAndTurningTanHalfExpansions
end Papers.arxiv_2609_00673
