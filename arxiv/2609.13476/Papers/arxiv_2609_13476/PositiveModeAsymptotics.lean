module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13476.StrayEigenvalues

/-!
# Uniform Endpoint Asymptotics for Positive Quotient Modes

This module formalizes the uniform spectral-gap separation and endpoint eigenvector product
asymptotics for the positive modes of $\widetilde{B}_t = \frac{1}{n} B_t(n, d_n)$ from Section 2
of Koyar Afrasyab, *"Edge-addition monotonicity of positive $p$-energy fails for every $p \ge 1$"*
(`arXiv:2609.13476`).

## Main declarations

- `Papers.arxiv_2609_13476.spectralGap`: quarter-minimum spectral separation `γ` of
  `limitQuotientEigenvalue k c`.
- `Papers.arxiv_2609_13476.spectralGap_pos`: strict positivity of `spectralGap k c` when
  `2 ≤ k`, `0 < c`, and `limitQuotient k c` has no zero eigenvalue.
- `Papers.arxiv_2609_13476.pos_mode_uniform_asymp`: uniform positive separation, simplicity,
  and uniform convergence `n * v 0 * v (k + 1) → w_j 0 * w_j (k - 1) / θ_j ^ 2` for every
  positive limit mode `m < limitPosCount k c`.

## Source correspondence

Corresponds to `arXiv:2609.13476` (`main.tex`, Section 2, lines 138–188):
- Spectral separation parameter `\gamma` (lines 139–141): `spectralGap`, `spectralGap_pos`.
- Uniform simplicity and endpoint eigenvector asymptotics `\eqref{eq:endpoint-small}`--
  `\eqref{eq:uniform-xz}` (lines 151–188): `pos_mode_uniform_asymp`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_13476

section PositiveModes

/-- Quarter-minimum spectral gap `γ` of the eigenvalues `limitQuotientEigenvalue k c` from zero
and from one another (`main.tex`, lines 139–141). -/
noncomputable def spectralGap (k : ℕ) (c : ℝ) : ℝ :=
  if hk : k = 0 then 1 else
    (1 / 4) * min
      ((Finset.univ : Finset (Fin k)).inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
        fun j ↦ |limitQuotientEigenvalue k c j|)
      (if hk2 : k = 1 then 1 else
        ((Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).inf'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
          fun p ↦ |limitQuotientEigenvalue k c p.1 - limitQuotientEigenvalue k c p.2|))

/-- Strict positivity of `spectralGap k c` when `2 ≤ k`, `0 < c`, and `limitQuotient k c` has no
zero eigenvalue. -/
theorem spectralGap_pos {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) : 0 < spectralGap k c := by
  rw [spectralGap, dite_eq_right (by omega : k ≠ 0), dite_eq_right (by omega : k ≠ 1)]
  refine mul_pos (by norm_num) (lt_min ?_ ?_)
  · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ abs_pos.mpr (hQ j)
  · refine (Finset.lt_inf'_iff _).mpr fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact abs_pos.mpr (sub_ne_zero.mpr ((limitQuotientEigenvalue_strictAnti_of_pos hc0).injective.ne
      hp))

private lemma spectralGap_le_abs {k : ℕ} (hk : 2 ≤ k) (c : ℝ) (j : Fin k) :
    4 * spectralGap k c ≤ |limitQuotientEigenvalue k c j| := by
  rw [spectralGap, dite_eq_right (by omega : k ≠ 0), dite_eq_right (by omega : k ≠ 1)]
  have hm := min_le_left
    ((Finset.univ : Finset (Fin k)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun l ↦ |limitQuotientEigenvalue k c l|)
    ((Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      fun p ↦ |limitQuotientEigenvalue k c p.1 - limitQuotientEigenvalue k c p.2|)
  have hi := Finset.inf'_le (fun l : Fin k ↦ |limitQuotientEigenvalue k c l|) (Finset.mem_univ j)
  linarith

private lemma spectralGap_le_diff {k : ℕ} (hk : 2 ≤ k) (c : ℝ) {i j : Fin k} (hij : i ≠ j) :
    4 * spectralGap k c ≤ |limitQuotientEigenvalue k c i - limitQuotientEigenvalue k c j| := by
  rw [spectralGap, dite_eq_right (by omega : k ≠ 0), dite_eq_right (by omega : k ≠ 1)]
  have hm := min_le_right
    ((Finset.univ : Finset (Fin k)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun l ↦ |limitQuotientEigenvalue k c l|)
    ((Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      fun p ↦ |limitQuotientEigenvalue k c p.1 - limitQuotientEigenvalue k c p.2|)
  have hi := Finset.inf'_le
    (fun p : Fin k × Fin k ↦ |limitQuotientEigenvalue k c p.1 - limitQuotientEigenvalue k c p.2|)
    (by simp [hij] : (i, j) ∈ Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2)
  linarith

private lemma real_endpoint_prod_bound {n t γ μ θ x z y₀ yₖ w₀ wₖ σ δ₁ δ₂ : ℝ}
    (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hμ : 2 * γ ≤ μ) (hθ : 4 * γ ≤ θ)
    (hx_bd : |x| ≤ 1) (hz_bd : |z| ≤ 1) (hw₀ : |w₀| ≤ 1) (hwₖ : |wₖ| ≤ 1)
    (hx_eq : μ * x = (Real.sqrt n)⁻¹ * y₀ + (t / n) * z)
    (hz_eq : μ * z = (Real.sqrt n)⁻¹ * yₖ + (t / n) * x)
    (hy₀ : |y₀ - σ * w₀| ≤ δ₁) (hyₖ : |yₖ - σ * wₖ| ≤ δ₁)
    (hσ : |σ ^ 2 - 1| ≤ δ₂) (hσ_bd : |σ| ≤ 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    |n * x * z - w₀ * wₖ / θ ^ 2| ≤
      (1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ)) * (1 / γ + 1 / (2 * γ * Real.sqrt n) +
        δ₁ / (2 * γ) + 1 / γ) +
      (δ₂ / (4 * γ ^ 2) + |μ - θ| * (μ + θ) / (μ ^ 2 * θ ^ 2)) := by
  have hn_pos : 0 < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  have hndiv : Real.sqrt n * (Real.sqrt n)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
  have hsn_div : Real.sqrt n * (t / n) = t / Real.sqrt n := by
    calc Real.sqrt n * (t / n) = Real.sqrt n * (t / (Real.sqrt n * Real.sqrt n)) := by rw [hsqn]
      _ = t / Real.sqrt n := by field_simp
  have hμ_pos : 0 < μ := by linarith
  have hθ_pos : 0 < θ := by linarith
  set u := Real.sqrt n * x
  set v := Real.sqrt n * z
  set u₀ := σ * w₀ / μ
  set v₀ := σ * wₖ / μ
  have huv_eq : n * x * z = u * v := by
    calc n * x * z = (Real.sqrt n * Real.sqrt n) * x * z := by rw [hsqn]
      _ = u * v := by ring
  have hux : u - y₀ / μ = (t / Real.sqrt n * z) / μ := by
    have h1 : μ * u = y₀ + (t / Real.sqrt n) * z := by
      calc μ * (Real.sqrt n * x) = Real.sqrt n * (μ * x) := by ring
        _ = Real.sqrt n * ((Real.sqrt n)⁻¹ * y₀ + (t / n) * z) := by rw [hx_eq]
        _ = (Real.sqrt n * (Real.sqrt n)⁻¹) * y₀ + (Real.sqrt n * (t / n)) * z := by ring
        _ = y₀ + (t / Real.sqrt n) * z := by rw [hndiv, one_mul, hsn_div]
    calc u - y₀ / μ = (μ * u - y₀) / μ := by field_simp
      _ = (t / Real.sqrt n * z) / μ := by rw [h1]; ring
  have hvz : v - yₖ / μ = (t / Real.sqrt n * x) / μ := by
    have h1 : μ * v = yₖ + (t / Real.sqrt n) * x := by
      calc μ * (Real.sqrt n * z) = Real.sqrt n * (μ * z) := by ring
        _ = Real.sqrt n * ((Real.sqrt n)⁻¹ * yₖ + (t / n) * x) := by rw [hz_eq]
        _ = (Real.sqrt n * (Real.sqrt n)⁻¹) * yₖ + (Real.sqrt n * (t / n)) * x := by ring
        _ = yₖ + (t / Real.sqrt n) * x := by rw [hndiv, one_mul, hsn_div]
    calc v - yₖ / μ = (μ * v - yₖ) / μ := by field_simp
      _ = (t / Real.sqrt n * x) / μ := by rw [h1]; ring
  have hdu : |u - u₀| ≤ 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ) := by
    have h1 : |u - y₀ / μ| ≤ 1 / (2 * γ * Real.sqrt n) := by
      rw [hux, abs_div, abs_mul, abs_div, abs_of_nonneg ht0,
        abs_of_pos hsqrt_pos, abs_of_pos hμ_pos]
      calc (t / Real.sqrt n * |z|) / μ ≤ (1 / Real.sqrt n * 1) / (2 * γ) := by gcongr
        _ = 1 / (2 * γ * Real.sqrt n) := by ring
    have h2 : |y₀ / μ - u₀| ≤ δ₁ / (2 * γ) := by
      rw [show y₀ / μ - u₀ = (y₀ - σ * w₀) / μ by ring, abs_div, abs_of_pos hμ_pos]
      exact (div_le_div_of_nonneg_right hy₀ hμ_pos.le).trans
        (div_le_div_of_nonneg_left hδ₁ (by positivity) hμ)
    calc |u - u₀| = |(u - y₀ / μ) + (y₀ / μ - u₀)| := by ring_nf
      _ ≤ |u - y₀ / μ| + |y₀ / μ - u₀| := abs_add_le _ _
      _ ≤ 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ) := add_le_add h1 h2
  have hdv : |v - v₀| ≤ 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ) := by
    have h1 : |v - yₖ / μ| ≤ 1 / (2 * γ * Real.sqrt n) := by
      rw [hvz, abs_div, abs_mul, abs_div, abs_of_nonneg ht0,
        abs_of_pos hsqrt_pos, abs_of_pos hμ_pos]
      calc (t / Real.sqrt n * |x|) / μ ≤ (1 / Real.sqrt n * 1) / (2 * γ) := by gcongr
        _ = 1 / (2 * γ * Real.sqrt n) := by ring
    have h2 : |yₖ / μ - v₀| ≤ δ₁ / (2 * γ) := by
      rw [show yₖ / μ - v₀ = (yₖ - σ * wₖ) / μ by ring, abs_div, abs_of_pos hμ_pos]
      exact (div_le_div_of_nonneg_right hyₖ hμ_pos.le).trans
        (div_le_div_of_nonneg_left hδ₁ (by positivity) hμ)
    calc |v - v₀| = |(v - yₖ / μ) + (yₖ / μ - v₀)| := by ring_nf
      _ ≤ |v - yₖ / μ| + |yₖ / μ - v₀| := abs_add_le _ _
      _ ≤ 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ) := add_le_add h1 h2
  have hu₀_bd : |u₀| ≤ 1 / γ := by
    rw [show u₀ = σ * w₀ / μ by rfl, abs_div, abs_mul, abs_of_pos hμ_pos]
    calc |σ| * |w₀| / μ ≤ (2 * 1) / (2 * γ) := by gcongr
      _ = 1 / γ := by field_simp
  have hv₀_bd : |v₀| ≤ 1 / γ := by
    rw [show v₀ = σ * wₖ / μ by rfl, abs_div, abs_mul, abs_of_pos hμ_pos]
    calc |σ| * |wₖ| / μ ≤ (2 * 1) / (2 * γ) := by gcongr
      _ = 1 / γ := by field_simp
  have hv_bd : |v| ≤ 1 / γ + 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ) := by
    have := abs_sub_abs_le_abs_sub v v₀; linarith
  have hdiff1 : |u * v - u₀ * v₀| ≤
      (1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ)) *
        (1 / γ + 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ) + 1 / γ) := by
    have hsplit : u * v - u₀ * v₀ = (u - u₀) * v + u₀ * (v - v₀) := by ring
    rw [hsplit]
    calc |(u - u₀) * v + u₀ * (v - v₀)|
        ≤ |(u - u₀) * v| + |u₀ * (v - v₀)| := abs_add_le _ _
      _ = |u - u₀| * |v| + |u₀| * |v - v₀| := by rw [abs_mul (u - u₀) v, abs_mul u₀ (v - v₀)]
      _ ≤ (1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ)) *
            (1 / γ + 1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ)) +
          (1 / γ) * (1 / (2 * γ * Real.sqrt n) + δ₁ / (2 * γ)) := by gcongr
      _ = _ := by ring
  have hdiff2 : |u₀ * v₀ - w₀ * wₖ / μ ^ 2| ≤ δ₂ / (4 * γ ^ 2) := by
    rw [show u₀ * v₀ - w₀ * wₖ / μ ^ 2 = (σ ^ 2 - 1) * (w₀ * wₖ) / μ ^ 2 by ring,
      abs_div, abs_mul, abs_mul, abs_sq]
    calc |σ ^ 2 - 1| * (|w₀| * |wₖ|) / μ ^ 2
        ≤ δ₂ * (1 * 1) / (2 * γ) ^ 2 := by gcongr
      _ = δ₂ / (4 * γ ^ 2) := by ring
  have hdiff3 : |w₀ * wₖ / μ ^ 2 - w₀ * wₖ / θ ^ 2| ≤ |μ - θ| * (μ + θ) / (μ ^ 2 * θ ^ 2) := by
    rw [show w₀ * wₖ / μ ^ 2 - w₀ * wₖ / θ ^ 2 =
        (w₀ * wₖ) * ((θ - μ) * (μ + θ)) / (μ ^ 2 * θ ^ 2) by field_simp; ring,
      abs_div, abs_mul, abs_mul, abs_mul, abs_sub_comm θ μ, abs_of_pos (by positivity : 0 < μ + θ),
      abs_of_pos (by positivity : 0 < μ ^ 2 * θ ^ 2)]
    calc |w₀| * |wₖ| * (|μ - θ| * (μ + θ)) / (μ ^ 2 * θ ^ 2)
        ≤ 1 * 1 * (|μ - θ| * (μ + θ)) / (μ ^ 2 * θ ^ 2) := by gcongr
      _ = |μ - θ| * (μ + θ) / (μ ^ 2 * θ ^ 2) := by ring
  rw [huv_eq]
  have htri := abs_add_three (u * v - u₀ * v₀) (u₀ * v₀ - w₀ * wₖ / μ ^ 2)
    (w₀ * wₖ / μ ^ 2 - w₀ * wₖ / θ ^ 2)
  have hsum : (u * v - u₀ * v₀) + (u₀ * v₀ - w₀ * wₖ / μ ^ 2) +
      (w₀ * wₖ / μ ^ 2 - w₀ * wₖ / θ ^ 2) = u * v - w₀ * wₖ / θ ^ 2 := by ring
  rw [hsum] at htri
  linarith

private lemma pos_mode_xz_bound {γ n t μ x z y₀ : ℝ} (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hγ : 0 < γ) (hμ : 2 * γ ≤ μ) (hy₀ : |y₀| ≤ 1) (hz : |z| ≤ 1)
    (heq : μ * x = (Real.sqrt n)⁻¹ * y₀ + (t / n) * z) :
    |x| ≤ (1 / γ) * (Real.sqrt n)⁻¹ := by
  have hn_pos : 0 < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_le_n : n⁻¹ ≤ (Real.sqrt n)⁻¹ := inv_anti₀ hsqrt_pos
    (Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩)
  have h1 : |μ * x| ≤ (Real.sqrt n)⁻¹ * |y₀| + (|t| / n) * |z| := by
    rw [heq]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_inv, abs_of_pos hsqrt_pos]
    · rw [abs_mul, abs_div, abs_of_pos hn_pos]
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
  have h2 : (Real.sqrt n)⁻¹ * |y₀| + (|t| / n) * |z| ≤ (Real.sqrt n)⁻¹ + n⁻¹ := by
    calc (Real.sqrt n)⁻¹ * |y₀| + (|t| / n) * |z|
        ≤ (Real.sqrt n)⁻¹ * 1 + (1 / n) * 1 := by gcongr
      _ = (Real.sqrt n)⁻¹ + n⁻¹ := by ring
  have h3 : (2 * γ) * |x| ≤ 2 * (Real.sqrt n)⁻¹ := by
    calc (2 * γ) * |x| ≤ |μ| * |x| := mul_le_mul_of_nonneg_right
          (by rw [abs_of_pos (by linarith)]; exact hμ) (abs_nonneg _)
      _ = |μ * x| := (abs_mul _ _).symm
      _ ≤ (Real.sqrt n)⁻¹ + n⁻¹ := h1.trans h2
      _ ≤ 2 * (Real.sqrt n)⁻¹ := by linarith
  calc |x| = (1 / (2 * γ)) * ((2 * γ) * |x|) := by field_simp
    _ ≤ (1 / (2 * γ)) * (2 * (Real.sqrt n)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 / γ) * (Real.sqrt n)⁻¹ := by ring

private lemma pos_mode_fourier_est {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {c γ μ : ℝ}
    (hγ : 0 < γ) (j : Fin k) (hμ_close : |μ - limitQuotientEigenvalue k c j| < γ / 2)
    (hdiff_lim : ∀ l : Fin k, l ≠ j →
      4 * γ ≤ |limitQuotientEigenvalue k c l - limitQuotientEigenvalue k c j|)
    (hcn : ∀ l : Fin k, |(1 - (1 : ℝ) / (n : ℝ) + ((d : ℝ) / (n : ℝ)) *
      SimpleGraph.pathAdjEigenvalue k l) - limitQuotientEigenvalue k c l| < γ)
    {x z : ℝ} (hx_bd : |x| ≤ (1 / γ) * (Real.sqrt (n : ℝ))⁻¹)
    (hz_bd : |z| ≤ (1 / γ) * (Real.sqrt (n : ℝ))⁻¹)
    (y : EuclideanSpace ℝ (Fin k)) (hy_norm : x ^ 2 + ‖y‖ ^ 2 + z ^ 2 = 1)
    (hy_eq : (scaledCoreMatrix k n d - μ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ ⇑y =
      -(Real.sqrt (n : ℝ))⁻¹ •
        (fun i : Fin k ↦ (if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0))) :
    let σ := ⟪pathSineBasis k j, y⟫_ℝ
    |σ| ≤ 2 ∧ |σ ^ 2 - 1| ≤ (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ ∧
      ∀ a : Fin k, |y a - σ * pathSineVec k j a| ≤ (k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦
    -(Real.sqrt (n : ℝ))⁻¹ * ((if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0))
  have hyw : (scaledCoreMatrix k n d - μ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ ⇑y = ⇑w :=
    hy_eq.trans (by ext i; simp [w, Pi.smul_apply, smul_eq_mul])
  have hw_norm : ‖w‖ ≤ (2 / γ) * (n : ℝ)⁻¹ := by
    have h0_ne : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hw_sq : ‖w‖ ^ 2 ≤ ((2 / γ) * (n : ℝ)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin k, ‖w i‖ ^ 2 ≤ (n : ℝ)⁻¹ *
          ((if i.val = 0 then x ^ 2 else 0) + (if i.val = k - 1 then z ^ 2 else 0)) := fun i ↦ by
        simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, inv_pow, Real.sq_sqrt hn_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
        split_ifs with h0 hk1 <;> first | omega | simp
      calc ∑ i : Fin k, ‖w i‖ ^ 2
          ≤ ∑ i : Fin k, (n : ℝ)⁻¹ * ((if i.val = 0 then x ^ 2 else 0) +
              (if i.val = k - 1 then z ^ 2 else 0)) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ)⁻¹ * (x ^ 2 + z ^ 2) := by
            rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k) (fun b _ hb ↦ by
                simp [show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)]) (by simp),
              Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k) (fun b _ hb ↦ by
                simp [show b.val ≠ k - 1 from fun h ↦ hb (Fin.ext h)]) (by simp)]
            simp
        _ ≤ (n : ℝ)⁻¹ * (((1 / γ) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 +
              ((1 / γ) * (Real.sqrt (n : ℝ))⁻¹) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_nonneg.mpr hn_pos.le)
            · rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx_bd 2
            · rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz_bd 2
        _ = (2 / γ ^ 2) * (n : ℝ)⁻¹ ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
        _ ≤ ((2 / γ) * (n : ℝ)⁻¹) ^ 2 := by
            rw [mul_pow, show (2 / γ) ^ 2 = 4 / γ ^ 2 by ring]; gcongr; norm_num
    exact (abs_le_of_sq_le_sq' hw_sq (by positivity)).2
  have hcoeff_bd : ∀ l : Fin k, l ≠ j →
      |⟪pathSineBasis k l, y⟫_ℝ| ≤ (1 / γ ^ 2) * (n : ℝ)⁻¹ := fun l hlj ↦ by
    have hrel := inner_eq_sum_of_sub_mulVec μ y w hyw l
    set eig_n := 1 - (1 : ℝ) / (n : ℝ) + ((d : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k l
    have hdiff_ge : 2 * γ ≤ |eig_n - μ| := by
      have h1 := hdiff_lim l hlj
      have h2 := (hcn l).le
      have h3 := hμ_close.le
      have h4 : |limitQuotientEigenvalue k c l - limitQuotientEigenvalue k c j| ≤
          |limitQuotientEigenvalue k c l - eig_n| + |eig_n - μ| +
            |μ - limitQuotientEigenvalue k c j| := by
        have := abs_add_three (limitQuotientEigenvalue k c l - eig_n) (eig_n - μ)
          (μ - limitQuotientEigenvalue k c j)
        simpa only [sub_add_sub_cancel] using this
      rw [abs_sub_comm (limitQuotientEigenvalue k c l) eig_n] at h4; linarith
    have hw_l : |⟪pathSineBasis k l, w⟫_ℝ| ≤ ‖w‖ := by
      calc |⟪pathSineBasis k l, w⟫_ℝ| = ‖⟪pathSineBasis k l, w⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖pathSineBasis k l‖ * ‖w‖ := norm_inner_le_norm _ _
        _ = ‖w‖ := by rw [(pathSineBasis k).orthonormal.norm_eq_one l, one_mul]
    calc |⟪pathSineBasis k l, y⟫_ℝ|
        = (1 / (2 * γ)) * ((2 * γ) * |⟪pathSineBasis k l, y⟫_ℝ|) := by field_simp
      _ ≤ (1 / (2 * γ)) * (|eig_n - μ| * |⟪pathSineBasis k l, y⟫_ℝ|) := by gcongr
      _ = (1 / (2 * γ)) * |(eig_n - μ) * ⟪pathSineBasis k l, y⟫_ℝ| := by rw [abs_mul]
      _ = (1 / (2 * γ)) * |⟪pathSineBasis k l, w⟫_ℝ| := by rw [hrel]
      _ ≤ (1 / (2 * γ)) * ((2 / γ) * (n : ℝ)⁻¹) := by gcongr; exact hw_l.trans hw_norm
      _ = (1 / γ ^ 2) * (n : ℝ)⁻¹ := by ring
  set σ := ⟪pathSineBasis k j, y⟫_ℝ
  have hy_norm_le : ‖y‖ ≤ 1 := by
    have hsq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg x, sq_nonneg z]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hσ_bd : |σ| ≤ 2 := by
    have h1 : |σ| ≤ ‖y‖ := by
      calc |σ| = ‖⟪pathSineBasis k j, y⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖pathSineBasis k j‖ * ‖y‖ := norm_inner_le_norm _ _
        _ = ‖y‖ := by rw [(pathSineBasis k).orthonormal.norm_eq_one j, one_mul]
    linarith
  have hw_comp : ∀ (l a : Fin k), |pathSineVec k l a| ≤ 1 := fun l a ↦ by
    have hnorm : ‖pathSineBasis k l‖ = 1 := (pathSineBasis k).orthonormal.norm_eq_one l
    have hcoe : (pathSineBasis k l) a = pathSineVec k l a := congrFun (coe_pathSineBasis k l) a
    rw [← hcoe]; exact abs_apply_le_one_of_norm_eq_one hnorm a
  have hσ_sq : |σ ^ 2 - 1| ≤ (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ := by
    have hy_parseval : ‖y‖ ^ 2 = σ ^ 2 + ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ ^ 2 :=
      by
      have hp := (pathSineBasis k).sum_sq_norm_inner_right y
      simp only [Real.norm_eq_abs, sq_abs] at hp
      rw [← hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiff_eq : σ ^ 2 - 1 =
        -(x ^ 2 + z ^ 2 + ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ ^ 2) := by
      linarith
    have hnonneg :
        0 ≤ x ^ 2 + z ^ 2 + ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ ^ 2 := by
      positivity
    rw [hdiff_eq, abs_neg, abs_of_nonneg hnonneg]
    have hx_sq : x ^ 2 ≤ (1 / γ ^ 2) * (n : ℝ)⁻¹ := by
      rw [← sq_abs x]
      calc |x| ^ 2 ≤ ((1 / γ) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hx_bd 2
        _ = (1 / γ ^ 2) * (n : ℝ)⁻¹ := by rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
    have hz_sq : z ^ 2 ≤ (1 / γ ^ 2) * (n : ℝ)⁻¹ := by
      rw [← sq_abs z]
      calc |z| ^ 2 ≤ ((1 / γ) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hz_bd 2
        _ = (1 / γ ^ 2) * (n : ℝ)⁻¹ := by rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
    have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hinv_sq : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ := by
      calc (n : ℝ)⁻¹ ^ 2 = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := sq _
        _ ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hinv1 (by positivity)
        _ = (n : ℝ)⁻¹ := mul_one _
    have hsum_sq : ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ ^ 2 ≤
        ((k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ := by
      calc ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ ^ 2
          ≤ ∑ _l ∈ Finset.univ.erase j, (1 / γ ^ 4) * (n : ℝ)⁻¹ :=
            Finset.sum_le_sum fun l hl ↦ by
              rw [← sq_abs (⟪pathSineBasis k l, y⟫_ℝ)]
              calc |⟪pathSineBasis k l, y⟫_ℝ| ^ 2
                  ≤ ((1 / γ ^ 2) * (n : ℝ)⁻¹) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bd l (Finset.mem_erase.mp hl).1) 2
                _ = (1 / γ ^ 4) * (n : ℝ)⁻¹ ^ 2 := by ring
                _ ≤ (1 / γ ^ 4) * (n : ℝ)⁻¹ := by gcongr
        _ ≤ (k : ℝ) * ((1 / γ ^ 4) * (n : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
        _ = ((k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ := by ring
    calc x ^ 2 + z ^ 2 + ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ ^ 2
        ≤ (1 / γ ^ 2) * (n : ℝ)⁻¹ + (1 / γ ^ 2) * (n : ℝ)⁻¹ + ((k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ := by
          gcongr
      _ = (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ := by ring
  refine ⟨hσ_bd, hσ_sq, fun a ↦ ?_⟩
  have hsum : y a = ∑ l : Fin k, ⟪pathSineBasis k l, y⟫_ℝ * pathSineVec k l a := by
    have hrep := congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u a) ((pathSineBasis k).sum_repr' y)
    change (∑ l : Fin k, ⟪pathSineBasis k l, y⟫_ℝ • pathSineBasis k l).ofLp a = y a at hrep
    rw [← hrep]
    change (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
      (∑ l : Fin k, ⟪pathSineBasis k l, y⟫_ℝ • pathSineBasis k l)) a = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [coe_pathSineBasis]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    show ⟪pathSineBasis k j, y⟫_ℝ * pathSineVec k j a +
      ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ * pathSineVec k l a -
      σ * pathSineVec k j a =
      ∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ * pathSineVec k l a from by
      dsimp only [σ]; ring]
  calc |∑ l ∈ Finset.univ.erase j, ⟪pathSineBasis k l, y⟫_ℝ * pathSineVec k l a|
      ≤ ∑ l ∈ Finset.univ.erase j, |⟪pathSineBasis k l, y⟫_ℝ * pathSineVec k l a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.univ.erase j, (1 / γ ^ 2) * (n : ℝ)⁻¹ := Finset.sum_le_sum fun l hl ↦ by
        rw [abs_mul]
        calc |⟪pathSineBasis k l, y⟫_ℝ| * |pathSineVec k l a|
            ≤ ((1 / γ ^ 2) * (n : ℝ)⁻¹) * 1 := by
              gcongr; exacts [hcoeff_bd l (Finset.mem_erase.mp hl).1, hw_comp l a]
          _ = (1 / γ ^ 2) * (n : ℝ)⁻¹ := mul_one _
    _ ≤ (k : ℝ) * ((1 / γ ^ 2) * (n : ℝ)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_erase_le.trans (by simp))
    _ = (k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹ := by ring

private lemma pos_mode_prod_bound {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {c γ μ t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ) (j : Fin k)
    (hθ : 4 * γ ≤ limitQuotientEigenvalue k c j)
    (hdiff_lim : ∀ l : Fin k, l ≠ j →
      4 * γ ≤ |limitQuotientEigenvalue k c l - limitQuotientEigenvalue k c j|)
    (hμ_close : |μ - limitQuotientEigenvalue k c j| < γ / 2)
    (hcn : ∀ l : Fin k, |(1 - (1 : ℝ) / (n : ℝ) + ((d : ℝ) / (n : ℝ)) *
      SimpleGraph.pathAdjEigenvalue k l) - limitQuotientEigenvalue k c l| < γ)
    {v : EuclideanSpace ℝ (Fin (k + 2))} (hv_norm : ‖v‖ = 1)
    (hv_eig : scaledQuotientMatrix k n d t *ᵥ ⇑v = μ • ⇑v) :
    let θ := limitQuotientEigenvalue k c j
    let C₁ : ℝ := 1 / (2 * γ) + ((k : ℝ) / γ ^ 2) / (2 * γ)
    let K_s : ℝ := C₁ * (2 / γ + C₁) + (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) / (4 * γ ^ 2) + 1
    let K_e : ℝ := (2 * θ + γ) / (64 * γ ^ 4) + 1
    |(n : ℝ) * v 0 * v ⟨k + 1, by omega⟩ -
        pathSineVec k j ⟨0, by omega⟩ * pathSineVec k j ⟨k - 1, by omega⟩ / θ ^ 2| ≤
      K_s * (Real.sqrt (n : ℝ))⁻¹ + K_e * |μ - θ| := by
  set θ := limitQuotientEigenvalue k c j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hμ_ge : 2 * γ ≤ μ := by linarith [(abs_lt.mp hμ_close).1]
  have hμ_le : μ ≤ θ + γ := by linarith [(abs_lt.mp hμ_close).2]
  have hv_comp : ∀ p : Fin (k + 2), |v p| ≤ 1 := abs_apply_le_one_of_norm_eq_one hv_norm
  obtain ⟨hx_eq, hz_eq, hy_eq⟩ := mulVec_scaledQuotientMatrix_components hn t μ v hv_eig
  rw [dite_eq_left (show 1 ≤ k by omega)] at hx_eq hz_eq
  set x := v 0
  set z := v ⟨k + 1, by omega⟩
  let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ v ⟨i.val + 1, by omega⟩
  have hx_bound : |x| ≤ (1 / γ) * (Real.sqrt (n : ℝ))⁻¹ :=
    pos_mode_xz_bound (by exact_mod_cast hn) ht.1 ht.2 hγ hμ_ge (hv_comp ⟨1, by omega⟩)
      (hv_comp ⟨k + 1, by omega⟩) hx_eq
  have hz_bound : |z| ≤ (1 / γ) * (Real.sqrt (n : ℝ))⁻¹ :=
    pos_mode_xz_bound (by exact_mod_cast hn) ht.1 ht.2 hγ hμ_ge (hv_comp ⟨k - 1 + 1, by omega⟩)
      (hv_comp 0) hz_eq
  obtain ⟨hσ_bd, hσ_sq, hy_coord⟩ := pos_mode_fourier_est hk hn hγ j hμ_close hdiff_lim hcn
    hx_bound hz_bound y (unit_split_sq hv_norm) hy_eq
  have hw_comp : ∀ a : Fin k, |pathSineVec k j a| ≤ 1 := fun a ↦ by
    have hnorm : ‖pathSineBasis k j‖ = 1 := (pathSineBasis k).orthonormal.norm_eq_one j
    have hcoe : (pathSineBasis k j) a = pathSineVec k j a := congrFun (coe_pathSineBasis k j) a
    rw [← hcoe]; exact abs_apply_le_one_of_norm_eq_one hnorm a
  have hmain := real_endpoint_prod_bound (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) ht.1 ht.2 hγ
    hμ_ge hθ (hv_comp 0) (hv_comp ⟨k + 1, by omega⟩) (hw_comp ⟨0, by omega⟩)
    (hw_comp ⟨k - 1, by omega⟩) hx_eq hz_eq (hy_coord ⟨0, by omega⟩)
    (hy_coord ⟨k - 1, by omega⟩) hσ_sq hσ_bd (by positivity) (by positivity)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_le_n : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ :=
    inv_anti₀ hsqrt_pos (Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩)
  have hsqrt_le_1 : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
  set C₁ : ℝ := 1 / (2 * γ) + ((k : ℝ) / γ ^ 2) / (2 * γ)
  have hδ₁_le : 1 / (2 * γ * Real.sqrt (n : ℝ)) + ((k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹) / (2 * γ) ≤
      C₁ * (Real.sqrt (n : ℝ))⁻¹ := by
    calc 1 / (2 * γ * Real.sqrt (n : ℝ)) + ((k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹) / (2 * γ)
        = (1 / (2 * γ)) * (Real.sqrt (n : ℝ))⁻¹ + (((k : ℝ) / γ ^ 2) / (2 * γ)) * (n : ℝ)⁻¹ := by
          ring
      _ ≤ (1 / (2 * γ)) * (Real.sqrt (n : ℝ))⁻¹ +
            (((k : ℝ) / γ ^ 2) / (2 * γ)) * (Real.sqrt (n : ℝ))⁻¹ := by gcongr
      _ = C₁ * (Real.sqrt (n : ℝ))⁻¹ := by dsimp [C₁]; ring
  have hfac2 : 1 / γ + 1 / (2 * γ * Real.sqrt (n : ℝ)) +
      ((k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹) / (2 * γ) + 1 / γ ≤ 2 / γ + C₁ := by
    have : C₁ * (Real.sqrt (n : ℝ))⁻¹ ≤ C₁ * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_le_1 (by positivity)
    linarith [hδ₁_le, this, show 1 / γ + 1 / γ = 2 / γ by ring]
  have hterm1 : (1 / (2 * γ * Real.sqrt (n : ℝ)) + ((k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹) / (2 * γ)) *
      (1 / γ + 1 / (2 * γ * Real.sqrt (n : ℝ)) + ((k : ℝ) / γ ^ 2 * (n : ℝ)⁻¹) / (2 * γ) +
        1 / γ) ≤ (C₁ * (2 / γ + C₁)) * (Real.sqrt (n : ℝ))⁻¹ := by
    calc _ ≤ (C₁ * (Real.sqrt (n : ℝ))⁻¹) * (2 / γ + C₁) := by gcongr
      _ = (C₁ * (2 / γ + C₁)) * (Real.sqrt (n : ℝ))⁻¹ := by ring
  have hterm2 : (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) * (n : ℝ)⁻¹ / (4 * γ ^ 2) ≤
      ((2 / γ ^ 2 + (k : ℝ) / γ ^ 4) / (4 * γ ^ 2)) * (Real.sqrt (n : ℝ))⁻¹ := by
    calc _ ≤ (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) * (Real.sqrt (n : ℝ))⁻¹ / (4 * γ ^ 2) := by gcongr
      _ = ((2 / γ ^ 2 + (k : ℝ) / γ ^ 4) / (4 * γ ^ 2)) * (Real.sqrt (n : ℝ))⁻¹ := by ring
  have hprod_den : (2 * γ) ^ 2 * (4 * γ) ^ 2 ≤ μ ^ 2 * θ ^ 2 := by gcongr
  have hden64 : 64 * γ ^ 4 ≤ μ ^ 2 * θ ^ 2 := by
    linarith [hprod_den, show (2 * γ) ^ 2 * (4 * γ) ^ 2 = 64 * γ ^ 4 by ring]
  have hterm3 : |μ - θ| * (μ + θ) / (μ ^ 2 * θ ^ 2) ≤
      ((2 * θ + γ) / (64 * γ ^ 4)) * |μ - θ| := by
    calc |μ - θ| * (μ + θ) / (μ ^ 2 * θ ^ 2)
        ≤ |μ - θ| * (2 * θ + γ) / (64 * γ ^ 4) :=
          div_le_div₀ (mul_nonneg (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) (by positivity) hden64
      _ = ((2 * θ + γ) / (64 * γ ^ 4)) * |μ - θ| := by ring
  have hs_le : (C₁ * (2 / γ + C₁) + (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) / (4 * γ ^ 2)) *
      (Real.sqrt (n : ℝ))⁻¹ ≤
      (C₁ * (2 / γ + C₁) + (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) / (4 * γ ^ 2) + 1) *
        (Real.sqrt (n : ℝ))⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have he_le : ((2 * θ + γ) / (64 * γ ^ 4)) * |μ - θ| ≤
      ((2 * θ + γ) / (64 * γ ^ 4) + 1) * |μ - θ| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

/-- Uniform spectral separation and endpoint eigenvector product convergence for every positive
limit mode `m < limitPosCount k c` (`main.tex`, eqs. (6) and `\eqref{eq:uniform-xz}`). -/
theorem pos_mode_uniform_asymp {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ} {c : ℝ}
    (hc0 : 0 < c) (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0)
    (m : Fin (Fintype.card (Fin (k + 2)))) (hm : m.val < limitPosCount k c) :
    let j : Fin k := ⟨m.val, lt_of_lt_of_le hm (limitPosCount_le k c)⟩
    let γ := spectralGap k c
    (∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let hB := isHermitian_scaledQuotientMatrix k n (d n) t
      γ ≤ hB.eigenvalues₀ m ∧
      (∀ l : Fin (Fintype.card (Fin (k + 2))), l ≠ m →
        γ ≤ |hB.eigenvalues₀ l - hB.eigenvalues₀ m|)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin (k + 2))), ‖v‖ = 1 →
        scaledQuotientMatrix k n (d n) t *ᵥ ⇑v =
          (isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m • ⇑v →
        |(n : ℝ) * v 0 * v ⟨k + 1, by omega⟩ -
          pathSineVec k j ⟨0, by omega⟩ * pathSineVec k j ⟨k - 1, by omega⟩ /
            limitQuotientEigenvalue k c j ^ 2| < ε) := by
  set γ := spectralGap k c
  have hγ : 0 < γ := spectralGap_pos hk hc0 hQ
  set j : Fin k := ⟨m.val, lt_of_lt_of_le hm (limitPosCount_le k c)⟩
  set θ := limitQuotientEigenvalue k c j
  have hj_pos : 0 < θ := (limitQuotientEigenvalue_pos_iff hc0 j).mpr hm
  have hj_ge : 4 * γ ≤ θ := by
    simpa only [θ, abs_of_pos hj_pos] using spectralGap_le_abs hk c j
  have hweyl := tendsto_uniform_eigenvalues₀_scaledQuotientMatrix k hd
    (show 0 < γ / 2 by positivity)
  have hcore_close := tendsto_scaledCoreEig_sub (k := k) hd hγ
  have hm_eq : (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m = θ := by
    rw [eigenvalues₀_limitPaddedMatrix_eq hc0 hQ m, dite_eq_left hm]
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let hB := isHermitian_scaledQuotientMatrix k n (d n) t
      γ ≤ hB.eigenvalues₀ m ∧
      (∀ l : Fin (Fintype.card (Fin (k + 2))), l ≠ m →
        γ ≤ |hB.eigenvalues₀ l - hB.eigenvalues₀ m|) := by
    filter_upwards [hweyl] with n hwn t ht
    set hB := isHermitian_scaledQuotientMatrix k n (d n) t
    set μ := hB.eigenvalues₀ m
    have hμ_close : |μ - θ| < γ / 2 := by simpa only [hm_eq] using hwn t ht m
    refine ⟨by linarith [(abs_lt.mp hμ_close).1], fun l hlm ↦ ?_⟩
    have hlm_val : l.val ≠ m.val := fun h ↦ hlm (Fin.ext h)
    have hl_close := hwn t ht l
    have hgap_lim : 4 * γ ≤ |(isHermitian_limitPaddedMatrix k c).eigenvalues₀ l - θ| := by
      rw [eigenvalues₀_limitPaddedMatrix_eq hc0 hQ l]
      split_ifs with hl1 hl2
      · exact spectralGap_le_diff hk c fun h ↦ hlm_val (by simpa [j] using congrArg Fin.val h)
      · simpa only [zero_sub, abs_neg, abs_of_pos hj_pos] using hj_ge
      · have hneg := eigenvalues₀_limitPaddedMatrix_neg hc0 hQ (m := l) (by omega)
        rw [eigenvalues₀_limitPaddedMatrix_eq hc0 hQ l, dite_eq_right hl1,
          dite_eq_right hl2] at hneg
        have habs :
            |limitQuotientEigenvalue k c ⟨l.val - 2, by have := l.isLt; simp at this; omega⟩ - θ| =
              θ - limitQuotientEigenvalue k c ⟨l.val - 2, by have := l.isLt; simp at this; omega⟩ :=
          by rw [abs_of_neg (by linarith)]; ring
        linarith [spectralGap_le_abs hk c ⟨l.val - 2, by have := l.isLt; simp at this; omega⟩,
          abs_of_neg hneg]
    have h1 : |(isHermitian_limitPaddedMatrix k c).eigenvalues₀ l - θ| ≤
        |(isHermitian_limitPaddedMatrix k c).eigenvalues₀ l - hB.eigenvalues₀ l| +
          |hB.eigenvalues₀ l - μ| + |μ - θ| := by
      have := abs_add_three
        ((isHermitian_limitPaddedMatrix k c).eigenvalues₀ l - hB.eigenvalues₀ l)
        (hB.eigenvalues₀ l - μ) (μ - θ)
      simpa only [sub_add_sub_cancel] using this
    rw [abs_sub_comm ((isHermitian_limitPaddedMatrix k c).eigenvalues₀ l) (hB.eigenvalues₀ l)] at h1
    linarith
  refine ⟨hsep, fun ε hε ↦ ?_⟩
  let C₁ : ℝ := 1 / (2 * γ) + ((k : ℝ) / γ ^ 2) / (2 * γ)
  let K_s : ℝ := C₁ * (2 / γ + C₁) + (2 / γ ^ 2 + (k : ℝ) / γ ^ 4) / (4 * γ ^ 2) + 1
  let K_e : ℝ := (2 * θ + γ) / (64 * γ ^ 4) + 1
  have hK_s : 0 < K_s := by positivity
  have hK_e : 0 < K_e := by positivity
  have hweyl_η := tendsto_uniform_eigenvalues₀_scaledQuotientMatrix k hd
    (show 0 < ε / (2 * K_e) by positivity)
  have hinv_sqrt : ∀ᶠ n : ℕ in atTop, (Real.sqrt (n : ℝ))⁻¹ ≤ ε / (2 * K_s) :=
    (tendsto_const_div_sqrt_le 1 (show 0 < ε / (2 * K_s) by positivity)).mono fun n h ↦ by
      simpa [one_div] using h
  filter_upwards [Filter.eventually_ge_atTop 1, hweyl, hweyl_η, hcore_close, hinv_sqrt]
    with n hn hwn hwn_η hcn hsq_inv t ht v hv_norm hv_eig
  have hbd := pos_mode_prod_bound hk hn ht hγ j hj_ge
    (fun l hlj ↦ spectralGap_le_diff hk c hlj)
    (by simpa only [hm_eq] using hwn t ht m) hcn hv_norm hv_eig
  have hμ_η :
      |(isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m - θ| < ε / (2 * K_e) := by
    simpa only [hm_eq] using hwn_η t ht m
  have hs_le : K_s * (Real.sqrt (n : ℝ))⁻¹ ≤ ε / 2 := by
    calc K_s * (Real.sqrt (n : ℝ))⁻¹ ≤ K_s * (ε / (2 * K_s)) := by gcongr
      _ = ε / 2 := by field_simp
  have he_lt :
      K_e * |(isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m - θ| < ε / 2 := by
    calc K_e * |(isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m - θ|
        < K_e * (ε / (2 * K_e)) := mul_lt_mul_of_pos_left hμ_η hK_e
      _ = ε / 2 := by field_simp
  exact hbd.trans_lt (by linarith)

end PositiveModes

end Papers.arxiv_2609_13476
