module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.WynerCovering
public import Papers.arxiv_2605_07662.HarmonicLowerBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Direction-Preserving Number Representations: Asymptotic Separation

Formalization of the asymptotic strict separation between product-structured directional codes and
unconstrained spherical codes for every fixed scalar alphabet size `q ≥ 2` and exact bit budget
`b ≥ 1` (Section VI and Appendix C of `arXiv:2605.07662v1`).

Combining Wyner's asymptotic cap covering theorem (`M_c(n, θ) = exp(-n log(sin θ) + o(n))`) and
its exponential spherical covering upper bound `optSphericalCovRad n (q ^ n) ≤ θ` for
`θ ∈ (arcsin (1 / q), π / 2)` with the uniform `q`-element harmonic witness lower bound
`arccos (min 1 (2√(⌊q / 2⌋ / H_n))) ≤ F_n(A)` (whose right-hand side converges to `π / 2` as
`H_n → ∞`) establishes `optSphericalCovRad n (q ^ n) < F_n(A)` uniformly over all `A ∈ 𝒜_q` and
`optSphericalCovRad n (q ^ n) < w_{n,q}` for all sufficiently large `n`.

## Main declarations

* `Papers.arxiv_2605_07662.wyner_asymptotic_cap_covering`: Wyner's asymptotic spherical cap
  covering theorem `M_c(n, θ) = exp(-n log(sin θ) + o(n))`.
* `Papers.arxiv_2605_07662.exponential_spherical_upper_bound` and
  `Papers.arxiv_2605_07662.exponential_spherical_pow_upper_bound`: exponential spherical upper
  bounds `optSphericalCovRad n ⌊lam ^ n⌋₊ ≤ θ` and `optSphericalCovRad n (q ^ n) ≤ θ`.
* `Papers.arxiv_2605_07662.asymptotic_strict_separation`: for every fixed alphabet size `q ≥ 2`,
  eventually `optSphericalCovRad n (q ^ n) < prodCovObj n A` for all `A ∈ 𝒜_q` and
  `optSphericalCovRad n (q ^ n) < bestProdCovObj n q`.
* `Papers.arxiv_2605_07662.asymptotic_exact_bits`: exact-bit specialization `q = 2 ^ b`
  (`b ≥ 1`) giving `optSphericalCovRad n (2 ^ (b * n)) < prodCovObj n A` and
  `optSphericalCovRad n (2 ^ (b * n)) < bestProdCovObj n (2 ^ b)`.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Section VI: `wyner_asymptotic_cap_covering`.
  - Section VI & Appendix C: `exponential_spherical_upper_bound`,
    `exponential_spherical_pow_upper_bound`.
  - Section VI: `asymptotic_strict_separation`.
  - Section VI: `asymptotic_exact_bits`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Asymptotics

namespace Papers.arxiv_2605_07662

/-! ### 1. Wyner's Theorem and Exponential Spherical Covering Upper Bounds -/

section WynerBounds

/-- **Wyner's theorem**: for every `θ ∈ (0, π / 2)`, the spherical cap covering number
`M_c(n, θ)` satisfies `M_c(n, θ) = exp(-n log(sin θ) + o(n))` as `n → ∞`. -/
theorem wyner_asymptotic_cap_covering {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ᶠ n in Filter.atTop,
        (InnerProductGeometry.sphericalCapCoveringNumber n θ : ℝ) =
          Real.exp (-(n : ℝ) * Real.log (Real.sin θ) + f n) :=
  InnerProductGeometry.wyner_sphericalCapCoveringNumber hθ

/-- **Exponential spherical upper bound**: if `θ ∈ (0, π / 2)` and `lam > 1` satisfy
`lam * sin θ > 1`, then eventually `optSphericalCovRad n ⌊lam ^ n⌋₊ ≤ θ`. -/
theorem exponential_spherical_upper_bound {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {lam : ℝ} (hlam : 1 < lam) (hlam_sin : 1 < lam * Real.sin θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → InnerProductGeometry.optSphericalCovRad n ⌊lam ^ n⌋₊ ≤ θ :=
  InnerProductGeometry.optSphericalCovRad_nat_floor_pow_le hθ hlam hlam_sin

/-- **Integer-base exponential spherical upper bound**: if `θ ∈ (0, π / 2)` and `q ≥ 2` satisfy
`(q : ℝ) * sin θ > 1`, then eventually `optSphericalCovRad n (q ^ n) ≤ θ`. -/
theorem exponential_spherical_pow_upper_bound {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {q : ℕ} (hq : 2 ≤ q) (hq_sin : 1 < (q : ℝ) * Real.sin θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → InnerProductGeometry.optSphericalCovRad n (q ^ n) ≤ θ :=
  InnerProductGeometry.optSphericalCovRad_pow_le hθ hq hq_sin

end WynerBounds

/-! ### 2. Asymptotic Strict Separation for Fixed Alphabet Size and Exact Bit Width -/

section StrictSeparation

/-- **Asymptotic strict separation for fixed alphabet size**: for every fixed `q ≥ 2`, there exists
`N(q)` such that for all `n ≥ N(q)` and all `q`-element scalar alphabets `A`,
`optSphericalCovRad n (q ^ n) < prodCovObj n A`, and hence
`optSphericalCovRad n (q ^ n) < bestProdCovObj n q`. -/
theorem asymptotic_strict_separation {q : ℕ} (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ A : Finset ℝ, IsScalarAlphabet q A →
        InnerProductGeometry.optSphericalCovRad n (q ^ n) < prodCovObj n A) ∧
      InnerProductGeometry.optSphericalCovRad n (q ^ n) < bestProdCovObj n q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hinv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
  have hinv_lt_one : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have harcsin_pos : 0 < Real.arcsin ((q : ℝ)⁻¹) := Real.arcsin_pos.mpr hinv_pos
  have harcsin_lt_pi2 : Real.arcsin ((q : ℝ)⁻¹) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.strictMonoOn_arcsin ⟨by linarith, hinv_lt_one.le⟩
      ⟨by norm_num, le_rfl⟩ hinv_lt_one
  let θ : ℝ := (Real.arcsin ((q : ℝ)⁻¹) + Real.pi / 2) / 2
  have hθ_ioo : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have harcsin_lt_θ : Real.arcsin ((q : ℝ)⁻¹) < θ := by
    dsimp only [θ]
    linarith
  have hsin_gt : (q : ℝ)⁻¹ < Real.sin θ := by
    have h1 : Real.arcsin ((q : ℝ)⁻¹) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, harcsin_lt_pi2.le⟩
    have h2 : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ_ioo.1], hθ_ioo.2.le⟩
    have hsin := Real.strictMonoOn_sin h1 h2 harcsin_lt_θ
    rwa [Real.sin_arcsin (by linarith) hinv_lt_one.le] at hsin
  have hq_sin : 1 < (q : ℝ) * Real.sin θ := by
    rw [← mul_inv_cancel₀ hq_pos.ne']
    exact mul_lt_mul_of_pos_left hsin_gt hq_pos
  obtain ⟨N₁, hN₁⟩ := exponential_spherical_pow_upper_bound hθ_ioo hq hq_sin
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_ioo.1, Real.pi_pos], hθ_ioo.2⟩
  have htend_zero :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))
        Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((q / 2 : ℕ) : ℝ) / harmonicNum n)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_harmonicNum_atTop
    have hsqrt : Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto).comp hdiv
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (htend_zero.eventually (gt_mem_nhds hcos_pos))
  refine ⟨max (max N₁ N₂) 2, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 2).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 2).trans hn)
  have hn_two : 2 ≤ n := (le_max_right _ 2).trans hn
  have hsph : InnerProductGeometry.optSphericalCovRad n (q ^ n) ≤ θ := hN₁ n hn1
  have hval_lt : 2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n) < Real.cos θ := hN₂ n hn2
  have hmin_lt : min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n)) < Real.cos θ :=
    lt_of_le_of_lt (min_le_right _ _) hval_lt
  have hmin_nn : 0 ≤ min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n)) :=
    le_min zero_le_one (by positivity)
  have harccos_lt :
      θ < Real.arccos (min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))) := by
    have hcos_eq : Real.arccos (Real.cos θ) = θ :=
      Real.arccos_cos hθ_ioo.1.le (by linarith [hθ_ioo.2])
    rw [← hcos_eq]
    exact Real.strictAntiOn_arccos
      ⟨by linarith, hmin_lt.le.trans (Real.cos_le_one θ)⟩
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ hmin_lt
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · exact lt_of_le_of_lt hsph (harccos_lt.trans_le (q_uniform_harmonic_bound hA hn_two))
  · exact lt_of_le_of_lt hsph (harccos_lt.trans_le (q_uniform_harmonic_bestProdCovObj hq hn_two))

/-- **Exact-bit asymptotic separation**: for every bit-width `b ≥ 1`, there exists `N(b)` such
that for all `n ≥ N(b)` and all finite alphabets `A` with `A.card = 2 ^ b`,
`optSphericalCovRad n (2 ^ (b * n)) < prodCovObj n A`, and hence
`optSphericalCovRad n (2 ^ (b * n)) < bestProdCovObj n (2 ^ b)`. -/
theorem asymptotic_exact_bits {b : ℕ} (hb : 1 ≤ b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ A : Finset ℝ, A.card = 2 ^ b →
        InnerProductGeometry.optSphericalCovRad n (2 ^ (b * n)) < prodCovObj n A) ∧
      InnerProductGeometry.optSphericalCovRad n (2 ^ (b * n)) < bestProdCovObj n (2 ^ b) := by
  have h2b : 2 ≤ 2 ^ b :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos hb)
  obtain ⟨N, hN⟩ := asymptotic_strict_separation h2b
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hA_lt, hbest_lt⟩ := hN n hn
  have hpow : (2 ^ b) ^ n = 2 ^ (b * n) := (pow_mul 2 b n).symm
  rw [hpow] at hA_lt hbest_lt
  exact ⟨fun A hA ↦ hA_lt A ((isScalarAlphabet_iff (2 ^ b) A).mpr hA), hbest_lt⟩

end StrictSeparation

end Papers.arxiv_2605_07662
