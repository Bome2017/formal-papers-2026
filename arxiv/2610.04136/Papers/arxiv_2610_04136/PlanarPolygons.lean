module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.Defs

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Regular Polygons, Two-Polygon Families, and Planar Counterexamples

Formalization of Sections 1.4, 1.5, and Section 4.5 (Theorem 1.10) of `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski):

1. **Regular $n$-gons as weighted spherical $(n - 1)$-designs on $\mathbb{C}$**
   (`regularPolygon`, `sum_regularPolygon_zpow_eq_zero`,
   `isWeightedSphericalDesign_regularPolygon`): the $n$th roots of unity $P_n \subset S^1$ with
   equal weights form a weighted spherical $(n - 1)$-design.
2. **Planar circular design centrality and two-block closure**
   (`isWeightedSphericalDesign_unit_mul`, `isWeightedSphericalDesign_append_equalWeight`,
   `isHomogeneousCentralConfigWith_of_isWeightedSphericalDesign_circle`): any centered
   collision-free weighted $k$-design on $S^1 \subset \mathbb{C}$ is a central configuration for
   $\sigma = 2k$ with planar multiplier $\lambda_{2,k}(M, 1) = -\frac{1}{2}\binom{2k}{k} M$.
3. **Strict convexity of $\ge 3$ distinct points on a planar circle**
   (`isStrictlyConvexConfig_of_norm_eq_of_isCollisionFree`).
4. **Normalized planar shape invariant and similarity invariance**
   (`normalizedPlanarShapeInvariant`, `planarShapeInvariant`,
   `normalizedPlanarShapeInvariant_eq_of_isWeightedSimilar`,
   `normalizedPlanarShapeInvariant_eq_planarShapeInvariant`).
5. **Two-polygon families $X_\phi^{(k)}$, Theorem 1.10, explicit quartic and sextic families, and
   uncountable pairwise non-similar planar families at equal masses** (`twoRegularPolygons`,
   `isCollisionFree_twoRegularPolygons_iff`, `planarShapeInvariant_twoRegularPolygons`,
   `strictAntiOn_planarShapeInvariant_twoRegularPolygons`, `planarPolygonalFamily_main`,
   `quarticTwoTriangles`, `quarticTwoTriangles_centralConfig`, `sexticTwoSquares`,
   `sexticTwoSquares_centralConfig`,
   `exists_uncountable_pairwise_nonWeightedSimilar_centralConfig_equalMass`,
   `exists_uncountable_pairwise_nonSimilar_planar_centralConfig_equalMass`).

## Main declarations

* `Papers.arxiv_2610_04136.regularPolygon`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_regularPolygon`.
* `Papers.arxiv_2610_04136.isHomogeneousCentralConfigWith_of_isWeightedSphericalDesign_circle`,
  `Papers.arxiv_2610_04136.isStrictlyConvexConfig_of_norm_eq_of_isCollisionFree`.
* `Papers.arxiv_2610_04136.normalizedPlanarShapeInvariant`,
  `Papers.arxiv_2610_04136.planarShapeInvariant`,
  `Papers.arxiv_2610_04136.normalizedPlanarShapeInvariant_eq_of_isWeightedSimilar`.
* `Papers.arxiv_2610_04136.twoRegularPolygons`,
  `Papers.arxiv_2610_04136.planarPolygonalFamily_main`,
  `Papers.arxiv_2610_04136.quarticTwoTriangles_centralConfig`,
  `Papers.arxiv_2610_04136.sexticTwoSquares_centralConfig`,
  `Papers.arxiv_2610_04136.exists_uncountable_pairwise_nonSimilar_planar_centralConfig_equalMass`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{subsec:first-quartic-family}`,
  `\label{subsec:explicit-planar-family}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

local instance instFactTwoPiPosPlanarPolygons : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Regular $n$-gons and weighted spherical $(n - 1)$-designs on $\mathbb{C}$ -/

section RegularPolygonDesign

/-- Regular $n$-gon $P_n = \{e^{2\pi i j / n} : j = 0, \dots, n - 1\} \subset S^1$ in
$\mathbb{C}$. -/
@[expose] def regularPolygon (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I)

/-- Definitional unfolding of `regularPolygon`. -/
theorem regularPolygon_def (n : ℕ) (j : Fin n) :
    regularPolygon n j = Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I) :=
  rfl

/-- Pointwise evaluation of `regularPolygon`. -/
@[grind =]
theorem regularPolygon_apply (n : ℕ) (j : Fin n) :
    regularPolygon n j = Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I) :=
  rfl

/-- The zeroth vertex of `regularPolygon n` is `1` whenever `1 ≤ n`. -/
theorem regularPolygon_zero {n : ℕ} (hn : 1 ≤ n) :
    regularPolygon n ⟨0, by omega⟩ = 1 := by
  simp [regularPolygon_def]

/-- Every vertex of `regularPolygon n` lies on the unit circle `S^1 ⊂ ℂ`. -/
@[grind =]
theorem norm_regularPolygon (n : ℕ) (j : Fin n) :
    ‖regularPolygon n j‖ = 1 := by
  rw [regularPolygon_def,
    show (2 : ℂ) * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I =
      (((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every vertex of `regularPolygon n` satisfies `z ^ n = 1`. -/
@[grind =]
theorem regularPolygon_pow_nat (n : ℕ) (j : Fin n) :
    (regularPolygon n j) ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Fin.elim0 j
  · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [regularPolygon_def, ← Complex.exp_nat_mul,
      show (n : ℂ) * (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I) =
        (j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn_ne],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- The vertices of `regularPolygon n` are pairwise distinct. -/
theorem regularPolygon_injective (n : ℕ) :
    Function.Injective (regularPolygon n) := by
  intro i j hij
  rcases eq_or_ne n 0 with rfl | hn
  · exact Fin.elim0 i
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    rw [regularPolygon_def, regularPolygon_def, Complex.exp_eq_exp_iff_exists_int] at hij
    obtain ⟨m, hm⟩ := hij
    have hm1 : (((i : ℝ) / (n : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((((j : ℝ) / (n : ℝ) + (m : ℝ) : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination hm
    have hm2 : (i : ℝ) / (n : ℝ) = (j : ℝ) / (n : ℝ) + (m : ℝ) :=
      Complex.ofReal_injective (mul_right_cancel₀ h2pi hm1)
    have hm3 : (i : ℤ) = (j : ℤ) + m * (n : ℤ) := by
      have hm3' : (i : ℝ) = (j : ℝ) + (m : ℝ) * (n : ℝ) := by
        field_simp [hn_pos.ne'] at hm2; linarith
      exact_mod_cast hm3'
    have hi_lt : (i : ℤ) < n := Int.ofNat_lt.mpr i.2
    have hj_lt : (j : ℤ) < n := Int.ofNat_lt.mpr j.2
    have hm_zero : m = 0 := by
      nlinarith [Nat.cast_nonneg (α := ℤ) i, Nat.cast_nonneg (α := ℤ) j]
    subst hm_zero
    exact Fin.ext (by omega)

/-- Every regular $n$-gon is collision-free. -/
theorem isCollisionFree_regularPolygon (n : ℕ) :
    IsCollisionFree (regularPolygon n) := by
  rw [isCollisionFree_iff]
  intro i j hij h
  exact hij (regularPolygon_injective n h)

/-- Geometric-series moment vanishing on `regularPolygon n`: for `1 ≤ n` and `l : ℤ` not
divisible by `n`, `∑ j : Fin n, (regularPolygon n j) ^ l = 0`. -/
theorem sum_regularPolygon_zpow_eq_zero {n : ℕ} (hn : 1 ≤ n) {l : ℤ}
    (hl : ¬ ((n : ℤ) ∣ l)) :
    ∑ j : Fin n, (regularPolygon n j) ^ l = 0 := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact hl (one_dvd l)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  let ζ : ℂ := Complex.exp (2 * Real.pi / (n : ℝ) * Complex.I)
  have hζ_pow (j : ℕ) : ζ ^ j = Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hζ_n : ζ ^ n = 1 := by
    rw [hζ_pow n, mul_div_cancel_right₀ ((2 : ℂ) * Real.pi) (Complex.ofReal_ne_zero.mpr hn_ne),
      Complex.exp_two_pi_mul_I]
  have hζl_ne : ζ ^ l ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1
    rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hm1 : (((l : ℝ) / (n : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((m : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination hm
    have hm2 : (l : ℝ) / (n : ℝ) = (m : ℝ) :=
      Complex.ofReal_injective (mul_right_cancel₀ h2pi hm1)
    have hm3 : l = m * (n : ℤ) := by
      have hm3' : (l : ℝ) = (m : ℝ) * (n : ℝ) := by field_simp [hn_ne] at hm2; linarith
      exact_mod_cast hm3'
    exact hl ⟨m, by linarith⟩
  have hterm (j : Fin n) : (regularPolygon n j) ^ l = (ζ ^ l) ^ (j : ℕ) := by
    rw [regularPolygon_def, ← hζ_pow (j : ℕ), ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζl_ne, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, hζ_n, one_zpow, sub_self, zero_div]

/-- For `2 ≤ n`, the vertices of `regularPolygon n` sum to zero. -/
theorem sum_regularPolygon_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin n, regularPolygon n j = 0 := by
  have h := sum_regularPolygon_zpow_eq_zero (by omega : 1 ≤ n) (l := 1) fun hdvd ↦ by
    have hle := Int.le_of_dvd zero_lt_one hdvd
    omega
  simpa using h

/-- For `2 ≤ n`, the equal-mass barycenter of `regularPolygon n` is `0`. -/
theorem barycenter_regularPolygon {n : ℕ} (hn : 2 ≤ n) :
    barycenter (fun _ : Fin n ↦ (1 : ℝ)) (regularPolygon n) = 0 := by
  rw [barycenter_def]
  simp only [one_smul, sum_regularPolygon_eq_zero hn, smul_zero]

private lemma continuous_mvPolynomial_eval {r : ℕ} (P : MvPolynomial (Fin r) ℝ) :
    Continuous fun x : Fin r → ℝ ↦ MvPolynomial.eval x P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    convert hp.add hq using 1
    ext x; simp
  | mul_X p i hp =>
    convert hp.mul (continuous_apply i) using 1
    ext x; simp

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hboth :
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
        (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hint_a := hf a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, heq_s]⟩
  exact hboth.2

private lemma linearMap_complex_real_eq_laurent (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    ((L z : ℝ) : ℂ) =
      (((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2) * z +
        (((L 1 : ℂ) + Complex.I * (L Complex.I : ℂ)) / 2) * star z := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have h1 : (z.re : ℂ) = z.re • (1 : ℂ) := by simp
  have h2 : (z.im : ℂ) * Complex.I = z.im • Complex.I := rfl
  have hLz : L z = z.re * L 1 + z.im * L Complex.I := by
    conv_lhs => rw [hz, h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hLz]
  apply Complex.ext
  · simp [Complex.mul_re]; ring
  · simp [Complex.mul_im]; ring

private lemma prod_linearMap_complex_eq_sum_zpow :
    ∀ (d : ℕ) (f : Fin d → (ℂ →ₗ[ℝ] ℝ)),
      ∃ c : ℤ → ℂ, ∀ z : ℂ, ‖z‖ = 1 →
        ∏ a : Fin d, ((f a z : ℝ) : ℂ) = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c m * z ^ m
  | 0, _ => ⟨fun m ↦ if m = 0 then 1 else 0, fun _ _ ↦ by simp⟩
  | d + 1, f => by
    obtain ⟨c₀, hc₀⟩ := prod_linearMap_complex_eq_sum_zpow d (fun a ↦ f a.castSucc)
    let α : ℂ := ((f (Fin.last d) 1 : ℂ) - Complex.I * (f (Fin.last d) Complex.I : ℂ)) / 2
    let β : ℂ := ((f (Fin.last d) 1 : ℂ) + Complex.I * (f (Fin.last d) Complex.I : ℂ)) / 2
    let I₀ : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let I₁ : Finset ℤ := Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)
    refine ⟨fun m ↦
        (if m - 1 ∈ I₀ then α * c₀ (m - 1) else 0) +
          (if m + 1 ∈ I₀ then β * c₀ (m + 1) else 0),
      fun z hz1 ↦ ?_⟩
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    have hstar : star z = z ^ (-1 : ℤ) := by
      have hmul : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hz1]; simp
      rw [zpow_neg_one, eq_inv_of_mul_eq_one_right hmul]
    have hlast : ((f (Fin.last d) z : ℝ) : ℂ) = α * z ^ (1 : ℤ) + β * z ^ (-1 : ℤ) := by
      rw [linearMap_complex_real_eq_laurent, zpow_one, hstar]
    rw [Fin.prod_univ_castSucc, hc₀ z hz1, hlast, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hsum1 :
        (∑ m ∈ I₀, c₀ m * z ^ m * (α * z ^ (1 : ℤ))) =
          ∑ m ∈ I₁, (if m - 1 ∈ I₀ then α * c₀ (m - 1) else 0) * z ^ m := by
      have hsub : Finset.image (fun m : ℤ ↦ m + 1) I₀ ⊆ I₁ := by
        intro x hx; rw [Finset.mem_image] at hx; obtain ⟨m, hm, rfl⟩ := hx
        rw [Finset.mem_Icc] at hm ⊢; omega
      rw [← Finset.sum_subset hsub (fun x _ hx_not ↦ by
          have hm1 : x - 1 ∉ I₀ := fun hm1 ↦
            hx_not (Finset.mem_image.mpr ⟨x - 1, hm1, sub_add_cancel x 1⟩)
          simp [hm1]),
        Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (m + 1) - 1 ∈ I₀ := by simpa using hm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), add_sub_cancel_right, zpow_add₀ hz_ne]
      ring
    have hsum2 :
        (∑ m ∈ I₀, c₀ m * z ^ m * (β * z ^ (-1 : ℤ))) =
          ∑ m ∈ I₁, (if m + 1 ∈ I₀ then β * c₀ (m + 1) else 0) * z ^ m := by
      have hsub : Finset.image (fun m : ℤ ↦ m - 1) I₀ ⊆ I₁ := by
        intro x hx; rw [Finset.mem_image] at hx; obtain ⟨m, hm, rfl⟩ := hx
        rw [Finset.mem_Icc] at hm ⊢; omega
      rw [← Finset.sum_subset hsub (fun x _ hx_not ↦ by
          have hm1 : x + 1 ∉ I₀ := fun hm1 ↦
            hx_not (Finset.mem_image.mpr ⟨x + 1, hm1, add_sub_cancel_right x 1⟩)
          simp [hm1]),
        Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (m - 1) + 1 ∈ I₀ := by simpa using hm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), sub_add_cancel, zpow_neg_one,
        zpow_sub₀ hz_ne, zpow_one, div_eq_mul_inv]
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma integral_uniformSphereMeasure_complex_eq (f : sphere (0 : ℂ) 1 → ℝ) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂(uniformSphereMeasure ℂ) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (⟨Complex.exp (θ * Complex.I),
            mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩ :
            sphere (0 : ℂ) 1) := by
  let h : AddCircle (2 * Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle'
  let g : Circle → ℝ := fun u ↦ f ⟨u.1, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u)⟩
  have hf_eq :
      (∫ u : sphere (0 : ℂ) 1, f u ∂(uniformSphereMeasure ℂ)) =
        ∫ u : Circle, g u ∂(Measure.map h AddCircle.haarAddCircle) := by
    rw [TauCeti.Probability.map_homeomorphCircle'_haarAddCircle]; rfl
  rw [hf_eq, h.measurableEmbedding.integral_map, AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  congr 1

private lemma average_regularPolygon_eq_integral_zpow_complex {n : ℕ} (hn : 1 ≤ n) (m : ℤ)
    (hm_lo : -((n - 1 : ℕ) : ℤ) ≤ m) (hm_hi : m ≤ ((n - 1 : ℕ) : ℤ)) :
    ((n : ℂ)⁻¹ * ∑ j : Fin n, (regularPolygon n j) ^ m) =
      ((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).re ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ) +
        Complex.I *
          ((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).im ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_ne m 0 with rfl | hm
  · simp [inv_mul_cancel₀ hn_ne]
  · have hndvd : ¬ ((n : ℤ) ∣ m) := fun hdvd ↦ by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.ofNat_dvd_left.mp hdvd); omega
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hexp_eq (θ : ℝ) :
        ((⟨Complex.exp (θ * Complex.I),
          mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩ :
          sphere (0 : ℂ) 1) : ℂ) ^ m = Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp only; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    have hre_int : ∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).re ∂(uniformSphereMeasure ℂ) = 0 := by
      simp_rw [integral_uniformSphereMeasure_complex_eq, hexp_eq, Complex.exp_ofReal_mul_I_re]
      rw [intervalIntegral.integral_comp_mul_left Real.cos hm_ne, mul_zero, integral_cos,
        show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero, mul_zero]
    have him_int : ∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).im ∂(uniformSphereMeasure ℂ) = 0 := by
      simp_rw [integral_uniformSphereMeasure_complex_eq, hexp_eq, Complex.exp_ofReal_mul_I_im]
      rw [intervalIntegral.integral_comp_mul_left Real.sin hm_ne, mul_zero, integral_sin,
        Real.cos_zero,
        show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_int_mul_pi,
        show (-1 : ℝ) ^ (2 * m) = 1 by rw [zpow_mul, zpow_ofNat, neg_one_sq, one_zpow],
        sub_self, smul_zero, mul_zero]
    rw [sum_regularPolygon_zpow_eq_zero hn hndvd, mul_zero, hre_int, him_int]; simp

/-- **Regular $n$-gon weighted spherical $(n - 1)$-design theorem**: for every $n \ge 1$, the
regular $n$-gon on
$S^1 \subset \mathbb{C}$ with equal weights $1$ is a weighted spherical $(n - 1)$-design. -/
theorem isWeightedSphericalDesign_regularPolygon {n : ℕ} (hn : 1 ≤ n) :
    IsWeightedSphericalDesign 1 (n - 1) (fun _ : Fin n ↦ (1 : ℝ)) (regularPolygon n) := by
  have hfin : IsFiniteMeasure (uniformSphereMeasure ℂ) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  rw [isWeightedSphericalDesign_iff]
  have hM : totalMass (fun _ : Fin n ↦ (1 : ℝ)) = n := by simp [totalMass_def]
  refine ⟨zero_lt_one, by rw [hM]; positivity, fun _ ↦ zero_lt_one, norm_regularPolygon n, ?_⟩
  intro r L P hP
  rw [hM]
  have hmonom (s : Fin r →₀ ℕ) (hs : s ∈ P.support) :
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∏ i ∈ s.support, (L i (regularPolygon n j)) ^ s i =
        ∫ u : sphere (0 : ℂ) 1,
          ∏ i ∈ s.support, (L i ((1 : ℝ) • (u : ℂ))) ^ s i ∂(uniformSphereMeasure ℂ) := by
    have hdeg : s.sum (fun _ e ↦ e) ≤ n - 1 := (MvPolynomial.le_totalDegree hs).trans hP
    let d : ℕ := s.sum (fun _ e ↦ e)
    let eS : s.support ≃ Fin (Fintype.card s.support) := Fintype.equivFin s.support
    let sz : Fin (Fintype.card s.support) → ℕ := fun k ↦ s (eS.symm k)
    have hsum_sz : ∑ k : Fin (Fintype.card s.support), sz k = d := by
      dsimp only [d, sz, Finsupp.sum]
      rw [Equiv.sum_comp eS.symm (fun i : s.support ↦ s i.1),
        Finset.sum_coe_sort s.support (fun a ↦ s a)]
    let eFin : Fin d ≃ (Σ i : s.support, Fin (s i)) :=
      (finCongr hsum_sz.symm).trans
        ((finBlockEquiv sz).symm.trans
          (Equiv.sigmaCongrLeft (β := fun i : s.support ↦ Fin (s i)) eS.symm))
    let f : Fin d → (ℂ →ₗ[ℝ] ℝ) := fun a ↦ L (eFin a).1.1
    have hprod_eq (z : ℂ) :
        ((∏ i ∈ s.support, (L i z) ^ s i : ℝ) : ℂ) = ∏ a : Fin d, ((f a z : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, ← Finset.prod_coe_sort,
        show (∏ i : s.support, ((L i.1 z ^ s i.1 : ℝ) : ℂ)) =
            ∏ i : s.support, ∏ _b : Fin (s i.1), ((L i.1 z : ℝ) : ℂ) by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Complex.ofReal_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Fintype.prod_sigma (fun p : (Σ i : s.support, Fin (s i.1)) ↦ ((L p.1.1 z : ℝ) : ℂ)),
        ← Equiv.prod_comp eFin]
    obtain ⟨c, hc⟩ := prod_linearMap_complex_eq_sum_zpow d f
    let I_d : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
    have hLHS_node (j : Fin n) :
        ∏ i ∈ s.support, (L i (regularPolygon n j)) ^ s i =
          ∑ m ∈ I_d, (c m * (regularPolygon n j) ^ m).re := by
      have hre := congrArg Complex.re (hprod_eq (regularPolygon n j))
      rw [Complex.ofReal_re, hc _ (norm_regularPolygon n j), Complex.re_sum] at hre; exact hre
    have hRHS_node (u : sphere (0 : ℂ) 1) :
        ∏ i ∈ s.support, (L i ((1 : ℝ) • (u : ℂ))) ^ s i =
          ∑ m ∈ I_d, (c m * (u : ℂ) ^ m).re := by
      rw [one_smul]
      have hre := congrArg Complex.re (hprod_eq (u : ℂ))
      rw [Complex.ofReal_re, hc (u : ℂ) (mem_sphere_zero_iff_norm.mp u.2), Complex.re_sum] at hre
      exact hre
    have hcont_zpow (m : ℤ) : Continuous fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ) ^ m :=
      continuous_subtype_val.zpow₀ m fun u ↦ Or.inl fun h0 ↦ by
        have hu := mem_sphere_zero_iff_norm.mp u.2; rw [h0] at hu; simp at hu
    simp_rw [hLHS_node, hRHS_node]
    rw [Finset.sum_comm, Finset.mul_sum,
      integral_finset_sum' I_d
        (fun m (u : sphere (0 : ℂ) 1) ↦ (c m * (u : ℂ) ^ m).re) fun m _ ↦
        ((Complex.continuous_re.comp
          (continuous_const.mul (hcont_zpow m))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hre := congrArg (fun z : ℂ ↦ (c m * z).re)
      (average_regularPolygon_eq_integral_zpow_complex hn m (by omega) (by omega))
    have hlhs_m :
        (c m * ((n : ℂ)⁻¹ * ∑ j : Fin n, (regularPolygon n j) ^ m)).re =
          (n : ℝ)⁻¹ * ∑ j : Fin n, (c m * (regularPolygon n j) ^ m).re := by
      rw [← mul_assoc, mul_comm (c m), mul_assoc, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
    have hrhs_m :
        (c m * (((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).re ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ) +
          Complex.I *
            ((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).im ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ))).re =
          ∫ u : sphere (0 : ℂ) 1, (c m * (u : ℂ) ^ m).re ∂(uniformSphereMeasure ℂ) := by
      have hi1 : Integrable (fun u : sphere (0 : ℂ) 1 ↦ (c m).re * ((u : ℂ) ^ m).re)
          (uniformSphereMeasure ℂ) :=
        (continuous_const.mul
          (Complex.continuous_re.comp (hcont_zpow m))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : sphere (0 : ℂ) 1 ↦ (c m).im * ((u : ℂ) ^ m).im)
          (uniformSphereMeasure ℂ) :=
        (continuous_const.mul
          (Complex.continuous_im.comp (hcont_zpow m))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [Complex.mul_re]
      rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
      simp
    rw [← hlhs_m, ← hrhs_m, hre]
  simp_rw [one_mul, MvPolynomial.eval_eq']
  rw [Finset.sum_comm, Finset.mul_sum,
    integral_finset_sum' P.support
      (fun s (u : sphere (0 : ℂ) 1) ↦ P.coeff s * ∏ i : Fin r, (L i ((1 : ℝ) • (u : ℂ))) ^ s i)
      fun s _ ↦ by
        have hcont : Continuous fun u : sphere (0 : ℂ) 1 ↦
            MvPolynomial.eval (fun i ↦ L i ((1 : ℝ) • (u : ℂ)))
              (MvPolynomial.monomial s (P.coeff s)) :=
          (continuous_mvPolynomial_eval _).comp (continuous_pi fun i ↦
            (L i).continuous_of_finiteDimensional.comp
              ((continuous_const (y := (1 : ℝ))).smul continuous_subtype_val))
        exact (hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).congr
          (Filter.Eventually.of_forall fun u ↦ by simp [MvPolynomial.eval_monomial])]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsupp_prod (w : Fin r → ℝ) :
      (∏ i : Fin r, w i ^ s i) = ∏ i ∈ s.support, w i ^ s i :=
    (Finsupp.prod_of_support_subset s (Finset.subset_univ _)
      (fun i e ↦ w i ^ e) (fun _ _ ↦ pow_zero _)).symm
  simp_rw [hsupp_prod]
  rw [show (n : ℝ)⁻¹ * ∑ j : Fin n, P.coeff s * ∏ i ∈ s.support, (L i (regularPolygon n j)) ^ s i =
        P.coeff s *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, ∏ i ∈ s.support, (L i (regularPolygon n j)) ^ s i) by
      rw [← Finset.mul_sum]; ring,
    hmonom s hs, ← integral_const_mul]

end RegularPolygonDesign

/-! ### 2. Planar circular design centrality and two-block design closure on $\mathbb{C}$ -/

section PlanarDesignCentrality

/-- Multiplying a weighted spherical $k$-design on $S^1 \subset \mathbb{C}$ by a unit complex
number $u$ (`‖u‖ = 1`) preserves the weighted spherical $k$-design property. -/
theorem isWeightedSphericalDesign_unit_mul {N k : ℕ} {m : Fin N → ℝ} {q : Fin N → ℂ}
    (hdes : IsWeightedSphericalDesign 1 k m q) {u : ℂ} (hu : ‖u‖ = 1) :
    IsWeightedSphericalDesign 1 k m (fun j ↦ u * q j) := by
  rw [isWeightedSphericalDesign_iff] at hdes ⊢
  rcases hdes with ⟨hR, hM, hm_pos, hnorm, hquad⟩
  refine ⟨hR, hM, hm_pos, fun j ↦ by rw [norm_mul, hu, one_mul, hnorm j], ?_⟩
  intro r L P hP
  let uC : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let rotU : ℂ ≃ₗᵢ[ℝ] ℂ := rotation uC
  let L' : Fin r → (ℂ →ₗ[ℝ] ℝ) := fun j ↦ (L j).comp rotU.toLinearMap
  have hL' (j : Fin r) (z : ℂ) : L' j z = L j (u * z) := rfl
  have h1 := hquad r L' P hP
  simp_rw [hL'] at h1
  rw [h1]
  let rotSphere : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 :=
    Subtype.map rotU fun y hy ↦ by simp [mem_sphere_zero_iff_norm.mp hy]
  have hmap : (uniformSphereMeasure ℂ).map rotSphere = uniformSphereMeasure ℂ :=
    rotU.map_uniformSphereMeasure
  have hmeas : AEMeasurable rotSphere (uniformSphereMeasure ℂ) :=
    ((rotU.continuous.comp continuous_subtype_val).subtype_mk _).measurable.aemeasurable
  let Φ : sphere (0 : ℂ) 1 → ℝ := fun y ↦ MvPolynomial.eval (fun j ↦ L j ((1 : ℝ) • (y : ℂ))) P
  have hΦ_cont : Continuous Φ :=
    (continuous_mvPolynomial_eval P).comp (continuous_pi fun j ↦
      (L j).continuous_of_finiteDimensional.comp
        ((continuous_const (y := (1 : ℝ))).smul continuous_subtype_val))
  have hint : Integrable Φ ((uniformSphereMeasure ℂ).map rotSphere) := by
    rw [hmap]
    exact hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have him := integral_map hmeas hint.aestronglyMeasurable
  rw [hmap] at him
  change ∫ u_1 : sphere (0 : ℂ) 1, MvPolynomial.eval (fun j ↦ L j (u * (1 : ℝ) • (u_1 : ℂ))) P
      ∂(uniformSphereMeasure ℂ) = ∫ y : sphere (0 : ℂ) 1, Φ y ∂(uniformSphereMeasure ℂ)
  rw [him]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Φ]
  simp only [one_smul]; rfl

/-- Concatenating two equal-weight spherical $k$-designs of equal size on $S_R(V)$ yields a
weighted spherical $k$-design with equal weights on `Fin (N + N)`. -/
theorem isWeightedSphericalDesign_append_equalWeight {N k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {R : ℝ} {q₁ q₂ : Fin N → V}
    (h₁ : IsWeightedSphericalDesign R k (fun _ : Fin N ↦ (1 : ℝ)) q₁)
    (h₂ : IsWeightedSphericalDesign R k (fun _ : Fin N ↦ (1 : ℝ)) q₂) :
    IsWeightedSphericalDesign R k (fun _ : Fin (N + N) ↦ (1 : ℝ)) (Fin.append q₁ q₂) := by
  rw [isWeightedSphericalDesign_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hR, hM₁, _, hnorm₁, hquad₁⟩
  rcases h₂ with ⟨_, _, _, hnorm₂, hquad₂⟩
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp [totalMass_def] at hM₁
  have hM1 : totalMass (fun _ : Fin N ↦ (1 : ℝ)) = N := by simp [totalMass_def]
  have hM2 : totalMass (fun _ : Fin (N + N) ↦ (1 : ℝ)) = (N + N : ℕ) := by simp [totalMass_def]
  refine ⟨hR, by rw [hM2]; positivity, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left]; exact hnorm₁ j
    · rw [Fin.append_right]; exact hnorm₂ j
  · intro r L P hP
    rw [hM2, Fin.sum_univ_add]
    have hq1 := hquad₁ r L P hP
    have hq2 := hquad₂ r L P hP
    rw [hM1] at hq1 hq2
    simp only [Fin.append_left, Fin.append_right, one_mul]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have h2N : (((N + N : ℕ) : ℝ)) = 2 * (N : ℝ) := by push_cast; ring
    rw [h2N]
    simp only [one_mul] at hq1 hq2
    calc
      (2 * (N : ℝ))⁻¹ *
          ((∑ i : Fin N, MvPolynomial.eval (fun j ↦ L j (q₁ i)) P) +
            (∑ i : Fin N, MvPolynomial.eval (fun j ↦ L j (q₂ i)) P))
        = (2 : ℝ)⁻¹ *
            (((N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ L j (q₁ i)) P) +
              ((N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ L j (q₂ i)) P)) := by
          field_simp [hN_ne]
      _ = (2 : ℝ)⁻¹ *
            ((∫ u : sphere (0 : V) 1,
                MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P ∂(uniformSphereMeasure V)) +
              (∫ u : sphere (0 : V) 1,
                MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P ∂(uniformSphereMeasure V))) := by
          rw [hq1, hq2]
      _ = ∫ u : sphere (0 : V) 1,
            MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P ∂(uniformSphereMeasure V) := by
          ring

private noncomputable def circleEvenForcePoly (k : ℕ) (x : ℂ) (L : ℂ →ₗ[ℝ] ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  (C ((2 : ℝ) ^ (k - 1)) * (1 - C x.re * X 0 - C x.im * X 1) ^ (k - 1)) *
    (C (L 1) * X 0 + C (L Complex.I) * X 1 - C (L x))

private lemma totalDegree_circleEvenForcePoly_le {k : ℕ} (hk : 1 ≤ k) (x : ℂ) (L : ℂ →ₗ[ℝ] ℝ) :
    (circleEvenForcePoly k x L).totalDegree ≤ k := by
  dsimp only [circleEvenForcePoly]
  have hlin1 : (1 - C x.re * X 0 - C x.im * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [show (1 - C x.re * X 0 - C x.im * X 1 : MvPolynomial (Fin 2) ℝ) =
      1 + C (-x.re) * X 0 + C (-x.im) * X 1 by simp [sub_eq_add_neg]]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X]; omega))))
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X]; omega)))
  have hlin2 :
      (C (L 1) * X 0 + C (L Complex.I) * X 1 - C (L x) : MvPolynomial (Fin 2) ℝ).totalDegree ≤
        1 := by
    rw [show (C (L 1) * X 0 + C (L Complex.I) * X 1 - C (L x) : MvPolynomial (Fin 2) ℝ) =
      C (L 1) * X 0 + C (L Complex.I) * X 1 + C (-L x) by simp [sub_eq_add_neg]]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X]; omega))
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X]; omega))))
      (by simp only [totalDegree_C]; omega))
  have hpow :
      ((1 - C x.re * X 0 - C x.im * X 1 : MvPolynomial (Fin 2) ℝ) ^ (k - 1)).totalDegree ≤
        k - 1 :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hlin1).trans (mul_one _).le)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_mul _ _) _ |>.trans ?_)
  simp only [totalDegree_C]
  omega

private lemma eval_circleEvenForcePoly_of_norm_one {k : ℕ} {x y : ℂ} (L : ℂ →ₗ[ℝ] ℝ) :
    MvPolynomial.eval (![y.re, y.im]) (circleEvenForcePoly k x L) =
      ((2 : ℝ) ^ (k - 1) * (1 - x.re * y.re - x.im * y.im) ^ (k - 1)) * L (y - x) := by
  have hy_decomp : y = (y.re : ℂ) + (y.im : ℂ) * Complex.I := (Complex.re_add_im y).symm
  have h1 : (y.re : ℂ) = y.re • (1 : ℂ) := by simp
  have h2 : (y.im : ℂ) * Complex.I = y.im • Complex.I := rfl
  have hLy : L y = y.re * L 1 + y.im * L Complex.I := by
    conv_lhs => rw [hy_decomp, h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [map_sub, hLy]
  dsimp only [circleEvenForcePoly]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma eval_circleEvenForcePoly_eq_force {k : ℕ} (hk : 1 ≤ k) {x y : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (L : ℂ →ₗ[ℝ] ℝ) :
    MvPolynomial.eval (![y.re, y.im]) (circleEvenForcePoly k x L) =
      L ((‖y - x‖ ^ ((2 * k : ℝ) - 2)) • (y - x)) := by
  have hnorm_sq : ‖y - x‖ ^ 2 = 2 * (1 - x.re * y.re - x.im * y.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hx, hy]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hexp : (2 * k : ℝ) - 2 = ((2 * (k - 1) : ℕ) : ℝ) := by
    have hk2 : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [← hk2, Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring
  rw [eval_circleEvenForcePoly_of_norm_one, map_smul, smul_eq_mul, hexp, Real.rpow_natCast,
    pow_mul, hnorm_sq, mul_pow]

private lemma integral_circleEvenForcePoly {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx : ‖x‖ = 1)
    (L : ℂ →ₗ[ℝ] ℝ) :
    (∫ u : sphere (0 : ℂ) 1,
        MvPolynomial.eval (![(u : ℂ).re, (u : ℂ).im]) (circleEvenForcePoly k x L)
          ∂(uniformSphereMeasure ℂ)) =
      (-(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ)) * L x := by
  let xC : Circle := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  let rotX : ℂ ≃ₗᵢ[ℝ] ℂ := rotation xC
  let rotSphere : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 :=
    Subtype.map rotX fun y hy ↦ by simp [mem_sphere_zero_iff_norm.mp hy]
  have hmap : (uniformSphereMeasure ℂ).map rotSphere = uniformSphereMeasure ℂ :=
    rotX.map_uniformSphereMeasure
  have hmeas : AEMeasurable rotSphere (uniformSphereMeasure ℂ) :=
    ((rotX.continuous.comp continuous_subtype_val).subtype_mk _).measurable.aemeasurable
  let g : sphere (0 : ℂ) 1 → ℝ := fun u ↦
    MvPolynomial.eval (![(u : ℂ).re, (u : ℂ).im]) (circleEvenForcePoly k x L)
  have hg_cont : Continuous g := by
    have hg_eq : g = fun u : sphere (0 : ℂ) 1 ↦
        ((2 : ℝ) ^ (k - 1) * (1 - x.re * (u : ℂ).re - x.im * (u : ℂ).im) ^ (k - 1)) *
          (L 1 * (u : ℂ).re + L Complex.I * (u : ℂ).im - L x) := by
      ext u; dsimp only [g, circleEvenForcePoly]
      simp only [map_mul, map_sub, map_add, map_one, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [hg_eq]
    have hre : Continuous fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him' : Continuous fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fun_prop
  have hint : Integrable g ((uniformSphereMeasure ℂ).map rotSphere) := by
    rw [hmap]
    exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have him := integral_map hmeas hint.aestronglyMeasurable
  rw [hmap] at him
  change ∫ u : sphere (0 : ℂ) 1, g u ∂(uniformSphereMeasure ℂ) = _
  rw [him, integral_uniformSphereMeasure_complex_eq]
  have hθ_eval (θ : ℝ) :
      g (rotSphere ⟨Complex.exp (θ * Complex.I),
        mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩) =
      ((2 : ℝ) ^ (k - 1) * (1 - Real.cos θ) ^ (k - 1) * (Real.cos θ - 1)) * L x +
        ((2 : ℝ) ^ (k - 1) * (1 - Real.cos θ) ^ (k - 1) * Real.sin θ) * L (x * Complex.I) := by
    let w : ℂ := Complex.exp (θ * Complex.I)
    have hrot_val :
        ((rotSphere ⟨w, mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩ :
          sphere (0 : ℂ) 1) : ℂ) = x * w := rfl
    dsimp only [g]
    rw [hrot_val, eval_circleEvenForcePoly_of_norm_one]
    have hinner : x.re * (x * w).re + x.im * (x * w).im = Real.cos θ := by
      have hx2 : x.re ^ 2 + x.im ^ 2 = 1 := by
        have hnsq := Complex.normSq_eq_norm_sq x
        rw [Complex.normSq_apply, hx, one_pow] at hnsq; linear_combination hnsq
      simp only [w, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      linear_combination Real.cos θ * hx2
    have hw_decomp : x * w - x = (Real.cos θ - 1) • x + (Real.sin θ) • (x * Complex.I) := by
      have hw1 : w = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        dsimp only [w]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hw1, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [show 1 - x.re * (x * w).re - x.im * (x * w).im = 1 - Real.cos θ by linarith,
      hw_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hθ_eval]
  let f₁ : ℝ → ℝ :=
    fun θ ↦ ((2 : ℝ) ^ (k - 1) * (1 - Real.cos θ) ^ (k - 1) * (Real.cos θ - 1)) * L x
  let f₂ : ℝ → ℝ := fun θ ↦
    ((2 : ℝ) ^ (k - 1) * (1 - Real.cos θ) ^ (k - 1) * Real.sin θ) * L (x * Complex.I)
  have hf₁_cont : Continuous f₁ := by dsimp only [f₁]; fun_prop
  have hf₂_cont : Continuous f₂ := by dsimp only [f₂]; fun_prop
  rw [intervalIntegral.integral_add
    (hf₁_cont.intervalIntegrable _ _) (hf₂_cont.intervalIntegrable _ _)]
  have hint₂ : ∫ θ in (0 : ℝ)..(2 * Real.pi), f₂ θ = 0 := by
    have hper : Function.Periodic f₂ (2 * Real.pi) := fun θ ↦ by
      dsimp only [f₂]; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hf₂_cont.intervalIntegrable (-Real.pi) 0) (hf₂_cont.intervalIntegrable 0 Real.pi)]
    have hneg : ∫ θ in (-Real.pi)..0, f₂ θ = -∫ θ in (0 : ℝ)..Real.pi, f₂ θ := by
      conv_lhs => rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg]
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [f₂]; simp [Real.cos_neg, Real.sin_neg]
    linarith
  have hint₁ :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f₁ θ =
        (-(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ)) * L x := by
    have hf₁_eq :
        (fun θ : ℝ ↦ f₁ θ) =
          fun θ : ℝ ↦ (-(2 : ℝ) ^ (2 * k - 1) * L x) * Real.sin (θ / 2) ^ (2 * k) := by
      ext θ; dsimp only [f₁]
      have h1cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h
        linear_combination -h - 2 * Real.sin_sq_add_cos_sq (θ / 2)
      have hpow2 : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ (2 * k - 1) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hpowsin : (Real.sin (θ / 2) ^ 2) ^ (k - 1) * Real.sin (θ / 2) ^ 2 =
          Real.sin (θ / 2) ^ (2 * k) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc
        ((2 : ℝ) ^ (k - 1) * (1 - Real.cos θ) ^ (k - 1) * (Real.cos θ - 1)) * L x
          = -(((2 : ℝ) ^ (k - 1) * (2 * Real.sin (θ / 2) ^ 2) ^ (k - 1) *
              (2 * Real.sin (θ / 2) ^ 2)) * L x) := by rw [← h1cos]; ring
        _ = (-(2 : ℝ) ^ (2 * k - 1) * L x) * Real.sin (θ / 2) ^ (2 * k) := by
            rw [mul_pow]; linear_combination
              (-Real.sin (θ / 2) ^ (2 * k) * L x) * hpow2 -
              ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) * 2 * L x) * hpowsin
    simp_rw [hf₁_eq, intervalIntegral.integral_const_mul]
    have hcomp : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ / 2) ^ (2 * k)) =
        2 * ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (2 * k) := by
      simpa [zero_div, show 2 * Real.pi / 2 = Real.pi by ring] using
        intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ Real.sin u ^ (2 * k))
          (a := 0) (b := 2 * Real.pi) (by norm_num : (2 : ℝ) ≠ 0)
    have hsym : (∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (2 * k)) =
        2 * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u ^ (2 * k) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2))
        ((by fun_prop : Continuous _).intervalIntegrable (Real.pi / 2) Real.pi)]
      have hright := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ ↦ Real.sin u ^ (2 * k)) (a := Real.pi / 2) (b := Real.pi) Real.pi
      simp only [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub]
        at hright
      linarith
    rw [hcomp, hsym, TauCeti.integral_sin_pow_even_eq_ascPochhammer k]
    have hmult := evenDesignMultiplier_two hk 1 1
    rw [evenDesignMultiplier_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
      ascPochhammer_eval_one] at hmult
    simp only [mul_one, one_pow] at hmult
    rw [← hmult]
    field_simp [Real.pi_pos.ne']
  rw [mul_add, hint₁, hint₂, mul_zero, add_zero]

/-- **Planar circular design centrality**: any centered collision-free weighted spherical
$k$-design ($k \ge 1$) on $S^1 \subset \mathbb{C}$ is a central configuration for $\sigma = 2k$
with planar multiplier $\lambda_{2,k}(M, 1) = -\frac{1}{2}\binom{2k}{k} M$. -/
theorem isHomogeneousCentralConfigWith_of_isWeightedSphericalDesign_circle {N k : ℕ}
    {m : Fin N → ℝ} {q : Fin N → ℂ} (hk : 1 ≤ k) (hcol : IsCollisionFree q)
    (hbar : barycenter m q = 0) (hdes : IsWeightedSphericalDesign 1 k m q) :
    IsHomogeneousCentralConfigWith (2 * k) m q
      (-(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) * totalMass m) := by
  rw [isWeightedSphericalDesign_iff] at hdes
  rw [isHomogeneousCentralConfigWith_iff]
  rcases hdes with ⟨_, hM, _, hnorm, hquad⟩
  refine ⟨hcol, fun i ↦ ?_⟩
  rw [hbar, sub_zero, homogeneousAccel_apply]
  let Lcoord : Fin 2 → (ℂ →ₗ[ℝ] ℝ) := ![Complex.reLm, Complex.imLm]
  have hcoord_eq (L : ℂ →ₗ[ℝ] ℝ) :
      L (∑ j ∈ Finset.univ.erase i, (m j * ‖q j - q i‖ ^ (((2 * k : ℕ) : ℝ) - 2)) • (q j - q i)) =
        L ((-(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) * totalMass m) • q i) := by
    have hsum_all :
        (∑ j ∈ Finset.univ.erase i, (m j * ‖q j - q i‖ ^ (((2 * k : ℕ) : ℝ) - 2)) • (q j - q i)) =
          ∑ j : Fin N, (m j * ‖q j - q i‖ ^ (((2 * k : ℕ) : ℝ) - 2)) • (q j - q i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp
    rw [hsum_all, map_sum]
    have hterm (j : Fin N) :
        L ((m j * ‖q j - q i‖ ^ (((2 * k : ℕ) : ℝ) - 2)) • (q j - q i)) =
          m j * MvPolynomial.eval (fun a ↦ Lcoord a (q j)) (circleEvenForcePoly k (q i) L) := by
      have hLj : (fun a ↦ Lcoord a (q j)) = ![(q j).re, (q j).im] := by
        funext a; fin_cases a <;> rfl
      rw [mul_smul, map_smul, smul_eq_mul, hLj,
        eval_circleEvenForcePoly_eq_force hk (hnorm i) (hnorm j)]
      push_cast; rfl
    simp_rw [hterm]
    have hq_poly := congrArg (totalMass m * ·)
      (hquad 2 Lcoord (circleEvenForcePoly k (q i) L)
        (totalDegree_circleEvenForcePoly_le hk (q i) L))
    rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hq_poly
    rw [hq_poly]
    have hint_eq := integral_circleEvenForcePoly hk (hnorm i) L
    have hL_eq :
        (fun u : sphere (0 : ℂ) 1 ↦
          MvPolynomial.eval (fun a ↦ Lcoord a ((1 : ℝ) • (u : ℂ)))
            (circleEvenForcePoly k (q i) L)) =
        fun u : sphere (0 : ℂ) 1 ↦
          MvPolynomial.eval (![(u : ℂ).re, (u : ℂ).im]) (circleEvenForcePoly k (q i) L) := by
      ext u
      exact congrArg (fun g ↦ MvPolynomial.eval g (circleEvenForcePoly k (q i) L))
        (by funext a; simp only [one_smul]; fin_cases a <;> rfl)
    rw [hL_eq, hint_eq, map_smul, smul_eq_mul]; ring
  exact Complex.ext (by simpa using hcoord_eq Complex.reLm)
    (by simpa using hcoord_eq Complex.imLm)

end PlanarDesignCentrality

/-! ### 3. Strict convexity of $\ge 3$ distinct points on a planar circle -/

section PlanarCircleConvexity

/-- Any $N \ge 3$ pairwise distinct points on a circle of radius $R > 0$ in a two-dimensional real
inner-product space form a strictly convex planar configuration (`IsStrictlyConvexConfig`). -/
theorem isStrictlyConvexConfig_of_norm_eq_of_isCollisionFree {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    (hN : 3 ≤ N) {R : ℝ} (hR : 0 < R) {q : Fin N → V}
    (hnorm : ∀ i : Fin N, ‖q i‖ = R) (hcol : IsCollisionFree q) :
    IsStrictlyConvexConfig q := by
  let _ : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  rw [isStrictlyConvexConfig_iff]
  refine ⟨hcol, ?_, ?_⟩
  · apply le_antisymm
    · rw [configDim_def, ← hdim]
      exact Submodule.finrank_le (vectorSpan ℝ (Set.range q))
    · by_contra hlt
      have hle1 : configDim q ≤ 1 := by omega
      rw [configDim_le_one_iff, collinear_iff_exists_forall_eq_smul_vadd] at hle1
      obtain ⟨p₀, v, hline⟩ := hle1
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by intro h; injection h with h'; omega
      have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := h01.symm
      have h20 : (⟨2, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by intro h; injection h with h'; omega
      have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by intro h; injection h with h'; omega
      have hv_ne : v ≠ 0 := by
        intro hv0
        obtain ⟨t₀, ht₀⟩ := hline (q ⟨0, by omega⟩) ⟨⟨0, by omega⟩, rfl⟩
        obtain ⟨t₁, ht₁⟩ := hline (q ⟨1, by omega⟩) ⟨⟨1, by omega⟩, rfl⟩
        rw [hv0, smul_zero, zero_vadd] at ht₀ ht₁
        exact hcol.ne h01 (ht₀.trans ht₁.symm)
      have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      have hquad (i : Fin N) :
          ∃ t : ℝ, (q i = (t • v +ᵥ p₀)) ∧
            ‖v‖ ^ 2 * t ^ 2 + 2 * ⟪p₀, v⟫ * t + (‖p₀‖ ^ 2 - R ^ 2) = 0 := by
        obtain ⟨t, ht⟩ := hline (q i) ⟨i, rfl⟩
        refine ⟨t, ht, ?_⟩
        have hsq : ‖t • v + p₀‖ ^ 2 = R ^ 2 := by
          have ht' : q i = t • v + p₀ := ht; rw [← ht', hnorm i]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left, real_inner_comm] at hsq
        linarith
      obtain ⟨t₀, hq₀, heq₀⟩ := hquad ⟨0, by omega⟩
      obtain ⟨t₁, hq₁, heq₁⟩ := hquad ⟨1, by omega⟩
      obtain ⟨t₂, hq₂, heq₂⟩ := hquad ⟨2, by omega⟩
      have hsum_root {t : ℝ} (ht : t ≠ t₀)
          (heq : ‖v‖ ^ 2 * t ^ 2 + 2 * ⟪p₀, v⟫ * t + (‖p₀‖ ^ 2 - R ^ 2) = 0) :
          t + t₀ = -(2 * ⟪p₀, v⟫) / ‖v‖ ^ 2 := by
        have hfac : ‖v‖ ^ 2 * (t + t₀) + 2 * ⟪p₀, v⟫ = 0 :=
          (mul_eq_zero.mp (by linear_combination heq - heq₀ :
            (‖v‖ ^ 2 * (t + t₀) + 2 * ⟪p₀, v⟫) * (t - t₀) = 0)).resolve_right
            (sub_ne_zero.mpr ht)
        field_simp [hv_sq_pos.ne']; linarith
      have ht12 : t₁ = t₂ := by
        have := hsum_root (fun h ↦ hcol.ne h10 (by rw [hq₁, hq₀, h])) heq₁
        have := hsum_root (fun h ↦ hcol.ne h20 (by rw [hq₂, hq₀, h])) heq₂
        linarith
      exact hcol.ne h12 (by rw [hq₁, hq₂, ht12])
  · intro i
    rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ (Set.range q) ⟨i, rfl⟩, ?_⟩
    intro x hx y hy hmem
    rw [openSegment_eq_image] at hmem
    obtain ⟨t, ht01, hxy⟩ := hmem
    have hball_sub : convexHull ℝ (Set.range q) ⊆ closedBall (0 : V) R :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; simp [hnorm j]) (convex_closedBall (0 : V) R)
    let halfSpace : Set V := {u : V | ⟪q i, u⟫ ≤ R ^ 2}
    have hhalf_conv : Convex ℝ halfSpace := by
      intro u hu v hv a b ha hb hab
      change ⟪q i, u⟫ ≤ R ^ 2 at hu; change ⟪q i, v⟫ ≤ R ^ 2 at hv
      change ⟪q i, a • u + b • v⟫ ≤ R ^ 2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith
    have hhalf_sub : convexHull ℝ (Set.range q) ⊆ halfSpace := by
      refine convexHull_min
        (by
          rintro _ ⟨j, rfl⟩
          change ⟪q i, q j⟫ ≤ R ^ 2
          exact (real_inner_le_norm (q i) (q j)).trans (by rw [hnorm i, hnorm j]; ring_nf; rfl))
        hhalf_conv
    have hix : ⟪q i, x⟫ ≤ R ^ 2 := hhalf_sub hx
    have hiy : ⟪q i, y⟫ ≤ R ^ 2 := hhalf_sub hy
    have hlin : (1 - t) * ⟪q i, x⟫ + t * ⟪q i, y⟫ = R ^ 2 := by
      have h0 := congrArg (fun u : V ↦ ⟪q i, u⟫) hxy
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h0
      simp only [real_inner_self_eq_norm_sq, hnorm i] at h0; exact h0
    have h_eq_of_inner {u : V} (hu : u ∈ convexHull ℝ (Set.range q)) (hinn : ⟪q i, u⟫ = R ^ 2) :
        u = q i := by
      have hu_norm : ‖u‖ ≤ R := by simpa using hball_sub hu
      have hu_sq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
      have hsq : ‖q i - u‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real, hnorm i, hinn]; linarith
      exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q i - u)]))).symm
    exact ⟨h_eq_of_inner hx (by nlinarith [ht01.1, ht01.2]),
      h_eq_of_inner hy (by nlinarith [ht01.1, ht01.2])⟩

end PlanarCircleConvexity

/-! ### 4. Normalized planar shape invariant and similarity invariance -/

section PlanarShapeInvariant

/-- Scale- and Euclidean-similarity-invariant normalized $n$th angular moment
$\mathcal{J}_n(Z) = |\sum_j (z_j - c(Z))^n| / \sum_j |z_j - c(Z)|^n$. -/
@[expose] def normalizedPlanarShapeInvariant {N : ℕ} (n : ℕ) (z : Fin N → ℂ) : ℝ :=
  ‖∑ j : Fin N, (z j - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z) ^ n‖ /
    ∑ j : Fin N, ‖z j - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z‖ ^ n

/-- Definitional unfolding of `normalizedPlanarShapeInvariant`. -/
theorem normalizedPlanarShapeInvariant_def {N : ℕ} (n : ℕ) (z : Fin N → ℂ) :
    normalizedPlanarShapeInvariant n z =
      ‖∑ j : Fin N, (z j - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z) ^ n‖ /
        ∑ j : Fin N, ‖z j - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z‖ ^ n :=
  rfl

/-- Simplified planar shape invariant $J_n(Z) = \frac{1}{N} |\sum_j z_j^n|$ for centered
unit-circle configurations. -/
@[expose] def planarShapeInvariant {N : ℕ} (n : ℕ) (z : Fin N → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ‖∑ j : Fin N, (z j) ^ n‖

/-- Definitional unfolding of `planarShapeInvariant`. -/
theorem planarShapeInvariant_def {N : ℕ} (n : ℕ) (z : Fin N → ℂ) :
    planarShapeInvariant n z = (N : ℝ)⁻¹ * ‖∑ j : Fin N, (z j) ^ n‖ :=
  rfl

/-- `normalizedPlanarShapeInvariant` is invariant under `IsWeightedSimilar (fun _ ↦ 1)`. -/
theorem normalizedPlanarShapeInvariant_eq_of_isWeightedSimilar {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {z z' : Fin N → ℂ} (hsim : IsWeightedSimilar (fun _ : Fin N ↦ (1 : ℝ)) z z') :
    normalizedPlanarShapeInvariant n z' = normalizedPlanarShapeInvariant n z := by
  rw [isWeightedSimilar_iff] at hsim
  rcases hsim with ⟨a₀, s, Q, π, hs, _, hq⟩
  have hM : totalMass (fun _ : Fin N ↦ (1 : ℝ)) ≠ 0 := by simp [totalMass_def]; omega
  let w : Fin N → ℂ := fun j ↦ z j - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z
  let f : ℂ →ₗ[ℝ] ℂ := s • Q.toLinearMap
  have hf_apply (x : ℂ) : f x = s • Q x := rfl
  have hbar' : barycenter (fun _ : Fin N ↦ (1 : ℝ)) z' =
      a₀ + s • Q (barycenter (fun _ : Fin N ↦ (1 : ℝ)) z) := by
    have hz' : z' = fun i ↦ f (z (π i)) + a₀ := by ext i; rw [hq i, hf_apply, add_comm]
    rw [hz', barycenter_add_const hM, add_comm]
    have hcomp : barycenter (fun _ : Fin N ↦ (1 : ℝ)) (fun i ↦ f (z (π i))) =
        f (barycenter (fun _ : Fin N ↦ (1 : ℝ)) z) := by
      have h1 : (fun i ↦ f (z (π i))) = f ∘ (z ∘ π) := rfl
      rw [h1, barycenter_comp_linearMap]
      exact congrArg f (barycenter_comp_equiv π (fun _ : Fin N ↦ (1 : ℝ)) z)
    rw [hcomp, hf_apply]
  have hw' (i : Fin N) : z' i - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z' = s • Q (w (π i)) := by
    rw [hq i, hbar', add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]
  obtain ⟨u, hQ⟩ := linear_isometry_complex Q
  have hnum_Q : ‖∑ j : Fin N, (Q (w j)) ^ n‖ = ‖∑ j : Fin N, (w j) ^ n‖ := by
    rcases hQ with rfl | rfl
    · have hpow (j : Fin N) : (rotation u (w j)) ^ n = ((u : ℂ) ^ n) * (w j) ^ n := by
        rw [rotation_apply, mul_pow]
      simp_rw [hpow, ← Finset.mul_sum, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
    · have hpow (j : Fin N) :
          ((Complex.conjLIE.trans (rotation u)) (w j)) ^ n =
            ((u : ℂ) ^ n) * (starRingEnd ℂ) ((w j) ^ n) := by
        rw [LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply, mul_pow,
          map_pow]
      simp_rw [hpow, ← Finset.mul_sum, ← map_sum, norm_mul, norm_pow, Circle.norm_coe, one_pow,
        one_mul, Complex.norm_conj]
  have hnum :
      ‖∑ i : Fin N, (z' i - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z') ^ n‖ =
        s ^ n * ‖∑ j : Fin N, (w j) ^ n‖ := by
    simp_rw [hw', Equiv.sum_comp π (fun j ↦ (s • Q (w j)) ^ n)]
    have hsmul (j : Fin N) : (s • Q (w j)) ^ n = ((s : ℂ) ^ n) * (Q (w j)) ^ n := by
      rw [Complex.real_smul, mul_pow]
    simp_rw [hsmul]
    rw [← Finset.mul_sum, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs.le, hnum_Q]
  have hden :
      (∑ i : Fin N, ‖z' i - barycenter (fun _ : Fin N ↦ (1 : ℝ)) z'‖ ^ n) =
        s ^ n * ∑ j : Fin N, ‖w j‖ ^ n := by
    simp_rw [hw', Equiv.sum_comp π (fun j ↦ ‖s • Q (w j)‖ ^ n)]
    have hsmul (j : Fin N) : ‖s • Q (w j)‖ ^ n = s ^ n * ‖w j‖ ^ n := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, Q.norm_map, mul_pow]
    simp_rw [hsmul, ← Finset.mul_sum]
  rw [normalizedPlanarShapeInvariant_def, normalizedPlanarShapeInvariant_def, hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero n hs.ne')

/-- For centered unit-circle configurations (`barycenter = 0` and `∀ j, ‖z j‖ = 1`),
`normalizedPlanarShapeInvariant` coincides with `planarShapeInvariant`. -/
theorem normalizedPlanarShapeInvariant_eq_planarShapeInvariant {N : ℕ} (n : ℕ)
    {z : Fin N → ℂ} (hbar : barycenter (fun _ : Fin N ↦ (1 : ℝ)) z = 0)
    (hnorm : ∀ j : Fin N, ‖z j‖ = 1) :
    normalizedPlanarShapeInvariant n z = planarShapeInvariant n z := by
  rw [normalizedPlanarShapeInvariant_def, planarShapeInvariant_def]
  simp only [hbar, sub_zero, hnorm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

end PlanarShapeInvariant

/-! ### 5. Two-polygon families $X_\phi^{(k)}$, Theorem 1.10, and Sections 1.4–1.5 -/

section TwoRegularPolygons

/-- Two-polygon configuration $X_\phi^{(k)} = P_{k+1} \cup e^{i\phi} P_{k+1}$ of $2(k + 1)$ points
in $\mathbb{C}$. -/
@[expose] def twoRegularPolygons (k : ℕ) (φ : ℝ) : Fin ((k + 1) + (k + 1)) → ℂ :=
  Fin.append (regularPolygon (k + 1))
    (fun j ↦ Complex.exp (φ * Complex.I) * regularPolygon (k + 1) j)

/-- Definitional unfolding of `twoRegularPolygons`. -/
theorem twoRegularPolygons_def (k : ℕ) (φ : ℝ) :
    twoRegularPolygons k φ =
      Fin.append (regularPolygon (k + 1))
        (fun j ↦ Complex.exp (φ * Complex.I) * regularPolygon (k + 1) j) :=
  rfl

/-- Evaluation of `twoRegularPolygons k φ` on the first polygon $P_{k+1}$. -/
@[simp, grind =]
theorem twoRegularPolygons_apply_left (k : ℕ) (φ : ℝ) (j : Fin (k + 1)) :
    twoRegularPolygons k φ (Fin.castAdd (k + 1) j) = regularPolygon (k + 1) j := by
  rw [twoRegularPolygons_def, Fin.append_left]

/-- Evaluation of `twoRegularPolygons k φ` on the rotated polygon $e^{i\phi} P_{k+1}$. -/
@[grind =]
theorem twoRegularPolygons_apply_right (k : ℕ) (φ : ℝ) (j : Fin (k + 1)) :
    twoRegularPolygons k φ (Fin.natAdd (k + 1) j) =
      Complex.exp (φ * Complex.I) * regularPolygon (k + 1) j := by
  rw [twoRegularPolygons_def, Fin.append_right]

/-- Every vertex of `twoRegularPolygons k φ` lies on the unit circle $S^1 \subset \mathbb{C}$. -/
@[simp, grind =]
theorem norm_twoRegularPolygons (k : ℕ) (φ : ℝ) (i : Fin ((k + 1) + (k + 1))) :
    ‖twoRegularPolygons k φ i‖ = 1 := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [twoRegularPolygons_apply_left, norm_regularPolygon]
  · rw [twoRegularPolygons_apply_right, norm_mul, Complex.norm_exp_ofReal_mul_I,
      norm_regularPolygon, mul_one]

/-- For `1 ≤ k`, the equal-mass barycenter of `twoRegularPolygons k φ` is `0`. -/
theorem barycenter_twoRegularPolygons {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    barycenter (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) (twoRegularPolygons k φ) = 0 := by
  rw [barycenter_def, Fin.sum_univ_add]
  simp only [one_smul, twoRegularPolygons_apply_left, twoRegularPolygons_apply_right,
    ← Finset.mul_sum, sum_regularPolygon_eq_zero (by omega : 2 ≤ k + 1), mul_zero, add_zero,
    smul_zero]

/-- Characterization of $e^{i n \phi} = 1$ as $\phi \equiv 0 \pmod{2\pi / n}$. -/
theorem exp_nat_mul_I_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    Complex.exp (((n : ℕ) : ℂ) * φ * Complex.I) = 1 ↔
      ∃ m : ℤ, φ = (m : ℝ) * (2 * Real.pi / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hnC_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm1 : (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I =
        ((m : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by push_cast; linear_combination hm
    have hm2 : (n : ℝ) * φ = (m : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hm1)
    field_simp [hn_ne]; linarith
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hnC_ne]

/-- Collision-free characterization: `twoRegularPolygons k φ` is collision-free if and only
if $e^{i(k+1)\phi} \ne 1$. -/
theorem isCollisionFree_twoRegularPolygons_iff (k : ℕ) (φ : ℝ) :
    IsCollisionFree (twoRegularPolygons k φ) ↔
      Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I) ≠ 1 := by
  have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  constructor
  · intro hcol hexp
    obtain ⟨m, hφ⟩ := (exp_nat_mul_I_eq_one_iff (by omega : 1 ≤ k + 1) φ).mp hexp
    let nZ : ℤ := ((k + 1 : ℕ) : ℤ)
    have hnZ_pos : 0 < nZ := by dsimp only [nZ]; omega
    have hr_nonneg : 0 ≤ m % nZ := Int.emod_nonneg m hnZ_pos.ne'
    have hr_lt : m % nZ < nZ := Int.emod_lt_of_pos m hnZ_pos
    let j : Fin (k + 1) := ⟨(m % nZ).toNat, by omega⟩
    have hrot_eq : Complex.exp (φ * Complex.I) = regularPolygon (k + 1) j := by
      have hm_real : (m : ℝ) = ((m / nZ : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) + ((m % nZ : ℤ) : ℝ) := by
        have := Int.mul_ediv_add_emod m nZ
        have hm' : m = (m / nZ) * nZ + m % nZ := by linarith [mul_comm nZ (m / nZ)]
        exact_mod_cast hm'
      have hj_cast : (j : ℝ) = ((m % nZ : ℤ) : ℝ) := by
        dsimp only [j]; exact_mod_cast Int.toNat_of_nonneg hr_nonneg
      have harg : (φ : ℂ) * Complex.I =
          ((m / nZ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (2 * Real.pi * (j : ℝ) / ((k + 1 : ℕ) : ℝ) * Complex.I) := by
        rw [hφ, hm_real, hj_cast]; push_cast; field_simp [hn_pos.ne']
      rw [regularPolygon_def, harg, Complex.exp_add, Complex.exp_int_mul,
        Complex.exp_two_pi_mul_I, one_zpow, one_mul]
    have hne : Fin.natAdd (k + 1) (⟨0, by omega⟩ : Fin (k + 1)) ≠ Fin.castAdd (k + 1) j := by
      intro h; have hval := congrArg Fin.val h; simp at hval; have hj_lt := j.2; omega
    exact hcol.ne hne (by
      rw [twoRegularPolygons_apply_right, twoRegularPolygons_apply_left,
        regularPolygon_zero (by omega), mul_one, hrot_eq])
  · intro hexp
    rw [isCollisionFree_iff]
    intro i₁ i₂ hne heq
    revert hne heq
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) i₁
    · refine Fin.addCases (fun j₂ hne heq ↦ ?_) (fun j₂ _ heq ↦ ?_) i₂
      · rw [twoRegularPolygons_apply_left, twoRegularPolygons_apply_left] at heq
        exact hne (congrArg _ (regularPolygon_injective (k + 1) heq))
      · rw [twoRegularPolygons_apply_left, twoRegularPolygons_apply_right] at heq
        apply hexp
        have hpow := congrArg (fun z : ℂ ↦ z ^ (k + 1)) heq
        rw [regularPolygon_pow_nat, mul_pow, regularPolygon_pow_nat, mul_one,
          ← Complex.exp_nat_mul, ← mul_assoc] at hpow
        exact hpow.symm
    · refine Fin.addCases (fun j₂ _ heq ↦ ?_) (fun j₂ hne heq ↦ ?_) i₂
      · rw [twoRegularPolygons_apply_right, twoRegularPolygons_apply_left] at heq
        apply hexp
        have hpow := congrArg (fun z : ℂ ↦ z ^ (k + 1)) heq
        rw [mul_pow, regularPolygon_pow_nat, mul_one, regularPolygon_pow_nat,
          ← Complex.exp_nat_mul, ← mul_assoc] at hpow
        exact hpow
      · rw [twoRegularPolygons_apply_right, twoRegularPolygons_apply_right] at heq
        exact hne (congrArg _ (regularPolygon_injective (k + 1)
          (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)))

/-- Every $\phi \in (0, \pi / (k + 1))$ yields a collision-free two-polygon configuration
`twoRegularPolygons k φ`. -/
theorem isCollisionFree_twoRegularPolygons_of_mem_Ioo (k : ℕ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ))) :
    IsCollisionFree (twoRegularPolygons k φ) := by
  rw [isCollisionFree_twoRegularPolygons_iff]
  intro hexp
  obtain ⟨m, hm⟩ := (exp_nat_mul_I_eq_one_iff (by omega : 1 ≤ k + 1) φ).mp hexp
  have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h0 : 0 < (m : ℝ) * (2 * Real.pi / ((k + 1 : ℕ) : ℝ)) := hm ▸ hφ.1
  have h1 : (m : ℝ) * (2 * Real.pi / ((k + 1 : ℕ) : ℝ)) < Real.pi / ((k + 1 : ℕ) : ℝ) :=
    hm ▸ hφ.2
  have hm_pos : (0 : ℝ) < m := by
    by_contra hle
    have : (m : ℝ) * (2 * Real.pi / ((k + 1 : ℕ) : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by positivity)
    linarith
  have hm_ge : (1 : ℝ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm_pos
    exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hmul : 1 * (2 * Real.pi / ((k + 1 : ℕ) : ℝ)) ≤
      (m : ℝ) * (2 * Real.pi / ((k + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right hm_ge (by positivity)
  have hpi_div : 0 < Real.pi / ((k + 1 : ℕ) : ℝ) := div_pos Real.pi_pos hn_pos
  linarith [show 2 * Real.pi / ((k + 1 : ℕ) : ℝ) = 2 * (Real.pi / ((k + 1 : ℕ) : ℝ)) by ring]

/-- For every $k \ge 0$ and $\phi \in \mathbb{R}$, `twoRegularPolygons k φ` with equal weights $1$
is a weighted spherical $k$-design on $S^1 \subset \mathbb{C}$. -/
theorem isWeightedSphericalDesign_twoRegularPolygons (k : ℕ) (φ : ℝ) :
    IsWeightedSphericalDesign 1 k
      (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) (twoRegularPolygons k φ) := by
  have hbase : IsWeightedSphericalDesign 1 k
      (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (regularPolygon (k + 1)) := by
    simpa using isWeightedSphericalDesign_regularPolygon (n := k + 1) (by omega)
  exact isWeightedSphericalDesign_append_equalWeight hbase
    (isWeightedSphericalDesign_unit_mul hbase (Complex.norm_exp_ofReal_mul_I φ))

/-- For every $k \ge 1$ and collision-free $\phi$, `twoRegularPolygons k φ` with equal weights $1$
is a central configuration for $\sigma = 2k$ with multiplier $\lambda = -(k + 1)\binom{2k}{k}$. -/
theorem isHomogeneousCentralConfigWith_twoRegularPolygons {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hcol : IsCollisionFree (twoRegularPolygons k φ)) :
    IsHomogeneousCentralConfigWith (2 * k)
      (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) (twoRegularPolygons k φ)
      (-((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ)) := by
  have hcc := isHomogeneousCentralConfigWith_of_isWeightedSphericalDesign_circle hk hcol
    (barycenter_twoRegularPolygons hk φ) (isWeightedSphericalDesign_twoRegularPolygons k φ)
  rw [show totalMass (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) = 2 * ((k + 1 : ℕ) : ℝ) by
    simp [totalMass_def]; ring] at hcc
  convert hcc using 1; ring

/-- For every $k \ge 1$ and collision-free $\phi$, `twoRegularPolygons k φ` is strictly convex
(`IsStrictlyConvexConfig`). -/
theorem isStrictlyConvexConfig_twoRegularPolygons {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hcol : IsCollisionFree (twoRegularPolygons k φ)) :
    IsStrictlyConvexConfig (twoRegularPolygons k φ) :=
  isStrictlyConvexConfig_of_norm_eq_of_isCollisionFree Complex.finrank_real_complex
    (by omega : 3 ≤ (k + 1) + (k + 1)) zero_lt_one (norm_twoRegularPolygons k φ) hcol

/-- Explicit shape-invariant evaluation:
$J_{k+1}(X_\phi^{(k)}) = |\cos((k + 1)\phi / 2)|$. -/
theorem planarShapeInvariant_twoRegularPolygons (k : ℕ) (φ : ℝ) :
    planarShapeInvariant (k + 1) (twoRegularPolygons k φ) =
      |Real.cos (((k + 1 : ℕ) : ℝ) * φ / 2)| := by
  rw [planarShapeInvariant_def, Fin.sum_univ_add,
    show (∑ j : Fin (k + 1), (twoRegularPolygons k φ (Fin.castAdd (k + 1) j)) ^ (k + 1)) =
      ((k + 1 : ℕ) : ℂ) by
      simp only [twoRegularPolygons_apply_left, regularPolygon_pow_nat, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one],
    show (∑ j : Fin (k + 1), (twoRegularPolygons k φ (Fin.natAdd (k + 1) j)) ^ (k + 1)) =
      ((k + 1 : ℕ) : ℂ) * Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I) by
      simp only [twoRegularPolygons_apply_right, mul_pow, regularPolygon_pow_nat, mul_one,
        ← Complex.exp_nat_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf,
    show (((k + 1) + (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  let θ : ℝ := ((k + 1 : ℕ) : ℝ) * φ / 2
  have hexp_half :
      (1 : ℂ) + Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * (2 * (Real.cos θ : ℂ)) := by
    rw [show (2 * (Real.cos θ : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) by
      rw [Complex.ofReal_cos, Complex.cos]; ring,
      mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((k + 1 : ℕ) : ℂ) * φ * Complex.I by
        dsimp only [θ]; push_cast; ring,
      show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, add_comm]
  rw [show ((k + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) * Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I) =
        ((2 * ((k + 1 : ℕ) : ℝ) * Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by
      calc
        ((k + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) * Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I)
          = ((k + 1 : ℕ) : ℂ) * (1 + Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I)) := by ring
        _ = ((k + 1 : ℕ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (2 * (Real.cos θ : ℂ))) := by
            rw [hexp_half]
        _ = ((2 * ((k + 1 : ℕ) : ℝ) * Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
            push_cast; ring,
    norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * ((k + 1 : ℕ) : ℝ))]
  dsimp only [θ]
  field_simp [hn_pos.ne']

/-- On the fundamental interval $(0, \pi / (k + 1))$, the shape invariant
$\phi \mapsto J_{k+1}(X_\phi^{(k)})$ is strictly decreasing. -/
theorem strictAntiOn_planarShapeInvariant_twoRegularPolygons (k : ℕ) :
    StrictAntiOn (fun φ ↦ planarShapeInvariant (k + 1) (twoRegularPolygons k φ))
      (Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ))) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  dsimp only
  rw [planarShapeInvariant_twoRegularPolygons, planarShapeInvariant_twoRegularPolygons]
  have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hθ₁_pos : 0 < ((k + 1 : ℕ) : ℝ) * φ₁ / 2 := by nlinarith [hφ₁.1]
  have hθ₂_pos : 0 < ((k + 1 : ℕ) : ℝ) * φ₂ / 2 := by nlinarith [hφ₂.1]
  have hθ₁_lt : ((k + 1 : ℕ) : ℝ) * φ₁ / 2 < Real.pi / 2 := by
    linarith [(lt_div_iff₀ hn_pos).mp hφ₁.2, mul_comm φ₁ ((k + 1 : ℕ) : ℝ)]
  have hθ₂_lt : ((k + 1 : ℕ) : ℝ) * φ₂ / 2 < Real.pi / 2 := by
    linarith [(lt_div_iff₀ hn_pos).mp hφ₂.2, mul_comm φ₂ ((k + 1 : ℕ) : ℝ)]
  rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁_lt⟩),
    abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₂_lt⟩)]
  exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
    ⟨by linarith, by linarith [Real.pi_pos]⟩ (by nlinarith)

/-- **Theorem 1.10 (`\label{thm:planar-polygonal-families}`, planar polygonal families)**:
for every integer $k \ge 2$:
1. Every collision-free member $X_\phi^{(k)} = P_{k+1} \cup e^{i\phi} P_{k+1}$
   ($e^{i(k+1)\phi} \ne 1$) with equal masses $1$ is a strictly convex central configuration for
   $\sigma = 2k$ with multiplier $\lambda = -(k + 1)\binom{2k}{k}$.
2. Distinct angles $\phi_1 \ne \phi_2$ in $(0, \pi / (k + 1))$ yield pairwise non-similar
   configurations (`¬ IsWeightedSimilar (fun _ ↦ 1) ...`). -/
theorem planarPolygonalFamily_main {k : ℕ} (hk : 2 ≤ k) :
    (∀ φ : ℝ, Complex.exp (((k + 1 : ℕ) : ℂ) * φ * Complex.I) ≠ 1 →
      IsStrictlyConvexConfig (twoRegularPolygons k φ) ∧
      IsHomogeneousCentralConfigWith (2 * k)
        (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) (twoRegularPolygons k φ)
        (-((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ))) ∧
    (∀ φ₁ ∈ Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ)),
      ∀ φ₂ ∈ Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ)),
        φ₁ ≠ φ₂ →
          ¬ IsWeightedSimilar (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ))
            (twoRegularPolygons k φ₁) (twoRegularPolygons k φ₂)) := by
  refine ⟨fun φ hexp ↦ ?_, fun φ₁ hφ₁ φ₂ hφ₂ hne hsim ↦ ?_⟩
  · have hcol := (isCollisionFree_twoRegularPolygons_iff k φ).mpr hexp
    exact ⟨isStrictlyConvexConfig_twoRegularPolygons (by omega) hcol,
      isHomogeneousCentralConfigWith_twoRegularPolygons (by omega) hcol⟩
  · have hinv_norm := normalizedPlanarShapeInvariant_eq_of_isWeightedSimilar
      (by omega : 1 ≤ (k + 1) + (k + 1)) (k + 1) hsim
    rw [normalizedPlanarShapeInvariant_eq_planarShapeInvariant (k + 1)
          (barycenter_twoRegularPolygons (by omega : 1 ≤ k) φ₂) (norm_twoRegularPolygons k φ₂),
        normalizedPlanarShapeInvariant_eq_planarShapeInvariant (k + 1)
          (barycenter_twoRegularPolygons (by omega : 1 ≤ k) φ₁) (norm_twoRegularPolygons k φ₁)]
      at hinv_norm
    exact hne ((strictAntiOn_planarShapeInvariant_twoRegularPolygons k).injOn
      hφ₂ hφ₁ hinv_norm).symm

/-! #### Explicit Section 1.4 quartic family ($k = 2$, $\sigma = 4$, $N = 6$, $\lambda = -18$) -/

/-- Section 1.4 two-triangle family $X_\phi = P_3 \cup e^{i\phi} P_3$ of $6$ equal-mass bodies. -/
@[expose] def quarticTwoTriangles (φ : ℝ) : Fin 6 → ℂ :=
  twoRegularPolygons 2 φ

/-- Definitional unfolding of `quarticTwoTriangles`. -/
theorem quarticTwoTriangles_def (φ : ℝ) :
    quarticTwoTriangles φ = twoRegularPolygons 2 φ :=
  rfl

/-- Section 1.4: for every $\phi$ with $e^{3i\phi} \ne 1$,
`quarticTwoTriangles φ` is a strictly convex central configuration for the quartic potential
$\sigma = 4$ with multiplier $\lambda = -18$. -/
theorem quarticTwoTriangles_centralConfig {φ : ℝ}
    (hexp : Complex.exp ((3 : ℂ) * φ * Complex.I) ≠ 1) :
    IsStrictlyConvexConfig (quarticTwoTriangles φ) ∧
      IsHomogeneousCentralConfigWith 4 (fun _ : Fin 6 ↦ (1 : ℝ)) (quarticTwoTriangles φ) (-18) := by
  obtain ⟨hconv, hcc⟩ :=
    (planarPolygonalFamily_main (k := 2) (le_refl 2)).1 φ (by simpa using hexp)
  rw [show -((2 + 1 : ℕ) : ℝ) * (Nat.choose (2 * 2) 2 : ℝ) = -18 by norm_num [Nat.choose],
    show ((2 : ℝ) * (2 : ℕ)) = 4 by norm_num] at hcc
  exact ⟨hconv, hcc⟩

/-- Section 1.4:
$J_3(X_\phi) = |\cos(3\phi / 2)|$, strictly decreasing on $(0, \pi / 3)$. -/
theorem quarticTwoTriangles_shapeInvariant (φ : ℝ) :
    planarShapeInvariant 3 (quarticTwoTriangles φ) = |Real.cos (3 * φ / 2)| := by
  simpa [quarticTwoTriangles_def] using planarShapeInvariant_twoRegularPolygons 2 φ

/-! #### Explicit Section 1.5 sextic family ($k = 3$, $\sigma = 6$, $N = 8$, $\lambda = -80$) -/

/-- Section 1.5 two-square family $Y_\phi = P_4 \cup e^{i\phi} P_4$ of $8$ equal-mass bodies. -/
@[expose] def sexticTwoSquares (φ : ℝ) : Fin 8 → ℂ :=
  twoRegularPolygons 3 φ

/-- Definitional unfolding of `sexticTwoSquares`. -/
theorem sexticTwoSquares_def (φ : ℝ) :
    sexticTwoSquares φ = twoRegularPolygons 3 φ :=
  rfl

/-- Section 1.5: for every $\phi$ with $e^{4i\phi} \ne 1$,
`sexticTwoSquares φ` is a strictly convex central configuration for the sextic potential
$\sigma = 6$ with multiplier $\lambda = -80$. -/
theorem sexticTwoSquares_centralConfig {φ : ℝ}
    (hexp : Complex.exp ((4 : ℂ) * φ * Complex.I) ≠ 1) :
    IsStrictlyConvexConfig (sexticTwoSquares φ) ∧
      IsHomogeneousCentralConfigWith 6 (fun _ : Fin 8 ↦ (1 : ℝ)) (sexticTwoSquares φ) (-80) := by
  obtain ⟨hconv, hcc⟩ :=
    (planarPolygonalFamily_main (k := 3) (by omega)).1 φ (by simpa using hexp)
  rw [show -((3 + 1 : ℕ) : ℝ) * (Nat.choose (2 * 3) 3 : ℝ) = -80 by norm_num [Nat.choose],
    show ((2 : ℝ) * (3 : ℕ)) = 6 by norm_num] at hcc
  exact ⟨hconv, hcc⟩

/-- Section 1.5:
$J_4(Y_\phi) = |\cos(2\phi)|$, strictly decreasing on $(0, \pi / 4)$. -/
theorem sexticTwoSquares_shapeInvariant (φ : ℝ) :
    planarShapeInvariant 4 (sexticTwoSquares φ) = |Real.cos (2 * φ)| := by
  rw [sexticTwoSquares_def, planarShapeInvariant_twoRegularPolygons]
  congr 2; push_cast; ring

/-! #### Uncountable pairwise non-similar families at equal masses -/

private lemma isHomogeneousCentralConfigWith_comp_linearIsometryEquiv {N : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V} {lam : ℝ}
    (hcc : IsHomogeneousCentralConfigWith σ m q lam) :
    IsHomogeneousCentralConfigWith σ m (e ∘ q) lam := by
  rw [isHomogeneousCentralConfigWith_iff, isCollisionFree_iff] at hcc ⊢
  refine ⟨fun i j hij heq ↦ @hcc.1 i j hij (e.injective heq), fun i ↦ ?_⟩
  have hacc : homogeneousAccel σ m (e ∘ q) i = e (homogeneousAccel σ m q i) := by
    rw [homogeneousAccel_apply, homogeneousAccel_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Function.comp_apply, ← map_sub, e.norm_map, map_smul]
  have hbar : barycenter m (e ∘ q) = e (barycenter m q) :=
    barycenter_comp_linearMap e.toLinearMap m q
  rw [hacc, hbar, Function.comp_apply, ← map_sub, ← map_smul]
  exact congrArg e (hcc.2 i)

open PaperLib.Dynamics

private lemma isSimilarConfig_of_comp_linearIsometryEquiv {N : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) {q q' : Fin N → V}
    (hsim : NBodyGeometry.IsSimilarConfig (e ∘ q) (e ∘ q')) :
    NBodyGeometry.IsSimilarConfig q q' := by
  rcases NBodyGeometry.isSimilarConfig_iff.mp hsim with ⟨s, L, v, hs, hq⟩
  exact NBodyGeometry.isSimilarConfig_iff.mpr ⟨s, (e.trans L).trans e.symm, e.symm v, hs,
    fun i ↦ by simpa [map_add, map_smul] using congrArg e.symm (hq i)⟩

/-- For every $k \ge 2$, at the equal-mass vector $m = (1, \dots, 1)$ of $2(k + 1)$ bodies in
$\mathbb{C}$, the open interval $(0, \pi / (k + 1))$ parameterizes an uncountable family of
strictly convex central configurations for $\sigma = 2k$ that are pairwise non-similar under
`IsWeightedSimilar`. -/
theorem exists_uncountable_pairwise_nonWeightedSimilar_centralConfig_equalMass {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ fam : Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ)) → Fin (2 * (k + 1)) → ℂ,
      (∀ φ, IsStrictlyConvexConfig (fam φ) ∧
        IsHomogeneousCentralConfig (2 * k) (fun _ : Fin (2 * (k + 1)) ↦ (1 : ℝ)) (fam φ)) ∧
      (∀ φ₁ φ₂, φ₁ ≠ φ₂ →
        ¬ IsWeightedSimilar (fun _ : Fin (2 * (k + 1)) ↦ (1 : ℝ)) (fam φ₁) (fam φ₂)) := by
  let N : ℕ := 2 * (k + 1)
  let eN : Fin N ≃ Fin ((k + 1) + (k + 1)) := finCongr (by dsimp only [N]; omega)
  let m : Fin N → ℝ := fun _ ↦ 1
  let fam : Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ)) → Fin N → ℂ :=
    fun φ i ↦ twoRegularPolygons k φ.1 (eN i)
  refine ⟨fam, fun φ ↦ ?_, fun φ₁ φ₂ hne hsim ↦ ?_⟩
  · have hcol := isCollisionFree_twoRegularPolygons_of_mem_Ioo k φ.2
    have hconv0 := isStrictlyConvexConfig_twoRegularPolygons (by omega : 1 ≤ k) hcol
    have hcc0 := isHomogeneousCentralConfigWith_twoRegularPolygons (by omega : 1 ≤ k) hcol
    have hrange : Set.range (fam φ) = Set.range (twoRegularPolygons k φ.1) := by
      change Set.range (twoRegularPolygons k φ.1 ∘ eN) = _
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    have hcolN : IsCollisionFree (fam φ) := by
      rw [isCollisionFree_iff] at hcol ⊢
      exact fun i j hij ↦ @hcol (eN i) (eN j) (eN.injective.ne hij)
    refine ⟨?_, ?_⟩
    · rw [isStrictlyConvexConfig_iff] at hconv0 ⊢
      exact ⟨hcolN, by rw [configDim_def, hrange, ← configDim_def]; exact hconv0.2.1,
        fun i ↦ by rw [hrange]; exact hconv0.2.2 (eN i)⟩
    · rw [isHomogeneousCentralConfig_iff]
      refine ⟨-((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ), ?_⟩
      rw [isHomogeneousCentralConfigWith_iff] at hcc0 ⊢
      refine ⟨hcolN, fun i ↦ ?_⟩
      have hacc : homogeneousAccel (2 * k) m (fam φ) i =
          homogeneousAccel (2 * k) (fun _ ↦ 1) (twoRegularPolygons k φ.1) (eN i) := by
        rw [homogeneousAccel_apply, homogeneousAccel_apply]
        exact Finset.sum_bij (fun j _ ↦ eN j)
          (fun j hj ↦ Finset.mem_erase.mpr ⟨eN.injective.ne (Finset.mem_erase.mp hj).1,
            Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ eN.injective h)
          (fun b hb ↦ ⟨eN.symm b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1
            (by rw [← h, eN.apply_symm_apply]), Finset.mem_univ _⟩, eN.apply_symm_apply b⟩)
          (fun _ _ ↦ rfl)
      have hbar : barycenter m (fam φ) = barycenter (fun _ ↦ 1) (twoRegularPolygons k φ.1) := by
        rw [barycenter_def, barycenter_def,
          show totalMass m = totalMass (fun _ : Fin ((k + 1) + (k + 1)) ↦ (1 : ℝ)) by
            simp [totalMass_def, m, N]; ring,
          Equiv.sum_comp eN (fun j ↦ (1 : ℝ) • twoRegularPolygons k φ.1 j)]
      rw [hacc, hbar]; exact hcc0.2 (eN i)
  · rcases isWeightedSimilar_iff.mp hsim with ⟨a₀, s, Q, π, hs, _, hrel⟩
    exact (planarPolygonalFamily_main hk).2 φ₁.1 φ₁.2 φ₂.1 φ₂.2 (Subtype.coe_ne_coe.mpr hne)
      (isWeightedSimilar_iff.mpr ⟨a₀, s, Q, (eN.symm.trans π).trans eN, hs, fun _ ↦ rfl,
        fun j ↦ by simpa [fam, eN] using hrel (eN.symm j)⟩)

/-- For every $k \ge 2$, at the equal-mass vector $m = (1, \dots, 1)$ of $2(k + 1)$ planar bodies
in $\mathbb{R}^2$, the open interval $(0, \pi / (k + 1))$ parameterizes a continuous family of
two-dimensional central configurations for $\sigma = 2k$ that are pairwise non-similar under
`Dynamics.NBodyGeometry.IsSimilarConfig`. -/
theorem exists_uncountable_pairwise_nonSimilar_planar_centralConfig_equalMass {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ fam : Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ)) →
        Fin (2 * (k + 1)) → EuclideanSpace ℝ (Fin 2),
      (∀ φ, configDim (fam φ) = 2 ∧
        IsHomogeneousCentralConfig (2 * k) (fun _ : Fin (2 * (k + 1)) ↦ (1 : ℝ)) (fam φ)) ∧
      (∀ φ₁ φ₂, φ₁ ≠ φ₂ → ¬ NBodyGeometry.IsSimilarConfig (fam φ₁) (fam φ₂)) := by
  let eC : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  obtain ⟨famC, hpropC, hnonSimC⟩ :=
    exists_uncountable_pairwise_nonWeightedSimilar_centralConfig_equalMass hk
  refine ⟨fun φ ↦ eC ∘ famC φ, fun φ ↦ ?_, fun φ₁ φ₂ hne hsim ↦ ?_⟩
  · obtain ⟨hconv, hcc⟩ := hpropC φ
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [show (eC ∘ famC φ) = (eC.toLinearIsometry ∘ famC φ) from rfl,
        configDim_comp_linearIsometry]
      exact (isStrictlyConvexConfig_iff.mp hconv).2.1
    · rw [isHomogeneousCentralConfig_iff] at hcc ⊢
      obtain ⟨lam, hccW⟩ := hcc
      exact ⟨lam, isHomogeneousCentralConfigWith_comp_linearIsometryEquiv eC hccW⟩
  · rcases NBodyGeometry.isSimilarConfig_iff.mp
        (isSimilarConfig_of_comp_linearIsometryEquiv eC hsim) with
      ⟨s, Q, a, hs, hrel⟩
    exact hnonSimC φ₁ φ₂ hne (isWeightedSimilar_iff.mpr
      ⟨a, s, Q, Equiv.refl _, hs, fun _ ↦ rfl, fun i ↦ by rw [add_comm]; exact hrel i⟩)

end TwoRegularPolygons

end Papers.arxiv_2610_04136
