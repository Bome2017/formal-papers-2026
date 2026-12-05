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

import Papers.arxiv_2610_04136.ConcreteDesignFamilies
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Symmetric Moment Criteria for Spherical 3- and 5-Designs

Unit-sphere monomial moment integrals in $\mathbb{R}^3$ (via Dirichlet pushforward of squared
coordinates and coordinate reflections) and symmetric-moment criteria proving that a nonempty
reflection-invariant configuration on $S_1(\mathbb{R}^3)$ is an equal-weight spherical $3$-design
or $5$-design for `arXiv:2610.04136v1` (*Continuous Families of Central Configurations for
Even-Power Homogeneous Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.isWeightedSphericalDesign_three_of_symmetric_moments`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_five_of_symmetric_moments`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{tab:platonic-design-strengths}` (supporting symmetric-moment design-strength criteria).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

private lemma integral_euclideanSphere_three_fourth (α β : Fin 3) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((u : EuclideanSpace ℝ (Fin 3)) α) ^ 2 * ((u : EuclideanSpace ℝ (Fin 3)) β) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      if α = β then (1 : ℝ) / 5 else (1 : ℝ) / 15 := by
  let a : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have ha : ∀ i, 0 < a i := fun _ ↦ by norm_num [a]
  have hsum_a : ∑ i : Fin 3, a i = 3 / 2 := by simp [a]; norm_num
  let sqMap : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ WithLp.toLp 2 (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)) i) ^ 2)
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map sqMap = dirichletMeasure a :=
    TauCeti.Probability.map_sq_uniformSphereMeasure
  have hcont_sq : Continuous sqMap :=
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).pow 2)
  have hint_prod : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x α * x β) (dirichletMeasure a) :=
    (TauCeti.Probability.memLp_eval_dirichletMeasure α 2).integrable_mul
      (TauCeti.Probability.memLp_eval_dirichletMeasure β 2)
  have him := integral_map hcont_sq.measurable.aemeasurable
    (by rw [hmap]; exact hint_prod.aestronglyMeasurable)
  rw [hmap, TauCeti.Probability.integral_mul_eval_dirichletMeasure ha α β] at him
  have him' :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((u : EuclideanSpace ℝ (Fin 3)) α) ^ 2 * ((u : EuclideanSpace ℝ (Fin 3)) β) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
        ProbabilityTheory.covariance (fun x : EuclideanSpace ℝ (Fin 3) ↦ x α)
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ x β) (dirichletMeasure a) +
          (a α / ∑ l, a l) * (a β / ∑ l, a l) := him.symm
  rw [him']
  by_cases hαβ : α = β
  · subst hαβ; simp only [ite_true]
    rw [ProbabilityTheory.covariance_self
        (TauCeti.Probability.memLp_eval_dirichletMeasure α 2).aemeasurable,
      TauCeti.Probability.variance_eval_dirichletMeasure ha α, hsum_a]; dsimp only [a]; norm_num
  · simp only [hαβ, ite_false]
    rw [TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hαβ, hsum_a]
    dsimp only [a]; norm_num

private lemma integral_euclideanSphere_three_odd (s : Fin 3 →₀ ℕ) {α₀ : Fin 3} (hodd : Odd (s α₀)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∏ α : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) α) ^ s α
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single α₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let r : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := (ℝ ∙ e₀)ᗮ.reflection
  have hr_apply (v : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
      r v α = if α = α₀ then -v α else v α := by
    change ((ℝ ∙ e₀)ᗮ.reflection v) α = _
    rw [TauCeti.reflection_orthogonal_singleton_apply he₀ v]
    simp only [e₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul, PiLp.single_apply]
    split_ifs with h <;> simp [h]; ring
  have hprod_neg (v : EuclideanSpace ℝ (Fin 3)) :
      ∏ α : Fin 3, (r v α) ^ s α = -(∏ α : Fin 3, (v α) ^ s α) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun α ↦ (r v α) ^ s α) (Finset.mem_univ α₀),
      ← Finset.mul_prod_erase Finset.univ (fun α ↦ (v α) ^ s α) (Finset.mem_univ α₀),
      hr_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hodd.neg_pow,
      Finset.prod_congr rfl fun α hα ↦ by
        rw [hr_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hα))]]
    ring
  let φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.map r fun y hy ↦ by simpa using hy
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map φ =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := r.map_uniformSphereMeasure
  have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ∏ α : Fin 3, ((y : EuclideanSpace ℝ (Fin 3)) α) ^ s α :=
    continuous_finsetProd _ fun α _ ↦
      ((EuclideanSpace.proj α).continuous.comp continuous_subtype_val).pow (s α)
  have him :
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∏ α : Fin 3, (r (u : EuclideanSpace ℝ (Fin 3)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∏ α : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
    conv_rhs => rw [← hmap]
    rw [integral_map (r.continuous.measurable.subtype_map _).aemeasurable
      (by rw [hmap]; exact hcont.aestronglyMeasurable)]; rfl
  have hneg_eq :
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∏ α : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      -(∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∏ α : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    calc _ = _ := him.symm
      _ = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            -(∏ α : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) α) ^ s α)
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by simp_rw [hprod_neg]
      _ = _ := integral_neg _
  linarith

private lemma sum_prod_eq_zero_of_flip_odd {N : ℕ} {q : Fin N → EuclideanSpace ℝ (Fin 3)}
    (s : Fin 3 →₀ ℕ) {α₀ : Fin 3} (hodd : Odd (s α₀))
    (hflip : ∃ τ : Equiv.Perm (Fin N),
      ∀ (i : Fin N) (β : Fin 3), q (τ i) β = if β = α₀ then -q i β else q i β) :
    ∑ i : Fin N, ∏ β : Fin 3, (q i β) ^ s β = 0 := by
  obtain ⟨τ, hτ⟩ := hflip
  have hreindex :
      ∑ i : Fin N, ∏ β : Fin 3, (q i β) ^ s β =
        ∑ i : Fin N, ∏ β : Fin 3, (q (τ i) β) ^ s β :=
    (Equiv.sum_comp τ (fun i ↦ ∏ β : Fin 3, (q i β) ^ s β)).symm
  have hneg (i : Fin N) :
      ∏ β : Fin 3, (q (τ i) β) ^ s β = -(∏ β : Fin 3, (q i β) ^ s β) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α₀),
      hτ i α₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hodd.neg_pow,
      Finset.prod_congr rfl fun β hβ ↦ by
        rw [hτ i β, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hβ))]]
    ring
  simp_rw [hneg, Finset.sum_neg_distrib] at hreindex
  linarith

private lemma integral_euclideanSphere_three_sq (α : Fin 3) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((u : EuclideanSpace ℝ (Fin 3)) α) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 3 := by
  have h_eq (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ((u : EuclideanSpace ℝ (Fin 3)) α) ^ 2 =
        ⟪EuclideanSpace.single α (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫ *
          ⟪EuclideanSpace.single α (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫ := by
    simp [EuclideanSpace.inner_single_left, sq]
  simp_rw [h_eq, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    EuclideanSpace.inner_single_left]
  simp

/-- Symmetric-moment criterion for equal-weight spherical $3$-designs on $S_1(\mathbb{R}^3)$:
a nonempty configuration $q : \mathrm{Fin}\,N \to S_1(\mathbb{R}^3)$ invariant under all three
coordinate reflections whose second coordinate moments equal $1/3$ is an equal-weight spherical
$3$-design. -/
theorem isWeightedSphericalDesign_three_of_symmetric_moments {N : ℕ} (hN : 0 < N)
    {q : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : ∀ i, ‖q i‖ = 1)
    (hflip : ∀ α : Fin 3, ∃ τ : Equiv.Perm (Fin N),
      ∀ (i : Fin N) (β : Fin 3), q (τ i) β = if β = α then -q i β else q i β)
    (hmom2 : ∀ α : Fin 3, (N : ℝ)⁻¹ * ∑ i : Fin N, (q i α) ^ 2 = 1 / 3) :
    IsWeightedSphericalDesign 1 3 (fun _ : Fin N ↦ (1 : ℝ)) q := by
  let b3 : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  refine isWeightedSphericalDesign_of_orthonormalBasis_monomials (by omega : 1 ≤ 3) b3 zero_lt_one
    (fun _ ↦ zero_lt_one) hq fun s hs ↦ ?_
  have hM : totalMass (fun _ : Fin N ↦ (1 : ℝ)) = N := by simp [totalMass_def]
  have hrepr (v : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) : b3.repr v α = v α := rfl
  simp_rw [hM, one_mul, one_smul, hrepr]
  have hdeg : s 0 + s 1 + s 2 ≤ 3 := by
    have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 + s 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    omega
  by_cases hodd : Odd (s 0) ∨ Odd (s 1) ∨ Odd (s 2)
  · obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin 3, Odd (s α₀) := by
      rcases hodd with h0 | h1 | h2
      exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
    rw [integral_euclideanSphere_three_odd s hα₀,
      sum_prod_eq_zero_of_flip_odd s hα₀ (hflip α₀), mul_zero]
  · push Not at hodd
    obtain ⟨a, ha⟩ := hodd.1
    obtain ⟨b, hb⟩ := hodd.2.1
    obtain ⟨c, hc⟩ := hodd.2.2
    have ha_le : a ≤ 1 := by omega
    have hb_le : b ≤ 1 := by omega
    have hc_le : c ≤ 1 := by omega
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
        ∏ α : Fin 3, (v α) ^ s α = (v 0) ^ s 0 * (v 1) ^ s 1 * (v 2) ^ s 2 := by
      rw [Fin.prod_univ_three]
    simp_rw [hprod_fin3, ha, hb, hc, ← two_mul]
    have h20 : 2 * (0 : ℕ) = 0 := rfl
    have h21 : 2 * (1 : ℕ) = 2 := rfl
    interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
    · simp [integral_const, probReal_univ, inv_mul_cancel₀ hN_ne]
    · have hm := hmom2 2; have hi := integral_euclideanSphere_three_sq 2
      simp_rw [h20, h21, pow_zero, one_mul] at ⊢; linarith
    · have hm := hmom2 1; have hi := integral_euclideanSphere_three_sq 1
      simp_rw [h20, h21, pow_zero, one_mul, mul_one] at ⊢; linarith
    · have hm := hmom2 0; have hi := integral_euclideanSphere_three_sq 0
      simp_rw [h20, h21, pow_zero, mul_one] at ⊢; linarith

/-- Symmetric-moment criterion for equal-weight spherical $5$-designs on $S_1(\mathbb{R}^3)$:
a nonempty configuration $q : \mathrm{Fin}\,N \to S_1(\mathbb{R}^3)$ invariant under all three
coordinate reflections whose coordinate moments of degree $2$ equal $1/3$, pure degree-$4$
moments equal $1/5$, and mixed $(2,2)$ moments equal $1/15$ is an equal-weight spherical
$5$-design. -/
theorem isWeightedSphericalDesign_five_of_symmetric_moments {N : ℕ} (hN : 0 < N)
    {q : Fin N → EuclideanSpace ℝ (Fin 3)} (hq : ∀ i, ‖q i‖ = 1)
    (hflip : ∀ α : Fin 3, ∃ τ : Equiv.Perm (Fin N),
      ∀ (i : Fin N) (β : Fin 3), q (τ i) β = if β = α then -q i β else q i β)
    (hmom2 : ∀ α : Fin 3, (N : ℝ)⁻¹ * ∑ i : Fin N, (q i α) ^ 2 = 1 / 3)
    (hmom4 : ∀ α : Fin 3, (N : ℝ)⁻¹ * ∑ i : Fin N, (q i α) ^ 4 = 1 / 5)
    (hmom22 : ∀ α β : Fin 3, α ≠ β →
      (N : ℝ)⁻¹ * ∑ i : Fin N, (q i α) ^ 2 * (q i β) ^ 2 = 1 / 15) :
    IsWeightedSphericalDesign 1 5 (fun _ : Fin N ↦ (1 : ℝ)) q := by
  let b3 : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  refine isWeightedSphericalDesign_of_orthonormalBasis_monomials (by omega : 1 ≤ 3) b3 zero_lt_one
    (fun _ ↦ zero_lt_one) hq fun s hs ↦ ?_
  have hM : totalMass (fun _ : Fin N ↦ (1 : ℝ)) = N := by simp [totalMass_def]
  have hrepr (v : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) : b3.repr v α = v α := rfl
  simp_rw [hM, one_mul, one_smul, hrepr]
  have hdeg : s 0 + s 1 + s 2 ≤ 5 := by
    have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 + s 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    omega
  by_cases hodd : Odd (s 0) ∨ Odd (s 1) ∨ Odd (s 2)
  · obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin 3, Odd (s α₀) := by
      rcases hodd with h0 | h1 | h2
      exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
    rw [integral_euclideanSphere_three_odd s hα₀,
      sum_prod_eq_zero_of_flip_odd s hα₀ (hflip α₀), mul_zero]
  · push Not at hodd
    obtain ⟨a, ha⟩ := hodd.1
    obtain ⟨b, hb⟩ := hodd.2.1
    obtain ⟨c, hc⟩ := hodd.2.2
    have ha_le : a ≤ 2 := by omega
    have hb_le : b ≤ 2 := by omega
    have hc_le : c ≤ 2 := by omega
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
        ∏ α : Fin 3, (v α) ^ s α = (v 0) ^ s 0 * (v 1) ^ s 1 * (v 2) ^ s 2 := by
      rw [Fin.prod_univ_three]
    simp_rw [hprod_fin3, ha, hb, hc, ← two_mul]
    have h42 (x : ℝ) : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have h20 : 2 * (0 : ℕ) = 0 := rfl
    have h21 : 2 * (1 : ℕ) = 2 := rfl
    have h22 : 2 * (2 : ℕ) = 4 := rfl
    interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
    · simp [integral_const, probReal_univ, inv_mul_cancel₀ hN_ne]
    · have hm := hmom2 2; have hi := integral_euclideanSphere_three_sq 2
      simp_rw [h20, h21, pow_zero, one_mul] at ⊢; linarith
    · have hm := hmom4 2; have hi := integral_euclideanSphere_three_fourth 2 2
      simp only [ite_true] at hi; simp_rw [← h42] at hi
      simp_rw [h20, h22, pow_zero, one_mul] at ⊢; linarith
    · have hm := hmom2 1; have hi := integral_euclideanSphere_three_sq 1
      simp_rw [h20, h21, pow_zero, one_mul, mul_one] at ⊢; linarith
    · have hm := hmom22 1 2 (by decide); have hi := integral_euclideanSphere_three_fourth 1 2
      simp only [show (1 : Fin 3) ≠ 2 by decide, ite_false] at hi
      simp_rw [h20, h21, pow_zero, one_mul] at ⊢; linarith
    · have hm := hmom4 1; have hi := integral_euclideanSphere_three_fourth 1 1
      simp only [ite_true] at hi; simp_rw [← h42] at hi
      simp_rw [h20, h22, pow_zero, one_mul, mul_one] at ⊢; linarith
    · have hm := hmom2 0; have hi := integral_euclideanSphere_three_sq 0
      simp_rw [h20, h21, pow_zero, mul_one] at ⊢; linarith
    · have hm := hmom22 0 2 (by decide); have hi := integral_euclideanSphere_three_fourth 0 2
      simp only [show (0 : Fin 3) ≠ 2 by decide, ite_false] at hi
      simp_rw [h20, h21, pow_zero, mul_one] at ⊢; linarith
    · have hm := hmom22 0 1 (by decide); have hi := integral_euclideanSphere_three_fourth 0 1
      simp only [show (0 : Fin 3) ≠ 1 by decide, ite_false] at hi
      simp_rw [h20, h21, pow_zero, mul_one] at ⊢; linarith
    · have hm := hmom4 0; have hi := integral_euclideanSphere_three_fourth 0 0
      simp only [ite_true] at hi; simp_rw [← h42] at hi
      simp_rw [h20, h22, pow_zero, mul_one] at ⊢; linarith

end Papers.arxiv_2610_04136
