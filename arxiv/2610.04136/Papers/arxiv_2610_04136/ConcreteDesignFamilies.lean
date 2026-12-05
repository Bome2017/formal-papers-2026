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

public import Papers.arxiv_2610_04136.RotatedDesignModuli

import Papers.arxiv_2610_04136.EvenPowerDesign
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Concrete Weighted Spherical Design Families and Dense Central Configurations

Formalization of the monomial spherical design reduction, sphere monomial moment identities,
cross-polytope $3$-design construction, arbitrarily dense central configuration families
(Corollary 1.9 and Subsection 4.3), and regular $d$-simplex construction of `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.isWeightedSphericalDesign_of_orthonormalBasis_monomials`.
* `Papers.arxiv_2610_04136.crossPolytopeVertices`,
  `Papers.arxiv_2610_04136.norm_crossPolytopeVertices`,
  `Papers.arxiv_2610_04136.isCollisionFree_crossPolytopeVertices`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_crossPolytope`.
* `Papers.arxiv_2610_04136.exists_so_apply_eq_of_norm_eq`,
  `Papers.arxiv_2610_04136.exists_dense_centralConfig_of_isWeightedSphericalDesign`,
  `Papers.arxiv_2610_04136.exists_regularSimplex_on_sphere`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:cross-polytope-definition-section4}`, Subsection 4.3.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

/-! ### 1. Monomial reduction and concrete design families (Subsection 4.3) -/

section ConcreteDesignFamilies

section MonomialDesignReduction

private lemma totalDegree_linear_subst_le {r d : ℕ} (c : Fin r → Fin d → ℝ)
    (P : MvPolynomial (Fin r) ℝ) :
    (MvPolynomial.aeval (fun j : Fin r ↦ ∑ α : Fin d, c j α • MvPolynomial.X α) P :
      MvPolynomial (Fin d) ℝ).totalDegree ≤ P.totalDegree := by
  classical
  let f : Fin r → MvPolynomial (Fin d) ℝ := fun j ↦ ∑ α : Fin d, c j α • MvPolynomial.X α
  have hlin (j : Fin r) : (f j).totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun α _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X α).le
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j ∈ s.support, (f j ^ s j).totalDegree
      ≤ ∑ j ∈ s.support, s j * (f j).totalDegree :=
        Finset.sum_le_sum fun j _ ↦ MvPolynomial.totalDegree_pow (f j) (s j)
    _ ≤ ∑ j ∈ s.support, s j * 1 :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (s j) (hlin j)
    _ = s.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- Monomial criterion for weighted spherical $k$-designs: given an orthonormal basis `b` of `V`
indexed by `Fin d` (`1 ≤ d`), a positive-weight configuration on `S_R(V)` is a weighted spherical
$k$-design if its weighted averages match the sphere average on all monomials
`∏ α, (b.repr x α) ^ s α` of total degree `∑ α, s α ≤ k`. -/
theorem isWeightedSphericalDesign_of_orthonormalBasis_monomials
    {N d k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : 1 ≤ d) (b : OrthonormalBasis (Fin d) ℝ V) {R : ℝ} (hR : 0 < R)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {q : Fin N → V} (hq : ∀ i, ‖q i‖ = R)
    (hmonom : ∀ s : Fin d →₀ ℕ, s.sum (fun _ e ↦ e) ≤ k →
      (totalMass m)⁻¹ * ∑ i : Fin N, m i * ∏ α : Fin d, (b.repr (q i) α) ^ s α =
        ∫ u : sphere (0 : V) 1,
          ∏ α : Fin d, (b.repr (R • (u : V)) α) ^ s α ∂uniformSphereMeasure V) :
    IsWeightedSphericalDesign R k m q := by
  classical
  have hb0_ne : b ⟨0, hd⟩ ≠ 0 := b.orthonormal.ne_zero ⟨0, hd⟩
  have : Nontrivial V := ⟨⟨b ⟨0, hd⟩, 0, hb0_ne⟩⟩
  have hM : 0 < totalMass m := by
    by_cases hN : N = 0
    · subst hN
      have h0 := hmonom 0 (by simp)
      simp only [totalMass_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        integral_const, probReal_univ, one_smul] at h0
      norm_num at h0
    · rw [totalMass_def]
      exact Finset.sum_pos (fun i _ ↦ hm i) ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
  rw [isWeightedSphericalDesign_iff]
  refine ⟨hR, hM, hm, hq, fun r L P hP ↦ ?_⟩
  let c : Fin r → Fin d → ℝ := fun j α ↦ L j (b α)
  let Q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.aeval (fun j : Fin r ↦ ∑ α : Fin d, c j α • MvPolynomial.X α) P
  have hQ_deg : Q.totalDegree ≤ k := (totalDegree_linear_subst_le c P).trans hP
  have hlin_eval (x : V) (j : Fin r) :
      L j x = MvPolynomial.eval (fun α ↦ b.repr x α) (∑ α : Fin d, c j α • MvPolynomial.X α) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [c, mul_comm]
  have heval_Q (x : V) :
      MvPolynomial.eval (fun j ↦ L j x) P = MvPolynomial.eval (fun α ↦ b.repr x α) Q := by
    have hcomp :
        (MvPolynomial.aeval (fun j : Fin r ↦ L j x)).comp
          (AlgHom.id ℝ (MvPolynomial (Fin r) ℝ)) =
        (MvPolynomial.aeval (fun α : Fin d ↦ b.repr x α)).comp
          (MvPolynomial.aeval (fun j : Fin r ↦ ∑ α : Fin d, c j α • MvPolynomial.X α)) :=
      MvPolynomial.algHom_ext fun j ↦ by
        simp only [AlgHom.coe_comp, AlgHom.id_apply, Function.comp_apply, MvPolynomial.aeval_X,
          MvPolynomial.aeval_eq_eval, MvPolynomial.eval_X]
        exact hlin_eval x j
    have h1 := AlgHom.congr_fun hcomp P
    simpa [Q, MvPolynomial.aeval_eq_eval] using h1
  simp_rw [heval_Q]
  have hQ_sum : ∀ z : Fin d → ℝ,
      MvPolynomial.eval z Q = ∑ s ∈ Q.support, Q.coeff s * ∏ α : Fin d, z α ^ s α := fun z ↦ by
    rw [MvPolynomial.eval_eq']
  simp_rw [hQ_sum]
  have hcont_monom (s : Fin d →₀ ℕ) :
      Continuous fun u : sphere (0 : V) 1 ↦ ∏ α : Fin d, (b.repr (R • (u : V)) α) ^ s α := by
    refine continuous_finsetProd _ fun α _ ↦ ?_
    have hcoord : Continuous fun u : sphere (0 : V) 1 ↦ b.repr (R • (u : V)) α :=
      (EuclideanSpace.proj α).continuous.comp
        (b.repr.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val))
    exact hcoord.pow (s α)
  have hint_monom (s : Fin d →₀ ℕ) :
      Integrable (fun u : sphere (0 : V) 1 ↦
        Q.coeff s * ∏ α : Fin d, (b.repr (R • (u : V)) α) ^ s α) (uniformSphereMeasure V) :=
    (continuous_const.mul (hcont_monom s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Q.support fun s _ ↦ hint_monom s]
  have hLHS_rearr :
      (totalMass m)⁻¹ * ∑ i : Fin N, m i *
          ∑ s ∈ Q.support, Q.coeff s * ∏ α : Fin d, (b.repr (q i) α) ^ s α =
        ∑ s ∈ Q.support, Q.coeff s *
          ((totalMass m)⁻¹ * ∑ i : Fin N, m i * ∏ α : Fin d, (b.repr (q i) α) ^ s α) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLHS_rearr]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hmonom s ((MvPolynomial.le_totalDegree hs).trans hQ_deg), ← integral_const_mul]

end MonomialDesignReduction

section SphereMonomialMoments

private lemma integral_sphere_monomial_eq_euclidean {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (b : OrthonormalBasis (Fin d) ℝ V)
    (R : ℝ) (s : Fin d →₀ ℕ) :
    ∫ u : sphere (0 : V) 1, ∏ α : Fin d, (b.repr (R • (u : V)) α) ^ s α
        ∂uniformSphereMeasure V =
      R ^ (s.sum fun _ e ↦ e) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hrew (u : sphere (0 : V) 1) :
      ∏ α : Fin d, (b.repr (R • (u : V)) α) ^ s α =
        R ^ (s.sum fun _ e ↦ e) * ∏ α : Fin d, (b.repr (u : V) α) ^ s α := by
    have hsum_eq : (∑ α : Fin d, s α) = s.sum fun _ e ↦ e :=
      (Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl).symm
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hsum_eq]
  simp_rw [hrew, integral_const_mul]
  congr 1
  let φ : sphere (0 : V) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map b.repr fun y hy ↦ by simpa using hy
  have hφ_meas : Measurable φ := b.repr.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure V).map φ = uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    b.repr.map_uniformSphereMeasure
  have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∏ α : Fin d, ((y : EuclideanSpace ℝ (Fin d)) α) ^ s α :=
    continuous_finsetProd _ fun α _ ↦
      ((EuclideanSpace.proj α).continuous.comp continuous_subtype_val).pow (s α)
  have haes :
      AEStronglyMeasurable
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∏ α : Fin d, ((y : EuclideanSpace ℝ (Fin d)) α) ^ s α)
        ((uniformSphereMeasure V).map φ) := by
    rw [hmap]
    exact hcont.aestronglyMeasurable
  rw [← hmap, integral_map hφ_meas.aemeasurable haes]
  rfl

private lemma integral_euclideanSphere_monomial_eq_zero_of_odd {d : ℕ}
    (s : Fin d →₀ ℕ) {α₀ : Fin d} (hodd : Odd (s α₀)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single α₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let r : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ e₀)ᗮ.reflection
  have hr_apply (v : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
      r v α = if α = α₀ then -v α else v α := by
    change ((ℝ ∙ e₀)ᗮ.reflection v) α = _
    rw [TauCeti.reflection_orthogonal_singleton_apply he₀ v]
    simp only [e₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul, PiLp.single_apply]
    split_ifs with h
    · simp [h]; ring
    · simp
  have hprod_neg (v : EuclideanSpace ℝ (Fin d)) :
      ∏ α : Fin d, (r v α) ^ s α = -(∏ α : Fin d, (v α) ^ s α) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun α ↦ (r v α) ^ s α) (Finset.mem_univ α₀),
      ← Finset.mul_prod_erase Finset.univ (fun α ↦ (v α) ^ s α) (Finset.mem_univ α₀),
      hr_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hodd.neg_pow,
      Finset.prod_congr rfl fun α hα ↦ by
        rw [hr_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hα))]]
    ring
  let φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map r fun y hy ↦ by simpa using hy
  have hφ_meas : Measurable φ := r.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map φ =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := r.map_uniformSphereMeasure
  have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∏ α : Fin d, ((y : EuclideanSpace ℝ (Fin d)) α) ^ s α :=
    continuous_finsetProd _ fun α _ ↦
      ((EuclideanSpace.proj α).continuous.comp continuous_subtype_val).pow (s α)
  have haes :
      AEStronglyMeasurable
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∏ α : Fin d, ((y : EuclideanSpace ℝ (Fin d)) α) ^ s α)
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map φ) := by
    rw [hmap]
    exact hcont.aestronglyMeasurable
  have him :
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∏ α : Fin d, (r (u : EuclideanSpace ℝ (Fin d)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    conv_rhs => rw [← hmap]
    rw [integral_map hφ_meas.aemeasurable haes]
    rfl
  have hneg_eq :
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      -(∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    calc
      _ = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∏ α : Fin d, (r (u : EuclideanSpace ℝ (Fin d)) α) ^ s α
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := him.symm
      _ = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          -(∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
          simp_rw [hprod_neg]
      _ = _ := integral_neg _
  linarith

private lemma integral_euclideanSphere_monomial_deg2 {d : ℕ} (hd : 1 ≤ d)
    (s : Fin d →₀ ℕ) (hs : s.sum (fun _ e ↦ e) ≤ 2) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∏ α : Fin d, ((u : EuclideanSpace ℝ (Fin d)) α) ^ s α
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      if s = 0 then 1
      else if ∃ α : Fin d, s = Finsupp.single α 2 then (1 : ℝ) / (d : ℝ)
      else 0 := by
  classical
  split_ifs with hs0 hex
  · subst hs0
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    simp [integral_const, probReal_univ]
  · obtain ⟨α, rfl⟩ := hex
    have hprod (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        (∏ β : Fin d, ((u : EuclideanSpace ℝ (Fin d)) β) ^ (Finsupp.single α 2 β)) =
          ⟪EuclideanSpace.single α (1 : ℝ), (u : EuclideanSpace ℝ (Fin d))⟫ *
            ⟪EuclideanSpace.single α (1 : ℝ), (u : EuclideanSpace ℝ (Fin d))⟫ := by
      rw [Finset.prod_eq_single α (fun β _ hβ ↦ by simp [hβ])
        (fun h ↦ absurd (Finset.mem_univ α) h)]
      simp [EuclideanSpace.inner_single_left, sq]
    simp_rw [hprod]
    rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      EuclideanSpace.inner_single_left]
    simp
  · obtain ⟨α₀, hodd⟩ : ∃ α₀ : Fin d, Odd (s α₀) := by
      by_contra hall; push Not at hall
      have heven : ∀ α, Even (s α) := hall
      obtain ⟨α₀, hα₀⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hsα₀_ne : s α₀ ≠ 0 := Finsupp.mem_support_iff.mp hα₀
      obtain ⟨k, hk⟩ := heven α₀
      have hle : s α₀ ≤ 2 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hα₀).trans hs
      have hk1 : k = 1 := by omega
      have hsα₀ : s α₀ = 2 := by omega
      apply hex; refine ⟨α₀, Finsupp.ext fun β ↦ ?_⟩
      by_cases hβα : β = α₀
      · subst hβα; simp [hsα₀]
      · simp only [Finsupp.single_eq_of_ne hβα]
        by_contra hβ0
        have hβsupp : β ∈ s.support := (Finsupp.mem_support_iff (f := s)).mpr hβ0
        have hsum2 : s α₀ + s β ≤ s.sum (fun _ e ↦ e) :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hα₀ hβsupp (Ne.symm hβα)
        omega
    exact integral_euclideanSphere_monomial_eq_zero_of_odd s hodd

end SphereMonomialMoments

section CrossPolytopeDesign

/-- Cross-polytope $C_d = \{\pm R e_1, \dots, \pm R e_d\} \subset S_R(V)$ of $2d$ vertices. -/
def crossPolytopeVertices {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin d) ℝ V) (R : ℝ) : Fin (d + d) → V :=
  Fin.append (fun α : Fin d ↦ R • b α) (fun α : Fin d ↦ -(R • b α))

theorem crossPolytopeVertices_def {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin d) ℝ V) (R : ℝ) :
    crossPolytopeVertices b R =
      Fin.append (fun α : Fin d ↦ R • b α) (fun α : Fin d ↦ -(R • b α)) := by
  dsimp only [crossPolytopeVertices]

@[simp]
theorem crossPolytopeVertices_castAdd {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin d) ℝ V) (R : ℝ) (α : Fin d) :
    crossPolytopeVertices b R (Fin.castAdd d α) = R • b α := by
  rw [crossPolytopeVertices_def, Fin.append_left]

@[simp]
theorem crossPolytopeVertices_addNat {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin d) ℝ V) (R : ℝ) (α : Fin d) :
    crossPolytopeVertices b R (Fin.addNat α d) = -(R • b α) := by
  have heq : Fin.addNat α d = Fin.natAdd d α := Fin.ext (Nat.add_comm α.1 d)
  rw [crossPolytopeVertices_def, heq, Fin.append_right]

theorem crossPolytopeVertices_natAdd {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin d) ℝ V) (R : ℝ) (α : Fin d) :
    crossPolytopeVertices b R (Fin.natAdd d α) = -(R • b α) := by
  rw [crossPolytopeVertices_def, Fin.append_right]

theorem norm_crossPolytopeVertices {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin d) ℝ V) {R : ℝ} (hR : 0 < R)
    (i : Fin (d + d)) : ‖crossPolytopeVertices b R i‖ = R := by
  refine Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
  · simp [crossPolytopeVertices_castAdd, norm_smul, Real.norm_of_nonneg hR.le]
  · simp [crossPolytopeVertices_addNat, norm_smul, Real.norm_of_nonneg hR.le]

theorem isCollisionFree_crossPolytopeVertices {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin d) ℝ V) {R : ℝ} (hR : 0 < R) :
    IsCollisionFree (crossPolytopeVertices b R) := by
  rw [isCollisionFree_iff]
  intro i j hij heq
  revert hij heq
  refine Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
  · refine Fin.addCases (fun β hij heq ↦ ?_) (fun β _ heq ↦ ?_) j
    · rw [crossPolytopeVertices_castAdd, crossPolytopeVertices_castAdd] at heq
      exact hij (congrArg _ (b.toBasis.injective (smul_right_injective V hR.ne' heq)))
    · rw [crossPolytopeVertices_castAdd, crossPolytopeVertices_natAdd] at heq
      have h0 := congrArg (fun v : V ↦ ⟪b α, v⟫) heq
      rw [inner_smul_right, inner_neg_right, inner_smul_right, b.inner_eq_one,
        b.inner_eq_ite] at h0
      split_ifs at h0 <;> linarith
  · refine Fin.addCases (fun β _ heq ↦ ?_) (fun β hij heq ↦ ?_) j
    · rw [crossPolytopeVertices_natAdd, crossPolytopeVertices_castAdd] at heq
      have h0 := congrArg (fun v : V ↦ ⟪b α, v⟫) heq
      rw [inner_neg_right, inner_smul_right, inner_smul_right, b.inner_eq_one,
        b.inner_eq_ite] at h0
      split_ifs at h0 <;> linarith
    · rw [crossPolytopeVertices_natAdd, crossPolytopeVertices_natAdd] at heq
      exact hij (congrArg _ (b.toBasis.injective
        (smul_right_injective V hR.ne' (neg_injective heq))))

/-- Every equal-weight cross-polytope $C_d \subset S_R(V)$ ($d \ge 1$) is a weighted spherical
$3$-design. -/
theorem isWeightedSphericalDesign_crossPolytope {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : 1 ≤ d) (b : OrthonormalBasis (Fin d) ℝ V) {R : ℝ} (hR : 0 < R) :
    IsWeightedSphericalDesign R 3 (fun _ : Fin (d + d) ↦ (1 : ℝ)) (crossPolytopeVertices b R) := by
  classical
  refine isWeightedSphericalDesign_of_orthonormalBasis_monomials hd b hR
    (fun _ ↦ zero_lt_one) (norm_crossPolytopeVertices b hR) fun s hs ↦ ?_
  rw [integral_sphere_monomial_eq_euclidean b R s]
  have hM : totalMass (fun _ : Fin (d + d) ↦ (1 : ℝ)) = 2 * (d : ℝ) := by
    simp [totalMass_def]; ring
  have hsum_eq : (∑ α : Fin d, s α) = s.sum fun _ e ↦ e :=
    (Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl).symm
  rw [hM, Fin.sum_univ_add]
  have hterm_pos (α : Fin d) :
      ∏ β : Fin d, (b.repr (crossPolytopeVertices b R (Fin.castAdd d α)) β) ^ s β =
        R ^ (s.sum fun _ e ↦ e) * ∏ β : Fin d, ((if β = α then (1 : ℝ) else 0) ^ s β) := by
    simp only [crossPolytopeVertices_castAdd, map_smul, PiLp.smul_apply, smul_eq_mul,
      b.repr_self, PiLp.single_apply, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hsum_eq]
  have hterm_neg (α : Fin d) :
      ∏ β : Fin d, (b.repr (crossPolytopeVertices b R (Fin.natAdd d α)) β) ^ s β =
        R ^ (s.sum fun _ e ↦ e) * ∏ β : Fin d, ((if β = α then (-1 : ℝ) else 0) ^ s β) := by
    have hcoord (β : Fin d) :
        -(R * (if β = α then (1 : ℝ) else 0)) = R * (if β = α then (-1 : ℝ) else 0) := by
      split_ifs <;> ring
    simp only [crossPolytopeVertices_natAdd, map_neg, map_smul, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, b.repr_self, PiLp.single_apply, hcoord, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_eq]
  have hsum_pos :
      (∑ α : Fin d, (1 : ℝ) * ∏ β : Fin d,
          (b.repr (crossPolytopeVertices b R (Fin.castAdd d α)) β) ^ s β) =
        R ^ (s.sum fun _ e ↦ e) *
          ∑ α : Fin d, ∏ β : Fin d, ((if β = α then (1 : ℝ) else 0) ^ s β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [one_mul, hterm_pos]
  have hsum_neg :
      (∑ α : Fin d, (1 : ℝ) * ∏ β : Fin d,
          (b.repr (crossPolytopeVertices b R (Fin.natAdd d α)) β) ^ s β) =
        R ^ (s.sum fun _ e ↦ e) *
          ∑ α : Fin d, ∏ β : Fin d, ((if β = α then (-1 : ℝ) else 0) ^ s β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [one_mul, hterm_neg]
  rw [hsum_pos, hsum_neg, ← mul_add, mul_left_comm]
  congr 1
  by_cases hodd : ∃ β₀ : Fin d, Odd (s β₀)
  · obtain ⟨β₀, hβ₀⟩ := hodd
    rw [integral_euclideanSphere_monomial_eq_zero_of_odd s hβ₀]
    suffices hsum :
        (∑ α : Fin d, ∏ β : Fin d, (if β = α then (1 : ℝ) else 0) ^ s β) +
        (∑ α : Fin d, ∏ β : Fin d, (if β = α then (-1 : ℝ) else 0) ^ s β) = 0 by
      rw [hsum, mul_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hα : α = β₀
    · subst α
      by_cases hall0 : ∀ β : Fin d, β ≠ β₀ → s β = 0
      · have hprod_single (c : ℝ) :
            ∏ β : Fin d, (if β = β₀ then c else 0) ^ s β = c ^ s β₀ := by
          rw [Finset.prod_eq_single β₀]
          · simp
          · intro β _ hβ
            simp [hβ, hall0 β hβ]
          · intro h
            exact absurd (Finset.mem_univ β₀) h
        rw [hprod_single 1, hprod_single (-1), one_pow, Odd.neg_one_pow hβ₀, add_neg_cancel]
      · push Not at hall0
        obtain ⟨β₁, hβ₁_ne, hβ₁_nz⟩ := hall0
        have hp1 : ∏ β : Fin d, (if β = β₀ then (1 : ℝ) else 0) ^ s β = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ β₁) (by simp [hβ₁_ne, zero_pow hβ₁_nz])
        have hp2 : ∏ β : Fin d, (if β = β₀ then (-1 : ℝ) else 0) ^ s β = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ β₁) (by simp [hβ₁_ne, zero_pow hβ₁_nz])
        rw [hp1, hp2, add_zero]
    · have hsβ₀ : s β₀ ≠ 0 := by rcases hβ₀ with ⟨k, hk⟩; omega
      have hne : β₀ ≠ α := Ne.symm hα
      have hp1 : ∏ β : Fin d, (if β = α then (1 : ℝ) else 0) ^ s β = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ β₀) (by simp [hne, zero_pow hsβ₀])
      have hp2 : ∏ β : Fin d, (if β = α then (-1 : ℝ) else 0) ^ s β = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ β₀) (by simp [hne, zero_pow hsβ₀])
      rw [hp1, hp2, add_zero]
  · push Not at hodd
    have heven : ∀ β : Fin d, Even (s β) := hodd
    have hsum_even : Even (s.sum fun _ e ↦ e) :=
      Finset.even_sum (fun β ↦ s β) fun β _ ↦ heven β
    have hs2 : s.sum (fun _ e ↦ e) ≤ 2 := by
      rcases hsum_even with ⟨k, hk⟩
      omega
    rw [integral_euclideanSphere_monomial_deg2 hd s hs2]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs with hs0 hex
    · subst hs0
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    · obtain ⟨α₀, rfl⟩ := hex
      have hsum_single (c : ℝ) :
          (∑ α : Fin d, ∏ β : Fin d, (if β = α then c else (0 : ℝ)) ^ (Finsupp.single α₀ 2 β)) =
            c ^ 2 := by
        rw [Finset.sum_eq_single α₀]
        · rw [Finset.prod_eq_single α₀
            (fun β _ hβ ↦ by simp [hβ])
            (fun h ↦ absurd (Finset.mem_univ α₀) h)]
          simp
        · intro α _ hα
          exact Finset.prod_eq_zero (Finset.mem_univ α₀) (by simp [Ne.symm hα])
        · intro h
          exact absurd (Finset.mem_univ α₀) h
      rw [hsum_single 1, hsum_single (-1)]
      norm_num
      field_simp
    · exfalso
      obtain ⟨α₀, hα₀⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hsα₀_ne : s α₀ ≠ 0 := Finsupp.mem_support_iff.mp hα₀
      obtain ⟨k, hk⟩ := heven α₀
      have hle : s α₀ ≤ 2 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hα₀).trans hs2
      have hsα₀ : s α₀ = 2 := by omega
      apply hex
      refine ⟨α₀, Finsupp.ext fun β ↦ ?_⟩
      by_cases hβα : β = α₀
      · subst hβα; simp [hsα₀]
      · simp only [Finsupp.single_eq_of_ne hβα]
        by_contra hβ0
        have hβsupp : β ∈ s.support := (Finsupp.mem_support_iff (f := s)).mpr hβ0
        have hsum2 : s α₀ + s β ≤ s.sum (fun _ e ↦ e) :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hα₀ hβsupp (Ne.symm hβα)
        omega

end CrossPolytopeDesign

section DenseCentralConfigurations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Transitivity of $SO(V)$ on spheres $S_R(V)$ in dimension $d = \dim V \ge 2$. -/
theorem exists_so_apply_eq_of_norm_eq [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R) {x y : V}
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    ∃ Q : TauCeti.specialOrthogonalGroup V, soToLinearIsometryEquiv Q x = y := by
  obtain ⟨e₁, e₂, he₁, he₂, horth, hx_eq, hy_decomp⟩ := exists_orthonormalPair_span hd hR hx
  have hcs_sum : (⟪e₁, y⟫ / R) ^ 2 + (⟪e₂, y⟫ / R) ^ 2 = 1 := by
    have hn1 : ‖⟪e₁, y⟫ • e₁‖ = |⟪e₁, y⟫| := by rw [norm_smul, Real.norm_eq_abs, he₁, mul_one]
    have hn2 : ‖⟪e₂, y⟫ • e₂‖ = |⟪e₂, y⟫| := by rw [norm_smul, Real.norm_eq_abs, he₂, mul_one]
    have horth' : ⟪⟪e₁, y⟫ • e₁, ⟪e₂, y⟫ • e₂⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, horth,
        mul_zero, mul_zero]
    have hsq := congrArg (fun v : V ↦ ‖v‖ ^ 2) hy_decomp
    rw [hy, norm_add_sq_real, hn1, hn2, sq_abs, sq_abs, horth'] at hsq
    field_simp [pow_ne_zero 2 hR.ne']; linarith
  let z : ℂ := ⟨⟪e₁, y⟫ / R, ⟪e₂, y⟫ / R⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt ((⟪e₁, y⟫ / R) * (⟪e₁, y⟫ / R) + (⟪e₂, y⟫ / R) * (⟪e₂, y⟫ / R)) = 1
    rw [← sq, ← sq, hcs_sum, Real.sqrt_one]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  refine ⟨planarRotationSO he₁ he₂ horth (Complex.arg z), ?_⟩
  rw [planarRotationSO_apply, hx_eq, map_smul,
    planarRotationLM_apply_left he₁ horth (Complex.arg z),
    Complex.cos_arg hz_ne, Complex.sin_arg, hz_norm, div_one, div_one, smul_add]
  have hs1 : R • ((z.re : ℝ) • e₁) = ⟪e₁, y⟫ • e₁ := by
    dsimp only [z]; rw [smul_smul, mul_div_cancel₀ _ hR.ne']
  have hs2 : R • ((z.im : ℝ) • e₂) = ⟪e₂, y⟫ • e₂ := by
    dsimp only [z]; rw [smul_smul, mul_div_cancel₀ _ hR.ne']
  rw [hs1, hs2, ← hy_decomp]

/-- Arbitrarily dense finite central configurations:
for $d = \dim V \ge 2$, $k \ge 2$, any collision-free weighted spherical $k$-design $(m, q)$ on
$S_R(V)$, and every $\varepsilon > 0$, there exist $s \ge 2$ and rotations
$Q_1, \dots, Q_s \in SO(V)$ such that the union $\bigsqcup_{a=1}^s Q_a X$ is collision-free,
forms an $\varepsilon$-net of $S_R(V)$, and is a central configuration for $\sigma = 2k$. -/
theorem exists_dense_centralConfig_of_isWeightedSphericalDesign
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) {N k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) (hq_cf : IsCollisionFree q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (Q : Fin s → TauCeti.specialOrthogonalGroup V),
      2 ≤ s ∧
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) (fun _ ↦ q)) ∧
      (∀ z : sphere (0 : V) R, ∃ p : Fin (∑ _ : Fin s, N),
        ‖(z : V) -
          blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) (fun _ ↦ q) p‖ < ε) ∧
      IsHomogeneousCentralConfig (2 * k)
        (blockUnionMass (fun _ : Fin s ↦ (1 : ℝ)) (fun _ ↦ m))
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) (fun _ ↦ q)) := by
  classical
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, _, hq, _⟩
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    have hemp : IsEmpty (Fin N) := by rw [hN0]; infer_instance
    simp [totalMass_def] at hM
  let i₀ : Fin N := ⟨0, hN_pos⟩
  let x₀ : V := q i₀
  have hx₀ : ‖x₀‖ = R := hq i₀
  have : CompactSpace (sphere (0 : V) R) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 R)
  obtain ⟨S₀, hS₀_fin, hS₀_cov⟩ :=
    Metric.totallyBounded_iff.mp
      (isCompact_univ : IsCompact (Set.univ : Set (sphere (0 : V) R))).totallyBounded
      (ε / 3) (by linarith)
  let p₁ : sphere (0 : V) R := ⟨x₀, by simp [hx₀]⟩
  let p₂ : sphere (0 : V) R := ⟨-x₀, by simp [hx₀]⟩
  have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ by
    have hval := congrArg Subtype.val heq; dsimp only [p₁, p₂] at hval
    have h2 : (2 : ℝ) • x₀ = 0 := by
      calc (2 : ℝ) • x₀ = x₀ + x₀ := two_smul ℝ x₀
        _ = x₀ + -x₀ := by nth_rw 2 [hval]
        _ = 0 := add_neg_cancel x₀
    have hx₀_zero : x₀ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hx₀_zero, norm_zero] at hx₀; linarith
  let S : Set (sphere (0 : V) R) := insert p₁ (insert p₂ S₀)
  have : Fintype S := ((hS₀_fin.insert p₂).insert p₁).fintype
  let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hs_ge2 : 2 ≤ Fintype.card S := by
    have hsub : ({p₁, p₂} : Finset (sphere (0 : V) R)) ⊆ S.toFinset := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Set.mem_toFinset]
      rcases hu with rfl | rfl <;> simp [S]
    simpa [Finset.card_pair hp₁₂] using Finset.card_le_card hsub
  let y : Fin (Fintype.card S) → V := fun a ↦ ((eS a : S) : sphere (0 : V) R)
  have hQ₀_ex (a) : ∃ Q₀ : TauCeti.specialOrthogonalGroup V,
      soToLinearIsometryEquiv Q₀ x₀ = y a :=
    exists_so_apply_eq_of_norm_eq hd hR hx₀ (by simp [y])
  let Q₀ : Fin (Fintype.card S) → TauCeti.specialOrthogonalGroup V := fun a ↦ (hQ₀_ex a).choose
  have hQ₀_spec (a) : soToLinearIsometryEquiv (Q₀ a) x₀ = y a := (hQ₀_ex a).choose_spec
  let W : Set (Fin (Fintype.card S) → TauCeti.specialOrthogonalGroup V) :=
    ⋂ a : Fin (Fintype.card S),
      {Q | ‖soToLinearIsometryEquiv (Q a) x₀ - soToLinearIsometryEquiv (Q₀ a) x₀‖ < ε / 3}
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun a ↦
    isOpen_lt ((((continuous_soToLinearIsometryEquiv_apply x₀).comp
      (continuous_apply a)).sub continuous_const).norm) continuous_const
  obtain ⟨Q, hQW, hQgen⟩ :=
    dense_iff_inter_open.mp (dense_genericRotationSet hd hR (fun _ i ↦ hq i)) W hW_open
      ⟨Q₀, Set.mem_iInter.mpr fun a ↦ by simp [hε]⟩
  refine ⟨Fintype.card S, Q, hs_ge2,
    isCollisionFree_of_mem_genericRotationSet (fun _ ↦ hq_cf) hQgen, fun z ↦ ?_, ?_⟩
  · have hz_cov := hS₀_cov (Set.mem_univ z)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hz_cov
    obtain ⟨u, huS₀, hzu⟩ := hz_cov
    let a : Fin (Fintype.card S) :=
      eS.symm ⟨u, Set.mem_insert_of_mem p₁ (Set.mem_insert_of_mem p₂ huS₀)⟩
    have hya : y a = (u : V) := by dsimp only [y, a]; rw [eS.apply_symm_apply]
    refine ⟨finBlockEquiv (fun _ ↦ N) ⟨a, i₀⟩, ?_⟩
    rw [blockUnionConfig_finBlockEquiv]
    have hpert : ‖soToLinearIsometryEquiv (Q a) x₀ - y a‖ < ε / 3 := by
      rw [← hQ₀_spec a]; exact Set.mem_iInter.mp hQW a
    have hdist_zu : ‖(z : V) - (u : V)‖ < ε / 3 := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hzu
    calc ‖(z : V) - soToLinearIsometryEquiv (Q a) (q i₀)‖
        = ‖((z : V) - y a) + (y a - soToLinearIsometryEquiv (Q a) x₀)‖ := by
          dsimp only [x₀]; congr 1; abel
      _ ≤ ‖(z : V) - y a‖ + ‖y a - soToLinearIsometryEquiv (Q a) x₀‖ := norm_add_le _ _
      _ = ‖(z : V) - (u : V)‖ + ‖soToLinearIsometryEquiv (Q a) x₀ - y a‖ := by
          rw [hya, norm_sub_rev (u : V)]
      _ < ε / 3 + ε / 3 := add_lt_add hdist_zu hpert
      _ < ε := by linarith
  · rw [isHomogeneousCentralConfig_iff]
    exact ⟨_, relativeRotations_isHomogeneousCentralConfig hd (by omega : 1 ≤ Fintype.card S)
      (by omega : 1 ≤ k) (fun _ ↦ zero_lt_one) (fun _ ↦ hdes)
      (isCollisionFree_of_mem_genericRotationSet (fun _ ↦ hq_cf) hQgen)⟩

end DenseCentralConfigurations

/-- Regular unit $d$-simplex on the unit sphere in any $d$-dimensional real inner product space
($d \ge 2$), obtained by projecting the standard orthonormal basis of $\mathbb{R}^{d+1}$ onto the
hyperplane orthogonal to $(1, \dots, 1)$. -/
theorem exists_regularSimplex_on_sphere {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 2 ≤ d) (hdim : Module.finrank ℝ V = d) :
    ∃ q : Fin (d + 1) → V,
      (∀ i : Fin (d + 1), ‖q i‖ = 1) ∧
      (∀ i j : Fin (d + 1), i ≠ j → ⟪q i, q j⟫ = -1 / (d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let c : ℝ := (Real.sqrt ((d : ℝ) + 1))⁻¹
  let u : E := c • ∑ j : Fin (d + 1), e j
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hc_sq : c ^ 2 = ((d : ℝ) + 1)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt hd1_pos.le]
  have heu (i : Fin (d + 1)) : ⟪e i, u⟫ = c := by
    simp only [u, inner_smul_right, inner_sum, e.inner_eq_ite]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  have huu : ⟪u, u⟫ = 1 := by
    have hsum : ∑ i : Fin (d + 1), ⟪e i, u⟫ = ((d : ℝ) + 1) * c := by
      simp only [heu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    have hcu : c * (((d : ℝ) + 1) * c) = 1 := by
      calc c * (((d : ℝ) + 1) * c) = c ^ 2 * ((d : ℝ) + 1) := by ring
        _ = 1 := by rw [hc_sq, inv_mul_cancel₀ hd1_pos.ne']
    dsimp only [u]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
    change c * ∑ i : Fin (d + 1), ⟪e i, u⟫ = 1
    rw [hsum]; exact hcu
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at huu; exact zero_ne_one huu
  let s : ℝ := Real.sqrt (((d : ℝ) + 1) / (d : ℝ))
  have hs_sq : s ^ 2 = ((d : ℝ) + 1) / (d : ℝ) := Real.sq_sqrt (by positivity)
  let w : Fin (d + 1) → E := fun i ↦ s • (e i - c • u)
  have hw_orth (i : Fin (d + 1)) : w i ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [w]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_comm (e i) u, heu i, huu]
    ring
  have hw_inner (i j : Fin (d + 1)) :
      ⟪w i, w j⟫ = if i = j then 1 else -1 / (d : ℝ) := by
    have h1 : ⟪e i, c • u⟫ = c ^ 2 := by rw [inner_smul_right, heu i, sq]
    have h2 : ⟪c • u, e j⟫ = c ^ 2 := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm, heu j, sq]
    have h3 : ⟪c • u, c • u⟫ = c ^ 2 := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_smul_right, huu, mul_one, ← sq]
    have hdot : ⟪e i - c • u, e j - c • u⟫ = (if i = j then (1 : ℝ) else 0) - ((d : ℝ) + 1)⁻¹ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, e.inner_eq_ite, h1, h2, h3, hc_sq]
      ring
    dsimp only [w]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_smul_right, hdot,
      ← mul_assoc, ← sq, hs_sq]
    split_ifs with hij
    · field_simp [hd_pos.ne', hd1_pos.ne']; ring
    · field_simp [hd_pos.ne', hd1_pos.ne']; ring
  have hO_dim : Module.finrank ℝ ↥(ℝ ∙ u)ᗮ = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum; omega
  let Φ : ↥(ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ ↥(ℝ ∙ u)ᗮ).reindex (finCongr hO_dim)).repr.trans
      ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr.symm
  refine ⟨fun i ↦ Φ ⟨w i, hw_orth i⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hnorm_sq : ‖Φ ⟨w i, hw_orth i⟩‖ ^ 2 = 1 := by
      rw [Φ.norm_map, ← real_inner_self_eq_norm_sq, Submodule.coe_inner, hw_inner i i,
        ite_eq_left_iff.mpr (by simp)]
    nlinarith [norm_nonneg (Φ ⟨w i, hw_orth i⟩)]
  · rw [Φ.inner_map_map, Submodule.coe_inner, hw_inner i j,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

end ConcreteDesignFamilies

end Papers.arxiv_2610_04136
