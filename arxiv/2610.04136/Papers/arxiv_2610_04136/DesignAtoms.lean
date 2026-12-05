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

public import Papers.arxiv_2610_04136.PlanarPolygons

import Papers.arxiv_2610_04136.EvenPowerDesign
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Minimal and Indecomposable Weighted Spherical Design Blocks

Formalization of the first part of Section 3.6 of
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski):

1. **$k$-decomposable and $k$-indecomposable weighted spherical designs**
   (`IsKDecomposableDesign`, `IsKIndecomposableDesign`): partition of a weighted spherical
   $k$-design on $S_R(V)$ into two nonempty complementary weighted spherical $k$-design blocks
   with inherited relative weights.
2. **Minimal positive weighted $2$-designs**
   (`card_ge_finrank_add_one_of_isWeightedSphericalDesign_two`,
   `eq_regularSimplex_iff_of_isWeightedSphericalDesign_two`): every positive weighted $2$-design in
   dimension $d = \dim V \ge 2$ has $N \ge d + 1$ points, with equality if and only if the
   normalized weights are $1 / (d + 1)$ and pairwise inner products satisfy
   $\langle q_i, q_j \rangle = -R^2 / d$ ($i \ne j$), i.e., a regular $d$-simplex.
3. **Minimal positive weighted $k$-designs on the circle**
   (`card_ge_succ_of_isWeightedSphericalDesign_circle`,
   `eq_regularPolygon_of_isWeightedSphericalDesign_circle_eq`): every positive weighted $k$-design
   on $S_R(V)$ with $\dim V = 2$ has $N \ge k + 1$ points, with equality forcing equal normalized
   weights $1 / (k + 1)$ and orthogonal equivalence to $R \cdot P_{k+1}$.

## Main declarations

* `Papers.arxiv_2610_04136.isWeightedSphericalDesign_smul_weights`,
  `Papers.arxiv_2610_04136.IsKDecomposableDesign`,
  `Papers.arxiv_2610_04136.IsKIndecomposableDesign`.
* `Papers.arxiv_2610_04136.card_ge_finrank_add_one_of_isWeightedSphericalDesign_two`,
  `Papers.arxiv_2610_04136.eq_regularSimplex_iff_of_isWeightedSphericalDesign_two`.
* `Papers.arxiv_2610_04136.card_ge_succ_of_isWeightedSphericalDesign_circle`,
  `Papers.arxiv_2610_04136.eq_regularPolygon_of_isWeightedSphericalDesign_circle_eq`,
  `Papers.arxiv_2610_04136.eq_regularPolygon_of_isWeightedSphericalDesign_circle_eq_of_finrank`.
* `Papers.arxiv_2610_04136.isKDecomposableDesign_two_regularPolygon_six`,
  `Papers.arxiv_2610_04136.isKIndecomposableDesign_five_regularPolygon_six`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{subsec:design-atoms-weight-freedom}`, and the $P_6$ hexagon example (`:2680-2696`).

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
open scoped RealInnerProductSpace Topology Matrix

/-! ### 1. $k$-decomposable and $k$-indecomposable weighted spherical designs -/

section KIndecomposable

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Rescaling all weights of a weighted spherical $k$-design by a positive constant $c > 0$
preserves the weighted spherical $k$-design property. -/
theorem isWeightedSphericalDesign_smul_weights {R : ℝ} {k : ℕ} {c : ℝ} (hc : 0 < c)
    {m : Fin N → ℝ} {q : Fin N → V} :
    IsWeightedSphericalDesign R k (fun i : Fin N ↦ c * m i) q ↔
      IsWeightedSphericalDesign R k m q := by
  rw [isWeightedSphericalDesign_iff, isWeightedSphericalDesign_iff]
  have hM : totalMass (fun i : Fin N ↦ c * m i) = c * totalMass m := by
    simp [totalMass_def, Finset.mul_sum]
  have hsum (r : ℕ) (L : Fin r → V →ₗ[ℝ] ℝ) (P : MvPolynomial (Fin r) ℝ) :
      ∑ i : Fin N, (c * m i) * MvPolynomial.eval (fun j ↦ L j (q i)) P =
        c * ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hM]; refine ⟨fun ⟨hR, hcm, hm, hq, hquad⟩ ↦ ?_, fun ⟨hR, hMpos, hm, hq, hquad⟩ ↦ ?_⟩
  · have hMpos : 0 < totalMass m := pos_of_mul_pos_right hcm hc.le
    refine ⟨hR, hMpos, fun i ↦ pos_of_mul_pos_right (hm i) hc.le, hq, fun r L P hP ↦ ?_⟩
    have hq' := hquad r L P hP; rw [hsum, mul_inv] at hq'
    convert hq' using 1; field_simp [hc.ne', hMpos.ne']
  · refine ⟨hR, mul_pos hc hMpos, fun i ↦ mul_pos hc (hm i), hq, fun r L P hP ↦ ?_⟩
    rw [hsum, mul_inv,
      show c⁻¹ * (totalMass m)⁻¹ *
          (c * ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P) =
        (totalMass m)⁻¹ * ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P by
          field_simp [hc.ne', hMpos.ne']]
    exact hquad r L P hP

/-- Definition 3.1: a positive weighted spherical $k$-design
$(q, m)$ on $S_R(V)$ is **$k$-decomposable** if its index set $\mathrm{Fin}\, N$ admits a
partition $S \sqcup (\mathrm{univ} \setminus S)$ into two nonempty subsets such that both
restrictions, with their inherited weights (equivalently up to a positive constant rescaling on
each block), are themselves weighted spherical $k$-designs on $S_R(V)$. -/
@[expose] def IsKDecomposableDesign (R : ℝ) (k : ℕ) (m : Fin N → ℝ) (q : Fin N → V) : Prop :=
  IsWeightedSphericalDesign R k m q ∧
    ∃ (S : Finset (Fin N)), S.Nonempty ∧ S ≠ Finset.univ ∧
      IsWeightedSphericalDesign R k
        (fun i : Fin S.card ↦ m (S.equivFin.symm i).1)
        (fun i : Fin S.card ↦ q (S.equivFin.symm i).1) ∧
      IsWeightedSphericalDesign R k
        (fun i : Fin (Finset.univ \ S).card ↦ m ((Finset.univ \ S).equivFin.symm i).1)
        (fun i : Fin (Finset.univ \ S).card ↦ q ((Finset.univ \ S).equivFin.symm i).1)

/-- Definitional unfolding of `IsKDecomposableDesign`. -/
theorem isKDecomposableDesign_def (R : ℝ) (k : ℕ) (m : Fin N → ℝ) (q : Fin N → V) :
    IsKDecomposableDesign R k m q =
      (IsWeightedSphericalDesign R k m q ∧
        ∃ (S : Finset (Fin N)), S.Nonempty ∧ S ≠ Finset.univ ∧
          IsWeightedSphericalDesign R k
            (fun i : Fin S.card ↦ m (S.equivFin.symm i).1)
            (fun i : Fin S.card ↦ q (S.equivFin.symm i).1) ∧
          IsWeightedSphericalDesign R k
            (fun i : Fin (Finset.univ \ S).card ↦ m ((Finset.univ \ S).equivFin.symm i).1)
            (fun i : Fin (Finset.univ \ S).card ↦ q ((Finset.univ \ S).equivFin.symm i).1)) :=
  rfl

/-- Characterization of `IsKDecomposableDesign`. -/
@[grind =]
theorem isKDecomposableDesign_iff {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V} :
    IsKDecomposableDesign R k m q ↔
      IsWeightedSphericalDesign R k m q ∧
        ∃ (S : Finset (Fin N)), S.Nonempty ∧ S ≠ Finset.univ ∧
          IsWeightedSphericalDesign R k
            (fun i : Fin S.card ↦ m (S.equivFin.symm i).1)
            (fun i : Fin S.card ↦ q (S.equivFin.symm i).1) ∧
          IsWeightedSphericalDesign R k
            (fun i : Fin (Finset.univ \ S).card ↦ m ((Finset.univ \ S).equivFin.symm i).1)
            (fun i : Fin (Finset.univ \ S).card ↦ q ((Finset.univ \ S).equivFin.symm i).1) :=
  Iff.rfl

/-- Definition 3.1: a positive weighted spherical $k$-design
$(q, m)$ on $S_R(V)$ is **$k$-indecomposable** if it is not $k$-decomposable. -/
@[expose] def IsKIndecomposableDesign (R : ℝ) (k : ℕ) (m : Fin N → ℝ) (q : Fin N → V) : Prop :=
  IsWeightedSphericalDesign R k m q ∧ ¬ IsKDecomposableDesign R k m q

/-- Definitional unfolding of `IsKIndecomposableDesign`. -/
theorem isKIndecomposableDesign_def (R : ℝ) (k : ℕ) (m : Fin N → ℝ) (q : Fin N → V) :
    IsKIndecomposableDesign R k m q =
      (IsWeightedSphericalDesign R k m q ∧ ¬ IsKDecomposableDesign R k m q) :=
  rfl

/-- Characterization of `IsKIndecomposableDesign`. -/
@[grind =]
theorem isKIndecomposableDesign_iff {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V} :
    IsKIndecomposableDesign R k m q ↔
      IsWeightedSphericalDesign R k m q ∧ ¬ IsKDecomposableDesign R k m q :=
  Iff.rfl

end KIndecomposable

/-! ### 2. Minimal positive weighted $2$-designs (Theorem 3.2) -/

section MinimalTwoDesign

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def twoDesignMomentMatrix {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    Matrix (Fin (Module.finrank ℝ V)) (Fin N) ℝ :=
  Matrix.of fun a i ↦
    (Real.sqrt ((Module.finrank ℝ V : ℝ) * (m i / totalMass m)) / R) * ⟪e a, q i⟫

private lemma twoDesignMomentMatrix_mul_transpose
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 2 ≤ k) (hdes : IsWeightedSphericalDesign R k m q)
    (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    twoDesignMomentMatrix (R := R) (m := m) (q := q) e *
      (twoDesignMomentMatrix (R := R) (m := m) (q := q) e)ᵀ = 1 := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, hm, _, _⟩
  let d : ℕ := Module.finrank ℝ V
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (i : Fin N) :
      twoDesignMomentMatrix (R := R) (m := m) (q := q) e a i *
        (twoDesignMomentMatrix (R := R) (m := m) (q := q) e)ᵀ i b =
        ((d : ℝ) / R ^ 2) * ((totalMass m)⁻¹ * (m i * (⟪e a, q i⟫ * ⟪e b, q i⟫))) := by
    rw [Matrix.transpose_apply]; dsimp only [twoDesignMomentMatrix, Matrix.of_apply]
    have hsq := Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg d) (div_nonneg (hm i).le hM.le))
    calc (Real.sqrt ((d : ℝ) * (m i / totalMass m)) / R * ⟪e a, q i⟫) *
          (Real.sqrt ((d : ℝ) * (m i / totalMass m)) / R * ⟪e b, q i⟫)
        = (Real.sqrt ((d : ℝ) * (m i / totalMass m)) *
            Real.sqrt ((d : ℝ) * (m i / totalMass m))) / R ^ 2 *
            (⟪e a, q i⟫ * ⟪e b, q i⟫) := by ring
      _ = ((d : ℝ) / R ^ 2) * ((totalMass m)⁻¹ * (m i * (⟪e a, q i⟫ * ⟪e b, q i⟫))) := by
          rw [hsq, div_eq_mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [weightedDesign_second_moment hk hdes (e a) (e b), orthonormal_iff_ite.mp e.orthonormal a b]
  split_ifs <;> field_simp [hd_pos.ne', hR.ne'] <;> simp [d]

private lemma twoDesignMomentMatrix_mulVec_sqrt
    {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q)
    (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    (twoDesignMomentMatrix (R := R) (m := m) (q := q) e).mulVec
      (fun i : Fin N ↦ Real.sqrt (m i / totalMass m)) = 0 := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, hM, hm, _, _⟩
  let d : ℕ := Module.finrank ℝ V
  ext a; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hterm (i : Fin N) :
      twoDesignMomentMatrix (R := R) (m := m) (q := q) e a i * Real.sqrt (m i / totalMass m) =
        (Real.sqrt (d : ℝ) / (R * totalMass m)) * ⟪e a, m i • q i⟫ := by
    dsimp only [twoDesignMomentMatrix, Matrix.of_apply]
    rw [Real.sqrt_mul (Nat.cast_nonneg d), inner_smul_right]
    have hsq := Real.mul_self_sqrt (div_nonneg (hm i).le hM.le)
    calc Real.sqrt (d : ℝ) * Real.sqrt (m i / totalMass m) / R * ⟪e a, q i⟫ *
          Real.sqrt (m i / totalMass m)
        = Real.sqrt (d : ℝ) / R *
            (Real.sqrt (m i / totalMass m) * Real.sqrt (m i / totalMass m)) * ⟪e a, q i⟫ := by
          ring
      _ = (Real.sqrt (d : ℝ) / (R * totalMass m)) * (m i * ⟪e a, q i⟫) := by
          rw [hsq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← inner_sum, weightedDesign_sum_smul_eq_zero hk hdes,
    inner_zero_right, mul_zero]

private lemma isWeightedSphericalDesign_two_of_moments
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R)
    {m : Fin N → ℝ} (hM : 0 < totalMass m) (hm : ∀ i : Fin N, 0 < m i)
    {q : Fin N → V} (hq : ∀ i : Fin N, ‖q i‖ = R) (hmom1 : ∑ i : Fin N, m i • q i = 0)
    (hmom2 : ∀ u v : V, (totalMass m)⁻¹ * ∑ i : Fin N, m i * (⟪u, q i⟫ * ⟪v, q i⟫) =
      (R ^ 2 / (Module.finrank ℝ V : ℝ)) * ⟪u, v⟫) :
    IsWeightedSphericalDesign R 2 m q := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le two_pos hd)
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [isWeightedSphericalDesign_iff]; refine ⟨hR, hM, hm, hq, fun r L P hP ↦ ?_⟩
  have hriesz (j : Fin r) : ∃ u : V, ∀ x : V, L j x = ⟪u, x⟫ :=
    ⟨(InnerProductSpace.toDual ℝ V).symm (L j).toContinuousLinearMap,
      fun x ↦ by rw [InnerProductSpace.toDual_symm_apply]; rfl⟩
  have hmonom (s : Fin r →₀ ℕ) (hs : s ∈ P.support) :
      (totalMass m)⁻¹ * ∑ i : Fin N, m i * ∏ j ∈ s.support, (L j (q i)) ^ s j =
        ∫ u : sphere (0 : V) 1,
          ∏ j ∈ s.support, (L j (R • (u : V))) ^ s j ∂(uniformSphereMeasure V) := by
    have hdeg : ∑ j ∈ s.support, s j ≤ 2 := (MvPolynomial.le_totalDegree hs).trans hP
    have hs_pos : ∀ j ∈ s.support, 1 ≤ s j := fun j hj ↦
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hcard_supp : s.support.card ≤ 2 :=
      (Finset.card_eq_sum_ones _ ▸ Finset.sum_le_sum hs_pos).trans hdeg
    rcases Nat.eq_zero_or_pos (∑ j ∈ s.support, s j) with h0 | hpos
    · have hs0 : s = 0 := Finsupp.ext fun j ↦ by
        by_contra hne
        have := Finset.single_le_sum (f := fun k ↦ s k) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
        have := Nat.one_le_iff_ne_zero.mpr hne; omega
      subst hs0
      simp only [Finsupp.support_zero, Finset.prod_empty, mul_one, integral_const,
        probReal_univ, one_smul]
      rw [← totalMass_def, inv_mul_cancel₀ hM.ne']
    · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · obtain ⟨j₀, hj₀⟩ := s.support.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          rw [hemp] at h1; simp at h1
        have hle := Finset.single_le_sum (f := fun k ↦ s k) (fun _ _ ↦ Nat.zero_le _) hj₀
        have hj₀_ge := hs_pos j₀ hj₀; have hsj₀ : s j₀ = 1 := by omega
        have hex : s = Finsupp.single j₀ 1 := Finsupp.ext fun j ↦ by
          by_cases hjj : j = j₀
          · subst hjj; simp [hsj₀]
          · rw [Finsupp.single_eq_of_ne hjj]; by_contra hne
            have hadd := Finset.add_le_sum (f := fun k ↦ s k) (fun _ _ ↦ Nat.zero_le _) hj₀
              (Finsupp.mem_support_iff.mpr hne) (Ne.symm hjj)
            have hge1 := Nat.one_le_iff_ne_zero.mpr hne; omega
        rw [hex]; obtain ⟨u₀, hu₀⟩ := hriesz j₀
        simp_rw [show ∀ x : V,
            ∏ j ∈ (Finsupp.single j₀ 1).support, (L j x) ^ (Finsupp.single j₀ 1) j = ⟪u₀, x⟫ by
          intro x; rw [Finset.prod_eq_single j₀ (fun _ hb hne ↦ by simp [hne] at hb)
            (fun hnot ↦ by simp at hnot)]; simp [hu₀]]
        have hlhs : (totalMass m)⁻¹ * ∑ i : Fin N, m i * ⟪u₀, q i⟫ = 0 := by
          rw [show ∑ i : Fin N, m i * ⟪u₀, q i⟫ = 0 by
            simp_rw [← inner_smul_right, ← inner_sum, hmom1, inner_zero_right], mul_zero]
        have hint : Integrable (fun y : sphere (0 : V) 1 ↦ (y : V)) (uniformSphereMeasure V) :=
          (TauCeti.Probability.memLp_coe_uniformSphereMeasure (E := V) 1).integrable le_rfl
        have hrhs : ∫ u : sphere (0 : V) 1, ⟪u₀, R • (u : V)⟫ ∂uniformSphereMeasure V = 0 := by
          have hcomm := ((innerSL ℝ u₀).integral_comp_comm (hint.smul R)).symm
          change (innerSL ℝ u₀) (∫ y : sphere (0 : V) 1, R • (y : V) ∂uniformSphereMeasure V) =
            ∫ y : sphere (0 : V) 1, ⟪u₀, R • (y : V)⟫ ∂uniformSphereMeasure V at hcomm
          rw [← hcomm, integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure,
            smul_zero, map_zero]
        rw [hlhs, hrhs]
      · have hsum2 : ∑ j ∈ s.support, s j = 2 := by omega
        have hex2 :
            ∃ (u₁ u₂ : V), ∀ x : V, ∏ j ∈ s.support, (L j x) ^ s j = ⟪u₁, x⟫ * ⟪u₂, x⟫ := by
          rcases Nat.eq_or_lt_of_le hcard_supp with hc2 | hc1
          · obtain ⟨j₁, j₂, hj12, hsupp_eq⟩ := Finset.card_eq_two.mp hc2
            have hsum_pair : s j₁ + s j₂ = 2 := by
              rw [← hsum2, hsupp_eq, Finset.sum_pair hj12]
            have hge1 := hs_pos j₁ (hsupp_eq ▸ Finset.mem_insert_self j₁ {j₂})
            have hge2 :=
              hs_pos j₂ (hsupp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
            obtain ⟨u₁, hu₁⟩ := hriesz j₁; obtain ⟨u₂, hu₂⟩ := hriesz j₂
            exact ⟨u₁, u₂, fun x ↦ by
              rw [hsupp_eq, Finset.prod_pair hj12, show s j₁ = 1 by omega,
                show s j₂ = 1 by omega, pow_one, pow_one, hu₁, hu₂]⟩
          · have hc1_eq : s.support.card = 1 := by
              have hne := s.support.nonempty_iff_ne_empty.mpr fun hemp ↦ by
                rw [hemp] at hsum2; simp at hsum2
              have := Finset.card_pos.mpr hne; omega
            obtain ⟨j₁, hsupp_eq⟩ := Finset.card_eq_one.mp hc1_eq; obtain ⟨u₁, hu₁⟩ := hriesz j₁
            exact ⟨u₁, u₁, fun x ↦ by
              rw [hsupp_eq, Finset.prod_singleton,
                show s j₁ = 2 by rw [← hsum2, hsupp_eq, Finset.sum_singleton], sq, hu₁]⟩
        obtain ⟨u₁, u₂, hprod2⟩ := hex2; simp_rw [hprod2]
        exact (hmom2 u₁ u₂).trans (integral_sphere_inner_mul_inner R u₁ u₂).symm
  have hprod_supp (s : Fin r →₀ ℕ) (x : V) :
      ∏ i : Fin r, (L i x) ^ s i = ∏ j ∈ s.support, (L j x) ^ s j :=
    (Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])).symm
  simp_rw [MvPolynomial.eval_eq', hprod_supp, Finset.mul_sum]
  rw [Finset.sum_comm, MeasureTheory.integral_finsetSum (s := P.support)
    (f := fun s (u : sphere (0 : V) 1) ↦ P.coeff s * ∏ j ∈ s.support, (L j (R • (u : V))) ^ s j)
    fun s _ ↦ (Continuous.mul continuous_const (continuous_finsetProd s.support fun j _ ↦
      ((L j).continuous_of_finiteDimensional.comp
        (continuous_const.smul continuous_subtype_val)).pow
        (s j))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_const_mul, ← hmonom s hs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Theorem 3.2 (node lower bound)**:
every positive weighted spherical $k$-design with $k \ge 2$ on $S_R(V)$ in dimension
$d = \dim V \ge 2$ has at least $d + 1$ points. -/
theorem card_ge_finrank_add_one_of_isWeightedSphericalDesign_two
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 2 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) :
    Module.finrank ℝ V + 1 ≤ N := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, hM, hm, _, _⟩
  let d : ℕ := Module.finrank ℝ V
  let A := twoDesignMomentMatrix (R := R) (m := m) (q := q) (stdOrthonormalBasis ℝ V)
  have hAAT : A * Aᵀ = 1 := twoDesignMomentMatrix_mul_transpose hd hk hdes (stdOrthonormalBasis ℝ V)
  have hrankA : A.rank = d := le_antisymm ((Matrix.rank_le_card_height A).trans (by simp [d]))
    (calc d = (1 : Matrix (Fin d) (Fin d) ℝ).rank := by simp [Matrix.rank_one]
      _ = (A * Aᵀ).rank := by rw [hAAT]
      _ ≤ A.rank := Matrix.rank_mul_le_left A Aᵀ)
  have hN_pos : 0 < N := by
    by_contra hN0; have h0 : N = 0 := by omega
    subst h0; simp [totalMass_def] at hM
  let s : Fin N → ℝ := fun i ↦ Real.sqrt (m i / totalMass m)
  have hs_ne : s ≠ 0 := fun hs0 ↦
    (Real.sqrt_pos.mpr (div_pos (hm ⟨0, hN_pos⟩) hM)).ne' (congrFun hs0 ⟨0, hN_pos⟩)
  have hAs : Matrix.mulVecLin A s = 0 :=
    twoDesignMomentMatrix_mulVec_sqrt (by omega) hdes (stdOrthonormalBasis ℝ V)
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦
      hs_ne (by simpa [hbot] using LinearMap.mem_ker.mpr hAs)
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [Module.finrank_pi, Fintype.card_fin] at hrk
  change A.rank + Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = N at hrk; omega

/-- **Theorem 3.2 (equality characterization)**:
for $N = d + 1$ points on $S_R(V)$ ($R > 0$, $d = \dim V \ge 2$) with positive weights $m_i > 0$,
$(q, m)$ is a weighted spherical $2$-design if and only if the normalized weights are all
$1 / (d + 1)$ and $\langle q_i, q_j \rangle = -R^2 / d$ for all $i \ne j$ (a regular
$d$-simplex). -/
theorem eq_regularSimplex_iff_of_isWeightedSphericalDesign_two
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R)
    {m : Fin N → ℝ} (hm : ∀ i : Fin N, 0 < m i) {q : Fin N → V} (hq : ∀ i : Fin N, ‖q i‖ = R)
    (hcard : N = Module.finrank ℝ V + 1) :
    IsWeightedSphericalDesign R 2 m q ↔
      (∀ i : Fin N, m i / totalMass m = 1 / ((Module.finrank ℝ V : ℝ) + 1)) ∧
        (∀ i j : Fin N, i ≠ j → ⟪q i, q j⟫ = -R ^ 2 / (Module.finrank ℝ V : ℝ)) := by
  let d : ℕ := Module.finrank ℝ V
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hM_pos : 0 < totalMass m := by
    rw [totalMass_def]; have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun i _ ↦ hm i) Finset.univ_nonempty
  constructor
  · intro hdes
    let e : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
    let A := twoDesignMomentMatrix (R := R) (m := m) (q := q) e
    let s : Fin N → ℝ := fun i ↦ Real.sqrt (m i / totalMass m)
    have hAAT : A * Aᵀ = 1 := twoDesignMomentMatrix_mul_transpose hd le_rfl hdes e
    have hAs : A.mulVec s = 0 := twoDesignMomentMatrix_mulVec_sqrt one_le_two hdes e
    have hs_norm_sq : ∑ i : Fin N, s i * s i = 1 := by
      dsimp only [s]; simp_rw [fun i ↦ Real.mul_self_sqrt (div_nonneg (hm i).le hM_pos.le),
        ← Finset.sum_div, ← totalMass_def, div_self hM_pos.ne']
    have hs_ne : s ≠ 0 := fun hs0 ↦ by rw [hs0] at hs_norm_sq; simp at hs_norm_sq
    let P : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.vecMulVec s s
    have hPs : P.mulVec s = 0 := by
      ext i; simp only [P, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rw [show ∑ j : Fin N, s i * s j * s j = s i * ∑ j : Fin N, s j * s j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hs_norm_sq, mul_one,
        sub_self]
    have hATAs : (Aᵀ * A).mulVec s = 0 := by rw [← Matrix.mulVec_mulVec, hAs, Matrix.mulVec_zero]
    have hrow_orth (a : Fin d) : ∑ j : Fin N, s j * A a j = 0 := by
      have ha := congrFun hAs a; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
      simpa [mul_comm] using ha
    have hPr (a : Fin d) : P.mulVec (A a) = A a := by
      ext i; simp only [P, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [show ∑ j : Fin N, s i * s j * A a j = s i * ∑ j : Fin N, s j * A a j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hrow_orth a, mul_zero,
        sub_zero]
    have hATAr (a : Fin d) : (Aᵀ * A).mulVec (A a) = A a := by
      ext i; rw [← Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, Matrix.transpose_apply]
      have hcomm : ∑ k : Fin d, A k i * ∑ j : Fin N, A k j * A a j =
          ∑ k : Fin d, A k i * (A * Aᵀ) a k :=
        Finset.sum_congr rfl fun k _ ↦ by
          congr 1; rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, mul_comm]
      change ∑ k : Fin d, A k i * ∑ j : Fin N, A k j * A a j = A a i
      rw [hcomm, hAAT]; simp [Matrix.one_apply]
    let W₀ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range fun a : Fin d ↦ A a)
    let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (insert s (Set.range fun a : Fin d ↦ A a))
    have hW_top : W = ⊤ := by
      have hrankAT : Aᵀ.rank = d := by
        rw [Matrix.rank_transpose]
        refine le_antisymm ((Matrix.rank_le_card_height A).trans (by simp [d])) ?_
        calc d = (1 : Matrix (Fin d) (Fin d) ℝ).rank := by simp [Matrix.rank_one]
          _ = (A * Aᵀ).rank := by rw [hAAT]
          _ ≤ A.rank := Matrix.rank_mul_le_left A Aᵀ
      have hfinW₀ : Module.finrank ℝ W₀ = d := by
        rw [show W₀ = LinearMap.range (Matrix.mulVecLin Aᵀ) by rw [Matrix.range_mulVecLin]; rfl]
        exact hrankAT
      have hs_not_W₀ : s ∉ W₀ := fun hs_in ↦ by
        have horth_all : ∀ v ∈ W₀, ∑ j : Fin N, s j * v j = 0 := by
          intro v hv; induction hv using Submodule.span_induction with
          | mem x hx => rcases hx with ⟨a, rfl⟩; exact hrow_orth a
          | zero => simp
          | add x y _ _ ihx ihy =>
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ihx, ihy, add_zero]
          | smul c x _ ihx =>
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [show ∑ j : Fin N, s j * (c * x j) = c * ∑ j : Fin N, s j * x j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, ihx, mul_zero]
        have := horth_all s hs_in; rw [hs_norm_sq] at this; norm_num at this
      have hdisj : Disjoint (ℝ ∙ s) W₀ := by
        rw [disjoint_comm, Submodule.disjoint_span_singleton]; exact fun h ↦ absurd h hs_not_W₀
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ s) W₀
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hs_ne, hfinW₀] at hgrass
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [show W = (ℝ ∙ s) ⊔ W₀ from Submodule.span_insert s _, hgrass, Module.finrank_pi,
        Fintype.card_fin]; dsimp only [d]; omega
    have hATA_all : ∀ v ∈ W, (Aᵀ * A).mulVec v = P.mulVec v := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        rcases hv with rfl | ⟨a, rfl⟩; exacts [hATAs.trans hPs.symm, (hATAr a).trans (hPr a).symm]
      | zero => simp
      | add x y _ _ ihx ihy => rw [Matrix.mulVec_add, Matrix.mulVec_add, ihx, ihy]
      | smul c x _ ihx => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ihx]
    have hATA_eq_P : Aᵀ * A = P :=
      Matrix.ext_of_mulVec_single fun i ↦ hATA_all _ (by rw [hW_top]; trivial)
    have hATA_entry (i j : Fin N) :
        (Aᵀ * A) i j =
          ((d : ℝ) * Real.sqrt ((m i / totalMass m) * (m j / totalMass m)) / R ^ 2) *
            ⟪q i, q j⟫ := by
      rw [Matrix.mul_apply]
      have hterm (a : Fin d) :
          Aᵀ i a * A a j =
            ((d : ℝ) * Real.sqrt ((m i / totalMass m) * (m j / totalMass m)) / R ^ 2) *
              (⟪q i, e a⟫ * ⟪e a, q j⟫) := by
        rw [Matrix.transpose_apply]; dsimp only [A, twoDesignMomentMatrix, Matrix.of_apply]
        have hsqrt :
            Real.sqrt ((d : ℝ) * (m i / totalMass m)) *
              Real.sqrt ((d : ℝ) * (m j / totalMass m)) =
              (d : ℝ) * Real.sqrt ((m i / totalMass m) * (m j / totalMass m)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d),
            Real.sqrt_mul (div_nonneg (hm i).le hM_pos.le),
            show Real.sqrt (d : ℝ) * Real.sqrt (m i / totalMass m) *
                (Real.sqrt (d : ℝ) * Real.sqrt (m j / totalMass m)) =
              (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) *
                (Real.sqrt (m i / totalMass m) * Real.sqrt (m j / totalMass m)) by ring,
            Real.mul_self_sqrt (Nat.cast_nonneg d)]
        calc (Real.sqrt ((d : ℝ) * (m i / totalMass m)) / R * ⟪e a, q i⟫) *
              (Real.sqrt ((d : ℝ) * (m j / totalMass m)) / R * ⟪e a, q j⟫)
            = (Real.sqrt ((d : ℝ) * (m i / totalMass m)) *
                Real.sqrt ((d : ℝ) * (m j / totalMass m))) / R ^ 2 *
                (⟪e a, q i⟫ * ⟪e a, q j⟫) := by ring
          _ = ((d : ℝ) * Real.sqrt ((m i / totalMass m) * (m j / totalMass m)) / R ^ 2) *
                (⟪q i, e a⟫ * ⟪e a, q j⟫) := by rw [hsqrt, real_inner_comm (e a) (q i)]
      simp_rw [hterm, ← Finset.mul_sum]; rw [e.sum_inner_mul_inner (q i) (q j)]
    have hp_eq : ∀ i : Fin N, m i / totalMass m = 1 / ((d : ℝ) + 1) := fun i ↦ by
      have hii := congrFun (congrFun hATA_eq_P i) i
      rw [hATA_entry i i, Real.sqrt_mul_self (div_nonneg (hm i).le hM_pos.le),
        real_inner_self_eq_norm_sq, hq i] at hii
      simp only [P, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply] at hii
      rw [Real.mul_self_sqrt (div_nonneg (hm i).le hM_pos.le)] at hii
      have hlin : (d : ℝ) * (m i / totalMass m) = 1 - m i / totalMass m := by
        have : (d : ℝ) * (m i / totalMass m) / R ^ 2 * R ^ 2 = 1 - m i / totalMass m := hii
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne')] at this
      field_simp [hd1_pos.ne', hM_pos.ne'] at hlin ⊢; linarith
    refine ⟨hp_eq, fun i j hij ↦ ?_⟩
    have hij_eq := congrFun (congrFun hATA_eq_P i) j; rw [hATA_entry i j] at hij_eq
    simp only [P, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.vecMulVec_apply, zero_sub]
      at hij_eq
    rw [(Real.sqrt_mul (div_nonneg (hm i).le hM_pos.le) _).symm] at hij_eq
    have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos (div_pos (hm i) hM_pos) (div_pos (hm j) hM_pos))
    have hdiv := mul_right_cancel₀ hsqrt_pos.ne' (show ((d : ℝ) / R ^ 2 * ⟪q i, q j⟫) *
        Real.sqrt ((m i / totalMass m) * (m j / totalMass m)) =
      (-1) * Real.sqrt ((m i / totalMass m) * (m j / totalMass m)) by linear_combination hij_eq)
    field_simp [hd_pos.ne', pow_ne_zero 2 hR.ne'] at hdiv ⊢; linarith
  · rintro ⟨hp_eq, hinner⟩
    have hsum_q : ∑ i : Fin N, q i = 0 := by
      have hnorm_sq : ‖∑ i : Fin N, q i‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have hrow (i : Fin N) : ⟪q i, ∑ j : Fin N, q j⟫ = 0 := by
          rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            real_inner_self_eq_norm_sq, hq i,
            show ∑ j ∈ Finset.univ.erase i, ⟪q i, q j⟫ =
              ∑ _j ∈ Finset.univ.erase i, (-R ^ 2 / (d : ℝ)) from
                Finset.sum_congr rfl fun j hj ↦ hinner i j (Finset.ne_of_mem_erase hj).symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, hcard, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hd_pos.ne']; ring
        simp_rw [hrow, Finset.sum_const_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    have hquad_q (j : Fin N) (v : V) :
        ∑ i : Fin N, ⟪q j, q i⟫ * ⟪v, q i⟫ = (((d : ℝ) + 1) * R ^ 2 / (d : ℝ)) * ⟪v, q j⟫ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        real_inner_self_eq_norm_sq, hq j,
        show ∑ i ∈ Finset.univ.erase j, ⟪q j, q i⟫ * ⟪v, q i⟫ =
            (-R ^ 2 / (d : ℝ)) * ∑ i ∈ Finset.univ.erase j, ⟪v, q i⟫ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hinner j i (Finset.ne_of_mem_erase hi).symm],
        show ∑ i ∈ Finset.univ.erase j, ⟪v, q i⟫ = -⟪v, q j⟫ by
          have h0 : ∑ i : Fin N, ⟪v, q i⟫ = 0 := by rw [← inner_sum, hsum_q, inner_zero_right]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h0; linarith]
      field_simp [hd_pos.ne']
    have hspan_q : Submodule.span ℝ (Set.range q) = ⊤ := by
      let φ : (Fin N → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ q
      have hker_le : LinearMap.ker φ ≤ ℝ ∙ (fun _ : Fin N ↦ (1 : ℝ)) := by
        intro c hc; rw [LinearMap.mem_ker] at hc
        have hc_sum : ∑ i : Fin N, c i • q i = 0 := by
          simpa [φ, Fintype.linearCombination_apply] using hc
        have hconst (j : Fin N) :
            (((d : ℝ) + 1) * R ^ 2 / (d : ℝ)) * c j = (R ^ 2 / (d : ℝ)) * ∑ i : Fin N, c i := by
          have hj0 : ⟪q j, ∑ i : Fin N, c i • q i⟫ = 0 := by rw [hc_sum, inner_zero_right]
          rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            inner_smul_right, real_inner_self_eq_norm_sq, hq j,
            show ∑ i ∈ Finset.univ.erase j, ⟪q j, c i • q i⟫ =
                (-R ^ 2 / (d : ℝ)) * ∑ i ∈ Finset.univ.erase j, c i by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [inner_smul_right, hinner j i (Finset.ne_of_mem_erase hi).symm]; ring,
            show ∑ i ∈ Finset.univ.erase j, c i = (∑ i : Fin N, c i) - c j by
              rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)]; ring] at hj0
          field_simp [hd_pos.ne'] at hj0 ⊢; rw [mul_zero] at hj0
          have hlin := (mul_eq_zero.mp hj0).resolve_left (pow_ne_zero 2 hR.ne'); linarith
        have hcoeff_pos : (((d : ℝ) + 1) * R ^ 2 / (d : ℝ)) ≠ 0 := by positivity
        rw [Submodule.mem_span_singleton]
        refine ⟨((R ^ 2 / (d : ℝ)) * ∑ i : Fin N, c i) / (((d : ℝ) + 1) * R ^ 2 / (d : ℝ)), ?_⟩
        ext j; simp only [Pi.smul_apply, smul_eq_mul, mul_one]
        exact (div_eq_iff hcoeff_pos).mpr (by linarith [hconst j])
      have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) ≤ 1 :=
        (Submodule.finrank_mono hker_le).trans
          ((finrank_span_le_card ({fun _ : Fin N ↦ (1 : ℝ)} : Set (Fin N → ℝ))).trans (by simp))
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [Module.finrank_pi, Fintype.card_fin, Fintype.range_linearCombination] at hrk
      have hrk_eq :
          Module.finrank ℝ (Submodule.span ℝ (Set.range q)) + Module.finrank ℝ (LinearMap.ker φ) =
            Module.finrank ℝ V + 1 := hrk.trans hcard
      have := Submodule.finrank_le (Submodule.span ℝ (Set.range q))
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hmom1 : ∑ i : Fin N, m i • q i = 0 := by
      have hterm_m (i : Fin N) : m i • q i = (totalMass m / ((d : ℝ) + 1)) • q i := by
        have hpi := hp_eq i; rw [div_eq_iff hM_pos.ne'] at hpi
        rw [show m i = totalMass m / ((d : ℝ) + 1) by
          linarith [one_div_mul_eq_div ((d : ℝ) + 1) (totalMass m)]]
      simp_rw [hterm_m, ← Finset.smul_sum, hsum_q, smul_zero]
    have hmom2 (u v : V) :
        (totalMass m)⁻¹ * ∑ i : Fin N, m i * (⟪u, q i⟫ * ⟪v, q i⟫) =
          (R ^ 2 / (Module.finrank ℝ V : ℝ)) * ⟪u, v⟫ := by
      have hu_mem : u ∈ Submodule.span ℝ (Set.range q) := by rw [hspan_q]; trivial
      have hunnorm :
          ∑ i : Fin N, ⟪u, q i⟫ * ⟪v, q i⟫ = (((d : ℝ) + 1) * R ^ 2 / (d : ℝ)) * ⟪v, u⟫ := by
        induction hu_mem using Submodule.span_induction with
        | mem x hx => rcases hx with ⟨j, rfl⟩; exact hquad_q j v
        | zero => simp
        | add x y _ _ ihx ihy =>
          simp only [inner_add_left, add_mul, Finset.sum_add_distrib, inner_add_right, mul_add,
            ihx, ihy]
        | smul c x _ ihx =>
          simp only [inner_smul_left, starRingEnd_apply, star_trivial, inner_smul_right]
          rw [show ∑ i : Fin N, c * ⟪x, q i⟫ * ⟪v, q i⟫ = c * ∑ i : Fin N, ⟪x, q i⟫ * ⟪v, q i⟫ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, ihx]; ring
      have hterm (i : Fin N) :
          (totalMass m)⁻¹ * (m i * (⟪u, q i⟫ * ⟪v, q i⟫)) =
            (1 / ((d : ℝ) + 1)) * (⟪u, q i⟫ * ⟪v, q i⟫) := by
        have hpi := hp_eq i; rw [div_eq_mul_inv, mul_comm] at hpi; rw [← mul_assoc, hpi]
      rw [Finset.mul_sum]; simp_rw [hterm, ← Finset.mul_sum, hunnorm, real_inner_comm v u]
      dsimp only [d]; field_simp [hd1_pos.ne', hd_pos.ne']
    exact isWeightedSphericalDesign_two_of_moments hd hR hM_pos hm hq hmom1 hmom2

end MinimalTwoDesign

/-! ### 3. Minimal positive weighted $k$-designs on the circle (Theorem 3.3) -/

section MinimalCircleDesign

private lemma continuous_eval_fin {r : ℕ} (P : MvPolynomial (Fin r) ℝ) :
    Continuous fun x : Fin r → ℝ ↦ MvPolynomial.eval x P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => convert hp.add hq using 1; ext x; simp
  | mul_X p i hp => convert hp.mul (continuous_apply i) using 1; ext x; simp

private lemma star_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [Complex.star_def, Complex.mul_conj', hz]; simp)

private lemma sum_zpow_int_eq_zero_of_nat {N k : ℕ} {w : Fin N → ℝ} {z : Fin N → ℂ}
    (hz : ∀ j : Fin N, ‖z j‖ = 1)
    (hmom : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∑ j : Fin N, (w j : ℂ) * (z j) ^ l = 0)
    {ℓ : ℤ} (hlo : -(k : ℤ) ≤ ℓ) (hhi : ℓ ≤ (k : ℤ)) (hne : ℓ ≠ 0) :
    ∑ j : Fin N, (w j : ℂ) * (z j) ^ ℓ = 0 := by
  rcases lt_trichotomy ℓ 0 with hlt | rfl | hgt
  · have hstar :
        ∑ j : Fin N, (w j : ℂ) * (z j) ^ ℓ =
          star (∑ j : Fin N, (w j : ℂ) * (z j) ^ (-ℓ).toNat) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hℓ : (z j) ^ ℓ = (starRingEnd ℂ (z j)) ^ (-ℓ).toNat := by
        conv_lhs => rw [show ℓ = -((-ℓ).toNat : ℤ) by omega]
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← star_eq_inv_of_norm_one (hz j), Complex.star_def]
      rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, mul_comm, hℓ]
    rw [hstar, hmom (-ℓ).toNat (by omega) (by omega), star_zero]
  · exact absurd rfl hne
  · have hℓ (j : Fin N) : (z j) ^ ℓ = (z j) ^ ℓ.toNat := by
      conv_lhs => rw [show ℓ = (ℓ.toNat : ℤ) by omega]
      rw [zpow_natCast]
    simp_rw [hℓ]; exact hmom ℓ.toNat (by omega) (by omega)

private lemma isWeightedSphericalDesign_map_linearIsometryEquiv_scale
    {N k : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) (e : V ≃ₗᵢ[ℝ] W) :
    IsWeightedSphericalDesign 1 k (fun i : Fin N ↦ m i / totalMass m)
      (fun i : Fin N ↦ R⁻¹ • e (q i)) := by
  rw [isWeightedSphericalDesign_iff] at hdes ⊢; rcases hdes with ⟨hR, hM, hm, hnorm, hquad⟩
  have hMp : totalMass (fun i : Fin N ↦ m i / totalMass m) = 1 := by
    rw [totalMass_def, ← Finset.sum_div, ← totalMass_def]; exact div_self hM.ne'
  refine ⟨zero_lt_one, by rw [hMp]; exact zero_lt_one, fun i ↦ div_pos (hm i) hM,
    fun i ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, e.norm_map, hnorm i,
      inv_mul_cancel₀ hR.ne'], fun r L P hP ↦ ?_⟩
  rw [hMp, inv_one, one_mul]
  let L' : Fin r → (V →ₗ[ℝ] ℝ) := fun j ↦ (L j).comp (R⁻¹ • e.toLinearEquiv.toLinearMap)
  have hsum_eq :
      (∑ i : Fin N, (m i / totalMass m) * MvPolynomial.eval (fun j ↦ L j (R⁻¹ • e (q i))) P) =
        (totalMass m)⁻¹ * ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L' j (q i)) P := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL' : (fun j ↦ L j (R⁻¹ • e (q i))) = fun j ↦ L' j (q i) := funext fun j ↦ by
      dsimp only [L']; rw [LinearMap.comp_apply, LinearMap.smul_apply]; rfl
    rw [hL', div_eq_mul_inv]; ring
  rw [hsum_eq, hquad r L' P hP]
  let eS : sphere (0 : V) 1 → sphere (0 : W) 1 := Subtype.map e (fun y hy ↦ by simpa using hy)
  have heS_meas : Measurable eS := e.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure V).map eS = uniformSphereMeasure W :=
    e.map_uniformSphereMeasure
  have : CompactSpace (sphere (0 : W) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (fun u : sphere (0 : W) 1 ↦
      MvPolynomial.eval (fun j ↦ L j ((1 : ℝ) • (u : W))) P) :=
    (continuous_eval_fin P).comp (continuous_pi fun j ↦
      (L j).continuous_of_finiteDimensional.comp (continuous_const.smul continuous_subtype_val))
  have haes :
      AEStronglyMeasurable
        (fun u : sphere (0 : W) 1 ↦ MvPolynomial.eval (fun j ↦ L j ((1 : ℝ) • (u : W))) P)
        ((uniformSphereMeasure V).map eS) := by
    rw [hmap]
    exact hcont.aestronglyMeasurable
  have hpt :
      (fun u : sphere (0 : V) 1 ↦ MvPolynomial.eval (fun j ↦ L' j (R • (u : V))) P) =
        fun u : sphere (0 : V) 1 ↦ MvPolynomial.eval (fun j ↦ L j ((1 : ℝ) • (eS u : W))) P := by
    ext u
    have harg : (fun j ↦ L' j (R • (u : V))) = fun j ↦ L j ((1 : ℝ) • (eS u : W)) := by
      ext j
      dsimp only [L', eS]
      rw [LinearMap.comp_apply, LinearMap.smul_apply, Subtype.map_coe, one_smul]
      congr 1
      change R⁻¹ • e (R • (u : V)) = e (u : V)
      rw [e.map_smul, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [harg]
  rw [← hmap, integral_map heS_meas.aemeasurable haes, hpt]

private lemma complex_pow_re_im_poly :
    ∀ l : ℕ, ∃ (Pre Pim : MvPolynomial (Fin 2) ℝ), Pre.totalDegree ≤ l ∧ Pim.totalDegree ≤ l ∧
      ∀ w : ℂ, MvPolynomial.eval (![w.re, w.im]) Pre = (w ^ l).re ∧
        MvPolynomial.eval (![w.re, w.im]) Pim = (w ^ l).im
  | 0 => ⟨1, 0, by simp, by simp, fun _ ↦ by simp⟩
  | l + 1 => by
    obtain ⟨Pre, Pim, hdeg_re, hdeg_im, heval⟩ := complex_pow_re_im_poly l
    refine ⟨Pre * X 0 - Pim * X 1, Pre * X 1 + Pim * X 0, ?_, ?_, fun w ↦ ?_⟩
    · rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by simp only [totalDegree_X]; omega)) ?_)
      rw [show -(Pim * X 1) = C (-1) * (Pim * X 1) by rw [map_neg, map_one, neg_one_mul]]
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (totalDegree_mul _ _) _).trans
        (by simp only [totalDegree_C, totalDegree_X]; omega))
    · exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by simp only [totalDegree_X]; omega))
        ((totalDegree_mul _ _).trans (by simp only [totalDegree_X]; omega)))
    · obtain ⟨hre, him⟩ := heval w
      exact ⟨by simp [hre, him, pow_succ, Complex.mul_re],
        by simp [hre, him, pow_succ, Complex.mul_im]⟩

private lemma circle_design_sum_zpow_eq_zero {N k : ℕ} {p : Fin N → ℝ} {z : Fin N → ℂ}
    (hp1 : totalMass p = 1) (hdes : IsWeightedSphericalDesign 1 k p z)
    {ℓ : ℤ} (hlo : -(k : ℤ) ≤ ℓ) (hhi : ℓ ≤ (k : ℤ)) (hne : ℓ ≠ 0) :
    ∑ j : Fin N, (p j : ℂ) * (z j) ^ ℓ = 0 := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, _, _, hz, hquad⟩
  refine sum_zpow_int_eq_zero_of_nat hz (fun l hl1 hlk ↦ ?_) hlo hhi hne
  obtain ⟨Pre, Pim, hdeg_re, hdeg_im, heval⟩ := complex_pow_re_im_poly l
  let L : Fin 2 → (ℂ →ₗ[ℝ] ℝ) := ![Complex.reLm, Complex.imLm]
  have hL (w : ℂ) : (fun a : Fin 2 ↦ L a w) = ![w.re, w.im] := by funext a; fin_cases a <;> rfl
  have hreg := (isWeightedSphericalDesign_iff.mp
    (isWeightedSphericalDesign_regularPolygon (n := l + 1) (by omega))).2.2.2.2
  have hMreg : totalMass (fun _ : Fin (l + 1) ↦ (1 : ℝ)) = (l + 1 : ℕ) := by simp [totalMass_def]
  have hndvd : ¬ (((l + 1 : ℕ) : ℤ) ∣ (l : ℤ)) := fun hdvd ↦ by
    have := Int.le_of_dvd (Int.natCast_pos.mpr (by omega)) hdvd; omega
  have hreg_sum := sum_regularPolygon_zpow_eq_zero (n := l + 1) (by omega) hndvd
  have hre0 : ∑ j : Fin N, p j * ((z j) ^ l).re = 0 := by
    have hq1 := hquad 2 L Pre (hdeg_re.trans hlk); have hq2 := hreg 2 L Pre (by omega)
    rw [hp1, inv_one, one_mul] at hq1; rw [hMreg] at hq2
    simp_rw [hL, (heval _).1] at hq1 hq2; rw [hq1, ← hq2]
    have hre_reg := congrArg Complex.re hreg_sum
    simp only [zpow_natCast, Complex.re_sum, Complex.zero_re] at hre_reg
    simp only [one_mul, hre_reg, mul_zero]
  have him0 : ∑ j : Fin N, p j * ((z j) ^ l).im = 0 := by
    have hq1 := hquad 2 L Pim (hdeg_im.trans hlk); have hq2 := hreg 2 L Pim (by omega)
    rw [hp1, inv_one, one_mul] at hq1; rw [hMreg] at hq2
    simp_rw [hL, (heval _).2] at hq1 hq2; rw [hq1, ← hq2]
    have him_reg := congrArg Complex.im hreg_sum
    simp only [zpow_natCast, Complex.im_sum, Complex.zero_im] at him_reg
    simp only [one_mul, him_reg, mul_zero]
  exact Complex.ext (by simpa [Complex.re_sum] using hre0) (by simpa [Complex.im_sum] using him0)

private def circleVandermondeMatrix {N : ℕ} (k : ℕ) (p : Fin N → ℝ) (z : Fin N → ℂ) :
    Matrix (Fin (k + 1)) (Fin N) ℂ :=
  Matrix.of fun r j ↦ (Real.sqrt (p j) : ℂ) * (z j) ^ (r : ℕ)

private lemma circleVandermondeMatrix_mul_conjTranspose {N : ℕ} (k : ℕ)
    {p : Fin N → ℝ} {z : Fin N → ℂ} (hp_nonneg : ∀ j : Fin N, 0 ≤ p j) (hp1 : totalMass p = 1)
    (hdes : IsWeightedSphericalDesign 1 k p z) :
    circleVandermondeMatrix k p z * (circleVandermondeMatrix k p z)ᴴ = 1 := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, _, _, hz, _⟩
  ext r s; rw [Matrix.mul_apply]; simp only [Matrix.one_apply]
  have hterm (j : Fin N) :
      circleVandermondeMatrix k p z r j * (circleVandermondeMatrix k p z)ᴴ j s =
        (p j : ℂ) * (z j) ^ ((r : ℤ) - (s : ℤ)) := by
    rw [Matrix.conjTranspose_apply]; dsimp only [circleVandermondeMatrix, Matrix.of_apply]
    rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hp_nonneg j)
    have hz_ne : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz j]; exact one_ne_zero)
    rw [← Complex.star_def, star_eq_inv_of_norm_one (hz j), ← zpow_neg_one, ← zpow_natCast (z j) r,
      ← zpow_natCast, ← zpow_mul,
      show (Real.sqrt (p j) : ℂ) * (z j) ^ (r : ℤ) *
          ((z j) ^ ((-1 : ℤ) * (s : ℤ)) * (Real.sqrt (p j) : ℂ)) =
        ((Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ)) *
          ((z j) ^ (r : ℤ) * (z j) ^ ((-1 : ℤ) * (s : ℤ))) by ring,
      hsq, ← zpow_add₀ hz_ne, show (r : ℤ) + (-1 : ℤ) * (s : ℤ) = (r : ℤ) - (s : ℤ) by ring]
  simp_rw [hterm]
  split_ifs with hrs
  · subst hrs; simp only [sub_self, zpow_zero, mul_one]
    rw [totalMass_def] at hp1; exact_mod_cast hp1
  · exact circle_design_sum_zpow_eq_zero hp1 hdes (by omega) (by omega)
      (fun h0 ↦ hrs (Fin.ext (by omega)))

/-- **Theorem 3.3 (node lower bound)**:
every positive weighted spherical $k$-design on $S_R(V)$ with $\dim V = 2$ has at least
$k + 1$ points. -/
theorem card_ge_succ_of_isWeightedSphericalDesign_circle
    {N k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : Module.finrank ℝ V = 2) {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) :
    k + 1 ≤ N := by
  let e : V ≃ₗᵢ[ℝ] ℂ := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr.trans
    ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.symm
  let p : Fin N → ℝ := fun i ↦ m i / totalMass m
  let z : Fin N → ℂ := fun i ↦ R⁻¹ • e (q i)
  have hdes1 := isWeightedSphericalDesign_map_linearIsometryEquiv_scale hdes e
  rcases isWeightedSphericalDesign_iff.mp hdes1 with ⟨_, _, hp_pos, _, _⟩
  have hp1 : totalMass p = 1 := by
    rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, hM, _, _, _⟩
    dsimp only [p]; rw [totalMass_def, ← Finset.sum_div, ← totalMass_def]; exact div_self hM.ne'
  let W := circleVandermondeMatrix k p z
  have hWWH : W * Wᴴ = 1 :=
    circleVandermondeMatrix_mul_conjTranspose k (fun i ↦ (hp_pos i).le) hp1 hdes1
  calc k + 1 = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).rank := by simp [Matrix.rank_one]
    _ = (W * Wᴴ).rank := by rw [hWWH]
    _ ≤ W.rank := Matrix.rank_mul_le_left W Wᴴ
    _ ≤ Fintype.card (Fin N) := Matrix.rank_le_card_width W
    _ = N := Fintype.card_fin N

/-- **Theorem 3.3 (equality characterization)**:
if $N = k + 1$ points on $S_R(\mathbb{C})$ form a weighted spherical $k$-design $(q, m)$, then all
normalized weights equal $1 / (k + 1)$ and $q$ is orthogonally equivalent (up to permutation) to
$R \cdot P_{k+1}$. -/
theorem eq_regularPolygon_of_isWeightedSphericalDesign_circle_eq
    {k : ℕ} {R : ℝ} {m : Fin (k + 1) → ℝ} {q : Fin (k + 1) → ℂ}
    (hdes : IsWeightedSphericalDesign R k m q) :
    (∀ i : Fin (k + 1), m i / totalMass m = 1 / ((k : ℝ) + 1)) ∧
      ∃ (Q : ℂ ≃ₗᵢ[ℝ] ℂ) (π : Equiv.Perm (Fin (k + 1))),
        ∀ j : Fin (k + 1), q (π j) = R • Q (regularPolygon (k + 1) j) := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, hm_pos, hq_norm, _⟩
  let p : Fin (k + 1) → ℝ := fun i ↦ m i / totalMass m
  let z : Fin (k + 1) → ℂ := fun i ↦ R⁻¹ • q i
  have hp1 : totalMass p = 1 := by
    dsimp only [p]; rw [totalMass_def, ← Finset.sum_div, ← totalMass_def]; exact div_self hM.ne'
  have hdes1 : IsWeightedSphericalDesign 1 k p z := by
    simpa [z] using isWeightedSphericalDesign_map_linearIsometryEquiv_scale hdes
      (LinearIsometryEquiv.refl ℝ ℂ)
  have hz_norm (j : Fin (k + 1)) : ‖z j‖ = 1 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, hq_norm j, inv_mul_cancel₀ hR.ne']
  have hz_star_mul (j : Fin (k + 1)) : star (z j) * z j = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hz_norm j]; simp
  let W := circleVandermondeMatrix k p z
  have hWHW : Wᴴ * W = 1 := mul_eq_one_comm.mp
    (circleVandermondeMatrix_mul_conjTranspose k (fun i ↦ div_nonneg (hm_pos i).le hM.le) hp1 hdes1)
  have hp_eq (j : Fin (k + 1)) : p j = 1 / ((k : ℝ) + 1) := by
    have hjj := congrFun (congrFun hWHW j) j; rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
    have hterm (r : Fin (k + 1)) : Wᴴ j r * W r j = (p j : ℂ) := by
      rw [Matrix.conjTranspose_apply]; dsimp only [W, circleVandermondeMatrix, Matrix.of_apply]
      rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      have hsq : (Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (div_nonneg (hm_pos j).le hM.le)
      rw [show (star (z j)) ^ (r : ℕ) * (Real.sqrt (p j) : ℂ) *
            ((Real.sqrt (p j) : ℂ) * (z j) ^ (r : ℕ)) =
          ((Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            ((star (z j) * z j) ^ (r : ℕ)) by rw [mul_pow]; ring,
        hsq, hz_star_mul j, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hjj
    have hreal : ((k + 1 : ℕ) : ℝ) * p j = 1 := by exact_mod_cast hjj
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hreal; field_simp [hk1_ne] at hreal ⊢; linarith
  refine ⟨hp_eq, ?_⟩
  have horth_col {i j : Fin (k + 1)} (hij : i ≠ j) :
      ∑ r : Fin (k + 1), (star (z i) * z j) ^ (r : ℕ) = 0 := by
    have hij_eq := congrFun (congrFun hWHW i) j
    rw [Matrix.mul_apply, Matrix.one_apply_ne hij] at hij_eq
    have hterm (r : Fin (k + 1)) :
        Wᴴ i r * W r j =
          ((Real.sqrt (p i) * Real.sqrt (p j) : ℝ) : ℂ) * (star (z i) * z j) ^ (r : ℕ) := by
      rw [Matrix.conjTranspose_apply]; dsimp only [W, circleVandermondeMatrix, Matrix.of_apply]
      rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        Complex.ofReal_mul, mul_pow]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hij_eq
    exact (mul_eq_zero.mp hij_eq).resolve_left (Complex.ofReal_ne_zero.mpr (mul_pos
      (Real.sqrt_pos.mpr (div_pos (hm_pos i) hM))
      (Real.sqrt_pos.mpr (div_pos (hm_pos j) hM))).ne')
  let i₀ : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let w : Fin (k + 1) → ℂ := fun j ↦ z j * star (z i₀)
  have hw_norm (j : Fin (k + 1)) : ‖w j‖ = 1 := by
    dsimp only [w]; rw [norm_mul, hz_norm j, norm_star, hz_norm i₀, mul_one]
  have hw_pow (j : Fin (k + 1)) : (w j) ^ (k + 1) = 1 := by
    by_cases hj0 : j = i₀
    · subst hj0; rw [show w i₀ = 1 by dsimp only [w]; rw [mul_comm, hz_star_mul i₀], one_pow]
    · have hsum0 : ∑ r ∈ Finset.range (k + 1), (w j) ^ r = 0 := by
        have h1 := horth_col (Ne.symm hj0); rw [Fin.sum_univ_eq_sum_range] at h1
        simpa [w, mul_comm] using h1
      exact sub_eq_zero.mp (by rw [← geom_sum_mul (w j) (k + 1), hsum0, zero_mul])
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    by_contra hne
    have hzij : z i = z j := by
      have hmul := congrArg (· * z i₀) hij; dsimp only [w] at hmul
      rwa [mul_assoc, hz_star_mul i₀, mul_one, mul_assoc, hz_star_mul i₀, mul_one] at hmul
    have hsum0 := horth_col hne; rw [hzij] at hsum0
    simp only [hz_star_mul j, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum0
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) hsum0
  have hex_root (j : Fin (k + 1)) : ∃ a : Fin (k + 1), w j = regularPolygon (k + 1) a := by
    let ζ : ℂ := w j
    have hζ_exp : Complex.exp (ζ.arg * Complex.I) = ζ := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ; rwa [hw_norm j, Complex.ofReal_one, one_mul] at h
    let θ : ℝ := if 0 ≤ ζ.arg then ζ.arg else ζ.arg + 2 * Real.pi
    have hθ_nonneg : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h <;> linarith [Complex.neg_pi_lt_arg ζ]
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp only [θ]; split_ifs with h <;> linarith [Complex.arg_le_pi ζ, Real.pi_pos]
    have hθ_exp : Complex.exp (θ * Complex.I) = ζ := by
      dsimp only [θ]; split_ifs with h
      · exact hζ_exp
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hζ_exp
    have hpow_exp : Complex.exp (((k + 1 : ℕ) : ℝ) * θ * Complex.I) = 1 := by
      rw [show (((k + 1 : ℕ) : ℝ) * θ : ℂ) * Complex.I = ((k + 1 : ℕ) : ℂ) * (θ * Complex.I) by
        push_cast; ring, Complex.exp_nat_mul, hθ_exp, hw_pow j]
    rw [Complex.exp_eq_one_iff] at hpow_exp; obtain ⟨n, hn⟩ := hpow_exp
    have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hn_cast : ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have h' : (((k + 1 : ℕ) : ℝ) * θ : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [mul_assoc] using hn
      calc ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = 2 * Real.pi * ((((k + 1 : ℕ) : ℝ) * θ : ℂ) * Complex.I) := by push_cast; ring
        _ = 2 * Real.pi * ((n : ℂ) * (2 * Real.pi * Complex.I)) := by rw [h']
        _ = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    have hn_real : ((k + 1 : ℕ) : ℝ) * θ = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ h2pi_ne hn_cast)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hn_nonneg : 0 ≤ n := by
      have h0r : (0 : ℝ) ≤ (n : ℝ) * (2 * Real.pi) := by
        rw [← hn_real]; exact mul_nonneg hk1_pos.le hθ_nonneg
      exact_mod_cast nonneg_of_mul_nonneg_left h0r Real.two_pi_pos
    have hn_lt : n < (k + 1 : ℤ) := by
      have hltr : (n : ℝ) * (2 * Real.pi) < ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [← hn_real]; exact mul_lt_mul_of_pos_left hθ_lt hk1_pos
      exact_mod_cast lt_of_mul_lt_mul_right hltr Real.two_pi_pos.le
    let a : Fin (k + 1) := ⟨n.toNat, by omega⟩; refine ⟨a, ?_⟩
    have ha_cast : (a : ℝ) = (n : ℝ) := by
      dsimp only [a, Fin.val_mk]; exact_mod_cast Int.toNat_of_nonneg hn_nonneg
    change ζ = regularPolygon (k + 1) a
    rw [← hθ_exp, regularPolygon_def, show θ = 2 * Real.pi * (a : ℝ) / ((k + 1 : ℕ) : ℝ) by
      rw [ha_cast]; field_simp [hk1_pos.ne']; linarith]
    push_cast; rfl
  let f : Fin (k + 1) → Fin (k + 1) := fun j ↦ Classical.choose (hex_root j)
  have hf_spec (j : Fin (k + 1)) : w j = regularPolygon (k + 1) (f j) :=
    Classical.choose_spec (hex_root j)
  let ePerm : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j hij ↦ hw_inj (by rw [hf_spec i, hf_spec j, hij]), rfl⟩)
  refine ⟨rotation ⟨z i₀, mem_sphere_zero_iff_norm.mpr (hz_norm i₀)⟩, ePerm.symm, fun j ↦ ?_⟩
  have hw_val : z (ePerm.symm j) = z i₀ * w (ePerm.symm j) := by
    dsimp only [w]; rw [mul_left_comm, mul_comm (z i₀) (star (z i₀)), hz_star_mul i₀, mul_one]
  have hq_z : q (ePerm.symm j) = R • z (ePerm.symm j) := by
    dsimp only [z]; rw [smul_inv_smul₀ hR.ne']
  rw [hq_z, hw_val, hf_spec]
  change R • (z i₀ * regularPolygon (k + 1) (ePerm (ePerm.symm j))) =
    R • (z i₀ * regularPolygon (k + 1) j)
  rw [ePerm.apply_symm_apply]

/-- **Theorem 3.3 (equality characterization in arbitrary 2D $V$)**: for any $2$-dimensional
Euclidean space $V$,
if $N = k + 1$ points on $S_R(V)$ form a weighted spherical $k$-design $(q, m)$, then all
normalized weights equal $1 / (k + 1)$ and after a linear isometry $e : V \simeq_{\mathrm{li}}
\mathbb{C}$ (up to permutation) the support is $R \cdot P_{k+1}$. -/
theorem eq_regularPolygon_of_isWeightedSphericalDesign_circle_eq_of_finrank
    {k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : Module.finrank ℝ V = 2) {R : ℝ} {m : Fin (k + 1) → ℝ} {q : Fin (k + 1) → V}
    (hdes : IsWeightedSphericalDesign R k m q) :
    (∀ i : Fin (k + 1), m i / totalMass m = 1 / ((k : ℝ) + 1)) ∧
      ∃ (e : V ≃ₗᵢ[ℝ] ℂ) (π : Equiv.Perm (Fin (k + 1))),
        ∀ j : Fin (k + 1), e (q (π j)) = R • regularPolygon (k + 1) j := by
  let e₀ : V ≃ₗᵢ[ℝ] ℂ := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr.trans
    ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.symm
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, hm, hq, hquad⟩
  have hdesC : IsWeightedSphericalDesign R k m (e₀ ∘ q) := by
    rw [isWeightedSphericalDesign_iff]
    refine ⟨hR, hM, hm, fun i ↦ by simp [hq i], fun r L P hP ↦ ?_⟩
    let L' : Fin r → (V →ₗ[ℝ] ℝ) := fun j ↦ (L j).comp e₀.toLinearEquiv.toLinearMap
    have hcomp_q : ∀ i : Fin (k + 1), (fun j ↦ L j ((e₀ ∘ q) i)) = fun j ↦ L' j (q i) :=
      fun _ ↦ rfl
    simp_rw [hcomp_q]
    rw [hquad r L' P hP]
    let eS : sphere (0 : V) 1 → sphere (0 : ℂ) 1 := Subtype.map e₀ (fun y hy ↦ by simpa using hy)
    have heS_meas : Measurable eS := e₀.continuous.measurable.subtype_map _
    have hmap : (uniformSphereMeasure V).map eS = uniformSphereMeasure ℂ :=
      e₀.map_uniformSphereMeasure
    have : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hcont : Continuous (fun u : sphere (0 : ℂ) 1 ↦
        MvPolynomial.eval (fun j ↦ L j (R • (u : ℂ))) P) :=
      (continuous_eval_fin P).comp (continuous_pi fun j ↦
        (L j).continuous_of_finiteDimensional.comp
          ((continuous_const (y := R)).smul continuous_subtype_val))
    have haes : AEStronglyMeasurable (fun u : sphere (0 : ℂ) 1 ↦
        MvPolynomial.eval (fun j ↦ L j (R • (u : ℂ))) P) ((uniformSphereMeasure V).map eS) := by
      rw [hmap]; exact hcont.aestronglyMeasurable
    rw [← hmap, integral_map heS_meas.aemeasurable haes]
    congr 1; ext u
    refine congrArg (fun x ↦ MvPolynomial.eval x P) (funext fun j ↦ ?_)
    have hu : (eS u : ℂ) = e₀ (u : V) := rfl
    change (L j) (e₀ (R • (u : V))) = (L j) (R • (eS u : ℂ))
    rw [e₀.map_smul, hu]
  obtain ⟨hp, Q, π, hQ⟩ := eq_regularPolygon_of_isWeightedSphericalDesign_circle_eq hdesC
  refine ⟨hp, e₀.trans Q.symm, π, fun j ↦ ?_⟩
  have hj := congrArg Q.symm (hQ j)
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply] at hj
  exact hj

end MinimalCircleDesign

/-! ### 4. Section 3.6 $P_6$ hexagon example: $2$-decomposable yet $5$-indecomposable -/

section HexagonExample

private lemma isWeightedSphericalDesign_comp_equiv {N M k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) (e : Fin M ≃ Fin N) :
    IsWeightedSphericalDesign R k (fun i ↦ m (e i)) (fun i ↦ q (e i)) := by
  rw [isWeightedSphericalDesign_iff] at hdes ⊢
  rcases hdes with ⟨hR, hM, hm, hq, hquad⟩
  have hMeq : totalMass (fun i : Fin M ↦ m (e i)) = totalMass m := by
    rw [totalMass_def, totalMass_def]; exact e.sum_comp m
  refine ⟨hR, by rwa [hMeq], fun i ↦ hm (e i), fun i ↦ hq (e i), fun r L P hP ↦ ?_⟩
  rw [hMeq]
  have hsum : (∑ i : Fin M, m (e i) * MvPolynomial.eval (fun j ↦ L j (q (e i))) P) =
      ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P :=
    e.sum_comp fun i ↦ m i * MvPolynomial.eval (fun j ↦ L j (q i)) P
  rw [hsum]; exact hquad r L P hP

/-- Section 3.6 $P_6$ example (`even_power_central_configurations_v024.tex:2680-2696`):
the equal-weight regular hexagon $P_6$ decomposes as $P_3 \sqcup e^{i\pi/3} P_3$ and is
therefore $2$-decomposable. -/
theorem isKDecomposableDesign_two_regularPolygon_six :
    IsKDecomposableDesign 1 2 (fun _ : Fin 6 ↦ (1 : ℝ)) (regularPolygon 6) := by
  have hP6_5 := isWeightedSphericalDesign_regularPolygon (n := 6) (by omega)
  have hP6_2 : IsWeightedSphericalDesign 1 2 (fun _ : Fin 6 ↦ (1 : ℝ)) (regularPolygon 6) := by
    rw [isWeightedSphericalDesign_iff] at hP6_5 ⊢
    rcases hP6_5 with ⟨hR, hM, hm, hq, hquad⟩
    exact ⟨hR, hM, hm, hq, fun r L P hP ↦ hquad r L P (by omega)⟩
  let S : Finset (Fin 6) := {0, 2, 4}
  have hS_ne : S.Nonempty := ⟨0, by decide⟩
  have hS_nu : S ≠ Finset.univ := fun h ↦ by
    have : (1 : Fin 6) ∈ S := h ▸ Finset.mem_univ _
    revert this; decide
  have hS_card : S.card = 3 := by decide
  have hT_card : (Finset.univ \ S).card = 3 := by decide
  have ha_even : ∀ a ∈ S, 2 * (a.1 / 2) = a.1 := by decide
  have ha_odd : ∀ a ∈ (Finset.univ \ S), 2 * (a.1 / 2) + 1 = a.1 := by decide
  let f₁ : Fin S.card → Fin 3 := fun i ↦
    ⟨(S.equivFin.symm i).1.1 / 2, by have := (S.equivFin.symm i).1.2; omega⟩
  have hinj₁ : Function.Injective f₁ := fun i j hij ↦ by
    have hval := congrArg Fin.val hij
    have hi := ha_even (S.equivFin.symm i).1 (S.equivFin.symm i).2
    have hj := ha_even (S.equivFin.symm j).1 (S.equivFin.symm j).2
    exact S.equivFin.symm.injective (Subtype.ext (Fin.ext (by dsimp only [f₁] at hval; omega)))
  let e₁ : Fin S.card ≃ Fin 3 := Equiv.ofBijective f₁
    ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hinj₁, by simp [hS_card]⟩)
  let f₂ : Fin (Finset.univ \ S).card → Fin 3 := fun i ↦
    ⟨((Finset.univ \ S).equivFin.symm i).1.1 / 2,
      by have := ((Finset.univ \ S).equivFin.symm i).1.2; omega⟩
  have hinj₂ : Function.Injective f₂ := fun i j hij ↦ by
    have hval := congrArg Fin.val hij
    have hi := ha_odd ((Finset.univ \ S).equivFin.symm i).1
      ((Finset.univ \ S).equivFin.symm i).2
    have hj := ha_odd ((Finset.univ \ S).equivFin.symm j).1
      ((Finset.univ \ S).equivFin.symm j).2
    exact (Finset.univ \ S).equivFin.symm.injective
      (Subtype.ext (Fin.ext (by dsimp only [f₂] at hval; omega)))
  let e₂ : Fin (Finset.univ \ S).card ≃ Fin 3 := Equiv.ofBijective f₂
    ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hinj₂, by simp [hT_card]⟩)
  have hP3 : IsWeightedSphericalDesign 1 2 (fun _ : Fin 3 ↦ (1 : ℝ)) (regularPolygon 3) :=
    isWeightedSphericalDesign_regularPolygon (n := 3) (by omega)
  have hdes₁ : IsWeightedSphericalDesign 1 2 (fun _ : Fin S.card ↦ (1 : ℝ))
      (fun i : Fin S.card ↦ regularPolygon 6 (S.equivFin.symm i).1) := by
    have hcomp := isWeightedSphericalDesign_comp_equiv hP3 e₁
    convert hcomp using 2 with i
    have hi_even : ((S.equivFin.symm i).1.1 : ℝ) = 2 * ((e₁ i).1 : ℝ) := by
      exact_mod_cast (ha_even (S.equivFin.symm i).1 (S.equivFin.symm i).2).symm
    rw [regularPolygon_def, regularPolygon_def, hi_even]
    congr 1; push_cast; ring
  let u : ℂ := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 3)
  have hP3_rot := isWeightedSphericalDesign_unit_mul hP3 hu
  have hdes₂ : IsWeightedSphericalDesign 1 2 (fun _ : Fin (Finset.univ \ S).card ↦ (1 : ℝ))
      (fun i : Fin (Finset.univ \ S).card ↦
        regularPolygon 6 ((Finset.univ \ S).equivFin.symm i).1) := by
    have hcomp := isWeightedSphericalDesign_comp_equiv hP3_rot e₂
    convert hcomp using 2 with i
    have hi_odd : (((Finset.univ \ S).equivFin.symm i).1.1 : ℝ) = 2 * ((e₂ i).1 : ℝ) + 1 := by
      exact_mod_cast (ha_odd ((Finset.univ \ S).equivFin.symm i).1
        ((Finset.univ \ S).equivFin.symm i).2).symm
    rw [regularPolygon_def, regularPolygon_def, hi_odd]
    dsimp only [u]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  exact (isKDecomposableDesign_iff.mpr ⟨hP6_2, S, hS_ne, hS_nu, hdes₁, hdes₂⟩)

/-- Section 3.6 $P_6$ example (`even_power_central_configurations_v024.tex:2680-2696`):
because every positive weighted spherical $5$-design on $S^1$ has at least $6$ nodes, the
equal-weight regular hexagon $P_6$ is $5$-indecomposable. -/
theorem isKIndecomposableDesign_five_regularPolygon_six :
    IsKIndecomposableDesign 1 5 (fun _ : Fin 6 ↦ (1 : ℝ)) (regularPolygon 6) := by
  have hP6_5 : IsWeightedSphericalDesign 1 5 (fun _ : Fin 6 ↦ (1 : ℝ)) (regularPolygon 6) :=
    isWeightedSphericalDesign_regularPolygon (n := 6) (by omega)
  refine isKIndecomposableDesign_iff.mpr ⟨hP6_5, fun hdec ↦ ?_⟩
  rcases isKDecomposableDesign_iff.mp hdec with ⟨_, S, _, _, hdes₁, hdes₂⟩
  have hc₁ := card_ge_succ_of_isWeightedSphericalDesign_circle Complex.finrank_real_complex hdes₁
  have hc₂ := card_ge_succ_of_isWeightedSphericalDesign_circle Complex.finrank_real_complex hdes₂
  have hsum : S.card + (Finset.univ \ S).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ 6 := (Finset.card_le_univ S).trans (by simp)
    omega
  omega

end HexagonExample

end Papers.arxiv_2610_04136
