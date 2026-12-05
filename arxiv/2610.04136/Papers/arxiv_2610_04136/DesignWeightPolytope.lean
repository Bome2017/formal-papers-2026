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

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Papers.arxiv_2610_04136.DesignAtoms
public import Papers.arxiv_2610_04136.PlanarPolygons

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Nonregular Circle Design Atoms and Fixed-Support Weight Polytope

Formalization of the second part of Section 3.6 of
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski):

1. **Nonregular $2$-indecomposable $4$-node weighted $2$-design on $S^1$**
   (`nonregularFourNodeAngles`, `nonregularFourNodePoints`, `nonregularFourNodeWeights`,
   `isWeightedSphericalDesign_nonregularFourNode`,
   `not_orthogonal_equiv_regularPolygon_nonregularFourNode`,
   `isKIndecomposableDesign_nonregularFourNode`): explicit $4$-node weighted $2$-design on $S^1$
   with angles $\pm \pi / 6, \pi \pm \arccos(1 / \sqrt{3})$ and normalized weights
   $1/5, 1/5, 3/10, 3/10$ that is not a regular quadrilateral yet is $2$-indecomposable.
2. **Fixed-support weight polytope and barycentric dimension formula**
   (`nonconstantSphericalHarmonicSubmodule`, `harmonicLift`, `momentMatrix`,
   `augmentedMomentMatrix`, `closedWeightPolytope`, `positiveWeightSet`,
   `mem_positiveWeightSet_iff`, `convex_closedWeightPolytope`, `isCompact_closedWeightPolytope`,
   `finrank_vectorSpan_positiveWeightSet`): characterization of normalized positive design weights
   on a fixed distinct support $X \subset S_R(\mathbb{R}^d)$ as positive barycentric coordinates
   of $0$ under the harmonic lift $\Phi_k$, with affine dimension $N - \mathrm{rank}\, C$.

## Main declarations

* `Papers.arxiv_2610_04136.nonregularFourNodeAngles`,
  `Papers.arxiv_2610_04136.nonregularFourNodePoints`,
  `Papers.arxiv_2610_04136.nonregularFourNodeWeights`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_nonregularFourNode`,
  `Papers.arxiv_2610_04136.not_orthogonal_equiv_regularPolygon_nonregularFourNode`,
  `Papers.arxiv_2610_04136.isKIndecomposableDesign_nonregularFourNode`.
* `Papers.arxiv_2610_04136.nonconstantSphericalHarmonicSubmodule`,
  `Papers.arxiv_2610_04136.harmonicLift`,
  `Papers.arxiv_2610_04136.momentMatrix`,
  `Papers.arxiv_2610_04136.augmentedMomentMatrix`,
  `Papers.arxiv_2610_04136.closedWeightPolytope`,
  `Papers.arxiv_2610_04136.positiveWeightSet`,
  `Papers.arxiv_2610_04136.mem_positiveWeightSet_iff`,
  `Papers.arxiv_2610_04136.convex_closedWeightPolytope`,
  `Papers.arxiv_2610_04136.isCompact_closedWeightPolytope`,
  `Papers.arxiv_2610_04136.finrank_vectorSpan_positiveWeightSet`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{subsec:design-atoms-weight-freedom}`,
  `\label{prop:fixed-support-weight-polytope}`.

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

/-! ### 1. Nonregular $2$-indecomposable $4$-node circle design (Proposition 3.4) -/

section NonregularFourNodeDesign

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

private lemma linearMap_complex_real_laurent (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    ((L z : ℝ) : ℂ) =
      (((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2) * z +
        (((L 1 : ℂ) + Complex.I * (L Complex.I : ℂ)) / 2) * star z := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hLz : L z = z.re * L 1 + z.im * L Complex.I := by
    conv_lhs => rw [hz, show (z.re : ℂ) = z.re • (1 : ℂ) by simp,
      show (z.im : ℂ) * Complex.I = z.im • Complex.I from rfl,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hLz]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma prod_linearMap_complex_laurent :
    ∀ (d : ℕ) (f : Fin d → (ℂ →ₗ[ℝ] ℝ)),
      ∃ c : ℤ → ℂ, ∀ z : ℂ, ‖z‖ = 1 →
        ∏ a : Fin d, ((f a z : ℝ) : ℂ) = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c m * z ^ m
  | 0, _ => ⟨fun m ↦ if m = 0 then 1 else 0, fun _ _ ↦ by simp⟩
  | d + 1, f => by
    obtain ⟨c₀, hc₀⟩ := prod_linearMap_complex_laurent d (fun a ↦ f a.castSucc)
    let α : ℂ := ((f (Fin.last d) 1 : ℂ) - Complex.I * (f (Fin.last d) Complex.I : ℂ)) / 2
    let β : ℂ := ((f (Fin.last d) 1 : ℂ) + Complex.I * (f (Fin.last d) Complex.I : ℂ)) / 2
    let I₀ : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let I₁ : Finset ℤ := Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)
    refine ⟨fun m ↦ (if m - 1 ∈ I₀ then α * c₀ (m - 1) else 0) +
        (if m + 1 ∈ I₀ then β * c₀ (m + 1) else 0), fun z hz1 ↦ ?_⟩
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    have hlast : ((f (Fin.last d) z : ℝ) : ℂ) = α * z ^ (1 : ℤ) + β * z ^ (-1 : ℤ) := by
      rw [linearMap_complex_real_laurent, zpow_one, zpow_neg_one, star_eq_inv_of_norm_one hz1]
    rw [Fin.prod_univ_castSucc, hc₀ z hz1, hlast, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hsum1 : (∑ m ∈ I₀, c₀ m * z ^ m * (α * z ^ (1 : ℤ))) =
        ∑ m ∈ I₁, (if m - 1 ∈ I₀ then α * c₀ (m - 1) else 0) * z ^ m := by
      have hsub : Finset.image (fun m : ℤ ↦ m + 1) I₀ ⊆ I₁ := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        rw [Finset.mem_Icc] at hm ⊢; omega
      rw [← Finset.sum_subset hsub (fun x _ hx_not ↦ by
          split_ifs with hm1
          · exact absurd (Finset.mem_image.mpr ⟨x - 1, hm1, sub_add_cancel x 1⟩) hx_not
          · simp),
        Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa using hm : (m + 1) - 1 ∈ I₀) h),
        add_sub_cancel_right, zpow_add₀ hz_ne]; ring
    have hsum2 : (∑ m ∈ I₀, c₀ m * z ^ m * (β * z ^ (-1 : ℤ))) =
        ∑ m ∈ I₁, (if m + 1 ∈ I₀ then β * c₀ (m + 1) else 0) * z ^ m := by
      have hsub : Finset.image (fun m : ℤ ↦ m - 1) I₀ ⊆ I₁ := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        rw [Finset.mem_Icc] at hm ⊢; omega
      rw [← Finset.sum_subset hsub (fun x _ hx_not ↦ by
          split_ifs with hm1
          · exact absurd (Finset.mem_image.mpr ⟨x + 1, hm1, add_sub_cancel_right x 1⟩) hx_not
          · simp),
        Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa using hm : (m - 1) + 1 ∈ I₀) h),
        sub_add_cancel, zpow_neg_one, zpow_sub₀ hz_ne, zpow_one, div_eq_mul_inv]; ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma isWeightedSphericalDesign_circle_of_sum_zpow_eq_zero {N k : ℕ}
    {m : Fin N → ℝ} {z : Fin N → ℂ}
    (hM : 0 < totalMass m) (hm_pos : ∀ j : Fin N, 0 < m j) (hz_norm : ∀ j : Fin N, ‖z j‖ = 1)
    (hmom : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∑ j : Fin N, (m j : ℂ) * (z j) ^ l = 0) :
    IsWeightedSphericalDesign 1 k m z := by
  have hmom_int {ℓ : ℤ} (hlo : -(k : ℤ) ≤ ℓ) (hhi : ℓ ≤ (k : ℤ)) (hne : ℓ ≠ 0) :
      ∑ j : Fin N, (m j : ℂ) * (z j) ^ ℓ = 0 :=
    sum_zpow_int_eq_zero_of_nat hz_norm hmom hlo hhi hne
  have hreg := (isWeightedSphericalDesign_iff.mp
    (isWeightedSphericalDesign_regularPolygon (n := k + 1) (Nat.succ_pos k))).2.2.2.2
  have hMreg : totalMass (fun _ : Fin (k + 1) ↦ (1 : ℝ)) = (k + 1 : ℕ) := by simp [totalMass_def]
  rw [isWeightedSphericalDesign_iff]; refine ⟨zero_lt_one, hM, hm_pos, hz_norm, fun r L P hP ↦ ?_⟩
  rw [← hreg r L P hP, hMreg]
  have hmonom (s : Fin r →₀ ℕ) (hs : s ∈ P.support) :
      (totalMass m)⁻¹ * ∑ j : Fin N, m j * ∏ i : Fin r, (L i (z j)) ^ s i =
        ((k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (k + 1), (1 : ℝ) * ∏ i : Fin r, (L i (regularPolygon (k + 1) j)) ^ s i := by
    have hsupp_prod (w : ℂ) : ∏ i : Fin r, (L i w) ^ s i = ∏ i ∈ s.support, (L i w) ^ s i :=
      (Finset.prod_subset (Finset.subset_univ _)
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])).symm
    simp_rw [hsupp_prod]
    have hdeg : s.sum (fun _ e ↦ e) ≤ k := (MvPolynomial.le_totalDegree hs).trans hP
    let d : ℕ := s.sum (fun _ e ↦ e)
    let eS : s.support ≃ Fin (Fintype.card s.support) := Fintype.equivFin s.support
    let sz : Fin (Fintype.card s.support) → ℕ := fun a ↦ s (eS.symm a)
    have hsum_sz : ∑ a : Fin (Fintype.card s.support), sz a = d := by
      dsimp only [d, sz, Finsupp.sum]
      rw [Equiv.sum_comp eS.symm (fun i : s.support ↦ s i.1), Finset.sum_coe_sort s.support]
    let eFin : Fin d ≃ (Σ i : s.support, Fin (s i)) :=
      (finCongr hsum_sz.symm).trans
        ((finBlockEquiv sz).symm.trans
          (Equiv.sigmaCongrLeft (β := fun i : s.support ↦ Fin (s i)) eS.symm))
    let f : Fin d → (ℂ →ₗ[ℝ] ℝ) := fun a ↦ L (eFin a).1.1
    have hprod_eq (w : ℂ) :
        ((∏ i ∈ s.support, (L i w) ^ s i : ℝ) : ℂ) = ∏ a : Fin d, ((f a w : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, ← Finset.prod_coe_sort,
        show (∏ i : s.support, ((L i.1 w ^ s i.1 : ℝ) : ℂ)) =
            ∏ i : s.support, ∏ _b : Fin (s i.1), ((L i.1 w : ℝ) : ℂ) by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Complex.ofReal_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Fintype.prod_sigma (fun p : (Σ i : s.support, Fin (s i.1)) ↦ ((L p.1.1 w : ℝ) : ℂ)),
        ← Equiv.prod_comp eFin]
    obtain ⟨c, hc⟩ := prod_linearMap_complex_laurent d f
    have hnode {w : ℂ} (hw : ‖w‖ = 1) :
        ∏ i ∈ s.support, (L i w) ^ s i =
          ∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (c l * w ^ l).re := by
      have hre := congrArg Complex.re (hprod_eq w)
      rw [Complex.ofReal_re, hc w hw, Complex.re_sum] at hre; exact hre
    simp_rw [one_mul, hnode (hz_norm _), hnode (norm_regularPolygon (k + 1) _), Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc (-(d : ℤ)) (d : ℤ))]
    conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc (-(d : ℤ)) (d : ℤ))]
    refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Icc] at hl
    rw [show (∑ x : Fin N, (totalMass m)⁻¹ * (m x * (c l * (z x) ^ l).re)) =
        (totalMass m)⁻¹ * ∑ j : Fin N, m j * (c l * (z j) ^ l).re by rw [Finset.mul_sum],
      ← Finset.mul_sum (s := Finset.univ)]
    by_cases hl0 : l = 0
    · subst hl0; simp only [zpow_zero, mul_one, ← Finset.sum_mul, ← totalMass_def,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM.ne', (Nat.cast_ne_zero (R := ℝ)).mpr (Nat.succ_ne_zero k)]
    · have hlhs_l : (totalMass m)⁻¹ * ∑ j : Fin N, m j * (c l * (z j) ^ l).re = 0 := by
        have hre := congrArg (fun w : ℂ ↦ (c l * w).re) (hmom_int (by omega) (by omega) hl0)
        simp only [Finset.mul_sum, Complex.re_sum, mul_zero, Complex.zero_re] at hre
        rw [show ∑ j : Fin N, m j * (c l * (z j) ^ l).re = 0 by
          rw [← hre]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, mul_comm (c l) (m j : ℂ), mul_assoc, Complex.re_ofReal_mul], mul_zero]
      have hrhs_l : ((k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (k + 1), (c l * (regularPolygon (k + 1) j) ^ l).re = 0 := by
        have hndvd : ¬ (((k + 1 : ℕ) : ℤ) ∣ l) := fun hdvd ↦ by
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hl0) (Int.ofNat_dvd_left.mp hdvd); omega
        have hre := congrArg (fun w : ℂ ↦ (c l * w).re)
          (sum_regularPolygon_zpow_eq_zero (Nat.succ_pos k) hndvd)
        simp only [Finset.mul_sum, Complex.re_sum, Complex.zero_re, mul_zero] at hre
        rw [hre, mul_zero]
      rw [hlhs_l, hrhs_l]
  simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [show ∑ j : Fin N, (totalMass m)⁻¹ * (m j * (P.coeff s * ∏ i : Fin r, (L i (z j)) ^ s i)) =
        P.coeff s * ((totalMass m)⁻¹ * ∑ j : Fin N, m j * ∏ i : Fin r, (L i (z j)) ^ s i) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    show ∑ j : Fin (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ *
          ((1 : ℝ) * (P.coeff s * ∏ i : Fin r, (L i (regularPolygon (k + 1) j)) ^ s i)) =
        P.coeff s * (((k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (k + 1), (1 : ℝ) * ∏ i : Fin r, (L i (regularPolygon (k + 1) j)) ^ s i) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    hmonom s hs]

/-- Angles $\pi/6, -\pi/6, \pi + \arccos(1/\sqrt{3}), \pi - \arccos(1/\sqrt{3})$ of the
$4$-node nonregular weighted $2$-design on $S^1$. -/
@[expose] def nonregularFourNodeAngles : Fin 4 → ℝ :=
  ![Real.pi / 6, -Real.pi / 6,
    Real.pi + Real.arccos (1 / Real.sqrt 3), Real.pi - Real.arccos (1 / Real.sqrt 3)]

/-- Definitional unfolding of `nonregularFourNodeAngles`. -/
theorem nonregularFourNodeAngles_def :
    nonregularFourNodeAngles =
      ![Real.pi / 6, -Real.pi / 6,
        Real.pi + Real.arccos (1 / Real.sqrt 3), Real.pi - Real.arccos (1 / Real.sqrt 3)] := rfl

/-- Pointwise evaluation of `nonregularFourNodeAngles`. -/
@[grind =]
theorem nonregularFourNodeAngles_apply (j : Fin 4) :
    nonregularFourNodeAngles j =
      ![Real.pi / 6, -Real.pi / 6,
        Real.pi + Real.arccos (1 / Real.sqrt 3), Real.pi - Real.arccos (1 / Real.sqrt 3)] j := rfl

/-- Four unit-circle nodes $z_j = e^{i \theta_j} \in S^1 \subset \mathbb{C}$ of Proposition 3.4. -/
@[expose] def nonregularFourNodePoints (j : Fin 4) : ℂ :=
  Complex.exp (nonregularFourNodeAngles j * Complex.I)

/-- Definitional unfolding of `nonregularFourNodePoints`. -/
theorem nonregularFourNodePoints_def (j : Fin 4) :
    nonregularFourNodePoints j = Complex.exp (nonregularFourNodeAngles j * Complex.I) := rfl

/-- Pointwise evaluation of `nonregularFourNodePoints`. -/
@[grind =]
theorem nonregularFourNodePoints_apply (j : Fin 4) :
    nonregularFourNodePoints j = Complex.exp (nonregularFourNodeAngles j * Complex.I) := rfl

/-- Normalized weights $1/5, 1/5, 3/10, 3/10$ of the $4$-node nonregular weighted $2$-design on
$S^1$. -/
@[expose] def nonregularFourNodeWeights : Fin 4 → ℝ := ![1 / 5, 1 / 5, 3 / 10, 3 / 10]

/-- Definitional unfolding of `nonregularFourNodeWeights`. -/
theorem nonregularFourNodeWeights_def :
    nonregularFourNodeWeights = ![1 / 5, 1 / 5, 3 / 10, 3 / 10] := rfl

/-- Pointwise evaluation of `nonregularFourNodeWeights`. -/
@[grind =]
theorem nonregularFourNodeWeights_apply (j : Fin 4) :
    nonregularFourNodeWeights j = ![1 / 5, 1 / 5, 3 / 10, 3 / 10] j := rfl

/-- **Proposition 3.4(a)**:
the $4$-node configuration `nonregularFourNodePoints` with weights `nonregularFourNodeWeights`
is a weighted spherical $2$-design on $S^1 \subset \mathbb{C}$. -/
theorem isWeightedSphericalDesign_nonregularFourNode :
    IsWeightedSphericalDesign 1 2 nonregularFourNodeWeights nonregularFourNodePoints := by
  have hM : totalMass nonregularFourNodeWeights = 1 := by
    rw [totalMass_def, Fin.sum_univ_four]; simp [nonregularFourNodeWeights]; norm_num
  have hm_pos : ∀ j : Fin 4, 0 < nonregularFourNodeWeights j := fun j ↦ by
    fin_cases j <;> simp [nonregularFourNodeWeights]
  have hz_norm : ∀ j : Fin 4, ‖nonregularFourNodePoints j‖ = 1 := fun j ↦ by
    rw [nonregularFourNodePoints_def]; exact Complex.norm_exp_ofReal_mul_I _
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set β : ℝ := Real.arccos (1 / Real.sqrt 3)
  have hcosβ : Real.cos β = 1 / Real.sqrt 3 := Real.cos_arccos
    (by linarith [show 0 ≤ 1 / Real.sqrt 3 by positivity])
    ((div_le_one hsqrt3_pos).mpr (by nlinarith [Real.sqrt_nonneg 3]))
  have hcos2β : Real.cos (2 * β) = -1 / 3 := by
    rw [Real.cos_two_mul, hcosβ, show (1 / Real.sqrt 3) ^ 2 = 1 / 3 by
      rw [div_pow, one_pow, hsqrt3_sq]]
    linarith
  have hpow_re_im (l : ℕ) (θ : ℝ) :
      ((Complex.exp ((θ : ℂ) * Complex.I) ^ l).re = Real.cos ((l : ℝ) * θ)) ∧
      ((Complex.exp ((θ : ℂ) * Complex.I) ^ l).im = Real.sin ((l : ℝ) * θ)) := by
    rw [← Complex.exp_nat_mul, show (l : ℂ) * ((θ : ℂ) * Complex.I) =
      (((l : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have hsum4 (f : ℝ → ℝ) :
      ∑ j : Fin 4, nonregularFourNodeWeights j * f (nonregularFourNodeAngles j) =
        (1 / 5) * f (Real.pi / 6) + (1 / 5) * f (-Real.pi / 6) +
          (3 / 10) * f (Real.pi + β) + (3 / 10) * f (Real.pi - β) := by
    rw [Fin.sum_univ_four]
    simp only [nonregularFourNodeWeights, nonregularFourNodeAngles, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
    ring
  refine isWeightedSphericalDesign_circle_of_sum_zpow_eq_zero
    (by rw [hM]; exact zero_lt_one) hm_pos hz_norm fun l hl1 hl2 ↦ ?_
  rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re]
    simp_rw [nonregularFourNodePoints_def, Complex.re_ofReal_mul, (hpow_re_im 1 _).1,
      Nat.cast_one, one_mul]
    rw [hsum4 Real.cos, show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg,
      Real.cos_pi_div_six, Real.cos_add, Real.cos_sub, Real.cos_pi, Real.sin_pi, hcosβ]
    field_simp [hsqrt3_pos.ne']; linarith [hsqrt3_sq]
  · rw [Complex.im_sum, Complex.zero_im]
    simp_rw [nonregularFourNodePoints_def, Complex.im_ofReal_mul, (hpow_re_im 1 _).2,
      Nat.cast_one, one_mul]
    rw [hsum4 Real.sin, show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg,
      Real.sin_add, Real.sin_sub, Real.cos_pi, Real.sin_pi]; ring
  · rw [Complex.re_sum, Complex.zero_re]
    simp_rw [nonregularFourNodePoints_def, Complex.re_ofReal_mul, (hpow_re_im 2 _).1,
      Nat.cast_ofNat]
    rw [hsum4 (fun θ ↦ Real.cos (2 * θ)),
      show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring,
      show (2 : ℝ) * (-Real.pi / 6) = -(Real.pi / 3) by ring,
      show (2 : ℝ) * (Real.pi + β) = 2 * β + 2 * Real.pi by ring,
      show (2 : ℝ) * (Real.pi - β) = -(2 * β) + 2 * Real.pi by ring, Real.cos_neg,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three, hcos2β]
    norm_num
  · rw [Complex.im_sum, Complex.zero_im]
    simp_rw [nonregularFourNodePoints_def, Complex.im_ofReal_mul, (hpow_re_im 2 _).2,
      Nat.cast_ofNat]
    rw [hsum4 (fun θ ↦ Real.sin (2 * θ)),
      show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring,
      show (2 : ℝ) * (-Real.pi / 6) = -(Real.pi / 3) by ring,
      show (2 : ℝ) * (Real.pi + β) = 2 * β + 2 * Real.pi by ring,
      show (2 : ℝ) * (Real.pi - β) = -(2 * β) + 2 * Real.pi by ring,
      Real.sin_neg, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg]; ring

/-- **Proposition 3.4(b)**:
`nonregularFourNodePoints` is not orthogonally equivalent (up to permutation) to the regular
quadrilateral `regularPolygon 4`. -/
theorem not_orthogonal_equiv_regularPolygon_nonregularFourNode :
    ¬ ∃ (Q : ℂ ≃ₗᵢ[ℝ] ℂ) (π : Equiv.Perm (Fin 4)),
      ∀ j : Fin 4, nonregularFourNodePoints (π j) = Q (regularPolygon 4 j) := by
  rintro ⟨Q, π, hQ⟩
  have hinner_eq :
      ⟪nonregularFourNodePoints 0, nonregularFourNodePoints 1⟫ =
        ⟪regularPolygon 4 (π.symm 0), regularPolygon 4 (π.symm 1)⟫ := by
    calc ⟪nonregularFourNodePoints 0, nonregularFourNodePoints 1⟫
        = ⟪nonregularFourNodePoints (π (π.symm 0)), nonregularFourNodePoints (π (π.symm 1))⟫ := by
          rw [π.apply_symm_apply, π.apply_symm_apply]
      _ = ⟪Q (regularPolygon 4 (π.symm 0)), Q (regularPolygon 4 (π.symm 1))⟫ := by
          rw [hQ (π.symm 0), hQ (π.symm 1)]
      _ = ⟪regularPolygon 4 (π.symm 0), regularPolygon 4 (π.symm 1)⟫ := Q.inner_map_map _ _
  have h_nonreg : ⟪nonregularFourNodePoints 0, nonregularFourNodePoints 1⟫ = 1 / 2 := by
    rw [Complex.inner, nonregularFourNodePoints_def, nonregularFourNodePoints_def]
    simp only [nonregularFourNodeAngles, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hreg_val (a : Fin 4) :
      regularPolygon 4 a = Complex.exp (((2 * Real.pi * (a : ℝ) / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [regularPolygon_def]; push_cast; rfl
  have h_reg (a b : Fin 4) : ⟪regularPolygon 4 a, regularPolygon 4 b⟫ ∈ ({1, 0, -1} : Set ℝ) := by
    rw [Complex.inner, hreg_val a, hreg_val b, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_neg, sub_neg_eq_add,
      show Real.cos (2 * Real.pi * (b : ℝ) / 4) * Real.cos (2 * Real.pi * (a : ℝ) / 4) +
          Real.sin (2 * Real.pi * (b : ℝ) / 4) * Real.sin (2 * Real.pi * (a : ℝ) / 4) =
          Real.cos (((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) : ℝ) * (Real.pi / 2)) by
        rw [← Real.cos_sub]; congr 1; push_cast; ring]
    have hcos_val (k : ℤ) : Real.cos ((k : ℝ) * (Real.pi / 2)) ∈ ({1, 0, -1} : Set ℝ) := by
      rw [← Int.emod_add_mul_ediv k 4, Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_mul,
        show (4 : ℝ) * ((k / 4 : ℤ) : ℝ) * (Real.pi / 2) =
          ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
      rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
        rw [h]
      · simp
      · simp
      · rw [Int.cast_ofNat, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]; simp
      · rw [Int.cast_ofNat, show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
          Real.cos_add]; simp
    simpa [Int.cast_sub, Int.cast_natCast] using hcos_val (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))
  have hmem := h_reg (π.symm 0) (π.symm 1)
  rw [← hinner_eq, h_nonreg] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; norm_num at hmem

/-- **Proposition 3.4(c)**:
the $4$-node weighted spherical $2$-design `(nonregularFourNodeWeights, nonregularFourNodePoints)`
is $2$-indecomposable (`IsKIndecomposableDesign`). -/
theorem isKIndecomposableDesign_nonregularFourNode :
    IsKIndecomposableDesign 1 2 nonregularFourNodeWeights nonregularFourNodePoints := by
  rw [isKIndecomposableDesign_iff]
  refine ⟨isWeightedSphericalDesign_nonregularFourNode, fun hdec ↦ ?_⟩
  rcases hdec with ⟨_, S, _, _, hS, hSc⟩
  have := card_ge_succ_of_isWeightedSphericalDesign_circle Complex.finrank_real_complex hS
  have := card_ge_succ_of_isWeightedSphericalDesign_circle Complex.finrank_real_complex hSc
  have hpart : (Finset.univ \ S : Finset (Fin 4)).card + S.card = 4 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

end NonregularFourNodeDesign

/-! ### 2. Fixed-support weight polytope and barycentric dimension (Proposition 3.5) -/

section FixedSupportWeightPolytope

private lemma finset_biSup_eq_sup {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (a : ℕ) (s : Finset ℕ) (F : ℕ → Submodule ℝ M) :
    (⨆ l ∈ insert a s, F l : Submodule ℝ M) = F a ⊔ (⨆ l ∈ s, F l : Submodule ℝ M) := by
  refine le_antisymm (iSup₂_le fun l hl ↦ ?_) (sup_le
    (le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl)
    (iSup₂_le fun l hl ↦ le_iSup₂_of_le l (Finset.mem_insert_of_mem hl) le_rfl))
  rcases Finset.mem_insert.mp hl with rfl | hls
  exacts [le_sup_left, le_sup_of_le_right (le_iSup₂_of_le l hls le_rfl)]

private lemma finset_biSup_induction {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (s : Finset ℕ) (F : ℕ → Submodule ℝ M) (P : M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hmem : ∀ l ∈ s, ∀ x ∈ F l, P x) :
    ∀ x ∈ (⨆ l ∈ s, F l : Submodule ℝ M), P x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx; simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    subst hx; exact h0
  | @insert a s _ ih =>
    rw [finset_biSup_eq_sup]; intro x hx; rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    exact hadd y z (hmem a (Finset.mem_insert_self a s) y hy)
      (ih (fun l hl ↦ hmem l (Finset.mem_insert_of_mem hl)) z hz)

private lemma nat_le_iSup_induction {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (F : ℕ → Submodule ℝ M) (P : M → Prop)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmem : ∀ l ≤ k, ∀ x ∈ F l, P x) :
    ∀ x ∈ (⨆ l ≤ k, F l : Submodule ℝ M), P x := by
  induction k with
  | zero =>
    rw [show (⨆ l ≤ 0, F l : Submodule ℝ M) = F 0 from le_antisymm
      (iSup₂_le fun l hl ↦ by rcases Nat.le_zero.mp hl with rfl; exact le_rfl)
      (le_iSup₂_of_le 0 le_rfl le_rfl)]
    exact hmem 0 le_rfl
  | succ k ih =>
    have heq : (⨆ l ≤ k + 1, F l : Submodule ℝ M) =
        (⨆ l ≤ k, F l : Submodule ℝ M) ⊔ F (k + 1) :=
      le_antisymm (iSup₂_le fun l hl ↦ by
        rcases Nat.le_succ_iff.mp hl with hlk | rfl
        exacts [le_sup_of_le_left (le_iSup₂_of_le l hlk le_rfl), le_sup_right])
        (sup_le (iSup₂_le fun l hl ↦ le_iSup₂_of_le l (Nat.le_succ_of_le hl) le_rfl)
          (le_iSup₂_of_le (k + 1) le_rfl le_rfl))
    rw [heq]; intro x hx; rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    exact hadd y z (ih (fun l hl ↦ hmem l (Nat.le_succ_of_le hl)) y hy) (hmem (k + 1) le_rfl z hz)

/-- Finite-dimensional real vector space of nonconstant spherical harmonics of degrees
$1, \dots, k$ on the unit sphere $S_1(\mathbb{R}^d)$. -/
@[expose] def nonconstantSphericalHarmonicSubmodule (d k : ℕ) :
    Submodule ℝ C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
  ⨆ l ∈ Finset.Icc 1 k, MvPolynomial.sphericalHarmonicSubmodule (Fin d) l

/-- Definitional unfolding of `nonconstantSphericalHarmonicSubmodule`. -/
theorem nonconstantSphericalHarmonicSubmodule_def (d k : ℕ) :
    nonconstantSphericalHarmonicSubmodule d k =
      ⨆ l ∈ Finset.Icc 1 k, MvPolynomial.sphericalHarmonicSubmodule (Fin d) l := rfl

/-- Finite-dimensionality of `nonconstantSphericalHarmonicSubmodule d k`. -/
scoped instance instFiniteDimensionalNonconstantSphericalHarmonicSubmodule (d k : ℕ) :
    FiniteDimensional ℝ (nonconstantSphericalHarmonicSubmodule d k) := by
  classical
  rw [nonconstantSphericalHarmonicSubmodule_def]
  suffices ∀ s : Finset ℕ,
      FiniteDimensional ℝ (⨆ l ∈ s, MvPolynomial.sphericalHarmonicSubmodule (Fin d) l :
        Submodule ℝ C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) from this (Finset.Icc 1 k)
  intro s; induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ l ∈ (∅ : Finset ℕ), MvPolynomial.sphericalHarmonicSubmodule (Fin d) l :
      Submodule ℝ C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) = ⊥ by simp]
    infer_instance
  | @insert a s _ ih =>
    rw [finset_biSup_eq_sup]; have := ih; exact Submodule.finiteDimensional_sup _ _

open scoped Papers.arxiv_2610_04136

/-- Dimension $L = \dim_{\mathbb{R}} \bigoplus_{\ell=1}^k \mathcal{Y}_\ell(\mathbb{R}^d)$ of the
nonconstant spherical harmonics of degrees $1, \dots, k$. -/
@[expose] def nonconstantSphericalHarmonicDim (d k : ℕ) : ℕ :=
  Module.finrank ℝ (nonconstantSphericalHarmonicSubmodule d k)

/-- Chosen real basis $Y_1, \dots, Y_L$ of `nonconstantSphericalHarmonicSubmodule d k`. -/
@[expose] def nonconstantSphericalHarmonicBasis (d k : ℕ) :
    Module.Basis (Fin (nonconstantSphericalHarmonicDim d k)) ℝ
      (nonconstantSphericalHarmonicSubmodule d k) :=
  Module.finBasis ℝ (nonconstantSphericalHarmonicSubmodule d k)

/-- Harmonic lift $\Phi_k : S_R(\mathbb{R}^d) \to \mathbb{R}^L$, recording the values at $R^{-1}
x \in S_1(\mathbb{R}^d)$
of the chosen basis $Y_1, \dots, Y_L$ of nonconstant spherical harmonics of degrees $1, \dots, k$.
-/
@[expose] def harmonicLift {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) R) :
    Fin (nonconstantSphericalHarmonicDim d k) → ℝ :=
  fun a ↦ ((nonconstantSphericalHarmonicBasis d k a :
    C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ((sphereRadiusHomeomorph hR).symm x))

/-- Definitional unfolding of `harmonicLift`. -/
theorem harmonicLift_def {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) R) :
    harmonicLift hR k x = fun a ↦ ((nonconstantSphericalHarmonicBasis d k a :
      C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ((sphereRadiusHomeomorph hR).symm x)) := rfl

/-- Pointwise evaluation of `harmonicLift`. -/
@[grind =]
theorem harmonicLift_apply {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) R)
    (a : Fin (nonconstantSphericalHarmonicDim d k)) :
    harmonicLift hR k x a = ((nonconstantSphericalHarmonicBasis d k a :
      C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ((sphereRadiusHomeomorph hR).symm x)) := rfl

/-- $L \times N$ harmonic moment matrix $B_{a,i} = Y_a(R^{-1} q_i)$ whose $i$th column is
$\Phi_k(q_i)$ when
$\|q_i\| = R > 0$. -/
@[expose] def momentMatrix {d N : ℕ} (R : ℝ) (k : ℕ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (nonconstantSphericalHarmonicDim d k)) (Fin N) ℝ :=
  Matrix.of fun a i ↦ if h : 0 < R ∧ ‖q i‖ = R then
    harmonicLift h.1 k ⟨q i, mem_sphere_zero_iff_norm.mpr h.2⟩ a else 0

/-- Definitional unfolding of `momentMatrix`. -/
theorem momentMatrix_def {d N : ℕ} (R : ℝ) (k : ℕ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    momentMatrix R k q = Matrix.of fun a i ↦ if h : 0 < R ∧ ‖q i‖ = R then
      harmonicLift h.1 k ⟨q i, mem_sphere_zero_iff_norm.mpr h.2⟩ a else 0 := rfl

/-- Entry evaluation of `momentMatrix` on points of $S_R(\mathbb{R}^d)$ ($R > 0$). -/
@[simp, grind =]
theorem momentMatrix_apply_of_norm_eq {d N : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : ∀ i : Fin N, ‖q i‖ = R)
    (a : Fin (nonconstantSphericalHarmonicDim d k)) (i : Fin N) :
    momentMatrix R k q a i = harmonicLift hR k ⟨q i, mem_sphere_zero_iff_norm.mpr (hq i)⟩ a := by
  rw [momentMatrix_def, Matrix.of_apply]; split_ifs with h
  exacts [rfl, absurd ⟨hR, hq i⟩ h]

/-- $(L + 1) \times N$ augmented moment matrix $C$
obtained by prepending the all-ones row $(1, \dots, 1)$ above `momentMatrix R k q`. -/
@[expose] def augmentedMomentMatrix {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (nonconstantSphericalHarmonicDim d k + 1)) (Fin N) ℝ :=
  Matrix.of fun r i ↦ Fin.cases (1 : ℝ) (fun a ↦ momentMatrix R k q a i) r

/-- Definitional unfolding of `augmentedMomentMatrix`. -/
theorem augmentedMomentMatrix_def {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    augmentedMomentMatrix R k q =
      Matrix.of fun r i ↦ Fin.cases (1 : ℝ) (fun a ↦ momentMatrix R k q a i) r := rfl

/-- Top row of `augmentedMomentMatrix`. -/
@[simp, grind =]
theorem augmentedMomentMatrix_zero {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    augmentedMomentMatrix R k q 0 i = 1 := rfl

/-- Lower rows of `augmentedMomentMatrix`. -/
@[simp, grind =]
theorem augmentedMomentMatrix_succ {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin (nonconstantSphericalHarmonicDim d k))
    (i : Fin N) :
    augmentedMomentMatrix R k q a.succ i = momentMatrix R k q a i := rfl

/-- Closed normalized weight polytope $\overline{\mathcal{W}}_k(X)$ on a fixed support
$q : \mathrm{Fin}\, N \to \mathbb{R}^d$. -/
@[expose] def closedWeightPolytope {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : Set (Fin N → ℝ) :=
  {p : Fin N → ℝ | (∀ i : Fin N, 0 ≤ p i) ∧ totalMass p = 1 ∧ (momentMatrix R k q).mulVec p = 0}

/-- Definitional unfolding of `closedWeightPolytope`. -/
theorem closedWeightPolytope_def {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    closedWeightPolytope R k q =
      {p : Fin N → ℝ |
        (∀ i : Fin N, 0 ≤ p i) ∧ totalMass p = 1 ∧ (momentMatrix R k q).mulVec p = 0} := rfl

/-- Membership characterization for `closedWeightPolytope`. -/
@[grind =]
theorem mem_closedWeightPolytope_iff {d N : ℕ} {R : ℝ} {k : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {p : Fin N → ℝ} :
    p ∈ closedWeightPolytope R k q ↔
      (∀ i : Fin N, 0 ≤ p i) ∧ totalMass p = 1 ∧ (momentMatrix R k q).mulVec p = 0 := Iff.rfl

/-- Positive normalized weight set
$\mathcal{W}_k(X) = \overline{\mathcal{W}}_k(X) \cap \mathbb{R}_{>0}^N$. -/
@[expose] def positiveWeightSet {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : Set (Fin N → ℝ) :=
  closedWeightPolytope R k q ∩ {p : Fin N → ℝ | ∀ i : Fin N, 0 < p i}

/-- Definitional unfolding of `positiveWeightSet`. -/
theorem positiveWeightSet_def {d N : ℕ} (R : ℝ) (k : ℕ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    positiveWeightSet R k q =
      closedWeightPolytope R k q ∩ {p : Fin N → ℝ | ∀ i : Fin N, 0 < p i} := rfl

/-- Membership characterization for `positiveWeightSet`. -/
@[grind =]
theorem mem_positiveWeightSet_iff_linear {d N : ℕ} {R : ℝ} {k : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {p : Fin N → ℝ} :
    p ∈ positiveWeightSet R k q ↔
      (∀ i : Fin N, 0 < p i) ∧ totalMass p = 1 ∧ (momentMatrix R k q).mulVec p = 0 := by
  rw [positiveWeightSet_def, Set.mem_inter_iff, mem_closedWeightPolytope_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, h1, h2⟩, hpos⟩ ↦ ⟨hpos, h1, h2⟩,
    fun ⟨hpos, h1, h2⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, h1, h2⟩, hpos⟩⟩

private lemma integral_sphericalHarmonic_eq_zero_of_pos
    {d l : ℕ} (hl : 1 ≤ l) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) l) :
    ∫ u, Y u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨P, hP, rfl⟩
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨MvPolynomial.isHomogeneous_one (Fin d) ℝ, by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩
  simpa using MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
    hP h1 (by omega : l ≠ 0)

private lemma totalDegree_aeval_le_of_le_one {r d : ℕ}
    (ℓ : Fin r → MvPolynomial (Fin d) ℝ) (hℓ : ∀ j : Fin r, (ℓ j).totalDegree ≤ 1)
    (P : MvPolynomial (Fin r) ℝ) :
    (MvPolynomial.aeval ℓ P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  calc (MvPolynomial.C (P.coeff s) * ∏ j ∈ s.support, (ℓ j) ^ s j).totalDegree
      ≤ (MvPolynomial.C (P.coeff s)).totalDegree +
          (∏ j ∈ s.support, (ℓ j) ^ s j).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ j ∈ s.support, ((ℓ j) ^ s j).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 0
    _ ≤ ∑ j ∈ s.support, s j * (ℓ j).totalDegree := by
        rw [zero_add]; exact Finset.sum_le_sum fun j _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ j ∈ s.support, s j :=
        Finset.sum_le_sum fun j _ ↦ (Nat.mul_le_mul_left _ (hℓ j)).trans (mul_one _).le
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

private lemma isHomogeneous_eval_smul {d l : ℕ} {H : MvPolynomial (Fin d) ℝ}
    (hH : H.IsHomogeneous l) (c : ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval (c • x) H = c ^ l * MvPolynomial.eval x H := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ i : Fin d, s i = l := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hH (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- **Proposition 3.5(a)**:
on a support $q : \mathrm{Fin}\, N \to S_R(\mathbb{R}^d)$ ($R > 0$), a weight vector
$p : \mathrm{Fin}\, N \to \mathbb{R}$ belongs to `positiveWeightSet R k q` if and only if
$(q, p)$ is a weighted spherical $k$-design with total mass $1$. -/
theorem mem_positiveWeightSet_iff {d N : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : ∀ i : Fin N, ‖q i‖ = R)
    (p : Fin N → ℝ) :
    p ∈ positiveWeightSet R k q ↔ IsWeightedSphericalDesign R k p q ∧ totalMass p = 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · suffices ∀ p' : Fin N → ℝ, totalMass p' = 1 → False from
      ⟨fun hp ↦ False.elim (this p (mem_positiveWeightSet_iff_linear.mp hp).2.1),
        fun hp ↦ False.elim (this p hp.2)⟩
    intro p' hp1; rcases eq_or_ne N 0 with rfl | hN0
    · rw [totalMass_def, Finset.univ_eq_empty, Finset.sum_empty] at hp1; norm_num at hp1
    · have h0 := hq ⟨0, Nat.pos_of_ne_zero hN0⟩
      rw [Subsingleton.elim (q _) 0, norm_zero] at h0; linarith
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let uPt (i : Fin N) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      (sphereRadiusHomeomorph hR).symm ⟨q i, mem_sphere_zero_iff_norm.mpr (hq i)⟩
    have huPt_val (i : Fin N) : R • (uPt i : EuclideanSpace ℝ (Fin d)) = q i := by
      dsimp only [uPt]; rw [coe_sphereRadiusHomeomorph_symm_apply, smul_inv_smul₀ hR.ne']
    rw [mem_positiveWeightSet_iff_linear, isWeightedSphericalDesign_iff]
    have hmat_iff (hp1 : totalMass p = 1) :
        (momentMatrix R k q).mulVec p = 0 ↔
          ∀ Y ∈ nonconstantSphericalHarmonicSubmodule d k, ∑ i : Fin N, p i * Y (uPt i) = 0 := by
      constructor
      · intro hmul Y hY
        have hY_val : (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) =
            ∑ a : Fin (nonconstantSphericalHarmonicDim d k),
              (nonconstantSphericalHarmonicBasis d k).repr ⟨Y, hY⟩ a •
                (nonconstantSphericalHarmonicBasis d k a :
                  C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) := by
          simpa only [Submodule.coe_sum, SetLike.val_smul] using
            congrArg Subtype.val ((nonconstantSphericalHarmonicBasis d k).sum_repr ⟨Y, hY⟩).symm
        rw [hY_val]; simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
        have hswap :
            ∑ i : Fin N, p i * ∑ a : Fin (nonconstantSphericalHarmonicDim d k),
                (nonconstantSphericalHarmonicBasis d k).repr ⟨Y, hY⟩ a *
                  (nonconstantSphericalHarmonicBasis d k a :
                    C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (uPt i) =
              ∑ a : Fin (nonconstantSphericalHarmonicDim d k),
                (nonconstantSphericalHarmonicBasis d k).repr ⟨Y, hY⟩ a *
                  ((momentMatrix R k q).mulVec p a) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [momentMatrix_apply_of_norm_eq hR k hq a i, harmonicLift_apply]
          change p i * ((nonconstantSphericalHarmonicBasis d k).repr ⟨Y, hY⟩ a *
              (nonconstantSphericalHarmonicBasis d k a :
                C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (uPt i)) =
            (nonconstantSphericalHarmonicBasis d k).repr ⟨Y, hY⟩ a *
              ((nonconstantSphericalHarmonicBasis d k a :
                C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (uPt i) * p i)
          ring
        rw [hswap]; simp [hmul]
      · intro hall; ext a; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← hall _ (nonconstantSphericalHarmonicBasis d k a).2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [momentMatrix_apply_of_norm_eq hR k hq a i, harmonicLift_apply, mul_comm]
    constructor
    · rintro ⟨hp_pos, hp1, hmul⟩; have hall := (hmat_iff hp1).mp hmul
      refine ⟨⟨hR, by rw [hp1]; exact zero_lt_one, hp_pos, hq, fun r L P hP ↦ ?_⟩, hp1⟩
      rw [hp1, inv_one, one_mul]
      let ℓ : Fin r → MvPolynomial (Fin d) ℝ :=
        fun j ↦ ∑ a : Fin d, MvPolynomial.C (L j (EuclideanSpace.single a 1)) * MvPolynomial.X a
      let Q₁ : MvPolynomial (Fin d) ℝ := MvPolynomial.aeval ℓ P
      let Q : MvPolynomial (Fin d) ℝ :=
        MvPolynomial.aeval (fun a : Fin d ↦ MvPolynomial.C R * MvPolynomial.X a) Q₁
      have hℓ_deg (j : Fin r) : (ℓ j).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦
          (MvPolynomial.totalDegree_mul _ _).trans
            (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega))
      have hQ_deg : Q.totalDegree ≤ k :=
        (totalDegree_aeval_le_of_le_one _ (fun a ↦ (MvPolynomial.totalDegree_mul _ _).trans
          (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega))
          Q₁).trans ((totalDegree_aeval_le_of_le_one ℓ hℓ_deg P).trans hP)
      have hQ_eval (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
          MvPolynomial.sphereEval Q u =
            MvPolynomial.eval (fun j ↦ L j (R • (u : EuclideanSpace ℝ (Fin d)))) P := by
        rw [MvPolynomial.sphereEval_apply]; dsimp only [Q, Q₁]
        have hstep1 (G : MvPolynomial (Fin d) ℝ) :
            MvPolynomial.eval (u : EuclideanSpace ℝ (Fin d))
              (MvPolynomial.aeval (fun a : Fin d ↦ MvPolynomial.C R * MvPolynomial.X a) G) =
              MvPolynomial.eval (R • (u : EuclideanSpace ℝ (Fin d))) G := by
          induction G using MvPolynomial.induction_on with
          | C c => simp
          | add g₁ g₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | mul_X g a ih =>
            simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_C, MvPolynomial.eval_X,
              ih, PiLp.smul_apply, smul_eq_mul]
        have hℓ_eval (j : Fin r) :
            MvPolynomial.eval (R • (u : EuclideanSpace ℝ (Fin d))) (ℓ j) =
              L j (R • (u : EuclideanSpace ℝ (Fin d))) := by
          dsimp only [ℓ]; simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          have hx_decomp : R • (u : EuclideanSpace ℝ (Fin d)) =
              ∑ a : Fin d,
                (R • (u : EuclideanSpace ℝ (Fin d))) a • EuclideanSpace.single a (1 : ℝ) := by
            ext b; simp [PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
          conv_rhs => rw [hx_decomp, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
        have hstep2 (P' : MvPolynomial (Fin r) ℝ) :
            MvPolynomial.eval (R • (u : EuclideanSpace ℝ (Fin d))) (MvPolynomial.aeval ℓ P') =
              MvPolynomial.eval (fun j ↦ L j (R • (u : EuclideanSpace ℝ (Fin d)))) P' := by
          induction P' using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | mul_X p j ih =>
            simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih, hℓ_eval j]
        rw [hstep1 Q₁, hstep2 P]
      have hL_i (i : Fin N) :
          MvPolynomial.eval (fun j ↦ L j (q i)) P = MvPolynomial.sphereEval Q (uPt i) := by
        rw [← huPt_val i, hQ_eval (uPt i)]
      simp_rw [hL_i, ← hQ_eval]
      refine nat_le_iSup_induction k (MvPolynomial.sphericalHarmonicSubmodule (Fin d))
        (fun Y ↦ ∑ i : Fin N, p i * Y (uPt i) =
          ∫ u, Y u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
        (fun Y₁ Y₂ ih₁ ih₂ ↦ ?_) (fun l hlk Y hY ↦ ?_) (MvPolynomial.sphereEval Q)
        (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hQ_deg)
      · simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂]
        rw [MeasureTheory.integral_add
          (Y₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Y₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      · rcases Nat.eq_zero_or_pos l with rfl | hl1
        · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨H, hH, rfl⟩
          have hH_const (x : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval x H = H.coeff 0 := by
            have heval0 :=
              isHomogeneous_eval_smul (MvPolynomial.mem_harmonicSubmodule_iff.mp hH).1 0 x
            rw [zero_smul, pow_zero, one_mul, MvPolynomial.eval_zero] at heval0; exact heval0.symm
          simp only [MvPolynomial.sphereEval_apply, hH_const, integral_const, probReal_univ,
            one_smul]
          rw [← Finset.sum_mul, ← totalMass_def, hp1, one_mul]
        · rw [hall Y (Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem
              (Finset.mem_Icc.mpr ⟨hl1, hlk⟩) hY)),
            integral_sphericalHarmonic_eq_zero_of_pos hl1 hY]
    · rintro ⟨⟨_, _, hp_pos, _, hquad⟩, hp1⟩
      refine ⟨hp_pos, hp1, (hmat_iff hp1).mpr fun Y hY ↦ ?_⟩
      rw [nonconstantSphericalHarmonicSubmodule_def] at hY
      refine finset_biSup_induction (Finset.Icc 1 k)
        (MvPolynomial.sphericalHarmonicSubmodule (Fin d))
        (fun Y ↦ ∑ i : Fin N, p i * Y (uPt i) = 0) (by simp)
        (fun Y₁ Y₂ ih₁ ih₂ ↦ by simp only [ContinuousMap.add_apply, mul_add,
          Finset.sum_add_distrib, ih₁, ih₂, add_zero])
        (fun l hl_icc Y hY ↦ ?_) Y hY
      rw [Finset.mem_Icc] at hl_icc
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨H, hH, hHY⟩
      have hH_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hH).1
      have hq_H := hquad d (fun a ↦ (EuclideanSpace.proj a).toLinearMap) H
        (hH_hom.totalDegree_le.trans hl_icc.2)
      beta_reduce at hq_H; rw [hp1, inv_one, one_mul] at hq_H
      have hscale (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
          MvPolynomial.eval (R • (u : EuclideanSpace ℝ (Fin d))) H =
            R ^ l * MvPolynomial.sphereEval H u := by
        rw [MvPolynomial.sphereEval_apply]
        exact isHomogeneous_eval_smul hH_hom R (u : EuclideanSpace ℝ (Fin d))
      have hscale_i (i : Fin N) : MvPolynomial.eval (q i) H = R ^ l * Y (uPt i) := by
        rw [← huPt_val i, hscale (uPt i), hHY]
      have hproj_id (x : EuclideanSpace ℝ (Fin d)) :
          (fun a : Fin d ↦ (EuclideanSpace.proj a).toLinearMap x) = x := by ext a; rfl
      simp only [hproj_id, hscale_i, hscale, MeasureTheory.integral_const_mul, hHY,
        integral_sphericalHarmonic_eq_zero_of_pos hl_icc.1 hY, mul_zero] at hq_H
      have hq_H' : R ^ l * ∑ i : Fin N, p i * Y (uPt i) = 0 := by
        rw [← hq_H, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact (mul_eq_zero.mp hq_H').resolve_left (pow_ne_zero l hR.ne')

/-- **Proposition 3.5(b1)**:
the closed normalized weight polytope `closedWeightPolytope R k q` is convex. -/
theorem convex_closedWeightPolytope {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (closedWeightPolytope R k q) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab; rw [mem_closedWeightPolytope_iff] at hp₁ hp₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp₁.1 i)) (mul_nonneg hb (hp₂.1 i)), ?_, ?_⟩
  · rw [totalMass_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← totalMass_def, hp₁.2.1, hp₂.2.1, mul_one, hab]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp₁.2.2, hp₂.2.2,
      smul_zero, smul_zero, add_zero]

/-- **Proposition 3.5(b2)**:
the closed normalized weight polytope `closedWeightPolytope R k q` is compact. -/
theorem isCompact_closedWeightPolytope {d N : ℕ} (R : ℝ) (k : ℕ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCompact (closedWeightPolytope R k q) := by
  have hclosed : IsClosed (closedWeightPolytope R k q) := by
    have heq : closedWeightPolytope R k q = (⋂ i : Fin N, {p : Fin N → ℝ | 0 ≤ p i}) ∩
        {p : Fin N → ℝ | totalMass p = 1} ∩
        {p : Fin N → ℝ | (momentMatrix R k q).mulVec p = 0} := by
      ext p; simp [closedWeightPolytope_def, and_assoc]
    have hcont_mass : Continuous (fun p : Fin N → ℝ ↦ totalMass p) := by
      simp_rw [totalMass_def]; exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
    rw [heq]
    exact ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq hcont_mass continuous_const)).inter
      (isClosed_eq
        (Matrix.mulVecLin (momentMatrix R k q)).continuous_of_finiteDimensional continuous_const)
  have hsub : closedWeightPolytope R k q ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := by
    intro p hp; rw [mem_closedWeightPolytope_iff] at hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_of_nonneg (hp.1 i), ← hp.2.1, totalMass_def]
    exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin N → ℝ) 1) hclosed hsub

/-- **Proposition 3.5(c)**:
whenever the positive normalized weight set $\mathcal{W}_k(X)$ (`positiveWeightSet R k q`) on
$q : \mathrm{Fin}\, N \to S_R(\mathbb{R}^d)$ ($R > 0$) is nonempty, its affine dimension equals
$N - \mathrm{rank}\, C$, where $C$ is the $(L + 1) \times N$ augmented moment matrix
(`augmentedMomentMatrix R k q`). -/
theorem finrank_vectorSpan_positiveWeightSet {d N : ℕ} {R : ℝ} (hR : 0 < R) {k : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : ∀ i : Fin N, ‖q i‖ = R)
    (hne : (positiveWeightSet R k q).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (positiveWeightSet R k q)) =
      N - (augmentedMomentMatrix R k q).rank := by
  let C := augmentedMomentMatrix R k q
  let rhs : Fin (nonconstantSphericalHarmonicDim d k + 1) → ℝ := Fin.cases 1 (fun _ ↦ 0)
  have hC_iff (p : Fin N → ℝ) :
      C.mulVec p = rhs ↔ totalMass p = 1 ∧ (momentMatrix R k q).mulVec p = 0 :=
    ⟨fun hCp ↦ ⟨by simpa [C, rhs, Matrix.mulVec, dotProduct, totalMass_def] using congrFun hCp 0,
        by ext a; simpa [C, rhs, Matrix.mulVec, dotProduct] using congrFun hCp a.succ⟩,
      fun ⟨hmass, hmat⟩ ↦ by
        ext r; refine Fin.cases ?_ (fun a ↦ ?_) r
        · simpa [C, rhs, Matrix.mulVec, dotProduct, totalMass_def] using hmass
        · simpa [C, rhs, Matrix.mulVec, dotProduct] using congrFun hmat a⟩
  let K : Submodule ℝ (Fin N → ℝ) := LinearMap.ker (Matrix.mulVecLin C)
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀_des := (mem_positiveWeightSet_iff hR k hq p₀).mp hp₀
  have hN_pos : 0 < N := by
    have hM : 0 < totalMass p₀ := (isWeightedSphericalDesign_iff.mp hp₀_des.1).2.1
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp [totalMass_def] at hM
  have hp₀' := mem_positiveWeightSet_iff_linear.mp hp₀
  have hCp₀ : C.mulVec p₀ = rhs := (hC_iff p₀).mpr hp₀'.2
  have hspan_eq : vectorSpan ℝ (positiveWeightSet R k q) = K := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]; rintro u ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      change C.mulVec (p₁ - p₂) = 0
      rw [Matrix.mulVec_sub, (hC_iff p₁).mpr (mem_positiveWeightSet_iff_linear.mp hp₁).2,
        (hC_iff p₂).mpr (mem_positiveWeightSet_iff_linear.mp hp₂).2, sub_self]
    · intro u hu; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
      have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      let δ : ℝ := Finset.inf' Finset.univ hN_ne p₀
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hN_ne).mpr fun i _ ↦ hp₀'.1 i
      let M : ℝ := ‖u‖ + 1; have hM_pos : 0 < M := by positivity
      let t : ℝ := δ / (2 * M); have ht_pos : 0 < t := by positivity
      let p₁ : Fin N → ℝ := p₀ + t • u
      have hp₁_mem : p₁ ∈ positiveWeightSet R k q := by
        rw [mem_positiveWeightSet_iff_linear]
        refine ⟨fun i ↦ ?_, (hC_iff p₁).mp ?_⟩
        · dsimp only [p₁]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hle_δ : δ ≤ p₀ i := Finset.inf'_le p₀ (Finset.mem_univ i)
          have hle_M : |u i| ≤ M := by
            have := norm_le_pi_norm u i; rw [Real.norm_eq_abs] at this; dsimp only [M]; linarith
          have hbound : t * |u i| ≤ δ / 2 := calc
            δ / (2 * M) * |u i| ≤ δ / (2 * M) * M :=
              mul_le_mul_of_nonneg_left hle_M (by positivity)
            _ = δ / 2 := by field_simp [hM_pos.ne']
          have := neg_abs_le (u i); nlinarith
        · dsimp only [p₁]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hCp₀, hu, smul_zero, add_zero]
      have hu_mem := (vectorSpan ℝ (positiveWeightSet R k q)).smul_mem t⁻¹
        (by simpa [p₁, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hp₁_mem hp₀)
      rwa [inv_smul_smul₀ ht_pos.ne'] at hu_mem
  rw [hspan_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin C)
  rw [Module.finrank_pi, Fintype.card_fin] at hrk
  change C.rank + Module.finrank ℝ K = N at hrk; change Module.finrank ℝ K = N - C.rank; omega

end FixedSupportWeightPolytope

end Papers.arxiv_2610_04136
