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

import Papers.arxiv_2610_04136.DesignAtoms

/-!
# Weighted Spherical Design Scaling and Simplex Criterion

Strength monotonicity, positive radial rescaling, and the equal-weight regular $d$-simplex
pairwise-inner-product criterion for weighted spherical designs for `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski):

1. **Strength monotonicity (`IsWeightedSphericalDesign.of_le`)**: every weighted spherical
   $k$-design is also a weighted spherical $k'$-design for every $k' \le k$.
2. **Radial scaling (`isWeightedSphericalDesign_smul_radius`)**: scaling a unit-sphere weighted
   spherical $k$-design on $S_1(V)$ by $R > 0$ yields a weighted spherical $k$-design on
   $S_R(V)$.
3. **Regular $d$-simplex $2$-design criterion (`isWeightedSphericalDesign_of_simplexInner`)**:
   any $d + 1$ points on $S_R(V)$ ($d = \dim V \ge 2$, $R > 0$) with pairwise inner products
   $\langle q_i, q_j \rangle = -R^2 / d$ ($i \ne j$) form an equal-weight spherical $2$-design.

## Main declarations

* `Papers.arxiv_2610_04136.IsWeightedSphericalDesign.of_le`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_smul_radius`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_of_simplexInner`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{def:weighted-spherical-k-design}`,
  `\label{subsec:polygonal-platonic-higher-dimensional}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Metric Finset TauCeti
open _root_.Dynamics
open Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace

/-! ### 1. Strength monotonicity and radial scaling of weighted spherical designs -/

section DesignStrengthAndScaling

/-- A weighted spherical $k$-design is also a weighted spherical $k'$-design for every
$k' \le k$. -/
theorem IsWeightedSphericalDesign.of_le {N k' k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) (h : k' ≤ k) :
    IsWeightedSphericalDesign R k' m q := by
  rw [isWeightedSphericalDesign_iff] at hdes ⊢
  rcases hdes with ⟨hR, hM, hm, hq, hquad⟩
  exact ⟨hR, hM, hm, hq, fun r L P hP ↦ hquad r L P (hP.trans h)⟩

/-- Scaling a unit-sphere weighted spherical $k$-design by $R > 0$ produces a weighted spherical
$k$-design on $S_R(V)$. -/
theorem isWeightedSphericalDesign_smul_radius {N k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign 1 k m q) {R : ℝ} (hR : 0 < R) :
    IsWeightedSphericalDesign R k m (fun i : Fin N ↦ R • q i) := by
  rw [isWeightedSphericalDesign_iff] at hdes ⊢
  rcases hdes with ⟨_, hM, hm, hq, hquad⟩
  refine ⟨hR, hM, hm, fun i ↦ ?_, fun r L P hP ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hR.le, hq i, mul_one]
  · let L' : Fin r → (V →ₗ[ℝ] ℝ) := fun j ↦ R • L j
    have hL'_q (i : Fin N) : (fun j ↦ L j (R • q i)) = fun j ↦ L' j (q i) := funext fun j ↦ by
      dsimp only [L']; rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have hL'_u (u : sphere (0 : V) 1) :
        (fun j ↦ L j (R • (u : V))) = fun j ↦ L' j ((1 : ℝ) • (u : V)) := funext fun j ↦ by
      dsimp only [L']; rw [LinearMap.smul_apply, map_smul, one_smul, smul_eq_mul]
    simp_rw [hL'_q, hL'_u]; exact hquad r L' P hP

/-- Any $d + 1$ points $q : \mathrm{Fin}\,(d + 1) \to V$ ($d = \dim V \ge 2$) on $S_R(V)$
($R > 0$) with pairwise inner products $\langle q_i, q_j \rangle = -R^2 / d$ ($i \ne j$) form an
equal-weight spherical $2$-design. -/
theorem isWeightedSphericalDesign_of_simplexInner {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    {R : ℝ} (hR : 0 < R) {q : Fin (d + 1) → V}
    (hq : ∀ i : Fin (d + 1), ‖q i‖ = R)
    (hinner : ∀ i j : Fin (d + 1), i ≠ j → ⟪q i, q j⟫ = -R ^ 2 / (d : ℝ)) :
    IsWeightedSphericalDesign R 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ)) q := by
  rw [eq_regularSimplex_iff_of_isWeightedSphericalDesign_two hd hR (fun _ ↦ zero_lt_one) hq
    (by omega)]
  have hM : totalMass (fun _ : Fin (d + 1) ↦ (1 : ℝ)) = (d : ℝ) + 1 := by simp [totalMass_def]
  exact ⟨fun _ ↦ by rw [hM, hdim], fun i j hij ↦ by rw [hdim]; exact hinner i j hij⟩

end DesignStrengthAndScaling

end Papers.arxiv_2610_04136
