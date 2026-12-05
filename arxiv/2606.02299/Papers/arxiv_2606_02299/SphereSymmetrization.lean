module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import Papers.arxiv_2606_02299.SpherePolar

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spherical Harmonic Symmetrization and Zonal Harmonics on the Unit Sphere

Formalization of `SO_v(d + 1)`-symmetrization, spherical harmonic polynomials, zonal spherical
harmonic reductions, preservation of eventual nonnegativity under symmetrization, and the
non-vanishing remark for symmetrized spherical harmonic polynomials, following Section 2.1 of
Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `sphereSymmetrize`, `integral_sphereSymmetrize_eq`: `SO_v(E)`-symmetrization on the unit sphere
  and invariance of integrals against polar measures.
* `SphereHarmonicPoly`, `sphereHarmonicPoly_of_poly_inner`: spherical harmonic polynomials of
  degree at most `N`, including univariate polynomials composed with `x ↦ ⟪x, v⟫`.
* `sphereSymmetrize_harmonic_eq_zonal`, `zonalHarmonic_eq_poly_inner`: zonal spherical harmonic
  identities (`lem:facts-about-zonal-spherical-harmonics`).
* `sphereSymmetrize_mem_and_radius_le`: preservation of degree, eventual nonnegativity,
  nonpositive integral, and contraction of the last sign-change radius
  (`lem:symmetrization-of-enn-functions`).
* `eq_zero_of_sphereSymmetrize_eq_zero`: non-vanishing of symmetrization for spherical harmonic
  polynomials with last sign-change radius strictly less than `π`
  (`rem:symmetrization not identically zero`).

## Source correspondence

* Section 2.1, Lemma `\ref{lem:facts-about-zonal-spherical-harmonics}` (lines 596–609):
  `sphereSymmetrize_harmonic_eq_zonal`, `zonalHarmonic_eq_poly_inner`,
  `sphereHarmonicPoly_of_poly_inner`.
* Section 2.1, Lemma `\ref{lem:symmetrization-of-enn-functions}` (lines 611–624):
  `sphereSymmetrize_mem_and_radius_le`.
* Section 2.1, Remark `\ref{rem:symmetrization not identically zero}` (lines 626–628):
  `eq_zero_of_sphereSymmetrize_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Metric MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal Pointwise Polynomial RealInnerProductSpace Convex

/-! ### Symmetrization and zonal spherical harmonics (`§2.1`) -/

section SymmetrizationAndHarmonics

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `SO_v(E)`-symmetrization `f̃(x) = ∫_{SO_v(E)} f(R x) dη(R)` on the unit sphere. -/
def sphereSymmetrize (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) : sphere (0 : E) 1 → ℝ :=
  (isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).averageSphereFun f

theorem sphereSymmetrize_apply (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ)
    (x : sphere (0 : E) 1) :
    sphereSymmetrize v f x =
      ∫ g : poleStabilizerSubgroup v, f (Convex.toHomeomorphSphere g.1 x)
        ∂(isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).haarMeasure := rfl

theorem Continuous.sphereSymmetrize (v : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) : Continuous (sphereSymmetrize v f) :=
  (isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).continuous_averageSphereFun hf

theorem isGroupInvariantSphereFun_sphereSymmetrize (v : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) :
    Convex.IsGroupInvariantSphereFun (poleStabilizerSubgroup v) (sphereSymmetrize v f) :=
  (isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).isGroupInvariantSphereFun_averageSphereFun f

@[simp]
theorem sphereSymmetrize_apply_self (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    sphereSymmetrize v f v = f v := by
  let H := isClosedOrthogonalSubgroup_poleStabilizerSubgroup v
  have : CompactSpace (poleStabilizerSubgroup v) := H.compactSpace
  have : IsProbabilityMeasure H.haarMeasure := H.isProbabilityMeasure_haarMeasure
  have heq : (fun g : poleStabilizerSubgroup v ↦ f (Convex.toHomeomorphSphere g.1 v)) =
      fun _ ↦ f v := funext fun g ↦ by rw [toHomeomorphSphere_poleStabilizer_self g.2]
  rw [sphereSymmetrize_apply]; simp_rw [heq]; rw [integral_const, probReal_univ, one_smul]

theorem integral_sphereSymmetrize_eq [MeasurableSpace E] [BorelSpace E]
    {v : sphere (0 : E) 1} {μ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∫ x, sphereSymmetrize v f x ∂μ = ∫ x, f x ∂μ :=
  (isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).integral_averageSphereFun_eq hμ hf

end

/-- A function `f : S^d → ℝ` is a spherical harmonic polynomial of degree at most `N` if it is a
finite sum `∑_{k=0}^N Y_k` with `Y_k ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k`. -/
def SphereHarmonicPoly (d N : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) : Prop :=
  ∃ Y : (k : ℕ) → MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k,
    ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      f x = ∑ k ∈ Finset.range (N + 1),
        (Y k : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x

theorem SphereHarmonicPoly.continuous {d N : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : SphereHarmonicPoly d N f) :
    Continuous f := by
  rcases hf with ⟨Y, hY⟩; rw [funext hY]; fun_prop

private lemma finrank_harmonicSubmodule_fin_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) := by
  have h3 : 3 ≤ d + 1 := by omega
  have h3r : (3 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast h3
  have hcast : (0 : ℝ) < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) := by
    rw [MvPolynomial.finrank_harmonicSubmodule_fin h3 k]
    exact mul_pos (div_pos (by linarith) (by linarith))
      (Polynomial.eval_one_gegenbauerPoly_pos (by linarith) k)
  exact Nat.cast_pos.mp hcast

private lemma sphereSymmetrize_mem_sphericalHarmonicSubmodule {d : ℕ} (k : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) :
    (⟨sphereSymmetrize v (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)),
      (isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).continuous_averageSphereFun
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).continuous⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k := by
  have : Nonempty (Fin (d + 1)) := ⟨0⟩
  let H := isClosedOrthogonalSubgroup_poleStabilizerSubgroup v
  have : CompactSpace (poleStabilizerSubgroup v) := H.compactSpace
  have : IsProbabilityMeasure H.haarMeasure := H.isProbabilityMeasure_haarMeasure
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  let n := Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  let b := stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  let Yb (j : Fin n) : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k :=
    (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) k).symm (b j)
  have hrepro (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      sphereSymmetrize v (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x =
        ∑ j : Fin n, (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (Yb j : C(_, ℝ)) u * sphereSymmetrize v (Y : C(_, ℝ)) u
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) * (Yb j : C(_, ℝ)) x := by
    have h1 (g : poleStabilizerSubgroup v) :
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ))
            (Convex.toHomeomorphSphere g.1 x) =
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) u *
              (Y : C(_, ℝ)) (Convex.toHomeomorphSphere g.1 u)
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [← MvPolynomial.integral_zonalHarmonic_mul k (Convex.toHomeomorphSphere g.1 x) Y]
      have hcont_lhs : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          (MvPolynomial.zonalHarmonic k (Convex.toHomeomorphSphere g.1 x) : C(_, ℝ)) u *
            (Y : C(_, ℝ)) u) :=
        (MvPolynomial.zonalHarmonic k (Convex.toHomeomorphSphere g.1 x) :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).continuous.mul
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).continuous
      conv_lhs => rw [← g.1.map_uniformSphereMeasure]
      rw [integral_map (g.1.continuous.measurable.subtype_map _).aemeasurable
        hcont_lhs.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hgx : Convex.toHomeomorphSphere g.1 x = g.1.unitSphereEquiv x := Subtype.ext <| by
        simp [Convex.toHomeomorphSphere_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      have hgu : Convex.toHomeomorphSphere g.1 u = g.1.unitSphereEquiv u := Subtype.ext <| by
        simp [Convex.toHomeomorphSphere_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      have hsub : Subtype.map g.1 (fun w hw ↦ by simpa using hw) u = g.1.unitSphereEquiv u :=
        Subtype.ext <| by simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      dsimp only
      rw [hgx, hgu, hsub, MvPolynomial.zonalHarmonic_map_linearIsometryEquiv]
    have hcont_prod : Continuous (Function.uncurry
        (fun (g : poleStabilizerSubgroup v)
            (u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ↦
          (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) u *
            (Y : C(_, ℝ)) (Convex.toHomeomorphSphere g.1 u))) :=
      ((MvPolynomial.zonalHarmonic k x :
        C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).continuous.comp continuous_snd).mul
        ((Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).continuous.comp
          (Convex.continuous_toHomeomorphSphere_prod.comp
            (continuous_subtype_val.prodMap continuous_id)))
    rw [sphereSymmetrize_apply]; simp_rw [h1]
    rw [integral_integral_swap_of_hasCompactSupport hcont_prod (.of_compactSpace _)]
    have hinner (u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        (∫ g : poleStabilizerSubgroup v, (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) u *
          (Y : C(_, ℝ)) (Convex.toHomeomorphSphere g.1 u) ∂H.haarMeasure) =
        ∑ j : Fin n, ((Yb j : C(_, ℝ)) u * sphereSymmetrize v (Y : C(_, ℝ)) u) *
          (Yb j : C(_, ℝ)) x := by
      have havgY : (∫ g : poleStabilizerSubgroup v,
          (Y : C(_, ℝ)) (Convex.toHomeomorphSphere g.1 u) ∂H.haarMeasure) =
          sphereSymmetrize v (Y : C(_, ℝ)) u := rfl
      rw [integral_const_mul, havgY,
        MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis k b x u, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Yb]; ring
    simp_rw [hinner]
    have hint_j (j : Fin n) : Integrable
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          ((Yb j : C(_, ℝ)) u * sphereSymmetrize v (Y : C(_, ℝ)) u) * (Yb j : C(_, ℝ)) x)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      (((Yb j : C(_, ℝ)).continuous.mul (H.continuous_averageSphereFun
        (Y : C(_, ℝ)).continuous)).mul continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ hint_j j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have heq_map : (⟨sphereSymmetrize v
      (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)),
      H.continuous_averageSphereFun
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).continuous⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) =
      ∑ j : Fin n, (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (Yb j : C(_, ℝ)) u * sphereSymmetrize v (Y : C(_, ℝ)) u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) •
        (Yb j : C(_, ℝ)) := by
    ext x; simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul]; exact hrepro x
  rw [heq_map]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Yb j).2

private lemma eval_aeval_real {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (x : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a => simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma totalDegree_aeval_le_of_deg_le_one {σ τ : Type*}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  by_cases ha : p.coeff s = 0
  · simp [ha]
  · rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (MvPolynomial.le_totalDegree hs)
    rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, Finsupp.sum]
    induction s.support using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hpow : ((f j) ^ s j).totalDegree ≤ s j :=
        (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith [hf j])
      omega

private lemma exists_poly_even_odd_cancel {k : ℕ} (R : MvPolynomial (Fin 2) ℝ)
    (hR : R.totalDegree ≤ k) : ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧
      ∀ z r : ℝ, r ^ 2 = 1 - z ^ 2 →
        (MvPolynomial.eval ![z, r] R + MvPolynomial.eval ![z, -r] R) / 2 = Q.eval z := by
  classical
  let Q : Polynomial ℝ := ∑ m ∈ R.support, if m 1 % 2 = 0 then
    Polynomial.C (R.coeff m) * (1 - Polynomial.X ^ 2) ^ (m 1 / 2) * Polynomial.X ^ (m 0) else 0
  refine ⟨Q, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_),
    fun z r hr2 ↦ ?_⟩
  · dsimp only [Function.comp_apply]; split_ifs with h
    · have hsum : m 0 + m 1 ≤ k := by
        rw [show m 0 + m 1 = Finsupp.sum m fun _ n ↦ n by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]]
        exact (MvPolynomial.le_totalDegree hm).trans hR
      have h1 := Polynomial.natDegree_mul_le
        (p := Polynomial.C (R.coeff m) * (1 - Polynomial.X ^ 2) ^ (m 1 / 2))
        (q := (Polynomial.X ^ (m 0) : Polynomial ℝ))
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (R.coeff m))
        (q := ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (m 1 / 2)))
      have h3 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (m 1 / 2)).natDegree ≤ (m 1 / 2) * 2 :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
          ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      rw [Polynomial.natDegree_X_pow] at h1; rw [Polynomial.natDegree_C, zero_add] at h2; omega
    · simp
  · rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_add_distrib, Finset.sum_div,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs with h
    · rcases Nat.even_or_odd (m 1) with ⟨a, ha⟩ | ⟨a, ha⟩
      · rw [show m 1 / 2 = a by omega]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, ← hr2]
        rw [show (-r) ^ m 1 = r ^ m 1 by rw [ha, ← two_mul, pow_mul, neg_sq, ← pow_mul],
          show r ^ m 1 = (r ^ 2) ^ a by rw [ha, ← two_mul, pow_mul]]; ring
      · omega
    · rcases Nat.even_or_odd (m 1) with ⟨a, ha⟩ | ⟨a, ha⟩
      · omega
      · rw [Polynomial.eval_zero, show (-r) ^ m 1 = -(r ^ m 1) by
          rw [ha, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring]; ring

private lemma exists_poly_inner_of_isGroupInvariant {d k : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (W : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k)
    (hW : Convex.IsGroupInvariantSphereFun (poleStabilizerSubgroup v)
      (W : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ))) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (W : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) u =
          Q.eval ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp W.2 with ⟨p, hp, hp_eq⟩
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let e₀ : E := ((poleEquatorEquiv v) (x₀ : EuclideanSpace ℝ (Fin d)) : E)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [Submodule.norm_coe, (poleEquatorEquiv v).norm_map, norm_eq_of_mem_sphere]
  have he₀_orth : ⟪e₀, (v : E)⟫ = 0 := by
    rw [real_inner_comm]; have h0 := inner_poleEquatorEquiv_eq_zero v x₀
    rwa [LinearIsometryEquiv.coe_sphereToEquatorIsometryEquiv_apply] at h0
  let R : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval (fun i : Fin (d + 1) ↦
    MvPolynomial.C ((v : E) i) * MvPolynomial.X 0 + MvPolynomial.C (e₀ i) * MvPolynomial.X 1) p
  have hR_deg : R.totalDegree ≤ k := by
    refine (totalDegree_aeval_le_of_deg_le_one _ (fun i ↦ ?_) p).trans
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_poly_even_odd_cancel R hR_deg
  refine ⟨Q, hQ_deg, fun u ↦ ?_⟩
  set z : ℝ := ⟪(u : E), (v : E)⟫
  set r : ℝ := Real.sqrt (1 - z ^ 2)
  have hz_mem : z ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]
    simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (u : E) (v : E)
  have hr2 : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [hz_mem.1, hz_mem.2])
  have hunit (s : ℝ) (hs : s ^ 2 = 1 - z ^ 2) : ‖z • (v : E) + s • e₀‖ = 1 := by
    have hsq : ‖z • (v : E) + s • e₀‖ ^ 2 = 1 := by
      have h_orth : ⟪z • (v : E), s • e₀⟫ = 0 := by
        rw [inner_smul_left, inner_smul_right, real_inner_comm, he₀_orth, mul_zero, mul_zero]
      rw [norm_add_sq_real, h_orth]; simp [norm_smul, norm_eq_of_mem_sphere v, he₀_norm, hs]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z • (v : E) + s • e₀)])
  have hWu (s : ℝ) (hs : s ^ 2 = 1 - z ^ 2) : (W : C(S, ℝ)) u =
      (W : C(S, ℝ)) ⟨z • (v : E) + s • e₀, mem_sphere_zero_iff_norm.mpr (hunit s hs)⟩ := by
    apply eq_of_isGroupInvariantSphereFun_of_inner_eq (by rw [finrank_euclideanSpace_fin]; omega) hW
    simp [inner_add_left, inner_smul_left, norm_eq_of_mem_sphere v, he₀_orth]; rfl
  have heval_R (s : ℝ) (hs : s ^ 2 = 1 - z ^ 2) : MvPolynomial.eval ![z, s] R =
      (W : C(S, ℝ)) ⟨z • (v : E) + s • e₀, mem_sphere_zero_iff_norm.mpr (hunit s hs)⟩ := by
    rw [← hp_eq, MvPolynomial.sphereEval_apply]; dsimp only [R]; rw [eval_aeval_real]
    refine congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun j ↦ ?_)
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← hQ_eval z r hr2, heval_R r hr2, heval_R (-r) (by linarith), ← hWu r hr2,
    ← hWu (-r) (by linarith)]; ring

private lemma exists_gegenbauer_expansion {lam : ℝ} (hlam : 0 < lam) :
    ∀ (d : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ d →
      ∃ c : ℕ → ℝ,
        Q = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ lam k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      rw [Finset.range_one, Finset.sum_singleton, Polynomial.gegenbauerPoly_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | d + 1, Q, hQ => by
    have hdeg := Polynomial.natDegree_gegenbauerPoly hlam (d + 1)
    have hlc : (Polynomial.gegenbauerPoly ℝ lam (d + 1)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
        rw [h, Polynomial.natDegree_zero] at hdeg; omega
    let a : ℝ := Q.coeff (d + 1) / (Polynomial.gegenbauerPoly ℝ lam (d + 1)).leadingCoeff
    let R : Polynomial ℝ := Q - Polynomial.C a * Polynomial.gegenbauerPoly ℝ lam (d + 1)
    have hRdeg : R.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hlt
      · rw [show (Polynomial.gegenbauerPoly ℝ lam (d + 1)).coeff (d + 1) =
              (Polynomial.gegenbauerPoly ℝ lam (d + 1)).leadingCoeff by
            rw [Polynomial.leadingCoeff, hdeg], div_mul_cancel₀ _ hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_gegenbauer_expansion hlam d R hRdeg
    refine ⟨fun k ↦ if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only
    rw [ite_eq_left rfl,
      show ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (if k = d + 1 then a else c k) * Polynomial.gegenbauerPoly ℝ lam k = R by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]]
    dsimp only [R]; ring

private lemma eq_smul_zonalHarmonic_of_isGroupInvariant {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (W : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k)
    (hW : Convex.IsGroupInvariantSphereFun (poleStabilizerSubgroup v)
      (W : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ))) :
    ∃ c : ℝ, ∀ x,
      (W : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x =
        c * (MvPolynomial.zonalHarmonic k v :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x := by
  have : Nonempty (Fin (d + 1)) := ⟨0⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  have : Measure.IsOpenPosMeasure (uniformSphereMeasure E) :=
    MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure
  have hfin_pos := finrank_harmonicSubmodule_fin_pos hd k
  let c : ℝ :=
    (W : C(S, ℝ)) v / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)
  refine ⟨c, fun x ↦ ?_⟩
  let D : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k :=
    W - c • MvPolynomial.zonalHarmonic k v
  suffices hD : ∀ u : S, (D : C(S, ℝ)) u = 0 by
    have hx := hD x
    simp only [D, Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, sub_eq_zero] at hx; exact hx
  have hD_v : (D : C(S, ℝ)) v = 0 := by
    simp only [D, Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, MvPolynomial.zonalHarmonic_apply_self, c]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hfin_pos.ne'), sub_self]
  have hD_inv : Convex.IsGroupInvariantSphereFun (poleStabilizerSubgroup v) (D : C(S, ℝ)) := by
    intro g hg u
    simp only [D, Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [hW g hg u]
    have hg_eq : Convex.toHomeomorphSphere g u = g.unitSphereEquiv u := Subtype.ext (by simp)
    have hgv : g.unitSphereEquiv v = v := Subtype.ext (by simp [hg.1])
    rw [hg_eq, ← hgv, MvPolynomial.zonalHarmonic_map_linearIsometryEquiv k g v u, hgv]
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_poly_inner_of_isGroupInvariant hd v D hD_inv
  have h3 : 3 ≤ d + 1 := by omega
  let lam : ℝ := (((d + 1 : ℕ) : ℝ) - 2) / 2
  have hlam : 0 < lam := by
    have h3r : (3 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast h3
    dsimp only [lam]; linarith
  obtain ⟨coeff, hQ_exp⟩ := exists_gegenbauer_expansion hlam k Q hQ_deg
  have hcoeff_zero : ∀ j < k, coeff j = 0 := fun j hj ↦ by
    let α (m : ℕ) : ℝ := (2 * (m : ℝ) + ((d + 1 : ℕ) : ℝ) - 2) / (((d + 1 : ℕ) : ℝ) - 2)
    let gj (m : ℕ) (u : S) : ℝ := (Polynomial.gegenbauerPoly ℝ lam m).eval ⟪(u : E), (v : E)⟫
    have hcont_g (m : ℕ) : Continuous (gj m) := (Polynomial.gegenbauerPoly ℝ lam m).continuous.comp
      ((continuous_subtype_val : Continuous fun u : S ↦ (u : E)).inner continuous_const)
    have hZ_apply (m : ℕ) (u : S) :
        (MvPolynomial.zonalHarmonic m v : C(S, ℝ)) u = α m * gj m u := by
      rw [MvPolynomial.zonalHarmonic_fin_apply h3 m v u, real_inner_comm]
    have hα_ne (m : ℕ) : α m ≠ 0 := by
      have h3r : (3 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast h3
      exact (div_pos (by linarith) (by linarith)).ne'
    have horth_Z_gen {m : ℕ} (hjm : j ≠ m)
        {Wm : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m} :
        ∫ u : S, (MvPolynomial.zonalHarmonic j v : C(S, ℝ)) u * (Wm : C(S, ℝ)) u
          ∂uniformSphereMeasure E = 0 := by
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (MvPolynomial.zonalHarmonic j v).2 with ⟨Pj, hPj, hPjeq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Wm.2 with ⟨Pm, hPm, hPmeq⟩
      rw [← hPjeq, ← hPmeq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hPj hPm hjm
    have horth_geg : ∫ u : S, gj j u * Q.eval ⟪(u : E), (v : E)⟫ ∂uniformSphereMeasure E = 0 := by
      have horth := horth_Z_gen hj.ne (Wm := D)
      rw [show (fun u : S ↦ (MvPolynomial.zonalHarmonic j v : C(S, ℝ)) u * (D : C(S, ℝ)) u) =
          fun u : S ↦ α j * (gj j u * Q.eval ⟪(u : E), (v : E)⟫) from
          funext fun u ↦ by rw [hZ_apply j u, hQ_eval u]; ring, integral_const_mul] at horth
      exact (mul_eq_zero.mp horth).resolve_left (hα_ne j)
    have hint_jm (m : ℕ) (hjm : j ≠ m) :
        ∫ u : S, gj j u * gj m u ∂uniformSphereMeasure E = 0 := by
      have horth_Z := horth_Z_gen hjm (Wm := MvPolynomial.zonalHarmonic m v)
      rw [show (fun u : S ↦ (MvPolynomial.zonalHarmonic j v : C(S, ℝ)) u *
          (MvPolynomial.zonalHarmonic m v : C(S, ℝ)) u) =
          fun u : S ↦ (α j * α m) * (gj j u * gj m u) from
          funext fun u ↦ by rw [hZ_apply j u, hZ_apply m u]; ring, integral_const_mul] at horth_Z
      exact (mul_eq_zero.mp horth_Z).resolve_left (mul_ne_zero (hα_ne j) (hα_ne m))
    have hsum_fn (u : S) : gj j u * Q.eval ⟪(u : E), (v : E)⟫ =
        ∑ m ∈ Finset.range (k + 1), coeff m * (gj j u * gj m u) := by
      rw [hQ_exp, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [gj, Polynomial.eval_mul, Polynomial.eval_C]; ring
    simp_rw [hsum_fn] at horth_geg
    have hint_m (m : ℕ) : Integrable (fun u : S ↦ coeff m * (gj j u * gj m u))
        (uniformSphereMeasure E) :=
      (continuous_const.mul ((hcont_g j).mul (hcont_g m))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_finsetSum (Finset.range (k + 1)) fun m _ ↦ hint_m m] at horth_geg
    have hterm_eq : ∀ m ∈ Finset.range (k + 1),
        (∫ u : S, coeff m * (gj j u * gj m u) ∂uniformSphereMeasure E) =
        if m = j then coeff j * ∫ u : S, (gj j u) ^ 2 ∂uniformSphereMeasure E else 0 := by
      intro m _; rw [integral_const_mul]
      by_cases hmj : m = j
      · subst hmj; simp only [↓reduceIte]; congr 1
        exact integral_congr_ae (ae_of_all _ fun u ↦ (sq (gj m u)).symm)
      · rw [ite_eq_right fun h ↦ absurd h hmj, hint_jm m (Ne.symm hmj), mul_zero]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq'] at horth_geg
    simp only [Finset.mem_range, show j < k + 1 by omega, ↓reduceIte] at horth_geg
    have hsq_pos : 0 < ∫ u : S, (gj j u) ^ 2 ∂uniformSphereMeasure E := by
      rw [integral_pos_iff_support_of_nonneg (fun u ↦ sq_nonneg _)
        (((hcont_g j).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact ((hcont_g j).pow 2).isOpen_support.measure_pos (uniformSphereMeasure E) ⟨v, by
        rw [Function.mem_support, ne_eq, Pi.pow_apply, sq_eq_zero_iff]
        simpa [gj, norm_eq_of_mem_sphere v] using
          (Polynomial.eval_one_gegenbauerPoly_pos hlam j).ne'⟩
    exact (mul_eq_zero.mp horth_geg).resolve_right hsq_pos.ne'
  have hQ_eq : Q = Polynomial.C (coeff k) * Polynomial.gegenbauerPoly ℝ lam k := by
    rw [hQ_exp, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
      rw [hcoeff_zero j (Finset.mem_range.mp hj), map_zero, zero_mul], zero_add]
  have hck : coeff k = 0 := by
    have hv := hQ_eval v
    rw [hD_v, hQ_eq, Polynomial.eval_mul, Polynomial.eval_C, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, one_pow] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_right (Polynomial.eval_one_gegenbauerPoly_pos hlam k).ne'
  intro u; rw [hQ_eval u, hQ_eq, hck, map_zero, zero_mul, Polynomial.eval_zero]

/-- **Lemma `lem:facts-about-zonal-spherical-harmonics` (part (i))**: symmetrizing a degree-`k`
spherical harmonic `Y` around `v` yields `(Y(v) / dim H_k) * Z_k(·, v)`. -/
theorem sphereSymmetrize_harmonic_eq_zonal {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereSymmetrize v (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x =
      ((Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) v /
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)) *
        (MvPolynomial.zonalHarmonic k v :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x := by
  have : Nonempty (Fin (d + 1)) := ⟨0⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let Yavg : C(S, ℝ) := ⟨sphereSymmetrize v (Y : C(S, ℝ)),
    (isClosedOrthogonalSubgroup_poleStabilizerSubgroup v).continuous_averageSphereFun
      (Y : C(S, ℝ)).continuous⟩
  obtain ⟨c, hc⟩ := eq_smul_zonalHarmonic_of_isGroupInvariant hd k v
    ⟨Yavg, sphereSymmetrize_mem_sphericalHarmonicSubmodule k v Y⟩
    (isGroupInvariantSphereFun_sphereSymmetrize v _)
  have hc_val : c = (Y : C(S, ℝ)) v /
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) := by
    have hv := hc v; change sphereSymmetrize v (Y : C(S, ℝ)) v = _ at hv
    rw [sphereSymmetrize_apply_self, MvPolynomial.zonalHarmonic_apply_self] at hv
    exact (eq_div_iff
      (Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_fin_pos hd k).ne')).mpr hv.symm
  change Yavg x = _; rw [hc x, hc_val]

/-- **Lemma `lem:facts-about-zonal-spherical-harmonics` (part (ii))**: the degree-`k` zonal
harmonic with pole `v` is a scalar multiple of a univariate polynomial of degree `k` evaluated
at `⟪x, v⟫`. -/
theorem zonalHarmonic_eq_poly_inner {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ (P : Polynomial ℝ) (c : ℝ), P.natDegree = k ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (MvPolynomial.zonalHarmonic k v :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) x =
          c * P.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  have h3 : 3 ≤ d + 1 := by omega
  have hlam : 0 < (((d + 1 : ℕ) : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast h3
    linarith
  refine ⟨Polynomial.gegenbauerPoly ℝ ((((d + 1 : ℕ) : ℝ) - 2) / 2) k,
    (2 * (k : ℝ) + ((d + 1 : ℕ) : ℝ) - 2) / (((d + 1 : ℕ) : ℝ) - 2),
    Polynomial.natDegree_gegenbauerPoly hlam k, fun x ↦ ?_⟩
  rw [MvPolynomial.zonalHarmonic_fin_apply h3 k v x, real_inner_comm]

/-- Any univariate polynomial `P` of degree at most `N` composed with `x ↦ ⟪x, v⟫` is a spherical
harmonic polynomial of degree at most `N`. -/
theorem sphereHarmonicPoly_of_poly_inner {d N : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {P : Polynomial ℝ} (hP : P.natDegree ≤ N) :
    SphereHarmonicPoly d N (fun x ↦ P.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
      (v : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
  have : Nonempty (Fin (d + 1)) := ⟨0⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let lin : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ i : Fin (d + 1), MvPolynomial.C ((v : E) i) * MvPolynomial.X i
  let q : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ m ∈ Finset.range (N + 1), MvPolynomial.C (P.coeff m) * lin ^ m
  have hlin_deg : lin.totalDegree ≤ 1 := MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hq_deg : q.totalDegree ≤ N := MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ by
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
  have hq_eval (x : S) : MvPolynomial.sphereEval q x = P.eval ⟪(x : E), (v : E)⟫ := by
    rw [MvPolynomial.sphereEval_apply, map_sum,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, MvPolynomial.eval_C, map_sum]
    congr 2; dsimp only [lin]; rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  let VN : Submodule ℝ C(S, ℝ) :=
    { carrier := {g | SphereHarmonicPoly d N g}
      zero_mem' := ⟨fun _ ↦ 0, fun x ↦ by simp⟩
      add_mem' := fun ⟨Ya, hYa⟩ ⟨Yb, hYb⟩ ↦
        ⟨fun k ↦ Ya k + Yb k, fun x ↦ by simp [hYa x, hYb x, Finset.sum_add_distrib]⟩
      smul_mem' := fun c {_} ⟨Ya, hYa⟩ ↦
        ⟨fun k ↦ c • Ya k, fun x ↦ by simp [hYa x, Finset.mul_sum]⟩ }
  have hsup : (⨆ (k : ℕ) (_ : k ≤ N), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) ≤
      VN := by
    refine iSup_le fun k ↦ iSup_le fun hk g hg ↦ ?_
    classical
    refine ⟨fun m ↦ if h : m = k then h ▸ ⟨g, hg⟩ else 0, fun x ↦ ?_⟩
    rw [Finset.sum_eq_single k _ (fun hnot ↦
      absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot)]
    · simp
    · intro m _ hm; simp [hm]
  rcases hsup (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hq_deg) with ⟨Y, hY⟩
  exact ⟨Y, fun x ↦ by dsimp only; rw [← hq_eval x, hY x]⟩

/-- **Lemma `lem:symmetrization-of-enn-functions`**: `SO_v(d + 1)`-symmetrization preserves
spherical harmonic polynomials of degree at most `N`, eventual nonnegativity, and nonpositive
polar-measure integral, while contracting the geodesic radius of last sign change. -/
theorem sphereSymmetrize_mem_and_radius_le {d N : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf_poly : SphereHarmonicPoly d N f) (hf_int : ∫ x, f x ∂μ ≤ 0) :
    SphereHarmonicPoly d N (sphereSymmetrize v f) ∧
      IsEventuallyNonnegOnSphere v (sphereSymmetrize v f) ∧
      sphereLastSignChangeRadius v (sphereSymmetrize v f) ≤ sphereLastSignChangeRadius v f ∧
      ∫ x, sphereSymmetrize v f x ∂μ ≤ 0 := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let H := isClosedOrthogonalSubgroup_poleStabilizerSubgroup v
  have : CompactSpace (poleStabilizerSubgroup v) := H.compactSpace
  have : IsProbabilityMeasure H.haarMeasure := H.isProbabilityMeasure_haarMeasure
  refine ⟨?_, isEventuallyNonnegOnSphere_always v _, ?_, ?_⟩
  · rcases hf_poly with ⟨Y, hY⟩
    refine ⟨fun k ↦ (((Y k : C(S, ℝ)) v /
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)) •
        MvPolynomial.zonalHarmonic k v), fun x ↦ ?_⟩
    simp_rw [sphereSymmetrize_apply, hY]
    have hint_k : ∀ k ∈ Finset.range (N + 1), Integrable
        (fun g : poleStabilizerSubgroup v ↦ (Y k : C(S, ℝ)) (Convex.toHomeomorphSphere g.1 x))
        H.haarMeasure := fun k _ ↦
      ((Y k : C(S, ℝ)).continuous.comp (Convex.continuous_toHomeomorphSphere_prod.comp
        (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_finsetSum (Finset.range (N + 1)) hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change sphereSymmetrize v (Y k : C(S, ℝ)) x = _
    rw [sphereSymmetrize_harmonic_eq_zonal hd k v (Y k) x]; simp [smul_eq_mul]
  · refine sphereLastSignChangeRadius_le_of_lt (sphereLastSignChangeRadius_nonneg v f) fun x hx ↦ ?_
    rw [sphereSymmetrize_apply]
    refine integral_nonneg fun g ↦ nonneg_of_sphereLastSignChangeRadius_lt (v := v) ?_
    calc sphereGeodesicDist v (Convex.toHomeomorphSphere g.1 x)
        = sphereGeodesicDist (Convex.toHomeomorphSphere g.1 v)
            (Convex.toHomeomorphSphere g.1 x) := by rw [toHomeomorphSphere_poleStabilizer_self g.2]
      _ = sphereGeodesicDist v x := sphereGeodesicDist_toHomeomorphSphere g.1 v x
      _ > sphereLastSignChangeRadius v f := hx
  · rw [integral_sphereSymmetrize_eq hμ hf_poly.continuous]; exact hf_int

private lemma isRealTrigPoly_mul_fourier_unit {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) {s : ℤ} (hs : s.natAbs = 1) :
    ∃ c : ℤ → ℂ, ∀ x : AddCircle (1 : ℝ),
      (f x : ℂ) * fourier s x =
        ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), c n * fourier n x := by
  rcases hf with ⟨cf, hcf⟩
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨fun m ↦ if m - s ∈ I then cf (m - s) else 0, fun x ↦ ?_⟩
  rw [hcf x, Finset.sum_mul]; dsimp only
  simp_rw [ite_zero_mul]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ ↦ n + s) ?_ ?_ ?_ ?_
  · intro n hn; simp only [I, Finset.mem_filter, Finset.mem_Icc] at hn ⊢; push_cast; omega
  · intro a _ b _ hab; omega
  · intro m hm; simp only [I, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨m - s, Finset.mem_Icc.mpr hm.2, by omega⟩
  · intro n _; simp only [add_sub_cancel_right, mul_assoc, ← fourier_add]

private lemma isRealTrigPoly_mul_fourier_comb {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (g : AddCircle (1 : ℝ) → ℝ) (a b : ℂ)
    (hg : ∀ x, (g x : ℂ) = a * fourier (1 : ℤ) x + b * fourier (-1 : ℤ) x) :
    IsRealTrigPoly (N + 1) (fun x ↦ f x * g x) := by
  obtain ⟨c₁, hc₁⟩ := isRealTrigPoly_mul_fourier_unit hf (s := 1) rfl
  obtain ⟨c₂, hc₂⟩ := isRealTrigPoly_mul_fourier_unit hf (s := -1) rfl
  refine ⟨fun n ↦ a * c₁ n + b * c₂ n, fun x ↦ ?_⟩
  push_cast
  rw [hg x, show (f x : ℂ) * (a * fourier (1 : ℤ) x + b * fourier (-1 : ℤ) x) =
      a * ((f x : ℂ) * fourier (1 : ℤ) x) + b * ((f x : ℂ) * fourier (-1 : ℤ) x) by ring,
    hc₁ x, hc₂ x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma isRealTrigPoly_mul_re_fourier_one {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) :
    IsRealTrigPoly (N + 1) (fun x ↦ f x * (fourier (1 : ℤ) x).re) :=
  isRealTrigPoly_mul_fourier_comb hf _ (1 / 2) (1 / 2) fun x ↦ by
    rw [fourier_neg]; exact Complex.ext (by simp; ring) (by simp)

private lemma isRealTrigPoly_mul_im_fourier_one {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) :
    IsRealTrigPoly (N + 1) (fun x ↦ f x * (fourier (1 : ℤ) x).im) :=
  isRealTrigPoly_mul_fourier_comb hf _ (-Complex.I / 2) (Complex.I / 2) fun x ↦ by
    rw [fourier_neg]; exact Complex.ext (by simp; ring) (by simp; ring)

private def liftAddCircleOne (f : ℝ → ℝ) (hf : ∀ (k : ℤ) (t : ℝ), f (t + k) = f t) :
    AddCircle (1 : ℝ) → ℝ :=
  Quotient.lift f fun a b hab ↦ by
    obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hab
    have hb : b = a + (k : ℝ) := by
      have hk' : (k : ℝ) = -a + b := by simpa using hk
      linarith
    rw [hb, hf]

private lemma greatCircle_two_pi_mul_add_int {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0)
    (m : ℤ) (θ : ℝ) :
    greatCircle p q hpq (2 * Real.pi * (θ + m)) = greatCircle p q hpq (2 * Real.pi * θ) := by
  apply Subtype.ext
  have h2pi : 2 * Real.pi * (θ + m) = 2 * Real.pi * θ + (m : ℝ) * (2 * Real.pi) := by ring
  rw [coe_greatCircle_apply, coe_greatCircle_apply, h2pi,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma isRealTrigPoly_eval_greatCircle {d : ℕ}
    (p q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hpq : ⟪(p : EuclideanSpace ℝ (Fin (d + 1))), (q : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    IsRealTrigPoly P.totalDegree (liftAddCircleOne
      (fun t : ℝ ↦ MvPolynomial.eval
        (greatCircle p q hpq (2 * Real.pi * t) : EuclideanSpace ℝ (Fin (d + 1))) P)
      fun k t ↦ by rw [greatCircle_two_pi_mul_add_int]) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let g (Q : MvPolynomial (Fin (d + 1)) ℝ) : AddCircle (1 : ℝ) → ℝ :=
    liftAddCircleOne (fun t : ℝ ↦ MvPolynomial.eval (greatCircle p q hpq (2 * Real.pi * t) : E) Q)
      fun k t ↦ by rw [greatCircle_two_pi_mul_add_int]
  change IsRealTrigPoly P.totalDegree (g P)
  have hg_X_eq (i : Fin (d + 1)) : g (MvPolynomial.X i) = fun x : AddCircle (1 : ℝ) ↦
      (p : E) i * (fourier (1 : ℤ) x).re + (q : E) i * (fourier (1 : ℤ) x).im := by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    dsimp only [g, liftAddCircleOne, Quotient.lift_mk]
    rw [MvPolynomial.eval_X]
    have hcoeff : ((greatCircle p q hpq (2 * Real.pi * t) : E) : Fin (d + 1) → ℝ) i =
        (greatCircle p q hpq (2 * Real.pi * t) : E) i := rfl
    rw [hcoeff, coe_greatCircle_apply]
    have him : (fourier (1 : ℤ) (t : AddCircle (1 : ℝ))).im = Real.sin (2 * Real.pi * t) := by
      rw [show fourier (1 : ℤ) (t : AddCircle (1 : ℝ)) =
          Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by
        rw [fourier_one_coe]; push_cast; ring, Complex.exp_ofReal_mul_I_im]
    have hre := re_fourier_coe_one 1 t; simp only [Int.cast_one, mul_one] at hre
    change Real.cos (2 * Real.pi * t) * (p : E) i + Real.sin (2 * Real.pi * t) * (q : E) i = _
    rw [hre, him]; ring
  have hg_mon (s : Fin (d + 1) →₀ ℕ) (a : ℝ) :
      IsRealTrigPoly (s.sum fun _ n ↦ n) (g (MvPolynomial.monomial s a)) := by
    rw [show g (MvPolynomial.monomial s a) = fun x : AddCircle (1 : ℝ) ↦
        a * ∏ j ∈ s.support, (g (MvPolynomial.X j) x) ^ s j by
      ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      dsimp only [g, liftAddCircleOne, Quotient.lift_mk]
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      simp only [MvPolynomial.eval_X]]
    refine IsRealTrigPoly.const_mul a ?_; rw [Finsupp.sum]
    induction s.support using Finset.induction_on with
    | empty => simpa using IsRealTrigPoly.const 0 1
    | insert i S hi ih =>
      simp_rw [Finset.prod_insert hi]; rw [Finset.sum_insert hi, add_comm]
      have hstep : ∀ m : ℕ, IsRealTrigPoly ((∑ j ∈ S, s j) + m)
          (fun x ↦ (∏ j ∈ S, (g (MvPolynomial.X j) x) ^ s j) *
            (g (MvPolynomial.X i) x) ^ m) := by
        intro m
        induction m with
        | zero => simpa using ih
        | succ m ihm =>
          have heq : (fun x ↦ (∏ j ∈ S, (g (MvPolynomial.X j) x) ^ s j) *
                (g (MvPolynomial.X i) x) ^ (m + 1)) =
              fun x ↦ (p : E) i * (((∏ j ∈ S, (g (MvPolynomial.X j) x) ^ s j) *
                  (g (MvPolynomial.X i) x) ^ m) * (fourier (1 : ℤ) x).re) +
                (q : E) i * (((∏ j ∈ S, (g (MvPolynomial.X j) x) ^ s j) *
                  (g (MvPolynomial.X i) x) ^ m) * (fourier (1 : ℤ) x).im) := by
            ext x; rw [pow_succ, hg_X_eq i]; ring
          rw [heq, ← Nat.add_assoc]
          exact ((isRealTrigPoly_mul_re_fourier_one ihm).const_mul _).add
            ((isRealTrigPoly_mul_im_fourier_one ihm).const_mul _)
      exact Eq.ndrec (hstep (s i)) (funext fun x ↦ mul_comm _ _)
  rw [show g P = fun x ↦ ∑ s ∈ P.support, g (MvPolynomial.monomial s (P.coeff s)) x by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    dsimp only [g, liftAddCircleOne, Quotient.lift_mk]
    conv_lhs => rw [P.as_sum]; rw [map_sum]]
  have hsub : ∀ F : Finset (Fin (d + 1) →₀ ℕ), (∀ s ∈ F, s ∈ P.support) →
      IsRealTrigPoly P.totalDegree
        (fun x ↦ ∑ s ∈ F, g (MvPolynomial.monomial s (P.coeff s)) x) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using IsRealTrigPoly.zero P.totalDegree
    | insert s F hs ih =>
      intro hmem
      have hsum_eq : (fun x ↦ ∑ t ∈ insert s F, g (MvPolynomial.monomial t (P.coeff t)) x) =
          fun x ↦ g (MvPolynomial.monomial s (P.coeff s)) x +
            ∑ t ∈ F, g (MvPolynomial.monomial t (P.coeff t)) x :=
        funext fun x ↦ Finset.sum_insert hs
      rw [hsum_eq]
      exact ((hg_mon s (P.coeff s)).mono
        (MvPolynomial.le_totalDegree (hmem s (Finset.mem_insert_self s F)))).add
        (ih fun t ht ↦ hmem t (Finset.mem_insert_of_mem ht))
  exact hsub P.support fun _ h ↦ h

/-- **Remark `rem:symmetrization not identically zero`**: if `f` is a spherical harmonic polynomial
of degree at most `N` with `sphereLastSignChangeRadius v f < π` and `sphereSymmetrize v f = 0`,
then `f = 0`. -/
theorem eq_zero_of_sphereSymmetrize_eq_zero {d N : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf_poly : SphereHarmonicPoly d N f) (hr : sphereLastSignChangeRadius v f < Real.pi)
    (hsymm : sphereSymmetrize v f = 0) : f = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let H := isClosedOrthogonalSubgroup_poleStabilizerSubgroup v
  have : CompactSpace (poleStabilizerSubgroup v) := H.compactSpace
  have : IsProbabilityMeasure H.haarMeasure := H.isProbabilityMeasure_haarMeasure
  have : Measure.IsOpenPosMeasure H.haarMeasure := H.isOpenPosMeasure_haarMeasure
  let r : ℝ := sphereLastSignChangeRadius v f
  let U : Set S := {x : S | r < sphereGeodesicDist v x}
  have hU_open : IsOpen U := isOpen_lt continuous_const (Real.continuous_arccos.comp
    ((continuous_const : Continuous fun _ : S ↦ (v : E)).inner
      (continuous_subtype_val : Continuous fun y : S ↦ (y : E))))
  have hnegv_mem : (-v : S) ∈ U := by
    change r < sphereGeodesicDist v (-v); rw [sphereGeodesicDist_neg_self]; exact hr
  have hf_zero_U : ∀ x ∈ U, f x = 0 := fun x hxU ↦ by
    have hnonneg_g : ∀ g : poleStabilizerSubgroup v, 0 ≤ f (Convex.toHomeomorphSphere g.1 x) :=
      fun g ↦ nonneg_of_sphereLastSignChangeRadius_lt (v := v) (by
        calc sphereGeodesicDist v (Convex.toHomeomorphSphere g.1 x)
            = sphereGeodesicDist (Convex.toHomeomorphSphere g.1 v)
                (Convex.toHomeomorphSphere g.1 x) := by
              rw [toHomeomorphSphere_poleStabilizer_self g.2]
          _ = sphereGeodesicDist v x := sphereGeodesicDist_toHomeomorphSphere g.1 v x
          _ > r := hxU)
    have hcont_g : Continuous (fun g : poleStabilizerSubgroup v ↦
        f (Convex.toHomeomorphSphere g.1 x)) :=
      hf_poly.continuous.comp (Convex.continuous_toHomeomorphSphere_prod.comp
        (continuous_subtype_val.prodMk continuous_const))
    exact congrFun ((hcont_g.ae_eq_iff_eq H.haarMeasure continuous_const).mp
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg_g)
        (hcont_g.integrable_of_hasCompactSupport (.of_compactSpace _))).mp
        (by change sphereSymmetrize v f x = 0; rw [hsymm, Pi.zero_apply]))) 1
  rcases hf_poly with ⟨Y, hY⟩
  have hP_exists : ∀ k : ℕ, ∃ Pk : MvPolynomial (Fin (d + 1)) ℝ,
      Pk.totalDegree ≤ k ∧ MvPolynomial.sphereEval Pk = (Y k : C(S, ℝ)) := fun k ↦ by
    rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (Y k).2 with ⟨Pk, hPk, hPkeq⟩
    exact ⟨Pk, (MvPolynomial.mem_harmonicSubmodule_iff.mp hPk).1.totalDegree_le, hPkeq⟩
  choose P hP_deg hP_eq using hP_exists
  let Psum : MvPolynomial (Fin (d + 1)) ℝ := ∑ k ∈ Finset.range (N + 1), P k
  have hPsum_eq : ∀ x : S, f x = MvPolynomial.eval (x : E) Psum := fun x ↦ by
    rw [hY x, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkx := congrArg (fun φ : C(S, ℝ) ↦ φ x) (hP_eq k).symm
    rwa [MvPolynomial.sphereEval_apply] at hkx
  ext y; rw [Pi.zero_apply]
  by_cases hyU : y ∈ U
  · exact hf_zero_U y hyU
  · let p : S := -v
    set c : ℝ := ⟪(y : E), (p : E)⟫
    let yPerp : E := (y : E) - c • (p : E)
    have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
    have hyPerp_orth : ⟪(p : E), yPerp⟫ = 0 := by
      simp [yPerp, inner_sub_right, inner_smul_right, hp_norm, real_inner_comm (p : E) (y : E), c]
    have hnorm_sq : ‖yPerp‖ ^ 2 = 1 - c ^ 2 := by
      have h1 : ‖(y : E)‖ ^ 2 = c ^ 2 + ‖yPerp‖ ^ 2 := by
        rw [show (y : E) = c • (p : E) + yPerp by simp [yPerp], norm_add_sq_real, inner_smul_left,
          hyPerp_orth]; simp [norm_smul, hp_norm]
      rw [norm_eq_of_mem_sphere y, one_pow] at h1; linarith
    let mkUnit (w : E) (hw : w ≠ 0) : S := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
    have hq_unit : ∃ (q : S) (hq : ⟪(p : E), (q : E)⟫ = 0), yPerp = ‖yPerp‖ • (q : E) := by
      by_cases hyPerp0 : yPerp = 0
      · have hp0 : (p : E) ≠ 0 := by intro h; simp [h] at hp_norm
        have horth_ne : (ℝ ∙ (p : E))ᗮ ≠ ⊥ := fun hbot ↦ by
          have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p : E))
          rw [hbot, finrank_bot, add_zero, finrank_span_singleton hp0,
            finrank_euclideanSpace_fin] at hsum; omega
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        exact ⟨mkUnit w hw_ne, by rw [inner_smul_right, real_inner_comm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw_mem, mul_zero],
          by simp [hyPerp0]⟩
      · refine ⟨mkUnit yPerp hyPerp0, by rw [inner_smul_right, hyPerp_orth, mul_zero], ?_⟩
        change yPerp = ‖yPerp‖ • (‖yPerp‖⁻¹ • yPerp)
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hyPerp0), one_smul]
    obtain ⟨q, hq, hyPerp_q⟩ := hq_unit
    let t₀ : ℝ := Real.arccos c / (2 * Real.pi)
    have h2pi : 2 * Real.pi * t₀ = Real.arccos c := mul_div_cancel₀ _ (by positivity)
    have hγt₀ : greatCircle p q hq (2 * Real.pi * t₀) = y := Subtype.ext <| by
      have hcy : ⟪(y : E), (p : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le]
        simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (y : E) (p : E)
      rw [coe_greatCircle_apply, h2pi, Real.cos_arccos hcy.1 hcy.2, Real.sin_arccos, ← hnorm_sq,
        Real.sqrt_sq (norm_nonneg yPerp), ← hyPerp_q]; simp [yPerp, c]
    let γ : ℝ → S := fun t ↦ greatCircle p q hq (2 * Real.pi * t)
    have hγ_cont : Continuous γ := Continuous.subtype_mk (by
      rw [show (fun t : ℝ ↦ (γ t : E)) = fun t ↦
          Real.cos (2 * Real.pi * t) • (p : E) + Real.sin (2 * Real.pi * t) • (q : E) from
        funext fun t ↦ coe_greatCircle_apply p q hq (2 * Real.pi * t)]; fun_prop) _
    have hγ0 : γ 0 = p := Subtype.ext (by simp [γ])
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hγ_cont) 0
      (by rw [Set.mem_preimage, hγ0]; exact hnegv_mem)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    let gCircle : AddCircle (1 : ℝ) → ℝ :=
      liftAddCircleOne (fun t : ℝ ↦ MvPolynomial.eval (γ t : E) Psum) fun k t ↦
        congrArg (fun u : S ↦ MvPolynomial.eval (u : E) Psum)
          (greatCircle_two_pi_mul_add_int p q hq k t)
    have hgCircle_zero : gCircle = 0 := by
      by_contra hne
      obtain ⟨t, ht, hgt⟩ :=
        (isRealTrigPoly_eval_greatCircle p q hq Psum).exists_Ioo_ne_zero hne (by linarith : -ε < ε)
      exact hgt ((show gCircle (t : AddCircle (1 : ℝ)) = f (γ t) by
        rw [hPsum_eq (γ t)]; rfl).trans (hf_zero_U (γ t) (hball ht)))
    rw [show f y = gCircle (t₀ : AddCircle (1 : ℝ)) by
      dsimp only [gCircle, liftAddCircleOne]; rw [← hγt₀, hPsum_eq (γ t₀)]; rfl,
      hgCircle_zero, Pi.zero_apply]

end SymmetrizationAndHarmonics

end Papers.arxiv_2606_02299
