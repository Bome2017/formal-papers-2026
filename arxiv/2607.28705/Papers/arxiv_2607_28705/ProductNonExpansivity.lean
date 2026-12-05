module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu and Guting Wang,
   "Shadowing and metric expansivity on Fréchet spaces", arXiv:2607.28705 (staged 2026-07-30),
   https://arxiv.org/abs/2607.28705. Original paper copyright (c) 2026 Xinxing Wu and Guting Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, lemmas, theorems, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.ProductDual
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot

/-!
# Metric Expansivity on Countable Products of Finite-Dimensional Normed Spaces

This module formalizes the non-existence of metrically positively expansive continuous linear
operators and metrically expansive continuous linear automorphisms on countably infinite products of
nontrivial finite-dimensional normed spaces over a complete nontrivially normed field, with respect
to any metric compatible with the product topology. All declarations reside in
`namespace Papers.arxiv_2607_28705`.

The proof reduces metric expansivity on `∀ i, E i` via continuous duality
(`StrongDual.piEquivDirectSumDual`) to the existence of nonzero algebraic linear functionals on an
infinite-dimensional vector space `V` bounded along forward (`ℕ`) or two-sided (`ℤ`) orbits of a
finite-dimensional subspace `W`. Those algebraic orbit-boundedness lemmas are established through
the structure theorem for finitely generated modules over the principal ideal domains `Polynomial 𝕜`
and `LaurentPolynomial 𝕜`.

## Main declarations

- `Papers.arxiv_2607_28705.MetricallyPositivelyExpansive`,
  `Papers.arxiv_2607_28705.MetricallyExpansive`: metric positive expansivity of `T : X → X` and
  two-sided metric expansivity of `T : X ≃ X` with respect to an explicit `MetricSpace X`
  structure.
- `Papers.arxiv_2607_28705.metricallyPositivelyExpansive_iff_isPositivelyExpansive`,
  `Papers.arxiv_2607_28705.metricallyExpansive_iff_isTwoSidedExpansive`: equivalence with
  `Dynamics.IsPositivelyExpansive` and `Dynamics.IsTwoSidedExpansive`.
- `Papers.arxiv_2607_28705.pid_finite_module_structure`: decomposition of a finitely generated
  module over a principal ideal domain into
  `(Fin r → R) × ⨁ i : Fin m, R ⧸ Ideal.span {a i}` with nonzero nonunit invariant/elementary
  divisors `a i`.
- `Papers.arxiv_2607_28705.laurentPolynomial_isDomain_isPrincipalIdealRing`:
  `LaurentPolynomial 𝕜` over a field `𝕜` is an integral domain and a principal ideal ring.
- `Papers.arxiv_2607_28705.exists_nonzero_dual_bddAbove_nat_iterates`,
  `Papers.arxiv_2607_28705.exists_nonzero_dual_bddAbove_int_iterates`: existence of nonzero
  algebraic linear functionals on an infinite-dimensional vector space bounded along forward (`ℕ`)
  or two-sided (`ℤ`) orbits of a finite-dimensional subspace.
- `Papers.arxiv_2607_28705.exists_forall_eq_sum_support_dual`,
  `Papers.arxiv_2607_28705.exists_forall_eq_finsum_dual`: coordinatewise representation of
  algebraic linear functionals on an algebraic direct sum `⨁ i, X i`.
- `Papers.arxiv_2607_28705.supportedDualSubmodule`,
  `Papers.arxiv_2607_28705.finite_supportedDualSubmodule`,
  `Papers.arxiv_2607_28705.surjective_dual_eval_of_finiteDimensional`,
  `Papers.arxiv_2607_28705.exists_pi_apply_eq_finsum_of_dual_directSum`,
  `Papers.arxiv_2607_28705.exists_dual_coord_norm_bound_pi_finset`: finite-coordinate scope
  lemmas isolating the three uses of finite-dimensionality of `E i`.
- `Papers.arxiv_2607_28705.exists_compatibleMetric_countable_product`: existence of a
  `MetricSpace` structure on a countable product `∀ i, E i` of normed spaces compatible with
  `Pi.topologicalSpace`.
- `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_of_countable_product`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_of_countable_product`: absence of metrically
  positively expansive continuous linear operators and metrically expansive continuous linear
  automorphisms on countably infinite products of nontrivial finite-dimensional normed spaces.
- `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_pi`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_int_pi`,
  `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_real_uniformMetric`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_int_real_uniformMetric`,
  `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_complex_uniformMetric`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_int_complex_uniformMetric`,
  `Papers.arxiv_2607_28705.bilateralShiftCLE`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_bilateralShiftCLE_real`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_bilateralShiftCLE_complex`: specialization to
  `ℤ → 𝕜` and concrete non-expansivity witnesses on `ℤ → ℝ` and `ℤ → ℂ`.

## Source correspondence

Corresponds to Section 4 (, lines 861–1705) of
`JFA-2026-01R1-AMS-submission.tex`:

- Section 4 opening definitions (lines 863–875):
  `Papers.arxiv_2607_28705.MetricallyPositivelyExpansive`,
  `Papers.arxiv_2607_28705.metricallyPositivelyExpansive_def`,
  `Papers.arxiv_2607_28705.metricallyPositivelyExpansive_iff`,
  `Papers.arxiv_2607_28705.MetricallyExpansive`,
  `Papers.arxiv_2607_28705.metricallyExpansive_def`,
  `Papers.arxiv_2607_28705.metricallyExpansive_iff`,
  `Papers.arxiv_2607_28705.metricallyPositivelyExpansive_iff_isPositivelyExpansive`,
  `Papers.arxiv_2607_28705.metricallyExpansive_iff_isTwoSidedExpansive`.
- : `Papers.arxiv_2607_28705.pid_finite_module_structure`.
- :
  `Papers.arxiv_2607_28705.laurentPolynomial_isDomain_isPrincipalIdealRing`.
- :
  `Papers.arxiv_2607_28705.exists_nonzero_dual_bddAbove_nat_iterates`.
- :
  `Papers.arxiv_2607_28705.exists_nonzero_dual_bddAbove_int_iterates`.
- :
  `Papers.arxiv_2607_28705.exists_forall_eq_sum_support_dual`,
  `Papers.arxiv_2607_28705.exists_forall_eq_finsum_dual`.
- :
  `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_of_countable_product`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_of_countable_product`,
  `Papers.arxiv_2607_28705.exists_compatibleMetric_countable_product`.
- :
  `Papers.arxiv_2607_28705.supportedDualSubmodule`,
  `Papers.arxiv_2607_28705.supportedDualSubmodule_def`,
  `Papers.arxiv_2607_28705.mem_supportedDualSubmodule_iff`,
  `Papers.arxiv_2607_28705.finite_supportedDualSubmodule`,
  `Papers.arxiv_2607_28705.surjective_dual_eval_of_finiteDimensional`,
  `Papers.arxiv_2607_28705.exists_pi_apply_eq_finsum_of_dual_directSum`,
  `Papers.arxiv_2607_28705.exists_dual_coord_norm_bound_pi_finset`.
- :
  `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_pi`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_int_pi`,
  `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_real_uniformMetric`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_int_real_uniformMetric`,
  `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_complex_uniformMetric`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_int_complex_uniformMetric`,
  `Papers.arxiv_2607_28705.bilateralShiftCLE`,
  `Papers.arxiv_2607_28705.bilateralShiftCLE_apply`,
  `Papers.arxiv_2607_28705.bilateralShiftCLE_symm_apply`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_bilateralShiftCLE_real`,
  `Papers.arxiv_2607_28705.not_metricallyExpansive_bilateralShiftCLE_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_28705

open DirectSum Dynamics Filter LaurentPolynomial Module Topology

/-! ### Metric expansivity definitions and topological dynamics bridge -/

section MetricExpansivity

/-- A map `T : X → X` is metrically positively expansive with respect to a metric `m` on `X` if
there exists `δ > 0` such that any two distinct points `x ≠ y` are separated by at least `δ` under
some forward iterate `T^[n]` (`n : ℕ`). -/
def MetricallyPositivelyExpansive {X : Type*} (m : MetricSpace X) (T : X → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℕ, δ ≤ @dist X m.toDist (T^[n] x) (T^[n] y)

/-- Definitional unfolding of `Dynamics.MetricallyPositivelyExpansive`. -/
lemma metricallyPositivelyExpansive_def {X : Type*} (m : MetricSpace X) (T : X → X) :
    MetricallyPositivelyExpansive m T =
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℕ, δ ≤ @dist X m.toDist (T^[n] x) (T^[n] y)) :=
  rfl

@[simp, grind =]
lemma metricallyPositivelyExpansive_iff {X : Type*} {m : MetricSpace X} {T : X → X} :
    MetricallyPositivelyExpansive m T ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℕ, δ ≤ @dist X m.toDist (T^[n] x) (T^[n] y) :=
  Iff.rfl

/-- A bijection `T : X ≃ X` is metrically expansive with respect to a metric `m` on `X` if there
exists `δ > 0` such that any two distinct points `x ≠ y` are separated by at least `δ` under some
integer iterate `T ^ n` (`n : ℤ`). -/
def MetricallyExpansive {X : Type*} (m : MetricSpace X) (T : X ≃ X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℤ, δ ≤ @dist X m.toDist ((T ^ n) x) ((T ^ n) y)

/-- Definitional unfolding of `Dynamics.MetricallyExpansive`. -/
lemma metricallyExpansive_def {X : Type*} (m : MetricSpace X) (T : X ≃ X) :
    MetricallyExpansive m T =
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℤ, δ ≤ @dist X m.toDist ((T ^ n) x) ((T ^ n) y)) :=
  rfl

@[simp, grind =]
lemma metricallyExpansive_iff {X : Type*} {m : MetricSpace X} {T : X ≃ X} :
    MetricallyExpansive m T ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℤ, δ ≤ @dist X m.toDist ((T ^ n) x) ((T ^ n) y) :=
  Iff.rfl

/-- Equivalence between `Dynamics.MetricallyPositivelyExpansive` (formulated with `δ ≤ dist`) and
`Dynamics.IsPositivelyExpansive` on the underlying `PseudoMetricSpace` (formulated with strict
separation beyond `c > 0`). -/
theorem metricallyPositivelyExpansive_iff_isPositivelyExpansive {X : Type*} (m : MetricSpace X)
    (T : X → X) :
    MetricallyPositivelyExpansive m T ↔
      @Dynamics.IsPositivelyExpansive X m.toPseudoMetricSpace T := by
  let _ : PseudoMetricSpace X := m.toPseudoMetricSpace
  rw [metricallyPositivelyExpansive_iff, Dynamics.isPositivelyExpansive_iff]
  simp only [Dynamics.isPositivelyExpansiveWith_iff_exists_gt]
  refine ⟨fun ⟨δ, hδ, hexp⟩ ↦ ⟨δ / 2, half_pos hδ, fun x y hxy ↦ ?_⟩,
    fun ⟨c, hc, hexp⟩ ↦ ⟨c, hc, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := hexp x y hxy
    exact ⟨n, lt_of_lt_of_le (half_lt_self hδ) hn⟩
  · obtain ⟨n, hn⟩ := hexp hxy
    exact ⟨n, le_of_lt hn⟩

private lemma homeomorph_toEquiv_zpow_apply {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℤ)
    (x : X) : (T.toEquiv ^ n) x = (T ^ n) x := by
  let hom : (X ≃ₜ X) →* Equiv.Perm X :=
    { toFun := Homeomorph.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (DFunLike.congr_fun (map_zpow hom T n) x).symm

/-- For any self-homeomorphism `T` with respect to the topology induced by `m : MetricSpace X`,
`Dynamics.MetricallyExpansive m T.toEquiv` is equivalent to `Dynamics.IsTwoSidedExpansive` on the
underlying `PseudoMetricSpace`. -/
theorem metricallyExpansive_iff_isTwoSidedExpansive {X : Type*} (m : MetricSpace X)
    (T : @Homeomorph X X m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace) :
    MetricallyExpansive m T.toEquiv ↔
      @Dynamics.IsTwoSidedExpansive X m.toPseudoMetricSpace T := by
  let _ : PseudoMetricSpace X := m.toPseudoMetricSpace
  rw [metricallyExpansive_iff, Dynamics.isTwoSidedExpansive_iff]
  simp only [Dynamics.isTwoSidedExpansiveWith_iff_exists_gt]
  refine ⟨fun ⟨δ, hδ, hexp⟩ ↦ ⟨δ / 2, half_pos hδ, fun x y hxy ↦ ?_⟩,
    fun ⟨c, hc, hexp⟩ ↦ ⟨c, hc, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := hexp x y hxy
    rw [homeomorph_toEquiv_zpow_apply, homeomorph_toEquiv_zpow_apply] at hn
    exact ⟨n, lt_of_lt_of_le (half_lt_self hδ) hn⟩
  · obtain ⟨n, hn⟩ := hexp hxy
    refine ⟨n, ?_⟩
    rw [homeomorph_toEquiv_zpow_apply, homeomorph_toEquiv_zpow_apply]
    exact le_of_lt hn

end MetricExpansivity

/-! ### Structure theorem for finitely generated modules over a PID -/

/-- Every finitely generated module `M` over a principal ideal domain `R` is `R`-linearly
isomorphic to `(Fin r → R) × ⨁ i : Fin m, R ⧸ Ideal.span {a i}` for some `r, m : ℕ` and nonzero
nonunit elements `a i : R`. -/
theorem pid_finite_module_structure {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r m : ℕ) (a : Fin m → R),
      (∀ i, a i ≠ 0 ∧ ¬ IsUnit (a i)) ∧
        Nonempty (M ≃ₗ[R] (Fin r → R) × ⨁ i : Fin m, R ⧸ Ideal.span {a i}) := by
  classical
  obtain ⟨r, ι, hfin, p, hp, e, ⟨iso⟩⟩ := Module.equiv_free_prod_directSum R M
  let _ : Fintype ι := hfin
  let S := {i : ι // e i ≠ 0}
  let m := Fintype.card S
  let eqv : S ≃ Fin m := Fintype.equivFin S
  let a : Fin m → R := fun k ↦ p (eqv.symm k).1 ^ e (eqv.symm k).1
  have ha : ∀ k : Fin m, a k ≠ 0 ∧ ¬ IsUnit (a k) := fun k ↦ by
    let j : S := eqv.symm k
    have hj : e j.1 ≠ 0 := j.2
    refine ⟨pow_ne_zero (e j.1) (hp j.1).ne_zero, fun hu ↦ ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hmul : IsUnit (p j.1 * p j.1 ^ d) := by
      simpa only [a, j, hd, pow_succ'] using hu
    exact (hp j.1).not_isUnit (isUnit_of_mul_isUnit_left hmul)
  let N : ι → Type _ := fun i ↦ R ⧸ Ideal.span {p i ^ e i}
  have htriv : ∀ (i : ι), e i = 0 → ∀ x : N i, x = 0 := fun i hi x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | _ x₀ =>
      rw [Submodule.Quotient.mk_eq_zero, hi, pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  let restrictEquiv : (∀ i : ι, N i) ≃ₗ[R] (∀ j : S, N j.1) :=
    { toFun := fun f j ↦ f j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g i ↦ if h : e i ≠ 0 then g ⟨i, h⟩ else 0
      left_inv := fun f ↦ funext fun i ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · push Not at h
          exact (htriv i h (f i)).symm
      right_inv := fun g ↦ funext fun j ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · exact False.elim (h j.2) }
  let reindexEquiv : (∀ j : S, N j.1) ≃ₗ[R] (∀ k : Fin m, R ⧸ Ideal.span {a k}) :=
    (LinearEquiv.piCongrRight fun j : S ↦
      Submodule.quotEquivOfEq _ _ (by simp [a])).trans
      (LinearEquiv.piCongrLeft R (fun k : Fin m ↦ R ⧸ Ideal.span {a k}) eqv)
  let freeEquiv : (Fin r →₀ R) ≃ₗ[R] (Fin r → R) := Finsupp.linearEquivFunOnFinite R R (Fin r)
  let torEquiv : (⨁ i : ι, R ⧸ (R ∙ p i ^ e i)) ≃ₗ[R] ⨁ k : Fin m, R ⧸ Ideal.span {a k} :=
    (DFinsupp.linearEquivFunOnFintype (R := R)).trans <|
      restrictEquiv.trans <|
        reindexEquiv.trans (DFinsupp.linearEquivFunOnFintype (R := R)).symm
  exact ⟨r, m, a, ha, ⟨iso.trans (freeEquiv.prodCongr torEquiv)⟩⟩

/-! ### Principal ideal domain property of Laurent polynomials -/

/-- Over any field `𝕜`, the Laurent polynomial ring `LaurentPolynomial 𝕜` is both an integral
domain and a principal ideal ring. -/
theorem laurentPolynomial_isDomain_isPrincipalIdealRing (𝕜 : Type*) [Field 𝕜] :
    IsDomain (LaurentPolynomial 𝕜) ∧ IsPrincipalIdealRing (LaurentPolynomial 𝕜) := by
  refine ⟨inferInstance, ⟨fun J ↦ ?_⟩⟩
  let I : Ideal (Polynomial 𝕜) := J.under (Polynomial 𝕜)
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal I
  refine ⟨algebraMap (Polynomial 𝕜) (LaurentPolynomial 𝕜) p, ?_⟩
  rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial 𝕜))
    (LaurentPolynomial 𝕜) J]
  change Ideal.map (algebraMap (Polynomial 𝕜) (LaurentPolynomial 𝕜)) I = _
  rw [hp, Ideal.map_span, Set.image_singleton]

/-! ### Bounded orbit functionals and dual of algebraic direct sums -/

section OrbitBoundedFunctionals

/-- Shared PID-module engine producing a nonzero `𝕜`-linear functional on an infinite-dimensional
space `V` whose values on `{φ (t n) v | n : ι}` are constant (or zero) for all `v ∈ W`. -/
private lemma exists_nonzero_dual_bddAbove_of_pid_algebra {𝕜 R V ι : Type*} [NormedField 𝕜]
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra 𝕜 R]
    [AddCommGroup V] [Module 𝕜 V] (hinf : ¬ Module.Finite 𝕜 V)
    (hquot : ∀ a : R, a ≠ 0 → Module.Finite 𝕜 (R ⧸ Ideal.span {a}))
    (φ : R →ₐ[𝕜] (V →ₗ[𝕜] V)) (σ : R →ₐ[𝕜] 𝕜) (t : ι → R) (ht : ∀ n : ι, σ (t n) = 1)
    (W : Submodule 𝕜 V) [Module.Finite 𝕜 W] :
    ∃ Λ : Module.Dual 𝕜 V, Λ ≠ 0 ∧
      ∀ v ∈ W, BddAbove (Set.range fun n : ι ↦ ‖Λ (φ (t n) v)‖) := by
  classical
  let instModR : Module R V := Module.compHom V φ.toRingHom
  have hcv_eq : ∀ (c : 𝕜) (v : V), c • v = @HSMul.hSMul R V V (@instHSMul R V instModR.toSMul)
      (c • (1 : R)) v := fun c v ↦ by
    change c • v = φ (c • (1 : R)) v
    rw [map_smul, map_one, LinearMap.smul_apply]
    rfl
  obtain ⟨sW, hsW⟩ := Module.Finite.fg_top (R := 𝕜) (M := W)
  let S : Finset V := sW.image Subtype.val
  let MW : @Submodule R V _ _ instModR := @Submodule.span R V _ _ instModR (S : Set V)
  let MW_V : Submodule 𝕜 V :=
    { carrier := MW
      add_mem' := MW.add_mem
      zero_mem' := MW.zero_mem
      smul_mem' := fun c x hx ↦ by
        rw [hcv_eq c x]
        exact MW.smul_mem (c • (1 : R)) hx }
  have hW_sub : ∀ v ∈ W, v ∈ MW := fun v hv ↦ by
    have hmem : (⟨v, hv⟩ : W) ∈ Submodule.span 𝕜 (sW : Set W) := by
      rw [hsW]; exact Submodule.mem_top
    have himg : v ∈ Submodule.span 𝕜 (S : Set V) := by
      have hmap : v ∈ Submodule.map W.subtype (Submodule.span 𝕜 (sW : Set W)) :=
        Submodule.mem_map_of_mem hmem
      rw [Submodule.map_span] at hmap
      have hset : W.subtype '' (sW : Set W) = (S : Set V) := by
        simp [S, Finset.coe_image]
      rwa [hset] at hmap
    have hsubS : (S : Set V) ⊆ MW_V :=
      @Submodule.subset_span R V _ _ instModR (S : Set V)
    exact (Submodule.span_le (p := MW_V)).mpr hsubS himg
  by_cases htop : MW = ⊤
  · have hfg : (@Top.top (@Submodule R V _ _ instModR) _).FG :=
      htop ▸ @Submodule.fg_span R V _ _ instModR (S : Set V) (Finset.finite_toSet S)
    have instFinR : @Module.Finite R V _ _ instModR :=
      (@Module.finite_def R V _ _ instModR).mpr hfg
    obtain ⟨r, m, a, ha, ⟨Φ⟩⟩ :=
      @pid_finite_module_structure R V _ _ _ _ instModR instFinR
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exfalso
        have _ : ∀ i : Fin m, Module.Finite 𝕜 (R ⧸ Ideal.span {a i}) :=
          fun i ↦ hquot (a i) (ha i).1
        let torK : (⨁ i : Fin m, R ⧸ Ideal.span {a i}) ≃ₗ[𝕜]
            ∀ i : Fin m, R ⧸ Ideal.span {a i} :=
          DFinsupp.linearEquivFunOnFintype (R := 𝕜)
        have _ : Module.Finite 𝕜 (⨁ i : Fin m, R ⧸ Ideal.span {a i}) :=
          Module.Finite.equiv torK.symm
        have _ : Module.Finite 𝕜 (Fin 0 → R) := inferInstance
        have _ : Module.Finite 𝕜 ((Fin 0 → R) × ⨁ i : Fin m, R ⧸ Ideal.span {a i}) :=
          inferInstance
        let ΦK : V ≃ₗ[𝕜] (Fin 0 → R) × ⨁ i : Fin m, R ⧸ Ideal.span {a i} :=
          { toEquiv := Φ.toEquiv
            map_add' := Φ.map_add
            map_smul' := fun c v ↦ by
              change Φ (c • v) = c • Φ v
              rw [hcv_eq c v, Φ.map_smul (c • (1 : R)) v, smul_assoc, one_smul] }
        exact hinf (Module.Finite.equiv ΦK.symm)
      · exact hpos
    let i₀ : Fin r := ⟨0, hr⟩
    let πR : @LinearMap R R _ _ (RingHom.id R) V R _ _ instModR _ :=
      (LinearMap.proj i₀).comp
        ((@LinearMap.fst R (Fin r → R) (⨁ i : Fin m, R ⧸ Ideal.span {a i}) _ _ _ _ _).comp
          Φ.toLinearMap)
    let πK : V →ₗ[𝕜] R :=
      { toFun := πR
        map_add' := πR.map_add
        map_smul' := fun c v ↦ by
          dsimp only [RingHom.id_apply]
          rw [hcv_eq c v, πR.map_smul (c • (1 : R)) v, smul_assoc, one_smul] }
    let Λ : Module.Dual 𝕜 V := σ.toLinearMap.comp πK
    have hΛ_ne : Λ ≠ 0 := by
      intro h0
      let u : V := Φ.symm (Pi.single i₀ 1, 0)
      have hval : Λ u = 1 := by
        change σ (πR u) = 1
        have hπ : πR u = 1 := by simp [πR, u]
        rw [hπ, map_one]
      have hzero : Λ u = 0 := by rw [h0]; rfl
      exact one_ne_zero (hval.symm.trans hzero)
    refine ⟨Λ, hΛ_ne, fun v _ ↦ ⟨‖σ (πR v)‖, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have hconst : Λ (φ (t n) v) = σ (πR v) := by
      have hπ_tn : πR (φ (t n) v) = t n * πR v := by
        have h := πR.map_smul (t n) v
        rw [smul_eq_mul] at h
        exact h
      change σ (πR (φ (t n) v)) = σ (πR v)
      rw [hπ_tn, map_mul, ht n, one_mul]
    exact le_of_eq (congrArg norm hconst)
  · have hlt : MW_V < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro hMW_top
      apply htop
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ MW_V := by rw [hMW_top]; exact Submodule.mem_top
      exact hx
    obtain ⟨Λ, hΛ_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top MW_V hlt
    refine ⟨Λ, hΛ_ne, fun v hv ↦ ⟨0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have hmem : φ (t n) v ∈ MW_V := MW.smul_mem (t n) (hW_sub v hv)
    have h0 : Λ (φ (t n) v) = 0 := LinearMap.mem_ker.mp (hker hmem)
    dsimp only
    rw [h0, norm_zero]

private lemma finite_quotient_polynomial {𝕜 : Type*} [Field 𝕜] (a : Polynomial 𝕜) (ha : a ≠ 0) :
    Module.Finite 𝕜 (Polynomial 𝕜 ⧸ Ideal.span {a}) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis ha).basis

/-- For any linear operator `T₀ : V →ₗ[𝕜] V` on an infinite-dimensional vector space `V` over a
normed field `𝕜` and any finite-dimensional subspace `W ≤ V`, there exists a nonzero algebraic
linear functional `Λ : Module.Dual 𝕜 V` whose forward orbit evaluations `n ↦ ‖Λ ((T₀ ^ n) v)‖`
(`n : ℕ`) are bounded above for every `v ∈ W`. -/
theorem exists_nonzero_dual_bddAbove_nat_iterates {𝕜 V : Type*} [NormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (hinf : ¬ Module.Finite 𝕜 V) (T₀ : V →ₗ[𝕜] V)
    (W : Submodule 𝕜 V) [Module.Finite 𝕜 W] :
    ∃ Λ : Module.Dual 𝕜 V, Λ ≠ 0 ∧
      ∀ v ∈ W, BddAbove (Set.range fun n : ℕ ↦ ‖Λ ((T₀ ^ n) v)‖) := by
  let φ : Polynomial 𝕜 →ₐ[𝕜] (V →ₗ[𝕜] V) := Polynomial.aeval T₀
  let σ : Polynomial 𝕜 →ₐ[𝕜] 𝕜 := Polynomial.aeval (1 : 𝕜)
  obtain ⟨Λ, hΛ_ne, hbdd⟩ := exists_nonzero_dual_bddAbove_of_pid_algebra hinf
    finite_quotient_polynomial φ σ (fun n : ℕ ↦ Polynomial.X ^ n)
    (fun n ↦ by simp [σ]) W
  refine ⟨Λ, hΛ_ne, fun v hv ↦ ?_⟩
  have heq : (fun n : ℕ ↦ ‖Λ ((T₀ ^ n) v)‖) =
      (fun n : ℕ ↦ ‖Λ (φ (Polynomial.X ^ n) v)‖) := by
    funext n
    simp [φ]
  rw [heq]
  exact hbdd v hv

private lemma exists_eq_X_pow_mul_coeff_zero_ne_zero {𝕜 : Type*} [Field 𝕜] {p : Polynomial 𝕜}
    (hp : p ≠ 0) :
    ∃ (k : ℕ) (b : Polynomial 𝕜), b ≠ 0 ∧ b.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ k * b := by
  suffices ∀ d : ℕ, ∀ q : Polynomial 𝕜, q.natDegree = d → q ≠ 0 →
      ∃ (k : ℕ) (b : Polynomial 𝕜), b ≠ 0 ∧ b.coeff 0 ≠ 0 ∧ q = Polynomial.X ^ k * b from
    this p.natDegree p rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro q hdeg hq
    by_cases h0 : q.coeff 0 ≠ 0
    · exact ⟨0, q, hq, h0, by simp⟩
    · push Not at h0
      have hdiv_eq : Polynomial.X * q.divX = q := by
        have h := Polynomial.X_mul_divX_add q
        rwa [h0, map_zero, add_zero] at h
      have hdiv_ne : q.divX ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hdiv_eq
        exact hq hdiv_eq.symm
      have hdeg_lt : q.divX.natDegree < d := by
        have hdeg_eq : d = 1 + q.divX.natDegree := by
          calc d = q.natDegree := hdeg.symm
            _ = (Polynomial.X * q.divX).natDegree := congrArg Polynomial.natDegree hdiv_eq.symm
            _ = 1 + q.divX.natDegree := by
              rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hdiv_ne, Polynomial.natDegree_X]
        omega
      obtain ⟨k, b, hb_ne, hb0, hb_eq⟩ := ih q.divX.natDegree hdeg_lt q.divX rfl hdiv_ne
      exact ⟨k + 1, b, hb_ne, hb0, by rw [← hdiv_eq, hb_eq, pow_succ', mul_assoc]⟩

private lemma finite_quotient_laurentPolynomial {𝕜 : Type*} [Field 𝕜] (a : LaurentPolynomial 𝕜)
    (ha : a ≠ 0) :
    Module.Finite 𝕜 (LaurentPolynomial 𝕜 ⧸ Ideal.span {a}) := by
  obtain ⟨N, p, hp_eq⟩ := LaurentPolynomial.exists_T_pow a
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, map_zero] at hp_eq
    exact ha ((IsUnit.mul_left_eq_zero (LaurentPolynomial.isUnit_T (N : ℤ))).mp hp_eq.symm)
  obtain ⟨k, b, hb_ne, hb0, hb_eq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hp_ne
  have ha_eq : a = b.toLaurent * LaurentPolynomial.T ((k : ℤ) - (N : ℤ)) := by
    apply (LaurentPolynomial.isUnit_T (N : ℤ)).mul_left_inj.mp
    rw [← hp_eq, hb_eq, map_mul, Polynomial.toLaurent_X_pow, mul_comm (LaurentPolynomial.T k),
      mul_assoc, ← LaurentPolynomial.T_add, sub_add_cancel]
  have hspan_eq : Ideal.span {a} = Ideal.span {b.toLaurent} := by
    rw [ha_eq]
    exact Ideal.span_singleton_mul_right_unit
      (LaurentPolynomial.isUnit_T ((k : ℤ) - (N : ℤ))) b.toLaurent
  let u : Polynomial 𝕜 := -Polynomial.C (b.coeff 0)⁻¹ * b.divX
  let Q := LaurentPolynomial 𝕜 ⧸ Ideal.span {b.toLaurent}
  let mkQ : LaurentPolynomial 𝕜 →ₐ[𝕜] Q := Ideal.Quotient.mkₐ 𝕜 (Ideal.span {b.toLaurent})
  let ψ : Polynomial 𝕜 →ₐ[𝕜] Q := mkQ.comp Polynomial.toLaurentAlg
  have hT_neg_one : mkQ (LaurentPolynomial.T (-1)) = ψ u := by
    have hb_div : LaurentPolynomial.T 1 * b.divX.toLaurent +
        LaurentPolynomial.C (b.coeff 0) = b.toLaurent := by
      have h := congrArg Polynomial.toLaurent (Polynomial.X_mul_divX_add b)
      simpa only [map_add, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C] using h
    have hdiff : (LaurentPolynomial.T (-1) - u.toLaurent) * LaurentPolynomial.T 1 =
        LaurentPolynomial.C (b.coeff 0)⁻¹ * b.toLaurent := by
      have huL : u.toLaurent =
          -LaurentPolynomial.C (b.coeff 0)⁻¹ * b.divX.toLaurent := by
        simp [u]
      have hCinv : LaurentPolynomial.C (b.coeff 0)⁻¹ * LaurentPolynomial.C (b.coeff 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
      calc (LaurentPolynomial.T (-1) - u.toLaurent) * LaurentPolynomial.T 1
          = LaurentPolynomial.T (-1 + 1) -
              (-LaurentPolynomial.C (b.coeff 0)⁻¹ *
                (b.divX.toLaurent * LaurentPolynomial.T 1)) := by
            rw [sub_mul, ← LaurentPolynomial.T_add, huL, mul_assoc]
        _ = 1 + LaurentPolynomial.C (b.coeff 0)⁻¹ *
              (LaurentPolynomial.T 1 * b.divX.toLaurent) := by
            rw [neg_add_cancel, LaurentPolynomial.T_zero, LaurentPolynomial.T_mul 1, neg_mul,
              sub_neg_eq_add]
        _ = 1 + LaurentPolynomial.C (b.coeff 0)⁻¹ *
              (b.toLaurent - LaurentPolynomial.C (b.coeff 0)) := by
            rw [← hb_div, add_sub_cancel_right]
        _ = LaurentPolynomial.C (b.coeff 0)⁻¹ * b.toLaurent := by
            rw [mul_sub, hCinv]
            ring
    have hmem : LaurentPolynomial.T (-1) - u.toLaurent ∈ Ideal.span {b.toLaurent} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨LaurentPolynomial.C (b.coeff 0)⁻¹ * LaurentPolynomial.T (-1), ?_⟩
      calc LaurentPolynomial.T (-1) - u.toLaurent
          = (LaurentPolynomial.T (-1) - u.toLaurent) * LaurentPolynomial.T 1 *
              LaurentPolynomial.T (-1) := by
            rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
        _ = b.toLaurent * (LaurentPolynomial.C (b.coeff 0)⁻¹ * LaurentPolynomial.T (-1)) := by
            rw [hdiff]
            ring
    exact Ideal.Quotient.eq.mpr hmem
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction f using LaurentPolynomial.induction_on_mul_T with
    | mul_T g n =>
      refine ⟨g * u ^ n, ?_⟩
      have hTn : (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial 𝕜) =
          LaurentPolynomial.T (-1) ^ n := by
        rw [LaurentPolynomial.T_pow, mul_neg_one]
      have hLHS : ψ (g * u ^ n) = ψ g * (ψ u) ^ n := by rw [map_mul, map_pow]
      have hRHS : mkQ (g.toLaurent * LaurentPolynomial.T (-(n : ℤ))) =
          ψ g * (mkQ (LaurentPolynomial.T (-1))) ^ n := by
        rw [hTn, map_mul, map_pow]
        rfl
      change ψ (g * u ^ n) = mkQ (g.toLaurent * LaurentPolynomial.T (-(n : ℤ)))
      rw [hLHS, hRHS, hT_neg_one]
  have hker : (Ideal.span {b}).restrictScalars 𝕜 ≤ LinearMap.ker ψ.toLinearMap := by
    intro g hg
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    rw [LinearMap.mem_ker]
    change mkQ (b * c).toLaurent = 0
    rw [map_mul, map_mul]
    have hb0_Q : mkQ b.toLaurent = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b.toLaurent)
    rw [hb0_Q, zero_mul]
  let barψ : (Polynomial 𝕜 ⧸ (Ideal.span {b}).restrictScalars 𝕜) →ₗ[𝕜] Q :=
    Submodule.liftQ ((Ideal.span {b}).restrictScalars 𝕜) ψ.toLinearMap hker
  have hbar_surj : Function.Surjective barψ := fun q ↦ by
    obtain ⟨g, rfl⟩ := hψ_surj q
    exact ⟨Submodule.Quotient.mk g, rfl⟩
  have _ : Module.Finite 𝕜 (Polynomial 𝕜 ⧸ (Ideal.span {b}).restrictScalars 𝕜) :=
    finite_quotient_polynomial b hb_ne
  have _ : Module.Finite 𝕜 Q := Module.Finite.of_surjective barψ hbar_surj
  exact Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ hspan_eq).restrictScalars 𝕜).symm

/-- For any bijective linear operator `T₀ : V →ₗ[𝕜] V` on an infinite-dimensional vector space `V`
over a normed field `𝕜` and any finite-dimensional subspace `W ≤ V`, there exists a nonzero
algebraic linear functional `Λ : Module.Dual 𝕜 V` whose two-sided orbit evaluations
`n ↦ ‖Λ (((LinearEquiv.ofBijective T₀ hT₀) ^ n) v)‖` (`n : ℤ`) are bounded above for every
`v ∈ W`. -/
theorem exists_nonzero_dual_bddAbove_int_iterates {𝕜 V : Type*} [NormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (hinf : ¬ Module.Finite 𝕜 V) (T₀ : V →ₗ[𝕜] V)
    (hT₀ : Function.Bijective T₀) (W : Submodule 𝕜 V) [Module.Finite 𝕜 W] :
    ∃ Λ : Module.Dual 𝕜 V, Λ ≠ 0 ∧
      ∀ v ∈ W,
        BddAbove (Set.range fun n : ℤ ↦ ‖Λ (((LinearEquiv.ofBijective T₀ hT₀) ^ n) v)‖) := by
  have ⟨_, _⟩ := laurentPolynomial_isDomain_isPrincipalIdealRing 𝕜
  let e : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective T₀ hT₀
  let F : Multiplicative ℤ →* (V →ₗ[𝕜] V) :=
    { toFun := fun m ↦ (e ^ m.toAdd).toLinearMap
      map_one' := rfl
      map_mul' := fun m₁ m₂ ↦ by
        change (e ^ (m₁.toAdd + m₂.toAdd)).toLinearMap = _
        rw [zpow_add]
        rfl }
  let φ : LaurentPolynomial 𝕜 →ₐ[𝕜] (V →ₗ[𝕜] V) :=
    AddMonoidAlgebra.lift 𝕜 (V →ₗ[𝕜] V) ℤ F
  let σ : LaurentPolynomial 𝕜 →ₐ[𝕜] 𝕜 :=
    AddMonoidAlgebra.lift 𝕜 𝕜 ℤ 1
  have hσ : ∀ n : ℤ, σ (LaurentPolynomial.T n) = 1 := fun n ↦ by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  obtain ⟨Λ, hΛ_ne, hbdd⟩ := exists_nonzero_dual_bddAbove_of_pid_algebra hinf
    finite_quotient_laurentPolynomial φ σ LaurentPolynomial.T hσ W
  refine ⟨Λ, hΛ_ne, fun v hv ↦ ?_⟩
  have heq : (fun n : ℤ ↦ ‖Λ ((e ^ n) v)‖) =
      (fun n : ℤ ↦ ‖Λ (φ (LaurentPolynomial.T n) v)‖) := by
    funext n
    have hφ : φ (LaurentPolynomial.T n) = (e ^ n).toLinearMap := by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
      rfl
    rw [hφ]
    rfl
  rw [heq]
  exact hbdd v hv

end OrbitBoundedFunctionals

section DirectSumDual

/-- Every algebraic linear functional `Λ` on an algebraic direct sum `⨁ i, X i` over a semiring `𝕜`
is represented by a family of coordinate functionals `Λi : ∀ i, Module.Dual 𝕜 (X i)` via finite
summation over `x.support`. -/
theorem exists_forall_eq_sum_support_dual {𝕜 ι : Type*} [Semiring 𝕜] [DecidableEq ι]
    {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ (i : ι) (v : X i), Decidable (v ≠ 0)] (Λ : Module.Dual 𝕜 (⨁ i, X i)) :
    ∃ Λi : ∀ i, Module.Dual 𝕜 (X i), ∀ x : ⨁ i, X i, Λ x = ∑ i ∈ x.support, Λi i (x i) := by
  refine ⟨fun i ↦ Λ.comp (DirectSum.lof 𝕜 ι X i), fun x ↦ ?_⟩
  have hx : x = ∑ i ∈ x.support, DirectSum.lof 𝕜 ι X i (x i) := by
    refine DirectSum.ext fun j ↦ ?_
    rw [DirectSum.sum_apply]
    by_cases hj : j ∈ x.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hij.symm]
      · intro hj'
        exact False.elim (hj' hj)
    · have hzero : x j = 0 := by
        by_contra hne
        exact hj ((DFinsupp.mem_support_toFun x j).mpr hne)
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hji]
  conv_lhs => rw [hx]
  rw [map_sum]
  rfl

/-- Every algebraic linear functional `Λ` on an algebraic direct sum `⨁ i, X i` over a semiring `𝕜`
is represented by a family of coordinate functionals `Λi : ∀ i, Module.Dual 𝕜 (X i)` via `finsum`:
`Λ x = ∑ᶠ i, Λi i (x i)`. -/
theorem exists_forall_eq_finsum_dual {𝕜 ι : Type*} [Semiring 𝕜] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)] (Λ : Module.Dual 𝕜 (⨁ i, X i)) :
    ∃ Λi : ∀ i, Module.Dual 𝕜 (X i), ∀ x : ⨁ i, X i, Λ x = ∑ᶠ i, Λi i (x i) := by
  classical
  obtain ⟨Λi, hsum⟩ := exists_forall_eq_sum_support_dual Λ
  refine ⟨Λi, fun x ↦ ?_⟩
  rw [hsum x]
  symm
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Function.mem_support] at hi
  rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
  intro hxi
  rw [hxi, map_zero] at hi
  exact hi rfl

end DirectSumDual

/-! ### Finite-coordinate scope lemmas for products of finite-dimensional spaces -/

section FiniteDimensionalProductScope

/-- The `𝕜`-submodule `V_F` of `⨁ i, Module.Dual 𝕜 (E i)` consisting of families of coordinate
linear functionals vanishing outside `F : Finset I`. -/
def supportedDualSubmodule {𝕜 I : Type*} [Field 𝕜] {E : I → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module 𝕜 (E i)] (F : Finset I) : Submodule 𝕜 (⨁ i, Module.Dual 𝕜 (E i)) where
  carrier := {φ | ∀ i ∉ F, φ i = 0}
  add_mem' h₁ h₂ i hi := by rw [DirectSum.add_apply, h₁ i hi, h₂ i hi, add_zero]
  zero_mem' i _ := DirectSum.zero_apply i
  smul_mem' c φ h i hi := by rw [DirectSum.smul_apply, h i hi, smul_zero]

/-- Definitional characterization of `Module.supportedDualSubmodule`. -/
lemma supportedDualSubmodule_def {𝕜 I : Type*} [Field 𝕜] {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] (F : Finset I)
    (φ : ⨁ i, Module.Dual 𝕜 (E i)) :
    (φ ∈ supportedDualSubmodule (𝕜 := 𝕜) (E := E) F) = (∀ i ∉ F, φ i = 0) :=
  rfl

@[simp, grind =]
lemma mem_supportedDualSubmodule_iff {𝕜 I : Type*} [Field 𝕜] {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] {F : Finset I}
    {φ : ⨁ i, Module.Dual 𝕜 (E i)} :
    φ ∈ supportedDualSubmodule (𝕜 := 𝕜) (E := E) F ↔ ∀ i ∉ F, φ i = 0 :=
  Iff.rfl

/-- First finite-coordinate scope fact: when every `E i` is finite-dimensional over `𝕜`, the
finite-support dual subspace `Module.supportedDualSubmodule F` is finitely generated
(finite-dimensional) over `𝕜` for every `F : Finset I`. -/
theorem finite_supportedDualSubmodule {𝕜 I : Type*} [Field 𝕜] {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]
    (F : Finset I) :
    Module.Finite 𝕜 (supportedDualSubmodule (𝕜 := 𝕜) (E := E) F) := by
  classical
  let eqv : supportedDualSubmodule (𝕜 := 𝕜) (E := E) F ≃ₗ[𝕜]
      ∀ i : F, Module.Dual 𝕜 (E i.1) :=
    { toFun := fun φ i ↦ φ.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ψ ↦
        ⟨∑ i ∈ F.attach, DirectSum.lof 𝕜 I (fun j ↦ Module.Dual 𝕜 (E j)) i.1 (ψ i), fun j hj ↦ by
          rw [DirectSum.sum_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hji : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 j _ hji]⟩
      left_inv := fun φ ↦ Subtype.ext <| DirectSum.ext fun j ↦ by
        dsimp only
        rw [DirectSum.sum_apply]
        by_cases hj : j ∈ F
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hij
            have hval : j ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 j _ hval]
          · intro hmem
            exact False.elim (hmem (Finset.mem_attach F ⟨j, hj⟩))
        · rw [φ.2 j hj]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hji : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 j _ hji]
      right_inv := fun ψ ↦ funext fun k ↦ by
        dsimp only
        rw [DirectSum.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          have hval : k.1 ≠ i.1 := fun h ↦ hik (Subtype.ext h.symm)
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 k.1 _ hval]
        · intro hmem
          exact False.elim (hmem (Finset.mem_attach F k)) }
  exact Module.Finite.equiv eqv.symm

/-- Second finite-coordinate scope fact (coordinate reflexivity): for every finite-dimensional
vector space `E` over a field `𝕜`, the canonical double-dual evaluation map
`Module.Dual.eval 𝕜 E : E →ₗ[𝕜] Module.Dual 𝕜 (Module.Dual 𝕜 E)` is surjective. -/
theorem surjective_dual_eval_of_finiteDimensional {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [FiniteDimensional 𝕜 E] :
    Function.Surjective (Module.Dual.eval 𝕜 E) :=
  (Module.bijective_dual_eval 𝕜 E).surjective

/-- Second finite-coordinate scope fact (global representation): when each `E i` is
finite-dimensional over `𝕜`, every algebraic linear functional `Λ` on `⨁ i, Module.Dual 𝕜 (E i)` is
represented by a point `x : ∀ i, E i` via `Λ φ = ∑ᶠ i, φ i (x i)`, with `x ≠ 0` whenever `Λ ≠ 0`. -/
theorem exists_pi_apply_eq_finsum_of_dual_directSum {𝕜 I : Type*} [Field 𝕜] {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]
    (Λ : Module.Dual 𝕜 (⨁ i, Module.Dual 𝕜 (E i))) :
    ∃ x : ∀ i, E i, (Λ ≠ 0 → x ≠ 0) ∧ ∀ φ : ⨁ i, Module.Dual 𝕜 (E i), Λ φ = ∑ᶠ i, φ i (x i) := by
  obtain ⟨Λi, hΛ⟩ := exists_forall_eq_finsum_dual Λ
  choose x hx using fun i ↦ surjective_dual_eval_of_finiteDimensional (Λi i)
  have hrep : ∀ φ : ⨁ i, Module.Dual 𝕜 (E i), Λ φ = ∑ᶠ i, φ i (x i) := fun φ ↦ by
    rw [hΛ φ]
    refine finsum_congr fun i ↦ ?_
    rw [← hx i, Module.Dual.eval_apply]
  refine ⟨x, fun hne hx0 ↦ hne ?_, hrep⟩
  ext φ
  rw [hrep φ, hx0]
  simp

/-- Third finite-coordinate scope fact (dual-coordinate norm dominance): for any nonempty finite
set `F : Finset I` of nontrivial finite-dimensional normed spaces `E i` over `𝕜`, there exist
`n₁ > 0`, linear functionals `ψ : Fin n₁ → Module.Dual 𝕜 (∀ i : F, E i.1)`, and `C > 0` such that
`‖y‖ ≤ C * max_j ‖ψ j y‖` for all `y : ∀ i : F, E i.1`. -/
theorem exists_dual_coord_norm_bound_pi_finset {𝕜 I : Type*} [NormedField 𝕜] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]
    [∀ i, Nontrivial (E i)] {F : Finset I} (hF : F.Nonempty) :
    ∃ (n₁ : ℕ) (hn₁ : 0 < n₁) (ψ : Fin n₁ → Module.Dual 𝕜 (∀ i : F, E i.1)) (C : ℝ),
      0 < C ∧ ∀ y : ∀ i : F, E i.1,
        ‖y‖ ≤ C * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₁⟩⟩)
          (fun j ↦ ‖ψ j y‖) := by
  classical
  let Y := ∀ i : F, E i.1
  obtain ⟨i₀, hi₀⟩ := hF
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E i₀)
  have _ : Nontrivial Y :=
    ⟨0, Pi.single ⟨i₀, hi₀⟩ v₀, fun h ↦ hv₀ <| by
      have h0 := congrFun h ⟨i₀, hi₀⟩
      rw [Pi.zero_apply, Pi.single_eq_same] at h0
      exact h0.symm⟩
  let n₁ : ℕ := Module.finrank 𝕜 Y
  have hn₁ : 0 < n₁ := Module.finrank_pos
  let b : Module.Basis (Fin n₁) 𝕜 Y := Module.finBasis 𝕜 Y
  let ψ : Fin n₁ → Module.Dual 𝕜 Y := b.coord
  let C : ℝ := 1 + ∑ j : Fin n₁, ‖b j‖
  have hC : 0 < C := by positivity
  have huniv : (Finset.univ : Finset (Fin n₁)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₁⟩⟩
  refine ⟨n₁, hn₁, ψ, C, hC, fun y ↦ ?_⟩
  let M : ℝ := Finset.univ.sup' huniv (fun j ↦ ‖ψ j y‖)
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖ψ j y‖) (Finset.mem_univ ⟨0, hn₁⟩))
  have hy_repr : y = ∑ j : Fin n₁, ψ j y • b j := by
    conv_lhs => rw [← b.sum_repr y]
    rfl
  calc ‖y‖
      = ‖∑ j : Fin n₁, ψ j y • b j‖ := congrArg norm hy_repr
    _ ≤ ∑ j : Fin n₁, ‖ψ j y • b j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n₁, ‖ψ j y‖ * ‖b j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ norm_smul (ψ j y) (b j)
    _ ≤ ∑ j : Fin n₁, M * ‖b j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k ↦ ‖ψ k y‖) (Finset.mem_univ j)) (norm_nonneg _)
    _ = (∑ j : Fin n₁, ‖b j‖) * M := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
        dsimp only [C]
        linarith

end FiniteDimensionalProductScope

/-! ### Non-existence of metrically expansive operators on countable products -/

section CountableProducts

/-- Every countable product `∀ i, E i` of normed spaces admits a `MetricSpace` structure whose
induced topology equals `Pi.topologicalSpace`. -/
theorem exists_compatibleMetric_countable_product {I : Type*} [Countable I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] :
    ∃ m : MetricSpace (∀ i, E i),
      m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  ⟨UniformSpace.metricSpace (∀ i, E i), rfl⟩

private lemma not_finite_directSum_dual_of_infinite {𝕜 I : Type*} [Field 𝕜] [Infinite I]
    {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Nontrivial (E i)] :
    ¬ Module.Finite 𝕜 (⨁ i, Module.Dual 𝕜 (E i)) := by
  classical
  intro hfin
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := 𝕜) (M := ⨁ i, Module.Dual 𝕜 (E i))
  let G : Finset I := S.biUnion DFinsupp.support
  have hsub : (⊤ : Submodule 𝕜 (⨁ i, Module.Dual 𝕜 (E i))) ≤
      supportedDualSubmodule (𝕜 := 𝕜) (E := E) G := by
    rw [← hS, Submodule.span_le]
    intro φ hφ i hiG
    by_contra hne
    exact hiG (Finset.mem_biUnion.mpr ⟨φ, hφ, (DFinsupp.mem_support_toFun φ i).mpr hne⟩)
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset G
  obtain ⟨ψ₀, hψ₀⟩ := exists_ne (0 : Module.Dual 𝕜 (E i₀))
  let φ₀ : ⨁ i, Module.Dual 𝕜 (E i) :=
    DirectSum.lof 𝕜 I (fun i ↦ Module.Dual 𝕜 (E i)) i₀ ψ₀
  have hmem : φ₀ ∈ supportedDualSubmodule (𝕜 := 𝕜) (E := E) G :=
    hsub Submodule.mem_top
  have hzero : φ₀ i₀ = 0 := hmem i₀ hi₀
  simp only [φ₀, DirectSum.lof_eq_of, DirectSum.of_eq_same] at hzero
  exact hψ₀ hzero

private lemma exists_finset_pos_ball_sub_compatibleMetric {I : Type*} [Nonempty I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    (m : MetricSpace (∀ i, E i))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset I) (_ : F.Nonempty) (ξ : ℝ), 0 < ξ ∧
      ∀ x : ∀ i, E i, (∀ i ∈ F, ‖x i‖ < ξ) → @dist (∀ i, E i) m.toDist x 0 < δ := by
  classical
  let B : Set (∀ i, E i) := {x | @dist (∀ i, E i) m.toDist x 0 < δ}
  have hB_nhds : B ∈ @nhds (∀ i, E i) Pi.topologicalSpace 0 := by
    rw [← hm]
    exact @Metric.ball_mem_nhds (∀ i, E i) m.toPseudoMetricSpace 0 δ hδ
  rw [nhds_pi, Filter.mem_pi'] at hB_nhds
  obtain ⟨F₀, U, hU, hsub⟩ := hB_nhds
  let i_arb : I := Classical.arbitrary I
  let F : Finset I := insert i_arb F₀
  have hF : F.Nonempty := Finset.insert_nonempty i_arb F₀
  choose r hr_pos hr_sub using fun i ↦ Metric.mem_nhds_iff.mp (hU i)
  let ξ : ℝ := F.inf' hF r
  have hξ : 0 < ξ := (Finset.lt_inf'_iff hF).mpr fun i _ ↦ hr_pos i
  refine ⟨F, hF, ξ, hξ, fun x hx ↦ ?_⟩
  have hxU : x ∈ (F₀ : Set I).pi U := fun i hi ↦ by
    have hiF : i ∈ F := Finset.mem_insert_of_mem (Finset.mem_coe.mp hi)
    have hlt : dist (x i) 0 < r i := by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hx i hiF) (Finset.inf'_le r hiF)
    exact hr_sub i hlt
  exact hsub hxU

/-- Shared core excluding metric orbit separation whenever the dual direct sum admits nonzero
functionals bounded along `ι`-indexed adjoint orbits of every `supportedDualSubmodule F`. -/
private lemma not_exists_orbit_separation_of_dual_bddAbove
    {𝕜 I ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Infinite I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, FiniteDimensional 𝕜 (E i)] [∀ i, Nontrivial (E i)]
    (m : MetricSpace (∀ i, E i))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    (primalIter : ι → (∀ i, E i) → (∀ i, E i))
    (hzero : ∀ n : ι, primalIter n 0 = 0)
    (hsmul : ∀ (n : ι) (c : 𝕜) (x : ∀ i, E i), primalIter n (c • x) = c • primalIter n x)
    (dualIter : ι → (⨁ i, Module.Dual 𝕜 (E i)) → (⨁ i, Module.Dual 𝕜 (E i)))
    (hadj : ∀ (n : ι) (φ : ⨁ i, Module.Dual 𝕜 (E i)) (x : ∀ i, E i),
      StrongDual.piEquivDirectSumDual.symm (dualIter n φ) x =
        StrongDual.piEquivDirectSumDual.symm φ (primalIter n x))
    (hbdd_exists : ∀ F : Finset I,
      ∃ Λ : Module.Dual 𝕜 (⨁ i, Module.Dual 𝕜 (E i)), Λ ≠ 0 ∧
        ∀ φ ∈ supportedDualSubmodule (𝕜 := 𝕜) (E := E) F,
          BddAbove (Set.range fun n : ι ↦ ‖Λ (dualIter n φ)‖)) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ∀ i, E i, x ≠ y →
        ∃ n : ι, δ ≤ @dist (∀ i, E i) m.toDist (primalIter n x) (primalIter n y) := by
  classical
  rintro ⟨δ, hδ, hexp⟩
  obtain ⟨F, hF, ξ, hξ, hball⟩ := exists_finset_pos_ball_sub_compatibleMetric m hm hδ
  obtain ⟨Λ, hΛ_ne, hΛ_bdd⟩ := hbdd_exists F
  obtain ⟨xHat, hxHat_ne_imp, hΛ_rep⟩ := exists_pi_apply_eq_finsum_of_dual_directSum Λ
  have hxHat_ne : xHat ≠ 0 := hxHat_ne_imp hΛ_ne
  have hΛ_eq_symm : ∀ φ : ⨁ i, Module.Dual 𝕜 (E i),
      Λ φ = StrongDual.piEquivDirectSumDual.symm φ xHat := fun φ ↦ by
    rw [hΛ_rep φ, StrongDual.piEquivDirectSumDual_symm_apply]
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
    intro h0
    rw [h0, LinearMap.zero_apply] at hi
    exact hi rfl
  obtain ⟨n₁, hn₁, ψ, C, hC, hnorm_bound⟩ :=
    exists_dual_coord_norm_bound_pi_finset (𝕜 := 𝕜) (E := E) hF
  have huniv : (Finset.univ : Finset (Fin n₁)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₁⟩⟩
  let liftFunctional : Module.Dual 𝕜 (∀ i : F, E i.1) → ⨁ i, Module.Dual 𝕜 (E i) := fun ψ₀ ↦
    ∑ i ∈ F.attach, DirectSum.lof 𝕜 I (fun j ↦ Module.Dual 𝕜 (E j)) i.1
      (ψ₀.comp (LinearMap.single 𝕜 (fun k : F ↦ E k.1) i))
  have hlift_mem : ∀ j : Fin n₁,
      liftFunctional (ψ j) ∈ supportedDualSubmodule (𝕜 := 𝕜) (E := E) F := fun j k hk ↦ by
    dsimp only [liftFunctional]
    rw [DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hki : k ≠ i.1 := fun h ↦ hk (h ▸ i.2)
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 k _ hki]
  have hlift_eval : ∀ (j : Fin n₁) (z : ∀ i, E i),
      StrongDual.piEquivDirectSumDual.symm (liftFunctional (ψ j)) z =
        ψ j (fun i : F ↦ z i.1) := fun j z ↦ by
    dsimp only [liftFunctional]
    rw [map_sum, _root_.sum_apply]
    have hz_decomp : (fun i : F ↦ z i.1) =
        ∑ i ∈ F.attach, Pi.single (M := fun k : F ↦ E k.1) i (z i.1) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        exact Pi.single_eq_of_ne (M := fun k : F ↦ E k.1) hik.symm (z i.1)
      · intro hmem
        exact False.elim (hmem (Finset.mem_attach F k))
    conv_rhs => rw [hz_decomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [StrongDual.piEquivDirectSumDual_symm_lof]
    rfl
  have hcoord_bdd : ∀ j : Fin n₁,
      ∃ Mj : ℝ, ∀ n : ι, ‖ψ j (fun i : F ↦ primalIter n xHat i.1)‖ ≤ Mj := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := hΛ_bdd (liftFunctional (ψ j)) (hlift_mem j)
    refine ⟨Mj, fun n ↦ hMj ⟨n, ?_⟩⟩
    dsimp only
    rw [hΛ_eq_symm, hadj, hlift_eval]
  choose M hM using hcoord_bdd
  let Msup : ℝ := Finset.univ.sup' huniv M
  have hMsup_nonneg : 0 ≤ Msup := by
    obtain ⟨n₀⟩ : Nonempty ι := by
      obtain ⟨n₀, _⟩ := hexp xHat 0 hxHat_ne
      exact ⟨n₀⟩
    exact le_trans (norm_nonneg _)
      (le_trans (hM ⟨0, hn₁⟩ n₀) (Finset.le_sup' M (Finset.mem_univ ⟨0, hn₁⟩)))
  let K : ℝ := C * Msup
  have hK_nonneg : 0 ≤ K := mul_nonneg hC.le hMsup_nonneg
  have hpF_le : ∀ (n : ι) (i : I), i ∈ F → ‖primalIter n xHat i‖ ≤ K := fun n i hi ↦ by
    let y : ∀ k : F, E k.1 := fun k ↦ primalIter n xHat k.1
    have hsup_le : Finset.univ.sup' huniv (fun j ↦ ‖ψ j y‖) ≤ Msup :=
      (Finset.sup'_le_iff huniv _).mpr fun j _ ↦
        le_trans (hM j n) (Finset.le_sup' M (Finset.mem_univ j))
    calc ‖primalIter n xHat i‖
        = ‖y ⟨i, hi⟩‖ := rfl
      _ ≤ ‖y‖ := norm_le_pi_norm y ⟨i, hi⟩
      _ ≤ C * Finset.univ.sup' huniv (fun j ↦ ‖ψ j y‖) := hnorm_bound y
      _ ≤ C * Msup := mul_le_mul_of_nonneg_left hsup_le hC.le
  let η : ℝ := ξ / (1 + K)
  have hη_pos : 0 < η := div_pos hξ (by linarith)
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm 𝕜 (1 / η)
  have hd_pos : 0 < ‖d‖ := lt_trans (one_div_pos.mpr hη_pos) hd
  have hd_ne : d ≠ 0 := norm_pos_iff.mp hd_pos
  let c : 𝕜 := d⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hd_ne
  have hc_norm : ‖c‖ < η := by
    rw [norm_inv]
    have hlt := inv_strictAnti₀ (one_div_pos.mpr hη_pos) hd
    rwa [one_div, inv_inv] at hlt
  let yHat : ∀ i, E i := c • xHat
  have hyHat_ne : yHat ≠ 0 := smul_ne_zero hc_ne hxHat_ne
  obtain ⟨n, hn⟩ := hexp yHat 0 hyHat_ne
  rw [hzero n] at hn
  have hlt_δ : @dist (∀ i, E i) m.toDist (primalIter n yHat) 0 < δ := by
    refine hball (primalIter n yHat) fun i hi ↦ ?_
    rw [hsmul n c xHat, Pi.smul_apply, norm_smul]
    calc ‖c‖ * ‖primalIter n xHat i‖
        ≤ ‖c‖ * K := mul_le_mul_of_nonneg_left (hpF_le n i hi) (norm_nonneg c)
      _ ≤ ‖c‖ * (1 + K) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg c)
      _ < η * (1 + K) := mul_lt_mul_of_pos_right hc_norm (by linarith)
      _ = ξ := div_mul_cancel₀ ξ (by linarith)
  exact not_lt_of_ge hn hlt_δ

private noncomputable def dualEndOfCLM {𝕜 I : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, FiniteDimensional 𝕜 (E i)]
    (S : (∀ i, E i) →L[𝕜] (∀ i, E i)) :
    (⨁ i, Module.Dual 𝕜 (E i)) →ₗ[𝕜] (⨁ i, Module.Dual 𝕜 (E i)) :=
  let eDual := StrongDual.piEquivDirectSumDual (𝕜 := 𝕜) (E := E)
  let precomp : StrongDual 𝕜 (∀ i, E i) →ₗ[𝕜] StrongDual 𝕜 (∀ i, E i) :=
    { toFun := fun φ ↦ φ.comp S
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  eDual.toLinearMap.comp (precomp.comp eDual.symm.toLinearMap)

private lemma dualEndOfCLM_symm_apply {𝕜 I : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, FiniteDimensional 𝕜 (E i)]
    (S : (∀ i, E i) →L[𝕜] (∀ i, E i)) (φ : ⨁ i, Module.Dual 𝕜 (E i)) (x : ∀ i, E i) :
    StrongDual.piEquivDirectSumDual.symm (dualEndOfCLM S φ) x =
      StrongDual.piEquivDirectSumDual.symm φ (S x) := by
  dsimp only [dualEndOfCLM, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply]
  rfl

private lemma dualEndOfCLM_pow_symm_apply {𝕜 I : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, FiniteDimensional 𝕜 (E i)]
    (S : (∀ i, E i) →L[𝕜] (∀ i, E i)) (n : ℕ) (φ : ⨁ i, Module.Dual 𝕜 (E i)) (x : ∀ i, E i) :
    StrongDual.piEquivDirectSumDual.symm ((dualEndOfCLM S ^ n) φ) x =
      StrongDual.piEquivDirectSumDual.symm φ ((⇑S)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply,
      dualEndOfCLM_symm_apply, ih (S x)]

private lemma clm_iterate_zero {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (n : ℕ) : (⇑T)^[n] (0 : X) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma clm_iterate_smul {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (n : ℕ) (c : 𝕜) (x : X) :
    (⇑T)^[n] (c • x) = c • (⇑T)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- On any countably infinite product `∀ i, E i` of nontrivial finite-dimensional normed spaces
over a complete nontrivially normed field `𝕜`, equipped with any metric `m` inducing the product
topology, no continuous linear operator `T : (∀ i, E i) →L[𝕜] (∀ i, E i)` is metrically positively
expansive. -/
@[nolint unusedArguments]
theorem not_metricallyPositivelyExpansive_of_countable_product
    {𝕜 I : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Countable I] [Infinite I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, FiniteDimensional 𝕜 (E i)] [∀ i, Nontrivial (E i)]
    (m : MetricSpace (∀ i, E i))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    (T : (∀ i, E i) →L[𝕜] (∀ i, E i)) :
    ¬ MetricallyPositivelyExpansive m T := by
  rw [metricallyPositivelyExpansive_iff]
  refine not_exists_orbit_separation_of_dual_bddAbove m hm
    (fun n : ℕ ↦ (⇑T)^[n]) (clm_iterate_zero T) (clm_iterate_smul T)
    (fun n : ℕ ↦ ⇑(dualEndOfCLM T ^ n)) (dualEndOfCLM_pow_symm_apply T) fun F ↦ ?_
  let V := Π₀ i : I, Module.Dual 𝕜 (E i)
  let W : Submodule 𝕜 V := supportedDualSubmodule (𝕜 := 𝕜) (E := E) F
  have _ : Module.Finite 𝕜 W := finite_supportedDualSubmodule (𝕜 := 𝕜) (E := E) F
  have hinfV : ¬ Module.Finite 𝕜 V := not_finite_directSum_dual_of_infinite (𝕜 := 𝕜) (E := E)
  exact exists_nonzero_dual_bddAbove_nat_iterates (V := V) hinfV (dualEndOfCLM T) W

private lemma cle_toEquiv_zpow_eq_toLinearEquiv_zpow {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℤ) (x : X) :
    (T.toEquiv ^ n) x = (T.toLinearEquiv ^ n) x := by
  let hom : (X ≃ₗ[𝕜] X) →* Equiv.Perm X :=
    { toFun := LinearEquiv.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (DFunLike.congr_fun (map_zpow hom T.toLinearEquiv n) x).symm

/-- On any countably infinite product `∀ i, E i` of nontrivial finite-dimensional normed spaces
over a complete nontrivially normed field `𝕜`, equipped with any metric `m` inducing the product
topology, no continuous linear equivalence `T : (∀ i, E i) ≃L[𝕜] (∀ i, E i)` is metrically
expansive. -/
@[nolint unusedArguments]
theorem not_metricallyExpansive_of_countable_product
    {𝕜 I : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Countable I] [Infinite I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, FiniteDimensional 𝕜 (E i)] [∀ i, Nontrivial (E i)]
    (m : MetricSpace (∀ i, E i))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    (T : (∀ i, E i) ≃L[𝕜] (∀ i, E i)) :
    ¬ MetricallyExpansive m T.toEquiv := by
  rw [metricallyExpansive_iff]
  let T₀ := dualEndOfCLM T.toContinuousLinearMap
  let S₀ := dualEndOfCLM T.symm.toContinuousLinearMap
  have hleft : S₀.comp T₀ = LinearMap.id := by
    ext φ : 1
    apply (StrongDual.piEquivDirectSumDual (𝕜 := 𝕜) (E := E)).symm.injective
    ext x
    rw [LinearMap.comp_apply, LinearMap.id_apply, dualEndOfCLM_symm_apply,
      dualEndOfCLM_symm_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hright : T₀.comp S₀ = LinearMap.id := by
    ext φ : 1
    apply (StrongDual.piEquivDirectSumDual (𝕜 := 𝕜) (E := E)).symm.injective
    ext x
    rw [LinearMap.comp_apply, LinearMap.id_apply, dualEndOfCLM_symm_apply,
      dualEndOfCLM_symm_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hT₀ : Function.Bijective T₀ :=
    ⟨Function.HasLeftInverse.injective ⟨S₀, DFunLike.congr_fun hleft⟩,
      Function.HasRightInverse.surjective ⟨S₀, DFunLike.congr_fun hright⟩⟩
  let V := Π₀ i : I, Module.Dual 𝕜 (E i)
  let e₀ : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective T₀ hT₀
  have he₀_symm : e₀.symm.toLinearMap = S₀ := by
    ext φ : 1
    apply e₀.injective
    change T₀ (e₀.symm φ) = T₀ (S₀ φ)
    have h1 : T₀ (e₀.symm φ) = φ := e₀.apply_symm_apply φ
    have h2 : T₀ (S₀ φ) = φ := DFunLike.congr_fun hright φ
    rw [h1, h2]
  have hzero : ∀ n : ℤ, (T.toEquiv ^ n) 0 = 0 := fun n ↦ by
    rw [cle_toEquiv_zpow_eq_toLinearEquiv_zpow, map_zero]
  have hsmul : ∀ (n : ℤ) (c : 𝕜) (x : ∀ i, E i),
      (T.toEquiv ^ n) (c • x) = c • (T.toEquiv ^ n) x := fun n c x ↦ by
    rw [cle_toEquiv_zpow_eq_toLinearEquiv_zpow, cle_toEquiv_zpow_eq_toLinearEquiv_zpow, map_smul]
  have hadj : ∀ (n : ℤ) (φ : ⨁ i, Module.Dual 𝕜 (E i)) (x : ∀ i, E i),
      StrongDual.piEquivDirectSumDual.symm ((e₀ ^ n) φ) x =
        StrongDual.piEquivDirectSumDual.symm φ ((T.toEquiv ^ n) x) := fun n φ x ↦ by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      have hpow : ((e₀ ^ k) φ) = (T₀ ^ k) φ := by
        change (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (e₀ ^ k)) φ = _
        rw [map_pow]
        rfl
      rw [hpow]
      exact dualEndOfCLM_pow_symm_apply T.toContinuousLinearMap k φ x
    | negSucc k =>
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow]
      have hinvT : (T.toEquiv⁻¹ : Equiv.Perm (∀ i, E i)) = T.symm.toEquiv := rfl
      rw [hinvT, Equiv.Perm.coe_pow]
      have hpow : ((e₀⁻¹ ^ (k + 1)) φ) = (S₀ ^ (k + 1)) φ := by
        change (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (e₀.symm ^ (k + 1))) φ = _
        rw [map_pow]
        change (e₀.symm.toLinearMap ^ (k + 1)) φ = _
        rw [he₀_symm]
      rw [hpow]
      exact dualEndOfCLM_pow_symm_apply T.symm.toContinuousLinearMap (k + 1) φ x
  refine not_exists_orbit_separation_of_dual_bddAbove m hm
    (fun n : ℤ ↦ ⇑(T.toEquiv ^ n)) hzero hsmul (fun n : ℤ ↦ ⇑(e₀ ^ n)) hadj fun F ↦ ?_
  let W : Submodule 𝕜 V := supportedDualSubmodule (𝕜 := 𝕜) (E := E) F
  have _ : Module.Finite 𝕜 W := finite_supportedDualSubmodule (𝕜 := 𝕜) (E := E) F
  have hinfV : ¬ Module.Finite 𝕜 V := not_finite_directSum_dual_of_infinite (𝕜 := 𝕜) (E := E)
  exact exists_nonzero_dual_bddAbove_int_iterates (V := V) hinfV T₀ hT₀ W

end CountableProducts

/-! ### Specialization to `ℤ → 𝕜` and concrete `ℤ → ℝ` / `ℤ → ℂ` witnesses -/

section OmegaWitnesses

/-- On `ℤ → 𝕜` over any complete nontrivially normed field `𝕜`, no continuous linear operator is
metrically positively expansive under any compatible metric. -/
theorem not_metricallyPositivelyExpansive_int_pi {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (m : MetricSpace (ℤ → 𝕜))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    (T : (ℤ → 𝕜) →L[𝕜] (ℤ → 𝕜)) :
    ¬ MetricallyPositivelyExpansive m T :=
  not_metricallyPositivelyExpansive_of_countable_product m hm T

/-- On `ℤ → 𝕜` over any complete nontrivially normed field `𝕜`, no continuous linear equivalence is
metrically expansive under any compatible metric. -/
theorem not_metricallyExpansive_int_pi {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (m : MetricSpace (ℤ → 𝕜))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    (T : (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜)) :
    ¬ MetricallyExpansive m T.toEquiv :=
  not_metricallyExpansive_of_countable_product m hm T

/-- Concrete witness on `ℤ → ℝ` equipped with `UniformSpace.metricSpace (ℤ → ℝ)`: no continuous
linear operator `T : (ℤ → ℝ) →L[ℝ] (ℤ → ℝ)` is metrically positively expansive. -/
theorem not_metricallyPositivelyExpansive_int_real_uniformMetric
    (T : (ℤ → ℝ) →L[ℝ] (ℤ → ℝ)) :
    ¬ MetricallyPositivelyExpansive (UniformSpace.metricSpace (ℤ → ℝ)) T :=
  not_metricallyPositivelyExpansive_int_pi (UniformSpace.metricSpace (ℤ → ℝ)) rfl T

/-- Concrete witness on `ℤ → ℝ` equipped with `UniformSpace.metricSpace (ℤ → ℝ)`: no continuous
linear equivalence `T : (ℤ → ℝ) ≃L[ℝ] (ℤ → ℝ)` is metrically expansive. -/
theorem not_metricallyExpansive_int_real_uniformMetric
    (T : (ℤ → ℝ) ≃L[ℝ] (ℤ → ℝ)) :
    ¬ MetricallyExpansive (UniformSpace.metricSpace (ℤ → ℝ)) T.toEquiv :=
  not_metricallyExpansive_int_pi (UniformSpace.metricSpace (ℤ → ℝ)) rfl T

/-- Concrete witness on `ℤ → ℂ` equipped with `UniformSpace.metricSpace (ℤ → ℂ)`: no continuous
linear operator `T : (ℤ → ℂ) →L[ℂ] (ℤ → ℂ)` is metrically positively expansive. -/
theorem not_metricallyPositivelyExpansive_int_complex_uniformMetric
    (T : (ℤ → ℂ) →L[ℂ] (ℤ → ℂ)) :
    ¬ MetricallyPositivelyExpansive (UniformSpace.metricSpace (ℤ → ℂ)) T :=
  not_metricallyPositivelyExpansive_int_pi (UniformSpace.metricSpace (ℤ → ℂ)) rfl T

/-- Concrete witness on `ℤ → ℂ` equipped with `UniformSpace.metricSpace (ℤ → ℂ)`: no continuous
linear equivalence `T : (ℤ → ℂ) ≃L[ℂ] (ℤ → ℂ)` is metrically expansive. -/
theorem not_metricallyExpansive_int_complex_uniformMetric
    (T : (ℤ → ℂ) ≃L[ℂ] (ℤ → ℂ)) :
    ¬ MetricallyExpansive (UniformSpace.metricSpace (ℤ → ℂ)) T.toEquiv :=
  not_metricallyExpansive_int_pi (UniformSpace.metricSpace (ℤ → ℂ)) rfl T

/-- The unweighted bilateral shift continuous linear equivalence `(ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜)` sending
`x` to `k ↦ x (k + 1)` with inverse `k ↦ x (k - 1)`. -/
def bilateralShiftCLE (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] :
    (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜) where
  toFun x k := x (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x k := x (k - 1)
  left_inv x := funext fun k ↦ congrArg x (Int.sub_add_cancel k 1)
  right_inv x := funext fun k ↦ congrArg x (Int.add_sub_cancel k 1)
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k ↦ continuous_apply (k - 1)

@[simp, grind =]
lemma bilateralShiftCLE_apply {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (x : ℤ → 𝕜) (k : ℤ) :
    bilateralShiftCLE 𝕜 x k = x (k + 1) :=
  rfl

@[simp, grind =]
lemma bilateralShiftCLE_symm_apply {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (x : ℤ → 𝕜) (k : ℤ) :
    (bilateralShiftCLE 𝕜).symm x k = x (k - 1) :=
  rfl

/-- Concrete non-expansivity witness for the bilateral shift `Dynamics.bilateralShiftCLE ℝ` on
`ℤ → ℝ` under `UniformSpace.metricSpace (ℤ → ℝ)`. -/
theorem not_metricallyExpansive_bilateralShiftCLE_real :
    ¬ MetricallyExpansive (UniformSpace.metricSpace (ℤ → ℝ)) (bilateralShiftCLE ℝ).toEquiv :=
  not_metricallyExpansive_int_real_uniformMetric (bilateralShiftCLE ℝ)

/-- Concrete non-expansivity witness for the bilateral shift `Dynamics.bilateralShiftCLE ℂ` on
`ℤ → ℂ` under `UniformSpace.metricSpace (ℤ → ℂ)`. -/
theorem not_metricallyExpansive_bilateralShiftCLE_complex :
    ¬ MetricallyExpansive (UniformSpace.metricSpace (ℤ → ℂ)) (bilateralShiftCLE ℂ).toEquiv :=
  not_metricallyExpansive_int_complex_uniformMetric (bilateralShiftCLE ℂ)

end OmegaWitnesses

end Papers.arxiv_2607_28705
