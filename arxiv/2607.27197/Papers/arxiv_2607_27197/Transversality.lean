module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27197.Defs
public import Papers.arxiv_2607_27197.CoulombCalculus
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional

/-!
# Parametric Transversality, Convex Hull Confinement, and Charge Perturbation

This module formalizes the transversality, confinement, finiteness, and persistence arguments for
point-charge Coulomb potentials in `ℝ³`:

1. Whenever a charge configuration `a : Fin n → R3` contains four non-coplanar locations, the
   electric-field map `(x, q) ↦ -∇_x V^q(x)` is a smooth submersion away from the charge
   locations, so by finite-dimensional parametric transversality the potential `V^q` is Morse on
   `ℝ³ \ {a₁, …, aₙ}` for almost every (and in particular a dense set of) charge vectors `q`.
2. For positive charges (`∀ i, 0 < q i`), every critical point of `V^q` lies in the compact
   convex hull of `{a₁, …, aₙ}` and stays uniformly bounded away from the charge poles; hence any
   Morse positive-charge potential has only finitely many critical points.
3. Any finite family of distinct nondegenerate critical points persists under small parameter
   perturbations, yielding a unified charge-perturbation theorem producing a nearby positive-charge
   Morse potential with finitely many critical points and at least as many critical points as the
   unperturbed configuration.

## Main declarations

* `Papers.arxiv_2607_27197.HasFourNonCoplanar`: affine non-coplanarity predicate for charge
  configurations in `ℝ³`.
* `Papers.arxiv_2607_27197.hasFourNonCoplanar_of_contains_tri_and_axial`,
  `Papers.arxiv_2607_27197.hasFourNonCoplanar_fiveChargePos`: non-coplanarity for configurations
  containing the equilateral triangle and an off-plane axial point.
* `Papers.arxiv_2607_27197.surjective_electricField_charges`,
  `Papers.arxiv_2607_27197.contDiffAt_electricField_prod`,
  `Papers.arxiv_2607_27197.surjective_fderiv_electricField_prod`: submersion property of the
  parametrized electric field.
* `Papers.arxiv_2607_27197.ae_hasNondegenerateCriticalPointsOn_coulombPotential`,
  `Papers.arxiv_2607_27197.dense_hasNondegenerateCriticalPointsOn_coulombPotential`: generic
  Morse property for Coulomb potentials with four non-coplanar charges.
* `Papers.arxiv_2607_27197.coulombPotential_crit_mem_convexHull`,
  `Papers.arxiv_2607_27197.coulombPotential_crit_away_from_charges`,
  `Papers.arxiv_2607_27197.coulombPotential_crit_finite_of_morse`: convex-hull confinement,
  pole exclusion, and finiteness of critical points for positive-charge Morse potentials.
* `Papers.arxiv_2607_27197.exists_fin_criticalPoint_continuation_mem_open`,
  `Papers.arxiv_2607_27197.exists_fin_criticalPoint_continuation`,
  `Papers.arxiv_2607_27197.exists_morse_charge_perturbation`: persistence of finite families of
  nondegenerate critical points and unified charge perturbation.

## Source correspondence

* `counterexample.tex` (Section 2, Proof of Theorem 1, L312–325,
  and Remark 3 / Proposition 1, L340–345).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace Gradient

/-! ### Section 1: Affine Non-Coplanarity and Submersion of the Electric Field -/

/-- A charge configuration `a : Fin n → R3` has four non-coplanar points if there exist four
indices whose relative displacement vectors span all of `ℝ³`. -/
def HasFourNonCoplanar {n : ℕ} (a : Fin n → R3) : Prop :=
  ∃ i₀ i₁ i₂ i₃ : Fin n, Submodule.span ℝ {a i₁ - a i₀, a i₂ - a i₀, a i₃ - a i₀} = ⊤

lemma hasFourNonCoplanar_def {n : ℕ} (a : Fin n → R3) :
    HasFourNonCoplanar a ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, Submodule.span ℝ {a i₁ - a i₀, a i₂ - a i₀, a i₃ - a i₀} = ⊤ := by
  unfold HasFourNonCoplanar; rfl

/-- Any charge configuration containing the three vertices of the unit equilateral triangle in
`z = 0` together with a nonzero axial point `(0, 0, η)` has four non-coplanar points. -/
theorem hasFourNonCoplanar_of_contains_tri_and_axial {n : ℕ} {a : Fin n → R3}
    {i₀ i₁ i₂ i₃ : Fin n} (h0 : a i₀ = triVertex 0) (h1 : a i₁ = triVertex 1)
    (h2 : a i₂ = triVertex 2) {η : ℝ} (hη : η ≠ 0) (h3 : a i₃ = vec3 0 0 η) :
    HasFourNonCoplanar a := by
  rw [hasFourNonCoplanar_def]
  refine ⟨i₀, i₁, i₂, i₃, eq_top_iff.2 fun v _ ↦ ?_⟩
  set u₁ : R3 := a i₁ - a i₀
  set u₂ : R3 := a i₂ - a i₀
  set u₃ : R3 := a i₃ - a i₀
  have hu₁ : u₁ = vec3 (-(3 / 2 : ℝ)) (Real.sqrt 3 / 2) 0 := by
    simp only [u₁, h1, h0, triVertex_one, triVertex_zero, vec3_sub]
    congr 1 <;> ring
  have hu₂ : u₂ = vec3 (-(3 / 2 : ℝ)) (-(Real.sqrt 3 / 2)) 0 := by
    simp only [u₂, h2, h0, triVertex_two, triVertex_zero, vec3_sub]
    congr 1 <;> ring
  have hu₃ : u₃ = vec3 (-1) 0 η := by
    simp only [u₃, h3, h0, triVertex_zero, vec3_sub]
    congr 1 <;> ring
  let c₃ : ℝ := v 2 / η
  let c₁ : ℝ := -(1 / 3 : ℝ) * (v 0 + c₃) + (Real.sqrt 3 / 3) * v 1
  let c₂ : ℝ := -(1 / 3 : ℝ) * (v 0 + c₃) - (Real.sqrt 3 / 3) * v 1
  have hv_eq : v = c₁ • u₁ + c₂ • u₂ + c₃ • u₃ := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext j
    fin_cases j
    · simp [hu₁, hu₂, hu₃, c₁, c₂, c₃]
      ring
    · simp [hu₁, hu₂, hu₃, c₁, c₂, c₃]
      linear_combination -(v 1 / 3) * hsq
    · simp [hu₁, hu₂, hu₃, c₁, c₂, c₃]
      field_simp [hη]
  rw [hv_eq]
  have hm1 : u₁ ∈ Submodule.span ℝ {u₁, u₂, u₃} :=
    Submodule.subset_span (by simp)
  have hm2 : u₂ ∈ Submodule.span ℝ {u₁, u₂, u₃} :=
    Submodule.subset_span (by simp)
  have hm3 : u₃ ∈ Submodule.span ℝ {u₁, u₂, u₃} :=
    Submodule.subset_span (by simp)
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ c₁ hm1) (Submodule.smul_mem _ c₂ hm2))
    (Submodule.smul_mem _ c₃ hm3)

/-- The five-charge configuration `fiveChargePos ε` has four non-coplanar points whenever
`ε ≠ 0`. -/
theorem hasFourNonCoplanar_fiveChargePos {ε : ℝ} (hε : ε ≠ 0) :
    HasFourNonCoplanar (fiveChargePos ε) :=
  hasFourNonCoplanar_of_contains_tri_and_axial (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3)
    (fiveChargePos_zero ε) (fiveChargePos_one ε) (fiveChargePos_two ε) hε
    (by simp [fiveChargePos_three, axialPoint_zero])

/-- The linear map `δq ↦ electricField a δq x` at a fixed point `x ∉ range a`. -/
private noncomputable def electricFieldChargeLinearMap {n : ℕ} (a : Fin n → R3) (x : R3) :
    (Fin n → ℝ) →ₗ[ℝ] R3 where
  toFun δq := ∑ i : Fin n, (δq i / ‖x - a i‖ ^ 3) • (x - a i)
  map_add' δq₁ δq₂ := by
    simp only [Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' c δq := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply,
      ← Finset.smul_sum]

private lemma electricFieldChargeLinearMap_apply {n : ℕ} (a : Fin n → R3) {x : R3}
    (hx : x ∉ Set.range a) (δq : Fin n → ℝ) :
    electricFieldChargeLinearMap a x δq = electricField a δq x := by
  have hx' : ∀ i, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  exact (electricField_eq_sum a δq hx').symm

/-- If `a` has four non-coplanar charge locations, then at every point `x ∉ range a`, the
electric field is surjective as a function of the charge vector `δq : Fin n → ℝ`. -/
theorem surjective_electricField_charges {n : ℕ} {a : Fin n → R3} (hnc : HasFourNonCoplanar a)
    {x : R3} (hx : x ∉ Set.range a) :
    Function.Surjective (fun δq : Fin n → ℝ ↦ electricField a δq x) := by
  have hx' : ∀ i, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  have heq : (fun δq : Fin n → ℝ ↦ electricField a δq x) = electricFieldChargeLinearMap a x :=
    funext fun δq ↦ (electricFieldChargeLinearMap_apply a hx δq).symm
  rw [heq, ← LinearMap.range_eq_top]
  rw [hasFourNonCoplanar_def] at hnc
  obtain ⟨i₀, i₁, i₂, i₃, hspan⟩ := hnc
  have hmem_sub : ∀ k : Fin n, x - a k ∈ LinearMap.range (electricFieldChargeLinearMap a x) := by
    intro k
    classical
    refine ⟨Pi.single k (‖x - a k‖ ^ 3), ?_⟩
    simp only [electricFieldChargeLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · have hne : ‖x - a k‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hx' k)))
      simp [Pi.single_eq_same, div_self hne]
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hmem_diff :
      ∀ k : Fin n, a k - a i₀ ∈ LinearMap.range (electricFieldChargeLinearMap a x) := by
    intro k
    have hsub : a k - a i₀ = (x - a i₀) - (x - a k) := by abel
    rw [hsub]
    exact Submodule.sub_mem _ (hmem_sub i₀) (hmem_sub k)
  rw [eq_top_iff, ← hspan]
  refine Submodule.span_le.2 ?_
  rintro v (rfl | rfl | rfl)
  · exact hmem_diff i₁
  · exact hmem_diff i₂
  · exact hmem_diff i₃

/-- Jointly in `(x, q)`, the electric field `(x, q) ↦ electricField a q x` is real-analytic at
every point `(x, q)` with `x ∉ range a`. -/
theorem analyticAt_electricField_prod {n : ℕ} (a : Fin n → R3) {x : R3}
    (hx : x ∉ Set.range a) (q : Fin n → ℝ) :
    AnalyticAt ℝ (fun p : R3 × (Fin n → ℝ) ↦ electricField a p.2 p.1) (x, q) := by
  have hx' : ∀ i, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  have hsum : AnalyticAt ℝ
      (fun p : R3 × (Fin n → ℝ) ↦ ∑ i : Fin n, (p.2 i * (‖p.1 - a i‖⁻¹) ^ 3) • (p.1 - a i))
      (x, q) := by
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    have hq : AnalyticAt ℝ (fun p : R3 × (Fin n → ℝ) ↦ p.2 i) (x, q) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ R3 (Fin n → ℝ))).analyticAt (x, q)
    have hinv : AnalyticAt ℝ (fun p : R3 × (Fin n → ℝ) ↦ (‖p.1 - a i‖⁻¹) ^ 3) (x, q) :=
      ((analyticAt_inv_norm_sub (hx' i)).comp_of_eq analyticAt_fst rfl).pow 3
    have hvec : AnalyticAt ℝ (fun p : R3 × (Fin n → ℝ) ↦ p.1 - a i) (x, q) :=
      analyticAt_fst.sub analyticAt_const
    exact (hq.mul hinv).smul hvec
  have hopen : IsOpen ((Set.range a)ᶜ ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
    ((Set.finite_range a).isClosed.isOpen_compl).prod isOpen_univ
  refine hsum.congr ?_
  filter_upwards [hopen.mem_nhds ⟨hx, trivial⟩] with p hp
  have hp' : ∀ i, p.1 ≠ a i := fun i h ↦ hp.1 ⟨i, h.symm⟩
  rw [electricField_eq_sum a p.2 hp']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, inv_pow]

/-- Jointly in `(x, q)`, the electric field `(x, q) ↦ electricField a q x` is `C^m` at every
point `(x, q)` with `x ∉ range a`. -/
theorem contDiffAt_electricField_prod {n : ℕ} (a : Fin n → R3) {x : R3}
    (hx : x ∉ Set.range a) (q : Fin n → ℝ) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun p : R3 × (Fin n → ℝ) ↦ electricField a p.2 p.1) (x, q) :=
  (analyticAt_electricField_prod a hx q).contDiffAt.of_le le_top

/-- If `a` has four non-coplanar charge locations, then the total Fréchet derivative of the
electric field `(x, q) ↦ electricField a q x` is surjective at every `(x, q)` with
`x ∉ range a`. -/
theorem surjective_fderiv_electricField_prod {n : ℕ} {a : Fin n → R3} (hnc : HasFourNonCoplanar a)
    {x : R3} (hx : x ∉ Set.range a) (q : Fin n → ℝ) :
    Function.Surjective
      (fderiv ℝ (fun p : R3 × (Fin n → ℝ) ↦ electricField a p.2 p.1) (x, q)) := by
  let G : R3 × (Fin n → ℝ) → R3 := fun p ↦ electricField a p.2 p.1
  have hGdiff : DifferentiableAt ℝ G (x, q) :=
    (contDiffAt_electricField_prod a hx q (m := 1)).differentiableAt (by norm_num)
  have hinr : HasFDerivAt (fun δq : Fin n → ℝ ↦ (x, δq))
      (ContinuousLinearMap.inr ℝ R3 (Fin n → ℝ)) q :=
    hasFDerivAt_prodMk_right x q
  have hcomp : HasFDerivAt (fun δq : Fin n → ℝ ↦ electricField a δq x)
      ((fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inr ℝ R3 (Fin n → ℝ))) q :=
    hGdiff.hasFDerivAt.comp q hinr
  let L : (Fin n → ℝ) →L[ℝ] R3 := (electricFieldChargeLinearMap a x).toContinuousLinearMap
  have hL : HasFDerivAt (fun δq : Fin n → ℝ ↦ electricField a δq x) L q := by
    have heq : (fun δq : Fin n → ℝ ↦ electricField a δq x) = L :=
      funext fun δq ↦ (electricFieldChargeLinearMap_apply a hx δq).symm
    rw [heq]
    exact L.hasFDerivAt
  have hfd : (fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inr ℝ R3 (Fin n → ℝ)) = L :=
    hcomp.unique hL
  have hLsurj : Function.Surjective L := by
    simpa only [L, LinearMap.coe_toContinuousLinearMap'] using by
      have heq : (electricFieldChargeLinearMap a x : (Fin n → ℝ) → R3) =
          fun δq ↦ electricField a δq x := funext (electricFieldChargeLinearMap_apply a hx)
      rw [heq]
      exact surjective_electricField_charges hnc hx
  rw [← hfd] at hLsurj
  exact Function.Surjective.of_comp hLsurj

/-- Surjectivity of a continuous linear endomorphism of a finite-dimensional real normed space
implies invertibility in the sense of `ContinuousLinearMap.IsInvertible`. -/
private lemma isInvertible_of_surjective_endomorphism {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hsurj : Function.Surjective T) : T.IsInvertible := by
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = T := by
    ext v
    rfl
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

/-- If `q` is a regular parameter for `(x, q) ↦ electricField a q x` at level `0` on
`(range a)ᶜ × univ`, then `coulombPotential a q` is Morse on `(range a)ᶜ`. -/
theorem hasNondegenerateCriticalPointsOn_of_isRegularParameterOn {n : ℕ} {a : Fin n → R3}
    {q : Fin n → ℝ}
    (hreg : TauCeti.IsRegularParameterOn
      (fun p : R3 × (Fin n → ℝ) ↦ electricField a p.2 p.1)
      ((Set.range a)ᶜ ×ˢ (Set.univ : Set (Fin n → ℝ))) 0 q) :
    TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ := by
  let G : R3 × (Fin n → ℝ) → R3 := fun p ↦ electricField a p.2 p.1
  rw [TauCeti.hasNondegenerateCriticalPointsOn_iff]
  intro x hx hcrit
  have hx' : ∀ i, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  have hcd2 : ContDiffAt ℝ 2 (coulombPotential a q) x :=
    contDiffAt_coulombPotential a q hx'
  have hGxq : G (x, q) = 0 := by
    simp only [G, electricField_def, gradient, hcrit, map_zero, neg_zero]
  have hsurj_inl :
      Function.Surjective ((fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inl ℝ R3 (Fin n → ℝ))) :=
    TauCeti.isRegularParameterOn_iff.1 hreg x ⟨hx, trivial⟩ hGxq
  have hGdiff : DifferentiableAt ℝ G (x, q) :=
    (contDiffAt_electricField_prod a hx q (m := 1)).differentiableAt (by norm_num)
  have hinl : HasFDerivAt (fun y : R3 ↦ (y, q))
      (ContinuousLinearMap.inl ℝ R3 (Fin n → ℝ)) x :=
    hasFDerivAt_prodMk_left x q
  have hE_slice : HasFDerivAt (fun y : R3 ↦ electricField a q y)
      ((fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inl ℝ R3 (Fin n → ℝ))) x := by
    simpa only [G, Function.comp_def] using hGdiff.hasFDerivAt.comp x hinl
  let e : (R3 →L[ℝ] ℝ) ≃L[ℝ] R3 :=
    ((InnerProductSpace.toDual ℝ R3).symm.toContinuousLinearEquiv).trans
      (ContinuousLinearEquiv.neg ℝ)
  have hE_eq : (fun y : R3 ↦ electricField a q y) =
      fun y : R3 ↦ e (fderiv ℝ (coulombPotential a q) y) := by
    ext y
    simp only [e, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.neg_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, electricField_def, gradient]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (coulombPotential a q)) x :=
    (hcd2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num)
  have hE_hess : HasFDerivAt (fun y : R3 ↦ electricField a q y)
      ((e : (R3 →L[ℝ] ℝ) →L[ℝ] R3).comp (fderiv ℝ (fderiv ℝ (coulombPotential a q)) x)) x := by
    rw [hE_eq]
    exact e.hasFDerivAt.comp x hfd_diff.hasFDerivAt
  have hcomp_eq :
      (e : (R3 →L[ℝ] ℝ) →L[ℝ] R3).comp (fderiv ℝ (fderiv ℝ (coulombPotential a q)) x) =
        (fderiv ℝ G (x, q)).comp (ContinuousLinearMap.inl ℝ R3 (Fin n → ℝ)) :=
    hE_hess.unique hE_slice
  have hcomp_inv :
      ((e : (R3 →L[ℝ] ℝ) →L[ℝ] R3).comp
        (fderiv ℝ (fderiv ℝ (coulombPotential a q)) x)).IsInvertible := by
    rw [hcomp_eq]
    exact isInvertible_of_surjective_endomorphism hsurj_inl
  exact ⟨hcd2, hcrit, (ContinuousLinearMap.isInvertible_equiv_comp (e := e)).1 hcomp_inv⟩

/-- For any charge configuration `a : Fin n → R3` with four non-coplanar locations, the Coulomb
potential `coulombPotential a q` is Morse on `(range a)ᶜ` for Lebesgue-almost every charge vector
`q : Fin n → ℝ`. -/
theorem ae_hasNondegenerateCriticalPointsOn_coulombPotential {n : ℕ} {a : Fin n → R3}
    (hnc : HasFourNonCoplanar a) :
    ∀ᵐ q : Fin n → ℝ ∂volume,
      TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ := by
  let G : R3 × (Fin n → ℝ) → R3 := fun p ↦ electricField a p.2 p.1
  let U : Set (R3 × (Fin n → ℝ)) := (Set.range a)ᶜ ×ˢ (Set.univ : Set (Fin n → ℝ))
  have hreg : ∀ᵐ q : Fin n → ℝ ∂volume, TauCeti.IsRegularParameterOn G U 0 q :=
    TauCeti.ae_isRegularParameterOn (ν := volume) (f := G) (U := U) (c := (0 : R3))
      (n := (⊤ : ℕ∞ω))
      (fun z hz _ ↦ contDiffAt_electricField_prod a hz.1 z.2)
      (fun z hz _ ↦ surjective_fderiv_electricField_prod hnc hz.1 z.2)
      le_top
  filter_upwards [hreg] with q hq
  exact hasNondegenerateCriticalPointsOn_of_isRegularParameterOn hq

/-- For any charge configuration `a : Fin n → R3` with four non-coplanar locations, the set of
charge vectors `q : Fin n → ℝ` for which `coulombPotential a q` is Morse on `(range a)ᶜ` is dense
in `Fin n → ℝ`. -/
theorem dense_hasNondegenerateCriticalPointsOn_coulombPotential {n : ℕ} {a : Fin n → R3}
    (hnc : HasFourNonCoplanar a) :
    Dense {q : Fin n → ℝ |
      TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ} := by
  let G : R3 × (Fin n → ℝ) → R3 := fun p ↦ electricField a p.2 p.1
  let U : Set (R3 × (Fin n → ℝ)) := (Set.range a)ᶜ ×ˢ (Set.univ : Set (Fin n → ℝ))
  have hdense : Dense {q : Fin n → ℝ | TauCeti.IsRegularParameterOn G U 0 q} :=
    TauCeti.dense_setOf_isRegularParameterOn (f := G) (U := U) (c := (0 : R3))
      (n := (⊤ : ℕ∞ω))
      (fun z hz _ ↦ contDiffAt_electricField_prod a hz.1 z.2)
      (fun z hz _ ↦ surjective_fderiv_electricField_prod hnc hz.1 z.2)
      le_top
  exact hdense.mono fun _ hq ↦ hasNondegenerateCriticalPointsOn_of_isRegularParameterOn hq

/-! ### Section 2: Convex Hull Confinement, Pole Exclusion, and Finiteness -/

/-- Every critical point of a positive-charge Coulomb potential (`n > 0`) lies in the convex hull
of the charge locations `{a₁, …, aₙ}`. -/
theorem coulombPotential_crit_mem_convexHull {n : ℕ} (hn : 0 < n) {a : Fin n → R3}
    {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) {x : R3} (hx : x ∉ Set.range a)
    (hcrit : fderiv ℝ (coulombPotential a q) x = 0) :
    x ∈ convexHull ℝ (Set.range a) := by
  by_contra hx_not
  have hconv : Convex ℝ (convexHull ℝ (Set.range a)) := convex_convexHull ℝ (Set.range a)
  have hclosed : IsClosed (convexHull ℝ (Set.range a)) :=
    (Set.finite_range a).isCompact.convexHull.isClosed
  obtain ⟨f, u, hfx, hfy⟩ := geometric_hahn_banach_point_closed hconv hclosed hx_not
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_inner : ∀ y : R3, ⟪v, y⟫ = f y := fun y ↦ by
    simp [v]
  have hx' : ∀ i, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  have hE0 : electricField a q x = 0 := by
    simp only [electricField_def, gradient, hcrit, map_zero, neg_zero]
  have hsum_zero : ∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) * ⟪v, x - a i⟫ = 0 := by
    have h0 : ⟪v, electricField a q x⟫ = 0 := by rw [hE0, inner_zero_right]
    rw [electricField_eq_sum a q hx', inner_sum] at h0
    simpa only [inner_smul_right] using h0
  have hterm_neg : ∀ i : Fin n, (q i / ‖x - a i‖ ^ 3) * ⟪v, x - a i⟫ < 0 := by
    intro i
    have hcoeff : 0 < q i / ‖x - a i‖ ^ 3 :=
      div_pos (hq i) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hx' i))) 3)
    have hfa : u < f (a i) := hfy (a i) (subset_convexHull ℝ (Set.range a) ⟨i, rfl⟩)
    have hdiff : ⟪v, x - a i⟫ < 0 := by
      rw [inner_sub_right, hv_inner, hv_inner]
      linarith
    exact mul_neg_of_pos_of_neg hcoeff hdiff
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_neg : ∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) * ⟪v, x - a i⟫ < 0 := by
    simpa only [Finset.sum_const_zero] using
      Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm_neg i
  linarith

/-- For distinct positive charges, all critical points of `coulombPotential a q` stay uniformly
bounded away from the charge locations `a i`. -/
theorem coulombPotential_crit_away_from_charges {n : ℕ} {a : Fin n → R3}
    (ha : Function.Injective a) {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    ∃ r > 0, ∀ x ∉ Set.range a, fderiv ℝ (coulombPotential a q) x = 0 → ∀ i, r ≤ ‖x - a i‖ := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, zero_lt_one, fun _ _ _ i ↦ Fin.elim0 i⟩
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have hd_ex : ∃ d > 0, ∀ i j : Fin n, i ≠ j → d ≤ ‖a i - a j‖ := by
    let S : Finset (Fin n × Fin n) := Finset.univ.offDiag
    by_cases hS : S.Nonempty
    · let d : ℝ := S.inf' hS (fun p ↦ ‖a p.1 - a p.2‖)
      have hd_pos : 0 < d := (Finset.lt_inf'_iff hS).2 fun p hp ↦ by
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
        exact norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hne (ha h))
      refine ⟨d, hd_pos, fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ S :=
        Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      exact Finset.inf'_le (fun p : Fin n × Fin n ↦ ‖a p.1 - a p.2‖) hmem
    · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      exact absurd ⟨(i, j), Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩ hS
  obtain ⟨d, hd_pos, hd⟩ := hd_ex
  let M : ℝ := (∑ j : Fin n, q j) / (d / 2) ^ 2
  have hM_nonneg : 0 ≤ M :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ (hq j).le) (sq_nonneg _)
  let qmin : ℝ := Finset.univ.inf' hne_univ q
  have hqmin_pos : 0 < qmin := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hq i
  have hqmin_le : ∀ i : Fin n, qmin ≤ q i := fun i ↦
    Finset.inf'_le q (Finset.mem_univ i)
  let r : ℝ := min (d / 4) (Real.sqrt (qmin / (M + 1)))
  have hr_pos : 0 < r :=
    lt_min (by linarith) (Real.sqrt_pos.2 (div_pos hqmin_pos (by linarith)))
  have hr_le_d4 : r ≤ d / 4 := min_le_left _ _
  have hr_sq : r ^ 2 ≤ qmin / (M + 1) := by
    have hle : r ≤ Real.sqrt (qmin / (M + 1)) := min_le_right _ _
    have hsq := sq_le_sq' (by linarith) hle
    rwa [Real.sq_sqrt (div_nonneg hqmin_pos.le (by linarith))] at hsq
  refine ⟨r, hr_pos, fun x hx hcrit i ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hx' : ∀ j, x ≠ a j := fun j h ↦ hx ⟨j, h.symm⟩
  have hxi_pos : 0 < ‖x - a i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx' i))
  have hE0 : electricField a q x = 0 := by
    simp only [electricField_def, gradient, hcrit, map_zero, neg_zero]
  rw [electricField_eq_sum a q hx', ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hE0
  have hterm_eq : (q i / ‖x - a i‖ ^ 3) • (x - a i) =
      -∑ j ∈ Finset.univ.erase i, (q j / ‖x - a j‖ ^ 3) • (x - a j) :=
    eq_neg_of_add_eq_zero_left hE0
  have hnorm_term : ‖(q i / ‖x - a i‖ ^ 3) • (x - a i)‖ = q i / ‖x - a i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hq i).le (pow_nonneg (norm_nonneg _) 3))]
    have hne : ‖x - a i‖ ≠ 0 := hxi_pos.ne'
    field_simp [hne]
  have hnorm_sum_le :
      ‖∑ j ∈ Finset.univ.erase i, (q j / ‖x - a j‖ ^ 3) • (x - a j)‖ ≤ M := by
    calc ‖∑ j ∈ Finset.univ.erase i, (q j / ‖x - a j‖ ^ 3) • (x - a j)‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖(q j / ‖x - a j‖ ^ 3) • (x - a j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, q j / (d / 2) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hji : i ≠ j := (Finset.mem_erase.1 hj).1.symm
          have hxj_pos : 0 < ‖x - a j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx' j))
          have hnorm_j : ‖(q j / ‖x - a j‖ ^ 3) • (x - a j)‖ = q j / ‖x - a j‖ ^ 2 := by
            rw [norm_smul,
              Real.norm_of_nonneg (div_nonneg (hq j).le (pow_nonneg (norm_nonneg _) 3))]
            have hne : ‖x - a j‖ ≠ 0 := hxj_pos.ne'
            field_simp [hne]
          rw [hnorm_j]
          have htri : d ≤ ‖x - a j‖ + ‖x - a i‖ := by
            have hsub : a i - a j = (x - a j) - (x - a i) := by abel
            calc d ≤ ‖a i - a j‖ := hd i j hji
              _ = ‖(x - a j) - (x - a i)‖ := by rw [hsub]
              _ ≤ ‖x - a j‖ + ‖x - a i‖ := norm_sub_le _ _
          have hd2_le : d / 2 ≤ ‖x - a j‖ := by linarith
          exact div_le_div_of_nonneg_left (hq j).le (sq_pos_of_pos (by linarith))
            (sq_le_sq' (by linarith) hd2_le)
      _ ≤ ∑ j : Fin n, q j / (d / 2) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ div_nonneg (hq j).le (sq_nonneg _)
      _ = M := by rw [← Finset.sum_div]
  have hnorm_le_M : q i / ‖x - a i‖ ^ 2 ≤ M := by
    calc q i / ‖x - a i‖ ^ 2
        = ‖(q i / ‖x - a i‖ ^ 3) • (x - a i)‖ := hnorm_term.symm
      _ = ‖∑ j ∈ Finset.univ.erase i, (q j / ‖x - a j‖ ^ 3) • (x - a j)‖ := by
          rw [hterm_eq, norm_neg]
      _ ≤ M := hnorm_sum_le
  have hM_lt : M < q i / ‖x - a i‖ ^ 2 := by
    have hsq_lt : ‖x - a i‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hlt
    have hM1 : (M + 1) * r ^ 2 ≤ q i := by
      have h1 : (M + 1) * r ^ 2 ≤ qmin := (le_div_iff₀' (by linarith)).1 hr_sq
      exact h1.trans (hqmin_le i)
    have hMr : M * r ^ 2 < q i := by
      have : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      nlinarith
    have hMxi : M * ‖x - a i‖ ^ 2 < q i := by
      have : M * ‖x - a i‖ ^ 2 ≤ M * r ^ 2 := mul_le_mul_of_nonneg_left hsq_lt.le hM_nonneg
      linarith
    exact (lt_div_iff₀ (sq_pos_of_pos hxi_pos)).2 hMxi
  linarith

/-- A Morse Coulomb potential with `n > 0` distinct positive charges has only finitely many critical
points away from the charge locations. -/
theorem coulombPotential_crit_finite_of_morse {n : ℕ} (hn : 0 < n) {a : Fin n → R3}
    (ha : Function.Injective a) {q : Fin n → ℝ} (hq : ∀ i, 0 < q i)
    (hmorse : TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ) :
    {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.Finite := by
  obtain ⟨r, hr_pos, hr⟩ := coulombPotential_crit_away_from_charges ha hq
  let K : Set R3 := convexHull ℝ (Set.range a) \ ⋃ i : Fin n, Metric.ball (a i) r
  have hK_compact : IsCompact K :=
    (Set.finite_range a).isCompact.convexHull.diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hK_sub : K ⊆ (Set.range a)ᶜ := by
    intro x hxK hxr
    rcases hxr with ⟨i, rfl⟩
    exact hxK.2 (Set.mem_iUnion.2 ⟨i, Metric.mem_ball_self hr_pos⟩)
  have hcont : ContinuousOn (fderiv ℝ (coulombPotential a q)) K := by
    intro x hxK
    have hx' : ∀ i, x ≠ a i := fun i h ↦ hK_sub hxK ⟨i, h.symm⟩
    exact (((contDiffAt_coulombPotential a q hx' (m := 2)).fderiv_right (m := (1 : ℕ∞ω))
      (by norm_num)).continuousAt).continuousWithinAt
  have hfin_K : {x ∈ K | fderiv ℝ (coulombPotential a q) x = 0}.Finite :=
    (hmorse.mono hK_sub).finite_setOfPred_fderiv_eq_zero hK_compact hcont
  refine hfin_K.subset fun x hx ↦ ?_
  refine ⟨⟨coulombPotential_crit_mem_convexHull hn hq hx.1 hx.2, ?_⟩, hx.2⟩
  intro hmem
  rcases Set.mem_iUnion.1 hmem with ⟨i, hi⟩
  have hlt : ‖x - a i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hi
  have hle : r ≤ ‖x - a i‖ := hr x hx.1 hx.2 i
  linarith

/-! ### Section 3: Persistence of Finite Nondegenerate Critical Points and Charge Perturbation -/

/-- A finite family of distinct nondegenerate critical points of a `C³` family `F : P × R3 → ℝ`
contained in an open set `Ω ⊆ R3` persists to a family of distinct nondegenerate critical points
in `Ω` for all parameters `p` in a neighborhood of `p₀`. -/
theorem exists_fin_criticalPoint_continuation_mem_open {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {N : ℕ}
    {F : P × R3 → ℝ} {p₀ : P} {pts : Fin N → R3} {Ω : Set R3}
    (hΩ : IsOpen Ω) (hptsΩ : ∀ k, pts k ∈ Ω) (hinj : Function.Injective pts)
    (hcrit : ∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p₀, x)) (pts k))
    (hF : ∀ k, ContDiffAt ℝ 3 F (p₀, pts k)) :
    ∃ (ψ : Fin N → P → R3) (W : Set P),
      W ∈ 𝓝 p₀ ∧
      (∀ k, ψ k p₀ = pts k) ∧
      (∀ k, ContinuousAt (ψ k) p₀) ∧
      (∀ p ∈ W, Function.Injective (fun k ↦ ψ k p)) ∧
      (∀ p ∈ W, ∀ k, ψ k p ∈ Ω) ∧
      (∀ p ∈ W, ∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψ k p)) := by
  have hex : ∀ k : Fin N, ∃ ψk : P → R3,
      ψk p₀ = pts k ∧ ContinuousAt ψk p₀ ∧
      (∀ᶠ p in 𝓝 p₀, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψk p)) := by
    intro k
    obtain ⟨ψk, h0, hcd, hnd, -, -, -, -⟩ :=
      (hcrit k).exists_contDiffAt_criticalPoint_continuation (hF k)
    exact ⟨ψk, h0, hcd.continuousAt, hnd⟩
  choose ψ hψ0 hψcont hψnd using hex
  have hψΩ : ∀ k : Fin N, ∀ᶠ p in 𝓝 p₀, ψ k p ∈ Ω := fun k ↦
    (hψcont k).eventually (hΩ.mem_nhds (by rw [hψ0 k]; exact hptsΩ k))
  have hψne : ∀ pair : Fin N × Fin N,
      ∀ᶠ p in 𝓝 p₀, pair.1 ≠ pair.2 → ψ pair.1 p ≠ ψ pair.2 p := by
    rintro ⟨k, l⟩
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hkl hne
    · have hne0 : ψ k p₀ - ψ l p₀ ≠ 0 := by
        rw [hψ0 k, hψ0 l]
        exact sub_ne_zero.2 (hinj.ne hkl)
      filter_upwards [((hψcont k).sub (hψcont l)).eventually_ne hne0] with p hp _
      exact sub_ne_zero.1 hp
  have hall_nd : ∀ᶠ p in 𝓝 p₀,
      ∀ k : Fin N, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψ k p) :=
    Filter.eventually_all.2 hψnd
  have hall_Ω : ∀ᶠ p in 𝓝 p₀, ∀ k : Fin N, ψ k p ∈ Ω :=
    Filter.eventually_all.2 hψΩ
  have hall_ne : ∀ᶠ p in 𝓝 p₀,
      ∀ pair : Fin N × Fin N, pair.1 ≠ pair.2 → ψ pair.1 p ≠ ψ pair.2 p :=
    Filter.eventually_all.2 hψne
  let W : Set P :=
    {p | (∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψ k p)) ∧
      (∀ k, ψ k p ∈ Ω) ∧
      (∀ pair : Fin N × Fin N, pair.1 ≠ pair.2 → ψ pair.1 p ≠ ψ pair.2 p)}
  have hW : W ∈ 𝓝 p₀ := hall_nd.and (hall_Ω.and hall_ne)
  refine ⟨ψ, W, hW, hψ0, hψcont, ?_, fun p hp ↦ hp.2.1, fun p hp ↦ hp.1⟩
  intro p hp k l hkl
  by_contra hne
  exact hp.2.2 (k, l) hne hkl

/-- A finite family of distinct nondegenerate critical points of a `C³` family `F : P × R3 → ℝ`
persists to a family of distinct nondegenerate critical points for all parameters `p` in a
neighborhood of `p₀`. -/
theorem exists_fin_criticalPoint_continuation {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {N : ℕ}
    {F : P × R3 → ℝ} {p₀ : P} {pts : Fin N → R3}
    (hinj : Function.Injective pts)
    (hcrit : ∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p₀, x)) (pts k))
    (hF : ∀ k, ContDiffAt ℝ 3 F (p₀, pts k)) :
    ∃ (ψ : Fin N → P → R3) (W : Set P),
      W ∈ 𝓝 p₀ ∧
      (∀ k, ψ k p₀ = pts k) ∧
      (∀ k, ContinuousAt (ψ k) p₀) ∧
      (∀ p ∈ W, Function.Injective (fun k ↦ ψ k p)) ∧
      (∀ p ∈ W, ∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψ k p)) := by
  obtain ⟨ψ, W, hW, h0, hcont, hinj', -, hnd⟩ :=
    exists_fin_criticalPoint_continuation_mem_open isOpen_univ (fun _ ↦ trivial) hinj hcrit hF
  exact ⟨ψ, W, hW, h0, hcont, hinj', hnd⟩

/-- Unified charge perturbation theorem: given `n > 0` distinct charge locations with four
non-coplanar points, positive initial charges `q₀`, and `N` distinct nondegenerate critical points
of `coulombPotential a q₀` away from the charges, every `δ`-neighborhood of `q₀` contains a
positive charge vector `q` whose Coulomb potential is Morse on `(range a)ᶜ` and has finitely many
critical points, at least `N` in number. -/
theorem exists_morse_charge_perturbation {n N : ℕ} (hn : 0 < n) {a : Fin n → R3}
    (ha : Function.Injective a) (hnc : HasFourNonCoplanar a) {q₀ : Fin n → ℝ}
    (hq₀ : ∀ i, 0 < q₀ i) {pts : Fin N → R3} (hinj : Function.Injective pts)
    (hpts : ∀ k, pts k ∉ Set.range a)
    (hcrit : ∀ k, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a q₀) (pts k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℝ,
      (∀ i, |q i - q₀ i| < δ) ∧
      (∀ i, 0 < q i) ∧
      TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ ∧
      {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.Finite ∧
      N ≤ {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.ncard := by
  have hΩ_open : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hF : ∀ k : Fin N,
      ContDiffAt ℝ 3 (fun p : (Fin n → ℝ) × R3 ↦ coulombPotential a p.1 p.2) (q₀, pts k) :=
    fun k ↦ contDiffAt_coulombPotential_prod a (fun i h ↦ hpts k ⟨i, h.symm⟩)
  obtain ⟨ψ, W, hW, -, -, hψinj, hψΩ, hψcrit⟩ :=
    exists_fin_criticalPoint_continuation_mem_open hΩ_open hpts hinj hcrit hF
  have hU_mem : {q : Fin n → ℝ | (∀ i, |q i - q₀ i| < δ) ∧ (∀ i, 0 < q i)} ∈ 𝓝 q₀ := by
    have h1 : ∀ i : Fin n, ∀ᶠ q : Fin n → ℝ in 𝓝 q₀, |q i - q₀ i| < δ := fun i ↦ by
      have hc : ContinuousAt (fun q : Fin n → ℝ ↦ |q i - q₀ i|) q₀ :=
        ((continuous_apply i).sub continuous_const).abs.continuousAt
      exact hc.eventually (Iio_mem_nhds (by simpa only [sub_self, abs_zero] using hδ))
    have h2 : ∀ i : Fin n, ∀ᶠ q : Fin n → ℝ in 𝓝 q₀, 0 < q i := fun i ↦
      (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (hq₀ i))
    exact (Filter.eventually_all.2 h1).and (Filter.eventually_all.2 h2)
  have hWU : W ∩ {q : Fin n → ℝ | (∀ i, |q i - q₀ i| < δ) ∧ (∀ i, 0 < q i)} ∈ 𝓝 q₀ :=
    Filter.inter_mem hW hU_mem
  have hdense := dense_hasNondegenerateCriticalPointsOn_coulombPotential hnc
  obtain ⟨q, ⟨hqW, hqδ, hqpos⟩, hmorse⟩ :=
    (mem_closure_iff_nhds.1 (hdense q₀)) _ hWU
  have hfin : {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.Finite :=
    coulombPotential_crit_finite_of_morse hn ha hqpos hmorse
  have hsub : Set.range (fun k : Fin N ↦ ψ k q) ⊆
      {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0} := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hψΩ q hqW k, (hψcrit q hqW k).fderiv_eq_zero⟩
  have hcard : N ≤ {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.ncard := by
    calc N = Nat.card (Fin N) := (Nat.card_fin N).symm
      _ = (Set.range (fun k : Fin N ↦ ψ k q)).ncard :=
          (Set.ncard_range_of_injective (hψinj q hqW)).symm
      _ ≤ {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.ncard :=
          Set.ncard_le_ncard hsub hfin
  exact ⟨q, hqδ, hqpos, hmorse, hfin, hcard⟩

end Papers.arxiv_2607_27197
