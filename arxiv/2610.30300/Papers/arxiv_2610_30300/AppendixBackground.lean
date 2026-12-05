module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Convex.Cone.Pointed

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Convex and Variational Analysis Background on Euclidean Space

Formalization of the finite-dimensional convex and variational analysis background from
Appendix A of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`), stated on canonical
`EuclideanSpace ℝ (Fin n)` carriers and connected to `Mathlib`, `TauCeti`, and `PaperLib`
interfaces.

## Main declarations

- Convex sets, closed convex polyhedra, convex cones, and polyhedral cones:
  `convex_iff_open_segment`, `isConvexPolyhedron_iff_halfspace_inter`,
  `isClosed_and_convex_of_isConvexPolyhedron`, `IsCone`, `IsCone.convex_iff_nonneg_fin_sum_mem`,
  `conicHullFin`, `coe_pointedConeHull_range_eq_conicHullFin`, `IsPolyhedralCone`,
  `IsPolyhedralCone.isClosed_convex_cone`.
- Proper extended-real functions, sequential lower semicontinuity, convexity, strict convexity,
  `t`-strong convexity, and the class `Γ₀(ℝⁿ)`:
  `effDom`, `isProper_iff_effDom`, `isProperPotential_iff_effDom`,
  `lowerSemicontinuousAt_iff_seq`, `lowerSemicontinuous_iff_seq`,
  `not_lowerSemicontinuous_erealIndicator_openInterval`,
  `convex_epigraph_iff_effDom_comb`, `strictConvexOn_toReal_iff_effDom_comb`,
  `isStronglyConvexWith_iff_effDom_comb`, `inGamma0_iff_proper_lsc_convex`.
- Subdifferentiability, Rockafellar's differentiability criterion, and relative-interior
  subdifferential calculus rules:
  `IsSubdifferentiableAt`, `mem_subdifferential_iff_forall_effDom`,
  `isClosed_and_convex_subdifferential`,
  `existsUnique_subgradient_iff_differentiableAt`,
  `existsUnique_subgradient_coe_iff_differentiableAt`,
  `inGamma0_add_of_ri_inter_nonempty`, `subdifferential_add_eq_of_ri_inter_nonempty`,
  `inGamma0_comp_matrix_of_range_inter_ri_nonempty`,
  `subdifferential_comp_matrix_eq_of_range_inter_ri_nonempty`,
  `subdifferential_add_comp_matrix_eq_of_ri_inter_nonempty`.
- Monotone and maximal monotone set-valued mappings, characteristic indicator functions,
  Euclidean projections, and normal/tangent cones:
  `isSetMonotone_iff_inner_nonneg`, `isMaximalMonotone_iff_no_strict_monotone_extension`,
  `isMaximalMonotone_subdifferential_of_inGamma0`,
  `inGamma0_erealIndicator_iff`, `inGamma0_erealIndicator_iff_of_nonempty`,
  `existsUnique_argmin_norm_sq`, `eq_metricProj_iff_argmin_norm_sq`,
  `inner_sub_metricProj_le_zero`, `mem_normalCone_iff_of_mem`,
  `bouligandTangentCone_eq_polarCone_normalCone`, `mem_bouligandTangentCone_iff_forall_normalCone`.

## Source correspondence

Read against `sections/A_appendix_definitions.tex`
(`\label{app:A}`, lines 1–98 of `arXiv:2610.30300`):
- `\label{def:convex_sets}` (lines 5–7): `convex_iff_open_segment`.
- `\label{def:convex_polyhedron}` (lines 9–15): `isConvexPolyhedron_iff_halfspace_inter`,
  `isClosed_and_convex_of_isConvexPolyhedron`.
- `\label{def:convex_cones}` (lines 17–19): `IsCone`, `IsCone.convex_iff_nonneg_fin_sum_mem`.
- `\label{def:polyhedral_cones}` (lines 21–27): `conicHullFin`,
  `coe_pointedConeHull_range_eq_conicHullFin`, `IsPolyhedralCone`,
  `IsPolyhedralCone.isClosed_convex_cone`.
- `\label{def:prop_f}` (lines 29–31): `effDom`, `isProper_iff_effDom`,
  `isProperPotential_iff_effDom`.
- `\label{def:lsc_f}` (lines 33–35): `lowerSemicontinuousAt_iff_seq`,
  `lowerSemicontinuous_iff_seq`, `not_lowerSemicontinuous_erealIndicator_openInterval`.
- `\label{def:convex}` (lines 37–47): `convex_epigraph_iff_effDom_comb`,
  `strictConvexOn_toReal_iff_effDom_comb`, `isStronglyConvexWith_iff_effDom_comb`,
  `strictConvexOn_toReal_of_isStronglyConvexWith`, `inGamma0_iff_proper_lsc_convex`.
- `\label{def:subgrad}` and `\label{eq:conv_subdiff_char}` (lines 49–63):
  `IsSubdifferentiableAt`, `mem_subdifferential_iff_forall_effDom`,
  `isClosed_and_convex_subdifferential`, `existsUnique_subgradient_iff_differentiableAt`,
  `subdifferential_eq_singleton_gradient_of_differentiableAt`,
  `existsUnique_subgradient_coe_iff_differentiableAt`,
  `subdifferential_coe_eq_singleton_gradient`,
  `inGamma0_add_of_ri_inter_nonempty`, `subdifferential_add_eq_of_ri_inter_nonempty`,
  `inGamma0_comp_matrix_of_range_inter_ri_nonempty`,
  `subdifferential_comp_matrix_eq_of_range_inter_ri_nonempty`,
  `subdifferential_add_comp_matrix_eq_of_ri_inter_nonempty`.
- `\label{def:mmm}` and `\label{eq:monotone_inequality}` (lines 65–71):
  `isSetMonotone_iff_inner_nonneg`, `isMaximalMonotone_iff_no_strict_monotone_extension`,
  `isMaximalMonotone_subdifferential_of_inGamma0`.
- `\label{def:char_fun}` (lines 73–79): `erealIndicator_eq_charIndicator`,
  `inGamma0_erealIndicator_iff`, `inGamma0_erealIndicator_iff_of_nonempty`,
  `not_inGamma0_erealIndicator_empty`.
- `\label{def:projection}` and `\label{eq:char_projections}` (lines 81–86):
  `existsUnique_argmin_norm_sq`, `eq_metricProj_iff_argmin_norm_sq`,
  `inner_sub_metricProj_le_zero`.
- `\label{def:normal_cones}` (lines 88–98): `mem_normalCone_iff_of_mem`,
  `subdifferential_erealIndicator_eq_normalCone`, `bouligandTangentCone_eq_polarCone_normalCone`,
  `mem_bouligandTangentCone_iff_forall_normalCone`.

## Formalization Notes

Statement discrepancies noted against `sections/A_appendix_definitions.tex` (`arXiv:2610.30300`):
- In `\label{def:lsc_f}` (lines 33–35), global lower semicontinuity of
  $f \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ is written as sequential lower
  semicontinuity at every $\boldsymbol{x} \in \mathrm{dom}\, f$ rather than at every
  $\boldsymbol{x} \in \mathbb{R}^n$. Restricting to $\mathrm{dom}\, f$ admits the characteristic
  indicator of the non-closed open interval $(0, 1) \subset \mathbb{R}^1$
  (`not_lowerSemicontinuous_erealIndicator_openInterval`), which conflicts with
  `\label{def:char_fun}` (line 78). Global lower semicontinuity (`LowerSemicontinuous f`) is
  therefore characterized over all $\boldsymbol{x} \in \mathbb{R}^n$ in
  `lowerSemicontinuous_iff_seq`.
- In `\label{def:subgrad}` item (ii) (line 58), the preamble introduces an unused function
  $f \in \Gamma_0(\mathbb{R}^n)$; it is omitted in
  `inGamma0_comp_matrix_of_range_inter_ri_nonempty` and
  `subdifferential_comp_matrix_eq_of_range_inter_ri_nonempty`.
- In `\label{def:mmm}` (line 70), maximality of a monotone mapping $F$ is stated as "no other
  set-valued mapping strictly contains the graph of $F$", omitting "monotone"; maximality over
  monotone set-valued mappings is formalized in
  `isMaximalMonotone_iff_no_strict_monotone_extension`.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Convex sets, closed convex polyhedra, and convex/polyhedral cones -/

section SetsAndCones

/-- Open-segment characterization of convexity in `EuclideanSpace ℝ (Fin n)`: a set `C` is convex
if and only if `λ • x₁ + (1 - λ) • x₂ ∈ C` for all `x₁, x₂ ∈ C` and `λ ∈ (0, 1)`. -/
theorem convex_iff_open_segment {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    Convex ℝ C ↔
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, lam • x₁ + (1 - lam) • x₂ ∈ C := by
  rw [convex_iff_forall_pos]
  refine ⟨fun h x₁ hx₁ x₂ hx₂ lam hlam ↦
      h hx₁ hx₂ hlam.1 (sub_pos.mpr hlam.2) (add_sub_cancel lam 1),
    fun h x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  rw [eq_sub_of_add_eq' hab]
  exact h x₁ hx₁ x₂ hx₂ a ⟨ha, by linarith⟩

/-- Finite half-space intersection characterization of closed convex polyhedra in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isConvexPolyhedron_iff_halfspace_inter {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    TauCeti.IsConvexPolyhedron C ↔
      ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ),
        C = {x | ∀ i, ⟪u i, x⟫_ℝ ≤ r i} :=
  TauCeti.isConvexPolyhedron_iff_exists_inner_le

/-- Every convex polyhedron in `EuclideanSpace ℝ (Fin n)` is closed and convex. -/
theorem isClosed_and_convex_of_isConvexPolyhedron {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : TauCeti.IsConvexPolyhedron C) : IsClosed C ∧ Convex ℝ C := by
  obtain ⟨m, u, r, rfl⟩ := isConvexPolyhedron_iff_halfspace_inter.mp hC
  have h_eq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪u i, x⟫_ℝ ≤ r i} =
      ⋂ i : Fin m, {x | ⟪u i, x⟫_ℝ ≤ r i} := by ext x; simp
  rw [h_eq]
  refine ⟨isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id)
    continuous_const, convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  calc a * ⟪u i, x⟫_ℝ + b * ⟪u i, y⟫_ℝ
      ≤ a * r i + b * r i :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r i := by rw [← add_mul, hab, one_mul]

/-- A subset `K` of `EuclideanSpace ℝ (Fin n)` is a cone containing `0` if `0 ∈ K` and `K` is
invariant under positive scalar multiplication. -/
def IsCone {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ K ∧ ∀ x ∈ K, ∀ lam : ℝ, 0 < lam → lam • x ∈ K

theorem isCone_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsCone K =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ K ∧ ∀ x ∈ K, ∀ lam : ℝ, 0 < lam → lam • x ∈ K) := by
  rfl

@[simp, grind =]
theorem isCone_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsCone K ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ K ∧ ∀ x ∈ K, ∀ lam : ℝ, 0 < lam → lam • x ∈ K := by
  rfl

/-- A cone `K` containing `0` is closed under nonnegative scalar multiplication. -/
theorem IsCone.smul_mem_of_nonneg {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCone K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) {η : ℝ} (hη : 0 ≤ η) : η • x ∈ K := by
  rcases hη.eq_or_lt with rfl | hpos
  · simpa using hK.1
  · exact hK.2 x hx η hpos

/-- A cone `K` in `EuclideanSpace ℝ (Fin n)` is convex if and only if it is closed under arbitrary
finite nonnegative linear combinations. -/
theorem IsCone.convex_iff_nonneg_fin_sum_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCone K) :
    Convex ℝ K ↔
      ∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n)) (η : Fin m → ℝ),
        (∀ i, x i ∈ K) → (∀ i, 0 ≤ η i) → (∑ i, η i • x i) ∈ K := by
  refine ⟨fun hconv m x η hx hη ↦ ?_, fun hsum x₁ hx₁ x₂ hx₂ a b ha hb _ ↦ ?_⟩
  · have hadd : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K := fun u hu v hv ↦ by
      have hmid := hconv hu hv (show 0 ≤ (2⁻¹ : ℝ) by positivity)
        (show 0 ≤ (2⁻¹ : ℝ) by positivity) (by norm_num)
      simpa [smul_add, smul_smul] using hK.2 _ hmid 2 zero_lt_two
    exact Finset.sum_induction (fun i ↦ η i • x i) (· ∈ K) (fun a b ha hb ↦ hadd a ha b hb) hK.1
      fun i _ ↦ hK.smul_mem_of_nonneg (hx i) (hη i)
  · simpa [Fin.sum_univ_two] using
      hsum 2 ![x₁, x₂] ![a, b] (Fin.forall_fin_two.mpr ⟨hx₁, hx₂⟩)
        (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

/-- Conical hull of a finite family `x : Fin m → EuclideanSpace ℝ (Fin n)`, consisting of all
nonnegative linear combinations `∑ i, η i • x i` with `η i ≥ 0`. -/
def conicHullFin {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ η : Fin m → ℝ, (∀ i, 0 ≤ η i) ∧ y = ∑ i, η i • x i}

theorem conicHullFin_def {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    conicHullFin x = {y | ∃ η : Fin m → ℝ, (∀ i, 0 ≤ η i) ∧ y = ∑ i, η i • x i} := by rfl

@[simp, grind =]
theorem mem_conicHullFin_iff {n m : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ conicHullFin x ↔ ∃ η : Fin m → ℝ, (∀ i, 0 ≤ η i) ∧ y = ∑ i, η i • x i := by rfl

/-- The finite conical hull `conicHullFin x` coincides with the carrier of
`PointedCone.hull ℝ (Set.range x)`. -/
theorem coe_pointedConeHull_range_eq_conicHullFin {n m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (PointedCone.hull ℝ (Set.range x) : Set (EuclideanSpace ℝ (Fin n))) = conicHullFin x := by
  classical
  let M : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := conicHullFin x
      zero_mem' := ⟨0, fun _ ↦ le_rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨η₁, hη₁, rfl⟩ ⟨η₂, hη₂, rfl⟩
        exact ⟨η₁ + η₂, fun i ↦ add_nonneg (hη₁ i) (hη₂ i),
          by simp [add_smul, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro c _ ⟨η, hη, rfl⟩
        refine ⟨fun i ↦ (c : ℝ) * η i, fun i ↦ mul_nonneg c.2 (hη i), ?_⟩
        change (c : ℝ) • ∑ i, η i • x i = ∑ i, ((c : ℝ) * η i) • x i
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_smul (c : ℝ) (η i) (x i)).symm }
  apply Set.Subset.antisymm
  · exact (Submodule.span_le (p := M)).mpr <| by
      rintro _ ⟨j, rfl⟩
      refine ⟨fun i ↦ if i = j then 1 else 0, fun i ↦ ?_, by simp⟩
      dsimp only; split_ifs <;> positivity
  · rintro _ ⟨η, hη, rfl⟩
    refine (PointedCone.hull ℝ (Set.range x)).sum_mem fun i _ ↦ ?_
    exact Submodule.smul_mem (PointedCone.hull ℝ (Set.range x)) (⟨η i, hη i⟩ : ℝ≥0)
      (Submodule.subset_span ⟨i, rfl⟩)

/-- A subset `K` of `EuclideanSpace ℝ (Fin n)` is a polyhedral cone if `K = conicHullFin x` for
some finite family of generators `x : Fin m → EuclideanSpace ℝ (Fin n)`. -/
def IsPolyhedralCone {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n)), K = conicHullFin x

theorem isPolyhedralCone_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsPolyhedralCone K = ∃ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n)), K = conicHullFin x := by
  rfl

@[simp, grind =]
theorem isPolyhedralCone_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsPolyhedralCone K ↔ ∃ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n)), K = conicHullFin x := by
  rfl

/-- Every polyhedral cone in `EuclideanSpace ℝ (Fin n)` is a closed convex cone. -/
theorem IsPolyhedralCone.isClosed_convex_cone {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsPolyhedralCone K) : IsClosed K ∧ Convex ℝ K ∧ IsCone K := by
  classical
  obtain ⟨m, x, rfl⟩ := hK
  rw [← coe_pointedConeHull_range_eq_conicHullFin]
  set C : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := PointedCone.hull ℝ (Set.range x)
  have hFG : C.FG := ⟨Finset.univ.image x, by simp [C, PointedCone.hull]⟩
  have hcl : IsClosed (C : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨f, hfC, hfz⟩ := hFG.exists_cone_dual_nonneg_and_lt_zero (show z ∉ C from hz)
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin n) | f w < 0} :=
      isOpen_lt f.continuous_of_finiteDimensional continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds hfz) fun w hw hwC ↦ not_le_of_gt hw (hfC w hwC)
  exact ⟨hcl, C.convex, C.zero_mem, fun y hy lam hlam ↦ C.smul_mem hlam.le hy⟩

end SetsAndCones

/-! ### Proper functions, lower semicontinuity, convexity, and `Γ₀(ℝⁿ)` -/

section FunctionsAndGamma0

/-- Effective domain `{x | f x < ⊤}` of an extended-real function on `EuclideanSpace ℝ (Fin n)`. -/
def effDom {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x < ⊤}

theorem effDom_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    effDom f = {x | f x < ⊤} := by rfl

@[simp, grind =]
theorem mem_effDom_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ effDom f ↔ f x < ⊤ := by rfl

theorem mem_effDom_iff_ne_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ effDom f ↔ f x ≠ ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]

theorem effDom_eq_setOf_ne_top {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    effDom f = {x | f x ≠ ⊤} := by ext x; exact mem_effDom_iff_ne_top

theorem eq_top_of_notMem_effDom {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ effDom f) : f x = ⊤ :=
  not_ne_iff.mp (mt mem_effDom_iff_ne_top.mpr hx)

/-- Equivalence between `TauCeti.IsProper f` and nonemptiness of `effDom f` together with
`⊥ < f x` on `effDom f`. -/
theorem isProper_iff_effDom {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    TauCeti.IsProper f ↔ (effDom f).Nonempty ∧ ∀ x ∈ effDom f, ⊥ < f x := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun ⟨hbot, x₀, hx₀⟩ ↦
      ⟨⟨x₀, mem_effDom_iff_ne_top.mpr hx₀⟩, fun x _ ↦ bot_lt_iff_ne_bot.mpr (hbot x)⟩,
    fun ⟨⟨x₀, hx₀⟩, hgt⟩ ↦ ⟨fun x ↦ ?_, x₀, mem_effDom_iff_ne_top.mp hx₀⟩⟩
  by_cases hx : x ∈ effDom f
  · exact bot_lt_iff_ne_bot.mp (hgt x hx)
  · rw [eq_top_of_notMem_effDom hx]; exact top_ne_bot

/-- Equivalence between `VariationalAnalysis.IsProperPotential f` and nonemptiness of `effDom f`
together with `⊥ < f x` on `effDom f`. -/
theorem isProperPotential_iff_effDom {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    VariationalAnalysis.IsProperPotential f ↔ (effDom f).Nonempty ∧ ∀ x ∈ effDom f, ⊥ < f x := by
  rw [VariationalAnalysis.isProperPotential_iff, ← TauCeti.isProper_iff, isProper_iff_effDom]

/-- Sequential `liminf` characterization of pointwise lower semicontinuity on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuousAt_iff_seq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} :
    LowerSemicontinuousAt f x ↔
      ∀ xk : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto xk atTop (𝓝 x) → f x ≤ liminf (fun k ↦ f (xk k)) atTop := by
  refine ⟨fun hf xk hxk ↦ hf.le_liminf.trans hxk.liminf_le_liminf_comp, fun hseq y hy ↦ ?_⟩
  by_contra hnot
  rw [Metric.eventually_nhds_iff] at hnot
  push Not at hnot
  choose xk hdist hle using fun k : ℕ ↦ hnot ((k : ℝ) + 1)⁻¹ (by positivity)
  have hxk : Tendsto xk atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist k).le) ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : liminf (fun k ↦ f (xk k)) atTop ≤ y :=
    liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hle))
  exact not_lt_of_ge (hseq xk hxk) (hlim.trans_lt hy)

/-- Sequential `liminf` characterization of global lower semicontinuity on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuous_iff_seq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    LowerSemicontinuous f ↔
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ xk : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto xk atTop (𝓝 x) → f x ≤ liminf (fun k ↦ f (xk k)) atTop :=
  ⟨fun hf x ↦ lowerSemicontinuousAt_iff_seq.mp (hf x),
    fun h x ↦ lowerSemicontinuousAt_iff_seq.mpr (h x)⟩

/-- Counterexample showing that sequential lower semicontinuity restricted to `effDom f` does not
imply global `LowerSemicontinuous f`: the characteristic indicator of
`{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ (0, 1)}` is proper, convex, and lower semicontinuous at
every point of its effective domain, yet is not globally lower semicontinuous. -/
theorem not_lowerSemicontinuous_erealIndicator_openInterval :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let f : EuclideanSpace ℝ (Fin 1) → EReal := Optimization.erealIndicator U
    TauCeti.IsProper f ∧
      (∀ x ∈ effDom f, LowerSemicontinuousAt f x) ∧
      ¬ LowerSemicontinuous f := by
  intro U f
  have hU_open : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hx₀ : WithLp.toLp 2 ![(2⁻¹ : ℝ)] ∈ U := by
    change (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1; norm_num
  have hdom : effDom f = U := by ext x; by_cases hx : x ∈ U <;> simp [f, hx]
  refine ⟨isProper_iff_effDom.mpr ⟨⟨_, hdom ▸ hx₀⟩, fun x hx ↦ ?_⟩, fun x hx y hy ↦ ?_,
    fun hlsc ↦ ?_⟩
  · rw [hdom] at hx; simp [f, hx]
  · rw [hdom] at hx
    have hy0 : y < 0 := by simpa [f, hx] using hy
    filter_upwards [hU_open.mem_nhds hx] with z hz
    simpa [f, hz] using hy0
  · let xk : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((k : ℝ) + 2)⁻¹ • EuclideanSpace.single 0 1
    have hxk_mem : ∀ k, xk k ∈ U := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      change (((k : ℝ) + 2)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∈ Set.Ioo (0 : ℝ) 1
      simp [inv_pos.mpr (zero_lt_one.trans hk), inv_lt_one_of_one_lt₀ hk]
    have hxk_lim : Tendsto xk atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [xk] using hinv.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have h0_not : (0 : EuclideanSpace ℝ (Fin 1)) ∉ U := fun h0 ↦ h0.1.ne rfl
    have hle := (lowerSemicontinuous_iff_seq.mp hlsc) 0 xk hxk_lim
    simp [f, h0_not, hxk_mem] at hle

/-- Convex-combination characterization of epigraph convexity on `effDom f` for functions never
taking `⊥`. -/
theorem convex_epigraph_iff_effDom_comb {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} ↔
      Convex ℝ (effDom f) ∧
        ∀ x₁ ∈ effDom f, ∀ x₂ ∈ effDom f, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • x₁ + (1 - lam) • x₂) ≤
            (lam : EReal) * f x₁ + ((1 - lam : ℝ) : EReal) * f x₂ := by
  refine ⟨fun hf ↦ ⟨effDom_eq_setOf_ne_top f ▸ TauCeti.convex_setOf_ne_top hf,
      fun x₁ hx₁ x₂ hx₂ lam hlam ↦ ?_⟩,
    fun ⟨hdom, hcomb⟩ p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · have hx₁' := mem_effDom_iff_ne_top.mp hx₁
    have hx₂' := mem_effDom_iff_ne_top.mp hx₂
    have hle := TauCeti.le_coe_of_convex_epigraph hf hx₁' hx₂' hlam.1 (sub_nonneg.mpr hlam.2)
      (add_sub_cancel lam 1)
    rwa [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hx₁' (hbot x₁),
      EReal.coe_toReal hx₂' (hbot x₂)] at hle
  · simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
    have hx₁ : p₁.1 ∈ effDom f := lt_of_le_of_lt hp₁ (EReal.coe_lt_top p₁.2)
    have hx₂ : p₂.1 ∈ effDom f := lt_of_le_of_lt hp₂ (EReal.coe_lt_top p₂.2)
    have hx₁' := mem_effDom_iff_ne_top.mp hx₁
    have hx₂' := mem_effDom_iff_ne_top.mp hx₂
    have hr₁ : (f p₁.1).toReal ≤ p₁.2 :=
      EReal.coe_le_coe_iff.mp (EReal.coe_toReal hx₁' (hbot _) ▸ hp₁)
    have hr₂ : (f p₂.1).toReal ≤ p₂.2 :=
      EReal.coe_le_coe_iff.mp (EReal.coe_toReal hx₂' (hbot _) ▸ hp₂)
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb_eq]
    refine (hcomb p₁.1 hx₁ p₂.1 hx₂ a ha_mem).trans ?_
    rw [← EReal.coe_toReal hx₁' (hbot _), ← EReal.coe_toReal hx₂' (hbot _),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith

/-- Strict convexity on `effDom f` characterized via strict extended-real inequalities along open
line segments. -/
theorem strictConvexOn_toReal_iff_effDom_comb {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    StrictConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) ↔
      Convex ℝ (effDom f) ∧
        ∀ x₁ ∈ effDom f, ∀ x₂ ∈ effDom f, x₁ ≠ x₂ → ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
          f (lam • x₁ + (1 - lam) • x₂) <
            (lam : EReal) * f x₁ + ((1 - lam : ℝ) : EReal) * f x₂ := by
  refine ⟨fun ⟨hdom, hstr⟩ ↦ ⟨hdom, fun x₁ hx₁ x₂ hx₂ hne lam hlam ↦ ?_⟩,
    fun ⟨hdom, hstr⟩ ↦ ⟨hdom, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩⟩
  · have hx₁' := mem_effDom_iff_ne_top.mp hx₁
    have hx₂' := mem_effDom_iff_ne_top.mp hx₂
    have hmid := mem_effDom_iff_ne_top.mp
      (hdom hx₁ hx₂ hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1))
    have hlt := hstr hx₁ hx₂ hne hlam.1 (sub_pos.mpr hlam.2) (add_sub_cancel lam 1)
    simp only [smul_eq_mul] at hlt
    rw [← EReal.coe_toReal hmid (hbot _), ← EReal.coe_toReal hx₁' (hbot x₁),
      ← EReal.coe_toReal hx₂' (hbot x₂), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr hlt
  · have hx₁' := mem_effDom_iff_ne_top.mp hx₁
    have hx₂' := mem_effDom_iff_ne_top.mp hx₂
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have hmid := mem_effDom_iff_ne_top.mp (hdom hx₁ hx₂ ha.le hb.le hab)
    have hlt := hstr x₁ hx₁ x₂ hx₂ hne a ⟨ha, by linarith⟩
    rw [← hb_eq, ← EReal.coe_toReal hmid (hbot _), ← EReal.coe_toReal hx₁' (hbot x₁),
      ← EReal.coe_toReal hx₂' (hbot x₂), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_lt_coe_iff] at hlt
    simpa [smul_eq_mul] using hlt

/-- Quadratic-defect characterization of `t`-strong convexity
(`VariationalAnalysis.IsStronglyConvexWith t f`) on `effDom f` for functions never taking `⊥`. -/
theorem isStronglyConvexWith_iff_effDom_comb {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {t : ℝ} (hbot : ∀ x, f x ≠ ⊥) :
    VariationalAnalysis.IsStronglyConvexWith t f ↔
      Convex ℝ (effDom f) ∧
        ∀ x₁ ∈ effDom f, ∀ x₂ ∈ effDom f, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • x₁ + (1 - lam) • x₂) ≤
            (lam : EReal) * f x₁ + ((1 - lam : ℝ) : EReal) * f x₂ -
              (((t / 2) * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 : ℝ) : EReal) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot, ← effDom_eq_setOf_ne_top]
  refine ⟨fun ⟨hdom, hsc⟩ ↦ ⟨hdom, fun x₁ hx₁ x₂ hx₂ lam hlam ↦ ?_⟩,
    fun ⟨hdom, hsc⟩ ↦ ⟨hdom, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩⟩
  · have hx₁' := mem_effDom_iff_ne_top.mp hx₁
    have hx₂' := mem_effDom_iff_ne_top.mp hx₂
    have hmid := mem_effDom_iff_ne_top.mp
      (hdom hx₁ hx₂ hlam.1 (sub_nonneg.mpr hlam.2) (add_sub_cancel lam 1))
    have hle := hsc hx₁ hx₂ hlam.1 (sub_nonneg.mpr hlam.2) (add_sub_cancel lam 1)
    simp only [smul_eq_mul] at hle
    rw [← EReal.coe_toReal hmid (hbot _), ← EReal.coe_toReal hx₁' (hbot x₁),
      ← EReal.coe_toReal hx₂' (hbot x₂), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · have hx₁' := mem_effDom_iff_ne_top.mp hx₁
    have hx₂' := mem_effDom_iff_ne_top.mp hx₂
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have hmid := mem_effDom_iff_ne_top.mp (hdom hx₁ hx₂ ha hb hab)
    have hle := hsc x₁ hx₁ x₂ hx₂ a ⟨ha, by linarith⟩
    rw [← hb_eq, ← EReal.coe_toReal hmid (hbot _), ← EReal.coe_toReal hx₁' (hbot x₁),
      ← EReal.coe_toReal hx₂' (hbot x₂), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    simp only [smul_eq_mul]
    linarith

/-- Every `t`-strongly convex function with `0 < t` and `∀ x, f x ≠ ⊥` is strictly convex on
`effDom f`. -/
theorem strictConvexOn_toReal_of_isStronglyConvexWith {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {t : ℝ} (ht : 0 < t) (hbot : ∀ x, f x ≠ ⊥)
    (hf : VariationalAnalysis.IsStronglyConvexWith t f) :
    StrictConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) := by
  have hsc := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot).mp hf
  rw [effDom_eq_setOf_ne_top]
  exact hsc.strictConvexOn ht

/-- Equivalence between `VariationalAnalysis.InGamma0 f` and being proper, globally lower
semicontinuous, and convex on `effDom f`. -/
theorem inGamma0_iff_proper_lsc_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    VariationalAnalysis.InGamma0 f ↔
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ (effDom f) ∧
        ∀ x₁ ∈ effDom f, ∀ x₂ ∈ effDom f, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          f (lam • x₁ + (1 - lam) • x₂) ≤
            (lam : EReal) * f x₁ + ((1 - lam : ℝ) : EReal) * f x₂ := by
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff,
    ← TauCeti.isProper_iff]
  refine ⟨fun ⟨hp, hlsc, hepi⟩ ↦ ?_, fun ⟨hp, hlsc, hdom, hcomb⟩ ↦ ?_⟩
  · have h := (convex_epigraph_iff_effDom_comb (TauCeti.isProper_iff.mp hp).1).mp hepi
    exact ⟨hp, hlsc, h.1, h.2⟩
  · exact ⟨hp, hlsc,
      (convex_epigraph_iff_effDom_comb (TauCeti.isProper_iff.mp hp).1).mpr ⟨hdom, hcomb⟩⟩

end FunctionsAndGamma0

/-! ### Subdifferentiability, Rockafellar's differentiability criterion, and calculus rules -/

section SubdifferentialCalculus

/-- Subdifferentiability of `f` at `x`: the subdifferential
`TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x` is nonempty. -/
def IsSubdifferentiableAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x).Nonempty

theorem isSubdifferentiableAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsSubdifferentiableAt f x =
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x).Nonempty := by rfl

@[simp, grind =]
theorem isSubdifferentiableAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsSubdifferentiableAt f x ↔
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x).Nonempty := by rfl

/-- For any proper function `f` (in particular any `f ∈ Γ₀(ℝⁿ)`), `p` belongs to
`TauCeti.subdifferential (innerₗ _) f x` if and only if `f x + ⟪p, y - x⟫_ℝ ≤ f y` for every
`y ∈ effDom f`. -/
theorem mem_subdifferential_iff_forall_effDom {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : TauCeti.IsProper f) {x p : EuclideanSpace ℝ (Fin n)} :
    p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x ↔
      ∀ y ∈ effDom f, f x + (⟪p, y - x⟫_ℝ : EReal) ≤ f y := by
  obtain ⟨hbot, y₀, hy₀⟩ := TauCeti.isProper_iff.mp hf
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨fun ⟨_, _, h⟩ y _ ↦ ?_, fun h ↦ ⟨hbot x, ?_, fun y ↦ ?_⟩⟩
  · have hy := h y
    rwa [innerₗ_apply_apply, real_inner_comm] at hy
  · intro htop
    have hy₀' := h y₀ (mem_effDom_iff_ne_top.mpr hy₀)
    rw [htop, EReal.top_add_coe] at hy₀'
    exact hy₀ (top_le_iff.mp hy₀')
  · by_cases hy : y ∈ effDom f
    · rw [innerₗ_apply_apply, real_inner_comm]; exact h y hy
    · rw [eq_top_of_notMem_effDom hy]; exact le_top

/-- The convex subdifferential at `x` is closed and convex. -/
theorem isClosed_and_convex_subdifferential {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x) ∧
      Convex ℝ (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x) :=
  ⟨TauCeti.isClosed_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun _ ↦ continuous_const.inner continuous_id) f x,
    TauCeti.convex_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x⟩

private lemma mem_interior_of_existsUnique_subgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) {x : E}
    (huniq : ∃! p, p ∈ TauCeti.subdifferential (innerₗ E) f x) :
    x ∈ interior {z : E | f z ≠ ⊤} := by
  obtain ⟨p, hp, hp_uniq⟩ := huniq
  have hx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hp
  have hx_bot : f x ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hp
  set D : Set E := {z : E | f z ≠ ⊤}
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hf
  by_contra hx_nint
  have hadd_sub : ∀ v : E, (∀ z ∈ D, ⟪z - x, v⟫_ℝ ≤ 0) →
      p + v ∈ TauCeti.subdifferential (innerₗ E) f x := fun v hv_le ↦ by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hx_bot, hx_top, fun z ↦ ?_⟩
    by_cases hz : z ∈ D
    · calc f x + (innerₗ E (z - x) (p + v) : EReal)
          = f x + (⟪z - x, p⟫_ℝ : EReal) + (⟪z - x, v⟫_ℝ : EReal) := by
              rw [map_add, innerₗ_apply_apply, innerₗ_apply_apply, EReal.coe_add, add_assoc]
        _ ≤ f x + (⟪z - x, p⟫_ℝ : EReal) + 0 := add_le_add_right (by exact_mod_cast hv_le z hz) _
        _ ≤ f z := by rw [add_zero]; exact TauCeti.add_le_of_mem_subdifferential (innerₗ E) hp z
    · rw [not_ne_iff.mp hz]; exact le_top
  by_cases hint_ne : (interior D).Nonempty
  · obtain ⟨ℓ, hℓ_ne, hℓ_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hD_conv hx_nint hint_ne
    set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hv_ne : v ≠ 0 :=
      fun hv0 ↦ hℓ_ne ((InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff.mp hv0)
    have hv_le : ∀ z ∈ D, ⟪z - x, v⟫_ℝ ≤ 0 := fun z hz ↦ by
      have hv_app : ∀ w : E, ℓ w = ⟪v, w⟫_ℝ := fun w ↦ by simp [v]
      rw [real_inner_comm, inner_sub_right, sub_nonpos, ← hv_app z, ← hv_app x]
      exact hℓ_le z hz
    exact hv_ne (by simpa using congrArg (· - p) (hp_uniq (p + v) (hadd_sub v hv_le)))
  · rw [Set.not_nonempty_iff_eq_empty] at hint_ne
    have hspan_ne_top : (affineSpan ℝ D).direction ≠ ⊤ := fun hdir_top ↦ by
      obtain ⟨c, hc⟩ := Set.Nonempty.intrinsicInterior hD_conv ⟨x, hx_top⟩
      have hnhds := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc
      let ψ : E → (affineSpan ℝ D).direction := fun z ↦ ⟨z - c, hdir_top ▸ Submodule.mem_top⟩
      have hψ : Continuous ψ := (continuous_id.sub continuous_const).subtype_mk _
      have hψc : ψ c = 0 := Subtype.ext (sub_self c)
      have hc_int : c ∈ interior D := mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset (hψ.continuousAt.preimage_mem_nhds (hψc ▸ hnhds)) fun z hz ↦ by
          simpa [ψ] using hz
      exact Set.notMem_empty c (hint_ne ▸ hc_int)
    have horth_ne : (affineSpan ℝ D).directionᗮ ≠ ⊥ := fun horth_bot ↦ hspan_ne_top <| by
      have h := Submodule.orthogonal_orthogonal (affineSpan ℝ D).direction
      rw [horth_bot, Submodule.bot_orthogonal_eq_top] at h; exact h.symm
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hv_le : ∀ z ∈ D, ⟪z - x, v⟫_ℝ ≤ 0 := fun z hz ↦ by
      have hzx : z - x ∈ (affineSpan ℝ D).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hz (show x ∈ D from hx_top)
      rw [real_inner_comm, (Submodule.mem_orthogonal' _ v).mp hv_mem (z - x) hzx]
    exact hv_ne (by simpa using congrArg (· - p) (hp_uniq (p + v) (hadd_sub v hv_le)))

private lemma hasGradientAt_of_existsUnique_subgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ z, f z ≠ ⊥) {x p : E}
    (hp : p ∈ TauCeti.subdifferential (innerₗ E) f x)
    (huniq : ∀ q ∈ TauCeti.subdifferential (innerₗ E) f x, q = p) :
    x ∈ interior {z : E | f z ≠ ⊤} ∧ HasGradientAt (fun z ↦ (f z).toReal) p x := by
  classical
  have hx_int : x ∈ interior {z : E | f z ≠ ⊤} :=
    mem_interior_of_existsUnique_subgradient hf ⟨p, hp, huniq⟩
  obtain ⟨r, hr, hrD⟩ : ∃ r > 0, closedBall x r ⊆ interior {z : E | f z ≠ ⊤} :=
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx_int)
  have hne_K : ∀ z ∈ closedBall x r, (TauCeti.subdifferential (innerₗ E) f z).Nonempty :=
    fun z hz ↦ TauCeti.nonempty_subdifferential_of_mem_interior hf hbot (hrD hz)
  let T : E → E := fun z ↦ if hz : z ∈ closedBall x r then (hne_K z hz).some else p
  have hTx : T x = p := by
    have hxK : x ∈ closedBall x r := mem_closedBall_self hr.le
    exact huniq (T x) (by simp only [T, hxK, ↓reduceDIte]; exact (hne_K x hxK).some_mem)
  have hT_cont : ContinuousAt T x := by
    rw [ContinuousAt, hTx, Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVU, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp hU
    set G : Set (E × E) :=
      {w : E × E | w.1 ∈ closedBall x r ∧ w.2 ∈ TauCeti.subdifferential (innerₗ E) f w.1}
    have hG_comp : IsCompact G :=
      TauCeti.isCompact_setOf_mem_subdifferential hf hbot (isCompact_closedBall x r) hrD
    set F : Set (E × E) := G ∩ (Set.univ ×ˢ Vᶜ)
    have hproj_closed : IsClosed (Prod.fst '' F) :=
      ((hG_comp.inter_right (isClosed_univ.prod hV_open.isClosed_compl)).image
        continuous_fst).isClosed
    have hx_notMem : x ∉ Prod.fst '' F := by
      rintro ⟨⟨z, q⟩, ⟨⟨_, hq_sub⟩, _, hqV⟩, hzx⟩
      dsimp only at hzx hq_sub hqV; subst hzx
      exact hqV (huniq q hq_sub ▸ hpV)
    refine Filter.mem_of_superset
      (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
        (hproj_closed.isOpen_compl.mem_nhds hx_notMem)) ?_
    rintro z ⟨hz_ball, hz_notF⟩
    have hzK : z ∈ closedBall x r := ball_subset_closedBall hz_ball
    have hTz_sub : T z ∈ TauCeti.subdifferential (innerₗ E) f z := by
      simp only [T, hzK, ↓reduceDIte]; exact (hne_K z hzK).some_mem
    apply hVU; by_contra hTz_notV
    exact hz_notF ⟨(z, T z), ⟨⟨hzK, hTz_sub⟩, trivial, hTz_notV⟩, rfl⟩
  have hT_ev : ∀ᶠ z in 𝓝 x, T z ∈ TauCeti.subdifferential (innerₗ E) f z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have hzK : z ∈ closedBall x r := ball_subset_closedBall hz
    simp only [T, hzK, ↓reduceDIte]; exact (hne_K z hzK).some_mem
  exact ⟨hx_int, hTx ▸ TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient hT_cont hT_ev⟩

/-- Rockafellar's differentiability criterion for `f ∈ Γ₀(ℝⁿ)`: `f` has a unique subgradient at `x`
if and only if `x ∈ interior (effDom f)` and `z ↦ (f z).toReal` is differentiable at `x`. -/
theorem existsUnique_subgradient_iff_differentiableAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : VariationalAnalysis.InGamma0 f)
    {x : EuclideanSpace ℝ (Fin n)} :
    (∃! p, p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x) ↔
      x ∈ interior (effDom f) ∧ DifferentiableAt ℝ (fun z ↦ (f z).toReal) x := by
  rw [effDom_eq_setOf_ne_top]
  refine ⟨fun ⟨p, hp, huniq⟩ ↦ ?_, fun ⟨hx_int, hd⟩ ↦ ?_⟩
  · obtain ⟨hx_int, hgrad⟩ :=
      hasGradientAt_of_existsUnique_subgradient hf.convex_epigraph hf.ne_bot hp huniq
    exact ⟨hx_int, hgrad.differentiableAt⟩
  · have hdom : ∀ᶠ z in 𝓝 x, f z ≠ ⊤ := mem_interior_iff_mem_nhds.mp hx_int
    exact ⟨gradient (fun z ↦ (f z).toReal) x,
      TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot
        (interior_subset hx_int) hd,
      fun q hq ↦ (TauCeti.gradient_toReal_eq_of_mem_subdifferential hq hdom hd).symm⟩

/-- At any interior differentiability point `x ∈ interior (effDom f)` of `f ∈ Γ₀(ℝⁿ)`, the
subdifferential reduces to the singleton `{gradient (fun z ↦ (f z).toReal) x}`. -/
theorem subdifferential_eq_singleton_gradient_of_differentiableAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : VariationalAnalysis.InGamma0 f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior (effDom f))
    (hd : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x =
      {gradient (fun z ↦ (f z).toReal) x} := by
  rw [effDom_eq_setOf_ne_top] at hx
  have hdom : ∀ᶠ z in 𝓝 x, f z ≠ ⊤ := mem_interior_iff_mem_nhds.mp hx
  ext q; simp only [Set.mem_singleton_iff]
  exact ⟨fun hq ↦ (TauCeti.gradient_toReal_eq_of_mem_subdifferential hq hdom hd).symm,
    fun hq ↦ hq ▸ TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot
      (interior_subset hx) hd⟩

private lemma inGamma0_coe_of_convexOn_univ {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ConvexOn ℝ Set.univ u) : VariationalAnalysis.InGamma0 (fun z ↦ (u z : EReal)) := by
  rw [VariationalAnalysis.inGamma0_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_,
    by simpa using TauCeti.convexOn_iff_convex_epigraph_ite.mp hu⟩
  induction y with
  | bot => convert isOpen_univ; ext z; simp
  | top => convert isOpen_empty; ext z; simp
  | coe c =>
    have heq : (fun z ↦ (u z : EReal)) ⁻¹' Set.Ioi (c : EReal) = u ⁻¹' Set.Ioi c := by
      ext z; simp
    rw [heq]; exact isOpen_Ioi.preimage hu.locallyLipschitz.continuous

/-- Real-valued Rockafellar differentiability criterion: for a convex function
`u : EuclideanSpace ℝ (Fin n) → ℝ`, `u` has a unique subgradient at `x` if and only if `u` is
differentiable at `x`. -/
theorem existsUnique_subgradient_coe_iff_differentiableAt {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Set.univ u)
    {x : EuclideanSpace ℝ (Fin n)} :
    (∃! p, p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (u z : EReal)) x) ↔ DifferentiableAt ℝ u x := by
  rw [existsUnique_subgradient_iff_differentiableAt (inGamma0_coe_of_convexOn_univ hu)]
  have hdom : effDom (fun z ↦ (u z : EReal)) = Set.univ := by ext z; simp [effDom]
  simp [hdom]

/-- For a convex real-valued function `u : EuclideanSpace ℝ (Fin n) → ℝ` differentiable at `x`,
its subdifferential at `x` equals `{gradient u x}`. -/
theorem subdifferential_coe_eq_singleton_gradient {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Set.univ u)
    {x : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ u x) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (u z : EReal)) x =
      {gradient u x} := by
  have hx : x ∈ interior (effDom (fun z ↦ (u z : EReal))) := by simp [effDom]
  simpa using subdifferential_eq_singleton_gradient_of_differentiableAt
    (inGamma0_coe_of_convexOn_univ hu) hx (by simpa using hd)

private lemma exists_separating_vector_of_ri_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (L : E₁ →ₗ[ℝ] E₂) {g₁ : E₁ → EReal} {g₂ : E₂ → EReal}
    (hg₁_epi : Convex ℝ {q : E₁ × ℝ | g₁ q.1 ≤ (q.2 : EReal)})
    (hg₂_epi : Convex ℝ {q : E₂ × ℝ | g₂ q.1 ≤ (q.2 : EReal)})
    (hg₁_bot : ∀ v, g₁ v ≠ ⊥) (hg₂_bot : ∀ u, g₂ u ≠ ⊥)
    (hg₁_zero : g₁ 0 = 0) (hg₂_zero : g₂ 0 = 0)
    (hg_sum : ∀ v : E₁, (0 : EReal) ≤ g₁ v + g₂ (L v))
    {z₀ : E₁} (hz₀₁ : z₀ ∈ intrinsicInterior ℝ {v | g₁ v ≠ ⊤})
    (hz₀₂ : L z₀ ∈ intrinsicInterior ℝ {u | g₂ u ≠ ⊤}) :
    ∃ q : E₂, (∀ v : E₁, (⟪LinearMap.adjoint L q, v⟫_ℝ : EReal) ≤ g₁ v) ∧
      ∀ u : E₂, (⟪-q, u⟫_ℝ : EReal) ≤ g₂ u := by
  set D₁ : Set E₁ := {v | g₁ v ≠ ⊤}
  set D₂ : Set E₂ := {u | g₂ u ≠ ⊤}
  have h0_D₁ : (0 : E₁) ∈ D₁ := by simp [D₁, hg₁_zero]
  have h0_D₂ : (0 : E₂) ∈ D₂ := by simp [D₂, hg₂_zero]
  let W₁ : Submodule ℝ E₁ := Submodule.span ℝ D₁
  let W₂ : Submodule ℝ E₂ := Submodule.span ℝ D₂
  let W : Submodule ℝ E₂ := W₁.map L ⊔ W₂
  let h : W → EReal := fun w ↦ ⨅ v : W₁, (g₁ (v : E₁) + g₂ (L (v : E₁) - (w : E₂)))
  have hh_zero : h 0 = 0 := le_antisymm
    ((iInf_le _ (0 : W₁)).trans (by simp [hg₁_zero, hg₂_zero]))
    (le_iInf fun v ↦ by simpa using hg_sum (v : E₁))
  have h0_nhds : {w : W | h w ≠ ⊤} ∈ 𝓝 (0 : W) := by
    have hdir₁ : (affineSpan ℝ D₁).direction = W₁ := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0_D₁]; simp [vsub_eq_sub, W₁]
    have hdir₂ : (affineSpan ℝ D₂).direction = W₂ := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0_D₂]; simp [vsub_eq_sub, W₂]
    have hU₁ : {w₁ : W₁ | z₀ + (w₁ : E₁) ∈ D₁} ∈ 𝓝 (0 : W₁) := by
      have hnhds := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hz₀₁
      let e₁ : W₁ ≃L[ℝ] (affineSpan ℝ D₁).direction :=
        (LinearEquiv.ofEq W₁ _ hdir₁.symm).toContinuousLinearEquiv
      have he₁ : e₁ 0 = 0 := map_zero e₁
      rw [← he₁] at hnhds
      exact Filter.mem_of_superset (e₁.continuousAt.preimage_mem_nhds hnhds) fun _ hw ↦ hw
    have hU₂ : {w₂ : W₂ | L z₀ + (w₂ : E₂) ∈ D₂} ∈ 𝓝 (0 : W₂) := by
      have hnhds := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hz₀₂
      let e₂ : W₂ ≃L[ℝ] (affineSpan ℝ D₂).direction :=
        (LinearEquiv.ofEq W₂ _ hdir₂.symm).toContinuousLinearEquiv
      have he₂ : e₂ 0 = 0 := map_zero e₂
      rw [← he₂] at hnhds
      exact Filter.mem_of_superset (e₂.continuousAt.preimage_mem_nhds hnhds) fun _ hw ↦ hw
    let Ψ : W₁ × W₂ →ₗ[ℝ] W :=
      { toFun := fun pair ↦
          ⟨L (pair.1 : E₁) - (pair.2 : E₂),
            W.sub_mem (Submodule.mem_sup_left ⟨pair.1, pair.1.2, rfl⟩)
              (Submodule.mem_sup_right pair.2.2)⟩
        map_add' := fun p₁ p₂ ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c p₁ ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
    have hΨ_surj : Function.Surjective Ψ := fun w ↦ by
      obtain ⟨_, ⟨v₁, hv₁, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.mp w.2
      exact ⟨(⟨v₁, hv₁⟩, -⟨b, hb⟩), Subtype.ext (by simp [Ψ, hab])⟩
    have himg := (Ψ.isOpenMap_of_finiteDimensional hΨ_surj).image_mem_nhds (prod_mem_nhds hU₁ hU₂)
    have hΨ0 : Ψ (0, 0) = 0 := map_zero Ψ
    rw [hΨ0] at himg
    refine Filter.mem_of_superset himg ?_
    rintro _ ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩
    let v : W₁ := ⟨z₀, Submodule.subset_span (intrinsicInterior_subset hz₀₁)⟩ + w₁
    have hv₂ : g₂ (L (v : E₁) - (Ψ (w₁, w₂) : E₂)) ≠ ⊤ := by
      have heq : L (v : E₁) - (Ψ (w₁, w₂) : E₂) = L z₀ + (w₂ : E₂) := by
        simp [v, Ψ, map_add]; abel
      rw [heq]; exact hw₂
    exact ne_top_of_le_ne_top (EReal.add_ne_top hw₁ hv₂) (iInf_le _ v)
  have hh_comb : ∀ (w₁ w₂ : W) (v₁ v₂ : W₁) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      g₁ (v₁ : E₁) ≠ ⊤ → g₂ (L (v₁ : E₁) - (w₁ : E₂)) ≠ ⊤ →
      g₁ (v₂ : E₁) ≠ ⊤ → g₂ (L (v₂ : E₁) - (w₂ : E₂)) ≠ ⊤ →
      h (a • w₁ + b • w₂) ≤
        ((a * ((g₁ (v₁ : E₁)).toReal + (g₂ (L (v₁ : E₁) - (w₁ : E₂))).toReal) +
          b * ((g₁ (v₂ : E₁)).toReal + (g₂ (L (v₂ : E₁) - (w₂ : E₂))).toReal) : ℝ) : EReal) := by
    intro w₁ w₂ v₁ v₂ a b ha hb hab hv₁₁ hv₁₂ hv₂₁ hv₂₂
    have hc₁ := TauCeti.le_coe_of_convex_epigraph hg₁_epi hv₁₁ hv₂₁ ha hb hab
    have hc₂ := TauCeti.le_coe_of_convex_epigraph hg₂_epi hv₁₂ hv₂₂ ha hb hab
    have hsub_eq : L ((a • v₁ + b • v₂ : W₁) : E₁) - ((a • w₁ + b • w₂ : W) : E₂) =
        a • (L (v₁ : E₁) - (w₁ : E₂)) + b • (L (v₂ : E₁) - (w₂ : E₂)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul]; module
    refine (iInf_le _ (a • v₁ + b • v₂)).trans ?_
    rw [hsub_eq, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
    refine (add_le_add hc₁ hc₂).trans_eq ?_
    rw [← EReal.coe_add]; congr 1; ring
  have hh_bot : ∀ w : W, h w ≠ ⊥ := fun w hw_bot ↦ by
    have hcont : Continuous (fun t : ℝ ↦ -t • w) := by fun_prop
    obtain ⟨δ, hδ_mem, hδ_pos⟩ :=
      (((hcont.tendsto' 0 0 (by simp)).eventually h0_nhds).filter_mono nhdsWithin_le_nhds
        |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    obtain ⟨v₂, hv₂_lt⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr hδ_mem)
    have hv₂₁ : g₁ (v₂ : E₁) ≠ ⊤ :=
      fun ht ↦ hv₂_lt.ne_top (by rw [ht, EReal.top_add_of_ne_bot (hg₂_bot _)])
    have hv₂₂ : g₂ (L (v₂ : E₁) - ((-δ • w : W) : E₂)) ≠ ⊤ :=
      fun ht ↦ hv₂_lt.ne_top (by rw [ht, EReal.add_top_of_ne_bot (hg₁_bot _)])
    set C₂ : ℝ := (g₁ (v₂ : E₁)).toReal + (g₂ (L (v₂ : E₁) - ((-δ • w : W) : E₂))).toReal
    set a : ℝ := δ / (1 + δ); set b : ℝ := 1 / (1 + δ)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    obtain ⟨v₁, hv₁_lt⟩ := iInf_lt_iff.mp (hw_bot ▸ EReal.bot_lt_coe ((-b * C₂ - 1) / a))
    have hv₁₁ : g₁ (v₁ : E₁) ≠ ⊤ :=
      fun ht ↦ hv₁_lt.ne_top (by rw [ht, EReal.top_add_of_ne_bot (hg₂_bot _)])
    have hv₁₂ : g₂ (L (v₁ : E₁) - (w : E₂)) ≠ ⊤ :=
      fun ht ↦ hv₁_lt.ne_top (by rw [ht, EReal.add_top_of_ne_bot (hg₁_bot _)])
    have hv₁_real : (g₁ (v₁ : E₁)).toReal + (g₂ (L (v₁ : E₁) - (w : E₂))).toReal <
        (-b * C₂ - 1) / a := by
      rwa [← EReal.coe_toReal hv₁₁ (hg₁_bot _), ← EReal.coe_toReal hv₁₂ (hg₂_bot _),
        ← EReal.coe_add, EReal.coe_lt_coe_iff] at hv₁_lt
    have hw_zero : a • w + b • (-δ • w) = 0 := by
      rw [smul_smul, ← add_smul, show a + b * -δ = 0 by dsimp [a, b]; field_simp; ring, zero_smul]
    have h0_le := hh_comb w (-δ • w) v₁ v₂ a b ha_pos.le hb_pos.le hab hv₁₁ hv₁₂ hv₂₁ hv₂₂
    rw [hw_zero, hh_zero, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      EReal.coe_le_coe_iff] at h0_le
    have hmul : a * ((g₁ (v₁ : E₁)).toReal + (g₂ (L (v₁ : E₁) - (w : E₂))).toReal) <
        -b * C₂ - 1 := by
      rw [lt_div_iff₀ ha_pos] at hv₁_real; linarith
    linarith
  have hh_epi : Convex ℝ {q : W × ℝ | h q.1 ≤ (q.2 : EReal)} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hq₁ hq₂ ⊢
    refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
    induction s with
    | bot => exact absurd hs not_lt_bot
    | top => exact le_top
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at hs
      set ε : ℝ := s - (a * q₁.2 + b * q₂.2)
      have hε : 0 < ε := sub_pos.mpr hs
      obtain ⟨v₁, hv₁_lt⟩ :=
        iInf_lt_iff.mp (hq₁.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right q₁.2 hε)))
      obtain ⟨v₂, hv₂_lt⟩ :=
        iInf_lt_iff.mp (hq₂.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right q₂.2 hε)))
      have hv₁₁ : g₁ (v₁ : E₁) ≠ ⊤ :=
        fun ht ↦ hv₁_lt.ne_top (by rw [ht, EReal.top_add_of_ne_bot (hg₂_bot _)])
      have hv₁₂ : g₂ (L (v₁ : E₁) - (q₁.1 : E₂)) ≠ ⊤ :=
        fun ht ↦ hv₁_lt.ne_top (by rw [ht, EReal.add_top_of_ne_bot (hg₁_bot _)])
      have hv₂₁ : g₁ (v₂ : E₁) ≠ ⊤ :=
        fun ht ↦ hv₂_lt.ne_top (by rw [ht, EReal.top_add_of_ne_bot (hg₂_bot _)])
      have hv₂₂ : g₂ (L (v₂ : E₁) - (q₂.1 : E₂)) ≠ ⊤ :=
        fun ht ↦ hv₂_lt.ne_top (by rw [ht, EReal.add_top_of_ne_bot (hg₁_bot _)])
      have hr₁ : (g₁ (v₁ : E₁)).toReal + (g₂ (L (v₁ : E₁) - (q₁.1 : E₂))).toReal <
          q₁.2 + ε := by
        rwa [← EReal.coe_toReal hv₁₁ (hg₁_bot _), ← EReal.coe_toReal hv₁₂ (hg₂_bot _),
          ← EReal.coe_add, EReal.coe_lt_coe_iff] at hv₁_lt
      have hr₂ : (g₁ (v₂ : E₁)).toReal + (g₂ (L (v₂ : E₁) - (q₂.1 : E₂))).toReal <
          q₂.2 + ε := by
        rwa [← EReal.coe_toReal hv₂₁ (hg₁_bot _), ← EReal.coe_toReal hv₂₂ (hg₂_bot _),
          ← EReal.coe_add, EReal.coe_lt_coe_iff] at hv₂_lt
      refine (hh_comb q₁.1 q₂.1 v₁ v₂ a b ha hb hab hv₁₁ hv₁₂ hv₂₁ hv₂₂).trans ?_
      rw [EReal.coe_le_coe_iff]; nlinarith
  obtain ⟨qW, hqW⟩ := TauCeti.nonempty_subdifferential_of_mem_interior hh_epi hh_bot
    (mem_interior_iff_mem_nhds.mpr h0_nhds)
  refine ⟨(qW : E₂), fun v ↦ ?_, fun u ↦ ?_⟩
  · by_cases hv : v ∈ D₁
    · have hLv : L v ∈ W := Submodule.mem_sup_left ⟨v, Submodule.subset_span hv, rfl⟩
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ W) hqW ⟨L v, hLv⟩
      have hle : h ⟨L v, hLv⟩ ≤ g₁ v :=
        (iInf_le _ ⟨v, Submodule.subset_span hv⟩).trans (by simp [hg₂_zero])
      rw [hh_zero, zero_add, innerₗ_apply_apply, sub_zero, Submodule.coe_inner,
        ← LinearMap.adjoint_inner_right, real_inner_comm] at hsub
      exact hsub.trans hle
    · rw [not_ne_iff.mp hv]; exact le_top
  · by_cases hu : u ∈ D₂
    · have huW : -u ∈ W := W.neg_mem (Submodule.mem_sup_right (Submodule.subset_span hu))
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ W) hqW ⟨-u, huW⟩
      have hle : h ⟨-u, huW⟩ ≤ g₂ u := (iInf_le _ (0 : W₁)).trans (by simp [hg₁_zero])
      rw [hh_zero, zero_add, innerₗ_apply_apply, sub_zero, Submodule.coe_inner,
        inner_neg_left, real_inner_comm, ← inner_neg_left] at hsub
      exact hsub.trans hle
    · rw [not_ne_iff.mp hu]; exact le_top

private theorem subdifferential_add_comp_of_ri_aux {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {f₁ : E₁ → EReal} {f₂ : E₂ → EReal} (L : E₁ →ₗ[ℝ] E₂)
    (hf₁_epi : Convex ℝ {p : E₁ × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    (hf₂_epi : Convex ℝ {p : E₂ × ℝ | f₂ p.1 ≤ (p.2 : EReal)})
    (hf₁_bot : ∀ z, f₁ z ≠ ⊥) (hf₂_bot : ∀ w, f₂ w ≠ ⊥)
    (hri : (L '' intrinsicInterior ℝ {z | f₁ z ≠ ⊤} ∩
      intrinsicInterior ℝ {w | f₂ w ≠ ⊤}).Nonempty)
    {x : E₁} (hx₁ : f₁ x ≠ ⊤) (hx₂ : f₂ (L x) ≠ ⊤) :
    TauCeti.subdifferential (innerₗ E₁) (fun z ↦ f₁ z + f₂ (L z)) x =
      TauCeti.subdifferential (innerₗ E₁) f₁ x +
        LinearMap.adjoint L '' TauCeti.subdifferential (innerₗ E₂) f₂ (L x) := by
  have hadj : ∀ (u : E₁) (v : E₂), innerₗ E₁ u (LinearMap.adjoint L v) = innerₗ E₂ (L u) v :=
    fun u v ↦ by simp [innerₗ_apply_apply, LinearMap.adjoint_inner_right]
  have add_coe_eq_top : ∀ (a : EReal) (r : ℝ), a + (r : EReal) = ⊤ ↔ a = ⊤ :=
    fun a _ ↦ by cases a <;> simp
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨_, ⟨u₀, hu₀₁, rfl⟩, hu₀₂⟩ := hri
    set c₁ : ℝ := (f₁ x).toReal
    set c₂ : ℝ := (f₂ (L x)).toReal
    have hc₁ : (c₁ : EReal) = f₁ x := EReal.coe_toReal hx₁ (hf₁_bot x)
    have hc₂ : (c₂ : EReal) = f₂ (L x) := EReal.coe_toReal hx₂ (hf₂_bot (L x))
    let g₁ : E₁ → EReal := fun v ↦ f₁ (x + v) + ((-c₁ - ⟪p, v⟫_ℝ : ℝ) : EReal)
    let g₂ : E₂ → EReal := fun u ↦ f₂ (L x + u) + ((-c₂ : ℝ) : EReal)
    have hg₁_bot : ∀ v, g₁ v ≠ ⊥ := fun v ↦
      EReal.add_ne_bot_iff.mpr ⟨hf₁_bot _, EReal.coe_ne_bot _⟩
    have hg₂_bot : ∀ u, g₂ u ≠ ⊥ := fun u ↦
      EReal.add_ne_bot_iff.mpr ⟨hf₂_bot _, EReal.coe_ne_bot _⟩
    have hg₁_zero : g₁ 0 = 0 := by
      dsimp only [g₁]; rw [add_zero, inner_zero_right, sub_zero, ← hc₁, ← EReal.coe_add,
        add_neg_cancel, EReal.coe_zero]
    have hg₂_zero : g₂ 0 = 0 := by
      dsimp only [g₂]; rw [add_zero, ← hc₂, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    have hD₁_eq : {v | g₁ v ≠ ⊤} = (AffineEquiv.constVAdd ℝ E₁ (-x)) '' {z | f₁ z ≠ ⊤} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image, g₁, ne_eq, add_coe_eq_top,
        AffineEquiv.constVAdd_apply, vadd_eq_add, neg_add_eq_sub]
      exact ⟨fun hv ↦ ⟨x + v, hv, add_sub_cancel_left x v⟩,
        fun ⟨z, hz, hzv⟩ ↦ by rwa [← hzv, add_sub_cancel]⟩
    have hD₂_eq : {u | g₂ u ≠ ⊤} = (AffineEquiv.constVAdd ℝ E₂ (-L x)) '' {w | f₂ w ≠ ⊤} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image, g₂, ne_eq, add_coe_eq_top,
        AffineEquiv.constVAdd_apply, vadd_eq_add, neg_add_eq_sub]
      exact ⟨fun hu ↦ ⟨L x + u, hu, add_sub_cancel_left (L x) u⟩,
        fun ⟨w, hw, hwu⟩ ↦ by rwa [← hwu, add_sub_cancel]⟩
    have hz₀₁ : u₀ - x ∈ intrinsicInterior ℝ {v | g₁ v ≠ ⊤} := by
      rw [hD₁_eq, AffineEquiv.intrinsicInterior_image]
      exact ⟨u₀, hu₀₁, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
    have hz₀₂ : L (u₀ - x) ∈ intrinsicInterior ℝ {u | g₂ u ≠ ⊤} := by
      rw [hD₂_eq, AffineEquiv.intrinsicInterior_image]
      exact ⟨L u₀, hu₀₂, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
    have hg₁_epi : Convex ℝ {q : E₁ × ℝ | g₁ q.1 ≤ (q.2 : EReal)} := by
      have hshift : Convex ℝ {q : E₁ × ℝ | f₁ (x + q.1) ≤ (q.2 : EReal)} := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hq₁ hq₂ ⊢
        have hx_c : x + (a • q₁.1 + b • q₂.1) = a • (x + q₁.1) + b • (x + q₂.1) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [hx_c]
        exact hf₁_epi (x := (x + q₁.1, q₁.2)) (y := (x + q₂.1, q₂.2)) hq₁ hq₂ ha hb hab
      have heq : {q : E₁ × ℝ | g₁ q.1 ≤ (q.2 : EReal)} =
          {q : E₁ × ℝ | f₁ (x + q.1) +
            ((innerₗ E₁ q.1 (-p) + (-c₁) : ℝ) : EReal) ≤ (q.2 : EReal)} := by
        ext q; simp [g₁, innerₗ_apply_apply, real_inner_comm, sub_eq_neg_add, add_comm]
      rw [heq]
      exact (TauCeti.convex_epigraph_add_affine_iff (f := fun z ↦ f₁ (x + z))
        (innerₗ E₁) (-p) (-c₁)).mpr hshift
    have hg₂_epi : Convex ℝ {q : E₂ × ℝ | g₂ q.1 ≤ (q.2 : EReal)} := by
      have hshift : Convex ℝ {q : E₂ × ℝ | f₂ (L x + q.1) ≤ (q.2 : EReal)} := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hq₁ hq₂ ⊢
        have hx_c : L x + (a • q₁.1 + b • q₂.1) = a • (L x + q₁.1) + b • (L x + q₂.1) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [hx_c]
        exact hf₂_epi (x := (L x + q₁.1, q₁.2)) (y := (L x + q₂.1, q₂.2)) hq₁ hq₂ ha hb hab
      have heq : {q : E₂ × ℝ | g₂ q.1 ≤ (q.2 : EReal)} =
          {q : E₂ × ℝ | f₂ (L x + q.1) +
            ((innerₗ E₂ q.1 0 + (-c₂) : ℝ) : EReal) ≤ (q.2 : EReal)} := by
        ext q; simp [g₂, innerₗ_apply_apply]
      rw [heq]
      exact (TauCeti.convex_epigraph_add_affine_iff (f := fun z ↦ f₂ (L x + z))
        (innerₗ E₂) 0 (-c₂)).mpr hshift
    have hg_sum : ∀ v : E₁, (0 : EReal) ≤ g₁ v + g₂ (L v) := fun v ↦ by
      rcases eq_or_ne (g₁ v) ⊤ with ht₁ | ht₁
      · rw [ht₁, EReal.top_add_of_ne_bot (hg₂_bot _)]; exact le_top
      rcases eq_or_ne (g₂ (L v)) ⊤ with ht₂ | ht₂
      · rw [ht₂, EReal.add_top_of_ne_bot (hg₁_bot _)]; exact le_top
      have hv₁ : f₁ (x + v) ≠ ⊤ := fun h ↦ ht₁ ((add_coe_eq_top _ _).mpr h)
      have hv₂ : f₂ (L x + L v) ≠ ⊤ := fun h ↦ ht₂ ((add_coe_eq_top _ _).mpr h)
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ E₁) hp (x + v)
      simp only [innerₗ_apply_apply, add_sub_cancel_left, map_add] at hsub
      rw [← hc₁, ← hc₂, ← EReal.coe_toReal hv₁ (hf₁_bot _),
        ← EReal.coe_toReal hv₂ (hf₂_bot _), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hsub
      dsimp only [g₁, g₂]
      rw [← EReal.coe_toReal hv₁ (hf₁_bot _), ← EReal.coe_toReal hv₂ (hf₂_bot _),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff, real_inner_comm]
      linarith
    obtain ⟨q, hq_g₁, hq_g₂⟩ := exists_separating_vector_of_ri_zero L hg₁_epi hg₂_epi
      hg₁_bot hg₂_bot hg₁_zero hg₂_zero hg_sum hz₀₁ hz₀₂
    refine ⟨p + LinearMap.adjoint L q, ?_, LinearMap.adjoint L (-q), ⟨-q, ?_, rfl⟩, ?_⟩
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hf₁_bot x, hx₁, fun y ↦ ?_⟩
      rcases eq_or_ne (f₁ y) ⊤ with hy | hy
      · rw [hy]; exact le_top
      · have hle := hq_g₁ (y - x)
        dsimp only [g₁] at hle
        rw [add_sub_cancel x y, ← EReal.coe_toReal hy (hf₁_bot y), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hle
        rw [← hc₁, ← EReal.coe_toReal hy (hf₁_bot y), innerₗ_apply_apply, ← EReal.coe_add,
          EReal.coe_le_coe_iff, inner_add_right, real_inner_comm p (y - x),
          real_inner_comm (LinearMap.adjoint L q) (y - x)]
        linarith
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hf₂_bot _, hx₂, fun y ↦ ?_⟩
      rcases eq_or_ne (f₂ y) ⊤ with hy | hy
      · rw [hy]; exact le_top
      · have hle := hq_g₂ (y - L x)
        dsimp only [g₂] at hle
        rw [add_sub_cancel (L x) y, ← EReal.coe_toReal hy (hf₂_bot y), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hle
        rw [← hc₂, ← EReal.coe_toReal hy (hf₂_bot y), innerₗ_apply_apply, ← EReal.coe_add,
          EReal.coe_le_coe_iff, real_inner_comm (-q) (y - L x)]
        linarith
    · dsimp only; rw [map_neg, add_neg_cancel_right]
  · refine Set.Subset.trans ?_
      (TauCeti.subdifferential_add_subset (innerₗ E₁) f₁ (fun z ↦ f₂ (L z)) x)
    exact Set.add_subset_add_left
      (TauCeti.image_subdifferential_comp_subset _ _ L (LinearMap.adjoint L) hadj f₂ x)

/-- Sum closure of `Γ₀(ℝⁿ)` under nonempty intersection of relative interiors of effective
domains. -/
theorem inGamma0_add_of_ri_inter_nonempty {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hf₁ : VariationalAnalysis.InGamma0 f₁) (hf₂ : VariationalAnalysis.InGamma0 f₂)
    (hri : (intrinsicInterior ℝ (effDom f₁) ∩ intrinsicInterior ℝ (effDom f₂)).Nonempty) :
    VariationalAnalysis.InGamma0 (f₁ + f₂) := by
  obtain ⟨u₀, hu₀₁, hu₀₂⟩ := hri
  exact hf₁.add_of_exists_ne_top hf₂
    ⟨u₀, mem_effDom_iff_ne_top.mp (intrinsicInterior_subset hu₀₁),
      mem_effDom_iff_ne_top.mp (intrinsicInterior_subset hu₀₂)⟩

/-- Relative-interior Moreau–Rockafellar subdifferential sum rule in `EuclideanSpace ℝ (Fin n)`:
if `f₁, f₂ ∈ Γ₀(ℝⁿ)` satisfy `(ri(effDom f₁) ∩ ri(effDom f₂)).Nonempty`, then
`∂(f₁ + f₂)(x) = ∂f₁(x) + ∂f₂(x)` for every `x ∈ effDom f₁ ∩ effDom f₂`. -/
theorem subdifferential_add_eq_of_ri_inter_nonempty {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hf₁ : VariationalAnalysis.InGamma0 f₁) (hf₂ : VariationalAnalysis.InGamma0 f₂)
    (hri : (intrinsicInterior ℝ (effDom f₁) ∩ intrinsicInterior ℝ (effDom f₂)).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effDom f₁ ∩ effDom f₂) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (f₁ + f₂) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f₁ x +
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f₂ x := by
  rw [effDom_eq_setOf_ne_top, effDom_eq_setOf_ne_top] at hri hx
  change TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ f₁ z + f₂ z) x = _
  simpa using subdifferential_add_comp_of_ri_aux LinearMap.id hf₁.convex_epigraph
    hf₂.convex_epigraph hf₁.ne_bot hf₂.ne_bot (by simpa using hri) hx.1 hx.2

/-- Precomposition closure of `Γ₀` under a matrix `A : Matrix (Fin m) (Fin n) ℝ` whose range meets
`intrinsicInterior ℝ (effDom g)`. -/
theorem inGamma0_comp_matrix_of_range_inter_ri_nonempty {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hri : (Set.range A.toEuclideanLin ∩ intrinsicInterior ℝ (effDom g)).Nonempty) :
    VariationalAnalysis.InGamma0 (fun x ↦ g (A.toEuclideanLin x)) := by
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hri
  rw [VariationalAnalysis.inGamma0_iff]
  refine ⟨⟨fun _ ↦ hg.ne_bot _, x₀, mem_effDom_iff_ne_top.mp (intrinsicInterior_subset hx₀)⟩,
    hg.lowerSemicontinuous.comp A.toEuclideanLin.continuous_of_finiteDimensional, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
    map_smul] at hp₁ hp₂ ⊢
  exact hg.convex_epigraph (x := (A.toEuclideanLin p₁.1, p₁.2))
    (y := (A.toEuclideanLin p₂.1, p₂.2)) hp₁ hp₂ ha hb hab

/-- Relative-interior Rockafellar chain rule for matrix composition: if `g ∈ Γ₀(ℝᵐ)` and
`(Set.range A.toEuclideanLin ∩ ri(effDom g)).Nonempty`, then
`∂(g ∘ A)(x) = Aᵀ '' ∂g(A x)` whenever `A x ∈ effDom g`. -/
theorem subdifferential_comp_matrix_eq_of_range_inter_ri_nonempty {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hri : (Set.range A.toEuclideanLin ∩ intrinsicInterior ℝ (effDom g)).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x ∈ effDom g) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ g (A.toEuclideanLin z)) x =
      Aᵀ.toEuclideanLin ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) g (A.toEuclideanLin x) := by
  let z0 : EuclideanSpace ℝ (Fin n) → EReal := fun _ ↦ 0
  have hz0_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | z0 p.1 ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, z0, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    nlinarith
  have hz0_sub : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) z0 x = {0} := by
    ext q
    rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
    dsimp only [z0]
    refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun h ↦ ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ ?_⟩⟩
    · have hq := h (x + q)
      rw [zero_add, innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq (sq_nonneg _)))
    · simp [h]
  have hri' : (A.toEuclideanLin '' intrinsicInterior ℝ {z | z0 z ≠ ⊤} ∩
      intrinsicInterior ℝ {w | g w ≠ ⊤}).Nonempty := by
    simpa [z0, TauCeti.intrinsicInterior_univ, effDom_eq_setOf_ne_top] using hri
  have heq := subdifferential_add_comp_of_ri_aux A.toEuclideanLin hz0_epi hg.convex_epigraph
    (fun _ ↦ EReal.zero_ne_bot) hg.ne_bot hri' EReal.zero_ne_top (mem_effDom_iff_ne_top.mp hx)
  have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa [z0, hz0_sub, hadj] using heq

/-- Composite Moreau–Rockafellar subdifferential rule in `EuclideanSpace ℝ (Fin n)`:
if `f ∈ Γ₀(ℝⁿ)`, `g ∈ Γ₀(ℝᵐ)`, `(ri(effDom f) ∩ ri(effDom (g ∘ A))).Nonempty`, and
`(Set.range A.toEuclideanLin ∩ ri(effDom g)).Nonempty`, then
`∂(f + g ∘ A)(x) = ∂f(x) + Aᵀ '' ∂g(A x)` for every `x ∈ effDom f ∩ effDom (g ∘ A)`. -/
theorem subdifferential_add_comp_matrix_eq_of_ri_inter_nonempty {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {g : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hri_sum :
      (intrinsicInterior ℝ (effDom f) ∩
        intrinsicInterior ℝ (effDom (fun z ↦ g (A.toEuclideanLin z)))).Nonempty)
    (hri_comp : (Set.range A.toEuclideanLin ∩ intrinsicInterior ℝ (effDom g)).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ effDom f ∩ effDom (fun z ↦ g (A.toEuclideanLin z))) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ f z + g (A.toEuclideanLin z)) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x +
        Aᵀ.toEuclideanLin ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) g (A.toEuclideanLin x) := by
  have hgA := inGamma0_comp_matrix_of_range_inter_ri_nonempty hg hri_comp
  change TauCeti.subdifferential (innerₗ _) (f + fun z ↦ g (A.toEuclideanLin z)) x = _
  rw [subdifferential_add_eq_of_ri_inter_nonempty hf hgA hri_sum hx,
    subdifferential_comp_matrix_eq_of_range_inter_ri_nonempty hg hri_comp hx.2]

end SubdifferentialCalculus

/-! ### Monotone mappings, characteristic indicators, projections, and normal/tangent cones -/

section MonotoneProjectionsAndCones

/-- Monotonicity of a set-valued mapping `F : ℝⁿ → Set ℝⁿ` expressed as
`0 ≤ ⟪p₁ - p₂, x₁ - x₂⟫_ℝ` for all `(x₁, p₁)` and `(x₂, p₂)` in `MonotoneOperator.graph F`. -/
theorem isSetMonotone_iff_inner_nonneg {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} :
    MonotoneOperator.IsSetMonotone F ↔
      ∀ x₁ x₂ p₁ p₂ : EuclideanSpace ℝ (Fin n),
        p₁ ∈ F x₁ → p₂ ∈ F x₂ → 0 ≤ ⟪p₁ - p₂, x₁ - x₂⟫_ℝ := by
  rw [MonotoneOperator.isSetMonotone_iff]
  refine ⟨fun h x₁ x₂ p₁ p₂ hp₁ hp₂ ↦ by rw [real_inner_comm]; exact h hp₁ hp₂,
    fun h x₁ x₂ p₁ p₂ hp₁ hp₂ ↦ by rw [real_inner_comm]; exact h x₁ x₂ p₁ p₂ hp₁ hp₂⟩

/-- Graph-maximality characterization of `MonotoneOperator.IsMaximalMonotone F`: `F` is monotone
and no monotone set-valued mapping `G` strictly contains `MonotoneOperator.graph F`. -/
theorem isMaximalMonotone_iff_no_strict_monotone_extension {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} :
    MonotoneOperator.IsMaximalMonotone F ↔
      MonotoneOperator.IsSetMonotone F ∧
        ∀ G : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
          MonotoneOperator.IsSetMonotone G →
          ¬ (MonotoneOperator.graph F ⊂ MonotoneOperator.graph G) := by
  classical
  rw [MonotoneOperator.isMaximalMonotone_iff]
  refine ⟨fun ⟨hmono, hmax⟩ ↦ ⟨hmono, fun G hG ⟨hsub, hnot⟩ ↦ hnot fun ⟨x, u⟩ hxu ↦ ?_⟩,
    fun ⟨hmono, hno⟩ ↦ ⟨hmono, fun x u h ↦ ?_⟩⟩
  · rw [MonotoneOperator.mem_graph_iff] at hxu ⊢
    refine hmax x u fun {y v} hv ↦ ?_
    have hyG : (y, v) ∈ MonotoneOperator.graph G := hsub (MonotoneOperator.mem_graph_iff.mpr hv)
    exact hG hxu (MonotoneOperator.mem_graph_iff.mp hyG)
  · by_contra hxu
    let G : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun z ↦ if z = x then insert u (F x) else F z
    have hG_mono : MonotoneOperator.IsSetMonotone G := by
      intro z₁ z₂ w₁ w₂ hw₁ hw₂
      by_cases hz₁ : z₁ = x <;> by_cases hz₂ : z₂ = x
      · subst hz₁; subst hz₂; simp
      · subst hz₁
        simp only [G, ↓reduceIte, Set.mem_insert_iff] at hw₁
        simp only [G, hz₂, ↓reduceIte] at hw₂
        rcases hw₁ with rfl | hw₁
        · exact h hw₂
        · exact hmono hw₁ hw₂
      · subst hz₂
        simp only [G, hz₁, ↓reduceIte] at hw₁
        simp only [G, ↓reduceIte, Set.mem_insert_iff] at hw₂
        rcases hw₂ with rfl | hw₂
        · rw [← neg_sub z₂ z₁, ← neg_sub w₂ w₁, inner_neg_left, inner_neg_right, neg_neg]
          exact h hw₁
        · exact hmono hw₁ hw₂
      · simp only [G, hz₁, hz₂, ↓reduceIte] at hw₁ hw₂
        exact hmono hw₁ hw₂
    have hsub : MonotoneOperator.graph F ⊆ MonotoneOperator.graph G := by
      rintro ⟨z, w⟩ hzw
      rw [MonotoneOperator.mem_graph_iff] at hzw ⊢
      dsimp only [G]; split_ifs with hz
      · subst hz; exact Set.mem_insert_of_mem u hzw
      · exact hzw
    have hstrict : MonotoneOperator.graph F ⊂ MonotoneOperator.graph G := by
      refine ⟨hsub, fun hsup ↦ hxu ?_⟩
      have hmem : (x, u) ∈ MonotoneOperator.graph G := by
        rw [MonotoneOperator.mem_graph_iff]; simp [G]
      exact MonotoneOperator.mem_graph_iff.mp (hsup hmem)
    exact hno G hG_mono hstrict

/-- Rockafellar's maximal monotonicity theorem on `EuclideanSpace ℝ (Fin n)`: if `f ∈ Γ₀(ℝⁿ)`,
then `TauCeti.subdifferential (innerₗ _) f` is maximal monotone. -/
theorem isMaximalMonotone_subdifferential_of_inGamma0 {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : VariationalAnalysis.InGamma0 f) :
    MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous

/-- Identification of `Optimization.erealIndicator` and `VariationalAnalysis.charIndicator`. -/
theorem erealIndicator_eq_charIndicator {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    Optimization.erealIndicator C = VariationalAnalysis.charIndicator C := by
  ext x
  rw [VariationalAnalysis.charIndicator_def]
  by_cases hx : x ∈ C <;> simp [hx]

/-- Complete characterization of when `Optimization.erealIndicator C` belongs to `Γ₀(ℝⁿ)`:
`C` is nonempty, closed, and convex. -/
theorem inGamma0_erealIndicator_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    VariationalAnalysis.InGamma0 (Optimization.erealIndicator C) ↔
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  rw [erealIndicator_eq_charIndicator, VariationalAnalysis.inGamma0_charIndicator_iff]

/-- For any nonempty set `C ⊆ ℝⁿ`, its characteristic indicator belongs to `Γ₀(ℝⁿ)` if and only if
`C` is closed and convex. -/
theorem inGamma0_erealIndicator_iff_of_nonempty {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nonempty) :
    VariationalAnalysis.InGamma0 (Optimization.erealIndicator C) ↔ IsClosed C ∧ Convex ℝ C := by
  rw [inGamma0_erealIndicator_iff, and_iff_right hC]

/-- The characteristic indicator of the empty set is identically `⊤` and hence not in `Γ₀(ℝⁿ)`. -/
theorem not_inGamma0_erealIndicator_empty (n : ℕ) :
    ¬ VariationalAnalysis.InGamma0
      (Optimization.erealIndicator (∅ : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [inGamma0_erealIndicator_iff]; simp

/-- Existence and uniqueness of the squared-distance minimizer (`argmin_{y ∈ C} ‖x - y‖²`) onto a
nonempty closed convex subset `C` of `EuclideanSpace ℝ (Fin n)`. -/
theorem existsUnique_argmin_norm_sq {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) :
    ∃! p : EuclideanSpace ℝ (Fin n), p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  set p := Optimization.metricProj C x
  have hpC : p ∈ C := Optimization.metricProj_mem hC hcl hconv x
  have hstrong : ∀ y ∈ C, ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := fun y hy ↦ by
    have hvi := Optimization.inner_sub_metricProj_le_zero hC hcl hconv x hy
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real (x - p) (y - p)]
    linarith
  refine ⟨p, ⟨hpC, fun y hy ↦ by linarith [hstrong y hy, sq_nonneg ‖y - p‖]⟩, fun q ⟨hqC, hq⟩ ↦ ?_⟩
  have hqp : ‖q - p‖ ^ 2 ≤ 0 := by linarith [hstrong q hqC, hq p hpC]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hqp (sq_nonneg _))))

/-- Squared-distance optimality characterization of `Optimization.metricProj C x` for nonempty
closed convex `C`. -/
theorem eq_metricProj_iff_argmin_norm_sq {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = Optimization.metricProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨q, hq, huniq⟩ := existsUnique_argmin_norm_sq hC hcl hconv x
  have hp_min : Optimization.metricProj C x ∈ C ∧
      ∀ y ∈ C, ‖x - Optimization.metricProj C x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    refine ⟨Optimization.metricProj_mem hC hcl hconv x, fun y hy ↦ ?_⟩
    have hvi := Optimization.inner_sub_metricProj_le_zero hC hcl hconv x hy
    set proj := Optimization.metricProj C x
    rw [show x - y = (x - proj) - (y - proj) by abel, norm_sub_sq_real (x - proj) (y - proj)]
    nlinarith [sq_nonneg ‖y - proj‖]
  have hq_eq : q = Optimization.metricProj C x := (huniq _ hp_min).symm
  subst hq_eq
  exact ⟨fun hp ↦ hp ▸ hq, fun hp ↦ huniq p hp⟩

/-- Variational inequality characterizing the Euclidean projection onto a nonempty closed convex
subset `C`: `⟪x - proj_C(x), y - proj_C(x)⟫_ℝ ≤ 0` for all `y ∈ C`. -/
theorem inner_sub_metricProj_le_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    ⟪x - Optimization.metricProj C x, y - Optimization.metricProj C x⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero hC hcl hconv x hy

/-- Normal-cone membership characterization at a point `x ∈ C`. -/
theorem mem_normalCone_iff_of_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x s : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    s ∈ Optimization.normalCone C x ↔ ∀ y ∈ C, ⟪s, y - x⟫_ℝ ≤ 0 := by
  simp [Optimization.mem_normalCone_iff, hx]

/-- The subdifferential of `Optimization.erealIndicator C` at `x` equals
`Optimization.normalCone C x`. -/
theorem subdifferential_erealIndicator_eq_normalCone {n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (Optimization.erealIndicator C) x = Optimization.normalCone C x :=
  Optimization.erealSubdifferential_erealIndicator_eq_normalCone C x

/-- For a convex set `C ⊆ ℝⁿ` and `x ∈ C`, the Bouligand tangent cone `T_C(x)` equals the polar
of the normal cone `N_C(x)`. -/
theorem bouligandTangentCone_eq_polarCone_normalCone {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ C) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    Optimization.bouligandTangentCone C x =
      Optimization.polarCone (Optimization.normalCone C x) := by
  rw [← Optimization.polarCone_bouligandTangentCone_eq_normalCone hconv hx,
    Optimization.polarCone_polarCone
      ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
      (Optimization.isClosed_bouligandTangentCone C x)
      (Optimization.convex_bouligandTangentCone hconv hx)
      (fun c hc u hu ↦ Optimization.smul_mem_bouligandTangentCone hconv hx hc hu)]

/-- Polar-cone membership characterization of the tangent cone `T_C(x)` at `x ∈ C` for convex `C`:
`d ∈ T_C(x)` if and only if `⟪s, d⟫_ℝ ≤ 0` for all `s ∈ N_C(x)`. -/
theorem mem_bouligandTangentCone_iff_forall_normalCone {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ C)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    d ∈ Optimization.bouligandTangentCone C x ↔
      ∀ s ∈ Optimization.normalCone C x, ⟪s, d⟫_ℝ ≤ 0 := by
  rw [bouligandTangentCone_eq_polarCone_normalCone hconv hx, Optimization.mem_polarCone_iff]
  exact forall₂_congr fun s _ ↦ by rw [real_inner_comm]

end MonotoneProjectionsAndCones

end Papers.arxiv_2610_30300
