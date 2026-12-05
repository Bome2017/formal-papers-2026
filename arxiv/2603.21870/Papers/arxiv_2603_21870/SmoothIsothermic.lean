module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.LorentzBoost
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Smooth Isothermic Surfaces, Associated Connections, and Darboux Pairs

Formalization of the local conformal differential-geometric framework of Section 2.1.1 of Cho,
Pember, and Rossman (`arXiv:2603.21870`):

1. **Ambient model**: `PseudoEuclideanSpace p q := Fin (p + 1 + (q + 1)) → ℝ`, non-degenerate
   symmetric metric `pseudoMetric p q`, light cone `LightCone B`, space form `SpaceForm B qVec`,
   conformal `(p,q)`-sphere `ConformalSphere B`, and unique recovery `spaceFormLift B qVec L`.
2. **Smooth isothermic surfaces**: `InWedgePerp B L` (`f ∧ f⊥`), `InWedgeTwoLines L₁ L₂` (`f ∧ f̂`),
   `SmoothIsothermicSurface B I M`, associated flat connections `assocConn η t = d + t • η`,
   and left gauge action `gaugeAct`.
3. **Darboux pairs**: `IsDarbouxPair` (Definition 2.1), `IsIsotropicDarbouxPair` (Definition 2.2),
   `IsIsotropicDarbouxPair.gauge_implies_eta_sub_and_legendre`, and
   `isotropicDarboux_sign_obstruction`. (See `Permutability` for Theorem 2.3.)
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization PseudoEuclidean TauCeti
open scoped ContDiff Manifold

section PseudoEuclideanModel

/-- The `(p + q + 2)`-dimensional real coordinate space `ℝ^{p+1,q+1}` carrying a symmetric
bilinear form of signature `(p + 1, q + 1)`. -/
abbrev PseudoEuclideanSpace (p q : ℕ) : Type := Fin (p + 1 + (q + 1)) → ℝ

/-- Sign `+1` on the first `p + 1` coordinates and `-1` on the remaining `q + 1` coordinates. -/
def signatureSign (p q : ℕ) (i : Fin (p + 1 + (q + 1))) : ℝ :=
  PseudoEuclidean.pseudoEuclideanSign (p + 1 + (q + 1)) (q + 1) i

@[simp] theorem signatureSign_apply (p q : ℕ) (i : Fin (p + 1 + (q + 1))) :
    signatureSign p q i = if i.1 < p + 1 then 1 else -1 := by
  simp [signatureSign, pseudoEuclideanSign_apply]

theorem signatureSign_sq (p q : ℕ) (i : Fin (p + 1 + (q + 1))) :
    signatureSign p q i * signatureSign p q i = 1 :=
  (isCausalSignVec_pseudoEuclideanSign (p + 1 + (q + 1)) (q + 1)).mul_self i

/-- The standard pseudo-Euclidean symmetric bilinear form `(·, ·)` of signature `(p + 1, q + 1)`
on `PseudoEuclideanSpace p q`. -/
def pseudoMetric (p q : ℕ) : LinearMap.BilinForm ℝ (PseudoEuclideanSpace p q) :=
  PseudoEuclidean.signedBilinForm (signatureSign p q)

theorem pseudoMetric_apply (p q : ℕ) (x y : PseudoEuclideanSpace p q) :
    pseudoMetric p q x y = ∑ i : Fin (p + 1 + (q + 1)), signatureSign p q i * x i * y i :=
  signedBilinForm_apply (signatureSign p q) x y

/-- Symmetry of `pseudoMetric p q`. -/
theorem pseudoMetric_isSymm (p q : ℕ) : (pseudoMetric p q).IsSymm :=
  PseudoEuclidean.isSymm_signedBilinForm (signatureSign p q)

/-- Non-degeneracy of `pseudoMetric p q`. -/
theorem pseudoMetric_nondegenerate (p q : ℕ) (x : PseudoEuclideanSpace p q)
    (hx : ∀ y : PseudoEuclideanSpace p q, pseudoMetric p q x y = 0) : x = 0 :=
  PseudoEuclidean.eq_zero_of_forall_signedInner
    (isCausalSignVec_pseudoEuclideanSign (p + 1 + (q + 1)) (q + 1)) hx

end PseudoEuclideanModel

section AmbientSpaceForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Helper unfolding `B.IsNullLine L` on a vector `v ∈ L.submodule`. -/
theorem isNullLine_apply {B : LinearMap.BilinForm ℝ V} {L : Projectivization ℝ V}
    (hL : B.IsNullLine L) {v : V} (hv : v ∈ L.submodule) : B v v = 0 := by
  by_cases hv0 : v = 0; · subst hv0; simp
  · exact (B.isNullLine_iff_of_mem hv hv0).mp hL

/-- Helper showing `L.rep ∈ L.submodule`. -/
theorem rep_mem_line (L : Projectivization ℝ V) : L.rep ∈ L.submodule := by
  conv_lhs => rw [← L.mk_rep]
  rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self L.rep

/-- Any nonzero vector in `L.submodule` spans `L.submodule`. -/
theorem line_submodule_eq_span {L : Projectivization ℝ V} {v : V}
    (hv : v ∈ L.submodule) (hv0 : v ≠ 0) : L.submodule = ℝ ∙ v := by
  have hmk : Projectivization.mk ℝ v hv0 = L := by
    rw [← L.mk_rep, Projectivization.mk_eq_mk_iff']
    have hsp : L.submodule = ℝ ∙ L.rep := by
      conv_lhs => rw [← L.mk_rep]; exact Projectivization.submodule_mk L.rep L.rep_ne_zero
    exact Submodule.mem_span_singleton.mp (hsp ▸ hv)
  rw [← hmk, Projectivization.submodule_mk]

/-- The light cone `ℒ = {X ∈ V | B(X, X) = 0}` in `(V, B)`. -/
def LightCone (B : LinearMap.BilinForm ℝ V) : Set V := {X : V | B X X = 0}

/-- Membership characterization for `LightCone`. -/
@[simp] theorem mem_lightCone_iff {B : LinearMap.BilinForm ℝ V} {X : V} :
    X ∈ LightCone B ↔ B X X = 0 := Iff.rfl

/-- The constant-sectional-curvature space form `M = {X ∈ ℒ | B(X, qVec) = -1}` determined by a
nonzero space-form vector `qVec : V`. -/
def SpaceForm (B : LinearMap.BilinForm ℝ V) (qVec : V) : Set V :=
  {X : V | X ∈ LightCone B ∧ B X qVec = -1}

/-- Membership characterization for `SpaceForm`. -/
@[simp] theorem mem_spaceForm_iff {B : LinearMap.BilinForm ℝ V} {qVec X : V} :
    X ∈ SpaceForm B qVec ↔ X ∈ LightCone B ∧ B X qVec = -1 := Iff.rfl

/-- The conformal `(p,q)`-sphere `ℙ(ℒ) ⊂ ℙ(V)` of `B`-null lines. -/
def ConformalSphere (B : LinearMap.BilinForm ℝ V) : Set (Projectivization ℝ V) :=
  {L : Projectivization ℝ V | B.IsNullLine L}

/-- Membership characterization for `ConformalSphere`. -/
@[simp] theorem mem_conformalSphere_iff {B : LinearMap.BilinForm ℝ V} {L : Projectivization ℝ V} :
    L ∈ ConformalSphere B ↔ B.IsNullLine L := Iff.rfl

/-- Local recovery `𝔣 = f ∩ M` of a point in `SpaceForm B qVec` from a null line `L` not
orthogonal to `qVec`. -/
def spaceFormLift (B : LinearMap.BilinForm ℝ V) (qVec : V) (L : Projectivization ℝ V) : V :=
  -(B L.rep qVec)⁻¹ • L.rep

/-- `spaceFormLift B qVec L` lies in `L.submodule ∩ SpaceForm B qVec` whenever `L` is a null line
and `B L.rep qVec ≠ 0`. -/
theorem spaceFormLift_mem {B : LinearMap.BilinForm ℝ V} {qVec : V} {L : Projectivization ℝ V}
    (hL : B.IsNullLine L) (hq : B L.rep qVec ≠ 0) :
    spaceFormLift B qVec L ∈ L.submodule ∧ spaceFormLift B qVec L ∈ SpaceForm B qVec := by
  have hrep := rep_mem_line L
  refine ⟨L.submodule.smul_mem _ hrep, by simp [LightCone, spaceFormLift, isNullLine_apply hL hrep],
    by simp [spaceFormLift, inv_mul_cancel₀ hq]⟩

/-- Uniqueness of the space-form representative `𝔣(x) ∈ f(x) ∩ M` whenever `(f(x), qVec) ≠ 0`. -/
theorem spaceFormLift_unique {B : LinearMap.BilinForm ℝ V} {qVec : V} {L : Projectivization ℝ V}
    (hq : B L.rep qVec ≠ 0) {X : V} (hXL : X ∈ L.submodule) (hXM : X ∈ SpaceForm B qVec) :
    X = spaceFormLift B qVec L := by
  rw [line_submodule_eq_span (rep_mem_line L) L.rep_ne_zero, Submodule.mem_span_singleton] at hXL
  rcases hXL with ⟨c, rfl⟩
  have hc : c * B L.rep qVec = -1 := by
    simpa [SpaceForm, map_smul, LinearMap.smul_apply, smul_eq_mul] using hXM.2
  have hc_eq : c = -(B L.rep qVec)⁻¹ := by
    rw [← mul_one c, ← mul_inv_cancel₀ hq, ← mul_assoc, hc]; ring
  rw [hc_eq, spaceFormLift]

/-- Bivector subbundle fiber `L ∧ L⊥ ⊂ ⋀^* V`: the `ℝ`-span of pure bivectors `ι v * ι w` with
`v ∈ L.submodule` and `w ∈ L.submoduleᗮ`. -/
@[expose] def InWedgePerp (B : LinearMap.BilinForm ℝ V) (L : Projectivization ℝ V)
    (biv : ExteriorAlgebra ℝ V) : Prop :=
  biv ∈ Submodule.span ℝ
    {ξ : ExteriorAlgebra ℝ V | ∃ v ∈ L.submodule, ∃ w : V,
      (∀ u ∈ L.submodule, B u w = 0) ∧ ξ = ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w}

/-- Characterization of membership in `InWedgePerp B L biv`. -/
theorem inWedgePerp_iff {B : LinearMap.BilinForm ℝ V} {L : Projectivization ℝ V}
    {biv : ExteriorAlgebra ℝ V} : InWedgePerp B L biv ↔
      biv ∈ Submodule.span ℝ {ξ : ExteriorAlgebra ℝ V | ∃ v ∈ L.submodule, ∃ w : V,
        (∀ u ∈ L.submodule, B u w = 0) ∧ ξ = ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w} :=
  Iff.rfl

/-- Bivector subbundle fiber `L₁ ∧ L₂ ⊂ ⋀^* V`: scalar multiples of `ι L₁.rep * ι L₂.rep`. -/
@[expose] def InWedgeTwoLines (L₁ L₂ : Projectivization ℝ V) (biv : ExteriorAlgebra ℝ V) : Prop :=
  biv ∈ ℝ ∙ (ExteriorAlgebra.ι ℝ L₁.rep * ExteriorAlgebra.ι ℝ L₂.rep)

/-- Characterization of membership in `InWedgeTwoLines L₁ L₂ biv`. -/
theorem inWedgeTwoLines_iff {L₁ L₂ : Projectivization ℝ V} {biv : ExteriorAlgebra ℝ V} :
    InWedgeTwoLines L₁ L₂ biv ↔
      biv ∈ ℝ ∙ (ExteriorAlgebra.ι ℝ L₁.rep * ExteriorAlgebra.ι ℝ L₂.rep) :=
  Iff.rfl

/-- If `L₁` and `L₂` are `B`-orthogonal, then `L₁ ∧ L₂ ⊆ L₁ ∧ L₁⊥`. -/
theorem inWedgePerp_of_inWedgeTwoLines {B : LinearMap.BilinForm ℝ V}
    {L₁ L₂ : Projectivization ℝ V} (hortho : B L₁.rep L₂.rep = 0)
    {biv : ExteriorAlgebra ℝ V} (hbiv : InWedgeTwoLines L₁ L₂ biv) :
    InWedgePerp B L₁ biv := by
  rcases Submodule.mem_span_singleton.mp hbiv with ⟨c, rfl⟩
  refine Submodule.smul_mem _ c (Submodule.subset_span ⟨L₁.rep, rep_mem_line L₁, L₂.rep,
    fun u hu ↦ ?_, rfl⟩)
  rcases Submodule.mem_span_singleton.mp
    ((line_submodule_eq_span (rep_mem_line L₁) L₁.rep_ne_zero) ▸ hu) with ⟨a, rfl⟩
  simp [hortho]

/-- Any two elements of `L ∧ L⊥` for a null line `L` have commuting `B.wedgeSkewEndo` images. -/
theorem inWedgePerp_wedgeSkewEndo_comm {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L : Projectivization ℝ V} (hL : B.IsNullLine L)
    {biv₁ biv₂ : ExteriorAlgebra ℝ V}
    (hbiv₁ : InWedgePerp B L biv₁) (hbiv₂ : InWedgePerp B L biv₂) :
    B.wedgeSkewEndo biv₁ ∘ₗ B.wedgeSkewEndo biv₂ =
      B.wedgeSkewEndo biv₂ ∘ₗ B.wedgeSkewEndo biv₁ := by
  have hrep_mem : L.rep ∈ L.submodule := rep_mem_line L
  have hspan := line_submodule_eq_span hrep_mem L.rep_ne_zero
  have hgen : ∀ ξ ∈ ({ξ : ExteriorAlgebra ℝ V | ∃ v ∈ L.submodule, ∃ w : V,
      (∀ u ∈ L.submodule, B u w = 0) ∧ ξ = ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w}),
      ∃ w : V, B L.rep w = 0 ∧ ξ = ExteriorAlgebra.ι ℝ L.rep * ExteriorAlgebra.ι ℝ w := by
    rintro ξ ⟨v, hv, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hv) with ⟨c, rfl⟩
    exact ⟨c • w, by simp [hw L.rep hrep_mem], by simp [Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]⟩
  induction hbiv₁ using Submodule.span_induction with
  | mem ξ₁ hξ₁ =>
    rcases hgen ξ₁ hξ₁ with ⟨w₁, hw₁, rfl⟩
    induction hbiv₂ using Submodule.span_induction with
    | mem ξ₂ hξ₂ =>
      rcases hgen ξ₂ hξ₂ with ⟨w₂, hw₂, rfl⟩
      exact B.wedgeSkewEndo_comm_of_isotropic hB (isNullLine_apply hL hrep_mem) hw₁ hw₂
    | zero => simp
    | add _ _ _ _ iha ihb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, iha, ihb]
    | smul _ _ _ iha => simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, iha]
  | zero => simp
  | add _ _ _ _ iha ihb => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, iha, ihb]
  | smul _ _ _ iha => simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, iha]

/-- Any element of `L ∧ L⊥` induces the same `B.wedgeSkewEndo` map as a pure bivector `ι u * ι w`
with `w ⊥ u` for any nonzero `u ∈ L.submodule`. -/
theorem inWedgePerp_wedgeSkewEndo_eq_pure {B : LinearMap.BilinForm ℝ V}
    {L : Projectivization ℝ V} {u : V} (hu : u ∈ L.submodule) (hu0 : u ≠ 0)
    {ξ : ExteriorAlgebra ℝ V} (hξ : InWedgePerp B L ξ) :
    ∃ w : V, B u w = 0 ∧
      B.wedgeSkewEndo ξ = B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w) := by
  have hspan := line_submodule_eq_span hu hu0
  induction hξ using Submodule.span_induction with
  | mem _ hζ =>
    rcases hζ with ⟨v, hv, q, hq, rfl⟩
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hv) with ⟨c, rfl⟩
    refine ⟨c • q, by simp [hq u hu], ?_⟩
    ext y
    simp [B.wedgeSkewEndo_ι_mul_ι, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨w₁, hw₁, he₁⟩
    rcases ih2 with ⟨w₂, hw₂, he₂⟩
    refine ⟨w₁ + w₂, by simp [hw₁, hw₂], ?_⟩
    rw [map_add, he₁, he₂]
    simp only [map_add, mul_add]
  | smul r _ _ ih =>
    rcases ih with ⟨w, hw, he⟩
    refine ⟨r • w, by simp [hw], ?_⟩
    rw [map_smul, he]
    simp only [map_smul, Algebra.mul_smul_comm]

end AmbientSpaceForm

section SmoothSurfaces

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Smooth isothermic surface** `f : M → ℙ(ℒ)` into the conformal `(p,q)`-sphere: a map to
`B`-null lines together with a smooth nowhere-vanishing section `lift : M → V` of the null line
bundle and a nowhere-vanishing closed `1`-form `η ∈ Ω¹(M, 𝔬(V, B))` factored pointwise through
`f ∧ f⊥` via `Φ_B`. -/
structure SmoothIsothermicSurface (B : LinearMap.BilinForm ℝ V)
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] where
  /-- The null-line congruence `f : M → ℙ(ℒ)`. -/
  f : M → Projectivization ℝ V
  /-- Every point `f x` is a `B`-null line. -/
  null_line : ∀ x : M, B.IsNullLine (f x)
  /-- Smooth nowhere-vanishing local section `lift : M → V` spanning `f`. -/
  lift : M → V
  /-- `lift x` lies in `(f x).submodule`. -/
  lift_mem : ∀ x : M, lift x ∈ (f x).submodule
  /-- `lift x` is nowhere zero. -/
  lift_ne_zero : ∀ x : M, lift x ≠ 0
  /-- Smoothness of the section `lift`. -/
  lift_smooth : ContMDiff I 𝓘(ℝ, V) ∞ lift
  /-- Pointwise lift of `η` to the bivector subbundle `f ∧ f⊥`. -/
  etaWedge : ∀ x : M, TangentSpace I x →ₗ[ℝ] ExteriorAlgebra ℝ V
  /-- `etaWedge x v` lies in `f(x) ∧ f(x)⊥` for every tangent vector `v`. -/
  etaWedge_mem : ∀ (x : M) (v : TangentSpace I x), InWedgePerp B (f x) (etaWedge x v)
  /-- The associated `𝔬(V, B)`-valued closed `1`-form `η` on `M`. -/
  eta : SmoothForm I M (V →L[ℝ] V) 1
  /-- Compatibility `η = Φ_B(etaWedge)`. -/
  eta_eq_wedgeSkewEndo : ∀ (x : M) (v : TangentSpace I x) (y : V),
    eta.1 x ![v] y = B.wedgeSkewEndo (etaWedge x v) y
  /-- Non-vanishing of `η` (`η ≠ 0`). -/
  eta_ne_zero : eta ≠ 0
  /-- Pointwise non-vanishing of `η` on the umbilic-free domain (`∀ x, η_x ≠ 0`). -/
  eta_pt_ne_zero : ∀ x : M, eta.1 x ≠ 0
  /-- Closedness `dη = 0`. -/
  eta_closed : eta.IsClosed

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- If `y` lies in `ker (S.eta.1 x ![v])` for every tangent vector `v` at `x`, then
`B y (S.lift x) = 0`. -/
theorem SmoothIsothermicSurface.ortho_lift_of_eta_apply_eq_zero
    {B : LinearMap.BilinForm ℝ V} (S : SmoothIsothermicSurface B I M)
    (x : M) {y : V} (hy : ∀ v : TangentSpace I x, S.eta.1 x ![v] y = 0) :
    B y (S.lift x) = 0 := by
  have hv_ex : ∃ v : TangentSpace I x, S.eta.1 x ![v] ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply S.eta_pt_ne_zero x
    ext u z
    have hu : (![u 0] : Fin 1 → TangentSpace I x) = u := by
      ext i; fin_cases i; rfl
    rw [← hu]
    exact congrArg (fun T : V →L[ℝ] V ↦ T z) (hnone (u 0))
  rcases hv_ex with ⟨v, hv⟩
  obtain ⟨w, _, hw⟩ := inWedgePerp_wedgeSkewEndo_eq_pure
    (S.lift_mem x) (S.lift_ne_zero x) (S.etaWedge_mem x v)
  have heta_eq (z : V) :
      S.eta.1 x ![v] z = B z (S.lift x) • w - B z w • S.lift x := by
    rw [S.eta_eq_wedgeSkewEndo x v z, LinearMap.congr_fun hw z, B.wedgeSkewEndo_ι_mul_ι]
  by_contra hne
  have hy0 := heta_eq y
  rw [hy v] at hy0
  have hw_eq : w = (B y w / B y (S.lift x)) • S.lift x := by
    have h1 : B y (S.lift x) • w = B y w • S.lift x := (sub_eq_zero.mp hy0.symm)
    calc w = (B y (S.lift x))⁻¹ • (B y (S.lift x) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (B y (S.lift x))⁻¹ • (B y w • S.lift x) := by rw [h1]
      _ = (B y w / B y (S.lift x)) • S.lift x := by rw [smul_smul, div_eq_inv_mul]
  apply hv
  ext z
  rw [heta_eq z, hw_eq]
  simp [map_smul, smul_smul, mul_comm]

/-- Differentiability of the smooth section `S.lift`. -/
theorem SmoothIsothermicSurface.lift_mdifferentiable {B : LinearMap.BilinForm ℝ V}
    (S : SmoothIsothermicSurface B I M) : MDifferentiable I 𝓘(ℝ, V) S.lift :=
  S.lift_smooth.mdifferentiable (by simp)

/-- The associated family of connections `Γ(t) = d + t • η` (`t ∈ ℝ`) acting on smooth vector
fields `s : M → V`. -/
@[expose] def assocConn (eta : SmoothForm I M (V →L[ℝ] V) 1) (t : ℝ)
    (s : M → V) (x : M) (v : TangentSpace I x) : V :=
  mvfderiv I s x v + t • (eta.1 x ![v] (s x))

/-- Evaluation of `assocConn eta t s` at `(x, v)`. -/
theorem assocConn_apply (eta : SmoothForm I M (V →L[ℝ] V) 1) (t : ℝ)
    (s : M → V) (x : M) (v : TangentSpace I x) :
    assocConn eta t s x v = mvfderiv I s x v + t • (eta.1 x ![v] (s x)) := rfl

/-- A section `s : M → V` is `Γ(t)`-parallel when `(d + t • η) s = 0`. -/
@[expose] def IsConnParallel (eta : SmoothForm I M (V →L[ℝ] V) 1) (t : ℝ) (s : M → V) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), assocConn eta t s x v = 0

/-- `η` takes values in `𝔬(V, B)`, so `Γ(t)` is a metric connection for every `t ∈ ℝ`. -/
theorem SmoothIsothermicSurface.eta_skew {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S : SmoothIsothermicSurface B I M) (x : M) (v : TangentSpace I x) (y z : V) :
    B (S.eta.1 x ![v] y) z + B y (S.eta.1 x ![v] z) = 0 := by
  rw [S.eta_eq_wedgeSkewEndo x v y, S.eta_eq_wedgeSkewEndo x v z]
  exact B.wedgeSkewEndo_skew hB (S.etaWedge x v) y z

/-- Maurer–Cartan zero-commutator identity `[η(v), η(w)] = 0`, derived from `η ∈ Ω¹(f ∧ f⊥)`. -/
theorem SmoothIsothermicSurface.eta_comm {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S : SmoothIsothermicSurface B I M) (x : M) (v w : TangentSpace I x) (y : V) :
    S.eta.1 x ![v] (S.eta.1 x ![w] y) - S.eta.1 x ![w] (S.eta.1 x ![v] y) = 0 := by
  have hcomm := LinearMap.congr_fun
    (inWedgePerp_wedgeSkewEndo_comm hB (S.null_line x) (S.etaWedge_mem x v) (S.etaWedge_mem x w)) y
  simp only [LinearMap.comp_apply] at hcomm
  rw [S.eta_eq_wedgeSkewEndo x v, S.eta_eq_wedgeSkewEndo x w,
    S.eta_eq_wedgeSkewEndo x w, S.eta_eq_wedgeSkewEndo x v, hcomm, sub_self]

/-- **Flatness of `Γ(t) = d + t • η`**: both `d(t • η) = 0` and `[t • η(v), t • η(w)] = 0`
hold for every `t ∈ ℝ`. -/
theorem SmoothIsothermicSurface.assocConn_flat {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S : SmoothIsothermicSurface B I M) (t : ℝ) : (t • S.eta).IsClosed ∧
      ∀ (x : M) (v w : TangentSpace I x) (y : V), (t • S.eta).1 x ![v] ((t • S.eta).1 x ![w] y) -
        (t • S.eta).1 x ![w] ((t • S.eta).1 x ![v] y) = 0 := by
  refine ⟨S.eta_closed.smul t, fun x v w y ↦ ?_⟩
  change t • S.eta.1 x ![v] (t • S.eta.1 x ![w] y) - t • S.eta.1 x ![w] (t • S.eta.1 x ![v] y) = 0
  simp only [map_smul, ← smul_sub, S.eta_comm hB x v w y, smul_zero]

/-- Left gauge action `(G • D) s := G (D (G⁻¹ s))` of a gauge transformation
`G : M → (V ≃ₗ[ℝ] V)` on a connection `D`. -/
@[expose] def gaugeAct (G : M → (V ≃ₗ[ℝ] V))
    (D : (M → V) → (x : M) → TangentSpace I x → V)
    (s : M → V) (x : M) (v : TangentSpace I x) : V :=
  G x (D (fun y ↦ (G y).symm (s y)) x v)

omit [IsManifold I 2 M] in
/-- Evaluation of `gaugeAct G D s` at `(x, v)`. -/
theorem gaugeAct_apply (G : M → (V ≃ₗ[ℝ] V))
    (D : (M → V) → (x : M) → TangentSpace I x → V) (s : M → V) (x : M) (v : TangentSpace I x) :
    gaugeAct G D s x v = G x (D (fun y ↦ (G y).symm (s y)) x v) := rfl

omit [IsManifold I 2 M] in
/-- Associativity `(G₂ • (G₁ • D)) = ((G₁ · G₂) • D)` of the left gauge action. -/
theorem gaugeAct_comp (G₁ G₂ : M → (V ≃ₗ[ℝ] V))
    (D : (M → V) → (x : M) → TangentSpace I x → V) :
    gaugeAct G₂ (gaugeAct G₁ D) = gaugeAct (fun x ↦ (G₁ x).trans (G₂ x)) D := by
  funext s x v; simp [gaugeAct, LinearEquiv.trans_apply]

/-- A section `s` is `D`-parallel if and only if `G s` is `(G • D)`-parallel. -/
theorem isConnParallel_gaugeAct_iff (G : M → (V ≃ₗ[ℝ] V))
    (eta etaHat : SmoothForm I M (V →L[ℝ] V) 1) (t : ℝ) (s : M → V)
    (hgauge : gaugeAct G (assocConn eta t) (fun y ↦ G y (s y)) =
      assocConn etaHat t (fun y ↦ G y (s y))) :
    IsConnParallel eta t s ↔ IsConnParallel etaHat t (fun x ↦ G x (s x)) := by
  constructor
  · intro hs x v
    have h1 := congrFun (congrFun hgauge x) v
    rw [← h1]; simp only [gaugeAct, LinearEquiv.symm_apply_apply]; rw [hs x v, map_zero]
  · intro hsHat x v
    have h2 : gaugeAct G (assocConn eta t) (fun y ↦ G y (s y)) x v = 0 :=
      (congrFun (congrFun hgauge x) v).trans (hsHat x v)
    simp only [gaugeAct, LinearEquiv.symm_apply_apply] at h2
    exact (G x).injective (h2.trans (map_zero (G x)).symm)

/-- Bundle a null-pair Lorentz boost `Γ_L^{L'}(lam)` (`lam ≠ 0`) as a linear equivalence
`V ≃ₗ[ℝ] V` using `Γ_L^{L'}(lam⁻¹)` as inverse. -/
@[expose] def lorentzBoostEquiv (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    {L L' : Projectivization ℝ V} (hL : B.IsNullLine L) (hL' : B.IsNullLine L')
    (hno : B.NotOrthoLines L L') (lam : ℝ) (hlam : lam ≠ 0) : V ≃ₗ[ℝ] V where
  toLinearMap := B.lorentzBoost L L' lam
  invFun := B.lorentzBoost L L' lam⁻¹
  left_inv y := by
    change (B.lorentzBoost L L' lam⁻¹ ∘ₗ B.lorentzBoost L L' lam) y = y
    rw [B.lorentzBoost_comp hB hL hL' hno (inv_ne_zero hlam) hlam, inv_mul_cancel₀ hlam,
      B.lorentzBoost_one, LinearMap.id_apply]
  right_inv y := by
    change (B.lorentzBoost L L' lam ∘ₗ B.lorentzBoost L L' lam⁻¹) y = y
    rw [B.lorentzBoost_comp hB hL hL' hno hlam (inv_ne_zero hlam), mul_inv_cancel₀ hlam,
      B.lorentzBoost_one, LinearMap.id_apply]

/-- Forward application of `lorentzBoostEquiv B hB hL hL' hno lam hlam`. -/
theorem lorentzBoostEquiv_apply {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L L' : Projectivization ℝ V} {hL : B.IsNullLine L} {hL' : B.IsNullLine L'}
    {hno : B.NotOrthoLines L L'} {lam : ℝ} {hlam : lam ≠ 0} (y : V) :
    lorentzBoostEquiv B hB hL hL' hno lam hlam y = B.lorentzBoost L L' lam y := rfl

/-- Inverse application of `lorentzBoostEquiv B hB hL hL' hno lam hlam`. -/
theorem lorentzBoostEquiv_symm_apply {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L L' : Projectivization ℝ V} {hL : B.IsNullLine L} {hL' : B.IsNullLine L'}
    {hno : B.NotOrthoLines L L'} {lam : ℝ} {hlam : lam ≠ 0} (y : V) :
    (lorentzBoostEquiv B hB hL hL' hno lam hlam).symm y = B.lorentzBoost L L' lam⁻¹ y := rfl

/-- Bundle a unipotent gauge transformation `U_biv(t)` with `(Φ_B(biv))² = 0` as a linear
equivalence `V ≃ₗ[ℝ] V` using `U_biv(-t)` as inverse. -/
@[expose] def unipotentGaugeEquiv (B : LinearMap.BilinForm ℝ V) {biv : ExteriorAlgebra ℝ V}
    (hsq : B.wedgeSkewEndo biv ∘ₗ B.wedgeSkewEndo biv = 0) (t : ℝ) : V ≃ₗ[ℝ] V where
  toLinearMap := B.unipotentGauge biv t
  invFun := B.unipotentGauge biv (-t)
  left_inv y := by
    change (B.unipotentGauge biv (-t) ∘ₗ B.unipotentGauge biv t) y = y
    rw [B.unipotentGauge_comp hsq (-t) t, neg_add_cancel, B.unipotentGauge_zero, LinearMap.id_apply]
  right_inv y := by
    change (B.unipotentGauge biv t ∘ₗ B.unipotentGauge biv (-t)) y = y
    rw [B.unipotentGauge_comp hsq t (-t), add_neg_cancel, B.unipotentGauge_zero, LinearMap.id_apply]

/-- Forward application of `unipotentGaugeEquiv B hsq t`. -/
theorem unipotentGaugeEquiv_apply (B : LinearMap.BilinForm ℝ V) {biv : ExteriorAlgebra ℝ V}
    (hsq : B.wedgeSkewEndo biv ∘ₗ B.wedgeSkewEndo biv = 0) (t : ℝ) (y : V) :
    unipotentGaugeEquiv B hsq t y = B.unipotentGauge biv t y := rfl

/-- Inverse application of `unipotentGaugeEquiv B hsq t`. -/
theorem unipotentGaugeEquiv_symm_apply (B : LinearMap.BilinForm ℝ V) {biv : ExteriorAlgebra ℝ V}
    (hsq : B.wedgeSkewEndo biv ∘ₗ B.wedgeSkewEndo biv = 0) (t : ℝ) (y : V) :
    (unipotentGaugeEquiv B hsq t).symm y = B.unipotentGauge biv (-t) y := rfl

/-- **Definition 2.1 (Darboux pair)**: `f` and `fHat` form a Darboux pair with respect to nonzero
spectral parameter `μ` when `f` and `fHat` are pointwise non-orthogonal, `fHat` is `Γ(μ)`-parallel
(`Γ(μ) fHat ∥ fHat`), and `Γ̂(t) = Γ_f^{f̂}(1 - t / μ) • Γ(t)` for all `t ≠ μ`. -/
structure IsDarbouxPair {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ) : Prop where
  /-- Nonzero spectral parameter `μ ≠ 0`. -/
  μ_ne_zero : μ ≠ 0
  /-- `f(x)` and `fHat(x)` are pointwise non-orthogonal. -/
  not_ortho : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x)
  /-- `fHat` is `Γ(μ)`-parallel (`Γ(μ) fHat ∥ fHat`). -/
  parallel : ∀ (x : M) (v : TangentSpace I x),
    assocConn S.eta μ SHat.lift x v ∈ (SHat.f x).submodule
  /-- Associated flat connections satisfy `Γ̂(t) = Γ_f^{f̂}(1 - t / μ) • Γ(t)` for `t ≠ μ`. -/
  gauge_compat : ∀ (t : ℝ) (ht : t ≠ μ) (s : M → V), MDifferentiable I 𝓘(ℝ, V) s →
    let G : M → (V ≃ₗ[ℝ] V) := fun x ↦
      lorentzBoostEquiv B hB (S.null_line x) (SHat.null_line x) (not_ortho x) (1 - t / μ)
        (sub_ne_zero.mpr (fun heq ↦ ht ((div_eq_one_iff_eq μ_ne_zero).mp heq.symm)))
    gaugeAct G (assocConn S.eta t) s = assocConn SHat.eta t s

/-- **Definition 2.2 (Isotropic Darboux pair)**: `f` and `fHat` form an isotropic Darboux pair
when they are distinct, pointwise `B`-orthogonal null line congruences, and there exists a
bivector section `τ ∈ Γ(f ∧ f̂)` such that `η̂ = η - d(Φ_B(τ))` and
`Γ̂(t) = exp(t • Φ_B(τ)) • Γ(t)` for all `t ∈ ℝ` (with left gauge action
`(id + t • Φ) • (d + t • η) = d + t • (η - dΦ)`). -/
structure IsIsotropicDarbouxPair {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S SHat : SmoothIsothermicSurface B I M) : Prop where
  /-- `f(x)` and `fHat(x)` are pointwise distinct null lines. -/
  ne_congruence : ∀ x : M, S.f x ≠ SHat.f x
  /-- `f(x)` and `fHat(x)` are pointwise `B`-orthogonal. -/
  ortho_congruence : ∀ x : M, B (S.f x).rep (SHat.f x).rep = 0
  /-- Existence of `τ ∈ Γ(f ∧ f̂)` with `η̂ = η - d(Φ_B(τ))` and
  `Γ̂(t) = exp(t • Φ_B(τ)) • Γ(t)`. -/
  exists_bivector :
    ∃ (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0)
      (htau : ∀ x : M, InWedgeTwoLines (S.f x) (SHat.f x) (τ x)),
      (∀ (x : M) (y : V), τForm.1 x ![] y = B.wedgeSkewEndo (τ x) y) ∧
      (∀ (x : M) (v : TangentSpace I x) (y : V),
        SHat.eta.1 x ![v] y = S.eta.1 x ![v] y - mextDeriv τForm.1 x ![v] y) ∧
      ∀ (t : ℝ) (s : M → V), MDifferentiable I 𝓘(ℝ, V) s →
        have hsq : ∀ x : M, B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0 := by
          intro x
          rcases Submodule.mem_span_singleton.mp (htau x) with ⟨c, hcx⟩
          rw [← hcx, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
            B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB
              (isNullLine_apply (S.null_line x) (rep_mem_line (S.f x)))
              (isNullLine_apply (SHat.null_line x) (rep_mem_line (SHat.f x)))
              (ortho_congruence x), smul_zero, smul_zero]
        gaugeAct (fun x ↦ unipotentGaugeEquiv B (hsq x) t) (assocConn S.eta t) s =
          assocConn SHat.eta t s

/-- Explicit bivector-witnessed form of `IsIsotropicDarbouxPair` avoiding opaque `Classical.choose`
selection of `τ` when `S.eta = SHat.eta`. -/
structure IsIsotropicDarbouxWith {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S SHat : SmoothIsothermicSurface B I M)
    (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0) : Prop where
  /-- `f(x)` and `fHat(x)` are pointwise distinct null lines. -/
  ne_congruence : ∀ x : M, S.f x ≠ SHat.f x
  /-- `f(x)` and `fHat(x)` are pointwise `B`-orthogonal. -/
  ortho_congruence : ∀ x : M, B (S.f x).rep (SHat.f x).rep = 0
  /-- `τ(x) ∈ f(x) ∧ f̂(x)`. -/
  tau_mem : ∀ x : M, InWedgeTwoLines (S.f x) (SHat.f x) (τ x)
  /-- `τForm` realizes `Φ_B(τ)` pointwise. -/
  tauForm_eq : ∀ (x : M) (y : V), τForm.1 x ![] y = B.wedgeSkewEndo (τ x) y
  /-- `η̂ = η - d(Φ_B(τ))`. -/
  eta_sub : ∀ (x : M) (v : TangentSpace I x) (y : V),
    SHat.eta.1 x ![v] y = S.eta.1 x ![v] y - mextDeriv τForm.1 x ![v] y
  /-- `Γ̂(t) = exp(t • Φ_B(τ)) • Γ(t)` for all `t ∈ ℝ`. -/
  gauge_compat : ∀ (t : ℝ) (s : M → V), MDifferentiable I 𝓘(ℝ, V) s →
    have hsq : ∀ x : M, B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0 := by
      intro x
      rcases Submodule.mem_span_singleton.mp (tau_mem x) with ⟨c, hcx⟩
      rw [← hcx, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
        B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB
          (isNullLine_apply (S.null_line x) (rep_mem_line (S.f x)))
          (isNullLine_apply (SHat.null_line x) (rep_mem_line (SHat.f x)))
          (ortho_congruence x), smul_zero, smul_zero]
    gaugeAct (fun x ↦ unipotentGaugeEquiv B (hsq x) t) (assocConn S.eta t) s =
      assocConn SHat.eta t s

/-- Any `IsIsotropicDarbouxWith` witness yields an `IsIsotropicDarbouxPair`. -/
theorem IsIsotropicDarbouxWith.toIsIsotropicDarbouxPair {B : LinearMap.BilinForm ℝ V}
    {hB : B.IsSymm} {S SHat : SmoothIsothermicSurface B I M}
    {τ : M → ExteriorAlgebra ℝ V} {τForm : SmoothForm I M (V →L[ℝ] V) 0}
    (h : IsIsotropicDarbouxWith hB S SHat τ τForm) :
    IsIsotropicDarbouxPair hB S SHat where
  ne_congruence := h.ne_congruence
  ortho_congruence := h.ortho_congruence
  exists_bivector := ⟨τ, τForm, h.tau_mem, h.tauForm_eq, h.eta_sub, h.gauge_compat⟩

/-- Any bivector section in `S.f ∧ (S.f)⊥` induces an endomorphism commuting with `S.eta`. -/
theorem SmoothIsothermicSurface.eta_comm_of_inWedgePerp {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (S : SmoothIsothermicSurface B I M)
    {ξ : M → ExteriorAlgebra ℝ V} (hξ : ∀ x : M, InWedgePerp B (S.f x) (ξ x))
    (x : M) (v : TangentSpace I x) (y : V) :
    B.wedgeSkewEndo (ξ x) (S.eta.1 x ![v] y) = S.eta.1 x ![v] (B.wedgeSkewEndo (ξ x) y) := by
  have hc := LinearMap.congr_fun
    (inWedgePerp_wedgeSkewEndo_comm hB (S.null_line x) (hξ x) (S.etaWedge_mem x v)) y
  simp only [LinearMap.comp_apply] at hc
  rw [S.eta_eq_wedgeSkewEndo x v, S.eta_eq_wedgeSkewEndo x v, hc]

/-- A smooth `0`-form evaluated on the empty tuple is `C^∞` as a map `M → F`. -/
theorem smoothFormZero_contMDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : SmoothForm I M F 0) : ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ α.1 y ![]) := by
  let φ : RoughForm I M F 0 := α.1
  have heq : (fun y ↦ α.1 y ![]) = fun y ↦ φ y 0 :=
    funext fun y ↦ congrArg (φ y) (Subsingleton.elim _ _)
  rw [heq]; exact isSmoothForm_ofFunction_iff.mp (RoughForm.eq_ofFunction φ ▸ α.isSmoothForm)

/-- A smooth `0`-form evaluated on the empty tuple is manifold-differentiable as a map `M → F`. -/
theorem smoothFormZero_mdifferentiable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : SmoothForm I M F 0) : MDifferentiable I 𝓘(ℝ, F) (fun y ↦ α.1 y ![]) :=
  (smoothFormZero_contMDiff α).mdifferentiable (by simp)

private theorem gaugeAct_unipotent_const {B : LinearMap.BilinForm ℝ V}
    (S SHat : SmoothIsothermicSurface B I M)
    (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hτForm : ∀ (x : M) (y : V), τForm.1 x ![] y = B.wedgeSkewEndo (τ x) y)
    (hsq : ∀ x : M, B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0)
    (t : ℝ) (x : M) (v : TangentSpace I x) (y : V)
    (hg : gaugeAct (fun z ↦ unipotentGaugeEquiv B (hsq z) t) (assocConn S.eta t)
      (fun _ ↦ y) x v = assocConn SHat.eta t (fun _ ↦ y) x v) :
    t • (S.eta.1 x ![v] y - (mextDerivₗ I 0 τForm).1 x ![v] y - SHat.eta.1 x ![v] y) +
      (t * t) • (τForm.1 x ![] (S.eta.1 x ![v] y) - S.eta.1 x ![v] (τForm.1 x ![] y) -
        τForm.1 x ![] ((mextDerivₗ I 0 τForm).1 x ![v] y)) -
      (t * t * t) • (τForm.1 x ![] (S.eta.1 x ![v] (τForm.1 x ![] y))) = 0 := by
  have hΦ := smoothFormZero_mdifferentiable τForm
  let ev : (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℝ V) y
  have hev_diff : MDifferentiable I 𝓘(ℝ, V) (fun z ↦ τForm.1 z ![] y) :=
    fun z ↦ ev.mdifferentiableAt.comp z (hΦ z)
  have hev_deriv : mvfderiv I (fun z ↦ τForm.1 z ![] y) x v =
      (mextDerivₗ I 0 τForm).1 x ![v] y := by
    have h1 := mvfderiv_comp_apply_of_differentiableAt ev.differentiableAt (hΦ x) v
    have h0 : (fun z ↦ τForm.1 z ![]) = fun z ↦ τForm.1 z 0 :=
      funext fun z ↦ congrArg (τForm.1 z) (Subsingleton.elim _ _)
    rw [ev.hasFDerivAt.fderiv] at h1
    change mvfderiv I (ev ∘ fun z ↦ τForm.1 z ![]) x v = _
    rw [h1]; change (mvfderiv I (fun z ↦ τForm.1 z ![]) x v) y = _; rw [h0, ← mextDerivₗ_zero_apply]
  have hinv_fn : (fun z ↦ (unipotentGaugeEquiv B (hsq z) t).symm y) =
      fun z ↦ y - t • (τForm.1 z ![] y) := funext fun z ↦ by
    simp [unipotentGaugeEquiv_symm_apply, B.unipotentGauge_apply, hτForm, sub_eq_add_neg]
  have hderiv_inv : mvfderiv I (fun z ↦ (unipotentGaugeEquiv B (hsq z) t).symm y) x v =
      -(t • ((mextDerivₗ I 0 τForm).1 x ![v] y)) := by
    have hsm : MDifferentiableAt I 𝓘(ℝ, V) (fun z ↦ t • τForm.1 z ![] y) x :=
      (hev_diff x).const_smul t
    rw [hinv_fn]; change mvfderiv I ((fun _ : M ↦ y) - (fun z ↦ t • τForm.1 z ![] y)) x v = _
    rw [mvfderiv_sub (mdifferentiable_const x) hsm, mvfderiv_const,
      mvfderiv_const_smul (hev_diff x) t]
    simp only [zero_sub, neg_apply, smul_apply, hev_deriv]
  simp only [gaugeAct_apply, assocConn_apply, unipotentGaugeEquiv_apply, B.unipotentGauge_apply,
    ← hτForm, mvfderiv_const, zero_apply, zero_add] at hg
  rw [hderiv_inv, congrFun hinv_fn x] at hg
  simp only [map_add, map_sub, map_smul, map_neg] at hg; rw [← sub_eq_zero.mpr hg]; module

/-- For an isotropic Darboux gauge transformation `Γ̂(t) = exp(t Φ_B(τ)) • Γ(t)` with
`τ ∈ Γ(f ∧ f⊥)`, evaluating on constant sections yields `η̂ = η - d(Φ_B(τ))` and `τ(dτ) = 0`. -/
theorem IsIsotropicDarbouxPair.gauge_implies_eta_sub_and_legendre
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (S SHat : SmoothIsothermicSurface B I M)
    (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hτForm : ∀ (x : M) (y : V), τForm.1 x ![] y = B.wedgeSkewEndo (τ x) y)
    (hτ_perp : ∀ x : M, InWedgePerp B (S.f x) (τ x))
    (hsq : ∀ x : M, B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0)
    (hgauge : ∀ (t : ℝ) (s : M → V), MDifferentiable I 𝓘(ℝ, V) s →
      gaugeAct (fun x ↦ unipotentGaugeEquiv B (hsq x) t) (assocConn S.eta t) s =
        assocConn SHat.eta t s) :
    (∀ (x : M) (v : TangentSpace I x) (y : V),
      SHat.eta.1 x ![v] y = S.eta.1 x ![v] y - (mextDerivₗ I 0 τForm).1 x ![v] y) ∧
    (∀ (x : M) (v : TangentSpace I x) (y : V),
      τForm.1 x ![] ((mextDerivₗ I 0 τForm).1 x ![v] y) = 0) := by
  have hpoly (t : ℝ) (x : M) (v : TangentSpace I x) (y : V) :
      t • (S.eta.1 x ![v] y - (mextDerivₗ I 0 τForm).1 x ![v] y - SHat.eta.1 x ![v] y) -
        (t * t) • (τForm.1 x ![] ((mextDerivₗ I 0 τForm).1 x ![v] y)) = 0 := by
    have hc := gaugeAct_unipotent_const S SHat τ τForm hτForm hsq t x v y
      (congrFun (congrFun (hgauge t (fun _ ↦ y) mdifferentiable_const) x) v)
    have hcomm (z : V) : τForm.1 x ![] (S.eta.1 x ![v] z) = S.eta.1 x ![v] (τForm.1 x ![] z) := by
      rw [hτForm, hτForm, S.eta_comm_of_inWedgePerp hB hτ_perp x v z]
    have hsq_pt (z : V) : τForm.1 x ![] (τForm.1 x ![] z) = 0 := by
      rw [hτForm, hτForm]; exact LinearMap.congr_fun (hsq x) z
    rw [hcomm y, sub_self, zero_sub, hcomm (τForm.1 x ![] y), hsq_pt, map_zero, smul_zero,
      sub_zero] at hc
    simpa [sub_eq_add_neg] using hc
  refine ⟨fun x v y ↦ ?_, fun x v y ↦ ?_⟩
  · have hd := congrArg₂ (· - ·) (hpoly 1 x v y) (hpoly (-1) x v y); rw [sub_self] at hd
    have h2 : (2 : ℝ) • (S.eta.1 x ![v] y - (mextDerivₗ I 0 τForm).1 x ![v] y -
        SHat.eta.1 x ![v] y) = 0 := by rw [← hd]; module
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))).symm
  · have hs := congrArg₂ (· + ·) (hpoly 1 x v y) (hpoly (-1) x v y); rw [add_zero] at hs
    have h2 : (2 : ℝ) • (τForm.1 x ![] ((mextDerivₗ I 0 τForm).1 x ![v] y)) = 0 := by
      rw [← neg_zero, ← hs]; module
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Sign-consistency obstruction for Definition 2.2**: if `exp(t Φ_B(τ)) • Γ(t) = Γ̂(t)` holds
under the left gauge action together with `η̂ = η + d(Φ_B(τ))`, then `d(Φ_B(τ)) = 0`. -/
theorem isotropicDarboux_sign_obstruction {B : LinearMap.BilinForm ℝ V}
    (S SHat : SmoothIsothermicSurface B I M)
    (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hτForm : ∀ (x : M) (y : V), τForm.1 x ![] y = B.wedgeSkewEndo (τ x) y)
    (hsq : ∀ x : M, B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0)
    (hgauge : ∀ (t : ℝ) (s : M → V), MDifferentiable I 𝓘(ℝ, V) s →
      gaugeAct (fun x ↦ unipotentGaugeEquiv B (hsq x) t) (assocConn S.eta t) s =
        assocConn SHat.eta t s)
    (hplus : ∀ (x : M) (v : TangentSpace I x) (y : V),
      SHat.eta.1 x ![v] y = S.eta.1 x ![v] y + mextDeriv τForm.1 x ![v] y) :
    ∀ (x : M) (v : TangentSpace I x) (y : V), mextDeriv τForm.1 x ![v] y = 0 := by
  intro x v y
  have hpt (t : ℝ) := gaugeAct_unipotent_const S SHat τ τForm hτForm hsq t x v y
    (congrFun (congrFun (hgauge t (fun _ ↦ y) mdifferentiable_const) x) v)
  have h12 : (12 : ℝ) • (S.eta.1 x ![v] y - (mextDerivₗ I 0 τForm).1 x ![v] y -
      SHat.eta.1 x ![v] y) = 0 := by
    have hc := congrArg₂ (· - ·) (congrArg ((8 : ℝ) • ·) (congrArg₂ (· - ·) (hpt 1) (hpt (-1))))
      (congrArg₂ (· - ·) (hpt 2) (hpt (-2)))
    simp only [sub_zero, smul_zero] at hc; rw [← hc]; module
  have hsub : SHat.eta.1 x ![v] y = S.eta.1 x ![v] y - mextDeriv τForm.1 x ![v] y := by
    simpa [mextDerivₗ_apply] using
      (sub_eq_zero.mp ((smul_eq_zero.mp h12).resolve_left (by norm_num))).symm
  have hd := congrArg₂ (· - ·) (hplus x v y) hsub; rw [sub_self] at hd
  exact (smul_eq_zero.mp
    (show (2 : ℝ) • mextDeriv τForm.1 x ![v] y = 0 by rw [hd]; module)).resolve_left (by norm_num)

end SmoothSurfaces

end Papers.arxiv_2603_21870
