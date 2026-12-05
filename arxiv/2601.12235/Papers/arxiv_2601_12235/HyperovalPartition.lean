module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Papers.arxiv_2601_12235.UnitarySpace

import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective hyperoval partitions and self-polar triangles in $PG(2, \mathbb{F}_4)$

This module develops the projective geometry of a $3$-dimensional nondegenerate Hermitian space
`(V, h)` over `F4`: the `12` non-isotropic points, `9` isotropic points, self-polar triangles,
and partitions of `nonIsotropicPts h` into two $6$-point hyperovals `(H₀, H₁)`, lifting to the
$18 + 18$ partition `(W, W̃)` of `UnitaryVertex h` and canonical coordinate normal forms.
-/

public section

namespace Papers.arxiv_2601_12235

open scoped LinearAlgebra.Projectivization

section ProjectiveAndHyperoval

variable {V : Type*} [AddCommGroup V] [Module F4 V]

private lemma h_smul_smul_eq (h : V →ₛₗ[σF4] V →ₗ[F4] F4) {a : F4} (ha : a ≠ 0) (x y : V) :
    h (a • x) (a • y) = h x y := by
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  rw [mul_left_comm, ← mul_assoc, σF4_mul_self_eq_one ha, one_mul]

private lemma h_smul_left_right_eq_zero_iff (h : V →ₛₗ[σF4] V →ₗ[F4] F4)
    {a b : F4} (ha : a ≠ 0) (hb : b ≠ 0) (x y : V) : h (a • x) (b • y) = 0 ↔ h x y = 0 := by
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
    mul_eq_zero, map_eq_zero, ha, hb, false_or]

private noncomputable def mkScale {v : V} (hv : v ≠ 0) : F4ˣ :=
  Classical.choose (Projectivization.exists_smul_eq_mk_rep F4 v hv)

private lemma mkScale_smul {v : V} (hv : v ≠ 0) :
    (mkScale hv : F4) • v = (Projectivization.mk F4 v hv).rep :=
  (Units.smul_def (mkScale hv) v).symm.trans
    (Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep F4 v hv))

/-- A projective point `[v] ∈ ℙ F4 V` is isotropic for `h` if `h p.rep p.rep = 0`. -/
def IsIsotropicProj (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (p : ℙ F4 V) : Prop := h p.rep p.rep = 0

/-- Definitional unfolding of `IsIsotropicProj`. -/
theorem isIsotropicProj_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    IsIsotropicProj h = fun p ↦ h p.rep p.rep = 0 := by rfl

/-- `IsIsotropicProj` on `Projectivization.mk F4 v hv` reduces to `h v v = 0`. -/
theorem isIsotropicProj_mk (h : V →ₛₗ[σF4] V →ₗ[F4] F4) {v : V} (hv : v ≠ 0) :
    IsIsotropicProj h (Projectivization.mk F4 v hv) ↔ h v v = 0 := by
  change h (Projectivization.mk F4 v hv).rep (Projectivization.mk F4 v hv).rep = 0 ↔ h v v = 0
  rw [← mkScale_smul hv, h_smul_smul_eq h (mkScale hv).ne_zero]

/-- The set of non-isotropic projective points in `ℙ F4 V`. -/
def nonIsotropicPts (h : V →ₛₗ[σF4] V →ₗ[F4] F4) : Set (ℙ F4 V) := {p | ¬ IsIsotropicProj h p}

/-- Definitional unfolding of `nonIsotropicPts`. -/
theorem nonIsotropicPts_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    nonIsotropicPts h = {p | ¬ IsIsotropicProj h p} := by rfl

/-- Membership characterization for `nonIsotropicPts`. -/
@[simp]
theorem mem_nonIsotropicPts (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (p : ℙ F4 V) :
    p ∈ nonIsotropicPts h ↔ ¬ IsIsotropicProj h p := by rfl

/-- The set of isotropic projective points in `ℙ F4 V`. -/
def isotropicPts (h : V →ₛₗ[σF4] V →ₗ[F4] F4) : Set (ℙ F4 V) := {p | IsIsotropicProj h p}

/-- Definitional unfolding of `isotropicPts`. -/
theorem isotropicPts_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    isotropicPts h = {p | IsIsotropicProj h p} := by rfl

/-- Membership characterization for `isotropicPts`. -/
@[simp]
theorem mem_isotropicPts (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (p : ℙ F4 V) :
    p ∈ isotropicPts h ↔ IsIsotropicProj h p := by rfl

private lemma rep_h_eq_zero_iff_of_mk (h : V →ₛₗ[σF4] V →ₗ[F4] F4)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    h (Projectivization.mk F4 u hu).rep (Projectivization.mk F4 v hv).rep = 0 ↔ h u v = 0 := by
  rw [← mkScale_smul hu, ← mkScale_smul hv,
    h_smul_left_right_eq_zero_iff h (mkScale hu).ne_zero (mkScale hv).ne_zero]

private lemma apply_rep_self_eq_one {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {p : ℙ F4 V} (hp : p ∈ nonIsotropicPts h) : h p.rep p.rep = 1 :=
  (apply_self_eq_zero_or_one hh p.rep).resolve_left ((mem_nonIsotropicPts h p).mp hp)

private lemma mk_unit_smul_rep (c : F4ˣ) (q : ℙ F4 V) :
    Projectivization.mk F4 ((c : F4) • q.rep) (smul_ne_zero c.ne_zero q.rep_ne_zero) = q := by
  conv_rhs => rw [← Projectivization.mk_rep q]
  exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨c, Units.smul_def c q.rep⟩

private noncomputable def unitaryLiftEquiv {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (S : Set (ℙ F4 V)) (hS : S ⊆ nonIsotropicPts h) :
    ↥{x : UnitaryVertex h | x.projPoint ∈ S} ≃ S × F4ˣ where
  toFun x := (⟨x.1.projPoint, x.2⟩, (mkScale x.1.ne_zero)⁻¹)
  invFun p :=
    ⟨⟨(p.2 : F4) • p.1.1.rep,
      by rw [h_smul_smul_eq h p.2.ne_zero, apply_rep_self_eq_one hh (hS p.1.2)]⟩,
     by rw [Set.mem_ofPred_eq, UnitaryVertex.projPoint_def, mk_unit_smul_rep]; exact p.1.2⟩
  left_inv x := by
    ext1; apply UnitaryVertex.ext
    have hs := mkScale_smul x.1.ne_zero
    rw [← UnitaryVertex.projPoint_def] at hs
    change ((mkScale x.1.ne_zero)⁻¹ : F4ˣ) • x.1.projPoint.rep = x.1.val
    rw [Units.smul_def, Units.val_inv_eq_inv_val, ← hs,
      inv_smul_smul₀ (mkScale x.1.ne_zero).ne_zero]
  right_inv p := by
    rcases p with ⟨⟨q, hq⟩, c⟩
    let x : UnitaryVertex h := ⟨(c : F4) • q.rep,
      by rw [h_smul_smul_eq h c.ne_zero, apply_rep_self_eq_one hh (hS hq)]⟩
    have hproj : x.projPoint = q := by
      rw [UnitaryVertex.projPoint_def]; exact mk_unit_smul_rep c q
    have hs := mkScale_smul x.ne_zero
    rw [← UnitaryVertex.projPoint_def] at hs
    dsimp only [x] at hs
    rw [hproj, ← mul_smul] at hs
    have hmul := smul_left_injective F4 q.rep_ne_zero (hs.trans (one_smul F4 q.rep).symm)
    exact Prod.ext (Subtype.ext hproj) (Units.ext (by
      dsimp only [x]; rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right hmul))

/-- Equivalence between `UnitaryVertex h` and `nonIsotropicPts h × F4ˣ`. -/
noncomputable def unitaryVertexEquivNonIsoProd {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) :
    UnitaryVertex h ≃ nonIsotropicPts h × F4ˣ :=
  let e₀ : UnitaryVertex h ≃ ↥{x : UnitaryVertex h | x.projPoint ∈ nonIsotropicPts h} :=
    { toFun := fun x ↦ ⟨x, by
        change x.projPoint ∈ nonIsotropicPts h
        rw [mem_nonIsotropicPts, UnitaryVertex.projPoint_def, isIsotropicProj_mk, x.norm_eq_one]
        exact one_ne_zero⟩
      invFun := fun x ↦ x.1, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  e₀.trans (unitaryLiftEquiv hh (nonIsotropicPts h) Set.Subset.rfl)

/-- A 3-dimensional nondegenerate Hermitian space `(V, h)` has `12` non-isotropic points. -/
theorem ncard_nonIsotropicPts [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    (nonIsotropicPts h).ncard = 12 := by
  have hcard := Nat.card_congr (unitaryVertexEquivNonIsoProd hh)
  rw [Nat.card_prod, Nat.card_coe_set_eq, natCard_F4_units, Nat.card_eq_fintype_card,
    card_unitaryVertex hh hnd hdim] at hcard; omega

/-- A 3-dimensional nondegenerate Hermitian space `(V, h)` has `9` isotropic points. -/
theorem ncard_isotropicPts [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    (isotropicPts h).ncard = 9 := by
  have : Finite V := Module.finite_of_finite F4
  have : Finite (ℙ F4 V) := Projectivization.finite_of_finite F4 V
  have hcomp : isotropicPts h = (nonIsotropicPts h)ᶜ := by
    ext p; simp [isotropicPts, nonIsotropicPts]
  rw [hcomp, Set.ncard_compl, ncard_nonIsotropicPts hh hnd hdim,
    Projectivization.card_of_finrank F4 V hdim, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, natCard_F4]; norm_num

/-- A self-polar triangle is a 3-element set of pairwise `h`-orthogonal non-isotropic points. -/
def IsSelfPolarTriangle (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (T : Set (ℙ F4 V)) : Prop :=
  T ⊆ nonIsotropicPts h ∧ T.ncard = 3 ∧ T.Pairwise fun p q ↦ h p.rep q.rep = 0

/-- Definitional unfolding of `IsSelfPolarTriangle`. -/
theorem isSelfPolarTriangle_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (T : Set (ℙ F4 V)) :
    IsSelfPolarTriangle h T =
      (T ⊆ nonIsotropicPts h ∧ T.ncard = 3 ∧ T.Pairwise fun p q ↦ h p.rep q.rep = 0) := by rfl

/-- A hyperoval in `nonIsotropicPts h` is a 6-point set with no 3 collinear points. -/
def IsHyperovalInNonIso (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H : Set (ℙ F4 V)) : Prop :=
  H ⊆ nonIsotropicPts h ∧ H.ncard = 6 ∧
    ∀ p ∈ H, ∀ q ∈ H, ∀ r ∈ H, p ≠ q → p ≠ r → q ≠ r →
      ¬ Projectivization.IsCollinear ({p, q, r} : Set (ℙ F4 V))

/-- Definitional unfolding of `IsHyperovalInNonIso`. -/
theorem isHyperovalInNonIso_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H : Set (ℙ F4 V)) :
    IsHyperovalInNonIso h H =
      (H ⊆ nonIsotropicPts h ∧ H.ncard = 6 ∧
        ∀ p ∈ H, ∀ q ∈ H, ∀ r ∈ H, p ≠ q → p ≠ r → q ≠ r →
          ¬ Projectivization.IsCollinear ({p, q, r} : Set (ℙ F4 V))) := by rfl

/-- A hyperoval partition `(H₀, H₁)` of `nonIsotropicPts h`. -/
def IsNonIsoHyperovalPartition (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ H₁ : Set (ℙ F4 V)) : Prop :=
  IsHyperovalInNonIso h H₀ ∧ IsHyperovalInNonIso h H₁ ∧
    Disjoint H₀ H₁ ∧ H₀ ∪ H₁ = nonIsotropicPts h

/-- Definitional unfolding of `IsNonIsoHyperovalPartition`. -/
theorem isNonIsoHyperovalPartition_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ H₁ : Set (ℙ F4 V)) :
    IsNonIsoHyperovalPartition h H₀ H₁ =
      (IsHyperovalInNonIso h H₀ ∧ IsHyperovalInNonIso h H₁ ∧
        Disjoint H₀ H₁ ∧ H₀ ∪ H₁ = nonIsotropicPts h) := by rfl

/-- The half-set `W := {x ∈ V₁ | [x] ∈ H₀}` of unit-norm vectors lying over `H₀`. -/
def partW (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) : Set (UnitaryVertex h) :=
  {x | x.projPoint ∈ H₀}

/-- Definitional unfolding of `partW`. -/
theorem partW_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) :
    partW h H₀ = {x | x.projPoint ∈ H₀} := by rfl

/-- Membership characterization for `partW`. -/
@[simp]
theorem mem_partW (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) (x : UnitaryVertex h) :
    x ∈ partW h H₀ ↔ x.projPoint ∈ H₀ := by rfl

/-- The complementary half-set `W̃ := {x ∈ V₁ | [x] ∈ H₁}` of unit-norm vectors over `H₁`. -/
def partWtilde (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₁ : Set (ℙ F4 V)) : Set (UnitaryVertex h) :=
  {x | x.projPoint ∈ H₁}

/-- Definitional unfolding of `partWtilde`. -/
theorem partWtilde_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₁ : Set (ℙ F4 V)) :
    partWtilde h H₁ = {x | x.projPoint ∈ H₁} := by rfl

/-- Membership characterization for `partWtilde`. -/
@[simp]
theorem mem_partWtilde (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₁ : Set (ℙ F4 V)) (x : UnitaryVertex h) :
    x ∈ partWtilde h H₁ ↔ x.projPoint ∈ H₁ := by rfl

/-- `partW h H₀` and `partWtilde h H₁` are disjoint for a hyperoval partition `(H₀, H₁)`. -/
theorem IsNonIsoHyperovalPartition.partW_disjoint_partWtilde {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    Disjoint (partW h H₀) (partWtilde h H₁) :=
  Set.disjoint_left.mpr fun _ hx0 hx1 ↦ Set.disjoint_left.mp hp.2.2.1 hx0 hx1

/-- `partW h H₀ ∪ partWtilde h H₁ = Set.univ` for a hyperoval partition `(H₀, H₁)`. -/
theorem IsNonIsoHyperovalPartition.partW_union_partWtilde_eq_univ {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    partW h H₀ ∪ partWtilde h H₁ = Set.univ := by
  ext x; simp only [Set.mem_union, mem_partW, mem_partWtilde, Set.mem_univ, iff_true]
  have hx : x.projPoint ∈ nonIsotropicPts h := by
    rw [mem_nonIsotropicPts, UnitaryVertex.projPoint_def, isIsotropicProj_mk, x.norm_eq_one]
    exact one_ne_zero
  rwa [← hp.2.2.2] at hx

private lemma ncard_lift_of_hyperoval {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {H : Set (ℙ F4 V)} (hH : IsHyperovalInNonIso h H) :
    {x : UnitaryVertex h | x.projPoint ∈ H}.ncard = 18 := by
  have hcard := Nat.card_congr (unitaryLiftEquiv hh H hH.1)
  rwa [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_coe_set_eq, hH.2.1, natCard_F4_units] at hcard

/-- `partW h H₀` has cardinality `18`. -/
theorem IsNonIsoHyperovalPartition.ncard_partW {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    (partW h H₀).ncard = 18 := ncard_lift_of_hyperoval hh hp.1

/-- `partWtilde h H₁` has cardinality `18`. -/
theorem IsNonIsoHyperovalPartition.ncard_partWtilde {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    (partWtilde h H₁).ncard = 18 := ncard_lift_of_hyperoval hh hp.2.1

/-- Any `Finset` representing `partW h H₀` has cardinality `18`. -/
theorem IsNonIsoHyperovalPartition.card_eq_18_of_eq_partW {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    {s : Finset (UnitaryVertex h)} (hs : (s : Set (UnitaryVertex h)) = partW h H₀) :
    s.card = 18 := by
  have hn := hp.ncard_partW hh; rwa [← hs, Set.ncard_coe_finset] at hn

/-- Any `Finset` representing `partWtilde h H₁` has cardinality `18`. -/
theorem IsNonIsoHyperovalPartition.card_eq_18_of_eq_partWtilde {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    {s : Finset (UnitaryVertex h)} (hs : (s : Set (UnitaryVertex h)) = partWtilde h H₁) :
    s.card = 18 := by
  have hn := hp.ncard_partWtilde hh; rwa [← hs, Set.ncard_coe_finset] at hn

private lemma isCollinear_triple_iff_mem_span {p q r : ℙ F4 V} (hpq : p ≠ q) :
    Projectivization.IsCollinear ({p, q, r} : Set (ℙ F4 V)) ↔
      ∃ a b : F4, a • p.rep + b • q.rep = r.rep := by
  have hli : LinearIndependent F4 ![p.rep, q.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hpq
  have hrange : Set.range ![p.rep, q.rep] = {p.rep, q.rep} := by
    ext x; simp [or_comm]
  let S₂ : Submodule F4 V := Submodule.span F4 {p.rep, q.rep}
  have hdimS₂ : Module.finrank F4 S₂ = 2 := by
    rw [show S₂ = Submodule.span F4 (Set.range ![p.rep, q.rep]) by simp [S₂, hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  constructor
  · intro hcol
    rw [Projectivization.IsCollinear_iff] at hcol
    obtain ⟨M, hfin, hdimM, hsub⟩ := hcol
    have hpM : p.rep ∈ M.submodule := (M.mem_submodule_iff p.rep_ne_zero).mpr
      (by simpa [Projectivization.mk_rep] using hsub (by simp))
    have hqM : q.rep ∈ M.submodule := (M.mem_submodule_iff q.rep_ne_zero).mpr
      (by simpa [Projectivization.mk_rep] using hsub (by simp))
    have hrM : r.rep ∈ M.submodule := (M.mem_submodule_iff r.rep_ne_zero).mpr
      (by simpa [Projectivization.mk_rep] using hsub (by simp))
    have hle : S₂ ≤ M.submodule := Submodule.span_le.mpr fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    have : Module.Finite F4 M.submodule := hfin
    have hle_dim : Module.finrank F4 S₂ ≤ Module.finrank F4 M.submodule :=
      Submodule.finrank_mono hle
    have heqS₂ : S₂ = M.submodule := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heqS₂] at hrM
    exact Submodule.mem_span_pair.mp hrM
  · rintro ⟨a, b, hab⟩
    rw [Projectivization.IsCollinear_iff]
    refine ⟨S₂.projectivization, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [Submodule.projectivization, Projectivization.Subspace.submodule.apply_symm_apply]
      exact Module.Finite.span_of_finite F4 (Set.toFinite _)
    · rw [Submodule.projectivization, Projectivization.Subspace.submodule.apply_symm_apply, hdimS₂]
    · have hxS₂ : x.rep ∈ S₂ := by
        rcases hx with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · rw [← hab]; exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
      have hxmem := (S₂.projectivization.mem_submodule_iff x.rep_ne_zero).mp
        (by simpa [Submodule.projectivization] using hxS₂)
      simpa [Projectivization.mk_rep] using hxmem

private lemma mem_eq_or_eq_of_ortho_collinear {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {p q r : ℙ F4 V} (hp : p ∈ nonIsotropicPts h) (hq : q ∈ nonIsotropicPts h)
    (hr : r ∈ nonIsotropicPts h) (hpq : p ≠ q) (hortho : h p.rep q.rep = 0)
    (hcol : Projectivization.IsCollinear ({p, q, r} : Set (ℙ F4 V))) : r = p ∨ r = q := by
  obtain ⟨a, b, hab⟩ := (isCollinear_triple_iff_mem_span hpq).mp hcol
  have hcalc : a ^ 3 + b ^ 3 = 1 := by
    calc a ^ 3 + b ^ 3
        = σF4 a * a * h p.rep p.rep + σF4 a * b * h p.rep q.rep +
          (σF4 b * a * h q.rep p.rep + σF4 b * b * h q.rep q.rep) := by
            rw [apply_rep_self_eq_one hh hp, apply_rep_self_eq_one hh hq, hortho,
              hh.eq_iff.mpr hortho, σF4_apply, σF4_apply]; ring
      _ = h (a • p.rep + b • q.rep) (a • p.rep + b • q.rep) := by
            simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
              RingHom.id_apply, smul_eq_mul, mul_assoc]; ring
      _ = 1 := by rw [hab, apply_rep_self_eq_one hh hr]
  rcases cube_eq_zero_or_one a with ha0 | ha1 <;> rcases cube_eq_zero_or_one b with hb0 | hb1
  · exfalso; rw [ha0, hb0, add_zero] at hcalc; exact zero_ne_one hcalc
  · right; have ha : a = 0 := by simpa using ha0
    rw [ha, zero_smul, zero_add] at hab
    conv_lhs => rw [← Projectivization.mk_rep r]
    conv_rhs => rw [← Projectivization.mk_rep q]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨b, hab⟩
  · left; have hb : b = 0 := by simpa using hb0
    rw [hb, zero_smul, add_zero] at hab
    conv_lhs => rw [← Projectivization.mk_rep r]
    conv_rhs => rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨a, hab⟩
  · exfalso; rw [ha1, hb1, add_self_F4] at hcalc; exact zero_ne_one hcalc

private lemma isHyperovalInNonIso_union_of_two_selfPolarTriangles
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) {T₀ T₁ : Set (ℙ F4 V)}
    (hT₀ : IsSelfPolarTriangle h T₀) (hT₁ : IsSelfPolarTriangle h T₁)
    (hdisj : Disjoint T₀ T₁) : IsHyperovalInNonIso h (T₀ ∪ T₁) := by
  refine ⟨Set.union_subset hT₀.1 hT₁.1, ?_, fun p hp q hq r hr hpq hpr hqr hcol ↦ ?_⟩
  · rw [Set.ncard_union_eq hdisj (Set.finite_of_ncard_ne_zero (by rw [hT₀.2.1]; decide))
      (Set.finite_of_ncard_ne_zero (by rw [hT₁.2.1]; decide)), hT₀.2.1, hT₁.2.1]
  · have chk : ∀ {x y z : ℙ F4 V}, x ∈ nonIsotropicPts h → y ∈ nonIsotropicPts h →
        z ∈ nonIsotropicPts h → x ≠ y → x ≠ z → y ≠ z → h x.rep y.rep = 0 →
        ({x, y, z} : Set (ℙ F4 V)) = {p, q, r} → False := by
      intro x y z hx hy hz hxy hxz hyz hortho hset
      rcases mem_eq_or_eq_of_ortho_collinear hh hx hy hz hxy hortho (hset ▸ hcol) with rfl | rfl
      · exact hxz rfl
      · exact hyz rfl
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact chk (hT₀.1 hp) (hT₀.1 hq) (hT₀.1 hr) hpq hpr hqr (hT₀.2.2 hp hq hpq) rfl
    · exact chk (hT₀.1 hp) (hT₀.1 hq) (hT₁.1 hr) hpq hpr hqr (hT₀.2.2 hp hq hpq) rfl
    · exact chk (hT₀.1 hp) (hT₀.1 hr) (hT₁.1 hq) hpr hpq hqr.symm (hT₀.2.2 hp hr hpr)
        (by ext; simp; tauto)
    · exact chk (hT₁.1 hq) (hT₁.1 hr) (hT₀.1 hp) hqr hpq.symm hpr.symm (hT₁.2.2 hq hr hqr)
        (by ext; simp; tauto)
    · exact chk (hT₀.1 hq) (hT₀.1 hr) (hT₁.1 hp) hqr hpq.symm hpr.symm (hT₀.2.2 hq hr hqr)
        (by ext; simp; tauto)
    · exact chk (hT₁.1 hp) (hT₁.1 hr) (hT₀.1 hq) hpr hpq hqr.symm (hT₁.2.2 hp hr hpr)
        (by ext; simp; tauto)
    · exact chk (hT₁.1 hp) (hT₁.1 hq) (hT₀.1 hr) hpq hpr hqr (hT₁.2.2 hp hq hpq) rfl
    · exact chk (hT₁.1 hp) (hT₁.1 hq) (hT₁.1 hr) hpq hpr hqr (hT₁.2.2 hp hq hpq) rfl

private lemma isSelfPolarTriangle_of_three {v₀ v₁ v₂ : Fin 3 → F4}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hn₀ : stdHermForm v₀ v₀ = 1) (hn₁ : stdHermForm v₁ v₁ = 1) (hn₂ : stdHermForm v₂ v₂ = 1)
    (h₀₁ : stdHermForm v₀ v₁ = 0) (h₀₂ : stdHermForm v₀ v₂ = 0) (h₁₂ : stdHermForm v₁ v₂ = 0) :
    IsSelfPolarTriangle stdHermForm
      {Projectivization.mk F4 v₀ hv₀, Projectivization.mk F4 v₁ hv₁,
       Projectivization.mk F4 v₂ hv₂} := by
  let p₀ := Projectivization.mk F4 v₀ hv₀
  let p₁ := Projectivization.mk F4 v₁ hv₁
  let p₂ := Projectivization.mk F4 v₂ hv₂
  have mk_ne : ∀ {u w : Fin 3 → F4} (hu : u ≠ 0) (hw : w ≠ 0),
      stdHermForm u u = 1 → stdHermForm u w = 0 →
      Projectivization.mk F4 u hu ≠ Projectivization.mk F4 w hw := by
    intro u w hu hw hu1 huw heq
    have h0 := (rep_h_eq_zero_iff_of_mk stdHermForm hu hw).mpr huw
    rw [← heq, rep_h_eq_zero_iff_of_mk stdHermForm hu hu, hu1] at h0; exact one_ne_zero h0
  have hp01 : p₀ ≠ p₁ := mk_ne hv₀ hv₁ hn₀ h₀₁
  have hp02 : p₀ ≠ p₂ := mk_ne hv₀ hv₂ hn₀ h₀₂
  have hp12 : p₁ ≠ p₂ := mk_ne hv₁ hv₂ hn₁ h₁₂
  refine ⟨?_, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl) <;> rw [mem_nonIsotropicPts, isIsotropicProj_mk] <;>
      simp [hn₀, hn₁, hn₂]
  · rw [Set.ncard_insert_of_notMem (by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hp01, hp02⟩),
      Set.ncard_pair hp12]
  · intro x hx y hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact (rep_h_eq_zero_iff_of_mk stdHermForm hv₀ hv₁).mpr h₀₁
    · exact (rep_h_eq_zero_iff_of_mk stdHermForm hv₀ hv₂).mpr h₀₂
    · exact (rep_h_eq_zero_iff_of_mk stdHermForm hv₁ hv₀).mpr (isSymm_stdHermForm.eq_iff.mpr h₀₁)
    · exact (hxy rfl).elim
    · exact (rep_h_eq_zero_iff_of_mk stdHermForm hv₁ hv₂).mpr h₁₂
    · exact (rep_h_eq_zero_iff_of_mk stdHermForm hv₂ hv₀).mpr (isSymm_stdHermForm.eq_iff.mpr h₀₂)
    · exact (rep_h_eq_zero_iff_of_mk stdHermForm hv₂ hv₁).mpr (isSymm_stdHermForm.eq_iff.mpr h₁₂)
    · exact (hxy rfl).elim

private noncomputable def prod3 (p : ℙ F4 (Fin 3 → F4)) : F4 := p.rep 0 * p.rep 1 * p.rep 2

private lemma prod3_mk (v : Fin 3 → F4) (hv : v ≠ 0) :
    prod3 (Projectivization.mk F4 v hv) = v 0 * v 1 * v 2 := by
  have hs := mkScale_smul hv
  have h0 : (Projectivization.mk F4 v hv).rep 0 = (mkScale hv : F4) * v 0 := by
    simpa [smul_eq_mul] using (congrFun hs 0).symm
  have h1 : (Projectivization.mk F4 v hv).rep 1 = (mkScale hv : F4) * v 1 := by
    simpa [smul_eq_mul] using (congrFun hs 1).symm
  have h2 : (Projectivization.mk F4 v hv).rep 2 = (mkScale hv : F4) * v 2 := by
    simpa [smul_eq_mul] using (congrFun hs 2).symm
  rw [prod3, h0, h1, h2]
  calc ((mkScale hv : F4) * v 0) * ((mkScale hv : F4) * v 1) * ((mkScale hv : F4) * v 2)
      = (mkScale hv : F4) ^ 3 * (v 0 * v 1 * v 2) := by ring
    _ = v 0 * v 1 * v 2 := by rw [pow_three_eq_one_F4 (mkScale hv).ne_zero, one_mul]

private lemma hω_sq_add : ωF4 * (ωF4 + 1) = 1 := by
  calc ωF4 * (ωF4 + 1) = ωF4 ^ 2 + ωF4 := by ring
    _ = (ωF4 + 1) + ωF4 := by rw [ωF4_sq]
    _ = 1 := by rw [add_comm ωF4 1, add_assoc, add_self_F4, add_zero]

private lemma hω1_sq : (ωF4 + 1) * (ωF4 + 1) = ωF4 := by
  calc (ωF4 + 1) * (ωF4 + 1) = ωF4 ^ 2 + (1 + 1) * ωF4 + 1 := by ring
    _ = ωF4 := by rw [ωF4_sq, add_self_F4, zero_mul, add_zero, add_assoc, add_self_F4, add_zero]

private lemma hsum3 : (1 : F4) + ωF4 + (ωF4 + 1) = 0 := by
  calc (1 : F4) + ωF4 + (ωF4 + 1) = (ωF4 + ωF4) + (1 + 1) := by ring
    _ = 0 := by rw [add_self_F4, add_self_F4, add_zero]

private lemma hne1 (a b : F4) : (![1, a, b] : Fin 3 → F4) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

private lemma hsingle_ne (i : Fin 3) : (Pi.single i (1 : F4) : Fin 3 → F4) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by simpa using congrFun h i)

/-- The canonical coordinate self-polar triangle `{[e₀], [e₁], [e₂]}`. -/
noncomputable def stdT₀ : Set (ℙ F4 (Fin 3 → F4)) :=
  {Projectivization.mk F4 (Pi.single 0 1) (hsingle_ne 0),
   Projectivization.mk F4 (Pi.single 1 1) (hsingle_ne 1),
   Projectivization.mk F4 (Pi.single 2 1) (hsingle_ne 2)}

/-- The self-polar triangle indexed by `c : F4ˣ` with coordinate product `c`. -/
noncomputable def stdT (c : F4ˣ) : Set (ℙ F4 (Fin 3 → F4)) :=
  {Projectivization.mk F4 ![1, 1, (c : F4)] (hne1 _ _),
   Projectivization.mk F4 ![1, ωF4, (c : F4) * (ωF4 + 1)] (hne1 _ _),
   Projectivization.mk F4 ![1, ωF4 + 1, (c : F4) * ωF4] (hne1 _ _)}

private lemma isSelfPolarTriangle_stdT₀ : IsSelfPolarTriangle stdHermForm stdT₀ :=
  isSelfPolarTriangle_of_three (hsingle_ne 0) (hsingle_ne 1) (hsingle_ne 2)
    (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])
    (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])

private lemma isSelfPolarTriangle_stdT (c : F4ˣ) : IsSelfPolarTriangle stdHermForm (stdT c) := by
  have hω1_ne : ωF4 + 1 ≠ 0 := F4_four_distinct.2.2.1.symm
  have hnorm : ∀ a b : F4, a ≠ 0 → b ≠ 0 →
      stdHermForm ![1, a, (c : F4) * b] ![1, a, (c : F4) * b] = 1 := fun a b ha hb ↦ by
    rw [stdHermForm_diag]; simp [pow_three_eq_one_F4 ha, mul_pow, pow_three_eq_one_F4 c.ne_zero,
      pow_three_eq_one_F4 hb, add_self_F4]
  have hmulc : σF4 (c : F4) * (c : F4) = 1 := σF4_mul_self_eq_one c.ne_zero
  refine isSelfPolarTriangle_of_three (hne1 _ _) (hne1 _ _) (hne1 _ _)
    (by simpa using hnorm 1 1 one_ne_zero one_ne_zero)
    (hnorm ωF4 (ωF4 + 1) ωF4_ne_zero hω1_ne)
    (hnorm (ωF4 + 1) ωF4 hω1_ne ωF4_ne_zero) ?_ ?_ ?_
  · rw [stdHermForm_fin3, map_one, one_mul, one_mul, ← mul_assoc, hmulc, one_mul, hsum3]
  · rw [stdHermForm_fin3, map_one, one_mul, one_mul, ← mul_assoc, hmulc, one_mul,
      add_assoc (1 : F4) (ωF4 + 1) ωF4, add_comm (ωF4 + 1) ωF4, ← add_assoc, hsum3]
  · rw [stdHermForm_fin3, map_one, one_mul, σF4_ωF4, map_mul, σF4_ωF4_add_one,
      mul_assoc (σF4 (c : F4)), mul_left_comm ωF4 (c : F4) ωF4, ← mul_assoc (σF4 (c : F4)),
      hmulc, one_mul, hω1_sq, ← sq, ωF4_sq, hsum3]

private lemma prod3_stdT₀ {p : ℙ F4 (Fin 3 → F4)} (hp : p ∈ stdT₀) : prod3 p = 0 := by
  rcases hp with rfl | rfl | rfl <;> simp [prod3_mk]

private lemma prod3_stdT (c : F4ˣ) {p : ℙ F4 (Fin 3 → F4)} (hp : p ∈ stdT c) :
    prod3 p = (c : F4) := by
  rcases hp with rfl | rfl | rfl <;> rw [prod3_mk]
  · change (1 : F4) * 1 * ↑c = ↑c; simp only [one_mul]
  · change (1 : F4) * ωF4 * (↑c * (ωF4 + 1)) = ↑c
    calc (1 : F4) * ωF4 * (↑c * (ωF4 + 1)) = (ωF4 * (ωF4 + 1)) * ↑c := by ring
      _ = ↑c := by rw [hω_sq_add, one_mul]
  · change (1 : F4) * (ωF4 + 1) * (↑c * ωF4) = ↑c
    calc (1 : F4) * (ωF4 + 1) * (↑c * ωF4) = (ωF4 * (ωF4 + 1)) * ↑c := by ring
      _ = ↑c := by rw [hω_sq_add, one_mul]

/-- Standard explicit hyperoval partition `(stdT₀ ∪ stdT 1, stdT uω ∪ stdT uω1)` of
`nonIsotropicPts stdHermForm`. -/
theorem isNonIsoHyperovalPartition_std :
    let uω : F4ˣ := Units.mk0 ωF4 ωF4_ne_zero
    let uω1 : F4ˣ := Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm
    IsNonIsoHyperovalPartition stdHermForm (stdT₀ ∪ stdT 1) (stdT uω ∪ stdT uω1) := by
  let uω : F4ˣ := Units.mk0 ωF4 ωF4_ne_zero
  let uω1 : F4ˣ := Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm
  obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
  have hd01 : Disjoint stdT₀ (stdT 1) := Set.disjoint_left.mpr fun p ha hb ↦
    h01 ((prod3_stdT₀ ha).symm.trans (prod3_stdT 1 hb))
  have hd23 : Disjoint (stdT uω) (stdT uω1) := Set.disjoint_left.mpr fun p ha hb ↦
    hww1 ((prod3_stdT uω ha).symm.trans (prod3_stdT uω1 hb))
  have hd : Disjoint (stdT₀ ∪ stdT 1) (stdT uω ∪ stdT uω1) := Set.disjoint_left.mpr fun p ha hb ↦ by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact h0w ((prod3_stdT₀ ha).symm.trans (prod3_stdT uω hb))
    · exact h0w1 ((prod3_stdT₀ ha).symm.trans (prod3_stdT uω1 hb))
    · exact h1w ((prod3_stdT 1 ha).symm.trans (prod3_stdT uω hb))
    · exact h1w1 ((prod3_stdT 1 ha).symm.trans (prod3_stdT uω1 hb))
  have hH₀ := isHyperovalInNonIso_union_of_two_selfPolarTriangles
    isSymm_stdHermForm isSelfPolarTriangle_stdT₀ (isSelfPolarTriangle_stdT 1) hd01
  have hH₁ := isHyperovalInNonIso_union_of_two_selfPolarTriangles
    isSymm_stdHermForm (isSelfPolarTriangle_stdT uω) (isSelfPolarTriangle_stdT uω1) hd23
  refine ⟨hH₀, hH₁, hd, Set.eq_of_subset_of_ncard_le (Set.union_subset hH₀.1 hH₁.1) ?_
    (Set.toFinite _)⟩
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hH₀.2.1, hH₁.2.1,
    ncard_nonIsotropicPts isSymm_stdHermForm nondegenerate_stdHermForm (by simp)]

/-- Membership in `partW stdHermForm (stdT₀ ∪ stdT 1)` reduces to `x 0 * x 1 * x 2 ∈ {0, 1}`. -/
theorem mem_stdPartW_iff (x : UnitaryVertex stdHermForm) :
    x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      (x.val 0) * (x.val 1) * (x.val 2) = 0 ∨ (x.val 0) * (x.val 1) * (x.val 2) = 1 := by
  let uω : F4ˣ := Units.mk0 ωF4 ωF4_ne_zero
  let uω1 : F4ˣ := Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm
  obtain ⟨_, _, _, hunion⟩ := isNonIsoHyperovalPartition_std
  obtain ⟨h01, h0w, h0w1, h1w, h1w1, _⟩ := F4_four_distinct
  have hx_noniso : x.projPoint ∈ nonIsotropicPts stdHermForm := by
    rw [mem_nonIsotropicPts, UnitaryVertex.projPoint_def, isIsotropicProj_mk, x.norm_eq_one]
    exact one_ne_zero
  rw [mem_partW, UnitaryVertex.projPoint_def, ← prod3_mk x.val x.ne_zero]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inl (prod3_stdT₀ h)
    · exact Or.inr (prod3_stdT 1 h)
  intro hprod
  have hp_mem : x.projPoint ∈ (stdT₀ ∪ stdT 1) ∪ (stdT uω ∪ stdT uω1) := by rwa [hunion]
  rw [UnitaryVertex.projPoint_def] at hp_mem
  rcases hp_mem with h0 | (hw | hw1)
  · exact h0
  · exfalso; rcases hprod with h0 | h1
    · exact h0w (h0.symm.trans (prod3_stdT uω hw))
    · exact h1w (h1.symm.trans (prod3_stdT uω hw))
  · exfalso; rcases hprod with h0 | h1
    · exact h0w1 (h0.symm.trans (prod3_stdT uω1 hw1))
    · exact h1w1 (h1.symm.trans (prod3_stdT uω1 hw1))

/-- Every 3-dimensional nondegenerate Hermitian space `(V, h)` admits a hyperoval partition
`(H₀, H₁)` of `nonIsotropicPts h`. -/
theorem exists_isNonIsoHyperovalPartition [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) :
    ∃ H₀ H₁ : Set (ℙ F4 V), IsNonIsoHyperovalPartition h H₀ H₁ := by
  obtain ⟨e, he⟩ := exists_hermitian_equiv_fin3 hh hnd hdim
  let K₀ := stdT₀ ∪ stdT 1
  let K₁ := stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
    stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)
  obtain ⟨hK₀, hK₁, hdisj, hunion⟩ := isNonIsoHyperovalPartition_std
  let f : ℙ F4 (Fin 3 → F4) → ℙ F4 V := Projectivization.map e.symm.toLinearMap e.symm.injective
  have hf_inj : Function.Injective f := Projectivization.map_injective _ e.symm.injective
  have hf_h : ∀ p q, h (f p).rep (f q).rep = 0 ↔ stdHermForm p.rep q.rep = 0 := fun p q ↦ by
    conv_lhs => rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
    simp only [f, Projectivization.map_mk]
    rw [rep_h_eq_zero_iff_of_mk h, LinearEquiv.coe_coe, ← he, e.apply_symm_apply,
      e.apply_symm_apply]
  have hf_noniso : ∀ p, f p ∈ nonIsotropicPts h ↔ p ∈ nonIsotropicPts stdHermForm := fun p ↦
    not_congr (hf_h p p)
  have hf_col : ∀ p q r, Projectivization.IsCollinear ({f p, f q, f r} : Set (ℙ F4 V)) →
      Projectivization.IsCollinear ({p, q, r} : Set (ℙ F4 (Fin 3 → F4))) := by
    intro p q r hcol
    by_cases hpq : p = q
    · subst hpq; exact Projectivization.isCollinear_subset {p, p, r} {p, r} (by simp)
        (Projectivization.isCollinear_pair p r)
    obtain ⟨a, b, hab⟩ := (isCollinear_triple_iff_mem_span (fun h ↦ hpq (hf_inj h))).mp hcol
    have rep_eq : ∀ u : ℙ F4 (Fin 3 → F4), ∃ c : F4ˣ, (f u).rep = (c : F4) • e.symm u.rep :=
      fun u ↦ by
      have hu0 : e.symm u.rep ≠ 0 := by simpa using e.symm.injective.ne u.rep_ne_zero
      refine ⟨mkScale hu0, ?_⟩; rw [mkScale_smul hu0]
      have hfu : f u = Projectivization.mk F4 (e.symm u.rep) hu0 := by
        conv_lhs => rw [← Projectivization.mk_rep u]
        dsimp only [f]; simp only [Projectivization.map_mk, LinearEquiv.coe_coe]
      rw [hfu]
    obtain ⟨c₀, hc₀⟩ := rep_eq p; obtain ⟨c₁, hc₁⟩ := rep_eq q; obtain ⟨c₂, hc₂⟩ := rep_eq r
    rw [hc₀, hc₁, hc₂] at hab
    have hab' := congrArg e hab
    simp only [map_add, map_smul, e.apply_symm_apply] at hab'
    refine (isCollinear_triple_iff_mem_span hpq).mpr
      ⟨(c₂ : F4)⁻¹ * (a * (c₀ : F4)), (c₂ : F4)⁻¹ * (b * (c₁ : F4)), ?_⟩
    simp only [mul_smul, ← smul_add, hab', inv_smul_smul₀ c₂.ne_zero]
  have tr : ∀ K, IsHyperovalInNonIso stdHermForm K → IsHyperovalInNonIso h (f '' K) := fun K hK ↦
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hf_noniso p).mpr (hK.1 hp),
     by rw [Set.ncard_image_of_injective K hf_inj, hK.2.1],
     by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr hcol
        exact hK.2.2 p hp q hq r hr (fun h ↦ hpq (congrArg f h))
          (fun h ↦ hpr (congrArg f h)) (fun h ↦ hqr (congrArg f h)) (hf_col p q r hcol)⟩
  refine ⟨f '' K₀, f '' K₁, tr K₀ hK₀, tr K₁ hK₁, Set.disjoint_image_of_injective hf_inj hdisj, ?_⟩
  rw [← Set.image_union, hunion]
  ext q; simp only [Set.mem_image]
  refine ⟨fun ⟨p, hp, hfq⟩ ↦ hfq ▸ (hf_noniso p).mpr hp, fun hq ↦ ?_⟩
  let p := Projectivization.map e.toLinearMap e.injective q
  have hfp : f p = q := by
    dsimp only [f, p]; rw [← Projectivization.mk_rep q, Projectivization.map_mk,
      Projectivization.map_mk]; simp [Projectivization.mk_rep]
  exact ⟨p, (hf_noniso p).mp (by rwa [hfp]), hfp⟩

private lemma mem_hyperoval_of_ortho [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hdim : Module.finrank F4 V = 3)
    {H : Set (ℙ F4 V)} (hH : IsHyperovalInNonIso h H) {p q : ℙ F4 V}
    (hp : p ∈ H) (hq : q ∈ nonIsotropicPts h) (hortho : h p.rep q.rep = 0) : q ∈ H := by
  have : Finite V := Module.finite_of_finite F4
  have : Finite (ℙ F4 V) := Projectivization.finite_of_finite F4 V
  have : Finite (V ⧸ p.submodule) := Module.finite_of_finite F4
  have : Finite (ℙ F4 (V ⧸ p.submodule)) := Projectivization.finite_of_finite F4 (V ⧸ p.submodule)
  have hp_noniso := hH.1 hp
  have hpq : p ≠ q := fun heq ↦ by
    subst heq; rw [apply_rep_self_eq_one hh hp_noniso] at hortho; exact one_ne_zero hortho
  have hnot_sub : ∀ {x : ℙ F4 V}, x ≠ p → x.rep ∉ p.submodule := fun {x} hxp hxmem ↦ by
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hxmem
    obtain ⟨a, ha⟩ := hxmem; apply hxp
    conv_lhs => rw [← Projectivization.mk_rep x]
    conv_rhs => rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨a, ha⟩
  let π : ↥(H \ {p}) → ℙ F4 (V ⧸ p.submodule) := fun s ↦
    Projectivization.mk F4 (Submodule.Quotient.mk s.1.rep)
      (Submodule.Quotient.mk_eq_zero _ |>.not.mpr (hnot_sub s.2.2))
  have hinj : Function.Injective π := fun s₁ s₂ heq ↦ by
    rw [Projectivization.mk_eq_mk_iff'] at heq
    obtain ⟨a, ha⟩ := heq
    have hdiff : s₁.1.rep - a • s₂.1.rep ∈ p.submodule := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        ha, sub_self]
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hdiff
    obtain ⟨b, hb⟩ := hdiff
    by_contra hne
    have hcol : Projectivization.IsCollinear ({p, s₂.1, s₁.1} : Set (ℙ F4 V)) :=
      (isCollinear_triple_iff_mem_span (Ne.symm s₂.2.2)).mpr ⟨b, a, by rw [hb]; abel⟩
    exact hH.2.2 p hp s₂.1 s₂.2.1 s₁.1 s₁.2.1 (Ne.symm s₂.2.2) (Ne.symm s₁.2.2)
      (Ne.symm fun h ↦ hne (Subtype.ext h)) hcol
  have hdimQ : Module.finrank F4 (V ⧸ p.submodule) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank p.submodule
    have hsub : Module.finrank F4 p.submodule = 1 := by
      rw [Projectivization.submodule_eq, finrank_span_singleton p.rep_ne_zero]
    rw [hsub, hdim] at hsum; omega
  let _ : Fintype ↥(H \ {p}) := Fintype.ofFinite _
  let _ : Fintype (ℙ F4 (V ⧸ p.submodule)) := Fintype.ofFinite _
  have hbij : Function.Bijective π := (Fintype.bijective_iff_injective_and_card π).mpr ⟨hinj, by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
      Set.ncard_sdiff_singleton_of_mem hp, hH.2.1,
      Projectivization.card_of_finrank_two F4 (V ⧸ p.submodule) hdimQ, natCard_F4]⟩
  obtain ⟨⟨s, hs⟩, hsπ⟩ := hbij.2 (Projectivization.mk F4 (Submodule.Quotient.mk q.rep)
    (Submodule.Quotient.mk_eq_zero _ |>.not.mpr (hnot_sub hpq.symm)))
  rw [Projectivization.mk_eq_mk_iff'] at hsπ
  obtain ⟨a, ha⟩ := hsπ
  have hdiff : s.rep - a • q.rep ∈ p.submodule := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      ha, sub_self]
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hdiff
  obtain ⟨b, hb⟩ := hdiff
  have hcol : Projectivization.IsCollinear ({q, p, s} : Set (ℙ F4 V)) :=
    (isCollinear_triple_iff_mem_span hpq.symm).mpr ⟨a, b, by rw [hb]; abel⟩
  rcases mem_eq_or_eq_of_ortho_collinear hh hq hp_noniso (hH.1 hs.1) hpq.symm
      (hh.eq_iff.mpr hortho) hcol with rfl | rfl
  · exact hs.1
  · exact (hs.2 rfl).elim

/-- For any hyperoval partition `(H₀, H₁)`, vectors in `W` and `W̃` are never `h`-orthogonal. -/
theorem IsNonIsoHyperovalPartition.h_ne_zero_across [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    {u v : UnitaryVertex h} (hu : u ∈ partW h H₀) (hv : v ∈ partWtilde h H₁) :
    h u.val v.val ≠ 0 := fun h0 ↦
  Set.disjoint_left.mp hp.2.2.1 (mem_hyperoval_of_ortho hh hdim hp.1 hu (hp.2.1.1 hv)
    (by rw [UnitaryVertex.projPoint_def, UnitaryVertex.projPoint_def]
        exact (rep_h_eq_zero_iff_of_mk h u.ne_zero v.ne_zero).mpr h0)) hv

private lemma mem_of_ortho_selfPolar_basis {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {b : Module.Basis (Fin 3) F4 V} (hb_ortho : h.IsOrthoᵢ b)
    (hb_norm : ∀ i, h (b i) (b i) = 1) {i : Fin 3} {y : ℙ F4 V}
    (hy : y ∈ nonIsotropicPts h) (hortho : h (b i) y.rep = 0) :
    y = Projectivization.mk F4 (b 0) (b.ne_zero 0) ∨
      y = Projectivization.mk F4 (b 1) (b.ne_zero 1) ∨
      y = Projectivization.mk F4 (b 2) (b.ne_zero 2) := by
  let v := b.equivFun y.rep
  have hv1 : stdHermForm v v = 1 := by
    rw [hermitian_equiv_fin3_of_orthonormal_basis hb_ortho hb_norm, apply_rep_self_eq_one hh hy]
  have hvi : v i = 0 := by
    have he := hermitian_equiv_fin3_of_orthonormal_basis hb_ortho hb_norm (b i) y.rep
    rw [hortho, basis_equivFun_self, stdHermForm_apply, Finset.sum_eq_single i] at he
    · exact (by simpa [v] using he : v i = 0)
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  obtain ⟨j, c, hj⟩ := (stdHermForm_self_eq_one_iff v).mp hv1 |>.resolve_right fun hall ↦ hall i hvi
  have hy_rep : y.rep = (c : F4) • b j := by
    apply b.equivFun.injective; rw [map_smul, basis_equivFun_self]
    ext k; simp [v, hj, Pi.single_apply, smul_eq_mul]
  have hmk : y = Projectivization.mk F4 (b j) (b.ne_zero j) := by
    conv_lhs => rw [← Projectivization.mk_rep y]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨c, hy_rep.symm⟩
  fin_cases j <;> simp [hmk]

private lemma exists_selfPolarTriangle_with_first [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) (p₀ : ℙ F4 V) (hp₀ : p₀ ∈ nonIsotropicPts h) :
    ∃ b : Module.Basis (Fin 3) F4 V, b 0 = p₀.rep ∧ h.IsOrthoᵢ b ∧ (∀ i, h (b i) (b i) = 1) ∧
      IsSelfPolarTriangle h
        {Projectivization.mk F4 (b 0) (b.ne_zero 0),
         Projectivization.mk F4 (b 1) (b.ne_zero 1),
         Projectivization.mk F4 (b 2) (b.ne_zero 2)} := by
  obtain ⟨b, hb0, hb_ortho, hb_norm⟩ :=
    exists_orthonormal_basis_with_first hh hnd hdim (apply_rep_self_eq_one hh hp₀)
  refine ⟨b, hb0, hb_ortho, hb_norm, ?_⟩
  have hq_ne : ∀ {i j : Fin 3}, i ≠ j →
      Projectivization.mk F4 (b i) (b.ne_zero i) ≠ Projectivization.mk F4 (b j) (b.ne_zero j) := by
    intro i j hij heq
    have hrep := (rep_h_eq_zero_iff_of_mk h (b.ne_zero i) (b.ne_zero j)).mpr (hb_ortho hij)
    rw [heq, rep_h_eq_zero_iff_of_mk h (b.ne_zero j) (b.ne_zero j), hb_norm j] at hrep
    exact one_ne_zero hrep
  refine ⟨?_, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl) <;>
      rw [mem_nonIsotropicPts, isIsotropicProj_mk, hb_norm] <;> exact one_ne_zero
  · rw [Set.ncard_insert_of_notMem (by
      simp [hq_ne (by decide : (0 : Fin 3) ≠ 1), hq_ne (by decide : (0 : Fin 3) ≠ 2)]),
      Set.ncard_pair (hq_ne (by decide : (1 : Fin 3) ≠ 2))]
  · intro x hx y hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact (rep_h_eq_zero_iff_of_mk h (b.ne_zero 0) (b.ne_zero 1)).mpr (hb_ortho (by decide))
    · exact (rep_h_eq_zero_iff_of_mk h (b.ne_zero 0) (b.ne_zero 2)).mpr (hb_ortho (by decide))
    · exact (rep_h_eq_zero_iff_of_mk h (b.ne_zero 1) (b.ne_zero 0)).mpr (hb_ortho (by decide))
    · exact (hxy rfl).elim
    · exact (rep_h_eq_zero_iff_of_mk h (b.ne_zero 1) (b.ne_zero 2)).mpr (hb_ortho (by decide))
    · exact (rep_h_eq_zero_iff_of_mk h (b.ne_zero 2) (b.ne_zero 0)).mpr (hb_ortho (by decide))
    · exact (rep_h_eq_zero_iff_of_mk h (b.ne_zero 2) (b.ne_zero 1)).mpr (hb_ortho (by decide))
    · exact (hxy rfl).elim

/-- Every hyperoval in `nonIsotropicPts h` is the disjoint union of two self-polar triangles. -/
theorem IsHyperovalInNonIso.eq_union_two_selfPolarTriangles [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) {H : Set (ℙ F4 V)} (hH : IsHyperovalInNonIso h H) :
    ∃ T₀ T₁, IsSelfPolarTriangle h T₀ ∧ IsSelfPolarTriangle h T₁ ∧
      Disjoint T₀ T₁ ∧ H = T₀ ∪ T₁ := by
  have : Finite V := Module.finite_of_finite F4
  have : Finite (ℙ F4 V) := Projectivization.finite_of_finite F4 V
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hH.2.1]; decide)
  obtain ⟨b₀, hb0_eq, hb₀_ortho, hb₀_norm, hT₀⟩ :=
    exists_selfPolarTriangle_with_first hh hnd hdim p₀ (hH.1 hp₀)
  let T₀ : Set (ℙ F4 V) :=
    {Projectivization.mk F4 (b₀ 0) (b₀.ne_zero 0),
     Projectivization.mk F4 (b₀ 1) (b₀.ne_zero 1),
     Projectivization.mk F4 (b₀ 2) (b₀.ne_zero 2)}
  have hp₀_eq : p₀ = Projectivization.mk F4 (b₀ 0) (b₀.ne_zero 0) := by
    conv_lhs => rw [← Projectivization.mk_rep p₀]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨1, by rw [one_smul, hb0_eq]⟩
  have hT₀_sub : T₀ ⊆ H := by
    rintro p (rfl | rfl | rfl)
    · rwa [← hp₀_eq]
    · have h01 : h (b₀ 0) (b₀ 1) = 0 := hb₀_ortho (by decide)
      rw [hb0_eq] at h01
      exact mem_hyperoval_of_ortho hh hdim hH hp₀ (hT₀.1 (by simp))
        (by rw [← mkScale_smul (b₀.ne_zero 1), map_smul, smul_eq_mul, h01, mul_zero])
    · have h02 : h (b₀ 0) (b₀ 2) = 0 := hb₀_ortho (by decide)
      rw [hb0_eq] at h02
      exact mem_hyperoval_of_ortho hh hdim hH hp₀ (hT₀.1 (by simp))
        (by rw [← mkScale_smul (b₀.ne_zero 2), map_smul, smul_eq_mul, h02, mul_zero])
  have hdiff_card : (H \ T₀).ncard = 3 := by
    rw [Set.ncard_sdiff hT₀_sub (Set.toFinite _), hH.2.1, hT₀.2.1]
  obtain ⟨q₀, hq₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdiff_card]; decide)
  obtain ⟨b₁, hb1_eq, hb₁_ortho, hb₁_norm, hT₁⟩ :=
    exists_selfPolarTriangle_with_first hh hnd hdim q₀ (hH.1 hq₀.1)
  let T₁ : Set (ℙ F4 V) :=
    {Projectivization.mk F4 (b₁ 0) (b₁.ne_zero 0),
     Projectivization.mk F4 (b₁ 1) (b₁.ne_zero 1),
     Projectivization.mk F4 (b₁ 2) (b₁.ne_zero 2)}
  have hq₀_eq : q₀ = Projectivization.mk F4 (b₁ 0) (b₁.ne_zero 0) := by
    conv_lhs => rw [← Projectivization.mk_rep q₀]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨1, by rw [one_smul, hb1_eq]⟩
  have hT₁_sub : T₁ ⊆ H := by
    rintro p (rfl | rfl | rfl)
    · simpa [← hq₀_eq] using hq₀.1
    · have h01 : h (b₁ 0) (b₁ 1) = 0 := hb₁_ortho (by decide)
      rw [hb1_eq] at h01
      exact mem_hyperoval_of_ortho hh hdim hH hq₀.1 (hT₁.1 (by simp))
        (by rw [← mkScale_smul (b₁.ne_zero 1), map_smul, smul_eq_mul, h01, mul_zero])
    · have h02 : h (b₁ 0) (b₁ 2) = 0 := hb₁_ortho (by decide)
      rw [hb1_eq] at h02
      exact mem_hyperoval_of_ortho hh hdim hH hq₀.1 (hT₁.1 (by simp))
        (by rw [← mkScale_smul (b₁.ne_zero 2), map_smul, smul_eq_mul, h02, mul_zero])
  have hdisj : Disjoint T₀ T₁ := Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
    have hT₁_in_T₀ : T₁ ⊆ T₀ := fun y hy1 ↦ by
      by_cases hyx : y = x
      · rwa [hyx]
      · have hortho : h x.rep y.rep = 0 := hT₁.2.2 hx1 hy1 (Ne.symm hyx)
        have hx_case : ∃ i : Fin 3, x = Projectivization.mk F4 (b₀ i) (b₀.ne_zero i) := by
          rcases hx0 with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
        obtain ⟨i, rfl⟩ := hx_case
        have hbi : h (b₀ i) y.rep = 0 := by
          rw [← mkScale_smul (b₀.ne_zero i), map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
            mul_eq_zero] at hortho
          exact hortho.resolve_left fun hz ↦
            (mkScale (b₀.ne_zero i)).ne_zero (σF4.injective (hz.trans (map_zero σF4).symm))
        exact mem_of_ortho_selfPolar_basis hh hb₀_ortho hb₀_norm (hT₁.1 hy1) hbi
    have hT₁_eq := Set.eq_of_subset_of_ncard_le hT₁_in_T₀ (by rw [hT₀.2.1, hT₁.2.1])
      (Set.toFinite _)
    exact hq₀.2 (hT₁_eq ▸ hq₀_eq ▸ by simp [T₁])
  refine ⟨T₀, T₁, hT₀, hT₁, hdisj, (Set.eq_of_subset_of_ncard_le (Set.union_subset hT₀_sub hT₁_sub)
    ?_ (Set.toFinite _)).symm⟩
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT₀.2.1, hT₁.2.1, hH.2.1]

private noncomputable def diagUnitEquiv (d : Fin 3 → F4ˣ) : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4) where
  toFun x i := (d i : F4) * x i
  invFun y i := ((d i)⁻¹ : F4ˣ) * y i
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [smul_eq_mul]; ring

private lemma stdHermForm_diagUnitEquiv (d : Fin 3 → F4ˣ) (x y : Fin 3 → F4) :
    stdHermForm (diagUnitEquiv d x) (diagUnitEquiv d y) = stdHermForm x y := by
  simp only [stdHermForm_apply, diagUnitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  calc σF4 (d i : F4) * σF4 (x i) * ((d i : F4) * y i)
      = (σF4 (d i : F4) * (d i : F4)) * (σF4 (x i) * y i) := by ring
    _ = σF4 (x i) * y i := by rw [σF4_mul_self_eq_one (d i).ne_zero, one_mul]

/-- For any hyperoval partition `(H₀, H₁)`, there is an isometry `e : V ≃ₗ[F4] (Fin 3 → F4)`
such that `x ∈ partW h H₀ ↔ e x.val 0 * e x.val 1 * e x.val 2 ∈ {0, 1}`. -/
theorem exists_hermitian_equiv_fin3_of_partition [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    ∃ e : V ≃ₗ[F4] (Fin 3 → F4),
      (∀ x y, stdHermForm (e x) (e y) = h x y) ∧
      ∀ x : UnitaryVertex h, x.projPoint ∈ H₀ ↔
        (e x.val 0) * (e x.val 1) * (e x.val 2) = 0 ∨
          (e x.val 0) * (e x.val 1) * (e x.val 2) = 1 := by
  obtain ⟨T₀, T₁, hT₀, hT₁, hdisj, hH₀⟩ :=
    IsHyperovalInNonIso.eq_union_two_selfPolarTriangles hh hnd hdim hp.1
  obtain ⟨p₀, p₁, p₂, hp01, hp02, hp12, hT₀_eq⟩ := Set.ncard_eq_three.mp hT₀.2.1
  let pVec : Fin 3 → ℙ F4 V := ![p₀, p₁, p₂]
  let bVec : Fin 3 → V := fun i ↦ (pVec i).rep
  have hp_mem : ∀ i : Fin 3, pVec i ∈ T₀ := fun i ↦ by rw [hT₀_eq]; fin_cases i <;> simp [pVec]
  have hp_ne : ∀ {i j : Fin 3}, i ≠ j → pVec i ≠ pVec j := fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pVec, Ne.symm]
  have hb_ortho : h.IsOrthoᵢ bVec := fun i j hij ↦ hT₀.2.2 (hp_mem i) (hp_mem j) (hp_ne hij)
  have hb_norm : ∀ i, h (bVec i) (bVec i) = 1 := fun i ↦
    apply_rep_self_eq_one hh (hT₀.1 (hp_mem i))
  let b₀ : Module.Basis (Fin 3) F4 V := basisOfLinearIndependentOfCardEqFinrank
    (LinearMap.linearIndependent_of_isOrthoᵢ hb_ortho fun i ↦ by rw [hb_norm i]; exact one_ne_zero)
    (by simp [hdim])
  have hb₀_coe : ∀ i, b₀ i = bVec i := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let e₀ := b₀.equivFun
  have he₀ : ∀ x y, stdHermForm (e₀ x) (e₀ y) = h x y :=
    hermitian_equiv_fin3_of_orthonormal_basis (fun {i j} hij ↦ by
      change h (b₀ i) (b₀ j) = 0; rw [hb₀_coe, hb₀_coe]; exact hb_ortho hij)
      fun i ↦ by rw [hb₀_coe]; exact hb_norm i
  obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hT₁_eq⟩ := Set.ncard_eq_three.mp hT₁.2.1
  let v := e₀ q₀.rep
  have hq₀_in : q₀ ∈ T₁ := by rw [hT₁_eq]; simp
  have hv_ne : ∀ i : Fin 3, v i ≠ 0 := by
    by_contra hnot
    have hv1 : stdHermForm v v = 1 := by rw [he₀, apply_rep_self_eq_one hh (hT₁.1 hq₀_in)]
    obtain ⟨i, c, hi⟩ := (stdHermForm_self_eq_one_iff v).mp hv1 |>.resolve_right hnot
    have hq_rep : q₀.rep = (c : F4) • b₀ i := by
      apply e₀.injective; rw [map_smul, basis_equivFun_self]
      ext k; simp [v, hi, Pi.single_apply, smul_eq_mul]
    have hq_eq : q₀ = pVec i := by
      conv_lhs => rw [← Projectivization.mk_rep q₀]
      conv_rhs => rw [← Projectivization.mk_rep (pVec i)]
      rw [hb₀_coe] at hq_rep
      exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨c, hq_rep.symm⟩
    exact Set.disjoint_left.mp hdisj (hq_eq ▸ hp_mem i) hq₀_in
  let d : Fin 3 → F4ˣ := fun i ↦ (Units.mk0 (v i) (hv_ne i))⁻¹
  let e : V ≃ₗ[F4] (Fin 3 → F4) := e₀.trans (diagUnitEquiv d)
  have he : ∀ x y, stdHermForm (e x) (e y) = h x y := fun x y ↦ by
    simp only [e, LinearEquiv.trans_apply, stdHermForm_diagUnitEquiv, he₀]
  have heq₀ : e q₀.rep = ![1, 1, 1] := by
    ext i
    have hmul : (v i)⁻¹ * e₀ q₀.rep i = 1 := inv_mul_cancel₀ (hv_ne i)
    simp only [e, LinearEquiv.trans_apply, diagUnitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, d, Units.val_inv_eq_inv_val, Units.val_mk0, hmul]
    fin_cases i <;> rfl
  let f : ℙ F4 V → ℙ F4 (Fin 3 → F4) := Projectivization.map e.toLinearMap e.injective
  have hf_inj : Function.Injective f := Projectivization.map_injective e.toLinearMap e.injective
  let r₀ := Projectivization.mk F4 ![1, 1, 1] (hne1 1 1)
  let r₁ := Projectivization.mk F4 ![1, ωF4, ωF4 + 1] (hne1 _ _)
  let r₂ := Projectivization.mk F4 ![1, ωF4 + 1, ωF4] (hne1 _ _)
  have hf_T₀ : ∀ i : Fin 3, f (pVec i) = Projectivization.mk F4 (Pi.single i 1)
      (hsingle_ne i) := fun i ↦ by
    conv_lhs => rw [← Projectivization.mk_rep (pVec i)]
    simp only [f, Projectivization.map_mk, LinearEquiv.coe_coe]
    have hep : e (pVec i).rep = (d i : F4) • Pi.single i (1 : F4) := by
      have hk : e₀ (pVec i).rep = Pi.single i (1 : F4) := by
        simpa [e₀, hb₀_coe] using basis_equivFun_self b₀ i
      ext k
      simp only [e, LinearEquiv.trans_apply, diagUnitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, hk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hki <;> simp [hki]
    exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨d i, hep.symm⟩
  have hq_sub : ∀ {q : ℙ F4 V}, q ∈ T₁ → q ≠ q₀ → f q = r₁ ∨ f q = r₂ := by
    intro q hqT hqq₀
    let w := e q.rep
    have hw1 : stdHermForm w w = 1 := by rw [he, apply_rep_self_eq_one hh (hT₁.1 hqT)]
    have hw_ne : ∀ i : Fin 3, w i ≠ 0 := by
      by_contra hnot
      obtain ⟨i, c, hi⟩ := (stdHermForm_self_eq_one_iff w).mp hw1 |>.resolve_right hnot
      have hfq_eq : f q = f (pVec i) := by
        rw [hf_T₀ i]; conv_lhs => rw [← Projectivization.mk_rep q]
        simp only [f, Projectivization.map_mk, LinearEquiv.coe_coe]
        exact (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨c, by
          ext k
          simp [w, hi, Pi.single_apply, smul_eq_mul]⟩
      exact Set.disjoint_left.mp hdisj (hf_inj hfq_eq ▸ hp_mem i) hqT
    have hortho : w 0 + w 1 + w 2 = 0 := by
      have hq0 := hT₁.2.2 hq₀_in hqT hqq₀.symm
      change h q₀.rep q.rep = 0 at hq0
      rw [← he q₀.rep q.rep, heq₀, stdHermForm_apply, Fin.sum_univ_three] at hq0
      simpa [w, add_assoc] using hq0
    let a := (w 0)⁻¹ * w 1; let b := (w 0)⁻¹ * w 2
    have hab : 1 + a + b = 0 := by
      calc 1 + a + b
          = (w 0)⁻¹ * (w 0 + w 1 + w 2) := by rw [mul_add, mul_add, inv_mul_cancel₀ (hw_ne 0)]
        _ = 0 := by rw [hortho, mul_zero]
    have hfq_mk : f q = Projectivization.mk F4 ![1, a, b] (hne1 a b) := by
      conv_lhs => rw [← Projectivization.mk_rep q]
      simp only [f, Projectivization.map_mk, LinearEquiv.coe_coe]
      refine (Projectivization.mk_eq_mk_iff' F4 _ _ _ _).mpr ⟨Units.mk0 (w 0) (hw_ne 0), ?_⟩
      ext i; fin_cases i <;> simp [a, b, w, smul_eq_mul, mul_inv_cancel_left₀ (hw_ne 0)]
    rcases mem_F4_cases a with ha | ha | ha | ha
    · exact (mul_ne_zero (inv_ne_zero (hw_ne 0)) (hw_ne 1) ha).elim
    · rw [ha, add_self_F4, zero_add] at hab
      exact (mul_ne_zero (inv_ne_zero (hw_ne 0)) (hw_ne 2) hab).elim
    · left
      have hb : b = ωF4 + 1 := by
        rw [ha] at hab
        calc b = (1 + ωF4 + b) + (ωF4 + 1) := by
              rw [add_comm (1 + ωF4) b, add_assoc, add_comm 1 ωF4, add_self_F4, add_zero]
          _ = ωF4 + 1 := by rw [hab, zero_add]
      rw [hfq_mk, ha, hb]
    · right
      have hb : b = ωF4 := by
        rw [ha] at hab
        have h1w : (1 : F4) + (ωF4 + 1) = ωF4 := by
          rw [add_comm (1 : F4) (ωF4 + 1), add_assoc, add_self_F4, add_zero]
        rw [h1w] at hab
        calc b = (ωF4 + b) + ωF4 := by rw [add_comm ωF4 b, add_assoc, add_self_F4, add_zero]
          _ = ωF4 := by rw [hab, zero_add]
      rw [hfq_mk, ha, hb]
  have hfq₀ : f q₀ = r₀ := by
    conv_lhs => rw [← Projectivization.mk_rep q₀]
    simp only [f, Projectivization.map_mk, LinearEquiv.coe_coe, heq₀]; rfl
  have hf_img : f '' H₀ = stdT₀ ∪ stdT 1 := by
    have hT₀_img : f '' T₀ = stdT₀ := by
      ext z; simp only [Set.mem_image, hT₀_eq, stdT₀, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (by simpa [pVec] using hf_T₀ 0)
        · exact Or.inr (Or.inl (by simpa [pVec] using hf_T₀ 1))
        · exact Or.inr (Or.inr (by simpa [pVec] using hf_T₀ 2))
      · rintro (rfl | rfl | rfl)
        · exact ⟨pVec 0, Or.inl rfl, hf_T₀ 0⟩
        · exact ⟨pVec 1, Or.inr (Or.inl rfl), hf_T₀ 1⟩
        · exact ⟨pVec 2, Or.inr (Or.inr rfl), hf_T₀ 2⟩
    have hT₁_img : f '' T₁ = stdT 1 := by
      have hsub1 : f '' T₁ ⊆ stdT 1 := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hT₁_eq] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hfq₀]; exact Or.inl (by simp [r₀])
        · rcases hq_sub (by rw [hT₁_eq]; simp) hq01.symm with h | h <;> rw [h]
          · exact Or.inr (Or.inl (by simp [r₁]))
          · exact Or.inr (Or.inr (by simp [r₂]))
        · rcases hq_sub (by rw [hT₁_eq]; simp) hq02.symm with h | h <;> rw [h]
          · exact Or.inr (Or.inl (by simp [r₁]))
          · exact Or.inr (Or.inr (by simp [r₂]))
      refine Set.eq_of_subset_of_ncard_le hsub1 ?_ (Set.toFinite _)
      rw [Set.ncard_image_of_injective T₁ hf_inj, hT₁.2.1, (isSelfPolarTriangle_stdT 1).2.1]
    rw [hH₀, Set.image_union, hT₀_img, hT₁_img]
  refine ⟨e, he, fun x ↦ ?_⟩
  have hx_ne : e x.val ≠ 0 := by simpa using e.injective.ne x.ne_zero
  have hfx : f x.projPoint = Projectivization.mk F4 (e x.val) hx_ne := by
    dsimp only [f]; rw [UnitaryVertex.projPoint_def, Projectivization.map_mk]; rfl
  let y : UnitaryVertex stdHermForm := ⟨e x.val, by rw [he, x.norm_eq_one]⟩
  have hy_eq : f x.projPoint = y.projPoint := hfx.trans (UnitaryVertex.projPoint_def y).symm
  rw [← hf_inj.mem_set_image, hf_img, hy_eq, ← mem_partW, mem_stdPartW_iff]

end ProjectiveAndHyperoval

end Papers.arxiv_2601_12235
