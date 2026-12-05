module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import PaperLib.Algebra.VectorLattice.Archimedean
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Kakutani's AM-Space Representation Theorem and Principal Order Ideals

Formalization of the principal-order-ideal construction, completeness under norm-completeness or
Dedekind completeness, AM-characters, norm attainment via maximal order ideals, and the Kakutani
AM-space representation theorem (`A ≃ₗᵢ[ℝ] C(AMCharacter A e, ℝ)`) for AM-spaces with unit and
principal order ideals.

## Main declarations

- **Principal order ideals (`VectorLattice.PrincipalIdeal`)**:
  `VectorLattice.PrincipalIdeal`, `VectorLattice.PrincipalIdeal.unit`,
  `VectorLattice.PrincipalIdeal.instAddCommGroup`, `VectorLattice.PrincipalIdeal.instModuleReal`,
  `VectorLattice.PrincipalIdeal.instLattice`,
  `VectorLattice.PrincipalIdeal.instIsOrderedAddMonoid`,
  `VectorLattice.PrincipalIdeal.instPosSMulMono`,
  `VectorLattice.PrincipalIdeal.instSeminormedAddCommGroup`,
  `VectorLattice.PrincipalIdeal.instNormedAddCommGroup`,
  `VectorLattice.PrincipalIdeal.instNormedSpace`,
  `VectorLattice.PrincipalIdeal.instHasSolidNorm`,
  `VectorLattice.PrincipalIdeal.instHasAMNorm`,
  `VectorLattice.PrincipalIdeal.abs_val_le_norm_smul`,
  `VectorLattice.PrincipalIdeal.norm_unit`.
- **Completeness of principal ideals**:
  `VectorLattice.instIsArchimedeanLatticeGroup_of_hasSolidNorm`,
  `VectorLattice.completeSpace_principalIdeal_of_completeSpace`,
  `VectorLattice.instIsArchimedeanLatticeGroup_of_conditionallyComplete`,
  `VectorLattice.completeSpace_principalIdeal_of_conditionallyComplete`.
- **AM-characters and Kakutani representation (`BanachLattice`)**:
  `BanachLattice.AMCharacter`, `BanachLattice.AMCharacter.instTopologicalSpace`,
  `BanachLattice.AMCharacter.instT2Space`, `BanachLattice.AMCharacter.compactSpace_of_unit`,
  `BanachLattice.AMCharacter.exists_apply_eq_one`,
  `BanachLattice.AMCharacter.nonempty_of_unit`,
  `BanachLattice.AMCharacter.exists_abs_apply_eq_norm`,
  `BanachLattice.hasAMNorm_of_unit`,
  `BanachLattice.gelfandMap`, `BanachLattice.norm_gelfandMap`,
  `BanachLattice.isometry_gelfandMap`, `BanachLattice.surjective_gelfandMap`,
  `BanachLattice.kakutaniAMEquiv`, `BanachLattice.kakutaniAMEquiv_unit`,
  `BanachLattice.kakutaniAMEquiv_map_sup`, `BanachLattice.kakutaniAMEquiv_map_inf`,
  `BanachLattice.principalIdealEquivContinuousMap`,
  `BanachLattice.principalIdealEquivContinuousMap_of_completeSpace`,
  `BanachLattice.principalIdealEquivContinuousMap_of_conditionallyComplete`.

## Source correspondence

Specification: `main.tex` (`arXiv:2608.07388`, 2026-08-20):
- `\label{sec:overview}` (`BanLat/Substructures/Ideal.lean`, `BanLat/AMSpace/Basic.lean`,
  `BanLat/AMSpace/Maximal.lean`, `BanLat/AMSpace/Characters.lean`, `BanLat/AMSpace/Kakutani.lean`):
  `VectorLattice.PrincipalIdeal`, `BanachLattice.AMCharacter`,
  `BanachLattice.AMCharacter.exists_apply_eq_one`, `BanachLattice.kakutaniAMEquiv`,
  `BanachLattice.principalIdealEquivContinuousMap`.
- `\label{sec:wickstead}` (`\label{cor:main}`) and `\label{sec:insights}` (`\label{def:arch2}`):
  `VectorLattice.instIsArchimedeanLatticeGroup_of_conditionallyComplete`,
  `VectorLattice.completeSpace_principalIdeal_of_conditionallyComplete`,
  `BanachLattice.principalIdealEquivContinuousMap_of_conditionallyComplete`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2608_07388

namespace VectorLattice

/-! ### 1. Principal Order Ideals and Their Gauge AM-Norm -/

private lemma abs_sup_le_sup_abs {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] (x y : X) : |x ⊔ y| ≤ |x| ⊔ |y| := by
  refine sup_le ?_ ?_
  · exact sup_le ((le_abs_self x).trans le_sup_left) ((le_abs_self y).trans le_sup_right)
  · rw [neg_sup]
    exact inf_le_left.trans ((neg_le_abs x).trans le_sup_left)

private lemma abs_inf_le_sup_abs {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] (x y : X) : |x ⊓ y| ≤ |x| ⊔ |y| := by
  refine sup_le ?_ ?_
  · exact inf_le_left.trans ((le_abs_self x).trans le_sup_left)
  · rw [neg_inf]
    exact sup_le ((neg_le_abs x).trans le_sup_left) ((neg_le_abs y).trans le_sup_right)

private lemma smul_le_smul_of_nonneg_right' {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {r s : ℝ} {u : X}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u := by
  have h := smul_nonneg (sub_nonneg.mpr hrs) hu
  rwa [sub_smul, sub_nonneg] at h

/-- The principal order ideal generated by a nonnegative element `u : X` in a real vector lattice,
consisting of all `x : X` satisfying `|x| ≤ c • u` for some `c ≥ 0`. -/
def PrincipalIdeal (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X]
    (u : X) (_hu : 0 ≤ u) : Type _ :=
  {x : X // ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • u}

namespace PrincipalIdeal

section AlgebraicAndOrder

variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] {u : X} {hu : 0 ≤ u}

/-- Extensionality for elements of `PrincipalIdeal X u hu`. -/
@[ext] theorem ext {x y : PrincipalIdeal X u hu} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Membership characterization for `PrincipalIdeal X u hu`. -/
theorem mem_iff {x : X} : (∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • u) ↔
    ∃ y : PrincipalIdeal X u hu, y.1 = x :=
  ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

variable [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

instance instAddCommGroup : AddCommGroup (PrincipalIdeal X u hu) where
  zero := ⟨0, 0, le_rfl, by simp⟩
  add x y := ⟨x.1 + y.1, by
    obtain ⟨c₁, hc₁, hcx⟩ := x.2
    obtain ⟨c₂, hc₂, hcy⟩ := y.2
    refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, ?_⟩
    rw [add_smul]
    exact (abs_add_le x.1 y.1).trans (add_le_add hcx hcy)⟩
  neg x := ⟨-x.1, by
    obtain ⟨c, hc, hcx⟩ := x.2
    exact ⟨c, hc, by simpa [abs_neg] using hcx⟩⟩
  sub x y := ⟨x.1 - y.1, by
    obtain ⟨c₁, hc₁, hcx⟩ := x.2
    obtain ⟨c₂, hc₂, hcy⟩ := y.2
    refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, ?_⟩
    rw [add_smul, sub_eq_add_neg]
    exact (abs_add_le x.1 (-y.1)).trans (add_le_add hcx (by simpa [abs_neg] using hcy))⟩
  nsmul n x := ⟨n • x.1, by
    obtain ⟨c, hc, hcx⟩ := x.2
    refine ⟨(n : ℝ) * c, mul_nonneg (Nat.cast_nonneg n) hc, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, VectorLattice.abs_smul, abs_of_nonneg (Nat.cast_nonneg n),
      mul_smul]
    exact smul_le_smul_of_nonneg_left hcx (Nat.cast_nonneg n)⟩
  zsmul z x := ⟨z • x.1, by
    obtain ⟨c, hc, hcx⟩ := x.2
    refine ⟨|(z : ℝ)| * c, mul_nonneg (abs_nonneg _) hc, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, VectorLattice.abs_smul, mul_smul]
    exact smul_le_smul_of_nonneg_left hcx (abs_nonneg _)⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Canonical additive inclusion `PrincipalIdeal X u hu →+ X`. -/
def valAddMonoidHom : PrincipalIdeal X u hu →+ X where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl

instance instModuleReal : Module ℝ (PrincipalIdeal X u hu) where
  smul r x := ⟨r • x.1, by
    obtain ⟨c, hc, hcx⟩ := x.2
    refine ⟨|r| * c, mul_nonneg (abs_nonneg r) hc, ?_⟩
    rw [VectorLattice.abs_smul, mul_smul]
    exact smul_le_smul_of_nonneg_left hcx (abs_nonneg r)⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance instLattice : Lattice (PrincipalIdeal X u hu) where
  le x y := x.1 ≤ y.1
  lt x y := x.1 < y.1
  sup x y := ⟨x.1 ⊔ y.1, by
    obtain ⟨c₁, hc₁, hcx⟩ := x.2
    obtain ⟨c₂, _, hcy⟩ := y.2
    refine ⟨max c₁ c₂, le_max_of_le_left hc₁, (abs_sup_le_sup_abs x.1 y.1).trans (sup_le ?_ ?_)⟩
    · exact hcx.trans (smul_le_smul_of_nonneg_right' (le_max_left c₁ c₂) hu)
    · exact hcy.trans (smul_le_smul_of_nonneg_right' (le_max_right c₁ c₂) hu)⟩
  inf x y := ⟨x.1 ⊓ y.1, by
    obtain ⟨c₁, hc₁, hcx⟩ := x.2
    obtain ⟨c₂, _, hcy⟩ := y.2
    refine ⟨max c₁ c₂, le_max_of_le_left hc₁, (abs_inf_le_sup_abs x.1 y.1).trans (sup_le ?_ ?_)⟩
    · exact hcx.trans (smul_le_smul_of_nonneg_right' (le_max_left c₁ c₂) hu)
    · exact hcy.trans (smul_le_smul_of_nonneg_right' (le_max_right c₁ c₂) hu)⟩
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (PrincipalIdeal X u hu) where
  add_le_add_left _ _ h c := add_le_add_left (show (_ : X) ≤ _ from h) c.1

instance instPosSMulMono : PosSMulMono ℝ (PrincipalIdeal X u hu) where
  smul_le_smul_of_nonneg_left _ hr _ _ h :=
    smul_le_smul_of_nonneg_left (β := X) h hr

@[simp] theorem val_sup (x y : PrincipalIdeal X u hu) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl
@[simp] theorem val_inf (x y : PrincipalIdeal X u hu) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl
@[simp] theorem val_abs (x : PrincipalIdeal X u hu) : |x|.1 = |x.1| := rfl
@[simp] theorem val_posPart (x : PrincipalIdeal X u hu) : x⁺.1 = x.1⁺ := rfl
@[simp] theorem val_negPart (x : PrincipalIdeal X u hu) : x⁻.1 = x.1⁻ := rfl
@[simp] theorem le_iff {x y : PrincipalIdeal X u hu} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
@[simp] theorem lt_iff {x y : PrincipalIdeal X u hu} : x < y ↔ x.1 < y.1 := Iff.rfl
theorem nonneg_iff {x : PrincipalIdeal X u hu} : 0 ≤ x ↔ 0 ≤ x.1 := Iff.rfl

/-- The canonical strong order unit `u` inside `PrincipalIdeal X u hu`. -/
def unit : PrincipalIdeal X u hu := ⟨u, 1, zero_le_one, by rw [one_smul, abs_of_nonneg hu]⟩

theorem unit_nonneg : (0 : PrincipalIdeal X u hu) ≤ unit := nonneg_iff.mpr hu

theorem unit_pos (hu0 : u ≠ 0) : (0 : PrincipalIdeal X u hu) < unit :=
  lt_of_le_of_ne (nonneg_iff.mpr hu) fun h ↦ hu0 (congrArg Subtype.val h).symm

end AlgebraicAndOrder

section AlgebraicSimp

variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {u : X} {hu : 0 ≤ u}

@[simp] theorem val_zero : (0 : PrincipalIdeal X u hu).1 = 0 := rfl
@[simp] theorem val_add (x y : PrincipalIdeal X u hu) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem val_neg (x : PrincipalIdeal X u hu) : (-x).1 = -x.1 := rfl
@[simp] theorem val_sub (x y : PrincipalIdeal X u hu) : (x - y).1 = x.1 - y.1 := rfl
@[simp] theorem val_smul (r : ℝ) (x : PrincipalIdeal X u hu) : (r • x).1 = r • x.1 := rfl
@[simp] theorem val_nsmul (n : ℕ) (x : PrincipalIdeal X u hu) : (n • x).1 = n • x.1 := rfl
@[simp] theorem val_zsmul (z : ℤ) (x : PrincipalIdeal X u hu) : (z • x).1 = z • x.1 := rfl
omit [PosSMulMono ℝ X] in
@[simp] theorem val_unit : (unit (hu := hu)).1 = u := rfl

end AlgebraicSimp

section GaugeNorm

variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] {u : X} {hu : 0 ≤ u}

/-- The gauge set `{c : ℝ | 0 ≤ c ∧ |x.1| ≤ c • u}` defining the gauge norm on
`PrincipalIdeal X u hu`. -/
def gaugeSet (x : PrincipalIdeal X u hu) : Set ℝ := {c : ℝ | 0 ≤ c ∧ |x.1| ≤ c • u}

theorem gaugeSet_def (x : PrincipalIdeal X u hu) :
    gaugeSet x = {c : ℝ | 0 ≤ c ∧ |x.1| ≤ c • u} := rfl

@[simp] theorem mem_gaugeSet_iff {x : PrincipalIdeal X u hu} {c : ℝ} :
    c ∈ gaugeSet x ↔ 0 ≤ c ∧ |x.1| ≤ c • u := Iff.rfl

theorem gaugeSet_nonempty (x : PrincipalIdeal X u hu) : (gaugeSet x).Nonempty := x.2

theorem bddBelow_gaugeSet (x : PrincipalIdeal X u hu) : BddBelow (gaugeSet x) :=
  ⟨0, fun _ hc ↦ hc.1⟩

variable [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- The gauge `AddGroupSeminorm` on `PrincipalIdeal X u hu`. -/
noncomputable def gaugeSeminorm : AddGroupSeminorm (PrincipalIdeal X u hu) where
  toFun x := sInf (gaugeSet x)
  map_zero' := le_antisymm (csInf_le (bddBelow_gaugeSet 0) ⟨le_rfl, by simp⟩)
    (le_csInf (gaugeSet_nonempty 0) fun _ hc ↦ hc.1)
  add_le' x y := by
    have hadd : ∀ c₁ ∈ gaugeSet x, ∀ c₂ ∈ gaugeSet y,
        sInf (gaugeSet (x + y)) ≤ c₁ + c₂ := fun c₁ hc₁ c₂ hc₂ ↦ by
      refine csInf_le (bddBelow_gaugeSet (x + y)) ⟨add_nonneg hc₁.1 hc₂.1, ?_⟩
      rw [val_add, add_smul]
      exact (abs_add_le x.1 y.1).trans (add_le_add hc₁.2 hc₂.2)
    have h1 : ∀ c₂ ∈ gaugeSet y, sInf (gaugeSet (x + y)) - c₂ ≤ sInf (gaugeSet x) :=
      fun c₂ hc₂ ↦ le_csInf (gaugeSet_nonempty x) fun c₁ hc₁ ↦
        sub_le_iff_le_add.mpr (hadd c₁ hc₁ c₂ hc₂)
    have h2 : sInf (gaugeSet (x + y)) - sInf (gaugeSet x) ≤ sInf (gaugeSet y) :=
      le_csInf (gaugeSet_nonempty y) fun c₂ hc₂ ↦ sub_le_comm.mp (h1 c₂ hc₂)
    exact sub_le_iff_le_add'.mp h2
  neg' x := by
    congr 1; ext c; simp [gaugeSet, abs_neg]

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (PrincipalIdeal X u hu) :=
  AddGroupSeminorm.toSeminormedAddCommGroup gaugeSeminorm

/-- Definitional characterization of the gauge norm on `PrincipalIdeal X u hu`. -/
theorem norm_def (x : PrincipalIdeal X u hu) :
    ‖x‖ = sInf {c : ℝ | 0 ≤ c ∧ |x.1| ≤ c • u} := rfl

theorem norm_le_of_abs_le {x : PrincipalIdeal X u hu} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : |x.1| ≤ c • u) : ‖x‖ ≤ c :=
  csInf_le (bddBelow_gaugeSet x) ⟨hc0, hc⟩

theorem norm_smul_eq (r : ℝ) (x : PrincipalIdeal X u hu) : ‖r • x‖ = ‖r‖ * ‖x‖ := by
  rw [Real.norm_eq_abs]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hpos : 0 < |r| := abs_pos.mpr hr
    refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hpos]
      refine le_csInf (gaugeSet_nonempty x) fun c hc ↦ ?_
      rw [inv_mul_le_iff₀ hpos]
      refine norm_le_of_abs_le (mul_nonneg hpos.le hc.1) ?_
      rw [val_smul, VectorLattice.abs_smul, mul_smul]
      exact smul_le_smul_of_nonneg_left hc.2 hpos.le
    · refine le_csInf (gaugeSet_nonempty (r • x)) fun c hc ↦ ?_
      rw [mul_comm, ← le_div_iff₀ hpos]
      refine norm_le_of_abs_le (div_nonneg hc.1 hpos.le) ?_
      have hscaled := smul_le_smul_of_nonneg_left hc.2 (inv_nonneg.mpr hpos.le)
      rw [val_smul, VectorLattice.abs_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
        smul_smul, inv_mul_eq_div] at hscaled
      exact hscaled

noncomputable instance instNormedSpace : NormedSpace ℝ (PrincipalIdeal X u hu) :=
  { instModuleReal with norm_smul_le := fun r x ↦ (norm_smul_eq r x).le }

/-- The gauge norm on `PrincipalIdeal X u hu` is always an abstract `M`-norm. -/
instance instHasAMNorm : HasAMNorm (PrincipalIdeal X u hu) where
  norm_sup_eq_max x y hx hy := by
    have hx1 : 0 ≤ x.1 := nonneg_iff.mp hx
    have hy1 : 0 ≤ y.1 := nonneg_iff.mp hy
    refine le_antisymm ?_ (max_le ?_ ?_)
    · by_contra hlt
      push Not at hlt
      have hmax_lt : max ‖x‖ ‖y‖ < ‖x ⊔ y‖ := hlt
      have hxlt : ‖x‖ < ‖x ⊔ y‖ := (le_max_left _ _).trans_lt hmax_lt
      have hylt : ‖y‖ < ‖x ⊔ y‖ := (le_max_right _ _).trans_lt hmax_lt
      obtain ⟨c₁, hc₁, hc₁_lt⟩ := exists_lt_of_csInf_lt (gaugeSet_nonempty x) hxlt
      obtain ⟨c₂, hc₂, hc₂_lt⟩ := exists_lt_of_csInf_lt (gaugeSet_nonempty y) hylt
      have hsup_le : ‖x ⊔ y‖ ≤ max c₁ c₂ := by
        refine norm_le_of_abs_le (le_max_of_le_left hc₁.1) ?_
        rw [val_sup, abs_of_nonneg (le_sup_of_le_left hx1)]
        rw [mem_gaugeSet_iff, abs_of_nonneg hx1] at hc₁
        rw [mem_gaugeSet_iff, abs_of_nonneg hy1] at hc₂
        exact sup_le (hc₁.2.trans (smul_le_smul_of_nonneg_right' (le_max_left c₁ c₂) hu))
          (hc₂.2.trans (smul_le_smul_of_nonneg_right' (le_max_right c₁ c₂) hu))
      exact (lt_of_le_of_lt hsup_le (max_lt hc₁_lt hc₂_lt)).false
    · refine le_csInf (gaugeSet_nonempty (x ⊔ y)) fun c hc ↦ norm_le_of_abs_le hc.1 ?_
      rw [mem_gaugeSet_iff, val_sup, abs_of_nonneg (le_sup_of_le_left hx1)] at hc
      rw [abs_of_nonneg hx1]
      exact le_sup_left.trans hc.2
    · refine le_csInf (gaugeSet_nonempty (x ⊔ y)) fun c hc ↦ norm_le_of_abs_le hc.1 ?_
      rw [mem_gaugeSet_iff, val_sup, abs_of_nonneg (le_sup_of_le_left hx1)] at hc
      rw [abs_of_nonneg hy1]
      exact le_sup_right.trans hc.2

/-- When `u ≠ 0`, the canonical unit `PrincipalIdeal.unit` has gauge norm `1`. -/
theorem norm_unit (hu0 : u ≠ 0) : ‖(unit (hu := hu))‖ = 1 := by
  refine le_antisymm (norm_le_of_abs_le zero_le_one (by simp [abs_of_nonneg hu])) ?_
  refine le_csInf (gaugeSet_nonempty (unit (hu := hu))) fun c hc ↦ ?_
  by_contra hlt
  push Not at hlt
  have hc_lt : c < 1 := hlt
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have hle : u ≤ c • u := by simpa [abs_of_nonneg hu] using hc.2
  have hsub : (1 - c) • u ≤ 0 := by
    rw [sub_smul, one_smul]
    exact sub_nonpos.mpr hle
  have hu_nonpos : u ≤ 0 := by
    have hs := smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr h1c_pos.le)
    simpa [h1c_pos.ne'] using hs
  exact hu0 (le_antisymm hu_nonpos hu)

section Archimedean

variable [IsArchimedeanLatticeGroup X]

/-- In an Archimedean real vector lattice, every `x : PrincipalIdeal X u hu` satisfies the
exact gauge bound `|x.1| ≤ ‖x‖ • u`. -/
theorem abs_val_le_norm_smul (x : PrincipalIdeal X u hu) : |x.1| ≤ ‖x‖ • u := by
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hu fun ε hε ↦ ?_
  obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt (gaugeSet_nonempty x) (lt_add_of_pos_right ‖x‖ hε)
  rw [← add_smul]
  exact hc.2.trans (smul_le_smul_of_nonneg_right' hclt.le hu)

/-- Elementwise order bound `|x| ≤ ‖x‖ • PrincipalIdeal.unit` inside `PrincipalIdeal X u hu`. -/
theorem abs_le_norm_smul_unit (x : PrincipalIdeal X u hu) : |x| ≤ ‖x‖ • unit :=
  le_iff.mpr (abs_val_le_norm_smul x)

/-- `NormedAddCommGroup` structure on `PrincipalIdeal X u hu` when `X` is Archimedean. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PrincipalIdeal X u hu) :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ ext <| by
    have habs : |x.1| ≤ 0 := by simpa [hx] using abs_val_le_norm_smul x
    have habs0 : |x.1| = 0 := le_antisymm habs (abs_nonneg x.1)
    exact le_antisymm ((le_abs_self x.1).trans_eq habs0)
      (neg_nonpos.mp ((neg_le_abs x.1).trans_eq habs0))

/-- The gauge norm on `PrincipalIdeal X u hu` is solid. -/
instance instHasSolidNorm : HasSolidNorm (PrincipalIdeal X u hu) where
  solid {_x y} hxy := norm_le_of_abs_le (norm_nonneg y)
    ((le_iff.mp hxy).trans (abs_val_le_norm_smul y))

end Archimedean

end GaugeNorm

end PrincipalIdeal

/-! ### 2. Completeness of Principal Order Ideals -/

section Completeness

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun m : ℕ ↦ ∑' n : ℕ, f (m + n)) atTop (𝓝 0) := by
  have hEq : (fun m : ℕ ↦ ∑' n : ℕ, f (m + n)) =
      fun m ↦ (∑' n, f n) - ∑ n ∈ Finset.range m, f n := by
    ext m
    have hsplit := hf.sum_add_tsum_nat_add m
    have hcomm : (fun n ↦ f (m + n)) = fun n ↦ f (n + m) := by ext n; rw [Nat.add_comm]
    rw [hcomm]
    linarith
  rw [hEq]
  have hlim : Tendsto (fun m : ℕ ↦ (∑' n, f n) - ∑ n ∈ Finset.range m, f n) atTop
      (𝓝 ((∑' n, f n) - ∑' n, f n)) :=
    tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
  simpa using hlim

/-- Every normed real vector lattice with a solid norm is an Archimedean $\ell$-group. -/
instance instIsArchimedeanLatticeGroup_of_hasSolidNorm (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [HasSolidNorm X] : IsArchimedeanLatticeGroup X where
  eq_zero_of_forall_nsmul_le x y hx _ hbound := by
    by_contra hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖ / ‖x‖)
    have hle : ‖n • x‖ ≤ ‖y‖ := norm_le_norm_of_nonneg_of_le (nsmul_nonneg hx n) (hbound n)
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)] at hle
    have hlt : ‖y‖ < (n : ℝ) * ‖x‖ := (div_lt_iff₀ hnorm_pos).mp hn
    linarith

/-- In a Banach lattice `X`, every principal order ideal `PrincipalIdeal X u hu` is norm-complete.
-/
theorem completeSpace_principalIdeal_of_completeSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (u : X) (hu : 0 ≤ u) : CompleteSpace (PrincipalIdeal X u hu) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun v hv ↦ ?_
  have hv_norm : Summable fun n : ℕ ↦ ‖(v n).1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hv.mul_right ‖u‖)
    calc ‖(v n).1‖ = ‖|(v n).1|‖ := (norm_abs_eq_norm _).symm
      _ ≤ ‖‖v n‖ • u‖ :=
          HasSolidNorm.solid ((abs_abs _).le.trans
            ((PrincipalIdeal.abs_val_le_norm_smul (v n)).trans_eq
              (abs_of_nonneg (smul_nonneg (norm_nonneg (v n)) hu)).symm))
      _ = ‖v n‖ * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (v n))]
  have hv_sum : Summable fun n : ℕ ↦ (v n).1 := hv_norm.of_norm
  let s : X := ∑' n : ℕ, (v n).1
  have habs_tail : ∀ m : ℕ, |s - ∑ n ∈ Finset.range m, (v n).1| ≤
      (∑' n : ℕ, ‖v (m + n)‖) • u := fun m ↦ by
    let C : ℝ := ∑' n : ℕ, ‖v (m + n)‖
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (v (m + n)).1) atTop
        (𝓝 (s - ∑ n ∈ Finset.range m, (v n).1)) := by
      have h1 := ((hv_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat m)).sub
        (tendsto_const_nhds (x := ∑ n ∈ Finset.range m, (v n).1))
      refine h1.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Nat.add_comm N m, Finset.sum_range_add, add_sub_cancel_left]
    have hclosed : IsClosed {z : X | |z| ≤ C • u} :=
      isClosed_Iic.preimage (continuous_id.sup continuous_neg)
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    change |∑ n ∈ Finset.range N, (v (m + n)).1| ≤ C • u
    have htri : |∑ n ∈ Finset.range N, (v (m + n)).1| ≤
        ∑ n ∈ Finset.range N, |(v (m + n)).1| := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (abs_add_le _ _).trans (add_le_add ih le_rfl)
    have hsum_le : ∑ n ∈ Finset.range N, |(v (m + n)).1| ≤
        (∑ n ∈ Finset.range N, ‖v (m + n)‖) • u := by
      rw [Finset.sum_smul]
      exact Finset.sum_le_sum fun n _ ↦ PrincipalIdeal.abs_val_le_norm_smul (v (m + n))
    have htail_le : ∑ n ∈ Finset.range N, ‖v (m + n)‖ ≤ C :=
      (hv.comp_injective (add_right_injective m)).sum_le_tsum (Finset.range N)
        fun k _ ↦ norm_nonneg _
    exact htri.trans (hsum_le.trans (smul_le_smul_of_nonneg_right' htail_le hu))
  have hs_mem : ∃ c : ℝ, 0 ≤ c ∧ |s| ≤ c • u := by
    refine ⟨∑' n : ℕ, ‖v n‖, tsum_nonneg fun _ ↦ norm_nonneg _, ?_⟩
    simpa using habs_tail 0
  let s' : PrincipalIdeal X u hu := ⟨s, hs_mem⟩
  refine ⟨s', Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have htail_tendsto := tendsto_tsum_tail_zero hv
  rw [Metric.tendsto_nhds] at htail_tendsto
  filter_upwards [htail_tendsto ε hε] with m hm
  rw [dist_eq_norm]
  have hbound : ‖∑ n ∈ Finset.range m, v n - s'‖ ≤ ∑' n : ℕ, ‖v (m + n)‖ := by
    refine PrincipalIdeal.norm_le_of_abs_le (tsum_nonneg fun _ ↦ norm_nonneg _) ?_
    have hsub : (∑ n ∈ Finset.range m, v n - s').1 =
        -(s - ∑ n ∈ Finset.range m, (v n).1) := by
      have hval : (∑ n ∈ Finset.range m, v n).1 = ∑ n ∈ Finset.range m, (v n).1 :=
        map_sum (PrincipalIdeal.valAddMonoidHom (X := X) (u := u) (hu := hu)) v (Finset.range m)
      simp only [PrincipalIdeal.val_sub, hval]
      change _ - s = _
      abel
    rw [hsub, abs_neg]
    exact habs_tail m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hm
  exact hbound.trans_lt hm

/-- Every Dedekind complete (`ConditionallyCompleteLattice`) $\ell$-group is Archimedean. -/
instance instIsArchimedeanLatticeGroup_of_conditionallyComplete (X : Type*)
    [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X] :
    IsArchimedeanLatticeGroup X where
  eq_zero_of_forall_nsmul_le x y hx _ hbound := by
    let S : Set X := Set.range (fun n : ℕ ↦ n • x)
    have hSne : S.Nonempty := Set.range_nonempty _
    have hSbdd : BddAbove S := ⟨y, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
    let s : X := sSup S
    have hs_le : s ≤ s - x := csSup_le hSne <| by
      rintro _ ⟨n, rfl⟩
      exact le_sub_iff_add_le.mpr <| (succ_nsmul x n).symm.le.trans (le_csSup hSbdd ⟨n + 1, rfl⟩)
    have hx_le0 : x ≤ 0 := by
      have h1 := add_le_add_left hs_le x
      rw [sub_add_cancel] at h1
      simpa using add_le_add_right h1 (-s)
    exact le_antisymm hx_le0 hx

/-- In a Dedekind complete (`ConditionallyCompleteLattice`) real vector lattice `X`, every principal
order ideal `PrincipalIdeal X u hu` is norm-complete. -/
theorem completeSpace_principalIdeal_of_conditionallyComplete {X : Type*}
    [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] (u : X) (hu : 0 ≤ u) :
    CompleteSpace (PrincipalIdeal X u hu) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun v hv ↦ ?_
  let a : ℕ → X := fun n ↦ ((v n).1)⁺
  let b : ℕ → X := fun n ↦ ((v n).1)⁻
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ posPart_nonneg _
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦ negPart_nonneg _
  have ha_le : ∀ n, a n ≤ ‖v n‖ • u := fun n ↦
    (sup_le (le_abs_self _) (abs_nonneg _)).trans (PrincipalIdeal.abs_val_le_norm_smul (v n))
  have hb_le : ∀ n, b n ≤ ‖v n‖ • u := fun n ↦
    (sup_le (neg_le_abs _) (abs_nonneg _)).trans (PrincipalIdeal.abs_val_le_norm_smul (v n))
  let A : ℕ → X := fun N ↦ ∑ n ∈ Finset.range N, a n
  let B : ℕ → X := fun N ↦ ∑ n ∈ Finset.range N, b n
  let C : ℝ := ∑' n : ℕ, ‖v n‖
  have hA_mono : Monotone A := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ ha0 k
  have hB_mono : Monotone B := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ hb0 k
  have hA_bdd : BddAbove (Set.range A) := by
    refine ⟨C • u, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hsum : A N ≤ (∑ n ∈ Finset.range N, ‖v n‖) • u := by
      rw [Finset.sum_smul]
      exact Finset.sum_le_sum fun n _ ↦ ha_le n
    have hC : ∑ n ∈ Finset.range N, ‖v n‖ ≤ C := hv.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    exact hsum.trans (smul_le_smul_of_nonneg_right' hC hu)
  have hB_bdd : BddAbove (Set.range B) := by
    refine ⟨C • u, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hsum : B N ≤ (∑ n ∈ Finset.range N, ‖v n‖) • u := by
      rw [Finset.sum_smul]
      exact Finset.sum_le_sum fun n _ ↦ hb_le n
    have hC : ∑ n ∈ Finset.range N, ‖v n‖ ≤ C := hv.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    exact hsum.trans (smul_le_smul_of_nonneg_right' hC hu)
  let sA : X := sSup (Set.range A)
  let sB : X := sSup (Set.range B)
  let s : X := sA - sB
  have hA_tail : ∀ m : ℕ, 0 ≤ sA - A m ∧ sA - A m ≤ (∑' n : ℕ, ‖v (m + n)‖) • u := fun m ↦ by
    refine ⟨sub_nonneg.mpr (le_csSup hA_bdd ⟨m, rfl⟩), sub_le_iff_le_add'.mpr ?_⟩
    refine csSup_le (Set.range_nonempty A) ?_
    rintro _ ⟨N, rfl⟩
    rcases le_total N m with hNm | hmN
    · exact (hA_mono hNm).trans (le_add_of_nonneg_right
        (smul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) hu))
    · have hsplit : A N = A m + ∑ n ∈ Finset.range (N - m), a (m + n) := by
        dsimp [A]
        rw [← Finset.sum_range_add a m (N - m), add_tsub_cancel_of_le hmN]
      rw [hsplit]
      refine add_le_add_right ?_ _
      have hle1 : ∑ n ∈ Finset.range (N - m), a (m + n) ≤
          (∑ n ∈ Finset.range (N - m), ‖v (m + n)‖) • u := by
        rw [Finset.sum_smul]
        exact Finset.sum_le_sum fun n _ ↦ ha_le (m + n)
      have hle2 : ∑ n ∈ Finset.range (N - m), ‖v (m + n)‖ ≤ ∑' n : ℕ, ‖v (m + n)‖ :=
        (hv.comp_injective (add_right_injective m)).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      exact hle1.trans (smul_le_smul_of_nonneg_right' hle2 hu)
  have hB_tail : ∀ m : ℕ, 0 ≤ sB - B m ∧ sB - B m ≤ (∑' n : ℕ, ‖v (m + n)‖) • u := fun m ↦ by
    refine ⟨sub_nonneg.mpr (le_csSup hB_bdd ⟨m, rfl⟩), sub_le_iff_le_add'.mpr ?_⟩
    refine csSup_le (Set.range_nonempty B) ?_
    rintro _ ⟨N, rfl⟩
    rcases le_total N m with hNm | hmN
    · exact (hB_mono hNm).trans (le_add_of_nonneg_right
        (smul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) hu))
    · have hsplit : B N = B m + ∑ n ∈ Finset.range (N - m), b (m + n) := by
        dsimp [B]
        rw [← Finset.sum_range_add b m (N - m), add_tsub_cancel_of_le hmN]
      rw [hsplit]
      refine add_le_add_right ?_ _
      have hle1 : ∑ n ∈ Finset.range (N - m), b (m + n) ≤
          (∑ n ∈ Finset.range (N - m), ‖v (m + n)‖) • u := by
        rw [Finset.sum_smul]
        exact Finset.sum_le_sum fun n _ ↦ hb_le (m + n)
      have hle2 : ∑ n ∈ Finset.range (N - m), ‖v (m + n)‖ ≤ ∑' n : ℕ, ‖v (m + n)‖ :=
        (hv.comp_injective (add_right_injective m)).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      exact hle1.trans (smul_le_smul_of_nonneg_right' hle2 hu)
  have habs_tail : ∀ m : ℕ, |s - ∑ n ∈ Finset.range m, (v n).1| ≤
      (∑' n : ℕ, ‖v (m + n)‖) • u := fun m ↦ by
    have hdiff : s - ∑ n ∈ Finset.range m, (v n).1 = (sA - A m) - (sB - B m) := by
      have hv_eq : ∑ n ∈ Finset.range m, (v n).1 = A m - B m := by
        dsimp [A, B, a, b]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ (posPart_sub_negPart (v n).1).symm
      rw [hv_eq]
      dsimp [s]
      abel
    rw [hdiff]
    refine sup_le ?_ ?_
    · exact (sub_le_self _ (hB_tail m).1).trans (hA_tail m).2
    · rw [neg_sub]
      exact (sub_le_self _ (hA_tail m).1).trans (hB_tail m).2
  have hs_mem : ∃ c : ℝ, 0 ≤ c ∧ |s| ≤ c • u := by
    refine ⟨C, tsum_nonneg fun _ ↦ norm_nonneg _, ?_⟩
    simpa [C] using habs_tail 0
  let s' : PrincipalIdeal X u hu := ⟨s, hs_mem⟩
  refine ⟨s', Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have htail_tendsto := tendsto_tsum_tail_zero hv
  rw [Metric.tendsto_nhds] at htail_tendsto
  filter_upwards [htail_tendsto ε hε] with m hm
  rw [dist_eq_norm]
  have hbound : ‖∑ n ∈ Finset.range m, v n - s'‖ ≤ ∑' n : ℕ, ‖v (m + n)‖ := by
    refine PrincipalIdeal.norm_le_of_abs_le (tsum_nonneg fun _ ↦ norm_nonneg _) ?_
    have hsub : (∑ n ∈ Finset.range m, v n - s').1 =
        -(s - ∑ n ∈ Finset.range m, (v n).1) := by
      have hval : (∑ n ∈ Finset.range m, v n).1 = ∑ n ∈ Finset.range m, (v n).1 :=
        map_sum (PrincipalIdeal.valAddMonoidHom (X := X) (u := u) (hu := hu)) v (Finset.range m)
      simp only [PrincipalIdeal.val_sub, hval]
      change _ - s = _
      abel
    rw [hsub, abs_neg]
    exact habs_tail m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hm
  exact hbound.trans_lt hm

end Completeness

end VectorLattice

/-! ### 3. AM-Characters and Kakutani's AM-Space Representation Theorem -/

namespace BanachLattice

open Papers.arxiv_2608_07388.VectorLattice

/-- A lattice-homomorphic real linear functional `φ : A →ₗ[ℝ] ℝ` normalized at `e` (`φ e = 1`).
-/
structure AMCharacter (A : Type*) [AddCommGroup A] [Lattice A] [Module ℝ A] (e : A) where
  /-- Underlying `ℝ`-linear functional. -/
  toLinearMap : A →ₗ[ℝ] ℝ
  /-- Preservation of binary suprema `⊔`. -/
  map_sup' : ∀ x y : A, toLinearMap (x ⊔ y) = toLinearMap x ⊔ toLinearMap y
  /-- Normalization at the order unit `e`. -/
  map_unit' : toLinearMap e = 1

namespace AMCharacter

section Basic

variable {A : Type*} [AddCommGroup A] [Lattice A] [Module ℝ A] {e : A}

instance instFunLike : FunLike (AMCharacter A e) A ℝ where
  coe φ := φ.toLinearMap
  coe_injective
    | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Extensionality for `AMCharacter` by pointwise agreement. -/
@[ext] theorem ext {φ ψ : AMCharacter A e} (h : ∀ x : A, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] lemma coe_toLinearMap (φ : AMCharacter A e) : (φ.toLinearMap : A → ℝ) = φ := rfl
@[simp] lemma map_add (φ : AMCharacter A e) (x y : A) : φ (x + y) = φ x + φ y :=
  φ.toLinearMap.map_add x y
@[simp] lemma map_smul (φ : AMCharacter A e) (c : ℝ) (x : A) : φ (c • x) = c * φ x :=
  φ.toLinearMap.map_smul c x
@[simp] lemma map_sup (φ : AMCharacter A e) (x y : A) : φ (x ⊔ y) = φ x ⊔ φ y := φ.map_sup' x y
@[simp] lemma map_unit (φ : AMCharacter A e) : φ e = 1 := φ.map_unit'
@[simp] lemma map_zero (φ : AMCharacter A e) : φ 0 = 0 := φ.toLinearMap.map_zero
@[simp] lemma map_neg (φ : AMCharacter A e) (x : A) : φ (-x) = -φ x := φ.toLinearMap.map_neg x
@[simp] lemma map_sub (φ : AMCharacter A e) (x y : A) : φ (x - y) = φ x - φ y :=
  φ.toLinearMap.map_sub x y

theorem monotone (φ : AMCharacter A e) : Monotone φ := fun x y hxy ↦ by
  have h : φ x ⊔ φ y = φ y := by rw [← φ.map_sup, sup_eq_right.mpr hxy]
  exact sup_eq_right.mp h

@[simp] lemma map_inf [IsOrderedAddMonoid A] (φ : AMCharacter A e) (x y : A) :
    φ (x ⊓ y) = φ x ⊓ φ y := by
  have h : x ⊓ y = -((-x) ⊔ (-y)) := by rw [neg_sup, neg_neg, neg_neg]
  rw [h, map_neg, map_sup, map_neg, map_neg, neg_sup, neg_neg, neg_neg]

@[simp] lemma map_abs (φ : AMCharacter A e) (x : A) : φ |x| = |φ x| := by
  rw [abs, abs, map_sup, map_neg]

/-- Weak$^*$ topology on `AMCharacter A e`, induced from the product space `A → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (AMCharacter A e) :=
  TopologicalSpace.induced (DFunLike.coe : AMCharacter A e → (A → ℝ)) inferInstance

theorem isInducing_coe :
    Topology.IsInducing (DFunLike.coe : AMCharacter A e → (A → ℝ)) := ⟨rfl⟩

theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → AMCharacter A e} :
    Continuous g ↔ ∀ x : A, Continuous fun t ↦ g t x := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

@[continuity, fun_prop]
theorem continuous_eval (x : A) : Continuous fun φ : AMCharacter A e ↦ φ x :=
  (continuous_apply x).comp isInducing_coe.continuous

instance instT2Space : T2Space (AMCharacter A e) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_coe, DFunLike.coe_injective⟩

end Basic

section Compactness

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [Lattice A] {e : A}

/-- Pointwise norm bound `|φ x| ≤ ‖x‖` when every `x : A` satisfies `|x| ≤ ‖x‖ • e`. -/
theorem abs_apply_le_norm (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (φ : AMCharacter A e) (x : A) :
    |φ x| ≤ ‖x‖ := by
  have h := φ.monotone (hunit x)
  rwa [map_abs, map_smul, map_unit, mul_one] at h

/-- `AMCharacter A e` is compact in the weak$^*$ topology as a closed subset of the compact product
`∀ x : A, Set.Icc (-‖x‖) ‖x‖`. -/
theorem compactSpace_of_unit (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) :
    CompactSpace (AMCharacter A e) := by
  constructor
  rw [isInducing_coe.isCompact_iff, Set.image_univ]
  let box : Set (A → ℝ) := Set.pi Set.univ fun x : A ↦ Set.Icc (-‖x‖) ‖x‖
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Set.range (DFunLike.coe : AMCharacter A e → (A → ℝ)) ⊆ box := by
    rintro _ ⟨φ, rfl⟩ x -
    exact abs_le.mp (abs_apply_le_norm hunit φ x)
  let S_unit : Set (A → ℝ) := {Φ | Φ e = 1}
  let S_add : Set (A → ℝ) := ⋂ (x : A) (y : A), {Φ | Φ (x + y) = Φ x + Φ y}
  let S_smul : Set (A → ℝ) := ⋂ (c : ℝ) (x : A), {Φ | Φ (c • x) = c * Φ x}
  let S_sup : Set (A → ℝ) := ⋂ (x : A) (y : A), {Φ | Φ (x ⊔ y) = Φ x ⊔ Φ y}
  have hrange : Set.range (DFunLike.coe : AMCharacter A e → (A → ℝ)) =
      S_unit ∩ S_add ∩ S_smul ∩ S_sup := by
    ext Φ
    simp only [Set.mem_range, S_unit, S_add, S_smul, S_sup, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨⟨⟨φ.map_unit, φ.map_add⟩, φ.map_smul⟩, φ.map_sup⟩
    · rintro ⟨⟨⟨he1, hadd⟩, hsmul⟩, hsup⟩
      exact ⟨⟨⟨⟨Φ, hadd⟩, hsmul⟩, hsup, he1⟩, rfl⟩
  have hclosed : IsClosed (Set.range (DFunLike.coe : AMCharacter A e → (A → ℝ))) := by
    rw [hrange]
    refine (((isClosed_eq (continuous_apply e) continuous_const).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
        isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x))
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x ⊔ y)) ((continuous_apply x).sup (continuous_apply y))
  exact hbox.of_isClosed_subset hclosed hsub

end Compactness

section NormAttainment

private lemma isStrongOrderUnit_of_unit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] {e : A} (he : 0 ≤ e)
    (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) : Order.IsStrongOrderUnit e := by
  refine ⟨he, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine ⟨n, (hunit x).trans ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  have h := smul_nonneg (sub_nonneg.mpr hn) he
  rwa [sub_smul, sub_nonneg] at h

private lemma not_mem_principalLatticeIdeal_sub_unit {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [Lattice A] [IsOrderedAddMonoid A]
    [PosSMulMono ℝ A] [HasSolidNorm A] {e x : A} (he0 : 0 < e)
    (hunit : ∀ y : A, |y| ≤ ‖y‖ • e) (he1 : ‖e‖ = 1) (hx0 : 0 ≤ x) (hx1 : ‖x‖ = 1) :
    e ∉ AddSubgroup.principalLatticeIdeal (e - x) := by
  have hxe : x ≤ e := by
    simpa [hx1] using (le_abs_self x).trans (hunit x)
  intro hmem
  obtain ⟨n, hn⟩ := AddSubgroup.mem_principalLatticeIdeal_iff.mp hmem
  rw [abs_of_nonneg he0.le, abs_of_nonneg (sub_nonneg.mpr hxe)] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [zero_nsmul] at hn
    exact he0.not_ge hn
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_sub] at hn
    have hnx : (n : ℝ) • x ≤ ((n : ℝ) - 1) • e := by
      rw [sub_smul, one_smul]
      have h1 := le_sub_iff_add_le.mp hn
      have h2 := sub_le_sub_right h1 e
      simpa [add_sub_cancel_left] using h2
    have hx_le : x ≤ (((n : ℝ) - 1) / (n : ℝ)) • e := by
      have hs := smul_le_smul_of_nonneg_left hnx (inv_nonneg.mpr hn_pos.le)
      rwa [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, smul_smul, inv_mul_eq_div] at hs
    have hcoeff0 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      exact div_nonneg (sub_nonneg.mpr h1) hn_pos.le
    have hnorm := norm_le_norm_of_nonneg_of_le hx0 hx_le
    rw [hx1, norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_nonneg hcoeff0] at hnorm
    have hlt : ((n : ℝ) - 1) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith

private noncomputable def latticeAddMonoidHomToAMCharacter {A : Type*}
    [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module ℝ A] [PosSMulMono ℝ A]
    {e : A} (f : LatticeAddMonoidHom A ℝ) (hfe : f e = 1) : AMCharacter A e :=
  have hmono : Monotone f := fun a b hab ↦ by
    have h : f a ⊔ f b = f b := by rw [← SupHomClass.map_sup f a b, sup_eq_right.mpr hab]
    exact sup_eq_right.mp h
  have hrat : ∀ (q : ℚ) (y : A), f ((q : ℝ) • y) = (q : ℝ) * f y := fun q y ↦ by
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    have hsm : q.den • ((q : ℝ) • y) = q.num • y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
        Rat.cast_def, mul_div_cancel₀ _ hden_pos.ne']
    have hf_eq := congrArg f hsm
    rw [_root_.map_nsmul f, _root_.map_zsmul f, nsmul_eq_mul, zsmul_eq_mul] at hf_eq
    have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hden_pos.ne']
    refine mul_right_cancel₀ hden_pos.ne' ?_
    calc f ((q : ℝ) • y) * (q.den : ℝ) = (q.den : ℝ) * f ((q : ℝ) • y) := mul_comm _ _
      _ = (q.num : ℝ) * f y := hf_eq
      _ = ((q : ℝ) * (q.den : ℝ)) * f y := by rw [hq]
      _ = ((q : ℝ) * f y) * (q.den : ℝ) := by ring
  have hsmul_nonneg : ∀ (r : ℝ) {y : A}, 0 ≤ y → f (r • y) = r * f y := fun r y hy ↦ by
    have hfy0 : 0 ≤ f y := by simpa using hmono hy
    have hbound : ∀ ε : ℝ, 0 < ε → |f (r • y) - r * f y| ≤ ε * f y := fun ε hε ↦ by
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self r hε)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right r hε)
      have h1 : (q₁ : ℝ) • y ≤ r • y := by
        have h := smul_nonneg (sub_nonneg.mpr hq₁_hi.le) hy
        rwa [sub_smul, sub_nonneg] at h
      have h2 : r • y ≤ (q₂ : ℝ) • y := by
        have h := smul_nonneg (sub_nonneg.mpr hq₂_lo.le) hy
        rwa [sub_smul, sub_nonneg] at h
      have hf1 : (q₁ : ℝ) * f y ≤ f (r • y) := by simpa [hrat q₁ y] using hmono h1
      have hf2 : f (r • y) ≤ (q₂ : ℝ) * f y := by simpa [hrat q₂ y] using hmono h2
      have hlo : (r - ε) * f y ≤ f (r • y) := by nlinarith
      have hhi : f (r • y) ≤ (r + ε) * f y := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_contra hne
    have hpos : 0 < |f (r • y) - r * f y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := |f (r • y) - r * f y| / (2 * (f y + 1))
    have hε : 0 < ε := div_pos hpos (by linarith)
    have hb := hbound ε hε
    have hlt : ε * f y < |f (r • y) - r * f y| := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (f y + 1))]
      nlinarith
    linarith
  have hsmul : ∀ (r : ℝ) (y : A), f (r • y) = r * f y := fun r y ↦ by
    have hdec : y = y⁺ - y⁻ := (posPart_sub_negPart y).symm
    conv_lhs => rw [hdec, smul_sub, _root_.map_sub f, hsmul_nonneg r (posPart_nonneg y),
      hsmul_nonneg r (negPart_nonneg y)]
    rw [← mul_sub, ← _root_.map_sub f, ← hdec]
  { toLinearMap :=
      { toFun := f
        map_add' := _root_.map_add f
        map_smul' := fun r y ↦ by simpa using hsmul r y }
    map_sup' := SupHomClass.map_sup f
    map_unit' := hfe }

/-- **Norm attainment for positive unit vectors**: if `0 ≤ x` and `‖x‖ = 1` in a Banach lattice
with strong order unit `e`, then `φ x = 1` for some `φ : AMCharacter A e`. -/
theorem exists_apply_eq_one {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ y : A, |y| ≤ ‖y‖ • e) (he1 : ‖e‖ = 1)
    {x : A} (hx0 : 0 ≤ x) (hx1 : ‖x‖ = 1) :
    ∃ φ : AMCharacter A e, φ x = 1 := by
  have he_unit : Order.IsStrongOrderUnit e := isStrongOrderUnit_of_unit he0.le hunit
  have he_not_mem : e ∉ AddSubgroup.principalLatticeIdeal (e - x) :=
    not_mem_principalLatticeIdeal_sub_unit he0 hunit he1 hx0 hx1
  obtain ⟨M, hM, hIM, _⟩ :=
    AddSubgroup.exists_isMaximalLatticeIdeal_notMem_of_isStrongOrderUnit he_unit he_not_mem
  obtain ⟨f, ⟨hf_ker, hf_e⟩, _⟩ :=
    AddSubgroup.IsMaximalLatticeIdeal.existsUnique_latticeAddMonoidHom_real_of_isStrongOrderUnit
      he_unit M
  refine ⟨latticeAddMonoidHomToAMCharacter f hf_e, ?_⟩
  have hsub_mem : e - x ∈ (f : A →+ ℝ).ker := hf_ker.symm ▸ hIM
    (AddSubgroup.mem_principalLatticeIdeal_self (e - x))
  rw [AddMonoidHom.mem_ker] at hsub_mem
  have hsub : f (e - x) = 0 := hsub_mem
  rw [_root_.map_sub f e x, hf_e, sub_eq_zero] at hsub
  exact hsub.symm

/-- Every Banach lattice with strong order unit `e` (`0 < e`, `‖e‖ = 1`) has at least one
AM-character. -/
theorem nonempty_of_unit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ y : A, |y| ≤ ‖y‖ • e) (he1 : ‖e‖ = 1) :
    Nonempty (AMCharacter A e) := by
  obtain ⟨φ, _⟩ := exists_apply_eq_one he0 hunit he1 he0.le he1
  exact ⟨φ⟩

/-- Every vector `x : A` attains its norm at some AM-character `φ : AMCharacter A e`. -/
theorem exists_abs_apply_eq_norm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ y : A, |y| ≤ ‖y‖ • e) (he1 : ‖e‖ = 1) (x : A) :
    ∃ φ : AMCharacter A e, |φ x| = ‖x‖ := by
  by_cases hx0 : ‖x‖ = 0
  · obtain ⟨φ⟩ := nonempty_of_unit he0 hunit he1
    refine ⟨φ, ?_⟩
    rw [hx0, norm_eq_zero.mp hx0, map_zero, abs_zero]
  · have hpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
    let y : A := ‖x‖⁻¹ • |x|
    have hy0 : 0 ≤ y := smul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg x)
    have hy1 : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), norm_abs_eq_norm,
        inv_mul_cancel₀ hx0]
    obtain ⟨φ, hφ⟩ := exists_apply_eq_one he0 hunit he1 hy0 hy1
    refine ⟨φ, ?_⟩
    have habs : φ |x| = ‖x‖ := by
      have h1 := congrArg (‖x‖ * ·) hφ
      dsimp [y] at h1
      rw [map_smul, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, mul_one] at h1
      exact h1
    rwa [← map_abs]

end NormAttainment

end AMCharacter

/-! ### 4. Gelfand Map and Kakutani's AM-Space Representation -/

section KakutaniRepresentation

/-- A solid norm bounded by a unit `e` (`‖e‖ = 1`) via `|x| ≤ ‖x‖ • e` is automatically an
abstract `M`-norm. -/
theorem hasAMNorm_of_unit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) : HasAMNorm A where
  norm_sup_eq_max x y hx hy := by
    have he0 : 0 ≤ e := (abs_nonneg e).trans ((hunit e).trans_eq (by rw [he1, one_smul]))
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))
    have hx_le : x ≤ max ‖x‖ ‖y‖ • e := by
      calc x = |x| := (abs_of_nonneg hx).symm
        _ ≤ ‖x‖ • e := hunit x
        _ ≤ max ‖x‖ ‖y‖ • e := smul_le_smul_of_nonneg_right' (le_max_left _ _) he0
    have hy_le : y ≤ max ‖x‖ ‖y‖ • e := by
      calc y = |y| := (abs_of_nonneg hy).symm
        _ ≤ ‖y‖ • e := hunit y
        _ ≤ max ‖x‖ ‖y‖ • e := smul_le_smul_of_nonneg_right' (le_max_right _ _) he0
    have hsup_le : x ⊔ y ≤ max ‖x‖ ‖y‖ • e := sup_le hx_le hy_le
    have hnorm := norm_le_norm_of_nonneg_of_le (le_sup_of_le_left hx) hsup_le
    rwa [norm_smul, he1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (le_max_of_le_left (norm_nonneg x))] at hnorm

/-- The canonical Gelfand evaluation map `A →L[ℝ] C(AMCharacter A e, ℝ)` sending `x` to `φ ↦ φ x`.
-/
noncomputable def gelfandMap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) :
    A →L[ℝ] C(AMCharacter A e, ℝ) :=
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun φ ↦ φ x, AMCharacter.continuous_eval x⟩
      map_add' := fun x y ↦ by ext φ; simp
      map_smul' := fun c x ↦ by ext φ; simp }
    1 fun x ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun φ ↦
        AMCharacter.abs_apply_le_norm hunit φ x

@[simp] theorem gelfandMap_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (x : A)
    (φ : AMCharacter A e) : gelfandMap hunit x φ = φ x := rfl

@[simp] theorem gelfandMap_unit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) :
    gelfandMap hunit e = 1 := by
  ext φ; exact φ.map_unit

@[simp] theorem gelfandMap_map_sup {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (x y : A) :
    gelfandMap hunit (x ⊔ y) = gelfandMap hunit x ⊔ gelfandMap hunit y := by
  ext φ; exact φ.map_sup x y

@[simp] theorem gelfandMap_map_inf {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (x y : A) :
    gelfandMap hunit (x ⊓ y) = gelfandMap hunit x ⊓ gelfandMap hunit y := by
  ext φ; exact φ.map_inf x y

/-- The Gelfand evaluation map preserves norms (`‖gelfandMap hunit x‖ = ‖x‖`). -/
theorem norm_gelfandMap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) (x : A) :
    let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
    ‖gelfandMap hunit x‖ = ‖x‖ := by
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  refine le_antisymm ?_ ?_
  · exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun φ ↦
      AMCharacter.abs_apply_le_norm hunit φ x
  · obtain ⟨φ, hφ⟩ := AMCharacter.exists_abs_apply_eq_norm he0 hunit he1 x
    calc ‖x‖ = ‖gelfandMap hunit x φ‖ := by rw [gelfandMap_apply, Real.norm_eq_abs, hφ]
      _ ≤ ‖gelfandMap hunit x‖ := (gelfandMap hunit x).norm_coe_le_norm φ

/-- The Gelfand evaluation map is an isometry. -/
theorem isometry_gelfandMap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) :
    let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
    Isometry (gelfandMap hunit) :=
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  AddMonoidHomClass.isometry_of_norm (gelfandMap hunit) (norm_gelfandMap he0 hunit he1)

/-- The image of `gelfandMap hunit` separates points of `AMCharacter A e`. -/
theorem gelfandMap_separatesPoints {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) :
    Set.SeparatesPoints ((fun f : C(AMCharacter A e, ℝ) ↦ (f : AMCharacter A e → ℝ)) ''
      Set.range (gelfandMap hunit)) := by
  intro φ ψ hne
  obtain ⟨x, hx⟩ := not_forall.mp (mt AMCharacter.ext hne)
  exact ⟨gelfandMap hunit x, ⟨gelfandMap hunit x, ⟨x, rfl⟩, rfl⟩, hx⟩

/-- The image of `gelfandMap hunit` strongly separates points of `AMCharacter A e`. -/
theorem gelfandMap_separatesPointsStrongly {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Lattice A] {e : A} (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) :
    (Set.range (gelfandMap hunit)).SeparatesPointsStrongly := by
  intro v φ ψ
  by_cases hxy : φ = ψ
  · subst hxy
    exact ⟨gelfandMap hunit (v φ • e), ⟨v φ • e, rfl⟩, by simp, by simp⟩
  · obtain ⟨x, hx⟩ := not_forall.mp (mt AMCharacter.ext hxy)
    have hsub : φ x - ψ x ≠ 0 := sub_ne_zero.mpr hx
    let z : A := ((v φ - v ψ) / (φ x - ψ x)) • (x - ψ x • e) + v ψ • e
    refine ⟨gelfandMap hunit z, ⟨z, rfl⟩, ?_, ?_⟩
    · simp [z, div_mul_cancel₀ _ hsub]
    · simp [z]

/-- When `A` is complete, `gelfandMap` is surjective onto `C(AMCharacter A e, ℝ)` by
Stone–Weierstrass (`ContinuousMap.sublattice_closure_eq_top`). -/
theorem surjective_gelfandMap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) :
    Function.Surjective (gelfandMap hunit) := by
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  let L : Set C(AMCharacter A e, ℝ) := Set.range (gelfandMap hunit)
  have hL_ne : L.Nonempty := ⟨1, e, gelfandMap_unit hunit⟩
  have hL_inf : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, gelfandMap_map_inf hunit x y⟩
  have hL_sup : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, gelfandMap_map_sup hunit x y⟩
  have htop := ContinuousMap.sublattice_closure_eq_top L hL_ne hL_inf hL_sup
    (gelfandMap_separatesPointsStrongly hunit)
  have hclosed : IsClosed L :=
    (isometry_gelfandMap he0 hunit he1).isUniformInducing.isComplete_range.isClosed
  rw [hclosed.closure_eq] at htop
  intro f
  have hf : f ∈ (⊤ : Set C(AMCharacter A e, ℝ)) := trivial
  rw [← htop] at hf
  exact hf

/-- **Kakutani AM-Space Representation Theorem**: every Banach lattice `A` with strong order unit
`e` (`0 < e`, `‖e‖ = 1`, `|x| ≤ ‖x‖ • e`) is linearly lattice-isometric to `C(AMCharacter A e, ℝ)`.
-/
noncomputable def kakutaniAMEquiv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) :
    let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
    A ≃ₗᵢ[ℝ] C(AMCharacter A e, ℝ) :=
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  LinearIsometryEquiv.ofSurjective
    ⟨(gelfandMap hunit).toLinearMap, norm_gelfandMap he0 hunit he1⟩
    (surjective_gelfandMap he0 hunit he1)

@[simp] theorem kakutaniAMEquiv_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1)
    (x : A) (φ : AMCharacter A e) :
    kakutaniAMEquiv he0 hunit he1 x φ = φ x := rfl

@[simp] theorem kakutaniAMEquiv_unit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) :
    kakutaniAMEquiv he0 hunit he1 e = 1 :=
  gelfandMap_unit hunit

@[simp] theorem kakutaniAMEquiv_map_sup {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) (x y : A) :
    kakutaniAMEquiv he0 hunit he1 (x ⊔ y) =
      kakutaniAMEquiv he0 hunit he1 x ⊔ kakutaniAMEquiv he0 hunit he1 y :=
  gelfandMap_map_sup hunit x y

@[simp] theorem kakutaniAMEquiv_map_inf {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1) (x y : A) :
    kakutaniAMEquiv he0 hunit he1 (x ⊓ y) =
      kakutaniAMEquiv he0 hunit he1 x ⊓ kakutaniAMEquiv he0 hunit he1 y :=
  gelfandMap_map_inf hunit x y

@[simp] theorem kakutaniAMEquiv_symm_map_sup {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1)
    (f g : C(AMCharacter A e, ℝ)) :
    let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
    (kakutaniAMEquiv he0 hunit he1).symm (f ⊔ g) =
      (kakutaniAMEquiv he0 hunit he1).symm f ⊔ (kakutaniAMEquiv he0 hunit he1).symm g := by
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  apply (kakutaniAMEquiv he0 hunit he1).injective
  simp

@[simp] theorem kakutaniAMEquiv_symm_map_inf {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    {e : A} (he0 : 0 < e) (hunit : ∀ x : A, |x| ≤ ‖x‖ • e) (he1 : ‖e‖ = 1)
    (f g : C(AMCharacter A e, ℝ)) :
    let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
    (kakutaniAMEquiv he0 hunit he1).symm (f ⊓ g) =
      (kakutaniAMEquiv he0 hunit he1).symm f ⊓ (kakutaniAMEquiv he0 hunit he1).symm g := by
  let _ : CompactSpace (AMCharacter A e) := AMCharacter.compactSpace_of_unit hunit
  apply (kakutaniAMEquiv he0 hunit he1).injective
  simp

section PrincipalIdealSpecialization

/-- Compactness of the AM-character space of any principal ideal `PrincipalIdeal X u hu`. -/
instance instCompactSpaceAMCharacterPrincipalIdeal {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {u : X} {hu : 0 ≤ u} :
    CompactSpace (AMCharacter (PrincipalIdeal X u hu) PrincipalIdeal.unit) :=
  AMCharacter.compactSpace_of_unit
    (PrincipalIdeal.abs_le_norm_smul_unit (X := X) (u := u) (hu := hu))

/-- **Kakutani representation for complete principal order ideals**: for `0 ≤ u` with `u ≠ 0`
in an Archimedean real vector lattice `X` whose principal ideal `PrincipalIdeal X u hu` is
norm-complete, `PrincipalIdeal X u hu` is linearly lattice-isometric to `C(K, ℝ)` for the compact
Hausdorff space `K = AMCharacter (PrincipalIdeal X u hu) PrincipalIdeal.unit`. -/
noncomputable def principalIdealEquivContinuousMap {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0)
    [CompleteSpace (PrincipalIdeal X u hu)] :
    PrincipalIdeal X u hu ≃ₗᵢ[ℝ]
      C(AMCharacter (PrincipalIdeal X u hu) PrincipalIdeal.unit, ℝ) :=
  kakutaniAMEquiv (PrincipalIdeal.unit_pos (X := X) (u := u) (hu := hu) hu0)
    (PrincipalIdeal.abs_le_norm_smul_unit (X := X) (u := u) (hu := hu))
    (PrincipalIdeal.norm_unit hu0)

@[simp] theorem principalIdealEquivContinuousMap_apply {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0)
    [CompleteSpace (PrincipalIdeal X u hu)] (x : PrincipalIdeal X u hu)
    (φ : AMCharacter (PrincipalIdeal X u hu) PrincipalIdeal.unit) :
    principalIdealEquivContinuousMap hu hu0 x φ = φ x := rfl

@[simp] theorem principalIdealEquivContinuousMap_unit {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0)
    [CompleteSpace (PrincipalIdeal X u hu)] :
    principalIdealEquivContinuousMap hu hu0 PrincipalIdeal.unit = 1 :=
  kakutaniAMEquiv_unit (PrincipalIdeal.unit_pos (X := X) (u := u) (hu := hu) hu0)
    (PrincipalIdeal.abs_le_norm_smul_unit (X := X) (u := u) (hu := hu))
    (PrincipalIdeal.norm_unit hu0)

@[simp] theorem principalIdealEquivContinuousMap_map_sup {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0)
    [CompleteSpace (PrincipalIdeal X u hu)] (x y : PrincipalIdeal X u hu) :
    principalIdealEquivContinuousMap hu hu0 (x ⊔ y) =
      principalIdealEquivContinuousMap hu hu0 x ⊔ principalIdealEquivContinuousMap hu hu0 y :=
  kakutaniAMEquiv_map_sup (PrincipalIdeal.unit_pos (X := X) (u := u) (hu := hu) hu0)
    (PrincipalIdeal.abs_le_norm_smul_unit (X := X) (u := u) (hu := hu))
    (PrincipalIdeal.norm_unit hu0) x y

@[simp] theorem principalIdealEquivContinuousMap_map_inf {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0)
    [CompleteSpace (PrincipalIdeal X u hu)] (x y : PrincipalIdeal X u hu) :
    principalIdealEquivContinuousMap hu hu0 (x ⊓ y) =
      principalIdealEquivContinuousMap hu hu0 x ⊓ principalIdealEquivContinuousMap hu hu0 y :=
  kakutaniAMEquiv_map_inf (PrincipalIdeal.unit_pos (X := X) (u := u) (hu := hu) hu0)
    (PrincipalIdeal.abs_le_norm_smul_unit (X := X) (u := u) (hu := hu))
    (PrincipalIdeal.norm_unit hu0) x y

/-- Kakutani representation for principal order ideals in a Banach lattice `X`. -/
noncomputable def principalIdealEquivContinuousMap_of_completeSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0) :
    PrincipalIdeal X u hu ≃ₗᵢ[ℝ]
      C(AMCharacter (PrincipalIdeal X u hu) PrincipalIdeal.unit, ℝ) :=
  let _ : CompleteSpace (PrincipalIdeal X u hu) :=
    completeSpace_principalIdeal_of_completeSpace u hu
  principalIdealEquivContinuousMap hu hu0

/-- Kakutani representation for principal order ideals in a Dedekind complete vector lattice `X`.
-/
noncomputable def principalIdealEquivContinuousMap_of_conditionallyComplete {X : Type*}
    [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] {u : X} (hu : 0 ≤ u) (hu0 : u ≠ 0) :
    PrincipalIdeal X u hu ≃ₗᵢ[ℝ]
      C(AMCharacter (PrincipalIdeal X u hu) PrincipalIdeal.unit, ℝ) :=
  let _ : CompleteSpace (PrincipalIdeal X u hu) :=
    completeSpace_principalIdeal_of_conditionallyComplete u hu
  principalIdealEquivContinuousMap hu hu0

end PrincipalIdealSpecialization

section Witnesses

/-- Joint non-vacuity witness: the principal order ideal generated by `![1, 2]` in `Fin 2 → ℝ`
is norm-complete, has `‖PrincipalIdeal.unit‖ = 1`, and satisfies both the Banach-lattice and
Dedekind-complete Kakutani representations. -/
theorem witness_finTwo_principalIdeal :
    ∃ (hu : (0 : Fin 2 → ℝ) ≤ ![1, 2]) (hu0 : (![1, 2] : Fin 2 → ℝ) ≠ 0),
      CompleteSpace (VectorLattice.PrincipalIdeal (Fin 2 → ℝ) ![1, 2] hu) ∧
        ‖(VectorLattice.PrincipalIdeal.unit (hu := hu))‖ = 1 ∧
        (principalIdealEquivContinuousMap_of_completeSpace hu hu0)
          VectorLattice.PrincipalIdeal.unit = 1 ∧
        (principalIdealEquivContinuousMap_of_conditionallyComplete hu hu0)
          VectorLattice.PrincipalIdeal.unit = 1 := by
  have hu : (0 : Fin 2 → ℝ) ≤ ![1, 2] := fun i ↦ by fin_cases i <;> norm_num
  have hu0 : (![1, 2] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 : (![1, 2] : Fin 2 → ℝ) 0 = 0 := congrFun h 0
    norm_num at h0
  refine ⟨hu, hu0, VectorLattice.completeSpace_principalIdeal_of_completeSpace _ hu,
    VectorLattice.PrincipalIdeal.norm_unit hu0, ?_, ?_⟩
  · simp [principalIdealEquivContinuousMap_of_completeSpace]
  · simp [principalIdealEquivContinuousMap_of_conditionallyComplete]

/-- Joint non-vacuity witness for `kakutaniAMEquiv` on `Fin 2 → ℝ` with order unit `1`,
exhibiting two distinct AM-characters and a concrete Kakutani equivalence. -/
theorem witness_finTwo_kakutaniAMEquiv :
    (∃ φ₀ φ₁ : AMCharacter (Fin 2 → ℝ) 1, φ₀ ≠ φ₁) ∧
      ∃ hunit : ∀ x : Fin 2 → ℝ, |x| ≤ ‖x‖ • (1 : Fin 2 → ℝ),
        let _ : CompactSpace (AMCharacter (Fin 2 → ℝ) 1) := AMCharacter.compactSpace_of_unit hunit
        ∃ e : (Fin 2 → ℝ) ≃ₗᵢ[ℝ] C(AMCharacter (Fin 2 → ℝ) 1, ℝ), e 1 = 1 := by
  refine ⟨⟨⟨LinearMap.proj 0, fun _ _ ↦ rfl, rfl⟩, ⟨LinearMap.proj 1, fun _ _ ↦ rfl, rfl⟩,
    fun h ↦ ?_⟩, ?_⟩
  · have h0 := DFunLike.congr_fun h ![1, 0]
    change (![1, 0] : Fin 2 → ℝ) 0 = (![1, 0] : Fin 2 → ℝ) 1 at h0
    norm_num at h0
  · have hunit : ∀ x : Fin 2 → ℝ, |x| ≤ ‖x‖ • (1 : Fin 2 → ℝ) := fun x i ↦ by
      simpa [Pi.smul_apply, smul_eq_mul, mul_one, ← Real.norm_eq_abs] using norm_le_pi_norm x i
    have he0 : (0 : Fin 2 → ℝ) < 1 := by
      rw [Pi.lt_def]
      exact ⟨fun _ ↦ zero_le_one, 0, zero_lt_one⟩
    have he1 : ‖(1 : Fin 2 → ℝ)‖ = 1 := by simp
    exact ⟨hunit, kakutaniAMEquiv he0 hunit he1, kakutaniAMEquiv_unit he0 hunit he1⟩

end Witnesses

end KakutaniRepresentation

end BanachLattice

end Papers.arxiv_2608_07388

end
