module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Zurab Janelidze and Ronald
   Kerario, "On Proximity Subgroups of Groups", arXiv:2611.11185 (v1),
   https://arxiv.org/abs/2611.11185. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11185.Defs
public import Papers.arxiv_2611_11185.ProximityForm
public import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Basic.ENNReal.Operations

/-!
# A Full Embedding of Multiplicative Complete Lattices

This module formalizes Section 3 of Dayaram, Janelidze, and Kerario's paper *On proximity
subgroups of groups* (`arXiv:2611.11185v1`), constructing the functor
`P : MCL ⥤ CompleteNFCat GrpCat` sending each nontrivial multiplicative complete lattice `L`
to its Noetherian form `U_L` of `L`-valued group norms, and proving that `P` is full and
faithful.

## Main declarations

- `mapCoeffNorm`, `mapCoeffFiber`, `mclLeftAdj`, `mclHom_toNFAbsorption`, `coeffFormMorphism`,
  `proximityFunctor`: postcomposition morphism `P(h) : U_L ⟶ U_M`, its right adjoint via the
  coefficient Galois connection, and the functor `P : MCLCat ⥤ CompleteNFCat GrpCat`
  (`prop:coefficient`).
- `nfBoundedLatticeHom`, `lem_pointwise`: unique bounded lattice homomorphism `h : L → M`
  representing any Noetherian form morphism `T : U_L ⟶ U_M` pointwise (`lem:pointwise`).
- `lem_addition`: additivity of `h` via the Klein four-group (`lem:addition`).
- `lem_arbitrarymeets`: preservation of arbitrary meets by `h` via parity on `⊕_I C_2`
  (`lem:arbitrarymeets`).
- `proximityFunctor_full`, `proximityFunctor_faithful`, `proximityHomEquiv`: fullness,
  faithfulness, and hom-set equivalence for `P` (`thm:full`).
- `CLmCat`, `CLjCat`, `clmToMCL`, `cljToMCL`, `clmProximity_full`, `clmProximity_faithful`,
  `cljProximity_full`, `cljProximity_faithful`: full embeddings of meet-complete and
  join-complete lattices (`cor:latticeembedding`).
- `proximity_iso_iff_mcl_iso`, `ennreal_add_not_iso_sup`, `ennreal_proximity_not_iso_sup`,
  `rem_infinite_not_preserves_sInf`: isomorphism characterization, non-isomorphic additions on
  `ℝ≥0∞`, and failure of arbitrary fibre-meet preservation (`cor:range`, `rem:infinite`).

## Source correspondence

Corresponds to Section 3 (lines 462--681) of `paper.tex`
(`prop:coefficient`, `lem:pointwise`, `lem:addition`, `lem:arbitrarymeets`, `thm:full`,
`cor:latticeembedding`, `cor:range`, `rem:infinite`).
-/

public section

namespace Papers.arxiv_2611_11185

open CategoryTheory
open scoped ENNReal

universe u v w

/-! ### Proposition 3.1: Functoriality in the coefficient lattice (`prop:coefficient`) -/

/-- Postcomposition of an `L`-valued norm with an `MCLHom h : L ⟶ M` (`prop:coefficient`). -/
def mapCoeffNorm {L M : MCLCat.{w}} (h : L ⟶ M) {G : Type v} [Group G]
    (ν : GroupNormVal L G) : GroupNormVal M G where
  toFun g := h.toFun (ν g)
  map_one' := by simp [h.map_zero]
  map_inv' g := by simp
  map_mul_le' g₁ g₂ := (h.monotone (ν.map_mul_le g₁ g₂)).trans_eq (h.map_add _ _)

@[simp]
lemma mapCoeffNorm_apply {L M : MCLCat.{w}} (h : L ⟶ M) {G : Type v} [Group G]
    (ν : GroupNormVal L G) (g : G) : mapCoeffNorm h ν g = h.toFun (ν g) := by rfl

/-- Postcomposition on norm fibres `NormFiber L G → NormFiber M G` (`prop:coefficient`). -/
def mapCoeffFiber {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (ν : NormFiber L G) : NormFiber M G := ⟨mapCoeffNorm h ν.toNorm⟩

@[simp]
lemma mapCoeffFiber_apply {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (ν : NormFiber L G) (g : G) : (mapCoeffFiber h G ν).toNorm g = h.toFun (ν.toNorm g) := by rfl

/-- Left adjoint `α : M → L` to a meet-preserving map `h : L ⟶ M` (`prop:coefficient`). -/
noncomputable def mclLeftAdj {L M : MCLCat.{w}} (h : L ⟶ M) (b : M) : L :=
  sInf {a : L | b ≤ h.toFun a}

lemma mclLeftAdj_def {L M : MCLCat.{w}} (h : L ⟶ M) :
    mclLeftAdj h = fun b ↦ sInf {a : L | b ≤ h.toFun a} := by rfl

lemma gc_mclLeftAdj {L M : MCLCat.{w}} (h : L ⟶ M) :
    GaloisConnection (mclLeftAdj h) h.toFun := by
  intro b a
  refine ⟨fun hba ↦ ?_, fun hbh ↦ sInf_le hbh⟩
  have hle : b ≤ h.toFun (mclLeftAdj h b) := by
    rw [mclLeftAdj_def]
    dsimp only
    rw [h.map_sInf]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact hle.trans (h.monotone hba)

@[simp]
lemma mclLeftAdj_zero {L M : MCLCat.{w}} (h : L ⟶ M) : mclLeftAdj h 0 = 0 :=
  le_antisymm ((gc_mclLeftAdj h).l_le (by simp [h.map_zero])) (mcl_zero_le _)

lemma mclLeftAdj_add_le {L M : MCLCat.{w}} (h : L ⟶ M) (b c : M) :
    mclLeftAdj h (b + c) ≤ mclLeftAdj h b + mclLeftAdj h c := by
  rw [gc_mclLeftAdj, show h.toFun (mclLeftAdj h b + mclLeftAdj h c) =
    h.toFun (mclLeftAdj h b) + h.toFun (mclLeftAdj h c) from h.map_add _ _]
  exact mcl_add_le_add ((gc_mclLeftAdj h).le_u_l b) ((gc_mclLeftAdj h).le_u_l c)

/-- Pullback norm along the left adjoint `α : M → L` (`prop:coefficient`). -/
noncomputable def leftAdjNorm {L M : MCLCat.{w}} (h : L ⟶ M) {G : Type v} [Group G]
    (μ : GroupNormVal M G) : GroupNormVal L G where
  toFun g := mclLeftAdj h (μ g)
  map_one' := by simp
  map_inv' g := by simp
  map_mul_le' g₁ g₂ :=
    ((gc_mclLeftAdj h).monotone_l (μ.map_mul_le g₁ g₂)).trans (mclLeftAdj_add_le h _ _)

@[simp]
lemma leftAdjNorm_apply {L M : MCLCat.{w}} (h : L ⟶ M) {G : Type v} [Group G]
    (μ : GroupNormVal M G) (g : G) : leftAdjNorm h μ g = mclLeftAdj h (μ g) := by rfl

/-- Fibre map `A_G : NormFiber M G → NormFiber L G` right adjoint to `Φ_G`
(`prop:coefficient`). -/
noncomputable def leftAdjFiber {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (μ : NormFiber M G) : NormFiber L G := ⟨leftAdjNorm h μ.toNorm⟩

@[simp]
lemma leftAdjFiber_apply {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (μ : NormFiber M G) (g : G) : (leftAdjFiber h G μ).toNorm g = mclLeftAdj h (μ.toNorm g) := by
  rfl

/-- In the fibre order, postcomposition `Φ_G` is left adjoint to `A_G` (`prop:coefficient`). -/
theorem mclHom_toNFAbsorption {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v}) :
    GaloisConnection (mapCoeffFiber h G) (leftAdjFiber h G) := by
  intro ν μ
  simp only [NormFiber.le_iff, mapCoeffFiber_apply, leftAdjFiber_apply]
  exact ⟨fun hle g ↦ (gc_mclLeftAdj h (μ.toNorm g) (ν.toNorm g)).mpr (hle g),
    fun hle g ↦ (gc_mclLeftAdj h (μ.toNorm g) (ν.toNorm g)).mp (hle g)⟩

lemma mapCoeffFiber_sSup {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (S : Set (NormFiber L G)) : mapCoeffFiber h G (sSup S) = sSup (mapCoeffFiber h G '' S) :=
  (mclHom_toNFAbsorption h G).l_sSup.trans sSup_image.symm

lemma mapCoeffFiber_inv {L M : MCLCat.{w}} (h : L ⟶ M) {G H : GrpCat.{v}}
    (f : G ⟶ H) (μ : NormFiber L H) :
    mapCoeffFiber h G (inverseNorm L f μ) = inverseNorm M f (mapCoeffFiber h H μ) := by
  ext g; simp

private lemma leftAdjFiber_inv {L M : MCLCat.{w}} (h : L ⟶ M) {G H : GrpCat.{v}}
    (f : G ⟶ H) (μ : NormFiber M H) :
    leftAdjFiber h G (inverseNorm M f μ) = inverseNorm L f (leftAdjFiber h H μ) := by
  ext g; simp

lemma mapCoeffFiber_dir {L M : MCLCat.{w}} (h : L ⟶ M) {G H : GrpCat.{v}}
    (f : G ⟶ H) (ν : NormFiber L G) :
    mapCoeffFiber h H (directNorm L f ν) = directNorm M f (mapCoeffFiber h G ν) := by
  have hadj : ∀ μ : NormFiber M H,
      mapCoeffFiber h H (directNorm L f ν) ≤ μ ↔
        directNorm M f (mapCoeffFiber h G ν) ≤ μ := fun μ ↦ by
    rw [mclHom_toNFAbsorption h H, gc_direct_inverse L f, ← leftAdjFiber_inv,
      ← mclHom_toNFAbsorption h G, ← gc_direct_inverse M f]
  exact le_antisymm ((hadj _).mpr le_rfl) ((hadj _).mp le_rfl)

/-- Postcomposition morphism of Noetherian forms `P(h) : U_L ⟶ U_M` (`prop:coefficient`). -/
def coeffFormMorphism {L M : MCLCat.{w}} (h : L ⟶ M) :
    NoetherianFormMorphism (proximityNoetherianForm.{v, w} L)
      (proximityNoetherianForm.{v, w} M) where
  mapObj G :=
    { toFun := mapCoeffFiber h G
      map_sup' := fun ν μ ↦ (mclHom_toNFAbsorption h G).l_sup
      map_inf' := fun ν μ ↦ by
        let ν' : NormFiber L G := ν; let μ' : NormFiber L G := μ
        change mapCoeffFiber h G (ν' ⊓ μ') = mapCoeffFiber h G ν' ⊓ mapCoeffFiber h G μ'
        ext g; simp [h.map_sup]
      map_top' := by
        change mapCoeffFiber h G (⊤ : NormFiber L G) = ⊤; ext g; simp [h.map_zero]
      map_bot' := by
        change mapCoeffFiber h G (⊥ : NormFiber L G) = ⊥; ext g
        simp only [mapCoeffFiber_apply, NormFiber.bot_toNorm]
        by_cases hg : g = 1
        · subst hg; simp [h.map_zero]
        · have hnb : g ∉ (⊥ : Subgroup G) := by simpa [Subgroup.mem_bot] using hg
          simp [hnb, h.map_top] }
  dir_map f ν := mapCoeffFiber_dir h f ν
  inv_map f μ := mapCoeffFiber_inv h f μ

@[simp]
lemma coeffFormMorphism_mapObj {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (ν : NormFiber L G) : (coeffFormMorphism.{v, w} h).mapObj G ν = mapCoeffFiber h G ν := by rfl

/-- The functor `P : MCLCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` (`prop:coefficient`). -/
@[expose] noncomputable def proximityFunctor :
    MCLCat.{w} ⥤ CompleteNFCat GrpCat.{max u w} where
  obj L := ⟨proximityNoetherianForm.{max u w, w} L⟩
  map h := coeffFormMorphism.{max u w, w} h
  map_id L := by
    apply NoetherianFormMorphism.ext; funext G; apply BoundedLatticeHom.ext; intro ν
    let ν' : NormFiber L G := ν; change mapCoeffFiber (𝟙 L) G ν' = ν'; ext g; simp
  map_comp f g := by
    apply NoetherianFormMorphism.ext; funext G; apply BoundedLatticeHom.ext; intro ν
    let ν' : NormFiber _ G := ν
    change mapCoeffFiber (f ≫ g) G ν' = mapCoeffFiber g G (mapCoeffFiber f G ν'); ext x; simp

@[simp]
lemma proximityFunctor_obj_form (L : MCLCat.{w}) :
    (proximityFunctor.{u, w}.obj L).form = proximityNoetherianForm.{max u w, w} L := by rfl

@[simp]
lemma proximityFunctor_map {L M : MCLCat.{w}} (h : L ⟶ M) :
    proximityFunctor.{u, w}.map h = coeffFormMorphism.{max u w, w} h := by rfl

/-- Every component `P(h)_G` preserves arbitrary fibre joins (`prop:coefficient`). -/
theorem coeffFormMorphism_preserves_sSup {L M : MCLCat.{w}} (h : L ⟶ M) (G : GrpCat.{v})
    (S : Set (NormFiber L G)) :
    (coeffFormMorphism.{v, w} h).mapObj G (sSup S : NormFiber L G) =
      (sSup ((coeffFormMorphism.{v, w} h).mapObj G '' S) : NormFiber M G) :=
  mapCoeffFiber_sSup h G S

/-! ### Lemma 3.2: Pointwise determination on arbitrary groups (`lem:pointwise`) -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma mul_zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd x) with h | h
  · left; exact congrArg Multiplicative.ofAdd h
  · right; exact congrArg Multiplicative.ofAdd h

private def sgnZMod2 (ε : ZMod 2) : ℤ := if ε = 0 then 1 else -1

private lemma sgnZMod2_zero : sgnZMod2 0 = 1 := by decide

private lemma sgnZMod2_add (ε δ : ZMod 2) : sgnZMod2 (ε + δ) = sgnZMod2 ε * sgnZMod2 δ := by
  rcases zmod2_eq_zero_or_one ε with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one δ with rfl | rfl <;> decide

private lemma zmod2_add_self (ε : ZMod 2) : ε + ε = 0 := by
  rcases zmod2_eq_zero_or_one ε with rfl | rfl <;> decide

@[ext]
private structure DInfty where
  z : ℤ
  eps : ZMod 2

private instance instGroupDInfty : Group DInfty where
  mul a b := ⟨a.z + sgnZMod2 a.eps * b.z, a.eps + b.eps⟩
  one := ⟨0, 0⟩
  inv a := ⟨-(sgnZMod2 a.eps * a.z), a.eps⟩
  mul_assoc a b c := by
    ext
    · change a.z + sgnZMod2 a.eps * b.z + sgnZMod2 (a.eps + b.eps) * c.z =
        a.z + sgnZMod2 a.eps * (b.z + sgnZMod2 b.eps * c.z)
      rw [sgnZMod2_add]; ring
    · exact add_assoc a.eps b.eps c.eps
  one_mul a := by
    ext; · change 0 + sgnZMod2 0 * a.z = a.z; rw [sgnZMod2_zero]; ring
    · exact zero_add a.eps
  mul_one a := by
    ext; · change a.z + sgnZMod2 a.eps * 0 = a.z; ring
    · exact add_zero a.eps
  inv_mul_cancel a := by
    ext; · change -(sgnZMod2 a.eps * a.z) + sgnZMod2 a.eps * a.z = 0; ring
    · exact zmod2_add_self a.eps

private def dInftyR : DInfty := ⟨1, 0⟩
private def dInftyS : DInfty := ⟨0, 1⟩

private lemma dInftyS_mul_self : dInftyS * dInftyS = 1 := by
  ext; · change (0 : ℤ) + sgnZMod2 1 * 0 = 0; ring
  · change (1 : ZMod 2) + 1 = 0; decide

private lemma dInftyRS_mul_self : (dInftyR * dInftyS) * (dInftyR * dInftyS) = 1 := by
  ext
  · change (1 + sgnZMod2 0 * 0) + sgnZMod2 (0 + 1) * (1 + sgnZMod2 0 * 0) = 0
    rw [show sgnZMod2 (0 + 1) = -1 by decide]; ring
  · change ((0 : ZMod 2) + 1) + ((0 : ZMod 2) + 1) = 0; decide

private lemma dInftyRS_z : (dInftyR * dInftyS).z = 1 := by decide

private def uliftGroupNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G : Type v} [Group G] (ν : GroupNormVal L G) : GroupNormVal L (ULift.{u} G) where
  toFun x := ν x.down
  map_one' := ν.map_one
  map_inv' x := ν.map_inv x.down
  map_mul_le' x y := ν.map_mul_le x.down y.down

private def uliftDownHom {G : Type v} {H : Type*} [Group G] [Group H]
    (f : G →* H) : ULift.{u} G →* H where
  toFun x := f x.down
  map_one' := f.map_one
  map_mul' a b := f.map_mul a.down b.down

private def uliftHom {G : Type v} {H : Type*} [Group G] [Group H]
    (f : G →* H) : ULift.{u} G →* ULift.{u} H where
  toFun x := ULift.up (f x.down)
  map_one' := ULift.ext f.map_one
  map_mul' a b := ULift.ext (f.map_mul a.down b.down)

private def c2ToGroupHom {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else x
  map_one' := by simp
  map_mul' a b := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases mul_zmod2_cases a with rfl | rfl <;> rcases mul_zmod2_cases b with rfl | rfl <;>
      simp [h10, h11, hx]

@[simp]
private lemma c2ToGroupHom_gen {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    c2ToGroupHom x hx (Multiplicative.ofAdd (1 : ZMod 2)) = x := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [c2ToGroupHom, h10]

private def zToDInfty : Multiplicative ℤ →* DInfty where
  toFun n := ⟨Multiplicative.toAdd n, 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext
    · change Multiplicative.toAdd a + Multiplicative.toAdd b =
        Multiplicative.toAdd a + sgnZMod2 0 * Multiplicative.toAdd b
      rw [sgnZMod2_zero, one_mul]
    · exact (add_zero (0 : ZMod 2)).symm

private def zToGroupHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun n := g ^ (Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

private def dInftyNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (η : GroupNormVal L (Multiplicative ℤ)) : GroupNormVal L DInfty where
  toFun a := η (Multiplicative.ofAdd a.z)
  map_one' := η.map_one
  map_inv' a := by
    change η (Multiplicative.ofAdd (-(sgnZMod2 a.eps * a.z))) = η (Multiplicative.ofAdd a.z)
    rcases zmod2_eq_zero_or_one a.eps with h | h
    · have hs : sgnZMod2 a.eps = 1 := by rw [h]; decide
      rw [hs, one_mul]; exact η.map_inv (Multiplicative.ofAdd a.z)
    · have hs : sgnZMod2 a.eps = -1 := by rw [h]; decide
      rw [hs, neg_one_mul, neg_neg]
  map_mul_le' a b := by
    change η (Multiplicative.ofAdd (a.z + sgnZMod2 a.eps * b.z)) ≤
      η (Multiplicative.ofAdd a.z) + η (Multiplicative.ofAdd b.z)
    rw [ofAdd_add]
    have hmul := η.map_mul_le (Multiplicative.ofAdd a.z)
      (Multiplicative.ofAdd (sgnZMod2 a.eps * b.z))
    have heq : η (Multiplicative.ofAdd (sgnZMod2 a.eps * b.z)) =
        η (Multiplicative.ofAdd b.z) := by
      rcases zmod2_eq_zero_or_one a.eps with h | h
      · have hs : sgnZMod2 a.eps = 1 := by rw [h]; decide
        rw [hs, one_mul]
      · have hs : sgnZMod2 a.eps = -1 := by rw [h]; decide
        rw [hs, neg_one_mul]; exact η.map_inv (Multiplicative.ofAdd b.z)
    rwa [heq] at hmul

private lemma norm_r_eq_norm_rs {M : Type w} [CompleteLattice M] [AddCommMonoid M]
    (ω : GroupNormVal M DInfty) (hs : ω dInftyS = 0) : ω (dInftyR * dInftyS) = ω dInftyR := by
  apply le_antisymm
  · exact (ω.map_mul_le dInftyR dInftyS).trans (by simp [hs])
  · have hmul : (dInftyR * dInftyS) * dInftyS = dInftyR := by
      rw [mul_assoc, dInftyS_mul_self, mul_one]
    calc ω dInftyR = ω ((dInftyR * dInftyS) * dInftyS) := by rw [hmul]
      _ ≤ ω (dInftyR * dInftyS) + ω dInftyS := ω.map_mul_le _ _
      _ = ω (dInftyR * dInftyS) := by simp [hs]

/-- Bounded lattice homomorphism `L → M` extracted from a Noetherian form morphism
`T : U_L ⟶ U_M` via the fibre over `C_2` (`lem:pointwise`). -/
noncomputable def nfBoundedLatticeHom {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) :
    BoundedLatticeHom L M :=
  let C2 : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))
  let φ : BoundedLatticeHom (NormFiber L C2) (NormFiber M C2) := T.mapObj C2
  { toFun := fun a ↦ OrderDual.ofDual
      (normFiber_c2_ulift_orderIso.{max u w, w} M
        (φ ((normFiber_c2_ulift_orderIso.{max u w, w} L).symm (OrderDual.toDual a))))
    map_sup' := fun a b ↦ by
      change OrderDual.ofDual (normFiber_c2_ulift_orderIso M
        (φ ((normFiber_c2_ulift_orderIso L).symm (OrderDual.toDual a ⊓ OrderDual.toDual b)))) = _
      rw [map_inf, map_inf φ, map_inf]; rfl
    map_inf' := fun a b ↦ by
      change OrderDual.ofDual (normFiber_c2_ulift_orderIso M
        (φ ((normFiber_c2_ulift_orderIso L).symm (OrderDual.toDual a ⊔ OrderDual.toDual b)))) = _
      rw [map_sup, map_sup φ, map_sup]; rfl
    map_top' := by
      change OrderDual.ofDual (normFiber_c2_ulift_orderIso M
        (φ ((normFiber_c2_ulift_orderIso L).symm ⊥))) = ⊤
      rw [map_bot, map_bot φ, map_bot]; rfl
    map_bot' := by
      change OrderDual.ofDual (normFiber_c2_ulift_orderIso M
        (φ ((normFiber_c2_ulift_orderIso L).symm ⊤))) = ⊥
      rw [map_top, map_top φ, map_top]; rfl }

@[simp]
lemma nfBoundedLatticeHom_zero {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) : nfBoundedLatticeHom T 0 = 0 := by
  rw [mcl_zero_eq_bot, map_bot, mcl_zero_eq_bot]

lemma nfBoundedLatticeHom_c2 {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M))
    (ν : NormFiber L (ULift.{max u w} (Multiplicative (ZMod 2)))) :
    (T.mapObj (GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))) ν).toNorm
        (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) =
      nfBoundedLatticeHom T (ν.toNorm (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))) := by
  let C2 : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))
  let φ : BoundedLatticeHom (NormFiber L C2) (NormFiber M C2) := T.mapObj C2
  have h1 : OrderDual.toDual (ν.toNorm (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))) =
      normFiber_c2_ulift_orderIso.{max u w, w} L ν := rfl
  change OrderDual.ofDual (normFiber_c2_ulift_orderIso.{max u w, w} M (φ ν)) =
    OrderDual.ofDual (normFiber_c2_ulift_orderIso.{max u w, w} M
      (φ ((normFiber_c2_ulift_orderIso.{max u w, w} L).symm
        (OrderDual.toDual (ν.toNorm (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))))))))
  rw [h1, (normFiber_c2_ulift_orderIso.{max u w, w} L).symm_apply_apply ν]

lemma nfBoundedLatticeHom_pointwise {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M))
    {G : GrpCat.{max u w}} (ν : NormFiber L G) (g : G) :
    (T.mapObj G ν).toNorm g = nfBoundedLatticeHom T (ν.toNorm g) := by
  let C2 : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))
  let ZG : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative ℤ))
  let DG : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} DInfty)
  let gen : C2 := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  let oneZ : ZG := ULift.up (Multiplicative.ofAdd 1)
  have hZ : ∀ η : GroupNormVal L (Multiplicative ℤ),
      (T.mapObj ZG ⟨uliftGroupNorm η⟩).toNorm oneZ =
        nfBoundedLatticeHom T (η (Multiplicative.ofAdd 1)) := by
    intro η
    let lam : NormFiber L DG := ⟨uliftGroupNorm (dInftyNorm η)⟩
    let ω : GroupNormVal M DInfty :=
      { toFun := fun x ↦ (T.mapObj DG lam).toNorm (ULift.up x)
        map_one' := (T.mapObj DG lam).toNorm.map_one
        map_inv' := fun x ↦ (T.mapObj DG lam).toNorm.map_inv (ULift.up x)
        map_mul_le' := fun x y ↦ (T.mapObj DG lam).toNorm.map_mul_le (ULift.up x) (ULift.up y) }
    let fs : C2 ⟶ DG := GrpCat.ofHom (uliftHom (c2ToGroupHom dInftyS dInftyS_mul_self))
    let frs : C2 ⟶ DG :=
      GrpCat.ofHom (uliftHom (c2ToGroupHom (dInftyR * dInftyS) dInftyRS_mul_self))
    let fz : ZG ⟶ DG := GrpCat.ofHom (uliftHom zToDInfty)
    let ξ : NormFiber M.carrier DG := T.mapObj DG lam
    have hs : ω dInftyS = 0 := by
      have hinv := congrArg (fun ξ : NormFiber M C2 ↦ ξ.toNorm gen) (T.inv_map fs lam)
      change (T.mapObj C2 (inverseNorm L fs lam)).toNorm gen =
        (inverseNorm M fs ξ).toNorm gen at hinv
      rw [nfBoundedLatticeHom_c2 T _, inverseNorm_apply, inverseNorm_apply] at hinv
      have hl : lam.toNorm (fs.hom gen) = 0 := by
        simp [gen, lam, uliftGroupNorm, fs, uliftHom, dInftyNorm, dInftyS]
      have hr : ξ.toNorm.toFun (fs.hom gen) = ω dInftyS := by simp [ω, ξ, fs, uliftHom, gen]
      rw [hr, hl, nfBoundedLatticeHom_zero] at hinv; exact hinv.symm
    have hrs : ω (dInftyR * dInftyS) = nfBoundedLatticeHom T (η (Multiplicative.ofAdd 1)) := by
      have hinv := congrArg (fun ξ : NormFiber M C2 ↦ ξ.toNorm gen) (T.inv_map frs lam)
      change (T.mapObj C2 (inverseNorm L frs lam)).toNorm gen =
        (inverseNorm M frs ξ).toNorm gen at hinv
      rw [nfBoundedLatticeHom_c2 T _, inverseNorm_apply, inverseNorm_apply] at hinv
      have hl : lam.toNorm (frs.hom gen) = η (Multiplicative.ofAdd 1) := by
        simp [gen, lam, uliftGroupNorm, frs, uliftHom, dInftyNorm, dInftyRS_z]
      have hr : ξ.toNorm.toFun (frs.hom gen) = ω (dInftyR * dInftyS) := by
        simp [ω, ξ, frs, uliftHom, gen]
      rw [hr, hl] at hinv; exact hinv.symm
    have hr : ω dInftyR = nfBoundedLatticeHom T (η (Multiplicative.ofAdd 1)) :=
      (norm_r_eq_norm_rs ω hs).symm.trans hrs
    have hinvz := congrArg (fun ξ : NormFiber M ZG ↦ ξ.toNorm oneZ) (T.inv_map fz lam)
    change (T.mapObj ZG (inverseNorm L fz lam)).toNorm oneZ =
      (inverseNorm M fz ξ).toNorm oneZ at hinvz
    have hlz : inverseNorm L fz lam = ⟨uliftGroupNorm η⟩ := by
      ext ⟨n⟩; simp [inverseNorm_apply, lam, uliftGroupNorm, fz, uliftHom, zToDInfty, dInftyNorm]
    have hrz : (inverseNorm M fz ξ).toNorm oneZ = ω dInftyR := by
      rw [inverseNorm_apply]; simp [ω, ξ, fz, uliftHom, oneZ, zToDInfty, dInftyR]
    rw [hlz, hrz, hr] at hinvz; exact hinvz
  let ug : ZG ⟶ G := GrpCat.ofHom (uliftDownHom (zToGroupHom g))
  let η : GroupNormVal L (Multiplicative ℤ) :=
    { toFun := fun n ↦ ν.toNorm (zToGroupHom g n)
      map_one' := by simp
      map_inv' := fun n ↦ by simp
      map_mul_le' := fun a b ↦ by simpa [map_mul] using ν.toNorm.map_mul_le _ _ }
  have hinvg := congrArg (fun ξ : NormFiber M ZG ↦ ξ.toNorm oneZ) (T.inv_map ug ν)
  let ξG : NormFiber M.carrier G := T.mapObj G ν
  change (T.mapObj ZG (inverseNorm L ug ν)).toNorm oneZ =
    (inverseNorm M ug ξG).toNorm oneZ at hinvg
  have hlg : inverseNorm L ug ν = ⟨uliftGroupNorm η⟩ := by
    ext ⟨n⟩; simp [inverseNorm_apply, η, ug, uliftDownHom, uliftGroupNorm]
  have hrg : (inverseNorm M ug ξG).toNorm oneZ = ξG.toNorm.toFun g := by
    rw [inverseNorm_apply]; simp [ug, uliftDownHom, oneZ, zToGroupHom]
  rw [hlg, hrg, hZ η] at hinvg
  simpa [η, zToGroupHom] using hinvg.symm

/-- Every morphism `T : U_L ⟶ U_M` of Noetherian forms is given pointwise by a unique bounded
lattice homomorphism `h : L → M` (`lem:pointwise`). -/
theorem lem_pointwise {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) :
    ∃! h : BoundedLatticeHom L M, ∀ {G : GrpCat.{max u w}} (ν : NormFiber L G) (g : G),
      (T.mapObj G ν).toNorm g = h (ν.toNorm g) := by
  refine ⟨nfBoundedLatticeHom T, fun ν g ↦ nfBoundedLatticeHom_pointwise T ν g, ?_⟩
  intro h hh; ext a
  let C2 : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))
  let gen : C2 := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  have h1 := hh (⟨c2UliftNorm L a⟩ : NormFiber L C2) gen
  have h2 := nfBoundedLatticeHom_pointwise T (⟨c2UliftNorm L a⟩ : NormFiber L C2) gen
  have hgen : (c2UliftNorm L a) gen = a := c2Norm_gen L a
  rw [hgen] at h1 h2; exact h1.symm.trans h2

/-! ### Lemma 3.3: Preservation of coefficient addition (`lem:addition`) -/

private lemma v4_triangle {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a b : L) (g₁ g₂ h₁ h₂ : ZMod 2) :
    (if g₁ + h₁ = 0 then (if g₂ + h₂ = 0 then (0 : L) else b)
      else (if g₂ + h₂ = 0 then a else a + b)) ≤
      (if g₁ = 0 then (if g₂ = 0 then (0 : L) else b) else (if g₂ = 0 then a else a + b)) +
        (if h₁ = 0 then (if h₂ = 0 then (0 : L) else b)
          else (if h₂ = 0 then a else a + b)) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one g₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one g₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one h₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one h₂ with rfl | rfl <;>
    simp only [add_zero, zero_add, h11, h10, ↓reduceIte] <;>
    first
    | exact le_rfl
    | exact mcl_zero_le _
    | exact (mcl_left_le_add a b).trans (mcl_right_le_add b (a + b))
    | exact (mcl_right_le_add a b).trans (mcl_right_le_add a (a + b))
    | exact (mcl_left_le_add a b).trans (mcl_left_le_add (a + b) b)
    | exact (mcl_right_le_add a b).trans (mcl_left_le_add (a + b) a)
    | (rw [add_comm a b])

private def v4SumNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a b : L) : GroupNormVal L (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun g :=
    if (Multiplicative.toAdd g).1 = 0 then
      (if (Multiplicative.toAdd g).2 = 0 then 0 else b)
    else
      (if (Multiplicative.toAdd g).2 = 0 then a else a + b)
  map_one' := by simp
  map_inv' g := by
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by
      rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
    simp [hneg]
  map_mul_le' g h := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]; exact v4_triangle a b _ _ _ _

private def v4UliftNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a b : L) : GroupNormVal L (ULift.{max u w} (Multiplicative (ZMod 2 × ZMod 2))) :=
  uliftGroupNorm (v4SumNorm L a b)

@[simp]
private lemma v4UliftNorm_10 {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a b : L) : v4UliftNorm.{u, w} L a b (ULift.up (Multiplicative.ofAdd (1, 0))) = a := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [v4UliftNorm, uliftGroupNorm, v4SumNorm, h10]

@[simp]
private lemma v4UliftNorm_01 {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a b : L) : v4UliftNorm.{u, w} L a b (ULift.up (Multiplicative.ofAdd (0, 1))) = b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [v4UliftNorm, uliftGroupNorm, v4SumNorm, h10]

@[simp]
private lemma v4UliftNorm_11 {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a b : L) : v4UliftNorm.{u, w} L a b (ULift.up (Multiplicative.ofAdd (1, 1))) = a + b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [v4UliftNorm, uliftGroupNorm, v4SumNorm, h10]

private lemma v4UliftNorm_sup_eq {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] (a b : L) :
    (⟨v4UliftNorm.{u, w} L a ⊤⟩ ⊔ ⟨v4UliftNorm.{u, w} L ⊤ b⟩ :
        NormFiber L (ULift.{max u w} (Multiplicative (ZMod 2 × ZMod 2)))) =
      ⟨v4UliftNorm.{u, w} L a b⟩ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply le_antisymm
  · refine sup_le ?_ ?_ <;> intro ⟨g⟩ <;>
      rcases zmod2_eq_zero_or_one g.toAdd.1 with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one g.toAdd.2 with h2 | h2 <;>
      simp [v4UliftNorm, uliftGroupNorm, v4SumNorm, h1, h2, h10]
  · intro ⟨g⟩
    have hx := (le_sup_left : (⟨v4UliftNorm.{u, w} L a ⊤⟩ :
        NormFiber L (ULift.{max u w} (Multiplicative (ZMod 2 × ZMod 2)))) ≤
        ⟨v4UliftNorm.{u, w} L a ⊤⟩ ⊔ ⟨v4UliftNorm.{u, w} L ⊤ b⟩)
      (ULift.up (Multiplicative.ofAdd (1, 0)))
    have hy := (le_sup_right : (⟨v4UliftNorm.{u, w} L ⊤ b⟩ :
        NormFiber L (ULift.{max u w} (Multiplicative (ZMod 2 × ZMod 2)))) ≤
        ⟨v4UliftNorm.{u, w} L a ⊤⟩ ⊔ ⟨v4UliftNorm.{u, w} L ⊤ b⟩)
      (ULift.up (Multiplicative.ofAdd (0, 1)))
    simp only [v4UliftNorm_10, v4UliftNorm_01] at hx hy
    rcases zmod2_eq_zero_or_one g.toAdd.1 with ha1 | ha1 <;>
      rcases zmod2_eq_zero_or_one g.toAdd.2 with ha2 | ha2
    · have hg : g = Multiplicative.ofAdd (0, 0) :=
        Multiplicative.toAdd.injective (Prod.ext ha1 ha2)
      subst hg
      change (⟨v4UliftNorm.{u, w} L a ⊤⟩ ⊔ ⟨v4UliftNorm.{u, w} L ⊤ b⟩ :
          NormFiber L _).toNorm 1 ≤
        (v4UliftNorm.{u, w} L a b) (ULift.up (Multiplicative.ofAdd (0, 0)))
      rw [(⟨v4UliftNorm.{u, w} L a ⊤⟩ ⊔ ⟨v4UliftNorm.{u, w} L ⊤ b⟩ :
        NormFiber L _).toNorm.map_one]
      simp only [v4UliftNorm, uliftGroupNorm, v4SumNorm, toAdd_ofAdd, ↓reduceIte]
      exact le_rfl
    · have hg : g = Multiplicative.ofAdd (0, 1) :=
        Multiplicative.toAdd.injective (Prod.ext ha1 ha2)
      subst hg; simpa using hy
    · have hg : g = Multiplicative.ofAdd (1, 0) :=
        Multiplicative.toAdd.injective (Prod.ext ha1 ha2)
      subst hg; simpa using hx
    · have hg : g = Multiplicative.ofAdd (1, 1) :=
        Multiplicative.toAdd.injective (Prod.ext ha1 ha2)
      subst hg
      have hprod : (ULift.up (Multiplicative.ofAdd (1, 1)) :
          ULift.{max u w} (Multiplicative (ZMod 2 × ZMod 2))) =
          ULift.up (Multiplicative.ofAdd (1, 0)) * ULift.up (Multiplicative.ofAdd (0, 1)) := by
        apply ULift.down_injective; apply Multiplicative.toAdd.injective; simp
      rw [NormFiber.toNorm_mk, v4UliftNorm_11, hprod]
      exact ((⟨v4UliftNorm.{u, w} L a ⊤⟩ ⊔ ⟨v4UliftNorm.{u, w} L ⊤ b⟩ :
        NormFiber L _).toNorm.map_mul_le _ _).trans (mcl_add_le_add hx hy)

/-- The bounded lattice homomorphism `h : L → M` induced by `T : U_L ⟶ U_M` preserves
coefficient addition (`lem:addition`). -/
theorem lem_addition {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) (a b : L) :
    nfBoundedLatticeHom T (a + b) = nfBoundedLatticeHom T a + nfBoundedLatticeHom T b := by
  let V : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2 × ZMod 2)))
  let A : NormFiber L V := ⟨v4UliftNorm.{u, w} L a ⊤⟩
  let B : NormFiber L V := ⟨v4UliftNorm.{u, w} L ⊤ b⟩
  let xy : V := ULift.up (Multiplicative.ofAdd (1, 1))
  let φ : BoundedLatticeHom (NormFiber L V) (NormFiber M V) := T.mapObj V
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hTA : φ A = ⟨v4UliftNorm.{u, w} M (nfBoundedLatticeHom T a) ⊤⟩ := by
    ext ⟨g⟩
    have hpt : (φ A).toNorm.toFun ⟨g⟩ = nfBoundedLatticeHom T (A.toNorm ⟨g⟩) :=
      nfBoundedLatticeHom_pointwise T A ⟨g⟩
    rw [hpt]
    rcases zmod2_eq_zero_or_one g.toAdd.1 with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one g.toAdd.2 with h2 | h2 <;>
      simp [A, v4UliftNorm, uliftGroupNorm, v4SumNorm, h1, h2, h10, mcl_zero_eq_bot]
  have hTB : φ B = ⟨v4UliftNorm.{u, w} M ⊤ (nfBoundedLatticeHom T b)⟩ := by
    ext ⟨g⟩
    have hpt : (φ B).toNorm.toFun ⟨g⟩ = nfBoundedLatticeHom T (B.toNorm ⟨g⟩) :=
      nfBoundedLatticeHom_pointwise T B ⟨g⟩
    rw [hpt]
    rcases zmod2_eq_zero_or_one g.toAdd.1 with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one g.toAdd.2 with h2 | h2 <;>
      simp [B, v4UliftNorm, uliftGroupNorm, v4SumNorm, h1, h2, h10, mcl_zero_eq_bot]
  have hsup : (φ (A ⊔ B)).toNorm.toFun xy = (φ A ⊔ φ B).toNorm.toFun xy := by
    rw [map_sup φ]
  have hpt : (φ (A ⊔ B)).toNorm.toFun xy = nfBoundedLatticeHom T ((A ⊔ B).toNorm xy) :=
    nfBoundedLatticeHom_pointwise T (A ⊔ B) xy
  rw [hpt, v4UliftNorm_sup_eq a b, NormFiber.toNorm_mk, v4UliftNorm_11] at hsup
  rw [hTA, hTB, v4UliftNorm_sup_eq, NormFiber.toNorm_mk, v4UliftNorm_11] at hsup
  exact hsup

/-! ### Lemma 3.4: Preservation of arbitrary meets (`lem:arbitrarymeets`) -/

private lemma finset_sum_nonneg {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type*} (a : I → L) (s : Finset I) : 0 ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (mcl_zero_le (a i)).trans (by
      calc a i = a i + 0 := (add_zero _).symm
        _ ≤ a i + ∑ j ∈ s, a j := mcl_add_le_add_left ih _)

private lemma finset_sum_le_of_subset {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type*} (a : I → L) {s t : Finset I} (hst : s ⊆ t) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i := by
  classical
  rw [← Finset.sum_sdiff hst]
  calc ∑ i ∈ s, a i = 0 + ∑ i ∈ s, a i := (zero_add _).symm
    _ ≤ (∑ i ∈ t \ s, a i) + ∑ i ∈ s, a i := mcl_add_le_add_right (finset_sum_nonneg a _) _

private lemma finset_sum_union_le {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type*} [DecidableEq I] (a : I → L) (s t : Finset I) :
    ∑ i ∈ s ∪ t, a i ≤ (∑ i ∈ s, a i) + (∑ i ∈ t, a i) := by
  rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := s) (s₂ := t)), add_comm]
  exact mcl_add_le_add_left (finset_sum_le_of_subset a (by intro x hx; aesop)) _

private noncomputable def finsuppZMod2Norm {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type w} (a : I → L) :
    GroupNormVal L (Multiplicative (I →₀ ZMod 2)) where
  toFun f := ∑ i ∈ (Multiplicative.toAdd f).support, a i
  map_one' := by simp
  map_inv' f := by
    have hneg : -(Multiplicative.toAdd f) = Multiplicative.toAdd f := by
      ext i
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd f i) with h | h
      · simp [h]
      · rw [Finsupp.neg_apply, h]; decide
    change ∑ i ∈ (-Multiplicative.toAdd f).support, a i = _
    rw [hneg]
  map_mul_le' f g := by
    classical
    simp only [toAdd_mul]
    exact (finset_sum_le_of_subset a Finsupp.support_add).trans (finset_sum_union_le a _ _)

private noncomputable def finsuppZMod2UliftNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type w} (a : I → L) :
    GroupNormVal L (ULift.{u} (Multiplicative (I →₀ ZMod 2))) :=
  uliftGroupNorm (finsuppZMod2Norm a)

private noncomputable def parityHom (I : Type w) :
    GrpCat.of (ULift.{u} (Multiplicative (I →₀ ZMod 2))) ⟶
      GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2))) :=
  let φ : (I →₀ ZMod 2) →+ ZMod 2 := Finsupp.liftAddHom (fun _ : I ↦ AddMonoidHom.id (ZMod 2))
  GrpCat.ofHom
    { toFun := fun x ↦ ULift.up (Multiplicative.ofAdd (φ (Multiplicative.toAdd x.down)))
      map_one' := by apply ULift.down_injective; simp
      map_mul' := fun a b ↦ by
        apply ULift.down_injective; apply Multiplicative.toAdd.injective; simp }

private lemma parityHom_single (I : Type w) (i : I) :
    (parityHom.{u, w} I).hom
        (ULift.up (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2)))) =
      ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) := by
  apply ULift.down_injective; apply Multiplicative.toAdd.injective; simp [parityHom]

private lemma finsuppZMod2UliftNorm_single {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type w} (a : I → L) (i : I) :
    finsuppZMod2UliftNorm.{u, w} a
        (ULift.up (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2)))) = a i := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [finsuppZMod2UliftNorm, uliftGroupNorm, finsuppZMod2Norm, Finsupp.support_single, h1]

private lemma directNorm_parityHom_eq {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {I : Type w} (a : I → L) :
    directNorm L (parityHom.{u, w} I) ⟨finsuppZMod2UliftNorm.{u, w} a⟩ =
      ⟨c2UliftNorm.{max u w, w} L (⨅ i, a i)⟩ := by
  let gen : ULift.{max u w} (Multiplicative (ZMod 2)) :=
    ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  have hraw : rawDirect (parityHom.{u, w} I).hom (finsuppZMod2UliftNorm.{u, w} a) =
      c2UliftNorm.{max u w, w} L (⨅ i, a i) := by
    funext ⟨g⟩; rw [rawDirect_apply]
    rcases mul_zmod2_cases g with rfl | rfl
    · rw [show (ULift.up (1 : Multiplicative (ZMod 2)) :
          ULift.{max u w} (Multiplicative (ZMod 2))) = 1 from rfl,
        (c2UliftNorm.{max u w, w} L (⨅ i, a i)).map_one]
      refine le_antisymm ?_ (mcl_zero_le _)
      exact (iInf₂_le (f := fun x _ ↦ finsuppZMod2UliftNorm.{u, w} a x) 1
        (parityHom.{u, w} I).hom.map_one).trans_eq (finsuppZMod2UliftNorm.{u, w} a).map_one
    · change ⨅ x ∈ {x | (parityHom.{u, w} I).hom x = gen},
          finsuppZMod2UliftNorm.{u, w} a x = ⨅ i, a i
      apply le_antisymm
      · refine le_iInf fun i ↦ ?_
        exact (iInf₂_le (f := fun x _ ↦ finsuppZMod2UliftNorm.{u, w} a x)
          (ULift.up (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2))))
          (parityHom_single.{u, w} I i)).trans_eq (finsuppZMod2UliftNorm_single.{u, w} a i)
      · refine le_iInf₂ fun x hx ↦ ?_
        have hx0 : x.down.toAdd ≠ 0 := by
          intro h0
          have h1 : (parityHom.{u, w} I).hom x = 1 := by
            apply ULift.down_injective; apply Multiplicative.toAdd.injective; simp [parityHom, h0]
          rw [hx] at h1
          have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 :=
            fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
          exact hne (congrArg ULift.down h1)
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
        exact (iInf_le a i).trans <| (Finset.sum_singleton a i).symm.trans_le
          (finset_sum_le_of_subset a (Finset.singleton_subset_iff.mpr hi))
  ext ⟨g⟩; rw [directNorm_toNorm, hraw]
  exact (normClosure_le _ _).antisymm (le_normClosure (fun _ ↦ le_rfl) _)

private lemma boundedLatticeHom_map_sum {L M : MCLCat.{w}} (h : BoundedLatticeHom L M)
    (hadd : ∀ a b : L, h (a + b) = h a + h b) (hzero : h 0 = 0)
    {ι : Type*} (s : Finset ι) (f : ι → L) : h (∑ i ∈ s, f i) = ∑ i ∈ s, h (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hzero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

/-- The bounded lattice homomorphism `h : L → M` induced by `T : U_L ⟶ U_M` preserves
indexed infima (`lem:arbitrarymeets`). -/
theorem lem_arbitrarymeets_iInf {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) {I : Type w} (a : I → L) :
    nfBoundedLatticeHom T (⨅ i, a i) = ⨅ i, nfBoundedLatticeHom T (a i) := by
  let E : GrpCat.{max u w} := GrpCat.of (ULift.{u} (Multiplicative (I →₀ ZMod 2)))
  let C2 : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))
  let gen : C2 := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  let νI : NormFiber L E := ⟨finsuppZMod2UliftNorm.{u, w} a⟩
  let φ : BoundedLatticeHom (NormFiber L E) (NormFiber M E) := T.mapObj E
  have hTν : φ νI = ⟨finsuppZMod2UliftNorm.{u, w} (fun i ↦ nfBoundedLatticeHom T (a i))⟩ := by
    ext ⟨f⟩; change (T.mapObj E νI).toNorm ⟨f⟩ = _
    rw [nfBoundedLatticeHom_pointwise T νI ⟨f⟩]
    change nfBoundedLatticeHom T (∑ i ∈ f.toAdd.support, a i) =
      ∑ i ∈ f.toAdd.support, nfBoundedLatticeHom T (a i)
    exact boundedLatticeHom_map_sum (nfBoundedLatticeHom T) (lem_addition T)
      (nfBoundedLatticeHom_zero T) _ _
  have hdir := congrArg (fun ξ : NormFiber M C2 ↦ ξ.toNorm gen)
    (T.dir_map (parityHom.{u, w} I) νI)
  change (T.mapObj C2 (directNorm L (parityHom.{u, w} I) νI)).toNorm gen =
    (directNorm M (parityHom.{u, w} I) (φ νI)).toNorm gen at hdir
  rw [directNorm_parityHom_eq, nfBoundedLatticeHom_c2, NormFiber.toNorm_mk] at hdir
  have hgenL : (c2UliftNorm L (⨅ i, a i)) gen = ⨅ i, a i := c2Norm_gen L _
  rw [hgenL, hTν, directNorm_parityHom_eq, NormFiber.toNorm_mk] at hdir
  have hgenM : (c2UliftNorm M (⨅ i, nfBoundedLatticeHom T (a i))) gen =
      ⨅ i, nfBoundedLatticeHom T (a i) := c2Norm_gen M _
  rwa [hgenM] at hdir

/-- The bounded lattice homomorphism `h : L → M` induced by `T : U_L ⟶ U_M` preserves
arbitrary meets (`lem:arbitrarymeets`). -/
theorem lem_arbitrarymeets {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) (s : Set L) :
    nfBoundedLatticeHom T (sInf s) = sInf (nfBoundedLatticeHom T '' s) := by
  rw [sInf_eq_iInf', lem_arbitrarymeets_iInf T (Subtype.val : s → L), ← sInf_image']

/-! ### Theorem 3.5: Full and faithful embedding (`thm:full`) -/

/-- Recover an `MCLHom L M` from a morphism `T : U_L ⟶ U_M` of Noetherian forms
(`thm:full`). -/
noncomputable def nfToMCLHom {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) : L ⟶ M :=
  { toFun := nfBoundedLatticeHom T
    map_sInf' := lem_arbitrarymeets T
    map_sup' := fun a b ↦ map_sup (nfBoundedLatticeHom T) a b
    map_zero' := nfBoundedLatticeHom_zero T
    map_add' := lem_addition T }

@[simp]
lemma coeffFormMorphism_nfToMCLHom {L M : MCLCat.{w}}
    (T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
      (proximityNoetherianForm.{max u w, w} M)) :
    coeffFormMorphism.{max u w, w} (nfToMCLHom T) = T := by
  apply NoetherianFormMorphism.ext; funext G; apply BoundedLatticeHom.ext; intro ν
  let ν' : NormFiber L G := ν
  change mapCoeffFiber (nfToMCLHom T) G ν' = T.mapObj G ν'; ext g
  exact (nfBoundedLatticeHom_pointwise T ν' g).symm

/-- The functor `proximityFunctor : MCLCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` is full
(`thm:full`). -/
instance proximityFunctor_full : (proximityFunctor.{u, w}).Full where
  map_surjective T := ⟨nfToMCLHom T, coeffFormMorphism_nfToMCLHom T⟩

/-- The functor `proximityFunctor : MCLCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` is faithful
(`thm:full`). -/
instance proximityFunctor_faithful : (proximityFunctor.{u, w}).Faithful where
  map_injective {L M} h₁ h₂ heq := by
    let h₁' : MCLHom L M := h₁; let h₂' : MCLHom L M := h₂; change h₁' = h₂'; ext a
    let C2 : GrpCat.{max u w} := GrpCat.of (ULift.{max u w} (Multiplicative (ZMod 2)))
    let gen : C2 := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
    have hval := congrArg (fun T : NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
        (proximityNoetherianForm.{max u w, w} M) ↦
      (T.mapObj C2 (⟨c2UliftNorm L a⟩ : NormFiber L C2)).toNorm gen) heq
    change (mapCoeffFiber h₁ C2 ⟨c2UliftNorm L a⟩).toNorm gen =
      (mapCoeffFiber h₂ C2 ⟨c2UliftNorm L a⟩).toNorm gen at hval
    simp only [mapCoeffFiber_apply] at hval
    have hgen : (c2UliftNorm.{max u w, w} L a) gen = a := c2Norm_gen L a
    rwa [hgen] at hval

/-- Explicit equivalence between `MCLHom L M` and `NoetherianFormMorphism U_L U_M`
(`thm:full`). -/
noncomputable def proximityHomEquiv (L M : MCLCat.{w}) :
    (L ⟶ M) ≃
      NoetherianFormMorphism (proximityNoetherianForm.{max u w, w} L)
        (proximityNoetherianForm.{max u w, w} M) where
  toFun := coeffFormMorphism.{max u w, w}
  invFun := nfToMCLHom
  left_inv _ := (proximityFunctor.{u, w}).map_injective (coeffFormMorphism_nfToMCLHom _)
  right_inv := coeffFormMorphism_nfToMCLHom

/-! ### Corollary 3.6: Embeddings of meet-complete and join-complete lattices -/

/-- Category `CLmCat` of nontrivial complete lattices and maps preserving arbitrary meets and
finite joins (`cor:latticeembedding`). -/
structure CLmCat : Type (w + 1) where
  /-- Underlying complete lattice type. -/
  carrier : Type w
  /-- Complete lattice structure on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Nontriviality (`⊥ ≠ ⊤`). -/
  [instNontrivial : Nontrivial carrier]

instance instCompleteLatticeCLmCat (L : CLmCat.{w}) : CompleteLattice L.carrier :=
  L.instCompleteLattice

instance instNontrivialCLmCat (L : CLmCat.{w}) : Nontrivial L.carrier :=
  L.instNontrivial

instance : CoeSort CLmCat.{w} (Type w) := ⟨CLmCat.carrier⟩

/-- Morphism in `CLmCat`: preserves arbitrary meets, binary joins, and `⊥`. -/
@[ext]
structure CLmHom (L M : CLmCat.{w}) where
  /-- Underlying function `L → M`. -/
  toFun : L → M
  /-- Preservation of arbitrary meets. -/
  map_sInf' : ∀ s : Set L, toFun (sInf s) = sInf (toFun '' s)
  /-- Preservation of binary joins. -/
  map_sup' : ∀ a b : L, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥

instance {L M : CLmCat.{w}} : CoeFun (CLmHom L M) (fun _ ↦ L → M) := ⟨CLmHom.toFun⟩

@[simp] lemma CLmHom.map_sInf {L M : CLmCat.{w}} (h : CLmHom L M) (s : Set L) :
    h (sInf s) = sInf (h '' s) := h.map_sInf' s
@[simp] lemma CLmHom.map_sup {L M : CLmCat.{w}} (h : CLmHom L M) (a b : L) :
    h (a ⊔ b) = h a ⊔ h b := h.map_sup' a b
@[simp] lemma CLmHom.map_bot {L M : CLmCat.{w}} (h : CLmHom L M) : h ⊥ = ⊥ := h.map_bot'

instance instCategoryCLmCat : Category CLmCat.{w} where
  Hom L M := CLmHom L M
  id L := ⟨id, fun s ↦ by simp, fun _ _ ↦ rfl, rfl⟩
  comp f g :=
    ⟨fun x ↦ g (f x), fun s ↦ by simp [Set.image_image], fun a b ↦ by simp, by simp⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Category `CLjCat` of nontrivial complete lattices and maps preserving arbitrary joins and
finite meets (`cor:latticeembedding`). -/
structure CLjCat : Type (w + 1) where
  /-- Underlying complete lattice type. -/
  carrier : Type w
  /-- Complete lattice structure on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Nontriviality (`⊥ ≠ ⊤`). -/
  [instNontrivial : Nontrivial carrier]

instance instCompleteLatticeCLjCat (L : CLjCat.{w}) : CompleteLattice L.carrier :=
  L.instCompleteLattice

instance instNontrivialCLjCat (L : CLjCat.{w}) : Nontrivial L.carrier :=
  L.instNontrivial

instance : CoeSort CLjCat.{w} (Type w) := ⟨CLjCat.carrier⟩

/-- Morphism in `CLjCat`: preserves arbitrary joins, binary meets, and `⊤`. -/
@[ext]
structure CLjHom (A B : CLjCat.{w}) where
  /-- Underlying function `A → B`. -/
  toFun : A → B
  /-- Preservation of arbitrary joins. -/
  map_sSup' : ∀ s : Set A, toFun (sSup s) = sSup (toFun '' s)
  /-- Preservation of binary meets. -/
  map_inf' : ∀ a b : A, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of `⊤`. -/
  map_top' : toFun ⊤ = ⊤

instance {A B : CLjCat.{w}} : CoeFun (CLjHom A B) (fun _ ↦ A → B) := ⟨CLjHom.toFun⟩

@[simp] lemma CLjHom.map_sSup {A B : CLjCat.{w}} (h : CLjHom A B) (s : Set A) :
    h (sSup s) = sSup (h '' s) := h.map_sSup' s
@[simp] lemma CLjHom.map_inf {A B : CLjCat.{w}} (h : CLjHom A B) (a b : A) :
    h (a ⊓ b) = h a ⊓ h b := h.map_inf' a b
@[simp] lemma CLjHom.map_top {A B : CLjCat.{w}} (h : CLjHom A B) : h ⊤ = ⊤ := h.map_top'
@[simp] lemma CLjHom.map_bot {A B : CLjCat.{w}} (h : CLjHom A B) : h ⊥ = ⊥ := by
  simpa using h.map_sSup ∅

instance instCategoryCLjCat : Category CLjCat.{w} where
  Hom A B := CLjHom A B
  id A := ⟨id, fun s ↦ by simp, fun _ _ ↦ rfl, rfl⟩
  comp f g :=
    ⟨fun x ↦ g (f x), fun s ↦ by simp [Set.image_image], fun a b ↦ by simp, by simp⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Embedding `L ↦ (L, + = ⊔)` from `CLmCat` to `MCLCat` (`cor:latticeembedding`). -/
def clmToMCL : CLmCat.{w} ⥤ MCLCat.{w} where
  obj L := ⟨SupAdditive L⟩
  map {L M} f :=
    let f' : CLmHom L M := f
    { toFun := fun x ↦ ⟨f' x.val⟩
      map_sInf' := fun s ↦ SupAdditive.ext <| by
        change f' (sInf (SupAdditive.val '' s)) =
          sInf (SupAdditive.val '' ((fun x ↦ ⟨f' x.val⟩) '' s))
        rw [f'.map_sInf, Set.image_image, Set.image_image]
      map_sup' := fun a b ↦ SupAdditive.ext (f'.map_sup a.val b.val)
      map_zero' := SupAdditive.ext f'.map_bot
      map_add' := fun a b ↦ SupAdditive.ext (f'.map_sup a.val b.val) }
  map_id _ := by apply MCLHom.ext; rfl
  map_comp _ _ := by apply MCLHom.ext; rfl

instance clmToMCL_full : clmToMCL.{w}.Full where
  map_surjective {L M} g := by
    let g' : MCLHom ⟨SupAdditive L⟩ ⟨SupAdditive M⟩ := g
    refine ⟨{
      toFun := fun x ↦ (g' ⟨x⟩).val
      map_sInf' := fun s ↦ by
        have hg := congrArg SupAdditive.val (g'.map_sInf (SupAdditive.mk '' s))
        have hs1 : SupAdditive.val '' (SupAdditive.mk '' s) = s := by ext x; simp
        change (g' ⟨sInf (SupAdditive.val '' (SupAdditive.mk '' s))⟩).val =
          sInf (SupAdditive.val '' (g'.toFun '' (SupAdditive.mk '' s))) at hg
        rw [hs1, Set.image_image, Set.image_image] at hg; exact hg
      map_sup' := fun a b ↦ congrArg SupAdditive.val (g'.map_sup ⟨a⟩ ⟨b⟩)
      map_bot' := congrArg SupAdditive.val g'.map_zero }, ?_⟩
    apply MCLHom.ext; rfl

instance clmToMCL_faithful : clmToMCL.{w}.Faithful where
  map_injective {_ _} f₁ f₂ h := by
    let f₁' : CLmHom _ _ := f₁; let f₂' : CLmHom _ _ := f₂; change f₁' = f₂'
    ext x; exact congrArg (fun k : _ ⟶ _ ↦ (k.toFun ⟨x⟩).val) h

/-- The composite `CLmCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` is full
(`cor:latticeembedding`). -/
theorem clmProximity_full : (clmToMCL.{w} ⋙ proximityFunctor.{u, w}).Full := inferInstance

/-- The composite `CLmCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` is faithful
(`cor:latticeembedding`). -/
theorem clmProximity_faithful : (clmToMCL.{w} ⋙ proximityFunctor.{u, w}).Faithful := inferInstance

private lemma toDual_sInf_eq {A : Type*} [CompleteLattice A] (s : Set Aᵒᵈ) :
    OrderDual.ofDual (sInf s) = sSup (OrderDual.ofDual '' s) := by
  apply le_antisymm
  · rw [← OrderDual.toDual_le_toDual]; simp only [OrderDual.toDual_ofDual]
    exact le_sInf fun b hb ↦ OrderDual.toDual_le_toDual.mpr (le_sSup ⟨b, hb, rfl⟩)
  · refine sSup_le ?_; rintro _ ⟨b, hb, rfl⟩
    exact OrderDual.ofDual_le_ofDual.mpr (sInf_le hb)

private lemma toDual_sSup_eq {A : Type*} [CompleteLattice A] (s : Set A) :
    OrderDual.toDual (sSup s) = sInf (OrderDual.toDual '' s) := by
  apply le_antisymm
  · refine le_sInf ?_; rintro _ ⟨a, ha, rfl⟩
    exact OrderDual.toDual_le_toDual.mpr (le_sSup ha)
  · rw [← OrderDual.ofDual_le_ofDual]; simp only [OrderDual.ofDual_toDual]
    exact sSup_le fun a ha ↦ OrderDual.ofDual_le_ofDual.mpr (sInf_le ⟨a, ha, rfl⟩)

/-- Embedding `A ↦ (Aᵒᵈ, + = ⊔_{Aᵒᵈ})` from `CLjCat` to `MCLCat` (`cor:latticeembedding`). -/
def cljToMCL : CLjCat.{w} ⥤ MCLCat.{w} where
  obj A := ⟨SupAdditive Aᵒᵈ⟩
  map {A B} f :=
    let f' : CLjHom A B := f
    { toFun := fun x ↦ ⟨OrderDual.toDual (f' (OrderDual.ofDual x.val))⟩
      map_sInf' := fun s ↦ SupAdditive.ext <| by
        change OrderDual.toDual (f' (OrderDual.ofDual (sInf (SupAdditive.val '' s)))) =
          sInf (SupAdditive.val ''
            ((fun x ↦ ⟨OrderDual.toDual (f' (OrderDual.ofDual x.val))⟩) '' s))
        rw [toDual_sInf_eq, f'.map_sSup, Set.image_image, Set.image_image, toDual_sSup_eq,
          Set.image_image, Set.image_image]
      map_sup' := fun _ _ ↦ SupAdditive.ext (congrArg OrderDual.toDual (f'.map_inf _ _))
      map_zero' := SupAdditive.ext (congrArg OrderDual.toDual f'.map_top)
      map_add' := fun _ _ ↦ SupAdditive.ext (congrArg OrderDual.toDual (f'.map_inf _ _)) }
  map_id _ := by apply MCLHom.ext; rfl
  map_comp _ _ := by apply MCLHom.ext; rfl

instance cljToMCL_full : cljToMCL.{w}.Full where
  map_surjective {A B} g := by
    let g' : MCLHom ⟨SupAdditive Aᵒᵈ⟩ ⟨SupAdditive Bᵒᵈ⟩ := g
    refine ⟨{
      toFun := fun x ↦ OrderDual.ofDual (g' ⟨OrderDual.toDual x⟩).val
      map_sSup' := fun s ↦ by
        let S : Set (SupAdditive Aᵒᵈ) := (fun x ↦ ⟨OrderDual.toDual x⟩) '' s
        have hg := congrArg (fun y : SupAdditive Bᵒᵈ ↦ OrderDual.ofDual y.val) (g'.map_sInf S)
        have h1 : (sInf S).val = OrderDual.toDual (sSup s) := by
          change sInf (SupAdditive.val '' S) = OrderDual.toDual (sSup s)
          have himg : SupAdditive.val '' S = OrderDual.toDual '' s := by
            ext y; simp only [Set.mem_image, S]; constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact ⟨⟨OrderDual.toDual a⟩, ⟨a, ha, rfl⟩, rfl⟩
          rw [himg, ← toDual_sSup_eq]
        change OrderDual.ofDual (g' ⟨(sInf S).val⟩).val =
          OrderDual.ofDual (sInf (SupAdditive.val '' (g'.toFun '' S))) at hg
        rw [h1, toDual_sInf_eq, Set.image_image, Set.image_image, Set.image_image] at hg
        exact hg
      map_inf' := fun a b ↦
        congrArg (fun y : SupAdditive Bᵒᵈ ↦ OrderDual.ofDual y.val)
          (g'.map_sup ⟨OrderDual.toDual a⟩ ⟨OrderDual.toDual b⟩)
      map_top' :=
        congrArg (fun y : SupAdditive Bᵒᵈ ↦ OrderDual.ofDual y.val) g'.map_zero }, ?_⟩
    apply MCLHom.ext; rfl

instance cljToMCL_faithful : cljToMCL.{w}.Faithful where
  map_injective {_ _} f₁ f₂ h := by
    let f₁' : CLjHom _ _ := f₁; let f₂' : CLjHom _ _ := f₂; change f₁' = f₂'
    ext x; exact congrArg (fun k : _ ⟶ _ ↦ OrderDual.ofDual (k.toFun ⟨OrderDual.toDual x⟩).val) h

/-- The composite `CLjCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` is full
(`cor:latticeembedding`). -/
theorem cljProximity_full : (cljToMCL.{w} ⋙ proximityFunctor.{u, w}).Full := inferInstance

/-- The composite `CLjCat.{w} ⥤ CompleteNFCat GrpCat.{max u w}` is faithful
(`cor:latticeembedding`). -/
theorem cljProximity_faithful : (cljToMCL.{w} ⋙ proximityFunctor.{u, w}).Faithful := inferInstance

/-! ### Corollary 3.7 and Remark 3.8 (`cor:range`, `rem:infinite`) -/

/-- `U_L ≅ U_M` in `NFCat GrpCat` if and only if `L ≅ M` in `MCLCat` (`cor:range`). -/
theorem proximity_iso_iff_mcl_iso (L M : MCLCat.{w}) :
    Nonempty ((⟨proximityNoetherianForm.{max u w, w} L⟩ : NFCat GrpCat.{max u w}) ≅
        ⟨proximityNoetherianForm.{max u w, w} M⟩) ↔ Nonempty (L ≅ M) := by
  constructor
  · rintro ⟨e⟩
    let eC : proximityFunctor.{u, w}.obj L ≅ proximityFunctor.{u, w}.obj M :=
      { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
    exact ⟨(proximityFunctor.{u, w}).preimageIso eC⟩
  · rintro ⟨e⟩
    let eC := (proximityFunctor.{u, w}).mapIso e
    exact ⟨{ hom := eC.hom, inv := eC.inv,
             hom_inv_id := eC.hom_inv_id, inv_hom_id := eC.inv_hom_id }⟩

/-- The fibre of `U_L` over `C_2` has the same cardinality as `L` (`cor:range`). -/
def c2_fiber_equiv (L : MCLCat.{w}) :
    NormFiber L (ULift.{u} (Multiplicative (ZMod 2))) ≃ L :=
  (normFiber_c2_ulift_orderIso.{u, w} L).toEquiv.trans OrderDual.ofDual

/-- On `[0, ∞]`, ordinary addition and maximum yield non-isomorphic multiplicative complete
lattices (`cor:range`). -/
theorem ennreal_add_not_iso_sup :
    ¬ Nonempty (ennrealMCL ≅ (⟨SupAdditive ℝ≥0∞⟩ : MCLCat.{0})) := by
  rintro ⟨e⟩
  let h : MCLHom ennrealMCL ⟨SupAdditive ℝ≥0∞⟩ := e.hom
  let hinv : MCLHom ⟨SupAdditive ℝ≥0∞⟩ ennrealMCL := e.inv
  let oneE : ennrealMCL := (1 : ℝ≥0∞)
  have hidem : h (oneE + oneE) = h oneE := by
    rw [h.map_add]; exact SupAdditive.ext (sup_idem (a := (h oneE).val))
  have h11 : (1 + 1 : ℝ≥0∞) = 1 := by
    have hcon := congrArg hinv hidem
    have hc₁ : hinv (h (oneE + oneE)) = oneE + oneE :=
      congrArg (fun k : ennrealMCL ⟶ ennrealMCL ↦ k.toFun (oneE + oneE)) e.hom_inv_id
    have hc₂ : hinv (h oneE) = oneE :=
      congrArg (fun k : ennrealMCL ⟶ ennrealMCL ↦ k.toFun oneE) e.hom_inv_id
    rwa [hc₁, hc₂] at hcon
  norm_num at h11

/-- Consequently, `U_{[0,∞], +}` and `U_{[0,∞], max}` are non-isomorphic Noetherian forms
(`cor:range`). -/
theorem ennreal_proximity_not_iso_sup :
    ¬ Nonempty ((⟨proximityNoetherianForm.{u, 0} ennrealMCL⟩ : NFCat GrpCat.{u}) ≅
        ⟨proximityNoetherianForm.{u, 0} (⟨SupAdditive ℝ≥0∞⟩ : MCLCat.{0})⟩) := by
  intro h; exact ennreal_add_not_iso_sup ((proximity_iso_iff_mcl_iso.{u, 0} _ _).mp h)

/-- The `MCLHom` `h : ([0, ∞], max) → 2` sending finite elements to `0` and `∞` to `∞`
(`rem:infinite`). -/
noncomputable def ennrealSupToTwo :
    (⟨SupAdditive ℝ≥0∞⟩ : MCLCat.{0}) ⟶ twoMCL.{0} :=
  MCLHom.mk
    (fun t ↦ by classical exact if t.val = ⊤ then ⊤ else 0)
    (fun s ↦ by
      classical
      change (if (sInf s).val = ⊤ then (⊤ : twoMCL.{0}) else 0) = _
      by_cases hall : ∀ x ∈ s, x.val = ⊤
      · have hs : (sInf s).val = ⊤ := top_le_iff.mp <| le_sInf <| by
          rintro _ ⟨x, hx, rfl⟩; exact le_of_eq (hall x hx).symm
        simp only [hs, ↓reduceIte]
        refine le_antisymm (le_sInf ?_) le_top
        rintro _ ⟨x, hx, rfl⟩; simp only [hall x hx, ↓reduceIte, le_rfl]
      · push Not at hall; obtain ⟨x, hx, hne⟩ := hall
        have hs : (sInf s).val ≠ ⊤ := fun htop ↦
          hne (top_le_iff.mp (htop.symm.le.trans (sInf_le ⟨x, hx, rfl⟩)))
        simp only [hs, ↓reduceIte]
        exact le_antisymm (mcl_zero_le _) (sInf_le ⟨x, hx, by simp [hne]⟩))
    (fun a b ↦ by
      classical
      change (if a.val ⊔ b.val = ⊤ then (⊤ : twoMCL.{0}) else 0) =
        (if a.val = ⊤ then ⊤ else 0) ⊔ (if b.val = ⊤ then ⊤ else 0)
      by_cases ha : a.val = ⊤ <;> by_cases hb : b.val = ⊤ <;> simp [ha, hb, mcl_zero_eq_bot])
    (by classical simp)
    (fun a b ↦ by
      classical
      change (if a.val ⊔ b.val = ⊤ then (⊤ : twoMCL.{0}) else 0) =
        (if a.val = ⊤ then (⊤ : twoMCL.{0}) else 0) + (if b.val = ⊤ then ⊤ else 0)
      by_cases ha : a.val = ⊤ <;> by_cases hb : b.val = ⊤ <;> simp [ha, hb])

/-- The induced Noetherian form morphism `P(h) : U_{([0,∞], max)} ⟶ U_2` fails to preserve
arbitrary fibre meets over `C_2` (`rem:infinite`). -/
theorem rem_infinite_not_preserves_sInf :
    let T := coeffFormMorphism.{u, 0} ennrealSupToTwo
    let C2 : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))
    let ν : ℕ → NormFiber (⟨SupAdditive ℝ≥0∞⟩ : MCLCat.{0}) C2 :=
      fun n ↦ ⟨c2UliftNorm (SupAdditive ℝ≥0∞) ⟨(n : ℝ≥0∞)⟩⟩
    T.mapObj C2 (sInf (Set.range ν) : NormFiber _ C2) ≠
      (sInf (T.mapObj C2 '' Set.range ν) : NormFiber _ C2) := by
  intro T C2 ν heq
  let gen : C2 := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  have hval := congrArg (fun ξ : NormFiber twoMCL.{0} C2 ↦ ξ.toNorm gen) heq
  let h : MCLHom ⟨SupAdditive ℝ≥0∞⟩ twoMCL.{0} := ennrealSupToTwo
  have hlhs : (T.mapObj C2 (sInf (Set.range ν) : NormFiber _ C2)).toNorm gen = ⊤ := by
    have hs : (sInf (Set.range ν) : NormFiber _ C2).toNorm gen = ⊤ := by
      rw [NormFiber.sInf_apply]; apply SupAdditive.ext; apply top_le_iff.mp
      rw [← ENNReal.iSup_natCast]
      refine iSup_le fun n ↦ ?_
      have hle : (ν n).toNorm gen ≤ ⨆ η ∈ Set.range ν, η.toNorm gen :=
        le_iSup₂ (f := fun (η : NormFiber (SupAdditive ℝ≥0∞) C2) _ ↦ η.toNorm gen)
          (ν n) (Set.mem_range_self n)
      have hvaln : (ν n).toNorm gen = ⟨(n : ℝ≥0∞)⟩ := c2Norm_gen _ _
      rwa [hvaln] at hle
    change h ((sInf (Set.range ν) : NormFiber _ C2).toNorm gen) = ⊤
    rw [hs]; exact h.map_top
  have hrhs : (sInf (T.mapObj C2 '' Set.range ν) : NormFiber _ C2).toNorm gen = 0 := by
    rw [NormFiber.sInf_apply]
    refine le_antisymm (iSup₂_le ?_) (mcl_zero_le _)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change h ((ν n).toNorm gen) ≤ 0
    have hvaln : (ν n).toNorm gen = ⟨(n : ℝ≥0∞)⟩ := c2Norm_gen _ _
    rw [hvaln]
    classical
    change (if (n : ℝ≥0∞) = ⊤ then (⊤ : twoMCL.{0}) else 0) ≤ 0
    simp [ENNReal.natCast_ne_top n]
  rw [hlhs, hrhs, mcl_zero_eq_bot] at hval
  exact top_ne_bot hval

end Papers.arxiv_2611_11185
