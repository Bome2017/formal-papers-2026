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
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Future Directions: Tensor Level Sets, Pseudometric Groups, and Adjunctions

Formalization of Section 5 ("Future directions", lines 760--864) of Dayaram, Janelidze, and
Kerario's *On proximity subgroups of groups* (`arXiv:2611.11185v1`):
1. Idempotent level-set / tensor description (`eq:tensor`): `normFiber_orderIso_meetSubgroupMap`.
2. Arbitrary `L`-valued pseudometrics (`PMetGrp_L`, `V_L`): `PseudometricGrpVal`, `PMetFiber`,
   `PMetGrpCat`, `pseudometricNoetherianForm`, norms vs. left-invariant pseudometrics, and
   faithful `pmetFunctor : MCL ⥤ NF^c(Grp)`.
3. Obstructions for `V_L` and `Q`: non-conormal kernel on `C_4 → C_2`, inversion automorphism
   (`¬ pmetFunctor.Full`), raw direct image failure on `C_6 → C_3` over `ℝ≥0∞`, and
   non-existence of morphisms or `FormIso` between `GrpCat.noetherianForm` and `V_L`.
4. Reflection `R_L ⊣ I_L`: `inclusionNGrpToPMet`, `reflectPMetToNGrp`, adjunction, and
   non-commutation of `I_L` with direct images on `C_2 ↪ C_4`.

## Source correspondence

Corresponds to Section 5 (lines 760--864) of `paper.tex`.
-/

public section

namespace Papers.arxiv_2611_11185

open CategoryTheory
open scoped ENNReal

universe u w

/-! ### Idempotent tensor-product / sublevel-subgroup isomorphism (`eq:tensor`) -/

/-- A map `L → Subgroup G` preserving arbitrary meets (`eq:tensor`). -/
@[ext] structure MeetSubgroupMap (L : Type w) [CompleteLattice L] (G : Type u) [Group G] where
  /-- Underlying function `L → Subgroup G`. -/
  toFun : L → Subgroup G
  /-- Preservation of arbitrary meets. -/
  map_sInf' : ∀ s : Set L, toFun (sInf s) = ⨅ a ∈ s, toFun a

instance {L : Type w} [CompleteLattice L] (G : Type u) [Group G] :
    CoeFun (MeetSubgroupMap L G) (fun _ ↦ L → Subgroup G) := ⟨MeetSubgroupMap.toFun⟩
@[simp] lemma MeetSubgroupMap.map_sInf {L : Type w} [CompleteLattice L] {G : Type u} [Group G]
    (H : MeetSubgroupMap L G) (s : Set L) : H (sInf s) = ⨅ a ∈ s, H a := H.map_sInf' s
lemma MeetSubgroupMap.monotone {L : Type w} [CompleteLattice L] {G : Type u} [Group G]
    (H : MeetSubgroupMap L G) : Monotone H := fun a b hab ↦ by
  have hs := H.map_sInf {a, b}
  rw [show sInf {a, b} = a from by rw [sInf_pair, inf_eq_left.mpr hab]] at hs
  rw [hs]; exact iInf₂_le (f := fun x _ ↦ H x) b (by simp)
instance instPartialOrderMeetSubgroupMap (L : Type w) [CompleteLattice L] (G : Type u) [Group G] :
    PartialOrder (MeetSubgroupMap L G) where
  le H₁ H₂ := ∀ a : L, H₁ a ≤ H₂ a
  le_refl _ _ := le_rfl; le_trans _ _ _ h1 h2 a := (h1 a).trans (h2 a)
  le_antisymm _ _ h1 h2 := MeetSubgroupMap.ext (funext fun a ↦ (h1 a).antisymm (h2 a))
@[simp] lemma MeetSubgroupMap.le_iff {L : Type w} [CompleteLattice L] {G : Type u} [Group G]
    (H₁ H₂ : MeetSubgroupMap L G) : H₁ ≤ H₂ ↔ ∀ a : L, H₁ a ≤ H₂ a := Iff.rfl

/-- When coefficient addition is lattice join, `NormFiber L G` is order-isomorphic to
meet-preserving maps `L → Subgroup G` (`eq:tensor`, L766--783). -/
@[expose] noncomputable def normFiber_orderIso_meetSubgroupMap (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] (G : Type u) [Group G]
    (hidem : ∀ a b : L, a + b = a ⊔ b) : NormFiber L G ≃o MeetSubgroupMap L G where
  toFun ν :=
    { toFun := fun a ↦
        { carrier := {g : G | ν.toNorm g ≤ a}
          one_mem' := by simpa only [Set.mem_ofPred_eq, ν.toNorm.map_one] using mcl_zero_le a
          mul_mem' := fun {x y} hx hy ↦
            (ν.toNorm.map_mul_le x y).trans (by rw [hidem]; exact sup_le hx hy)
          inv_mem' := fun {x} hx ↦ by
            simpa only [Set.mem_ofPred_eq, GroupNormVal.map_inv] using hx }
      map_sInf' := fun s ↦ by ext g; simp [le_sInf_iff] }
  invFun H :=
    ⟨{ toFun := fun g ↦ sInf {a : L | g ∈ H a}
       map_one' := by
         rw [show {a : L | (1 : G) ∈ H a} = Set.univ from
           Set.eq_univ_iff_forall.mpr fun a ↦ (H a).one_mem, sInf_univ, mcl_zero_eq_bot]
       map_inv' := fun g ↦ by
         rw [show {a : L | g⁻¹ ∈ H a} = {a : L | g ∈ H a} from
           Set.ext fun a ↦ (H a).inv_mem_iff]
       map_mul_le' := fun g h ↦ by
         have mem_sInf : ∀ x : G, x ∈ H (sInf {a : L | x ∈ H a}) := fun x ↦ by
           simp only [H.map_sInf, Subgroup.mem_iInf]; exact fun a ha ↦ ha
         rw [hidem]; exact sInf_le ((H _).mul_mem (H.monotone le_sup_left (mem_sInf g))
           (H.monotone le_sup_right (mem_sInf h))) }⟩
  left_inv ν := by ext g; exact le_antisymm (sInf_le (le_refl _)) (le_sInf fun _ ha ↦ ha)
  right_inv H := by
    ext a g; change sInf {b : L | g ∈ H b} ≤ a ↔ g ∈ H a
    refine ⟨fun hle ↦ H.monotone hle ?_, fun hg ↦ sInf_le hg⟩
    simp only [H.map_sInf, Subgroup.mem_iInf]; exact fun b hb ↦ hb
  map_rel_iff' {ν μ} := by
    change (∀ a : L, ∀ g : G, ν.toNorm g ≤ a → μ.toNorm g ≤ a) ↔ ν ≤ μ
    rw [NormFiber.le_iff]
    exact ⟨fun h g ↦ h (ν.toNorm g) g le_rfl, fun h a g hg ↦ (h g).trans hg⟩

/-! ### `L`-valued pseudometrics and the category `PMetGrp_L` (`L800–834`) -/

/-- An arbitrary `L`-valued pseudometric on a type `G` (`L802–807`). -/
@[ext] structure PseudometricGrpVal (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : Type u) where
  /-- Underlying distance function `G → G → L`. -/
  toFun : G → G → L
  /-- Vanishing on the diagonal `d(x, x) = 0`. -/
  self_eq_zero' : ∀ x : G, toFun x x = 0
  /-- Symmetry `d(x, y) = d(y, x)`. -/
  symm' : ∀ x y : G, toFun x y = toFun y x
  /-- Triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`. -/
  triangle' : ∀ x y z : G, toFun x z ≤ toFun x y + toFun y z

section PMetAPI
variable {L : Type w} [CompleteLattice L] [AddCommMonoid L]

instance (G : Type u) : CoeFun (PseudometricGrpVal L G) (fun _ ↦ G → G → L) :=
  ⟨PseudometricGrpVal.toFun⟩
@[simp] lemma PseudometricGrpVal.self_eq_zero {G : Type u} (d : PseudometricGrpVal L G) (x : G) :
    d x x = 0 := d.self_eq_zero' x
lemma PseudometricGrpVal.symm {G : Type u} (d : PseudometricGrpVal L G) (x y : G) :
    d x y = d y x := d.symm' x y
lemma PseudometricGrpVal.triangle {G : Type u} (d : PseudometricGrpVal L G) (x y z : G) :
    d x z ≤ d x y + d y z := d.triangle' x y z

end PMetAPI

instance instPartialOrderPseudometricGrpVal (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : Type u) : PartialOrder (PseudometricGrpVal L G) where
  le d₁ d₂ := ∀ x y : G, d₁ x y ≤ d₂ x y
  le_refl _ _ _ := le_rfl; le_trans _ _ _ h1 h2 x y := (h1 x y).trans (h2 x y)
  le_antisymm _ _ h1 h2 :=
    PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ (h1 x y).antisymm (h2 x y))

section PMetAPI2
variable {L : Type w} [CompleteLattice L] [AddCommMonoid L]

@[simp] lemma PseudometricGrpVal.le_iff {G : Type u} (d₁ d₂ : PseudometricGrpVal L G) :
    d₁ ≤ d₂ ↔ ∀ x y : G, d₁ x y ≤ d₂ x y := Iff.rfl

/-- Pullback of an `L`-valued pseudometric along a map `f : G → H`. -/
@[expose] def PseudometricGrpVal.comap {G H : Type u} (f : G → H) (e : PseudometricGrpVal L H) :
    PseudometricGrpVal L G where
  toFun x y := e (f x) (f y); self_eq_zero' x := e.self_eq_zero (f x)
  symm' x y := e.symm (f x) (f y); triangle' x y z := e.triangle (f x) (f y) (f z)
@[simp] lemma PseudometricGrpVal.comap_apply {G H : Type u} (f : G → H)
    (e : PseudometricGrpVal L H) (x y : G) : e.comap f x y = e (f x) (f y) := rfl

section WithAdditive
variable [IsAdditiveMCL L]

/-- Pointwise supremum of a set of `L`-valued pseudometrics on `G` (`L813`). -/
@[expose] def PseudometricGrpVal.sSupPointwise {G : Type u} (S : Set (PseudometricGrpVal L G)) :
    PseudometricGrpVal L G where
  toFun x y := ⨆ d ∈ S, d x y
  self_eq_zero' x := by
    simp only [PseudometricGrpVal.self_eq_zero]
    exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (mcl_zero_le _)
  symm' x y := le_antisymm
    (iSup₂_le fun d hd ↦ (d.symm x y).le.trans (le_iSup₂ (f := fun e _ ↦ e y x) d hd))
    (iSup₂_le fun d hd ↦ (d.symm y x).le.trans (le_iSup₂ (f := fun e _ ↦ e x y) d hd))
  triangle' x y z := iSup₂_le fun d hd ↦ (d.triangle x y z).trans
    (mcl_add_le_add (le_iSup₂ (f := fun e _ ↦ e x y) d hd)
      (le_iSup₂ (f := fun e _ ↦ e y z) d hd))

/-- Pseudometric closure `c_G^met(u)`: the greatest pseudometric pointwise below `u` (`L813`). -/
@[expose] def pmetClosure {G : Type u} (u : G → G → L) : PseudometricGrpVal L G :=
  PseudometricGrpVal.sSupPointwise {d : PseudometricGrpVal L G | ∀ x y : G, d x y ≤ u x y}
lemma pmetClosure_le {G : Type u} (u : G → G → L) (x y : G) : pmetClosure u x y ≤ u x y :=
  iSup₂_le fun _ hd ↦ hd x y
lemma le_pmetClosure {G : Type u} {u : G → G → L} {d : PseudometricGrpVal L G}
    (hd : ∀ x y : G, d x y ≤ u x y) : d ≤ pmetClosure u := fun x y ↦
  le_iSup₂ (f := fun e (_ : e ∈ {e : PseudometricGrpVal L G | ∀ a b : G, e a b ≤ u a b}) ↦
    e x y) d hd

end WithAdditive
end PMetAPI2

/-- `{0, ⊤}`-valued pseudometric induced by an equivalence relation `r` on `G`. -/
@[expose] noncomputable def charPMet (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} (r : G → G → Prop) (hr : Equivalence r) :
    PseudometricGrpVal L G where
  toFun x y := by classical exact if r x y then 0 else ⊤
  self_eq_zero' x := by classical simp [hr.refl x]
  symm' x y := by
    classical by_cases hxy : r x y <;> by_cases hyx : r y x <;>
      first | exact absurd (hr.symm hxy) hyx | exact absurd (hr.symm hyx) hxy | simp [hxy, hyx]
  triangle' x y z := by
    classical by_cases hxz : r x z
    · simp only [hxz, ↓reduceIte]; exact mcl_zero_le _
    · by_cases hxy : r x y
      · have hyz : ¬ r y z := fun h ↦ hxz (hr.trans hxy h)
        simp only [hxz, hxy, hyz, ↓reduceIte, zero_add, le_refl]
      · simp only [hxz, hxy, ↓reduceIte, mcl_top_add, le_refl]

@[simp] lemma charPMet_apply_rel (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} {r : G → G → Prop} (hr : Equivalence r) {x y : G}
    (h : r x y) : charPMet L r hr x y = 0 := by
  classical change (if r x y then (0 : L) else ⊤) = 0; simp [h]
@[simp] lemma charPMet_apply_not_rel (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} {r : G → G → Prop} (hr : Equivalence r) {x y : G}
    (h : ¬ r x y) : charPMet L r hr x y = ⊤ := by
  classical change (if r x y then (0 : L) else ⊤) = ⊤; simp [h]

/-- Reverse-ordered fibre `V_L⁻¹(G)` of `L`-valued pseudometrics on `G` (`L813`). -/
@[ext] structure PMetFiber (L : Type w) [CompleteLattice L] [AddCommMonoid L] (G : Type u) where
  /-- Underlying `L`-valued pseudometric. -/
  toPMet : PseudometricGrpVal L G

@[simp] lemma PMetFiber.toPMet_mk {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u}
    (d : PseudometricGrpVal L G) : (PMetFiber.mk d).toPMet = d := rfl
lemma true_equiv {G : Type u} : Equivalence (fun _ _ : G ↦ True) :=
  ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

noncomputable instance instCompleteLatticePMetFiber (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] (G : Type u) : CompleteLattice (PMetFiber L G) where
  le d e := e.toPMet ≤ d.toPMet; le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h2.trans h1; le_antisymm _ _ h1 h2 := PMetFiber.ext (h2.antisymm h1)
  sup d e := ⟨pmetClosure (fun x y ↦ d.toPMet x y ⊓ e.toPMet x y)⟩
  le_sup_left _ _ x y := (pmetClosure_le _ x y).trans inf_le_left
  le_sup_right _ _ x y := (pmetClosure_le _ x y).trans inf_le_right
  sup_le _ _ _ h1 h2 := le_pmetClosure fun x y ↦ le_inf (h1 x y) (h2 x y)
  inf d e := ⟨PseudometricGrpVal.sSupPointwise {d.toPMet, e.toPMet}⟩
  inf_le_left d _ x y := le_iSup₂ (f := fun η _ ↦ η x y) d.toPMet (by simp)
  inf_le_right _ e x y := le_iSup₂ (f := fun η _ ↦ η x y) e.toPMet (by simp)
  le_inf _ _ _ h1 h2 x y := iSup₂_le fun η hη ↦ by
    rcases hη with rfl | rfl <;> [exact h1 x y; exact h2 x y]
  top := ⟨charPMet L (fun _ _ ↦ True) true_equiv⟩
  le_top _ x y := by rw [charPMet_apply_rel L true_equiv trivial]; exact mcl_zero_le _
  bot := ⟨charPMet L Eq eq_equivalence⟩
  bot_le d x y := by
    by_cases h : x = y
    · subst h; rw [charPMet_apply_rel L eq_equivalence rfl, d.toPMet.self_eq_zero]
    · rw [charPMet_apply_not_rel L eq_equivalence h]; exact le_top
  sSup S := ⟨pmetClosure (fun x y ↦ ⨅ d ∈ S, d.toPMet x y)⟩
  isLUB_sSup S := ⟨fun d hd x y ↦ (pmetClosure_le _ x y).trans (iInf₂_le d hd),
    fun _ hd ↦ le_pmetClosure fun x y ↦ le_iInf₂ fun e he ↦ hd he x y⟩
  sInf S := ⟨PseudometricGrpVal.sSupPointwise (PMetFiber.toPMet '' S)⟩
  isGLB_sInf S :=
    ⟨fun d hd x y ↦ le_iSup₂ (f := fun η _ ↦ η x y) d.toPMet ⟨d, hd, rfl⟩,
     fun _ hd x y ↦ iSup₂_le fun _ ⟨e, he, hre⟩ ↦ hre ▸ hd he x y⟩

section FiberAPI
variable {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
@[simp] lemma PMetFiber.le_iff {G : Type u} (d e : PMetFiber L G) :
    d ≤ e ↔ ∀ x y : G, e.toPMet x y ≤ d.toPMet x y := Iff.rfl
@[simp] lemma PMetFiber.top_apply {G : Type u} (x y : G) :
    (⊤ : PMetFiber L G).toPMet x y = 0 := charPMet_apply_rel L true_equiv trivial
lemma PMetFiber.bot_apply_eq {G : Type u} (x : G) :
    (⊥ : PMetFiber L G).toPMet x x = 0 := charPMet_apply_rel L eq_equivalence rfl
@[simp] lemma PMetFiber.bot_apply_ne {G : Type u} {x y : G} (h : x ≠ y) :
    (⊥ : PMetFiber L G).toPMet x y = ⊤ := charPMet_apply_not_rel L eq_equivalence h
@[simp] lemma PMetFiber.inf_apply {G : Type u} (d e : PMetFiber L G) (x y : G) :
    (d ⊓ e).toPMet x y = d.toPMet x y ⊔ e.toPMet x y := by
  change (PseudometricGrpVal.sSupPointwise {d.toPMet, e.toPMet}) x y = d.toPMet x y ⊔ e.toPMet x y
  refine le_antisymm (iSup₂_le fun η hη ↦ ?_)
    (sup_le (le_iSup₂ (f := fun η _ ↦ η x y) d.toPMet (by simp))
      (le_iSup₂ (f := fun η _ ↦ η x y) e.toPMet (by simp)))
  rcases hη with rfl | rfl <;> [exact le_sup_left; exact le_sup_right]
end FiberAPI

/-- Equivalence-relation pseudometric in `PMetFiber L G`. -/
@[expose] noncomputable def charPMetFiber (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} (r : G → G → Prop) (hr : Equivalence r) : PMetFiber L G :=
  ⟨charPMet L r hr⟩
@[simp] lemma charPMetFiber_apply_rel (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} {r : G → G → Prop} (hr : Equivalence r) {x y : G}
    (h : r x y) : (charPMetFiber L r hr).toPMet x y = 0 := charPMet_apply_rel L hr h
@[simp] lemma charPMetFiber_apply_not_rel (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} {r : G → G → Prop} (hr : Equivalence r) {x y : G}
    (h : ¬ r x y) : (charPMetFiber L r hr).toPMet x y = ⊤ := charPMet_apply_not_rel L hr h

private lemma charPMetFiber_le_iff (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : Type u} {r₁ r₂ : G → G → Prop}
    (h₁ : Equivalence r₁) (h₂ : Equivalence r₂) :
    charPMetFiber L r₁ h₁ ≤ charPMetFiber L r₂ h₂ ↔
      ∀ x y : G, r₁ x y → r₂ x y := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y ↦ ?_⟩
  · have hle := h x y; rw [charPMetFiber_apply_rel L h₁ hxy] at hle; by_contra hnot
    rw [charPMetFiber_apply_not_rel L h₂ hnot, mcl_zero_eq_bot] at hle
    exact top_ne_bot (top_le_iff.mp hle).symm
  · by_cases hxy : r₁ x y
    · rw [charPMetFiber_apply_rel L h₁ hxy, charPMetFiber_apply_rel L h₂ (h x y hxy)]
    · rw [charPMetFiber_apply_not_rel L h₁ hxy]; exact le_top

/-- Category `PMetGrp_L` of groups equipped with arbitrary `L`-valued pseudometrics (`L807`). -/
@[ext] structure PMetGrpCat (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    Type (max (u + 1) w) where
  /-- Underlying group object in `GrpCat`. -/
  grp : GrpCat.{u}
  /-- `L`-valued pseudometric on `grp`. -/
  pmet : PseudometricGrpVal L grp

/-- Nonexpansive group homomorphism `(G, d) → (H, e)` (`L807`). -/
@[ext] structure PMetGrpHom {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (X Y : PMetGrpCat.{u, w} L) where
  /-- Underlying group homomorphism. -/
  hom : X.grp ⟶ Y.grp
  /-- Nonexpansiveness condition `e(f(x), f(y)) ≤ d(x, y)`. -/
  nonexpansive : ∀ x y : X.grp, Y.pmet (hom.hom x) (hom.hom y) ≤ X.pmet x y

instance instCategoryPMetGrpCat (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    Category (PMetGrpCat.{u, w} L) where
  Hom X Y := PMetGrpHom X Y; id X := ⟨𝟙 X.grp, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x y ↦ (g.nonexpansive _ _).trans (f.nonexpansive x y)⟩
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

/-- Forgetful functor `V_L : PMetGrp_L ⥤ GrpCat` (`L807`). -/
@[expose] def forgetPMetGrp (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    PMetGrpCat.{u, w} L ⥤ GrpCat.{u} where
  obj X := X.grp; map f := f.hom; map_id _ := rfl; map_comp _ _ := rfl
instance instFaithfulForgetPMetGrp (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    (forgetPMetGrp L).Faithful where map_injective h := PMetGrpHom.ext h

/-- The forgetful functor `forgetPMetGrp L : PMetGrpCat L ⥤ GrpCat` is amnestic. -/
theorem forgetPMetGrp_amnestic (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {X Y : PMetGrpCat.{u, w} L} (e : X ≅ Y)
    (h : (forgetPMetGrp L).obj X = (forgetPMetGrp L).obj Y)
    (he : (forgetPMetGrp L).map e.hom = eqToHom h) : X = Y := by
  rcases X with ⟨GX, d⟩; rcases Y with ⟨GY, e'⟩; change GX = GY at h; subst h
  have h1 : e.hom.hom = 𝟙 GX := he
  have h2 : e.inv.hom = 𝟙 GX := by
    have hinv := congrArg PMetGrpHom.hom e.inv_hom_id
    change e.inv.hom ≫ e.hom.hom = 𝟙 GX at hinv; simpa [h1] using hinv
  have hpmet : d = e' := by
    ext x y; exact le_antisymm (by simpa [h2] using e.inv.nonexpansive x y)
      (by simpa [h1] using e.hom.nonexpansive x y)
  subst hpmet; rfl

/-- Raw fibre infimum `(r_f^met d)(a, b) = ⋀ { d(x, y) | f x = a ∧ f y = b }` (`L817`). -/
@[expose] def rawDirectPMet {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G H : Type u} (f : G → H) (d : PseudometricGrpVal L G) (a b : H) : L :=
  ⨅ x ∈ {x : G | f x = a}, ⨅ y ∈ {y : G | f y = b}, d x y

/-- Direct image `f_! d = c_H^met(r_f^met d)` of a pseudometric along `f : G ⟶ H` (`L816`). -/
@[expose] noncomputable def directPMet (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) (d : PMetFiber L G) : PMetFiber L H :=
  ⟨pmetClosure (rawDirectPMet f.hom d.toPMet)⟩

/-- Inverse image `f^* e(x, y) = e(fx, fy)` of a pseudometric along `f : G ⟶ H` (`L815`). -/
@[expose] def inversePMet (L : Type w) [CompleteLattice L] [AddCommMonoid L] {G H : GrpCat.{u}}
    (f : G ⟶ H) (e : PMetFiber L H) : PMetFiber L G := ⟨e.toPMet.comap f.hom⟩
@[simp] lemma inversePMet_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    {G H : GrpCat.{u}} (f : G ⟶ H) (e : PMetFiber L H) (x y : G) :
    (inversePMet L f e).toPMet x y = e.toPMet (f.hom x) (f.hom y) := rfl

/-- Adjunction `f_! d ≤ e ↔ d ≤ f^* e` in `PMetFiber` (`L815–818`). -/
theorem gc_directPMet_inversePMet (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    GaloisConnection (directPMet L f) (inversePMet L f) := by
  intro d e; rw [PMetFiber.le_iff, PMetFiber.le_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ le_pmetClosure fun a b ↦ ?_⟩
  · refine (h (f.hom x) (f.hom y)).trans ((pmetClosure_le _ _ _).trans ?_)
    exact (iInf₂_le (f := fun x' _ ↦ ⨅ y' ∈ {y' : G | f.hom y' = f.hom y}, d.toPMet x' y') x
      (show x ∈ {x' : G | f.hom x' = f.hom x} from rfl)).trans
      (iInf₂_le (f := fun y' _ ↦ d.toPMet x y') y
        (show y ∈ {y' : G | f.hom y' = f.hom y} from rfl))
  · refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_; subst hx; subst hy; exact h x y

/-- The subgroup form on `GrpCat` induced by `L`-valued pseudometrics (`L819`). -/
@[expose] noncomputable def pmetSubgroupForm (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] : SubgroupForm.{max u w} GrpCat.{u} where
  Sub G := PMetFiber L G; instLattice _ := inferInstance; instBoundedOrder _ := inferInstance
  dir f := directPMet L f; inv f := inversePMet L f; gc f := gc_directPMet_inversePMet L f
  dir_id G _ := (gc_directPMet_inversePMet L (𝟙 G)).l_unique (l' := id)
    (fun _ B ↦ by rw [show inversePMet L (𝟙 G) B = B by ext x y; simp]; rfl) (fun _ ↦ rfl)
  dir_comp f g _ := (gc_directPMet_inversePMet L (f ≫ g)).l_unique
    (l' := directPMet L g ∘ directPMet L f) (fun A B ↦ by
      rw [show inversePMet L (f ≫ g) B = inversePMet L f (inversePMet L g B) by ext x y; simp]
      exact ((gc_directPMet_inversePMet L f).compose (gc_directPMet_inversePMet L g)) A B)
    (fun _ ↦ rfl)

lemma imRel_equiv {G : Type u} [Group G] (A : Subgroup G) :
    Equivalence (fun x y : G ↦ x = y ∨ (x ∈ A ∧ y ∈ A)) where
  refl _ := Or.inl rfl
  symm := by rintro x y (rfl | ⟨hx, hy⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨hy, hx⟩]
  trans := by
    rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨_, hz⟩) <;>
      first | exact Or.inl rfl | exact Or.inr ⟨‹_›, hz⟩ | exact Or.inr ⟨hx, hy⟩
lemma kerRel_equiv {G H : GrpCat.{u}} (f : G ⟶ H) :
    Equivalence (fun x y : G ↦ f.hom x = f.hom y) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

private lemma pmetSubgroupForm_ker (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (pmetSubgroupForm.{u, w} L).ker f =
      (charPMetFiber L (fun x y : G ↦ f.hom x = f.hom y) (kerRel_equiv f) : PMetFiber L G) := by
  change inversePMet L f ⊥ = _; ext x y; rw [inversePMet_apply]
  by_cases h : f.hom x = f.hom y
  · rw [h, PMetFiber.bot_apply_eq]; exact (charPMetFiber_apply_rel L (kerRel_equiv f) h).symm
  · rw [PMetFiber.bot_apply_ne h]; exact (charPMetFiber_apply_not_rel L (kerRel_equiv f) h).symm

private lemma pmetSubgroupForm_im (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (pmetSubgroupForm.{u, w} L).im f =
      (charPMetFiber L (fun a b : H ↦ a = b ∨ (a ∈ f.hom.range ∧ b ∈ f.hom.range))
        (imRel_equiv f.hom.range) : PMetFiber L H) := by
  change directPMet L f ⊤ = _; apply le_antisymm
  · refine (gc_directPMet_inversePMet L f).l_le fun x y ↦ ?_
    rw [inversePMet_apply, PMetFiber.top_apply]
    exact le_of_eq (charPMetFiber_apply_rel L (imRel_equiv f.hom.range)
      (Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩))
  · intro a b; by_cases heq : a = b
    · subst heq; rw [charPMetFiber_apply_rel L (imRel_equiv f.hom.range) (Or.inl rfl),
        (directPMet L f ⊤).toPMet.self_eq_zero]
    · refine (pmetClosure_le _ a b).trans ?_
      by_cases hmem : a ∈ f.hom.range ∧ b ∈ f.hom.range
      · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hmem
        rw [charPMetFiber_apply_rel L
          (imRel_equiv f.hom.range) (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)]
        exact (iInf₂_le (f := fun x' _ ↦ ⨅ y' ∈ {y' : G | f.hom y' = b},
            (⊤ : PMetFiber L G).toPMet x' y') x hx).trans
          ((iInf₂_le (f := fun y' _ ↦ (⊤ : PMetFiber L G).toPMet x y') y hy).trans (by simp))
      · rw [charPMetFiber_apply_not_rel L (imRel_equiv f.hom.range) (not_or.mpr ⟨heq, hmem⟩)]
        exact le_top

private lemma directPMet_inversePMet_of_surjective (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H}
    (hp : Function.Surjective p.hom) (e : PMetFiber L H) :
    directPMet L p (inversePMet L p e) = e := by
  apply le_antisymm ((gc_directPMet_inversePMet L p).l_u_le e)
  intro a b; obtain ⟨x, rfl⟩ := hp a; obtain ⟨y, rfl⟩ := hp b
  exact (pmetClosure_le _ _ _).trans
    ((iInf₂_le (f := fun x' _ ↦ ⨅ y' ∈ {y' : G | p.hom y' = p.hom y},
      (inversePMet L p e).toPMet x' y') x (show x ∈ {x' : G | p.hom x' = p.hom x} from rfl)).trans
      ((iInf₂_le (f := fun y' _ ↦ (inversePMet L p e).toPMet x y') y
        (show y ∈ {y' : G | p.hom y' = p.hom y} from rfl)).trans_eq rfl))

private lemma inversePMet_directPMet_of_surjective (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] {G H : GrpCat.{u}} {p : G ⟶ H}
    (hp : Function.Surjective p.hom) (d : PMetFiber L G) :
    inversePMet L p (directPMet L p d) =
      d ⊔ ((pmetSubgroupForm.{u, w} L).ker p : PMetFiber L G) := by
  apply le_antisymm _ (sup_le ((gc_directPMet_inversePMet L p).le_u_l d)
    ((pmetSubgroupForm L).inv_mono p bot_le))
  let ξ : PMetFiber L G := d ⊔ ((pmetSubgroupForm.{u, w} L).ker p : PMetFiber L G)
  have hker : ∀ x y : G, p.hom x = p.hom y → ξ.toPMet x y = 0 := fun x y hxy ↦ by
    have hle := (le_sup_right : ((pmetSubgroupForm.{u, w} L).ker p : PMetFiber L G) ≤ ξ) x y
    rw [pmetSubgroupForm_ker] at hle
    exact le_antisymm (hle.trans_eq (charPMetFiber_apply_rel L (kerRel_equiv p) hxy))
      (mcl_zero_le _)
  have hle : ∀ a₁ a₂ b₁ b₂ : G, p.hom a₁ = p.hom a₂ → p.hom b₁ = p.hom b₂ →
      ξ.toPMet a₂ b₂ ≤ ξ.toPMet a₁ b₁ := fun a₁ a₂ b₁ b₂ ha hb ↦
    ((ξ.toPMet.triangle a₂ a₁ b₂).trans
      (mcl_add_le_add_left (ξ.toPMet.triangle a₁ b₁ b₂) _)).trans_eq
      (by rw [hker a₂ a₁ ha.symm, hker b₁ b₂ hb, zero_add, add_zero])
  let s : H → G := fun h ↦ Classical.choose (hp h)
  have hs : ∀ h : H, p.hom (s h) = h := fun h ↦ Classical.choose_spec (hp h)
  let e : PMetFiber L H := ⟨{
    toFun := fun a b ↦ ξ.toPMet (s a) (s b)
    self_eq_zero' := fun a ↦ ξ.toPMet.self_eq_zero (s a)
    symm' := fun a b ↦ ξ.toPMet.symm (s a) (s b)
    triangle' := fun a b c ↦ ξ.toPMet.triangle (s a) (s b) (s c) }⟩
  have hinv_eq : inversePMet L p e = ξ := by
    ext x y; exact le_antisymm (hle x (s (p.hom x)) y (s (p.hom y)) (hs _).symm (hs _).symm)
      (hle (s (p.hom x)) x (s (p.hom y)) y (hs _) (hs _))
  exact ((gc_directPMet_inversePMet L p).monotone_u
    ((gc_directPMet_inversePMet L p _ _).mpr (hinv_eq ▸ le_sup_left))).trans_eq hinv_eq

private noncomputable def extendPMetByTop (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} (A : Set G) (d : PseudometricGrpVal L A) :
    PseudometricGrpVal L G where
  toFun x y := by classical exact
    if h : x ∈ A ∧ y ∈ A then d ⟨x, h.1⟩ ⟨y, h.2⟩ else if x = y then 0 else ⊤
  self_eq_zero' x := by classical by_cases h : x ∈ A <;> simp [h]
  symm' x y := by
    classical by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, d.symm, eq_comm]
  triangle' x y z := by
    classical by_cases hxz : x ∈ A ∧ z ∈ A
    · by_cases hy : y ∈ A
      · simp only [hxz.1, hxz.2, hy, and_self, ↓reduceDIte]
        exact d.triangle ⟨x, hxz.1⟩ ⟨y, hy⟩ ⟨z, hxz.2⟩
      · have hne : x ≠ y := fun h ↦ hy (h ▸ hxz.1); simp [hxz.1, hxz.2, hy, hne]
    · by_cases heq : x = z
      · subst heq; by_cases hx : x ∈ A <;> simp [hx, mcl_zero_le]
      · by_cases hxy : x ∈ A ∧ y ∈ A
        · have hne : y ≠ z := fun h ↦ hxz ⟨hxy.1, h ▸ hxy.2⟩
          simp [hxz, show ¬ (y ∈ A ∧ z ∈ A) from fun h ↦ hxz ⟨hxy.1, h.2⟩, hne]
        · by_cases hxyeq : x = y
          · subst hxyeq; simp [hxz, heq]
          · simp [hxz, hxy, hxyeq]

private lemma dir_subtype_eq_extendPMetByTop (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (d : PMetFiber L A) :
    directPMet L (GrpCat.ofHom A.subtype) d = ⟨extendPMetByTop L (A : Set G) d.toPMet⟩ := by
  ext x y; apply le_antisymm
  · by_cases hxy : x ∈ A ∧ y ∈ A
    · refine (pmetClosure_le _ x y).trans ?_
      have hm : extendPMetByTop L (A : Set G) d.toPMet x y =
          d.toPMet ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ := by classical simp [extendPMetByTop, hxy]
      rw [hm]
      exact (iInf₂_le (f := fun (u : A) _ ↦ ⨅ (v : A) (_ : v.1 = y), d.toPMet u v)
        ⟨x, hxy.1⟩ (show (⟨x, hxy.1⟩ : A).1 = x from rfl)).trans
        (iInf₂_le (f := fun (v : A) _ ↦ d.toPMet ⟨x, hxy.1⟩ v) ⟨y, hxy.2⟩
          (show (⟨y, hxy.2⟩ : A).1 = y from rfl))
    · by_cases heq : x = y
      · subst heq; change (pmetClosure (rawDirectPMet _ d.toPMet)) x x ≤ _
        rw [(pmetClosure _).self_eq_zero, (extendPMetByTop _ _ _).self_eq_zero]
      · have hnm : extendPMetByTop L (A : Set G) d.toPMet x y = ⊤ := by
          classical simp [extendPMetByTop, hxy, heq]
        rw [hnm]; exact le_top
  · refine (le_pmetClosure (u := rawDirectPMet (GrpCat.ofHom A.subtype).hom d.toPMet)
      (d := extendPMetByTop L (A : Set G) d.toPMet) fun a b ↦ ?_) x y
    by_cases hab : a ∈ A ∧ b ∈ A
    · have hm : extendPMetByTop L (A : Set G) d.toPMet a b =
          d.toPMet ⟨a, hab.1⟩ ⟨b, hab.2⟩ := by classical simp [extendPMetByTop, hab]
      rw [hm]; refine le_iInf₂ fun (u : A) hu ↦ le_iInf₂ fun (v : A) hv ↦ ?_
      rw [show u = ⟨a, hab.1⟩ from Subtype.ext hu, show v = ⟨b, hab.2⟩ from Subtype.ext hv]
    · by_cases heq : a = b
      · subst heq; rw [(extendPMetByTop _ _ _).self_eq_zero]; exact mcl_zero_le _
      · have hnm : extendPMetByTop L (A : Set G) d.toPMet a b = ⊤ := by
          classical simp [extendPMetByTop, hab, heq]
        rw [hnm]; exact le_iInf₂ fun (u : A) hu ↦ le_iInf₂ fun (v : A) hv ↦
          absurd ⟨hu ▸ u.2, hv ▸ v.2⟩ hab

private lemma inversePMet_directPMet_of_subtype (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (d : PMetFiber L A) :
    inversePMet L (GrpCat.ofHom A.subtype) (directPMet L (GrpCat.ofHom A.subtype) d) = d := by
  ext x y; rw [inversePMet_apply, dir_subtype_eq_extendPMetByTop]
  classical simp [extendPMetByTop, x.2, y.2]

private lemma directPMet_inversePMet_of_subtype (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : GrpCat.{u}} (A : Subgroup G) (e : PMetFiber L G) :
    directPMet L (GrpCat.ofHom A.subtype) (inversePMet L (GrpCat.ofHom A.subtype) e) =
      e ⊓ ((pmetSubgroupForm.{u, w} L).im (GrpCat.ofHom A.subtype) : PMetFiber L G) := by
  ext x y; rw [dir_subtype_eq_extendPMetByTop, PMetFiber.toPMet_mk, pmetSubgroupForm_im,
    PMetFiber.inf_apply, GrpCat.hom_ofHom, Subgroup.range_subtype]
  by_cases hxy : x ∈ A ∧ y ∈ A
  · have hm : extendPMetByTop L (A : Set G) (inversePMet L (GrpCat.ofHom A.subtype) e).toPMet x y =
        e.toPMet x y := by classical simp [extendPMetByTop, hxy]
    rw [hm, charPMetFiber_apply_rel L (imRel_equiv A) (Or.inr hxy), mcl_zero_eq_bot, sup_bot_eq]
  · by_cases heq : x = y
    · subst heq; rw [(extendPMetByTop _ _ _).self_eq_zero, e.toPMet.self_eq_zero,
        charPMetFiber_apply_rel L (imRel_equiv A) (Or.inl rfl), sup_idem]
    · have hnm : extendPMetByTop L (A : Set G)
          (inversePMet L (GrpCat.ofHom A.subtype) e).toPMet x y = ⊤ := by
        classical simp [extendPMetByTop, hxy, heq]
      rw [hnm, charPMetFiber_apply_not_rel L (imRel_equiv A) (not_or.mpr ⟨heq, hxy⟩),
        sup_top_eq]

private lemma pmet_isEmbeddingOf_subtype (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} (A : Subgroup G) :
    (pmetSubgroupForm.{u, w} L).IsEmbeddingOf (GrpCat.ofHom A.subtype)
      ((pmetSubgroupForm.{u, w} L).im (GrpCat.ofHom A.subtype)) := by
  refine ⟨le_rfl, fun {U} f hf ↦ ?_⟩
  change (pmetSubgroupForm.{u, w} L).im f ≤
    (pmetSubgroupForm.{u, w} L).im (GrpCat.ofHom A.subtype) at hf
  rw [pmetSubgroupForm_im, pmetSubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype] at hf
  change charPMetFiber L _ (imRel_equiv f.hom.range) ≤ charPMetFiber L _ (imRel_equiv A) at hf
  rw [charPMetFiber_le_iff] at hf
  have hsub : f.hom.range ≤ A := by
    rintro _ ⟨u, rfl⟩
    rcases hf (f.hom u) 1 (Or.inr ⟨⟨u, rfl⟩, ⟨1, map_one f.hom⟩⟩) with h1 | ⟨hu, _⟩
    · rw [h1]; exact A.one_mem
    · exact hu
  refine ⟨GrpCat.ofHom (f.hom.codRestrict A (fun u ↦ hsub ⟨u, rfl⟩)), rfl, ?_⟩
  intro u hu; ext x; exact congrArg (fun k : U ⟶ G ↦ k x) hu

private lemma pmet_isProjectionOf_mk' (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G : GrpCat.{u}} (N : Subgroup G) [N.Normal] :
    (pmetSubgroupForm.{u, w} L).IsProjectionOf (GrpCat.ofHom (QuotientGroup.mk' N))
      ((pmetSubgroupForm.{u, w} L).ker (GrpCat.ofHom (QuotientGroup.mk' N))) := by
  refine ⟨le_rfl, fun {V} g hg ↦ ?_⟩
  change (pmetSubgroupForm.{u, w} L).ker (GrpCat.ofHom (QuotientGroup.mk' N)) ≤
    (pmetSubgroupForm.{u, w} L).ker g at hg
  rw [pmetSubgroupForm_ker, pmetSubgroupForm_ker] at hg
  change charPMetFiber L _ (kerRel_equiv _) ≤ charPMetFiber L _ (kerRel_equiv g) at hg
  rw [charPMetFiber_le_iff] at hg
  have hker : N ≤ g.hom.ker := fun n hn ↦ MonoidHom.mem_ker.mpr <| by
    simpa only [map_one] using hg n 1 (by simp [QuotientGroup.eq_one_iff, hn])
  refine ⟨GrpCat.ofHom (QuotientGroup.lift N g.hom (fun x hx ↦ hker hx)), rfl, ?_⟩
  intro v hv; apply GrpCat.hom_ext; apply MonoidHom.ext; intro q
  induction q using QuotientGroup.induction_on with | H x =>
    exact congrArg (fun k : G ⟶ V ↦ k x) hv

private lemma pmet_ker_mk'_eq (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    (pmetSubgroupForm.{u, w} L).ker (GrpCat.ofHom (QuotientGroup.mk' f.hom.ker)) =
      (pmetSubgroupForm.{u, w} L).ker f := by
  apply PMetFiber.ext; apply PseudometricGrpVal.ext; funext x y
  rw [pmetSubgroupForm_ker, pmetSubgroupForm_ker]
  have heq : ((GrpCat.ofHom (QuotientGroup.mk' f.hom.ker)).hom x =
      (GrpCat.ofHom (QuotientGroup.mk' f.hom.ker)).hom y) ↔ (f.hom x = f.hom y) := by
    simp [QuotientGroup.eq, inv_mul_eq_one]
  by_cases h : f.hom x = f.hom y
  · rw [charPMetFiber_apply_rel L (kerRel_equiv _) (heq.mpr h),
      charPMetFiber_apply_rel L (kerRel_equiv f) h]
  · rw [charPMetFiber_apply_not_rel L (kerRel_equiv _) (fun h' ↦ h (heq.mp h')),
      charPMetFiber_apply_not_rel L (kerRel_equiv f) h]

/-- For every nontrivial additive MCL `L`, `pmetSubgroupForm L` is a Noetherian form on `GrpCat`
(`L819–825`). -/
@[expose] noncomputable def pseudometricNoetherianForm (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] [Nontrivial L] : NoetherianForm.{max u w} GrpCat.{u} :=
  NoetherianForm.mkOfSomeFactorization (pmetSubgroupForm.{u, w} L)
    (fun {G H} f e ↦ by
      let e' : PMetFiber L H := e
      let p : G ⟶ GrpCat.of f.hom.range := GrpCat.ofHom f.hom.rangeRestrict
      let i : GrpCat.of f.hom.range ⟶ H := GrpCat.ofHom f.hom.range.subtype
      have hf : f = p ≫ i := by ext x; rfl
      change directPMet L f (inversePMet L f e') =
        e' ⊓ ((pmetSubgroupForm.{u, w} L).im f : PMetFiber L H)
      calc directPMet L f (inversePMet L f e')
            = directPMet L i (directPMet L p (inversePMet L p (inversePMet L i e'))) := by
              conv_lhs => rw [hf,
                show ∀ s, directPMet L (p ≫ i) s = directPMet L i (directPMet L p s) from
                  (pmetSubgroupForm L).dir_comp p i,
                show inversePMet L (p ≫ i) e' = inversePMet L p (inversePMet L i e') by
                  ext x y; simp]
        _ = directPMet L i (inversePMet L i e') := by
          rw [directPMet_inversePMet_of_surjective L f.hom.rangeRestrict_surjective]
        _ = e' ⊓ ((pmetSubgroupForm L).im i : PMetFiber L H) :=
          directPMet_inversePMet_of_subtype L f.hom.range e'
        _ = e' ⊓ ((pmetSubgroupForm L).im f : PMetFiber L H) := by
          rw [pmetSubgroupForm_im, pmetSubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype])
    (fun {G H} f d ↦ by
      let d' : PMetFiber L G := d
      let p : G ⟶ GrpCat.of f.hom.range := GrpCat.ofHom f.hom.rangeRestrict
      let i : GrpCat.of f.hom.range ⟶ H := GrpCat.ofHom f.hom.range.subtype
      have hf : f = p ≫ i := by ext x; rfl
      have hker : ((pmetSubgroupForm.{u, w} L).ker p : PMetFiber L G) =
          (pmetSubgroupForm.{u, w} L).ker f := by
        apply PMetFiber.ext; apply PseudometricGrpVal.ext; funext x y
        rw [pmetSubgroupForm_ker, pmetSubgroupForm_ker]
        have heq : (p.hom x = p.hom y) ↔ (f.hom x = f.hom y) := by simp [p, Subtype.ext_iff]
        by_cases h : f.hom x = f.hom y
        · rw [charPMetFiber_apply_rel L (kerRel_equiv p) (heq.mpr h),
            charPMetFiber_apply_rel L (kerRel_equiv f) h]
        · rw [charPMetFiber_apply_not_rel L (kerRel_equiv p) (fun h' ↦ h (heq.mp h')),
            charPMetFiber_apply_not_rel L (kerRel_equiv f) h]
      change inversePMet L f (directPMet L f d') =
        d' ⊔ ((pmetSubgroupForm.{u, w} L).ker f : PMetFiber L G)
      calc inversePMet L f (directPMet L f d')
            = inversePMet L p (inversePMet L i (directPMet L i (directPMet L p d'))) := by
              conv_lhs => rw [hf,
                show directPMet L (p ≫ i) d' = directPMet L i (directPMet L p d') from
                  (pmetSubgroupForm L).dir_comp p i d',
                show ∀ s, inversePMet L (p ≫ i) s = inversePMet L p (inversePMet L i s) by
                  intro s; ext x y; simp]
        _ = inversePMet L p (directPMet L p d') := by rw [inversePMet_directPMet_of_subtype]
        _ = d' ⊔ ((pmetSubgroupForm L).ker p : PMetFiber L G) :=
          inversePMet_directPMet_of_surjective L f.hom.rangeRestrict_surjective d'
        _ = d' ⊔ ((pmetSubgroupForm L).ker f : PMetFiber L G) := by rw [hker])
    (fun {G} {S} ⟨E, f, hf⟩ ↦ by
      rw [hf, show (pmetSubgroupForm L).im f =
          (pmetSubgroupForm L).im (GrpCat.ofHom f.hom.range.subtype) from by
        rw [pmetSubgroupForm_im, pmetSubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype]]
      exact ⟨_, _, pmet_isEmbeddingOf_subtype L f.hom.range⟩)
    (fun {G} {S} ⟨H, f, hf⟩ ↦ by
      rw [hf, ← pmet_ker_mk'_eq L f]; exact ⟨_, _, pmet_isProjectionOf_mk' L f.hom.ker⟩)
    (fun {G H} f ↦ by
      refine ⟨_, _, GrpCat.ofHom f.hom.range.subtype, GrpCat.ofHom (QuotientGroup.mk' f.hom.ker),
        (QuotientGroup.quotientKerEquivRange f.hom).toGrpIso, ?_, ?_, by ext x; rfl⟩
      · have him := pmet_isEmbeddingOf_subtype L f.hom.range
        rwa [show (pmetSubgroupForm.{u, w} L).im (GrpCat.ofHom f.hom.range.subtype) =
            (pmetSubgroupForm.{u, w} L).im f from by
          rw [pmetSubgroupForm_im, pmetSubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype]]
          at him
      · have hp := pmet_isProjectionOf_mk' L f.hom.ker; rwa [pmet_ker_mk'_eq L f] at hp)
    (fun {G} {A B} ⟨H₁, f₁, h1⟩ ⟨H₂, f₂, h2⟩ ↦ by
      let A' : PMetFiber L G := A; let B' : PMetFiber L G := B
      have hA : A' = (pmetSubgroupForm.{u, w} L).ker f₁ := h1
      have hB : B' = (pmetSubgroupForm.{u, w} L).ker f₂ := h2
      let q := GrpCat.ofHom (QuotientGroup.mk' (f₁.hom.ker ⊔ f₂.hom.ker))
      refine ⟨GrpCat.of (G ⧸ (f₁.hom.ker ⊔ f₂.hom.ker)), q,
        le_antisymm (sup_le ?_ ?_) ?_⟩
      · change A ≤ (pmetSubgroupForm.{u, w} L).ker q; rw [h1, pmetSubgroupForm_ker,
          pmetSubgroupForm_ker]
        change charPMetFiber L _ (kerRel_equiv f₁) ≤ charPMetFiber L _ (kerRel_equiv q)
        rw [charPMetFiber_le_iff]; intro x y hxy
        exact QuotientGroup.eq.mpr ((le_sup_left : f₁.hom.ker ≤ _) (by simp [hxy]))
      · change B ≤ (pmetSubgroupForm.{u, w} L).ker q; rw [h2, pmetSubgroupForm_ker,
          pmetSubgroupForm_ker]
        change charPMetFiber L _ (kerRel_equiv f₂) ≤ charPMetFiber L _ (kerRel_equiv q)
        rw [charPMetFiber_le_iff]; intro x y hxy
        exact QuotientGroup.eq.mpr
          ((le_sup_right : _ ≤ f₁.hom.ker ⊔ f₂.hom.ker) (by simp [hxy]))
      · change ((pmetSubgroupForm.{u, w} L).ker q : PMetFiber L G) ≤ A' ⊔ B'
        intro x y; by_cases hq : q.hom x = q.hom y
        · have hmem : x⁻¹ * y ∈ f₁.hom.ker ⊔ f₂.hom.ker := by
            simpa [q, QuotientGroup.eq] using hq
          let K : Subgroup G :=
            { carrier := {g : G | ∀ z : G, (A' ⊔ B').toPMet z (z * g) = 0}
              one_mem' := fun z ↦ by simp
              mul_mem' := fun {a b} ha hb z ↦ by
                have htri := (A' ⊔ B').toPMet.triangle z (z * a) ((z * a) * b)
                rw [ha z, hb (z * a), zero_add, mul_assoc] at htri
                exact le_antisymm htri (mcl_zero_le _)
              inv_mem' := fun {a} ha z ↦ by
                rw [(A' ⊔ B').toPMet.symm z (z * a⁻¹)]; simpa using ha (z * a⁻¹) }
          have hleK : f₁.hom.ker ⊔ f₂.hom.ker ≤ K := sup_le
            (fun g hg z ↦ le_antisymm (((le_sup_left : A' ≤ A' ⊔ B') z (z * g)).trans_eq
              (by rw [hA, pmetSubgroupForm_ker]
                  exact charPMetFiber_apply_rel L (kerRel_equiv f₁)
                    (by rw [map_mul, MonoidHom.mem_ker.mp hg, mul_one]))) (mcl_zero_le _))
            (fun g hg z ↦ le_antisymm (((le_sup_right : B' ≤ A' ⊔ B') z (z * g)).trans_eq
              (by rw [hB, pmetSubgroupForm_ker]
                  exact charPMetFiber_apply_rel L (kerRel_equiv f₂)
                    (by rw [map_mul, MonoidHom.mem_ker.mp hg, mul_one]))) (mcl_zero_le _))
          rw [show (A' ⊔ B').toPMet x y = 0 from by simpa using hleK hmem x]; exact mcl_zero_le _
        · rw [pmetSubgroupForm_ker, charPMetFiber_apply_not_rel L (kerRel_equiv q) hq]
          exact le_top)
    (fun {G} {A B} ⟨E₁, f₁, h1⟩ ⟨E₂, f₂, h2⟩ ↦ by
      let A' : PMetFiber L G := A; let B' : PMetFiber L G := B
      have h1' : A' = (pmetSubgroupForm.{u, w} L).im f₁ := h1
      have h2' : B' = (pmetSubgroupForm.{u, w} L).im f₂ := h2
      refine ⟨GrpCat.of ↥(f₁.hom.range ⊓ f₂.hom.range),
        GrpCat.ofHom (f₁.hom.range ⊓ f₂.hom.range).subtype, ?_⟩
      apply PMetFiber.ext; apply PseudometricGrpVal.ext; funext x y
      change (A' ⊓ B').toPMet x y = ((pmetSubgroupForm.{u, w} L).im
        (GrpCat.ofHom (f₁.hom.range ⊓ f₂.hom.range).subtype) : PMetFiber L G).toPMet x y
      rw [PMetFiber.inf_apply, h1', h2', pmetSubgroupForm_im, pmetSubgroupForm_im,
        pmetSubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype]
      by_cases hxy : x = y
      · subst hxy; simp
      · by_cases h1m : x ∈ f₁.hom.range ∧ y ∈ f₁.hom.range <;>
          by_cases h2m : x ∈ f₂.hom.range ∧ y ∈ f₂.hom.range
        · rw [charPMetFiber_apply_rel L (imRel_equiv f₁.hom.range) (Or.inr h1m),
            charPMetFiber_apply_rel L (imRel_equiv f₂.hom.range) (Or.inr h2m),
            charPMetFiber_apply_rel L (imRel_equiv (f₁.hom.range ⊓ f₂.hom.range))
              (Or.inr ⟨⟨h1m.1, h2m.1⟩, ⟨h1m.2, h2m.2⟩⟩), sup_idem]
        · rw [charPMetFiber_apply_not_rel L
              (imRel_equiv f₂.hom.range) (not_or.mpr ⟨hxy, h2m⟩),
            charPMetFiber_apply_not_rel L (imRel_equiv (f₁.hom.range ⊓ f₂.hom.range))
              (not_or.mpr ⟨hxy, fun ⟨hx, hy⟩ ↦ h2m ⟨hx.2, hy.2⟩⟩), sup_top_eq]
        · rw [charPMetFiber_apply_not_rel L
              (imRel_equiv f₁.hom.range) (not_or.mpr ⟨hxy, h1m⟩),
            charPMetFiber_apply_not_rel L (imRel_equiv (f₁.hom.range ⊓ f₂.hom.range))
              (not_or.mpr ⟨hxy, fun ⟨hx, hy⟩ ↦ h1m ⟨hx.1, hy.1⟩⟩), top_sup_eq]
        · rw [charPMetFiber_apply_not_rel L
              (imRel_equiv f₁.hom.range) (not_or.mpr ⟨hxy, h1m⟩),
            charPMetFiber_apply_not_rel L (imRel_equiv (f₁.hom.range ⊓ f₂.hom.range))
              (not_or.mpr ⟨hxy, fun ⟨hx, hy⟩ ↦ h1m ⟨hx.1, hy.1⟩⟩), top_sup_eq])

/-- `pseudometricNoetherianForm L` is fibre-complete (`L813`). -/
noncomputable instance instIsFibreCompletePMet (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] : IsFibreComplete (pseudometricNoetherianForm.{u, w} L) where
  sSup G s := @sSup (PMetFiber L G) _ s; sInf G s := @sInf (PMetFiber L G) _ s
  le_sSup G s a ha := @le_sSup (PMetFiber L G) _ (s : Set (PMetFiber L G)) a ha
  sSup_le G s a ha := @sSup_le (PMetFiber L G) _ (s : Set (PMetFiber L G)) a ha
  sInf_le G s a ha := @sInf_le (PMetFiber L G) _ (s : Set (PMetFiber L G)) a ha
  le_sInf G s a ha := @le_sInf (PMetFiber L G) _ (s : Set (PMetFiber L G)) a ha

@[simp] theorem pseudometric_ker_eq (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (pseudometricNoetherianForm.{u, w} L).ker f =
      (charPMetFiber L (fun x y : G ↦ f.hom x = f.hom y) (kerRel_equiv f) : PMetFiber L G) :=
  pmetSubgroupForm_ker L f
@[simp] theorem pseudometric_im_eq (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] {G H : GrpCat.{u}} (f : G ⟶ H) :
    (pseudometricNoetherianForm.{u, w} L).im f =
      (charPMetFiber L (fun a b : H ↦ a = b ∨ (a ∈ f.hom.range ∧ b ∈ f.hom.range))
        (imRel_equiv f.hom.range) : PMetFiber L H) :=
  pmetSubgroupForm_im L f

/-! ### Norms vs. left-invariant pseudometrics (`L808–810`) -/

/-- Left-invariant pseudometric `d_ν(x, y) = ν(x⁻¹ * y)` from a group norm `ν` (`L809`). -/
@[expose] def normToPMet {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u} [Group G]
    (ν : GroupNormVal L G) : PseudometricGrpVal L G where
  toFun x y := ν (x⁻¹ * y)
  self_eq_zero' x := by simp only [inv_mul_cancel, GroupNormVal.map_one]
  symm' x y := by rw [← ν.map_inv (x⁻¹ * y), show (x⁻¹ * y)⁻¹ = y⁻¹ * x from by simp]
  triangle' x y z := by
    rw [show x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) from by simp [mul_assoc]]
    exact ν.map_mul_le (x⁻¹ * y) (y⁻¹ * z)
@[simp] lemma normToPMet_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u}
    [Group G] (ν : GroupNormVal L G) (x y : G) : normToPMet ν x y = ν (x⁻¹ * y) := rfl

/-- Left-invariance of a pseudometric on a group `G` (`L808`). -/
def IsLeftInvariantPMet {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u} [Group G]
    (d : PseudometricGrpVal L G) : Prop := ∀ z x y : G, d (z * x) (z * y) = d x y

/-- The norm `ν(g) = d(1, g)` induced by a left-invariant pseudometric `d` (`L809`). -/
def pmetToNormOfLeftInvariant {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u}
    [Group G] (d : PseudometricGrpVal L G) (hd : IsLeftInvariantPMet d) : GroupNormVal L G where
  toFun g := d 1 g; map_one' := d.self_eq_zero 1
  map_inv' g := calc d 1 g⁻¹ = d (g * 1) (g * g⁻¹) := (hd g 1 g⁻¹).symm
    _ = d g 1 := by simp
    _ = d 1 g := d.symm g 1
  map_mul_le' g h := calc d 1 (g * h) ≤ d 1 g + d g (g * h) := d.triangle 1 g (g * h)
    _ = d 1 g + d (g * 1) (g * h) := by simp
    _ = d 1 g + d 1 h := by rw [hd g 1 h]

/-- Group norms identify bijectively with left-invariant pseudometrics (`L808–810`). -/
def normToPMet_equiv_leftInvariant (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : Type u) [Group G] :
    GroupNormVal L G ≃ { d : PseudometricGrpVal L G // IsLeftInvariantPMet d } where
  toFun ν := ⟨normToPMet ν, fun z x y ↦ by simp [mul_assoc]⟩
  invFun d := pmetToNormOfLeftInvariant d.1 d.2
  left_inv ν := by ext g; simp [pmetToNormOfLeftInvariant]
  right_inv d := by
    ext x y; change d.1 1 (x⁻¹ * y) = d.1 x y
    calc d.1 1 (x⁻¹ * y) = d.1 (x * 1) (x * (x⁻¹ * y)) := (d.2 x 1 (x⁻¹ * y)).symm
      _ = d.1 x y := by simp

/-! ### Functoriality `Q : MCL ⥤ NF^c(Grp)` (`L826–830`) -/

/-- Postcomposition of a pseudometric by a monotone subadditive map preserving `0`. -/
@[expose] def pmetPostcomp {L M : Type w} [CompleteLattice L] [AddCommMonoid L]
    [CompleteLattice M] [AddCommMonoid M] (f : L → M) (hf0 : f 0 = 0) (hfmono : Monotone f)
    (hfadd : ∀ a b : L, f (a + b) ≤ f a + f b) {G : Type u} (d : PseudometricGrpVal L G) :
    PseudometricGrpVal M G where
  toFun x y := f (d x y); self_eq_zero' x := by rw [d.self_eq_zero, hf0]
  symm' x y := by rw [d.symm]
  triangle' x y z := (hfmono (d.triangle x y z)).trans (hfadd (d x y) (d y z))

/-- Left adjoint `b ↦ ⋀ {a | b ≤ h(a)}` of a map `h : L ⟶ M` in `MCL`. -/
@[expose] def leftAdjointMCL {L M : MCLCat.{w}} (h : MCLHom L M) (b : M) : L :=
  sInf {a : L | b ≤ h a}
lemma leftAdjointMCL_gc {L M : MCLCat.{w}} (h : MCLHom L M) :
    GaloisConnection (leftAdjointMCL h) h := fun b a ↦ ⟨fun hle ↦ by
  have hb : b ≤ h (leftAdjointMCL h b) := by
    change b ≤ h (sInf {x : L | b ≤ h x}); rw [h.map_sInf, le_sInf_iff]
    rintro _ ⟨x, hx, rfl⟩; exact hx
  exact hb.trans (h.monotone hle), fun hle ↦ sInf_le hle⟩
lemma leftAdjointMCL_zero {L M : MCLCat.{w}} (h : MCLHom L M) : leftAdjointMCL h 0 = 0 := by
  rw [mcl_zero_eq_bot, mcl_zero_eq_bot, (leftAdjointMCL_gc h).l_bot]
lemma leftAdjointMCL_add_le {L M : MCLCat.{w}} (h : MCLHom L M) (b c : M) :
    leftAdjointMCL h (b + c) ≤ leftAdjointMCL h b + leftAdjointMCL h c := by
  rw [leftAdjointMCL_gc h, h.map_add]
  exact mcl_add_le_add ((leftAdjointMCL_gc h).le_u_l b) ((leftAdjointMCL_gc h).le_u_l c)

/-- Morphism of Noetherian forms `Q(h) : V_L ⟶ V_M` for `h : L ⟶ M` in `MCL` (`L826–830`). -/
@[expose] noncomputable def pmetFunctorMap {L M : MCLCat.{w}} (h : MCLHom L M) :
    NoetherianFormMorphism (pseudometricNoetherianForm.{u, w} L)
      (pseudometricNoetherianForm.{u, w} M) where
  mapObj G :=
    let Φ : PMetFiber L G → PMetFiber M G := fun d ↦
      ⟨pmetPostcomp h h.map_zero h.monotone (fun a b ↦ (h.map_add a b).le) d.toPMet⟩
    let A : PMetFiber M G → PMetFiber L G := fun e ↦
      ⟨pmetPostcomp (leftAdjointMCL h) (leftAdjointMCL_zero h)
        (leftAdjointMCL_gc h).monotone_l (leftAdjointMCL_add_le h) e.toPMet⟩
    have hgc : GaloisConnection Φ A := fun d e ↦ forall₂_congr fun x y ↦
      (leftAdjointMCL_gc h (e.toPMet x y) (d.toPMet x y)).symm
    { toFun := Φ, map_sup' := fun _ _ ↦ hgc.l_sup
      map_inf' := fun d₁ d₂ ↦ by
        let d₁' : PMetFiber L G := d₁; let d₂' : PMetFiber L G := d₂
        change Φ (d₁' ⊓ d₂') = Φ d₁' ⊓ Φ d₂'
        exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
          dsimp only [Φ, pmetPostcomp]; rw [PMetFiber.inf_apply, h.map_sup, PMetFiber.inf_apply]))
      map_top' := by
        change Φ (⊤ : PMetFiber L G) = (⊤ : PMetFiber M G)
        exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
          dsimp only [Φ, pmetPostcomp]; rw [PMetFiber.top_apply, h.map_zero, PMetFiber.top_apply]))
      map_bot' := by
        change Φ (⊥ : PMetFiber L G) = (⊥ : PMetFiber M G)
        exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
          dsimp only [Φ, pmetPostcomp]; by_cases heq : x = y
          · subst heq; rw [PMetFiber.bot_apply_eq, PMetFiber.bot_apply_eq, h.map_zero]
          · rw [PMetFiber.bot_apply_ne heq, PMetFiber.bot_apply_ne heq, h.map_top])) }
  inv_map _ _ := PMetFiber.ext (PseudometricGrpVal.ext (funext fun _ ↦ funext fun _ ↦ rfl))
  dir_map {G H} f _ := by
    let Φ : ∀ K : GrpCat.{u}, PMetFiber L K → PMetFiber M K := fun K d ↦
      ⟨pmetPostcomp h h.map_zero h.monotone (fun a b ↦ (h.map_add a b).le) d.toPMet⟩
    let A : ∀ K : GrpCat.{u}, PMetFiber M K → PMetFiber L K := fun K e ↦
      ⟨pmetPostcomp (leftAdjointMCL h) (leftAdjointMCL_zero h)
        (leftAdjointMCL_gc h).monotone_l (leftAdjointMCL_add_le h) e.toPMet⟩
    have hgc : ∀ K, GaloisConnection (Φ K) (A K) := fun K d' e' ↦ forall₂_congr fun x y ↦
      (leftAdjointMCL_gc h (e'.toPMet x y) (d'.toPMet x y)).symm
    have h1 : GaloisConnection (Φ H ∘ directPMet L f) (inversePMet L f ∘ A H) :=
      (gc_directPMet_inversePMet L f).compose (hgc H)
    have h2 : GaloisConnection (directPMet M f ∘ Φ G) (A G ∘ inversePMet M f) :=
      (hgc G).compose (gc_directPMet_inversePMet M f)
    rw [show inversePMet L f ∘ A H = A G ∘ inversePMet M f from rfl] at h1
    exact h1.l_unique h2 (fun _ ↦ rfl)

lemma pmetFunctorMap_apply {L M : MCLCat.{w}} (h : MCLHom L M) (G : GrpCat.{u})
    (d : PMetFiber L G) (x y : G) :
    ((pmetFunctorMap h).mapObj G d : PMetFiber M G).toPMet x y = h (d.toPMet x y) := rfl

/-- The functor `Q : MCL ⥤ NF^c(Grp)` sending `L ↦ V_L` (`L827–829`). -/
@[expose] noncomputable def pmetFunctor :
    MCLCat.{w} ⥤ CompleteNFCat.{u + 1, u, max u w} GrpCat.{u} where
  obj L := ⟨pseudometricNoetherianForm.{u, w} L⟩
  map h := pmetFunctorMap h
  map_id _ := by
    apply NoetherianFormMorphism.ext; funext _; apply BoundedLatticeHom.ext; intro _
    exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun _ ↦ funext fun _ ↦ rfl))
  map_comp _ _ := by
    apply NoetherianFormMorphism.ext; funext _; apply BoundedLatticeHom.ext; intro _
    exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun _ ↦ funext fun _ ↦ rfl))

/-- `pmetFunctor` is faithful (`L830`). -/
theorem pmetFunctor_faithful : (pmetFunctor.{u, w}).Faithful where
  map_injective {L M} {h₁ h₂} heq := by
    apply MCLHom.ext; funext a
    let G : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))
    let g₁ : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
    let d : PMetFiber L.carrier G := ⟨normToPMet (c2UliftNorm L.carrier a)⟩
    have hval := congrArg (fun (α : NoetherianFormMorphism
        (pseudometricNoetherianForm.{u, w} L.carrier)
        (pseudometricNoetherianForm.{u, w} M.carrier)) ↦
      (α.mapObj G d : PMetFiber M.carrier G).toPMet 1 g₁)
      (show pmetFunctorMap h₁ = pmetFunctorMap h₂ from heq)
    rw [pmetFunctorMap_apply, pmetFunctorMap_apply] at hval
    have hd : d.toPMet 1 g₁ = a := by
      dsimp only [d, g₁]; rw [normToPMet_apply, inv_one, one_mul]; exact c2Norm_gen L.carrier a
    rwa [hd] at hval

/-! ### Obstructions for `V_L` and `Q` (`L836–852`) -/

/-- Quotient homomorphism `C_4 ↠ C_2`. -/
def zmod4To2Hom :
    GrpCat.of (ULift.{u} (Multiplicative (ZMod 4))) ⟶
      GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))) :=
  GrpCat.ofHom <| MonoidHom.comp
    (MulEquiv.ulift :
      ULift.{u} (Multiplicative (ZMod 2)) ≃* Multiplicative (ZMod 2)).symm.toMonoidHom <|
    MonoidHom.comp (AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 4 ↦ (x.val : ZMod 2), map_zero' := by decide
        map_add' := by decide })
      (MulEquiv.ulift :
        ULift.{u} (Multiplicative (ZMod 4)) ≃* Multiplicative (ZMod 4)).toMonoidHom

/-- Inclusion homomorphism `C_2 ↪ C_4`. -/
def zmod2To4Hom :
    GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))) ⟶
      GrpCat.of (ULift.{u} (Multiplicative (ZMod 4))) :=
  GrpCat.ofHom <| MonoidHom.comp
    (MulEquiv.ulift :
      ULift.{u} (Multiplicative (ZMod 4)) ≃* Multiplicative (ZMod 4)).symm.toMonoidHom <|
    MonoidHom.comp (AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 2 ↦ 2 * (x.val : ZMod 4)
        map_zero' := by decide, map_add' := by decide })
      (MulEquiv.ulift :
        ULift.{u} (Multiplicative (ZMod 2)) ≃* Multiplicative (ZMod 2)).toMonoidHom

private lemma zmod2To4_one_not_mem :
    ULift.up (Multiplicative.ofAdd (1 : ZMod 4)) ∉ zmod2To4Hom.{u}.hom.range :=
  fun ⟨⟨a⟩, ha⟩ ↦ by
    have ha' := congrArg (Multiplicative.toAdd ∘ ULift.down) ha
    change 2 * ((Multiplicative.toAdd a).val : ZMod 4) = 1 at ha'
    generalize Multiplicative.toAdd a = ax at ha'; revert ax; decide

/-- Along `C_4 → C_2`, the kernel in `V_L` is normal but not conormal (`L836`). -/
theorem pmet_isNormal_not_isConormal (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    (pseudometricNoetherianForm.{u, w} L).IsNormal
        ((pseudometricNoetherianForm.{u, w} L).ker zmod4To2Hom.{u}) ∧
      ¬ (pseudometricNoetherianForm.{u, w} L).IsConormal
        ((pseudometricNoetherianForm.{u, w} L).ker zmod4To2Hom.{u}) := by
  refine ⟨⟨_, zmod4To2Hom.{u}, rfl⟩, fun ⟨E, g, hg⟩ ↦ ?_⟩
  let x : ULift.{u} (Multiplicative (ZMod 4)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 4))
  let y : ULift.{u} (Multiplicative (ZMod 4)) := ULift.up (Multiplicative.ofAdd (3 : ZMod 4))
  have hxy_ker : zmod4To2Hom.{u}.hom x = zmod4To2Hom.{u}.hom y :=
    ULift.down_injective (Multiplicative.toAdd.injective (by decide))
  have hx1_ker : zmod4To2Hom.{u}.hom x ≠ zmod4To2Hom.{u}.hom 1 := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have hne : x ≠ y := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have hval : ((pseudometricNoetherianForm.{u, w} L).im g : PMetFiber L _).toPMet x y = 0 := by
    rw [← hg, pseudometric_ker_eq]
    exact charPMetFiber_apply_rel L (kerRel_equiv zmod4To2Hom.{u}) hxy_ker
  rw [pseudometric_im_eq] at hval
  have him : x = y ∨ (x ∈ g.hom.range ∧ y ∈ g.hom.range) := by
    by_contra hnot
    rw [charPMetFiber_apply_not_rel L (imRel_equiv g.hom.range) hnot, mcl_zero_eq_bot] at hval
    exact top_ne_bot hval
  have hx_mem : x ∈ g.hom.range := him.elim (fun h ↦ absurd h hne) (fun h ↦ h.1)
  have hx1_im : ((pseudometricNoetherianForm.{u, w} L).im g : PMetFiber L _).toPMet x 1 = 0 := by
    rw [pseudometric_im_eq]
    exact charPMetFiber_apply_rel L (imRel_equiv g.hom.range)
      (Or.inr ⟨hx_mem, g.hom.range.one_mem⟩)
  rw [← hg, pseudometric_ker_eq,
    charPMetFiber_apply_not_rel L (kerRel_equiv zmod4To2Hom.{u}) hx1_ker, mcl_zero_eq_bot]
    at hx1_im
  exact top_ne_bot hx1_im

/-- Pointwise inversion `(x, y) ↦ d(x⁻¹, y⁻¹)` of a pseudometric. -/
@[expose] def invPMet {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u} [Group G]
    (d : PseudometricGrpVal L G) : PseudometricGrpVal L G where
  toFun x y := d x⁻¹ y⁻¹; self_eq_zero' x := d.self_eq_zero x⁻¹
  symm' x y := d.symm x⁻¹ y⁻¹; triangle' x y z := d.triangle x⁻¹ y⁻¹ z⁻¹

/-- Inversion automorphism `J_G(d)(x, y) = d(x⁻¹, y⁻¹)` on `V_L` (`L837–840`). -/
@[expose] noncomputable def pmetInversionAut (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    NoetherianFormMorphism (pseudometricNoetherianForm.{u, w} L)
      (pseudometricNoetherianForm.{u, w} L) where
  mapObj G :=
    let J : PMetFiber L G → PMetFiber L G := fun d ↦ ⟨invPMet d.toPMet⟩
    have hgc : GaloisConnection J J := fun d e ↦
      ⟨fun h x y ↦ by simpa [J, invPMet] using h x⁻¹ y⁻¹,
       fun h x y ↦ by simpa [J, invPMet] using h x⁻¹ y⁻¹⟩
    { toFun := J, map_sup' := fun _ _ ↦ hgc.l_sup
      map_inf' := fun d₁ d₂ ↦ by
        let d₁' : PMetFiber L G := d₁; let d₂' : PMetFiber L G := d₂
        change J (d₁' ⊓ d₂') = J d₁' ⊓ J d₂'
        exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
          dsimp only [J, invPMet]; rw [PMetFiber.inf_apply, PMetFiber.inf_apply]))
      map_top' := by
        change J (⊤ : PMetFiber L G) = (⊤ : PMetFiber L G)
        exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
          dsimp only [J, invPMet]; rw [PMetFiber.top_apply, PMetFiber.top_apply]))
      map_bot' := by
        change J (⊥ : PMetFiber L G) = (⊥ : PMetFiber L G)
        exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
          dsimp only [J, invPMet]; by_cases h : x = y
          · subst h; simp
          · rw [PMetFiber.bot_apply_ne (fun h' ↦ h (inv_injective h')),
              PMetFiber.bot_apply_ne h])) }
  inv_map f e := by
    let e' : PMetFiber L _ := e
    change (⟨invPMet (inversePMet L f e').toPMet⟩ : PMetFiber L _) =
      inversePMet L f ⟨invPMet e'.toPMet⟩
    exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
      dsimp only [invPMet]; rw [inversePMet_apply, inversePMet_apply, map_inv, map_inv]))
  dir_map {G H} f _ := by
    let J : ∀ K : GrpCat.{u}, PMetFiber L K → PMetFiber L K :=
      fun K d ↦ ⟨invPMet d.toPMet⟩
    have hgc : ∀ K : GrpCat.{u}, GaloisConnection (J K) (J K) := fun K d e ↦
      ⟨fun h x y ↦ by simpa [J, invPMet] using h x⁻¹ y⁻¹,
       fun h x y ↦ by simpa [J, invPMet] using h x⁻¹ y⁻¹⟩
    have h1 : GaloisConnection (J H ∘ directPMet L f) (inversePMet L f ∘ J H) :=
      (gc_directPMet_inversePMet L f).compose (hgc H)
    have h2 : GaloisConnection (directPMet L f ∘ J G) (J G ∘ inversePMet L f) :=
      (hgc G).compose (gc_directPMet_inversePMet L f)
    rw [show inversePMet L f ∘ J H = J G ∘ inversePMet L f by
      ext e x y; simp [J, invPMet]] at h1
    exact h1.l_unique h2 (fun _ ↦ rfl)

lemma pmetInversionAut_apply (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    [Nontrivial L] (G : GrpCat.{u}) (d : PMetFiber L G) (x y : G) :
    ((pmetInversionAut L).mapObj G d : PMetFiber L G).toPMet x y = d.toPMet x⁻¹ y⁻¹ := rfl

private lemma c3PairEquiv (a b : ULift.{u} (Multiplicative (ZMod 3))) :
    Equivalence (fun x y : ULift.{u} (Multiplicative (ZMod 3)) ↦
      x = y ∨ ((x = a ∨ x = b) ∧ (y = a ∨ y = b))) where
  refl _ := Or.inl rfl
  symm := by rintro x y (rfl | ⟨hx, hy⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨hy, hx⟩]
  trans := by
    rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨_, hz⟩) <;>
      first | exact Or.inl rfl | exact Or.inr ⟨‹_›, hz⟩ | exact Or.inr ⟨hx, hy⟩

/-- `pmetInversionAut` is an involution not of the form `Q.map h` (`L837–841`). -/
theorem pmet_inversion_aut (L : MCLCat.{w}) :
    ((pmetInversionAut.{u, w} L).comp (pmetInversionAut.{u, w} L) =
        NoetherianFormMorphism.id (pseudometricNoetherianForm.{u, w} L)) ∧
      (∀ h : L ⟶ L, (pmetFunctor.{u, w}).map h ≠ pmetInversionAut.{u, w} L) := by
  refine ⟨by
    apply NoetherianFormMorphism.ext; funext G; apply BoundedLatticeHom.ext; intro d
    exact PMetFiber.ext (PseudometricGrpVal.ext (funext fun x ↦ funext fun y ↦ by
      change (d : PMetFiber L G).toPMet (x⁻¹)⁻¹ (y⁻¹)⁻¹ =
        (d : PMetFiber L G).toPMet x y; simp)),
    fun h heq ↦ ?_⟩
  let G : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 3)))
  let g₁ : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 3))
  let g₂ : G := ULift.up (Multiplicative.ofAdd (2 : ZMod 3))
  let d : PMetFiber L.carrier G := charPMetFiber L.carrier _ (c3PairEquiv 1 g₁)
  have hval := congrArg (fun (α : NoetherianFormMorphism (pseudometricNoetherianForm.{u, w} L)
      (pseudometricNoetherianForm.{u, w} L)) ↦ (α.mapObj G d : PMetFiber L G).toPMet 1 g₁)
    (show pmetFunctorMap h = pmetInversionAut L from heq)
  rw [pmetFunctorMap_apply, pmetInversionAut_apply] at hval
  have hleft : h.toFun (d.toPMet 1 g₁) = 0 := by
    rw [charPMetFiber_apply_rel L.carrier (c3PairEquiv 1 g₁)
      (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩), h.map_zero]
  have hinv_g₁ : g₁⁻¹ = g₂ :=
    ULift.down_injective (Multiplicative.toAdd.injective (by decide))
  have hg₂_1 : g₂ ≠ 1 := fun h' ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h') (by decide)
  have hg₂_g₁ : g₂ ≠ g₁ := fun h' ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h') (by decide)
  have hright : d.toPMet 1⁻¹ g₁⁻¹ = ⊤ := by
    rw [inv_one, hinv_g₁]
    exact charPMetFiber_apply_not_rel L.carrier (c3PairEquiv 1 g₁)
      (not_or.mpr ⟨hg₂_1.symm, fun ⟨_, h'⟩ ↦ h'.elim hg₂_1 hg₂_g₁⟩)
  rw [hleft, hright, mcl_zero_eq_bot] at hval; exact top_ne_bot hval.symm

/-- `pmetFunctor` is not full (`L837–841`). -/
theorem pmetFunctor_not_full : ¬ (pmetFunctor.{u, w}).Full := fun hfull ↦ by
  obtain ⟨h, hh⟩ := hfull.map_surjective (pmetInversionAut.{u, w} twoMCL.{w})
  exact (pmet_inversion_aut.{u, w} twoMCL.{w}).2 h hh

private def zmod6Cls (x : ZMod 6) : Fin 4 :=
  if x = 0 ∨ x = 1 then 0 else if x = 4 ∨ x = 5 then 1 else if x = 2 then 2 else 3
private def zmod6To3 : Multiplicative (ZMod 6) →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x : ZMod 6 ↦ (x.val : ZMod 3), map_zero' := by decide, map_add' := by decide }

/-- For `ℝ≥0∞`, the raw direct image of a pseudometric along `C_6 → C_3` fails the triangle
inequality, so closure remains necessary (`L842`). -/
theorem ennreal_pmet_rawDirect_fails_triangle :
    ∃ (d : PseudometricGrpVal ℝ≥0∞ (Multiplicative (ZMod 6)))
      (q : Multiplicative (ZMod 6) →* Multiplicative (ZMod 3)),
      rawDirectPMet q d 1 (Multiplicative.ofAdd (1 : ZMod 3)) = 0 ∧
      rawDirectPMet q d (Multiplicative.ofAdd (1 : ZMod 3))
        (Multiplicative.ofAdd (2 : ZMod 3)) = 0 ∧
      rawDirectPMet q d 1 (Multiplicative.ofAdd (2 : ZMod 3)) = ⊤ ∧
      ¬ (rawDirectPMet q d 1 (Multiplicative.ofAdd (2 : ZMod 3)) ≤
          rawDirectPMet q d 1 (Multiplicative.ofAdd (1 : ZMod 3)) +
            rawDirectPMet q d (Multiplicative.ofAdd (1 : ZMod 3))
              (Multiplicative.ofAdd (2 : ZMod 3))) := by
  have : IsAdditiveMCL ℝ≥0∞ := ennreal_isAdditiveMCL
  let r6 : Multiplicative (ZMod 6) → Multiplicative (ZMod 6) → Prop :=
    fun x y ↦ zmod6Cls (Multiplicative.toAdd x) = zmod6Cls (Multiplicative.toAdd y)
  have hr6 : Equivalence r6 := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  let d : PseudometricGrpVal ℝ≥0∞ (Multiplicative (ZMod 6)) := charPMet ℝ≥0∞ r6 hr6
  have h01 : rawDirectPMet zmod6To3 d 1 (Multiplicative.ofAdd (1 : ZMod 3)) = 0 := by
    have h1 : zmod6To3 (Multiplicative.ofAdd (1 : ZMod 6)) = Multiplicative.ofAdd (1 : ZMod 3) :=
      Multiplicative.toAdd.injective (by decide)
    exact le_antisymm ((iInf₂_le (f := fun x _ ↦
        ⨅ y ∈ {y | zmod6To3 y = Multiplicative.ofAdd 1}, d x y) 1 (map_one zmod6To3)).trans
      ((iInf₂_le (f := fun y _ ↦ d 1 y) _ h1).trans_eq
        (charPMet_apply_rel ℝ≥0∞ hr6 (by change zmod6Cls 0 = zmod6Cls 1; decide)))) bot_le
  have h12 : rawDirectPMet zmod6To3 d (Multiplicative.ofAdd (1 : ZMod 3))
      (Multiplicative.ofAdd (2 : ZMod 3)) = 0 := by
    have h4 : zmod6To3 (Multiplicative.ofAdd (4 : ZMod 6)) = Multiplicative.ofAdd (1 : ZMod 3) :=
      Multiplicative.toAdd.injective (by decide)
    have h5 : zmod6To3 (Multiplicative.ofAdd (5 : ZMod 6)) = Multiplicative.ofAdd (2 : ZMod 3) :=
      Multiplicative.toAdd.injective (by decide)
    exact le_antisymm ((iInf₂_le (f := fun x _ ↦
        ⨅ y ∈ {y | zmod6To3 y = Multiplicative.ofAdd 2}, d x y)
        (Multiplicative.ofAdd 4) h4).trans ((iInf₂_le (f := fun y _ ↦ d _ y) _ h5).trans_eq
      (charPMet_apply_rel ℝ≥0∞ hr6 (by change zmod6Cls 4 = zmod6Cls 5; decide)))) bot_le
  have h02 : rawDirectPMet zmod6To3 d 1 (Multiplicative.ofAdd (2 : ZMod 3)) = ⊤ := by
    refine top_le_iff.mp (le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_)
    have hx' : ((Multiplicative.toAdd x).val : ZMod 3) = 0 := congrArg Multiplicative.toAdd hx
    have hy' : ((Multiplicative.toAdd y).val : ZMod 3) = 2 := congrArg Multiplicative.toAdd hy
    have hneq : ¬ r6 x y := by
      change zmod6Cls (Multiplicative.toAdd x) ≠ zmod6Cls (Multiplicative.toAdd y)
      generalize Multiplicative.toAdd x = ax at hx' ⊢
      generalize Multiplicative.toAdd y = ay at hy' ⊢; decide +revert
    rw [charPMet_apply_not_rel ℝ≥0∞ hr6 hneq]
  refine ⟨d, zmod6To3, h01, h12, h02, fun hle ↦ ?_⟩
  rw [h01, h12, h02, add_zero] at hle; exact ENNReal.top_ne_zero (top_le_iff.mp hle).symm

/-- There is no morphism of Noetherian forms `GrpCat.noetherianForm ⟶ V_L` (`L846–850`). -/
theorem no_morphism_subgroup_to_pmet (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    IsEmpty (NoetherianFormMorphism GrpCat.noetherianForm.{u}
      (pseudometricNoetherianForm.{u, w} L)) := by
  refine ⟨fun α ↦ ?_⟩
  let C2 : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))
  let C4 : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 4)))
  let i : C2 ⟶ C4 := zmod2To4Hom.{u}; let p : C4 ⟶ C2 := zmod4To2Hom.{u}
  have him_ker : GrpCat.noetherianForm.{u}.im i = GrpCat.noetherianForm.{u}.ker p := by
    rw [GrpCat.noetherianForm_im, GrpCat.noetherianForm_ker]; apply Subgroup.ext; intro ⟨x⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, i, p, zmod2To4Hom, zmod4To2Hom]
    constructor
    · rintro ⟨⟨a⟩, ha⟩
      have ha' := congrArg (Multiplicative.toAdd ∘ ULift.down) ha
      apply ULift.down_injective; apply Multiplicative.toAdd.injective
      change ((Multiplicative.toAdd x).val : ZMod 2) = 0
      have ha'' : 2 * ((Multiplicative.toAdd a).val : ZMod 4) = Multiplicative.toAdd x := ha'
      rw [← ha'']; generalize Multiplicative.toAdd a = aa; decide +revert
    · intro hx
      have hx' : ((Multiplicative.toAdd x).val : ZMod 2) = 0 :=
        congrArg (Multiplicative.toAdd ∘ ULift.down) hx
      have hex : ∃ a : ZMod 2, 2 * (a.val : ZMod 4) = Multiplicative.toAdd x := by
        generalize Multiplicative.toAdd x = ax at hx' ⊢; decide +revert
      obtain ⟨a, ha⟩ := hex
      exact ⟨ULift.up (Multiplicative.ofAdd a),
        ULift.down_injective (Multiplicative.toAdd.injective ha)⟩
  have hmap_im : α.mapObj C4 (GrpCat.noetherianForm.{u}.im i) =
      (pseudometricNoetherianForm.{u, w} L).im i := by
    change α.mapObj C4 (GrpCat.noetherianForm.{u}.dir i ⊤) =
      (pseudometricNoetherianForm.{u, w} L).dir i ⊤; rw [α.dir_map, map_top]
  have hmap_ker : α.mapObj C4 (GrpCat.noetherianForm.{u}.ker p) =
      (pseudometricNoetherianForm.{u, w} L).ker p := by
    change α.mapObj C4 (GrpCat.noetherianForm.{u}.inv p ⊥) =
      (pseudometricNoetherianForm.{u, w} L).inv p ⊥; rw [α.inv_map, map_bot]
  have heq_pmet : (pseudometricNoetherianForm.{u, w} L).im i =
      (pseudometricNoetherianForm.{u, w} L).ker p := by rw [← hmap_im, ← hmap_ker, him_ker]
  let x : C4 := ULift.up (Multiplicative.ofAdd (1 : ZMod 4))
  let y : C4 := ULift.up (Multiplicative.ofAdd (3 : ZMod 4))
  have hval := congrArg (fun d : PMetFiber L C4 ↦ d.toPMet x y) heq_pmet
  have hker_val :
      ((pseudometricNoetherianForm.{u, w} L).ker p : PMetFiber L C4).toPMet x y = 0 := by
    rw [pseudometric_ker_eq]
    exact charPMetFiber_apply_rel L (kerRel_equiv p)
      (ULift.down_injective (Multiplicative.toAdd.injective (by decide)))
  have hxy_ne : x ≠ y := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have him_val :
      ((pseudometricNoetherianForm.{u, w} L).im i : PMetFiber L C4).toPMet x y = ⊤ := by
    rw [pseudometric_im_eq]
    exact charPMetFiber_apply_not_rel L (imRel_equiv i.hom.range)
      (not_or.mpr ⟨hxy_ne, fun ⟨hx, _⟩ ↦ zmod2To4_one_not_mem hx⟩)
  rw [him_val, hker_val, mcl_zero_eq_bot] at hval; exact top_ne_bot hval

private lemma c3_cases (x : ULift.{u} (Multiplicative (ZMod 3))) :
    x = 1 ∨ x = ULift.up (Multiplicative.ofAdd (1 : ZMod 3)) ∨
      x = ULift.up (Multiplicative.ofAdd (2 : ZMod 3)) := by
  rcases x with ⟨x⟩
  have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 ∨
      Multiplicative.toAdd x = 2 := by generalize Multiplicative.toAdd x = ax; revert ax; decide
  rcases hx with h | h | h <;> [left; right; right]
  · exact ULift.down_injective (Multiplicative.toAdd.injective h)
  · left; exact ULift.down_injective (Multiplicative.toAdd.injective h)
  · right; exact ULift.down_injective (Multiplicative.toAdd.injective h)

private lemma subgroup_c3_eq_bot_or_top
    (A : Subgroup (ULift.{u} (Multiplicative (ZMod 3)))) : A = ⊥ ∨ A = ⊤ := by
  let g₁ : ULift.{u} (Multiplicative (ZMod 3)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 3))
  let g₂ : ULift.{u} (Multiplicative (ZMod 3)) := ULift.up (Multiplicative.ofAdd (2 : ZMod 3))
  have hsq : g₁ * g₁ = g₂ := ULift.down_injective (Multiplicative.toAdd.injective (by decide))
  have hinv : g₂⁻¹ = g₁ := ULift.down_injective (Multiplicative.toAdd.injective (by decide))
  by_cases h1 : g₁ ∈ A
  · right; rw [eq_top_iff]; intro x _; rcases c3_cases x with rfl | rfl | rfl
    · exact A.one_mem
    · exact h1
    · change g₂ ∈ A; rw [← hsq]; exact A.mul_mem h1 h1
  · by_cases h2 : g₂ ∈ A
    · exact absurd (hinv ▸ A.inv_mem h2) h1
    · left; rw [eq_bot_iff]; intro x hx; rcases c3_cases x with rfl | rfl | rfl <;>
        [exact Subgroup.mem_bot.mpr rfl; exact absurd hx h1; exact absurd hx h2]

private lemma c3_pmet_inf_bot (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {a b c : ULift.{u} (Multiplicative (ZMod 3))} (hbc : b ≠ c) :
    charPMetFiber L _ (c3PairEquiv a b) ⊓ charPMetFiber L _ (c3PairEquiv a c) = ⊥ := by
  ext x y; rw [PMetFiber.inf_apply]; by_cases hxy : x = y
  · subst hxy; simp
  · rw [PMetFiber.bot_apply_ne hxy]
    by_cases h1 : (x = a ∨ x = b) ∧ (y = a ∨ y = b)
    · have hnot : ¬ (x = y ∨ ((x = a ∨ x = c) ∧ (y = a ∨ y = c))) := by
        rintro (h | ⟨hx, hy⟩)
        · exact hxy h
        · rcases h1 with ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact hxy rfl |
            exact hbc (hy.resolve_left fun h ↦ hxy h.symm) |
            exact hbc (hx.resolve_left fun h ↦ hxy h)
      rw [charPMetFiber_apply_not_rel L (c3PairEquiv a c) hnot, sup_top_eq]
    · rw [charPMetFiber_apply_not_rel L (c3PairEquiv a b) (not_or.mpr ⟨hxy, h1⟩), top_sup_eq]

private lemma c3_pmet_sup_top (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {a b c : ULift.{u} (Multiplicative (ZMod 3))} (huniv : ∀ z, z = a ∨ z = b ∨ z = c) :
    charPMetFiber L _ (c3PairEquiv a b) ⊔ charPMetFiber L _ (c3PairEquiv a c) = ⊤ := by
  refine le_antisymm le_top fun x y ↦ ?_; rw [PMetFiber.top_apply]
  let d := charPMetFiber L _ (c3PairEquiv a b) ⊔ charPMetFiber L _ (c3PairEquiv a c)
  have hd_ab : d.toPMet a b = 0 := le_antisymm (((le_sup_left :
    charPMetFiber L _ (c3PairEquiv a b) ≤ d) a b).trans_eq (charPMetFiber_apply_rel L
      (c3PairEquiv a b) (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))) (mcl_zero_le _)
  have hd_ac : d.toPMet a c = 0 := le_antisymm (((le_sup_right :
    charPMetFiber L _ (c3PairEquiv a c) ≤ d) a c).trans_eq (charPMetFiber_apply_rel L
      (c3PairEquiv a c) (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))) (mcl_zero_le _)
  have hd_ba : d.toPMet b a = 0 := by rw [d.toPMet.symm, hd_ab]
  have hd_ca : d.toPMet c a = 0 := by rw [d.toPMet.symm, hd_ac]
  have hd_bc : d.toPMet b c = 0 := le_antisymm
    (by simpa [hd_ba, hd_ac] using d.toPMet.triangle b a c) (mcl_zero_le _)
  have hd_cb : d.toPMet c b = 0 := by rw [d.toPMet.symm, hd_bc]
  rcases huniv x with rfl | rfl | rfl <;> rcases huniv y with rfl | rfl | rfl <;>
    first | exact (d.toPMet.self_eq_zero _).le | exact hd_ab.le | exact hd_ac.le |
      exact hd_ba.le | exact hd_bc.le | exact hd_ca.le | exact hd_cb.le

private lemma c3_triad_props (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    [Nontrivial L] :
    ∃ d1 d2 d3 : (pseudometricNoetherianForm.{u, w} L).Sub
        (GrpCat.of (ULift.{u} (Multiplicative (ZMod 3)))),
      (d1 ⊓ d2 = ⊥ ∧ d1 ⊓ d3 = ⊥ ∧ d2 ⊓ d3 = ⊥) ∧
      (d1 ⊔ d2 = ⊤ ∧ d1 ⊔ d3 = ⊤ ∧ d2 ⊔ d3 = ⊤) ∧
      (d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3) ∧
      ((⊥ : Subgroup (ULift.{u} (Multiplicative (ZMod 3)))) ≠ ⊤) := by
  let C3 := ULift.{u} (Multiplicative (ZMod 3))
  let g0 : C3 := 1; let g1 : C3 := ULift.up (Multiplicative.ofAdd (1 : ZMod 3))
  let g2 : C3 := ULift.up (Multiplicative.ofAdd (2 : ZMod 3))
  have h01 : g0 ≠ g1 := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have h02 : g0 ≠ g2 := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have h12 : g1 ≠ g2 := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have hcomm : ∀ a b : C3,
      charPMetFiber L _ (c3PairEquiv a b) = charPMetFiber L _ (c3PairEquiv b a) := by
    intro a b; ext x y; by_cases h : x = y ∨ ((x = a ∨ x = b) ∧ (y = a ∨ y = b))
    · rw [charPMetFiber_apply_rel L (c3PairEquiv a b) h,
        charPMetFiber_apply_rel L (c3PairEquiv b a) (by tauto)]
    · rw [charPMetFiber_apply_not_rel L (c3PairEquiv a b) h,
        charPMetFiber_apply_not_rel L (c3PairEquiv b a) (by tauto)]
  refine ⟨charPMetFiber L _ (c3PairEquiv g0 g1), charPMetFiber L _ (c3PairEquiv g0 g2),
    charPMetFiber L _ (c3PairEquiv g1 g2), ⟨c3_pmet_inf_bot L h12, ?_, ?_⟩,
    ⟨c3_pmet_sup_top L c3_cases, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hcomm g0 g1]; exact c3_pmet_inf_bot L h02
  · rw [hcomm g0 g2, hcomm g1 g2]; exact c3_pmet_inf_bot L h01
  · rw [hcomm g0 g1]; exact c3_pmet_sup_top L fun z ↦ by
      rcases c3_cases z with h | h | h <;>
        [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)]
  · rw [hcomm g0 g2, hcomm g1 g2]; exact c3_pmet_sup_top L fun z ↦ by
      rcases c3_cases z with h | h | h <;>
        [exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h]
  · intro h; have hv := congrArg (fun d : PMetFiber L C3 ↦ d.toPMet g0 g1) h
    rw [charPMetFiber_apply_rel L (c3PairEquiv g0 g1) (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩),
      charPMetFiber_apply_not_rel L (c3PairEquiv g0 g2)
        (not_or.mpr ⟨h01, fun ⟨_, hg⟩ ↦ hg.elim (fun hg ↦ h01 hg.symm) h12⟩),
      mcl_zero_eq_bot] at hv; exact top_ne_bot hv.symm
  · intro h; have hv := congrArg (fun d : PMetFiber L C3 ↦ d.toPMet g0 g1) h
    rw [charPMetFiber_apply_rel L (c3PairEquiv g0 g1) (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩),
      charPMetFiber_apply_not_rel L (c3PairEquiv g1 g2)
        (not_or.mpr ⟨h01, fun ⟨hg, _⟩ ↦ hg.elim h01 h02⟩), mcl_zero_eq_bot] at hv
    exact top_ne_bot hv.symm
  · intro h; have hv := congrArg (fun d : PMetFiber L C3 ↦ d.toPMet g0 g2) h
    rw [charPMetFiber_apply_rel L (c3PairEquiv g0 g2) (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩),
      charPMetFiber_apply_not_rel L (c3PairEquiv g1 g2)
        (not_or.mpr ⟨h02, fun ⟨hg, _⟩ ↦ hg.elim h01 h02⟩), mcl_zero_eq_bot] at hv
    exact top_ne_bot hv.symm
  · exact fun h ↦ h01 (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g1)).symm

/-- There is no morphism of Noetherian forms `V_L ⟶ GrpCat.noetherianForm` (`L846–852`). -/
theorem no_morphism_pmet_to_subgroup (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    IsEmpty (NoetherianFormMorphism (pseudometricNoetherianForm.{u, w} L)
      GrpCat.noetherianForm.{u}) := by
  refine ⟨fun β ↦ ?_⟩
  let C3 : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 3)))
  obtain ⟨d1, d2, d3, ⟨h12i, h13i, h23i⟩, ⟨h12s, h13s, h23s⟩, _, hbot⟩ :=
    c3_triad_props.{u, w} L
  have inf_c : ∀ x y : (pseudometricNoetherianForm.{u, w} L).Sub C3, x ⊓ y = ⊥ →
      β.mapObj C3 x = ⊤ → β.mapObj C3 y = ⊤ → False := fun x y hxy hx hy ↦ by
    have h := congrArg (β.mapObj C3) hxy; rw [map_inf, map_bot, hx, hy, top_inf_eq] at h
    exact hbot h.symm
  have sup_c : ∀ x y : (pseudometricNoetherianForm.{u, w} L).Sub C3, x ⊔ y = ⊤ →
      β.mapObj C3 x = ⊥ → β.mapObj C3 y = ⊥ → False := fun x y hxy hx hy ↦ by
    have h := congrArg (β.mapObj C3) hxy; rw [map_sup, map_top, hx, hy, bot_sup_eq] at h
    exact hbot h
  rcases subgroup_c3_eq_bot_or_top (β.mapObj C3 d1) with h1 | h1 <;>
    rcases subgroup_c3_eq_bot_or_top (β.mapObj C3 d2) with h2 | h2 <;>
    rcases subgroup_c3_eq_bot_or_top (β.mapObj C3 d3) with h3 | h3 <;>
    first | exact sup_c d1 d2 h12s h1 h2 | exact sup_c d1 d3 h13s h1 h3 |
      exact sup_c d2 d3 h23s h2 h3 | exact inf_c d2 d3 h23i h2 h3 |
      exact inf_c d1 d3 h13i h1 h3 | exact inf_c d1 d2 h12i h1 h2

/-- `V_L` and `GrpCat.noetherianForm` are not isomorphic as subgroup forms (`L851`). -/
theorem pmet_not_formIso_subgroup (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    IsEmpty (FormIso (pseudometricNoetherianForm.{u, w} L).toSubgroupForm
      GrpCat.noetherianForm.{u}.toSubgroupForm) := by
  refine ⟨fun e ↦ ?_⟩
  let C3 : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 3)))
  obtain ⟨d1, d2, d3, _, _, ⟨hd12, hd13, hd23⟩, _⟩ := c3_triad_props.{u, w} L
  have hinj : Function.Injective (e.hom.mapObj C3) := fun x y hxy ↦ by
    have h1 := congrArg (fun α : FormOperator (pseudometricNoetherianForm.{u, w} L).toSubgroupForm
      (pseudometricNoetherianForm.{u, w} L).toSubgroupForm ↦ α.mapObj C3 x) e.hom_inv_id
    have h2 := congrArg (fun α : FormOperator (pseudometricNoetherianForm.{u, w} L).toSubgroupForm
      (pseudometricNoetherianForm.{u, w} L).toSubgroupForm ↦ α.mapObj C3 y) e.hom_inv_id
    simp only [FormOperator.comp_mapObj, FormOperator.id_mapObj] at h1 h2; rw [← h1, ← h2, hxy]
  rcases subgroup_c3_eq_bot_or_top (e.hom.mapObj C3 d1) with h1 | h1 <;>
    rcases subgroup_c3_eq_bot_or_top (e.hom.mapObj C3 d2) with h2 | h2 <;>
    rcases subgroup_c3_eq_bot_or_top (e.hom.mapObj C3 d3) with h3 | h3 <;>
    first | exact hd12 (hinj (h1.trans h2.symm)) | exact hd13 (hinj (h1.trans h3.symm)) |
      exact hd23 (hinj (h2.trans h3.symm))

/-! ### Reflection `R_L ⊣ I_L` (`L853–864`) -/

/-- Full and faithful inclusion `I_L : NGrp_L ⥤ PMetGrp_L` (`(G, ν) ↦ (G, d_ν)`, `L858`). -/
@[expose] def inclusionNGrpToPMet (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    NormedGrpCat.{u, w} L ⥤ PMetGrpCat.{u, w} L where
  obj X := ⟨X.grp, normToPMet X.norm⟩
  map f := ⟨f.hom, fun x y ↦ by
    simpa only [normToPMet_apply, map_inv, map_mul] using f.nonexpansive (x⁻¹ * y)⟩
  map_id _ := PMetGrpHom.ext rfl; map_comp _ _ := PMetGrpHom.ext rfl

theorem inclusionNGrpToPMet_faithful (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    (inclusionNGrpToPMet.{u, w} L).Faithful where
  map_injective h := NormedGrpHom.ext (congrArg PMetGrpHom.hom h)

/-- Full and faithful witness for `I_L : NGrp_L ⥤ PMetGrp_L` (`L858`). -/
noncomputable def inclusionNGrpToPMet_fullyFaithful (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] : (inclusionNGrpToPMet.{u, w} L).FullyFaithful where
  preimage {X Y} f :=
    let f' : X.grp ⟶ Y.grp := f.hom
    ⟨f', fun g ↦ by
      have h := f.nonexpansive 1 g
      change Y.norm ((f'.hom 1)⁻¹ * f'.hom g) ≤ X.norm (1⁻¹ * g) at h
      simpa only [map_one, inv_one, one_mul] using h⟩
  map_preimage _ := PMetGrpHom.ext rfl; preimage_map _ := NormedGrpHom.ext rfl

theorem inclusionNGrpToPMet_full (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    (inclusionNGrpToPMet.{u, w} L).Full := (inclusionNGrpToPMet_fullyFaithful.{u, w} L).full

/-- Pre-norm `u_d(g) = ⋀_{x ∈ G} d(x, x * g)` associated to a pseudometric `d` (`L860`). -/
@[expose] def pmetToPreNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L] {G : Type u}
    [Group G] (d : PseudometricGrpVal L G) (g : G) : L := ⨅ x : G, d x (x * g)

/-- Reflected norm `c_G(u_d)` associated to a pseudometric `d` (`L861`). -/
@[expose] def reflectNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (d : PseudometricGrpVal L G) : GroupNormVal L G :=
  normClosure (pmetToPreNorm d)

/-- Left adjoint reflection functor `R_L : PMetGrp_L ⥤ NGrp_L` (`L855–861`). -/
@[expose] noncomputable def reflectPMetToNGrp (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] : PMetGrpCat.{u, w} L ⥤ NormedGrpCat.{u, w} L where
  obj X := ⟨X.grp, reflectNorm X.pmet⟩
  map {X Y} f := ⟨f.hom, by
    change (reflectNorm Y.pmet).comap f.hom.hom ≤ reflectNorm X.pmet
    refine le_normClosure fun g ↦ ?_; rw [GroupNormVal.comap_apply]; refine le_iInf fun x ↦ ?_
    calc reflectNorm Y.pmet (f.hom.hom g)
        ≤ pmetToPreNorm Y.pmet (f.hom.hom g) := normClosure_le _ _
      _ ≤ Y.pmet (f.hom.hom x) (f.hom.hom x * f.hom.hom g) := iInf_le _ (f.hom.hom x)
      _ = Y.pmet (f.hom.hom x) (f.hom.hom (x * g)) := by rw [map_mul]
      _ ≤ X.pmet x (x * g) := f.nonexpansive x (x * g)⟩
  map_id _ := NormedGrpHom.ext rfl; map_comp _ _ := NormedGrpHom.ext rfl

/-- The reflection adjunction `R_L ⊣ I_L` (`L855–863`). -/
noncomputable def reflectPMetToNGrp_adjunction (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] : reflectPMetToNGrp.{u, w} L ⊣ inclusionNGrpToPMet.{u, w} L :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            let f' : X.grp ⟶ Y.grp := f.hom
            ⟨f', fun x y ↦ calc
              Y.norm ((f'.hom x)⁻¹ * f'.hom y)
                  = Y.norm (f'.hom (x⁻¹ * y)) := by rw [← map_inv, ← map_mul]
                _ ≤ reflectNorm X.pmet (x⁻¹ * y) := f.nonexpansive (x⁻¹ * y)
                _ ≤ pmetToPreNorm X.pmet (x⁻¹ * y) := normClosure_le _ _
                _ ≤ X.pmet x (x * (x⁻¹ * y)) := iInf_le _ x
                _ = X.pmet x y := by simp⟩
          invFun := fun f ↦
            let f' : X.grp ⟶ Y.grp := f.hom
            ⟨f', by
              change Y.norm.comap f'.hom ≤ reflectNorm X.pmet
              refine le_normClosure fun g ↦ ?_; rw [GroupNormVal.comap_apply]
              exact le_iInf fun x ↦ by
                have hx := f.nonexpansive x (x * g)
                change Y.norm ((f'.hom x)⁻¹ * f'.hom (x * g)) ≤ X.pmet x (x * g) at hx
                simpa only [map_mul, inv_mul_cancel_left] using hx⟩
          left_inv := fun _ ↦ NormedGrpHom.ext rfl
          right_inv := fun _ ↦ PMetGrpHom.ext rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ NormedGrpHom.ext rfl
      homEquiv_naturality_right := fun _ _ ↦ PMetGrpHom.ext rfl }

/-- The left-invariant pseudometric `d_{c_G(u_d)}` is the greatest left-invariant pseudometric
pointwise below `d` (`L863`). -/
theorem normToPMet_reflectNorm_greatest (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (d : PseudometricGrpVal L G) :
    normToPMet (reflectNorm d) ≤ d ∧
      ∀ e : PseudometricGrpVal L G, IsLeftInvariantPMet e → e ≤ d →
        e ≤ normToPMet (reflectNorm d) := by
  refine ⟨fun x y ↦ ?_, fun e he hed x y ↦ ?_⟩
  · calc normToPMet (reflectNorm d) x y = reflectNorm d (x⁻¹ * y) := rfl
      _ ≤ pmetToPreNorm d (x⁻¹ * y) := normClosure_le _ _
      _ ≤ d x (x * (x⁻¹ * y)) := iInf_le _ x
      _ = d x y := by simp
  · let ν : GroupNormVal L G := pmetToNormOfLeftInvariant e he
    have hν : ν ≤ reflectNorm d := le_normClosure fun g ↦ le_iInf fun z ↦ by
      calc ν g = e (z * 1) (z * g) := (he z 1 g).symm
        _ = e z (z * g) := by simp
        _ ≤ d z (z * g) := hed z (z * g)
    calc e x y = e (x * 1) (x * (x⁻¹ * y)) := by simp
      _ = ν (x⁻¹ * y) := he x 1 (x⁻¹ * y)
      _ ≤ reflectNorm d (x⁻¹ * y) := hν (x⁻¹ * y)

/-- `I_L` does not commute with direct images along `C_2 ↪ C_4` (`L863–864`). -/
theorem inclusionNGrpToPMet_not_commute_direct (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] [Nontrivial L] :
    (⟨normToPMet ((proximityNoetherianForm.{u, w} L).im zmod2To4Hom.{u}).toNorm⟩ :
        PMetFiber L (GrpCat.of (ULift.{u} (Multiplicative (ZMod 4))))) ≠
      ((pseudometricNoetherianForm.{u, w} L).im zmod2To4Hom.{u} : PMetFiber L _) := by
  intro heq
  let C4 := ULift.{u} (Multiplicative (ZMod 4))
  let x : C4 := ULift.up (Multiplicative.ofAdd (1 : ZMod 4))
  let y : C4 := ULift.up (Multiplicative.ofAdd (3 : ZMod 4))
  have hval := congrArg (fun d : PMetFiber L C4 ↦ d.toPMet x y) heq
  have hmem : x⁻¹ * y ∈ zmod2To4Hom.{u}.hom.range :=
    ⟨ULift.up (Multiplicative.ofAdd (1 : ZMod 2)),
      ULift.down_injective (Multiplicative.toAdd.injective (by decide))⟩
  have hleft :
      normToPMet ((proximityNoetherianForm.{u, w} L).im zmod2To4Hom.{u}).toNorm x y = 0 := by
    rw [normToPMet_apply, proximity_im_eq]; exact charFiber_apply_mem L _ hmem
  have hxy_ne : x ≠ y := fun h ↦
    absurd (congrArg (Multiplicative.toAdd ∘ ULift.down) h) (by decide)
  have hright : ((pseudometricNoetherianForm.{u, w} L).im zmod2To4Hom.{u} :
      PMetFiber L C4).toPMet x y = ⊤ := by
    rw [pseudometric_im_eq]
    exact charPMetFiber_apply_not_rel L (imRel_equiv zmod2To4Hom.{u}.hom.range)
      (not_or.mpr ⟨hxy_ne, fun ⟨hx, _⟩ ↦ zmod2To4_one_not_mem hx⟩)
  rw [PMetFiber.toPMet_mk, hleft, hright, mcl_zero_eq_bot] at hval; exact top_ne_bot hval.symm

end Papers.arxiv_2611_11185
