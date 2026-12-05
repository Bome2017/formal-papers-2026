module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import PaperLib.Topology.BorsukUlam.JoinIndex
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Foundational Equivariant Poset, Simplicial, and Topological Index API (`arXiv:2605.12909`)

Shared definitions, canonical carrier bridges, and fundamental comparison inequalities for Vuong
Bui, Hamid Reza Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of the
cross-index"* (`arXiv:2605.12909v1`), proved under standard Lean axioms.

## Main declarations

* `EquivariantOrderHom`, `EquivariantOrderIso`, `subMulActionSdiff`, and scoped `SubMulAction`
  instances for `G`-posets and `G`-invariant subposets.
* `CrossTarget G n` and `xind G P : ℕ∞`.
* Scoped simplicial `G`-actions on `Face K`, `K.Realization`, and `orderComplex P`, together with
  `isFreeAction_realization_iff_face` and `isFreeAction_orderComplex_face`.
* `EquivariantSimplicialMap`, `sind G K : ℕ∞`, and `topInd G K : ℕ∞`.
* `realizationCrossTargetEquivariantHomeomorph` and `barycentricSubdivisionEquivariantHomeomorph`.
* `sind_orderComplex_le_xind`, `topInd_le_sind`, `topInd_orderComplex_le_xind`,
  `xind_face_le_sind`, `sind_barycentricSubdivision_le_xind_face`, and zero-index equivalences.

## Source correspondence

* `stabilmain.tex` §1 Def 1.1 (lines 169–171) & §2.3: `CrossTarget`, `xind`,
  `EquivariantOrderHom`, `EquivariantOrderIso`.
* `stabilmain.tex` §2.1 Def 2.1 (lines 246–248) & Eqs. (2.1)–(2.4), (4.1):
  `EquivariantSimplicialMap`, `sind`, `topInd`, `sind_orderComplex_le_xind`, `topInd_le_sind`,
  `topInd_orderComplex_le_xind`, `xind_face_le_sind`, `sind_barycentricSubdivision_le_xind_face`,
  `topInd_eq_zero_iff_sind_eq_zero`, `topInd_orderComplex_eq_zero_iff_xind_eq_zero`,
  `sind_orderComplex_eq_zero_iff_xind_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_12909

open Convexity
open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex orderComplexMap)

universe u v w

/-! ### Equivariant order-preserving maps and `G`-invariant subposets -/

/-- A `G`-equivariant monotone map `P →o Q` between preordered sets with `G`-actions. -/
structure EquivariantOrderHom (G : Type*) (P Q : Type*) [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] extends P →o Q where
  map_smul' : ∀ (g : G) (p : P), toFun (g • p) = g • toFun p

instance instFunLikeEquivariantOrderHom (G : Type*) (P Q : Type*) [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] : FunLike (EquivariantOrderHom G P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk f₀ _ =>
      cases g with
      | mk g₀ _ =>
        congr
        exact DFunLike.coe_injective h

instance instOrderHomClassEquivariantOrderHom (G : Type*) (P Q : Type*) [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] : OrderHomClass (EquivariantOrderHom G P Q) P Q where
  map_rel f _ _ h := f.monotone' h

@[ext]
theorem EquivariantOrderHom.ext {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P] [SMul G Q]
    {f₁ f₂ : EquivariantOrderHom G P Q} (h : ∀ p, f₁ p = f₂ p) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp]
theorem EquivariantOrderHom.coe_toOrderHom {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (f : EquivariantOrderHom G P Q) : ⇑f.toOrderHom = ⇑f :=
  rfl

@[simp]
theorem EquivariantOrderHom.mk_apply {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p) (p : P) :
    (EquivariantOrderHom.mk (G := G) f hf) p = f p :=
  rfl

@[simp]
theorem EquivariantOrderHom.map_smul {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (f : EquivariantOrderHom G P Q) (g : G) (p : P) :
    f (g • p) = g • f p :=
  f.map_smul' g p

theorem EquivariantOrderHom.monotone {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (f : EquivariantOrderHom G P Q) : Monotone f :=
  f.monotone'

/-- Identity `G`-equivariant order homomorphism. -/
def EquivariantOrderHom.id (G P : Type*) [Preorder P] [SMul G P] : EquivariantOrderHom G P P where
  toOrderHom := OrderHom.id
  map_smul' _ _ := rfl

@[simp]
theorem EquivariantOrderHom.id_apply (G P : Type*) [Preorder P] [SMul G P] (p : P) :
    EquivariantOrderHom.id G P p = p := by
  change (EquivariantOrderHom.id G P).toOrderHom p = p
  simp [EquivariantOrderHom.id]

/-- Composition of `G`-equivariant order homomorphisms. -/
def EquivariantOrderHom.comp {G P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    [SMul G P] [SMul G Q] [SMul G R] (f₂ : EquivariantOrderHom G Q R)
    (f₁ : EquivariantOrderHom G P Q) : EquivariantOrderHom G P R where
  toOrderHom := f₂.toOrderHom.comp f₁.toOrderHom
  map_smul' g p := by
    change f₂ (f₁ (g • p)) = g • f₂ (f₁ p)
    rw [f₁.map_smul, f₂.map_smul]

@[simp]
theorem EquivariantOrderHom.comp_apply {G P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    [SMul G P] [SMul G Q] [SMul G R] (f₂ : EquivariantOrderHom G Q R)
    (f₁ : EquivariantOrderHom G P Q) (p : P) :
    f₂.comp f₁ p = f₂ (f₁ p) := by
  simp [EquivariantOrderHom.comp]

/-- A `G`-equivariant order isomorphism `P ≃o Q` between preordered sets with `G`-actions. -/
structure EquivariantOrderIso (G : Type*) (P Q : Type*) [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] where
  /-- Underlying order isomorphism `P ≃o Q`. -/
  toOrderIso : P ≃o Q
  map_smul' : ∀ (g : G) (p : P), toOrderIso (g • p) = g • toOrderIso p

instance instEquivLikeEquivariantOrderIso (G : Type*) (P Q : Type*) [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] : EquivLike (EquivariantOrderIso G P Q) P Q where
  coe e := e.toOrderIso
  inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv
  right_inv e := e.toOrderIso.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[ext]
theorem EquivariantOrderIso.ext {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P] [SMul G Q]
    {e₁ e₂ : EquivariantOrderIso G P Q} (h : ∀ p, e₁ p = e₂ p) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
theorem EquivariantOrderIso.coe_toOrderIso {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (e : EquivariantOrderIso G P Q) : ⇑e.toOrderIso = ⇑e := rfl

@[simp]
theorem EquivariantOrderIso.map_smul {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (e : EquivariantOrderIso G P Q) (g : G) (p : P) : e (g • p) = g • e p :=
  e.map_smul' g p

@[simp]
theorem EquivariantOrderIso.map_le_map_iff {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (e : EquivariantOrderIso G P Q) {p₁ p₂ : P} : e p₁ ≤ e p₂ ↔ p₁ ≤ p₂ :=
  e.toOrderIso.map_rel_iff

/-- Underlying `EquivariantOrderHom` of an `EquivariantOrderIso`. -/
def EquivariantOrderIso.toEquivariantOrderHom {G P Q : Type*} [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] (e : EquivariantOrderIso G P Q) : EquivariantOrderHom G P Q where
  toOrderHom := ⟨e.toOrderIso, e.toOrderIso.monotone⟩
  map_smul' := e.map_smul'

@[simp]
theorem EquivariantOrderIso.coe_toEquivariantOrderHom {G P Q : Type*} [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] (e : EquivariantOrderIso G P Q) :
    ⇑e.toEquivariantOrderHom = ⇑e := by
  ext p; simp [EquivariantOrderIso.toEquivariantOrderHom]

/-- Inverse `G`-equivariant order isomorphism. -/
def EquivariantOrderIso.symm {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P] [SMul G Q]
    (e : EquivariantOrderIso G P Q) : EquivariantOrderIso G Q P where
  toOrderIso := e.toOrderIso.symm
  map_smul' g q := by
    apply e.toOrderIso.injective
    rw [e.toOrderIso.apply_symm_apply, e.map_smul', e.toOrderIso.apply_symm_apply]

@[simp]
theorem EquivariantOrderIso.symm_apply_apply {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (e : EquivariantOrderIso G P Q) (p : P) : e.symm (e p) = p :=
  e.toOrderIso.symm_apply_apply p

@[simp]
theorem EquivariantOrderIso.apply_symm_apply {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (e : EquivariantOrderIso G P Q) (q : Q) : e (e.symm q) = q :=
  e.toOrderIso.apply_symm_apply q

/-- Composition of `G`-equivariant order isomorphisms. -/
def EquivariantOrderIso.trans {G P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    [SMul G P] [SMul G Q] [SMul G R] (e₁ : EquivariantOrderIso G P Q)
    (e₂ : EquivariantOrderIso G Q R) : EquivariantOrderIso G P R where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_smul' g p := by change e₂ (e₁ (g • p)) = g • e₂ (e₁ p); rw [e₁.map_smul, e₂.map_smul]

scoped instance instSubMulActionCovariantLE {G P : Type*} [Preorder P] [Monoid G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (A : SubMulAction G P) :
    CovariantClass G A (· • ·) (· ≤ ·) :=
  ⟨fun g x y hxy ↦ @CovariantClass.elim G P (· • ·) (· ≤ ·) _ g (x : P) (y : P) hxy⟩

theorem isFreeAction_subMulAction {G P : Type*} [Group G] [MulAction G P]
    (hfree : IsFreeAction G P) (A : SubMulAction G P) : IsFreeAction G A :=
  fun _ _ hgx ↦ hfree (congrArg Subtype.val hgx)

/-- Inclusion `A →_G B` of `G`-invariant subposets `A ≤ B`. -/
def EquivariantOrderHom.subMulActionInclusion {G P : Type*} [Preorder P] [Monoid G] [MulAction G P]
    {A B : SubMulAction G P} (h : A ≤ B) : EquivariantOrderHom G A B where
  toOrderHom := ⟨Set.inclusion h, fun _ _ hxy ↦ hxy⟩
  map_smul' _ _ := rfl

/-- Inclusion `A →_G P` of a `G`-invariant subposet `A : SubMulAction G P`. -/
def EquivariantOrderHom.subMulActionSubtype {G P : Type*} [Preorder P] [Monoid G] [MulAction G P]
    (A : SubMulAction G P) : EquivariantOrderHom G A P where
  toOrderHom := ⟨Subtype.val, fun _ _ hxy ↦ hxy⟩
  map_smul' _ _ := rfl

/-- Canonical `G`-equivariant order isomorphism `(⊤ : SubMulAction G P) ≃o_G P`. -/
def EquivariantOrderIso.subMulActionTop (G P : Type*) [Preorder P] [Monoid G] [MulAction G P] :
    EquivariantOrderIso G (⊤ : SubMulAction G P) P where
  toOrderIso :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  map_smul' _ _ := rfl

/-- Set difference `B \ A` of two `G`-invariant subsets of a `G`-set `P` (`Group G`). -/
def subMulActionSdiff {G P : Type*} [Group G] [MulAction G P]
    (B A : SubMulAction G P) : SubMulAction G P where
  carrier := (B : Set P) \ (A : Set P)
  smul_mem' g x hx := ⟨B.smul_mem g hx.1, fun hgxA ↦ hx.2 (by simpa using A.smul_mem g⁻¹ hgxA)⟩

@[simp]
theorem mem_subMulActionSdiff_iff {G P : Type*} [Group G] [MulAction G P]
    {B A : SubMulAction G P} {x : P} :
    x ∈ subMulActionSdiff B A ↔ x ∈ B ∧ x ∉ A := Iff.rfl

theorem subMulActionSdiff_le {G P : Type*} [Group G] [MulAction G P]
    (B A : SubMulAction G P) : subMulActionSdiff B A ≤ B := fun _ hx ↦ hx.1

/-! ### Target `G`-poset `Q_n G` (`CrossTarget G n`) and cross-index `xind` -/

/-- Target `G`-poset with elements `(sign, val)` in `G × Fin (n + 1)` ordered strictly by level
`(g, i) < (h, j) ↔ i < j`. -/
@[ext]
structure CrossTarget (G : Type*) (n : ℕ) where
  /-- Group component (`sign`) in `G`. -/
  sign : G
  /-- Level component (`value`) in `Fin (n + 1)`. -/
  val : Fin (n + 1)
  deriving DecidableEq

instance instFintypeCrossTarget (G : Type*) [Fintype G] (n : ℕ) : Fintype (CrossTarget G n) :=
  Fintype.ofEquiv (G × Fin (n + 1))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.sign, x.val)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instFiniteCrossTarget (G : Type*) [Finite G] (n : ℕ) : Finite (CrossTarget G n) :=
  Finite.of_equiv (G × Fin (n + 1))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.sign, x.val)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instNonemptyCrossTarget (G : Type*) [Nonempty G] (n : ℕ) : Nonempty (CrossTarget G n) :=
  ⟨⟨Classical.arbitrary G, 0⟩⟩

instance instPartialOrderCrossTarget (G : Type*) (n : ℕ) : PartialOrder (CrossTarget G n) where
  le x y := x = y ∨ x.val < y.val
  lt x y := x.val < y.val
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (hxy.trans hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact False.elim (lt_asymm hxy hyx)
  lt_iff_le_not_ge x y := by
    refine ⟨fun hlt ↦ ⟨Or.inr hlt, ?_⟩, fun ⟨hle, hnge⟩ ↦ ?_⟩
    · rintro (rfl | hgt)
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt hgt
    · rcases hle with rfl | hlt
      · exact False.elim (hnge (Or.inl rfl))
      · exact hlt

@[simp]
theorem CrossTarget.lt_iff {G : Type*} {n : ℕ} {x y : CrossTarget G n} :
    x < y ↔ x.val < y.val := Iff.rfl

theorem CrossTarget.le_iff {G : Type*} {n : ℕ} {x y : CrossTarget G n} :
    x ≤ y ↔ x = y ∨ x.val < y.val := Iff.rfl

theorem CrossTarget.val_mono {G : Type*} {n : ℕ} {x y : CrossTarget G n} (h : x ≤ y) :
    x.val ≤ y.val := by
  rcases h with rfl | hlt
  · exact le_rfl
  · exact hlt.le

theorem CrossTarget.eq_of_le_of_val_eq {G : Type*} {n : ℕ} {x y : CrossTarget G n}
    (h : x ≤ y) (hv : x.val = y.val) : x = y := by
  rcases h with rfl | hlt
  · rfl
  · exact False.elim ((hv ▸ hlt).false)

@[simp]
theorem CrossTarget.zero_le_iff {G : Type*} {x y : CrossTarget G 0} :
    x ≤ y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.le⟩
  rcases h with rfl | hlt
  · rfl
  · omega

instance instSMulCrossTarget (G : Type*) [SMul G G] (n : ℕ) : SMul G (CrossTarget G n) where
  smul g x := ⟨g • x.sign, x.val⟩

@[simp]
theorem CrossTarget.smul_sign {G : Type*} [SMul G G] {n : ℕ} (g : G) (x : CrossTarget G n) :
    (g • x).sign = g • x.sign := rfl

@[simp]
theorem CrossTarget.smul_val {G : Type*} [SMul G G] {n : ℕ} (g : G) (x : CrossTarget G n) :
    (g • x).val = x.val := rfl

instance instMulActionCrossTarget (G : Type*) [Monoid G] (n : ℕ) :
    MulAction G (CrossTarget G n) where
  one_smul x := by ext <;> simp
  mul_smul g h x := by ext <;> simp [mul_assoc]

instance instCovariantLECrossTarget (G : Type*) [Group G] (n : ℕ) :
    CovariantClass G (CrossTarget G n) (· • ·) (· ≤ ·) where
  elim g x y hxy := by
    rcases hxy with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr hlt

theorem isFreeAction_crossTarget (G : Type*) [Group G] (n : ℕ) :
    IsFreeAction G (CrossTarget G n) := fun _ x hgx ↦
  mul_right_cancel ((congrArg CrossTarget.sign hgx).trans (one_mul x.sign).symm)

/-- Distinct elements in the same `G`-orbit of `CrossTarget G n` are incomparable. -/
theorem CrossTarget.not_le_smul_of_ne_one {G : Type*} [Group G] {n : ℕ} {g : G} (hg : g ≠ 1)
    (x : CrossTarget G n) : ¬ x ≤ g • x := by
  rintro (heq | hlt)
  · exact hg (isFreeAction_crossTarget G n heq.symm)
  · exact lt_irrefl x.val hlt

/-- Order-preserving `G`-equivariant inclusion `Q_m G →_G Q_n G` for `m ≤ n`. -/
def CrossTarget.castLE {G : Type*} [SMul G G] {m n : ℕ} (h : m ≤ n) :
    EquivariantOrderHom G (CrossTarget G m) (CrossTarget G n) where
  toOrderHom :=
    { toFun := fun x ↦ ⟨x.sign, Fin.castLE (Nat.succ_le_succ h) x.val⟩
      monotone' := fun _ _ hxy ↦ by
        rcases hxy with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (by simpa using hlt) }
  map_smul' _ _ := rfl

@[simp]
theorem CrossTarget.castLE_sign {G : Type*} [SMul G G] {m n : ℕ} (h : m ≤ n)
    (x : CrossTarget G m) : (CrossTarget.castLE (G := G) h x).sign = x.sign := by
  rw [CrossTarget.castLE]; rfl

@[simp]
theorem CrossTarget.castLE_val {G : Type*} [SMul G G] {m n : ℕ} (h : m ≤ n)
    (x : CrossTarget G m) :
    (CrossTarget.castLE (G := G) h x).val = Fin.castLE (Nat.succ_le_succ h) x.val := by
  rw [CrossTarget.castLE]; rfl

/-- Constructor for `EquivariantOrderHom G P (CrossTarget G 0)` from a `G`-equivariant map `P → G`
constant along order relations. -/
def EquivariantOrderHom.ofConstSign {G P : Type*} [Preorder P] [SMul G G] [SMul G P]
    (f : P → G) (hmono : ∀ ⦃x y : P⦄, x ≤ y → f x = f y)
    (hsmul : ∀ (g : G) (x : P), f (g • x) = g • f x) :
    EquivariantOrderHom G P (CrossTarget G 0) where
  toOrderHom :=
    { toFun := fun p ↦ ⟨f p, 0⟩
      monotone' := fun _ _ hxy ↦ CrossTarget.zero_le_iff.mpr (by ext <;> simp [hmono hxy]) }
  map_smul' g x := by ext <;> simp [hsmul g x]

@[simp]
theorem EquivariantOrderHom.ofConstSign_sign {G P : Type*} [Preorder P] [SMul G G] [SMul G P]
    (f : P → G) (hmono : ∀ ⦃x y : P⦄, x ≤ y → f x = f y)
    (hsmul : ∀ (g : G) (x : P), f (g • x) = g • f x) (p : P) :
    (EquivariantOrderHom.ofConstSign f hmono hsmul p).sign = f p := by
  rw [EquivariantOrderHom.ofConstSign]; rfl

/-- Cross-index `xind G P : ℕ∞` of a `G`-poset `P`, defined as the infimum of `n : ℕ` admitting a
`G`-equivariant monotone map `P →_G CrossTarget G n` (`⊤` when none exists). -/
noncomputable def xind (G : Type*) (P : Type*) [Preorder P] [SMul G G] [SMul G P] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (EquivariantOrderHom G P (CrossTarget G n))), (n : ℕ∞)

theorem xind_def (G : Type*) (P : Type*) [Preorder P] [SMul G G] [SMul G P] :
    xind G P = ⨅ (n : ℕ) (_ : Nonempty (EquivariantOrderHom G P (CrossTarget G n))), (n : ℕ∞) := by
  simp only [xind]

@[simp]
theorem xind_le_natCast_iff {G P : Type*} [Preorder P] [SMul G G] [SMul G P] (n : ℕ) :
    xind G P ≤ (n : ℕ∞) ↔ Nonempty (EquivariantOrderHom G P (CrossTarget G n)) := by
  refine ⟨fun hle ↦ ?_, fun hne ↦ by rw [xind_def]; exact iInf₂_le n hne⟩
  have hlt : xind G P < ((n + 1 : ℕ) : ℕ∞) :=
    hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  rw [xind_def, iInf_lt_iff] at hlt
  obtain ⟨k, hk⟩ := hlt
  rw [iInf_lt_iff] at hk
  obtain ⟨⟨f⟩, hkn⟩ := hk
  have hle_kn : k ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkn)
  exact ⟨(CrossTarget.castLE hle_kn).comp f⟩

@[simp]
theorem xind_eq_zero_iff {G P : Type*} [Preorder P] [SMul G G] [SMul G P] :
    xind G P = 0 ↔ Nonempty (EquivariantOrderHom G P (CrossTarget G 0)) := by
  rw [← nonpos_iff_eq_zero]
  exact xind_le_natCast_iff 0

theorem xind_eq_zero_iff_exists_constSign {G P : Type*} [Preorder P] [SMul G G] [SMul G P] :
    xind G P = 0 ↔ ∃ f : P → G, (∀ ⦃x y : P⦄, x ≤ y → f x = f y) ∧
      ∀ (g : G) (x : P), f (g • x) = g • f x := by
  rw [xind_eq_zero_iff]
  refine ⟨fun ⟨ψ⟩ ↦ ⟨fun p ↦ (ψ p).sign, fun x y hxy ↦ ?_, fun g x ↦ by simp⟩,
    fun ⟨f, hmono, hsmul⟩ ↦ ⟨EquivariantOrderHom.ofConstSign f hmono hsmul⟩⟩
  exact congrArg CrossTarget.sign (CrossTarget.zero_le_iff.mp (ψ.monotone hxy))

theorem xind_mono {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G G] [SMul G P] [SMul G Q]
    (f : EquivariantOrderHom G P Q) : xind G P ≤ xind G Q := by
  rw [xind_def]
  exact le_iInf₂ fun n ⟨g⟩ ↦ (xind_le_natCast_iff n).mpr ⟨g.comp f⟩

theorem xind_congr {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G G] [SMul G P] [SMul G Q]
    (e : EquivariantOrderIso G P Q) : xind G P = xind G Q :=
  le_antisymm (xind_mono e.toEquivariantOrderHom) (xind_mono e.symm.toEquivariantOrderHom)

theorem xind_subMulAction_mono {G P : Type*} [Preorder P] [Monoid G] [MulAction G P] [SMul G G]
    {A B : SubMulAction G P} (h : A ≤ B) : xind G A ≤ xind G B :=
  xind_mono (EquivariantOrderHom.subMulActionInclusion h)

theorem xind_subMulAction_le {G P : Type*} [Preorder P] [Monoid G] [MulAction G P] [SMul G G]
    (A : SubMulAction G P) : xind G A ≤ xind G P :=
  xind_mono (EquivariantOrderHom.subMulActionSubtype A)

@[simp]
theorem xind_subMulAction_top (G P : Type*) [Preorder P] [Monoid G] [MulAction G P] [SMul G G] :
    xind G (⊤ : SubMulAction G P) = xind G P :=
  xind_congr (EquivariantOrderIso.subMulActionTop G P)

/-! ### Simplicial `G`-actions, face posets, geometric realizations, `sind`, and `topInd` -/

/-- Scoped `G`-action on `Face K` induced by a simplicial `G`-action on `K`. -/
noncomputable scoped instance instFaceMulAction {V G : Type*} [Group G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] :
    MulAction G (Face K) :=
  K.faceMulAction G

@[simp]
theorem coe_smul_face {V G : Type*} [Group G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (g : G) (σ : Face K) :
    ((g • σ : Face K) : Finset V) = σ.1.map ⟨(g • ·), MulAction.injective g⟩ :=
  rfl

scoped instance instFaceCovariantLE {V G : Type*} [Group G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] :
    CovariantClass G (Face K) (· • ·) (· ≤ ·) :=
  ⟨fun _ _ _ hστ _ hv ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map_of_mem _ (hστ hu)⟩

scoped instance instBarycentricSubdivisionIsSimplicialAction {V G : Type*} [Group G]
    [MulAction G V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] :
    K.barycentricSubdivision.IsSimplicialAction G :=
  AbstractSimplicialComplex.IsSimplicialAction.barycentricSubdivision

/-- Scoped `G`-action on `K.Realization` induced by a simplicial `G`-action on `K`. -/
noncomputable scoped instance instRealizationMulAction {V G : Type*} [Group G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] :
    MulAction G K.Realization :=
  K.realizationMulAction G

theorem smul_realization_val {V G : Type*} [Group G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (g : G) (x : K.Realization) :
    ((g • x : K.Realization) : V →₀ ℝ) = Finsupp.mapDomain (g • ·) x.1 := by
  let _ := Classical.decEq V
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (K.smulSimplicialMap g) x

private lemma mapDomain_smul_apply {V G : Type*} [Group G] [MulAction G V] (g : G) (f : V →₀ ℝ)
    (v : V) : Finsupp.mapDomain (g • ·) f v = f (g⁻¹ • v) := by
  conv_lhs => rw [← smul_inv_smul g v]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) f (g⁻¹ • v)

@[simp]
theorem smul_realization_vertex {V G : Type*} [Group G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (g : G) (v : V) :
    g • K.vertex v = K.vertex (g • v) := by
  let _ := Classical.decEq V
  change (K.smulSimplicialMap g).realizationMap (K.vertex v) = K.vertex (g • v)
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
    AbstractSimplicialComplex.smulSimplicialMap_apply]

/-- Equivalence of freeness of a simplicial `G`-action on the geometric realization `K.Realization`
and on the face poset `Face K`. -/
theorem isFreeAction_realization_iff_face {V G : Type*} [Group G] [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    IsFreeAction G K.Realization ↔ IsFreeAction G (Face K) := by
  refine ⟨fun hR g σ hgσ ↦ ?_, fun hF g x hgx ↦ ?_⟩
  · let b : K.Realization := ⟨K.faceBarycenter σ,
      AbstractSimplicialComplex.mem_realization_iff.mpr ⟨σ.1, σ.2, K.faceBarycenter_mem σ⟩⟩
    have hgb : g • b = b := by
      apply Subtype.ext
      rw [smul_realization_val]
      ext v
      rw [mapDomain_smul_apply]
      change K.faceBarycenter σ (g⁻¹ • v) = K.faceBarycenter σ v
      rw [K.faceBarycenter_apply, K.faceBarycenter_apply]
      have hmem : g⁻¹ • v ∈ σ.1 ↔ v ∈ σ.1 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hm : g • (g⁻¹ • v) ∈ (g • σ).1 := Finset.mem_map_of_mem _ h
          simpa [hgσ] using hm
        · rw [← hgσ] at h
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
          simpa using hu
      by_cases hv : v ∈ σ.1 <;> simp [hmem, hv]
    exact hR hgb
  · have hsupp : g • K.carrier x = K.carrier x := by
      apply Subtype.ext
      ext v
      simp only [coe_smul_face, AbstractSimplicialComplex.carrier_val, Finsupp.mem_support_iff,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨u, hu, hgu⟩ ↦ ?_, fun hv ↦ ⟨g⁻¹ • v, ?_, smul_inv_smul g v⟩⟩
      · subst hgu
        have hval := congrArg (fun z : K.Realization ↦ z.1 (g • u)) hgx
        rw [smul_realization_val, mapDomain_smul_apply, inv_smul_smul] at hval
        exact hval.symm.trans_ne hu
      · have hval := congrArg (fun z : K.Realization ↦ z.1 v) hgx
        rw [smul_realization_val, mapDomain_smul_apply] at hval
        exact hval.trans_ne hv
    exact hF hsupp

scoped instance instOrderComplexIsSimplicialAction {G P : Type*} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] :
    (orderComplex P).IsSimplicialAction G := by
  rw [AbstractSimplicialComplex.isSimplicialAction_iff]
  intro g σ hσ
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
  refine ⟨Finset.Nonempty.map hσ.1, fun x hx y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
  dsimp only [Function.Embedding.coeFn_mk]
  exact (hσ.2 x₀ hx₀ y₀ hy₀).imp (fun h ↦ CovariantClass.elim g h)
    (fun h ↦ CovariantClass.elim g h)

/-- For any free `G`-poset `P`, the induced `G`-action on the face poset of `orderComplex P` is
free (every nonempty finite chain has a unique minimum, which any stabilizer element must fix). -/
theorem isFreeAction_orderComplex_face {G P : Type*} [PartialOrder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P) :
    IsFreeAction G (Face (orderComplex P)) := by
  intro g σ hgσ
  have hchain := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.2
  obtain ⟨m, hm_mem, hm_min⟩ := σ.1.exists_minimal hchain.1
  have hm_le : ∀ x ∈ σ.1, m ≤ x := fun x hx ↦ by
    rcases TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex σ.2 hm_mem hx with h | h
    · exact h
    · exact hm_min hx h
  have hgm_mem : g • m ∈ σ.1 := by
    have h1 : g • m ∈ (g • σ).1 := Finset.mem_map_of_mem _ hm_mem
    rwa [hgσ] at h1
  have hginv_mem : g⁻¹ • m ∈ σ.1 := by
    have h1 : m ∈ (g • σ).1 := by rwa [hgσ]
    obtain ⟨u, hu, hgu⟩ := Finset.mem_map.mp h1
    dsimp only [Function.Embedding.coeFn_mk] at hgu
    have hu_eq : u = g⁻¹ • m := by rw [← hgu, inv_smul_smul]
    rwa [← hu_eq]
  have h1 : m ≤ g • m := hm_le (g • m) hgm_mem
  have h2 : g • m ≤ m := by
    have h3 : g • m ≤ g • (g⁻¹ • m) := CovariantClass.elim g (hm_le (g⁻¹ • m) hginv_mem)
    rwa [smul_inv_smul] at h3
  exact hfree (le_antisymm h2 h1)

theorem isFreeAction_orderComplex_realization {G P : Type*} [PartialOrder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P) :
    IsFreeAction G (orderComplex P).Realization :=
  (isFreeAction_realization_iff_face (orderComplex P)).mpr (isFreeAction_orderComplex_face hfree)

/-- Characterization of simplices in `Δ(Q_n G)`: a finite subset of `CrossTarget G n` is a face iff
it is nonempty and its `val` projection into `Fin (n + 1)` is injective. -/
theorem mem_orderComplex_crossTarget_iff {G : Type*} {n : ℕ} {σ : Finset (CrossTarget G n)} :
    σ ∈ orderComplex (CrossTarget G n) ↔
      σ.Nonempty ∧ Set.InjOn CrossTarget.val (σ : Set (CrossTarget G n)) := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
  refine ⟨fun ⟨hne, hch⟩ ↦ ⟨hne, fun x hx y hy hval ↦ ?_⟩,
    fun ⟨hne, hinj⟩ ↦ ⟨hne, fun x hx y hy ↦ ?_⟩⟩
  · rcases hch x hx y hy with hle | hge
    · exact CrossTarget.eq_of_le_of_val_eq hle hval
    · exact (CrossTarget.eq_of_le_of_val_eq hge hval.symm).symm
  · rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl (hinj hx hy heq))
    · exact Or.inr (Or.inr hgt)

/-- A `G`-equivariant simplicial map between abstract simplicial complexes, requiring no
`DecidableEq` assumption on the vertex types. -/
structure EquivariantSimplicialMap (G : Type*) {V W : Type*} [SMul G V] [SMul G W]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) where
  /-- Underlying vertex map `V → W`. -/
  toFun : V → W
  map_face' : ∀ ⦃σ : Finset V⦄, σ ∈ K → @Finset.image V W (Classical.decEq W) toFun σ ∈ L
  map_smul' : ∀ (g : G) (v : V), toFun (g • v) = g • toFun v

instance instFunLikeEquivariantSimplicialMap (G : Type*) {V W : Type*} [SMul G V] [SMul G W]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) :
    FunLike (EquivariantSimplicialMap G K L) V W where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem EquivariantSimplicialMap.ext {G V W : Type*} [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {f₁ f₂ : EquivariantSimplicialMap G K L} (h : ∀ v, f₁ v = f₂ v) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp]
theorem EquivariantSimplicialMap.mk_apply {G V W : Type*} [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (toFun : V → W)
    (hface : ∀ ⦃σ : Finset V⦄, σ ∈ K → @Finset.image V W (Classical.decEq W) toFun σ ∈ L)
    (hsmul : ∀ (g : G) (v : V), toFun (g • v) = g • toFun v) (v : V) :
    (EquivariantSimplicialMap.mk (G := G) (K := K) (L := L) toFun hface hsmul) v = toFun v :=
  rfl

@[simp]
theorem EquivariantSimplicialMap.map_smul {G V W : Type*} [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : EquivariantSimplicialMap G K L) (g : G) (v : V) :
    f (g • v) = g • f v :=
  f.map_smul' g v

theorem EquivariantSimplicialMap.image_mem {G V W : Type*} [DecidableEq W] [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : EquivariantSimplicialMap G K L) {σ : Finset V} (hσ : σ ∈ K) : σ.image f ∈ L := by
  have heq : σ.image f = @Finset.image V W (Classical.decEq W) f σ := by
    ext w
    simp [@Finset.mem_image V W (Classical.decEq W)]
  rw [heq]
  exact f.map_face' hσ

/-- Underlying `PreAbstractSimplicialComplex.SimplicialMap` given `[DecidableEq W]`. -/
def EquivariantSimplicialMap.toSimplicialMap {G V W : Type*} [DecidableEq W] [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : EquivariantSimplicialMap G K L) :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex where
  toFun := f
  map_face' _ hσ := f.image_mem hσ

@[simp]
theorem EquivariantSimplicialMap.coe_toSimplicialMap {G V W : Type*} [DecidableEq W]
    [SMul G V] [SMul G W] {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : EquivariantSimplicialMap G K L) : ⇑f.toSimplicialMap = ⇑f := by
  ext v
  simp [EquivariantSimplicialMap.toSimplicialMap]

/-- Constructor for `EquivariantSimplicialMap` from an upstream `SimplicialMap`. -/
def EquivariantSimplicialMap.ofSimplicialMap {G V W : Type*} [DecidableEq W] [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) : EquivariantSimplicialMap G K L where
  toFun := f
  map_face' σ hσ := by
    have heq : @Finset.image V W (Classical.decEq W) f σ = Finset.image f σ := by
      ext w
      simp [@Finset.mem_image V W (Classical.decEq W)]
    rw [heq]
    exact f.map_face hσ
  map_smul' := hf

@[simp]
theorem EquivariantSimplicialMap.ofSimplicialMap_apply {G V W : Type*} [DecidableEq W] [SMul G V]
    [SMul G W] {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) (v : V) :
    EquivariantSimplicialMap.ofSimplicialMap f hf v = f v := by
  simp [EquivariantSimplicialMap.ofSimplicialMap]

/-- Identity `G`-equivariant simplicial map. -/
def EquivariantSimplicialMap.id (G : Type*) {V : Type*} [SMul G V]
    (K : AbstractSimplicialComplex V) : EquivariantSimplicialMap G K K where
  toFun v := v
  map_face' σ hσ := by
    let _ := Classical.decEq V
    simpa using hσ
  map_smul' _ _ := rfl

@[simp]
theorem EquivariantSimplicialMap.id_apply (G : Type*) {V : Type*} [SMul G V]
    (K : AbstractSimplicialComplex V) (v : V) :
    EquivariantSimplicialMap.id G K v = v := by
  simp [EquivariantSimplicialMap.id]

/-- Composition of `G`-equivariant simplicial maps. -/
def EquivariantSimplicialMap.comp {G V W U : Type*} [SMul G V] [SMul G W] [SMul G U]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {M : AbstractSimplicialComplex U} (f₂ : EquivariantSimplicialMap G L M)
    (f₁ : EquivariantSimplicialMap G K L) : EquivariantSimplicialMap G K M where
  toFun v := f₂ (f₁ v)
  map_face' σ hσ := by
    let _ := Classical.decEq W
    let _ := Classical.decEq U
    have hcomp : @Finset.image V U (Classical.decEq U) (fun v ↦ f₂ (f₁ v)) σ =
        @Finset.image W U (Classical.decEq U) f₂
          (@Finset.image V W (Classical.decEq W) f₁ σ) := by
      ext u
      simp [@Finset.mem_image V U (Classical.decEq U),
        @Finset.mem_image W U (Classical.decEq U),
        @Finset.mem_image V W (Classical.decEq W)]
    rw [hcomp]
    exact f₂.map_face' (f₁.map_face' hσ)
  map_smul' g v := by simp

@[simp]
theorem EquivariantSimplicialMap.comp_apply {G V W U : Type*} [SMul G V] [SMul G W] [SMul G U]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {M : AbstractSimplicialComplex U} (f₂ : EquivariantSimplicialMap G L M)
    (f₁ : EquivariantSimplicialMap G K L) (v : V) :
    f₂.comp f₁ v = f₂ (f₁ v) := by
  simp [EquivariantSimplicialMap.comp]

/-- Inclusion of a `G`-invariant subcomplex `K ≤ L`. -/
def EquivariantSimplicialMap.inclusion (G : Type*) {V : Type*} [SMul G V]
    {K L : AbstractSimplicialComplex V} (h : K ≤ L) : EquivariantSimplicialMap G K L where
  toFun v := v
  map_face' σ hσ := by
    let _ := Classical.decEq V
    have h1 : @Finset.image V V (Classical.decEq V) (fun v ↦ v) σ = σ := Finset.image_id
    rw [h1]
    exact h hσ
  map_smul' _ _ := rfl

/-- Induced `G`-equivariant simplicial map `Δ f : Δ P →_G Δ Q` from
`f : EquivariantOrderHom G P Q`. -/
noncomputable def EquivariantSimplicialMap.ofOrderHom {G P Q : Type*} [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] (f : EquivariantOrderHom G P Q) :
    EquivariantSimplicialMap G (orderComplex P) (orderComplex Q) :=
  let _ := Classical.decEq Q
  EquivariantSimplicialMap.ofSimplicialMap (orderComplexMap f.toOrderHom) fun g p ↦ by
    simp [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]

@[simp]
theorem EquivariantSimplicialMap.ofOrderHom_apply {G P Q : Type*} [Preorder P] [Preorder Q]
    [SMul G P] [SMul G Q] (f : EquivariantOrderHom G P Q) (p : P) :
    EquivariantSimplicialMap.ofOrderHom f p = f p := by
  let _ := Classical.decEq Q
  change orderComplexMap f.toOrderHom p = f p
  exact TauCeti.AbstractSimplicialComplex.orderComplexMap_apply f.toOrderHom p

/-- Induced `G`-equivariant monotone map `Face K →_G Face L` from
`f : EquivariantSimplicialMap G K L`. -/
noncomputable def EquivariantSimplicialMap.faceOrderHom {G V W : Type*} [Group G]
    [MulAction G V] [MulAction G W] {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] (f : EquivariantSimplicialMap G K L) :
    EquivariantOrderHom G (Face K) (Face L) :=
  let _ := Classical.decEq W
  { toOrderHom :=
      { toFun := fun σ ↦ ⟨σ.1.image f, f.image_mem σ.2⟩
        monotone' := fun _ _ hστ ↦ Finset.image_subset_image hστ }
    map_smul' := fun g σ ↦ by
      apply Subtype.ext
      ext w
      simp only [coe_smul_face, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hfu⟩ ↦ ⟨f u, ⟨u, hu, rfl⟩, by rw [← hfu, f.map_smul]⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, hfu⟩ ↦ ⟨g • u, ⟨u, hu, rfl⟩, by rw [f.map_smul, hfu]⟩⟩ }

/-- Induced continuous `G`-equivariant map `|K| →_G |L|` on geometric realizations. -/
noncomputable def EquivariantSimplicialMap.realizationEquivariantMap {G V W : Type*} [Group G]
    [MulAction G V] [MulAction G W] {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] (f : EquivariantSimplicialMap G K L) :
    EquivariantMap G K.Realization L.Realization :=
  let _ := Classical.decEq W
  { toContinuousMap := f.toSimplicialMap.realizationMap
    map_smul' := fun g x ↦ by
      apply Subtype.ext
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, smul_realization_val,
        smul_realization_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      ext v
      simp }

/-- Simplicial index `sind G K : ℕ∞` of a `G`-simplicial complex `K`, defined as the infimum of
`n : ℕ` admitting a `G`-equivariant simplicial map `K →_G orderComplex (CrossTarget G n)`. -/
noncomputable def sind (G : Type*) {V : Type*} [SMul G G] [SMul G V]
    (K : AbstractSimplicialComplex V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (EquivariantSimplicialMap G K (orderComplex (CrossTarget G n)))), (n : ℕ∞)

theorem sind_def (G : Type*) {V : Type*} [SMul G G] [SMul G V]
    (K : AbstractSimplicialComplex V) :
    sind G K =
      ⨅ (n : ℕ) (_ : Nonempty (EquivariantSimplicialMap G K (orderComplex (CrossTarget G n)))),
        (n : ℕ∞) := by
  simp only [sind]

@[simp]
theorem sind_le_natCast_iff {G V : Type*} [SMul G G] [SMul G V]
    {K : AbstractSimplicialComplex V} (n : ℕ) :
    sind G K ≤ (n : ℕ∞) ↔
      Nonempty (EquivariantSimplicialMap G K (orderComplex (CrossTarget G n))) := by
  refine ⟨fun hle ↦ ?_, fun hne ↦ by rw [sind_def]; exact iInf₂_le n hne⟩
  have hlt : sind G K < ((n + 1 : ℕ) : ℕ∞) :=
    hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  rw [sind_def, iInf_lt_iff] at hlt
  obtain ⟨k, hk⟩ := hlt
  rw [iInf_lt_iff] at hk
  obtain ⟨⟨f⟩, hkn⟩ := hk
  have hle_kn : k ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkn)
  exact ⟨(EquivariantSimplicialMap.ofOrderHom (CrossTarget.castLE hle_kn)).comp f⟩

@[simp]
theorem sind_eq_zero_iff {G V : Type*} [SMul G G] [SMul G V] {K : AbstractSimplicialComplex V} :
    sind G K = 0 ↔ Nonempty (EquivariantSimplicialMap G K (orderComplex (CrossTarget G 0))) := by
  rw [← nonpos_iff_eq_zero]
  exact sind_le_natCast_iff 0

theorem sind_mono {G V W : Type*} [SMul G G] [SMul G V] [SMul G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : EquivariantSimplicialMap G K L) : sind G K ≤ sind G L := by
  rw [sind_def]
  exact le_iInf₂ fun n ⟨g⟩ ↦ (sind_le_natCast_iff n).mpr ⟨g.comp f⟩

/-- Equivariant topological mapping index `topInd G K = EquivariantMap.topIndex G K.Realization` of
a `G`-simplicial complex `K`. -/
noncomputable def topInd (G : Type*) [Group G] [TopologicalSpace G] {V : Type*} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] : ℕ∞ :=
  EquivariantMap.topIndex G K.Realization

theorem topInd_def (G : Type*) [Group G] [TopologicalSpace G] {V : Type*} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    topInd G K = EquivariantMap.topIndex G K.Realization := by
  simp only [topInd]

@[simp]
theorem topInd_le_natCast_iff {G V : Type*} [Group G] [TopologicalSpace G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] (n : ℕ) :
    topInd G K ≤ (n : ℕ∞) ↔ Nonempty (EquivariantMap G K.Realization (TopJoin.iteratedJoin n G)) :=
  EquivariantMap.topIndex_le_natCast_iff n

@[simp]
theorem topInd_eq_zero_iff {G V : Type*} [Group G] [TopologicalSpace G] [MulAction G V]
    {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G] :
    topInd G K = 0 ↔ Nonempty (EquivariantMap G K.Realization G) :=
  EquivariantMap.topIndex_eq_zero_iff

theorem topInd_mono {G V W : Type*} [Group G] [TopologicalSpace G] [MulAction G V] [MulAction G W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G]
    (f : EquivariantSimplicialMap G K L) : topInd G K ≤ topInd G L :=
  EquivariantMap.topIndex_le_of_equivariantMap f.realizationEquivariantMap

theorem topInd_subcomplex_mono {G V : Type*} [Group G] [TopologicalSpace G] [MulAction G V]
    {K L : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G]
    (h : K ≤ L) : topInd G K ≤ topInd G L :=
  topInd_mono (EquivariantSimplicialMap.inclusion G h)

/-! ### Equivariant homeomorphism `|sd(K)| ≃ₜ_G |K|` -/

/-- Canonical `G`-equivariant homeomorphism `|sd(K)| ≃ₜ_G |K|` upgrading
`AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`. -/
noncomputable def barycentricSubdivisionEquivariantHomeomorph (G : Type*) {V : Type*} [Group G]
    [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    EquivariantHomeomorph G K.barycentricSubdivision.Realization K.Realization where
  toHomeomorph := K.barycentricSubdivisionRealizationHomeomorph
  map_smul' g x := by
    apply Subtype.ext
    change (K.barycentricSubdivisionRealizationHomeomorph (g • x) : V →₀ ℝ) =
      ((g • K.barycentricSubdivisionRealizationHomeomorph x : K.Realization) : V →₀ ℝ)
    rw [K.barycentricSubdivisionRealizationHomeomorph_apply,
      K.barycentricSubdivisionRealizationHomeomorph_apply, smul_realization_val,
      K.barycentricSubdivisionRealizationMap_val, K.barycentricSubdivisionRealizationMap_val,
      smul_realization_val, K.barycentricSubdivisionLinearMap_eq_linearCombination,
      Finsupp.linearCombination_mapDomain]
    have hcomp : K.faceBarycenter ∘ (g • · : Face K → Face K) =
        fun σ ↦ Finsupp.mapDomain (g • ·) (K.faceBarycenter σ) := by
      classical
      ext σ v
      have hmem : v ∈ (g • σ).1 ↔ g⁻¹ • v ∈ σ.1 := by
        simp only [coe_smul_face, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u, hu, hgu⟩ ↦ by rw [← hgu, inv_smul_smul]; exact hu,
          fun h ↦ ⟨g⁻¹ • v, h, smul_inv_smul g v⟩⟩
      have hcard : (g • σ).1.card = σ.1.card := Finset.card_map _
      simp only [Function.comp_apply, mapDomain_smul_apply, K.faceBarycenter_apply, hcard, hmem]
    rw [hcomp]
    let L : (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (g • ·)
    change Finsupp.linearCombination ℝ (L ∘ K.faceBarycenter) x.1 =
      L (Finsupp.linearCombination ℝ K.faceBarycenter x.1)
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun σ _ ↦ (L.map_smul (x.1 σ) (K.faceBarycenter σ)).symm

@[simp]
theorem topInd_barycentricSubdivision (G : Type*) [Group G] [TopologicalSpace G] {V : Type*}
    [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    topInd G K.barycentricSubdivision = topInd G K :=
  EquivariantMap.topIndex_eq_of_equivariantHomeomorph
    (barycentricSubdivisionEquivariantHomeomorph G K)

/-! ### Canonical `G`-equivariant homeomorphism `|Δ(Q_n G)| ≃ₜ_G E_n G` -/

private noncomputable def crossRealizationWeights {G : Type u} {n : ℕ}
    (x : (orderComplex (CrossTarget G n)).Realization) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.mapDomain CrossTarget.val x.1
  nonneg j := by
    change 0 ≤ (Finsupp.mapDomain CrossTarget.val x.1) j
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    exact Finset.sum_nonneg fun v _ ↦ by
      dsimp only
      rw [Finsupp.single_apply]
      split_ifs
      · exact AbstractSimplicialComplex.Realization.nonneg _ x v
      · exact le_rfl
  total := by
    change (Finsupp.mapDomain CrossTarget.val x.1).sum (fun _ r ↦ r) = 1
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ rfl)]
    exact AbstractSimplicialComplex.Realization.sum_eq_one _ x

private lemma crossRealizationWeights_apply_of_subset {G : Type u} {n : ℕ}
    {s : Finset (CrossTarget G n)} {x : (orderComplex (CrossTarget G n)).Realization}
    (hs : x.1.support ⊆ s) (j : Fin (n + 1)) :
    (crossRealizationWeights x).weights j = ∑ u : s, if u.1.val = j then x.1 u.1 else 0 := by
  change (Finsupp.mapDomain CrossTarget.val x.1) j = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_of_support_subset x.1 hs _ (fun _ _ ↦ by simp), ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finsupp.single_apply]

private noncomputable def crossRealizationTuple {G : Type u} [One G] {n : ℕ}
    (s : Finset (CrossTarget G n)) (j : Fin (n + 1)) : G := by
  classical
  exact if h : ∃ v ∈ s, v.val = j then (Classical.choose h).sign else 1

private lemma crossRealizationTuple_eq_of_mem {G : Type u} [One G] {n : ℕ}
    {s : Finset (CrossTarget G n)} (hinj : Set.InjOn CrossTarget.val (s : Set (CrossTarget G n)))
    {v : CrossTarget G n} (hv : v ∈ s) :
    crossRealizationTuple s v.val = v.sign := by
  classical
  have hex : ∃ u ∈ s, u.val = v.val := ⟨v, hv, rfl⟩
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = v := hinj hspec.1 hv hspec.2
  simp [crossRealizationTuple, hex, heq]

private noncomputable def crossRealizationToJoinFun (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (n : ℕ) (x : (orderComplex (CrossTarget G n)).Realization) :
    TopJoin.iteratedJoin n G :=
  TopJoin.simplexQuot n G (crossRealizationWeights x, crossRealizationTuple x.1.support)

private lemma continuous_crossRealizationToJoinFun (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (n : ℕ) : Continuous (crossRealizationToJoinFun G n) := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  have hinj_σ : Set.InjOn CrossTarget.val (σ.1 : Set (CrossTarget G n)) :=
    (mem_orderComplex_crossTarget_iff.mp σ.2).2
  let aσ : Fin (n + 1) → G := crossRealizationTuple σ.1
  let wMap : AbstractSimplicialComplex.StandardSimplex σ.1 → StdSimplex ℝ (Fin (n + 1)) :=
    fun y ↦ crossRealizationWeights (AbstractSimplicialComplex.faceInclusion _ σ y)
  have hw_cont : Continuous wMap := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff,
      continuous_pi_iff]
    intro j
    have hEq : (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ (wMap y).weights j) =
        fun y ↦ ∑ u : σ.1,
          if u.1.val = j then (Finset.standardSimplexHomeomorph σ.1 y).weights u else 0 := by
      ext y
      have hsupp : (AbstractSimplicialComplex.faceInclusion _ σ y).1.support ⊆ σ.1 := by
        rw [AbstractSimplicialComplex.faceInclusion_val]
        exact AbstractSimplicialComplex.StandardSimplex.support_subset y
      rw [crossRealizationWeights_apply_of_subset hsupp j]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.standardSimplexHomeomorph_weights, AbstractSimplicialComplex.faceInclusion_val]
    change Continuous fun y ↦ (wMap y).weights j
    rw [hEq]
    refine continuous_finsetSum _ fun u _ ↦ ?_
    split_ifs
    · exact (StdSimplex.continuous_weights_apply ℝ u).comp
        (Finset.standardSimplexHomeomorph σ.1).continuous
    · exact continuous_const
  have hBase : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
      TopJoin.simplexQuot n G (wMap y, aσ)) :=
    (TopJoin.continuous_simplexQuot n G).comp (hw_cont.prodMk continuous_const)
  refine hBase.congr fun y ↦ ?_
  change TopJoin.simplexQuot n G (wMap y, aσ) =
    TopJoin.simplexQuot n G (wMap y,
      crossRealizationTuple (AbstractSimplicialComplex.faceInclusion _ σ y).1.support)
  refine (TopJoin.simplexQuot_eq_iff n _ _ _ _).mpr ⟨rfl, fun j hj ↦ ?_⟩
  have hsupp : (AbstractSimplicialComplex.faceInclusion _ σ y).1.support ⊆ σ.1 := by
    rw [AbstractSimplicialComplex.faceInclusion_val]
    exact AbstractSimplicialComplex.StandardSimplex.support_subset y
  rw [crossRealizationWeights_apply_of_subset hsupp j] at hj
  obtain ⟨u, _, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.ne'
  split_ifs at hu_pos with hval
  · subst hval
    have hu_mem : u.1 ∈ (AbstractSimplicialComplex.faceInclusion _ σ y).1.support :=
      Finsupp.mem_support_iff.mpr hu_pos
    have hinj_y : Set.InjOn CrossTarget.val
        ((AbstractSimplicialComplex.faceInclusion _ σ y).1.support : Set (CrossTarget G n)) :=
      hinj_σ.mono hsupp
    dsimp only [aσ]
    rw [crossRealizationTuple_eq_of_mem hinj_σ u.2, crossRealizationTuple_eq_of_mem hinj_y hu_mem]
  · exact False.elim (hu_pos rfl)

private def crossTupleEmb {G : Type u} {n : ℕ} (a : Fin (n + 1) → G) :
    Fin (n + 1) ↪ CrossTarget G n :=
  ⟨fun j ↦ ⟨a j, j⟩, fun _ _ h ↦ congrArg CrossTarget.val h⟩

@[simp]
private lemma crossTupleEmb_apply {G : Type u} {n : ℕ} (a : Fin (n + 1) → G) (j : Fin (n + 1)) :
    crossTupleEmb a j = ⟨a j, j⟩ :=
  rfl

private abbrev crossTupleFace {G : Type u} {n : ℕ} (a : Fin (n + 1) → G) :
    Face (orderComplex (CrossTarget G n)) :=
  ⟨Finset.univ.map (crossTupleEmb a),
    mem_orderComplex_crossTarget_iff.mpr ⟨Finset.Nonempty.map Finset.univ_nonempty, by
      intro x hx y hy hval
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
      simp only [crossTupleEmb_apply] at hval ⊢
      rw [hval]⟩⟩

private noncomputable def reindexCrossStdSimplex {G : Type u} {n : ℕ} (a : Fin (n + 1) → G)
    (w : StdSimplex ℝ (Fin (n + 1))) : StdSimplex ℝ (crossTupleFace a).1 where
  weights := Finsupp.equivFunOnFinite.symm (fun u ↦ w.weights u.1.val)
  nonneg u := by simp [w.weights_nonneg u.1.val]
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    let e : Fin (n + 1) ≃ (crossTupleFace a).1 :=
      { toFun := fun j ↦ ⟨crossTupleEmb a j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩
        invFun := fun u ↦ u.1.val
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp u.2
          apply Subtype.ext
          dsimp only
          have hjv : u.1.val = j := by rw [← hj]; rfl
          rw [hjv, hj] }
    have hsum : (∑ u : (crossTupleFace a).1, w.weights (e.symm u)) =
        ∑ j : Fin (n + 1), w.weights j :=
      Equiv.sum_comp e.symm (fun j ↦ w.weights j)
    have htot := w.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
    change (∑ u : (crossTupleFace a).1, w.weights (e.symm u)) = 1
    exact hsum.trans htot

private noncomputable def rawJoinToCrossRealization (G : Type u) (n : ℕ)
    (p : StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → G)) :
    (orderComplex (CrossTarget G n)).Realization :=
  AbstractSimplicialComplex.faceInclusion _ (crossTupleFace p.2)
    ((Finset.standardSimplexHomeomorph (crossTupleFace p.2).1).symm
      (reindexCrossStdSimplex p.2 p.1))

private lemma rawJoinToCrossRealization_val_apply {G : Type u} [DecidableEq G] {n : ℕ}
    (w : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1) → G) (v : CrossTarget G n) :
    (rawJoinToCrossRealization G n (w, a)).1 v =
      if v.sign = a v.val then w.weights v.val else 0 := by
  classical
  dsimp only [rawJoinToCrossRealization]
  rw [AbstractSimplicialComplex.faceInclusion_val, Finset.standardSimplexHomeomorph_symm_val]
  by_cases hv : v.sign = a v.val
  · have hmem : v ∈ (crossTupleFace a).1 := by
      have hv_eq : v = crossTupleEmb a v.val := by ext <;> simp [hv]
      rw [hv_eq]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ v.val)
    let u : (crossTupleFace a).1 := ⟨v, hmem⟩
    have hmap : Finsupp.mapDomain (Subtype.val : (crossTupleFace a).1 → CrossTarget G n)
        (reindexCrossStdSimplex a w).weights v = (reindexCrossStdSimplex a w).weights u :=
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ u
    rw [hmap]
    simp [u, hv, reindexCrossStdSimplex]
  · simp only [hv, ↓reduceIte]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨u, rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp u.2
    have hsign : u.1.sign = a u.1.val := by rw [← hj]; rfl
    exact hv hsign

private lemma continuous_rawJoinToCrossRealization (G : Type u) [TopologicalSpace G]
    [DiscreteTopology G] (n : ℕ) : Continuous (rawJoinToCrossRealization G n) := by
  rw [continuous_prod_of_discrete_right]
  intro a
  have hReindex : Continuous (reindexCrossStdSimplex a) := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (crossTupleFace a).1).continuous_iff,
      continuous_pi_iff]
    intro u
    simpa [reindexCrossStdSimplex] using StdSimplex.continuous_weights_apply ℝ u.1.val
  exact (AbstractSimplicialComplex.continuous_faceInclusion _ (crossTupleFace a)).comp
    ((Finset.standardSimplexHomeomorph (crossTupleFace a).1).symm.continuous.comp hReindex)

/-- Canonical `G`-equivariant homeomorphism `|(orderComplex (CrossTarget G n))| ≃ₜ_G E_n G` for
any discrete group `G`. -/
noncomputable def realizationCrossTargetEquivariantHomeomorph (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (n : ℕ) :
    EquivariantHomeomorph G (orderComplex (CrossTarget G n)).Realization
      (TopJoin.iteratedJoin n G) := by
  classical
  have hraw_eq : ∀ w w' a a',
      TopJoin.simplexQuot n G (w, a) = TopJoin.simplexQuot n G (w', a') →
      rawJoinToCrossRealization G n (w, a) = rawJoinToCrossRealization G n (w', a') := by
    intro w w' a a' h
    obtain ⟨rfl, ha⟩ := (TopJoin.simplexQuot_eq_iff n w w' a a').mp h
    apply Subtype.ext
    ext v
    rw [rawJoinToCrossRealization_val_apply, rawJoinToCrossRealization_val_apply]
    by_cases hj : 0 < w.weights v.val
    · rw [ha v.val hj]
    · have hj0 : w.weights v.val = 0 := le_antisymm (not_lt.mp hj) (w.weights_nonneg v.val)
      simp [hj0]
  let inv : TopJoin.iteratedJoin n G → (orderComplex (CrossTarget G n)).Realization :=
    fun z ↦ rawJoinToCrossRealization G n
      (Classical.choose (TopJoin.surjective_simplexQuot n G z))
  have hinv_apply : ∀ w a,
      inv (TopJoin.simplexQuot n G (w, a)) = rawJoinToCrossRealization G n (w, a) :=
    fun w a ↦ hraw_eq _ w _ a
      (Classical.choose_spec (TopJoin.surjective_simplexQuot n G
        (TopJoin.simplexQuot n G (w, a))))
  have hinv_cont : Continuous inv :=
    (TopJoin.isQuotientMap_simplexQuot n G).continuous_iff.mpr
      ((continuous_rawJoinToCrossRealization G n).congr fun ⟨w, a⟩ ↦ (hinv_apply w a).symm)
  exact
    { toHomeomorph :=
        { toFun := crossRealizationToJoinFun G n
          invFun := inv
          left_inv := fun x ↦ by
            change inv (TopJoin.simplexQuot n G _) = x
            rw [hinv_apply]
            apply Subtype.ext
            ext v
            rw [rawJoinToCrossRealization_val_apply]
            have hinj : Set.InjOn CrossTarget.val
                (x.1.support : Set (CrossTarget G n)) :=
              (mem_orderComplex_crossTarget_iff.mp
                (AbstractSimplicialComplex.support_mem _ x)).2
            by_cases hv_mem : v ∈ x.1.support
            · have hsign : crossRealizationTuple x.1.support v.val = v.sign :=
                crossRealizationTuple_eq_of_mem hinj hv_mem
              simp only [hsign, ↓reduceIte]
              rw [crossRealizationWeights_apply_of_subset le_rfl v.val]
              have hsingle : (∑ u : x.1.support, if u.1.val = v.val then x.1 u.1 else 0) =
                  ∑ u : x.1.support, if u = ⟨v, hv_mem⟩ then x.1 u.1 else 0 := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                have hiff : u.1.val = v.val ↔ u = ⟨v, hv_mem⟩ :=
                  ⟨fun h ↦ Subtype.ext (hinj u.2 hv_mem h), fun h ↦ by rw [h]⟩
                simp [hiff]
              simpa using hsingle
            · have hx0 : x.1 v = 0 := Finsupp.notMem_support_iff.mp hv_mem
              rw [hx0]
              split_ifs with hsign
              · rw [crossRealizationWeights_apply_of_subset le_rfl v.val]
                refine Finset.sum_eq_zero fun u _ ↦ ?_
                split_ifs with hval
                · exfalso
                  have htsign := crossRealizationTuple_eq_of_mem hinj u.2
                  rw [hval, ← hsign] at htsign
                  have hueq : u.1 = v := by ext <;> simp [hval, htsign.symm]
                  exact hv_mem (hueq ▸ u.2)
                · rfl
              · rfl
          right_inv := fun z ↦ by
            obtain ⟨⟨w, a⟩, rfl⟩ := TopJoin.surjective_simplexQuot n G z
            rw [hinv_apply]
            change TopJoin.simplexQuot n G _ = _
            have hw_eq : crossRealizationWeights (rawJoinToCrossRealization G n (w, a)) = w := by
              apply StdSimplex.ext
              apply Finsupp.ext
              intro j
              have hsupp : (rawJoinToCrossRealization G n (w, a)).1.support ⊆
                  (crossTupleFace a).1 := by
                intro v hv
                rw [Finsupp.mem_support_iff, rawJoinToCrossRealization_val_apply] at hv
                split_ifs at hv with hsign
                · have hv_eq : v = crossTupleEmb a v.val := by ext <;> simp [hsign]
                  rw [hv_eq]
                  exact Finset.mem_map_of_mem _ (Finset.mem_univ v.val)
                · exact False.elim (hv rfl)
              rw [crossRealizationWeights_apply_of_subset hsupp j]
              let uj : (crossTupleFace a).1 :=
                ⟨crossTupleEmb a j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩
              have hsingle : (∑ u : (crossTupleFace a).1,
                  if u.1.val = j then (rawJoinToCrossRealization G n (w, a)).1 u.1 else 0) =
                  ∑ u : (crossTupleFace a).1, if u = uj then w.weights j else 0 := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                obtain ⟨i, -, hi⟩ := Finset.mem_map.mp u.2
                have hu_eq : u =
                    ⟨crossTupleEmb a i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩ :=
                  Subtype.ext hi.symm
                subst hu_eq
                by_cases hij : i = j
                · subst hij; simp [uj, rawJoinToCrossRealization_val_apply]
                · have hne : (⟨crossTupleEmb a i,
                      Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩ :
                      (crossTupleFace a).1) ≠ uj :=
                    fun h ↦ hij (congrArg (fun z : (crossTupleFace a).1 ↦ z.1.val) h)
                  have hval : (crossTupleEmb a i).val = i := rfl
                  simp only [hval, hij, hne, ↓reduceIte]
              simpa using hsingle
            refine (TopJoin.simplexQuot_eq_iff n _ _ _ _).mpr ⟨hw_eq, fun j hj ↦ ?_⟩
            rw [hw_eq] at hj
            have hpos : (rawJoinToCrossRealization G n (w, a)).1 ⟨a j, j⟩ ≠ 0 := by
              rw [rawJoinToCrossRealization_val_apply]
              simp [hj.ne']
            have hmem : (⟨a j, j⟩ : CrossTarget G n) ∈
                (rawJoinToCrossRealization G n (w, a)).1.support :=
              Finsupp.mem_support_iff.mpr hpos
            have hinj := (mem_orderComplex_crossTarget_iff.mp
              (AbstractSimplicialComplex.support_mem _
                (rawJoinToCrossRealization G n (w, a)))).2
            exact crossRealizationTuple_eq_of_mem hinj hmem
          continuous_toFun := continuous_crossRealizationToJoinFun G n
          continuous_invFun := hinv_cont }
      map_smul' := fun g x ↦ by
        change TopJoin.simplexQuot n G
            (crossRealizationWeights (g • x), crossRealizationTuple (g • x).1.support) =
          g • TopJoin.simplexQuot n G
            (crossRealizationWeights x, crossRealizationTuple x.1.support)
        rw [← TopJoin.simplexQuot_smul]
        have hw : crossRealizationWeights (g • x) = crossRealizationWeights x := by
          apply StdSimplex.ext
          change Finsupp.mapDomain CrossTarget.val (g • x).1 =
            Finsupp.mapDomain CrossTarget.val x.1
          rw [smul_realization_val, ← Finsupp.mapDomain_comp]
          rfl
        refine (TopJoin.simplexQuot_eq_iff n _ _ _ _).mpr ⟨hw, fun j hj ↦ ?_⟩
        rw [hw, crossRealizationWeights_apply_of_subset le_rfl j] at hj
        obtain ⟨u, _, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.ne'
        split_ifs at hu_pos with hval
        · subst hval
          have hgu_mem : g • u.1 ∈ (g • x).1.support := by
            rw [Finsupp.mem_support_iff, smul_realization_val, mapDomain_smul_apply, inv_smul_smul]
            exact hu_pos
          have hinj_gx := (mem_orderComplex_crossTarget_iff.mp
            (AbstractSimplicialComplex.support_mem _ (g • x))).2
          have hinj_x := (mem_orderComplex_crossTarget_iff.mp
            (AbstractSimplicialComplex.support_mem _ x)).2
          have h1 := crossRealizationTuple_eq_of_mem hinj_gx hgu_mem
          have h2 := crossRealizationTuple_eq_of_mem hinj_x u.2
          simpa [h2] using h1
        · exact False.elim (hu_pos rfl) }

@[simp]
theorem topInd_orderComplex_crossTarget_eq_topIndex (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (n : ℕ) :
    topInd G (orderComplex (CrossTarget G n)) =
      EquivariantMap.topIndex G (TopJoin.iteratedJoin n G) :=
  EquivariantMap.topIndex_eq_of_equivariantHomeomorph
    (realizationCrossTargetEquivariantHomeomorph G n)

/-! ### Comparison inequalities and zero-index equivalences -/

/-- For every `G`-poset `P`, `sind G (orderComplex P) ≤ xind G P`. -/
theorem sind_orderComplex_le_xind (G P : Type*) [Preorder P] [SMul G G] [SMul G P] :
    sind G (orderComplex P) ≤ xind G P := by
  rw [xind_def]
  exact le_iInf₂ fun n ⟨ψ⟩ ↦ (sind_le_natCast_iff n).mpr ⟨EquivariantSimplicialMap.ofOrderHom ψ⟩

/-- For every `G`-simplicial complex `K` over a discrete group `G`, `topInd G K ≤ sind G K`. -/
theorem topInd_le_sind (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    topInd G K ≤ sind G K := by
  rw [sind_def]
  refine le_iInf₂ fun n ⟨Φ⟩ ↦ (topInd_le_natCast_iff n).mpr ?_
  exact ⟨(realizationCrossTargetEquivariantHomeomorph G n).toEquivariantMap.comp
    Φ.realizationEquivariantMap⟩

/-- For every `G`-poset `P` over a discrete group `G`, `topInd G (orderComplex P) ≤ xind G P`. -/
theorem topInd_orderComplex_le_xind (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (P : Type*) [Preorder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] :
    topInd G (orderComplex P) ≤ xind G P :=
  (topInd_le_sind G (orderComplex P)).trans (sind_orderComplex_le_xind G P)

/-- Canonical `G`-equivariant monotone map from `Face (orderComplex (CrossTarget G n))` to
`CrossTarget G n` sending each nonempty chain to its unique element of maximum `val`. -/
noncomputable def faceCrossTargetMax (G : Type*) [Group G] (n : ℕ) :
    EquivariantOrderHom G (Face (orderComplex (CrossTarget G n))) (CrossTarget G n) := by
  classical
  let maxVal : Face (orderComplex (CrossTarget G n)) → Fin (n + 1) :=
    fun σ ↦ (σ.1.image CrossTarget.val).max'
      ((mem_orderComplex_crossTarget_iff.mp σ.2).1.image _)
  have hex : ∀ σ : Face (orderComplex (CrossTarget G n)),
      ∃ v ∈ σ.1, v.val = maxVal σ := fun σ ↦
    Finset.mem_image.mp (Finset.max'_mem (σ.1.image CrossTarget.val) _)
  exact
    { toOrderHom :=
        { toFun := fun σ ↦ Classical.choose (hex σ)
          monotone' := fun σ τ hστ ↦ by
            have hσ := Classical.choose_spec (hex σ)
            have hτ := Classical.choose_spec (hex τ)
            have hv_mem : Classical.choose (hex σ) ∈ τ.1 := hστ hσ.1
            have hv_le : (Classical.choose (hex σ)).val ≤ maxVal τ :=
              Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv_mem)
            rw [← hτ.2] at hv_le
            rcases lt_or_eq_of_le hv_le with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl ((mem_orderComplex_crossTarget_iff.mp τ.2).2 hv_mem hτ.1 heq) }
      map_smul' := fun g σ ↦ by
        have hσ := Classical.choose_spec (hex σ)
        have hgσ := Classical.choose_spec (hex (g • σ))
        have himg : (g • σ).1.image CrossTarget.val = σ.1.image CrossTarget.val := by
          ext j
          simp only [coe_smul_face, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hj⟩ ↦ ⟨u, hu, hj⟩,
            fun ⟨u, hu, hj⟩ ↦ ⟨g • u, ⟨u, hu, rfl⟩, hj⟩⟩
        have hmax_eq : maxVal (g • σ) = maxVal σ := by
          dsimp only [maxVal]
          congr 1
        have hgu_mem : g • Classical.choose (hex σ) ∈ (g • σ).1 :=
          Finset.mem_map_of_mem _ hσ.1
        have hgu_val : (g • Classical.choose (hex σ)).val = maxVal (g • σ) := by
          simp [hσ.2, hmax_eq]
        exact (mem_orderComplex_crossTarget_iff.mp (g • σ).2).2 hgσ.1 hgu_mem
          (hgσ.2.trans hgu_val.symm) }

/-- For every `G`-simplicial complex `K`, `xind G (Face K) ≤ sind G K`. -/
theorem xind_face_le_sind (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    xind G (Face K) ≤ sind G K := by
  rw [sind_def]
  exact le_iInf₂ fun n ⟨Φ⟩ ↦ (xind_le_natCast_iff n).mpr
    ⟨(faceCrossTargetMax G n).comp Φ.faceOrderHom⟩

/-- Subdivision comparison `sind G K.barycentricSubdivision ≤ xind G (Face K)`. -/
theorem sind_barycentricSubdivision_le_xind_face (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    sind G K.barycentricSubdivision ≤ xind G (Face K) := by
  have heq : K.barycentricSubdivision = orderComplex (Face K) :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex
      K.toPreAbstractSimplicialComplex
  rw [heq]
  exact sind_orderComplex_le_xind G (Face K)

private lemma vertex_const_of_continuous_discrete {V Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] {K : AbstractSimplicialComplex V} (f : C(K.Realization, Y))
    {σ : Face K} {u v : V} (hu : u ∈ σ.1) (hv : v ∈ σ.1) :
    f (K.vertex u) = f (K.vertex v) := by
  let wu : StdSimplex ℝ σ.1 := StdSimplex.single ⟨u, hu⟩
  let wv : StdSimplex ℝ σ.1 := StdSimplex.single ⟨v, hv⟩
  let segStd : unitInterval → StdSimplex ℝ σ.1 := fun t ↦
    { weights := Finsupp.equivFunOnFinite.symm
        (fun a : σ.1 ↦ (1 - (t : ℝ)) * wu.weights a + (t : ℝ) * wv.weights a)
      nonneg := fun a ↦ by
        simpa using add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (wu.weights_nonneg a))
          (mul_nonneg t.2.1 (wv.weights_nonneg a))
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        have hsu := wu.total
        have hsv := wv.total
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsu hsv
        have hpt : (∑ a : σ.1, (Finsupp.equivFunOnFinite.symm
            (fun b : σ.1 ↦ (1 - (t : ℝ)) * wu.weights b + (t : ℝ) * wv.weights b)) a) =
            ∑ a : σ.1, ((1 - (t : ℝ)) * wu.weights a + (t : ℝ) * wv.weights a) := by
          refine Finset.sum_congr rfl fun a _ ↦ by simp
        rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsu, hsv,
          mul_one, mul_one, sub_add_cancel] }
  have hseg_cont : Continuous segStd := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ σ.1).continuous_iff, continuous_pi_iff]
    intro a
    change Continuous fun t : unitInterval ↦
      (1 - (t : ℝ)) * wu.weights a + (t : ℝ) * wv.weights a
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let γ : unitInterval → K.Realization := fun t ↦
    K.faceInclusion σ ((Finset.standardSimplexHomeomorph σ.1).symm (segStd t))
  have hγ_cont : Continuous (f ∘ γ) :=
    f.continuous.comp ((K.continuous_faceInclusion σ).comp
      ((Finset.standardSimplexHomeomorph σ.1).symm.continuous.comp hseg_cont))
  have h01 : (f ∘ γ) 0 = (f ∘ γ) 1 :=
    isPreconnected_univ.constant hγ_cont.continuousOn trivial trivial
  have hγ0 : γ 0 = K.vertex u := by
    have hwu : segStd 0 = wu := by apply StdSimplex.ext; apply Finsupp.ext; intro a; simp [segStd]
    apply Subtype.ext
    dsimp only [γ]
    rw [hwu, K.faceInclusion_val, Finset.standardSimplexHomeomorph_symm_val, K.vertex_val]
    change Finsupp.mapDomain Subtype.val (Finsupp.single (⟨u, hu⟩ : σ.1) (1 : ℝ)) = _
    simp
  have hγ1 : γ 1 = K.vertex v := by
    have hwv : segStd 1 = wv := by apply StdSimplex.ext; apply Finsupp.ext; intro a; simp [segStd]
    apply Subtype.ext
    dsimp only [γ]
    rw [hwv, K.faceInclusion_val, Finset.standardSimplexHomeomorph_symm_val, K.vertex_val]
    change Finsupp.mapDomain Subtype.val (Finsupp.single (⟨v, hv⟩ : σ.1) (1 : ℝ)) = _
    simp
  simpa [Function.comp_apply, hγ0, hγ1] using h01

/-- Zero-index equivalence `ind K = 0 ↔ sind K = 0` for any `G`-simplicial complex `K` over a
discrete group `G`. -/
theorem topInd_eq_zero_iff_sind_eq_zero (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] : topInd G K = 0 ↔ sind G K = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ nonpos_iff_eq_zero.mp ((topInd_le_sind G K).trans h0.le)⟩
  obtain ⟨f⟩ := (topInd_eq_zero_iff (K := K)).mp h0
  rw [sind_eq_zero_iff]
  refine ⟨{
    toFun := fun v ↦ ⟨f (K.vertex v), 0⟩
    map_face' := fun σ hσ ↦ by
      let _ := Classical.decEq (CrossTarget G 0)
      have hEq : @Finset.image V (CrossTarget G 0) (Classical.decEq _)
          (fun v ↦ (⟨f (K.vertex v), 0⟩ : CrossTarget G 0)) σ =
          σ.image (fun v ↦ (⟨f (K.vertex v), 0⟩ : CrossTarget G 0)) := rfl
      rw [hEq, mem_orderComplex_crossTarget_iff]
      refine ⟨((K.isRelLowerSet_faces hσ).1).image _, fun x hx y hy _ ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact CrossTarget.ext
        (vertex_const_of_continuous_discrete f.toContinuousMap (σ := ⟨σ, hσ⟩) hu hv) rfl
    map_smul' := fun g v ↦ CrossTarget.ext
      (by change f (K.vertex (g • v)) = g • f (K.vertex v)
          rw [← smul_realization_vertex, f.map_smul]) rfl }⟩

/-- Zero-index equivalence `topInd G (orderComplex P) = 0 ↔ xind G P = 0` for any `G`-poset `P` over
a discrete group `G`. -/
theorem topInd_orderComplex_eq_zero_iff_xind_eq_zero (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (P : Type*) [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] :
    topInd G (orderComplex P) = 0 ↔ xind G P = 0 := by
  refine ⟨fun h0 ↦ ?_,
    fun h0 ↦ nonpos_iff_eq_zero.mp ((topInd_orderComplex_le_xind G P).trans h0.le)⟩
  obtain ⟨f⟩ := (topInd_eq_zero_iff (K := orderComplex P)).mp h0
  rw [xind_eq_zero_iff_exists_constSign]
  refine ⟨fun p ↦ f ((orderComplex P).vertex p), fun x y hxy ↦ ?_, fun g x ↦ ?_⟩
  · classical
    have hmem : ({x, y} : Finset P) ∈ orderComplex P :=
      (TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff x y).mpr (Or.inl hxy)
    exact vertex_const_of_continuous_discrete f.toContinuousMap (σ := ⟨{x, y}, hmem⟩)
      (by simp) (by simp)
  · dsimp only
    rw [← smul_realization_vertex, f.map_smul]

/-- Zero-index equivalence `sind G (orderComplex P) = 0 ↔ xind G P = 0`. -/
theorem sind_orderComplex_eq_zero_iff_xind_eq_zero (G P : Type*) [Preorder P] [SMul G G]
    [SMul G P] :
    sind G (orderComplex P) = 0 ↔ xind G P = 0 := by
  refine ⟨fun h0 ↦ ?_,
    fun h0 ↦ nonpos_iff_eq_zero.mp ((sind_orderComplex_le_xind G P).trans h0.le)⟩
  obtain ⟨Φ⟩ := (sind_eq_zero_iff (K := orderComplex P)).mp h0
  rw [xind_eq_zero_iff_exists_constSign]
  refine ⟨fun p ↦ (Φ p).sign, fun x y hxy ↦ ?_, fun g x ↦ by simp⟩
  classical
  have hmem : ({x, y} : Finset P) ∈ orderComplex P :=
    (TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff x y).mpr (Or.inl hxy)
  have himg := Φ.image_mem hmem
  have hinj := (mem_orderComplex_crossTarget_iff.mp himg).2
  have hval_eq : (Φ x).val = (Φ y).val := (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hxy_eq : Φ x = Φ y := hinj (Finset.mem_image_of_mem _ (by simp))
    (Finset.mem_image_of_mem _ (by simp)) hval_eq
  exact congrArg CrossTarget.sign hxy_eq

end Papers.arxiv_2605_12909
