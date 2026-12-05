module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20495.Defs

/-!
# General Central Product of Loops

This module formalizes the general central product `L₁ ∗ L₂` of two loops sharing an isomorphic
central subloop (`jonas18583.tex`, §2, L47; `arXiv:2603.20495v3`), proved entirely under standard
Lean axioms:

1. **Central subloops and direct products**:
   - `mem_center_prod_iff`, `center_prod`:
     `Loop.center (L₁ × L₂) = Loop.center L₁ ×ˢ Loop.center L₂`.
   - `centralSubloopGroup`: any subloop `Z ⊆ Loop.center L` carries a canonical `Group` structure
     via `Loop.IsSubloop.groupOfMulAssoc`.
2. **Central diagonal subloop `centralDiag`**:
   - Given central subloops `Z₁ ⊆ Loop.center L₁`, `Z₂ ⊆ Loop.center L₂` and a group isomorphism
     `θ : Z₁ ≃* Z₂`, `centralDiag` is the set `{(z, (θ z)⁻¹) | z ∈ Z₁} ⊆ L₁ × L₂`.
   - `centralDiag_subset_center`, `centralDiag_isSubloop`, `centralDiag_isNormalSubloop`:
     `centralDiag` is a central normal subloop of `L₁ × L₂`.
3. **Central product `LoopCentralProduct` and factor embeddings**:
   - `LoopCentralProduct` is defined as `Loop.Quotient centralDiag centralDiag_isNormalSubloop`,
     equipped with `Loop.Quotient.instLoop`, quotient homomorphism `mkHom`, and factor embeddings
     `inl : L₁ →* LoopCentralProduct` and `inr : L₂ →* LoopCentralProduct`.
   - `inl_injective`, `inr_injective`, `inl_mul_inr_comm`, `inl_coe_eq_inr_theta`: the factor
     embeddings are injective, commute elementwise, and glue `Z₁` to `Z₂` via `θ`.
4. **Center identification (`jonas18583.tex`, §2, L47)**:
   - `center_loopCentralProduct_eq`: when `Z₁ = Loop.center L₁` and `Z₂ = Loop.center L₂`, the
     center of `L₁ ∗ L₂` is precisely `Set.range (fun z : Z₁ ↦ inl (z : L₁))`, and
     `centerEmbed_injective` shows this central embedding is injective.
-/

public section

namespace Papers.arxiv_2603_20495

namespace LoopCentralProduct

/-! ### 1. Center of direct products and group structure on central subloops -/

/-- An element `(a, b) : L₁ × L₂` lies in `Loop.center (L₁ × L₂)` if and only if
`a ∈ Loop.center L₁` and `b ∈ Loop.center L₂`. -/
theorem mem_center_prod_iff {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] {p : L₁ × L₂} :
    p ∈ Loop.center (L₁ × L₂) ↔ p.1 ∈ Loop.center L₁ ∧ p.2 ∈ Loop.center L₂ := by
  simp only [Loop.mem_center_iff, Loop.mem_nucleus_iff, Loop.mem_leftNucleus_iff,
    Loop.mem_midNucleus_iff, Loop.mem_rightNucleus_iff]
  constructor
  · rintro ⟨⟨hl, hm, hr⟩, hcomm⟩
    refine ⟨⟨⟨fun x y ↦ congrArg Prod.fst (hl (x, 1) (y, 1)),
        fun x y ↦ congrArg Prod.fst (hm (x, 1) (y, 1)),
        fun x y ↦ congrArg Prod.fst (hr (x, 1) (y, 1))⟩,
      fun x ↦ congrArg Prod.fst (hcomm (x, 1))⟩,
      ⟨⟨fun x y ↦ congrArg Prod.snd (hl (1, x) (1, y)),
        fun x y ↦ congrArg Prod.snd (hm (1, x) (1, y)),
        fun x y ↦ congrArg Prod.snd (hr (1, x) (1, y))⟩,
      fun x ↦ congrArg Prod.snd (hcomm (1, x))⟩⟩
  · rintro ⟨⟨⟨hl₁, hm₁, hr₁⟩, hc₁⟩, ⟨⟨hl₂, hm₂, hr₂⟩, hc₂⟩⟩
    refine ⟨⟨fun x y ↦ Prod.ext (hl₁ x.1 y.1) (hl₂ x.2 y.2),
        fun x y ↦ Prod.ext (hm₁ x.1 y.1) (hm₂ x.2 y.2),
        fun x y ↦ Prod.ext (hr₁ x.1 y.1) (hr₂ x.2 y.2)⟩,
      fun x ↦ Prod.ext (hc₁ x.1) (hc₂ x.2)⟩

/-- The center of a direct product of loops is the product of their centers. -/
theorem center_prod (L₁ L₂ : Type*) [Loop L₁] [Loop L₂] :
    Loop.center (L₁ × L₂) = Loop.center L₁ ×ˢ Loop.center L₂ := by
  ext p
  exact mem_center_prod_iff

/-- Multiplication is associative on any subset `Z` of `Loop.center L`. -/
theorem mul_assoc_of_subset_center {L : Type*} [Loop L] {Z : Set L}
    (hZc : Z ⊆ Loop.center L) :
    ∀ x y z : L, x ∈ Z → y ∈ Z → z ∈ Z → (x * y) * z = x * (y * z) :=
  fun _ y z hx _ _ ↦ (Loop.mem_nucleus_iff.mp (hZc hx).1).1 y z

/-- Any subloop `Z ⊆ Loop.center L` carries a canonical `Group` structure induced via
`Loop.IsSubloop.groupOfMulAssoc`. -/
@[expose, instance_reducible]
def centralSubloopGroup {L : Type*} [Loop L] {Z : Set L}
    (hZ : Loop.IsSubloop Z) (hZc : Z ⊆ Loop.center L) : Group Z :=
  hZ.groupOfMulAssoc (mul_assoc_of_subset_center hZc)

section CentralSubloopGroupAPI

variable {L : Type*} [Loop L] {Z : Set L}
  (hZ : Loop.IsSubloop Z) (hZc : Z ⊆ Loop.center L)

@[simp]
theorem coe_one_centralSubloopGroup :
    ((@OfNat.ofNat Z 1 (@One.toOfNat1 _ (centralSubloopGroup hZ hZc).toOne) : Z) : L) = 1 :=
  rfl

@[simp]
theorem coe_mul_centralSubloopGroup (a b : Z) :
    ((@HMul.hMul _ _ _ (@instHMul _ (centralSubloopGroup hZ hZc).toMul) a b : Z) : L) =
      (a : L) * (b : L) :=
  rfl

@[simp]
theorem coe_inv_centralSubloopGroup (a : Z) :
    ((@Inv.inv _ (centralSubloopGroup hZ hZc).toInv a : Z) : L) = Loop.leftInv (a : L) :=
  rfl

theorem centralSubloopGroup_mul_comm (a b : Z) :
    @HMul.hMul _ _ _ (@instHMul _ (centralSubloopGroup hZ hZc).toMul) a b =
      @HMul.hMul _ _ _ (@instHMul _ (centralSubloopGroup hZ hZc).toMul) b a :=
  Subtype.ext ((hZc a.2).2 (b : L))

private lemma mul_leftInv_eq_one_of_mem_center {a : L} (ha : a ∈ Loop.center L) :
    a * Loop.leftInv a = 1 := by
  rw [ha.2, Loop.leftInv_mul]

private lemma ldiv_coe_centralSubloop (a b : Z) :
    Quasigroup.ldiv (a : L) (b : L) =
      ((@HMul.hMul _ _ _ (@instHMul _ (centralSubloopGroup hZ hZc).toMul)
        (@Inv.inv _ (centralSubloopGroup hZ hZc).toInv a) b : Z) : L) := by
  apply Quasigroup.ldiv_eq_iff.mpr
  rw [coe_mul_centralSubloopGroup, coe_inv_centralSubloopGroup]
  have han : (a : L) ∈ Loop.leftNucleus L := (Loop.mem_nucleus_iff.mp (hZc a.2).1).1
  rw [← han, mul_leftInv_eq_one_of_mem_center (hZc a.2), one_mul]

end CentralSubloopGroupAPI

/-! ### 2. The central diagonal `centralDiag` inside `L₁ × L₂` -/

section CentralProduct

variable {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] {Z₁ : Set L₁} {Z₂ : Set L₂}
  (hZ₁ : Loop.IsSubloop Z₁) (hZc₁ : Z₁ ⊆ Loop.center L₁)
  (hZ₂ : Loop.IsSubloop Z₂) (hZc₂ : Z₂ ⊆ Loop.center L₂)

/-- The central diagonal `{(z, (θ z)⁻¹) | z ∈ Z₁} ⊆ L₁ × L₂` identifying `Z₁` with `Z₂` via
`θ : Z₁ ≃* Z₂` (`jonas18583.tex`, §2, L47). -/
def centralDiag
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) : Set (L₁ × L₂) :=
  let _ := centralSubloopGroup hZ₂ hZc₂
  {p : L₁ × L₂ | ∃ z : Z₁, ((z : L₁), (((θ z : Z₂)⁻¹ : Z₂) : L₂)) = p}

theorem centralDiag_def
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ =
      let _ := centralSubloopGroup hZ₂ hZc₂
      {p : L₁ × L₂ | ∃ z : Z₁, ((z : L₁), (((θ z : Z₂)⁻¹ : Z₂) : L₂)) = p} := by
  rfl

@[simp]
theorem mem_centralDiag_iff
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    (p : L₁ × L₂) :
    p ∈ centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ ↔
      let _ := centralSubloopGroup hZ₂ hZc₂
      ∃ z : Z₁, ((z : L₁), (((θ z : Z₂)⁻¹ : Z₂) : L₂)) = p := by
  rfl

private def centralDiagHom
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    let _ := centralSubloopGroup hZ₁ hZc₁
    Z₁ →* L₁ × L₂ :=
  let _ := centralSubloopGroup hZ₁ hZc₁
  let _ := centralSubloopGroup hZ₂ hZc₂
  { toFun := fun z ↦ ((z : L₁), (((θ z : Z₂)⁻¹ : Z₂) : L₂))
    map_one' := by
      simp only [map_one, inv_one]
      rfl
    map_mul' := fun z₁ z₂ ↦ by
      apply Prod.ext
      · rfl
      · change ((((θ (z₁ * z₂))⁻¹ : Z₂) : L₂)) =
          (((θ z₁)⁻¹ : Z₂) : L₂) * (((θ z₂)⁻¹ : Z₂) : L₂)
        rw [map_mul, mul_inv_rev, centralSubloopGroup_mul_comm hZ₂ hZc₂]
        rfl }

private lemma centralDiag_eq_range_hom
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ = Set.range (centralDiagHom hZ₁ hZc₁ hZ₂ hZc₂ θ) := by
  rfl

/-- Every element of `centralDiag` lies in `Loop.center (L₁ × L₂)`. -/
theorem centralDiag_subset_center
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ ⊆ Loop.center (L₁ × L₂) := by
  let _ := centralSubloopGroup hZ₂ hZc₂
  rintro p ⟨z, rfl⟩
  exact mem_center_prod_iff.mpr ⟨hZc₁ z.2, hZc₂ ((θ z)⁻¹).2⟩

/-- `centralDiag` is a subloop of `L₁ × L₂`. -/
theorem centralDiag_isSubloop
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Loop.IsSubloop (centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ) := by
  let _ := centralSubloopGroup hZ₁ hZc₁
  rw [centralDiag_eq_range_hom]
  exact Loop.isSubloop_range (centralDiagHom hZ₁ hZc₁ hZ₂ hZc₂ θ)

/-- `centralDiag` is a normal subloop of `L₁ × L₂` (`jonas18583.tex`, §2, L45, L47). -/
theorem centralDiag_isNormalSubloop
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Loop.IsNormalSubloop (centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ) :=
  Loop.isNormalSubloop_of_subset_center
    (centralDiag_isSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)
    (centralDiag_subset_center hZ₁ hZc₁ hZ₂ hZc₂ θ)

end CentralProduct

end LoopCentralProduct

/-! ### 3. The central product `L₁ ∗ L₂`, quotient homomorphism, and factor embeddings -/

/-- The general central product `L₁ ∗ L₂` of two loops sharing isomorphic central subloops
`Z₁ ≃* Z₂`, defined as `(L₁ × L₂) / centralDiag` (`jonas18583.tex`, §2, L47). -/
@[expose]
def LoopCentralProduct {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] {Z₁ : Set L₁} {Z₂ : Set L₂}
    (hZ₁ : Loop.IsSubloop Z₁) (hZc₁ : Z₁ ⊆ Loop.center L₁)
    (hZ₂ : Loop.IsSubloop Z₂) (hZc₂ : Z₂ ⊆ Loop.center L₂)
    (θ : @MulEquiv Z₁ Z₂ (LoopCentralProduct.centralSubloopGroup hZ₁ hZc₁).toMul
      (LoopCentralProduct.centralSubloopGroup hZ₂ hZc₂).toMul) : Type _ :=
  Loop.Quotient (LoopCentralProduct.centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ)
    (LoopCentralProduct.centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)

namespace LoopCentralProduct

section CentralProductAPI

variable {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] {Z₁ : Set L₁} {Z₂ : Set L₂}
  (hZ₁ : Loop.IsSubloop Z₁) (hZc₁ : Z₁ ⊆ Loop.center L₁)
  (hZ₂ : Loop.IsSubloop Z₂) (hZc₂ : Z₂ ⊆ Loop.center L₂)

instance instLoop
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Loop (LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ) :=
  Loop.Quotient.instLoop (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)

/-- The canonical surjective quotient homomorphism `L₁ × L₂ →* L₁ ∗ L₂`. -/
def mkHom
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    L₁ × L₂ →* LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ :=
  Loop.Quotient.mk' (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)

theorem mkHom_apply
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (p : L₁ × L₂) :
    mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ p =
      Loop.Quotient.mk' (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ) p := by
  rfl

theorem mkHom_surjective
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Function.Surjective (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ) :=
  Loop.Quotient.mk'_surjective (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)

theorem ind
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    {p : LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ → Prop}
    (h : ∀ x : L₁ × L₂, p (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ x))
    (q : LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ) : p q :=
  Loop.Quotient.ind (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ) h q

theorem mkHom_eq_mkHom_iff
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    {x y : L₁ × L₂} :
    mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ x = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ y ↔
      Quasigroup.ldiv x y ∈ centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ :=
  Loop.Quotient.mk'_eq_mk'_iff (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)

@[simp]
theorem mkHom_eq_one_iff
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    {x : L₁ × L₂} :
    mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ x = 1 ↔ x ∈ centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ :=
  Loop.Quotient.mk'_eq_one_iff (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ)

/-- Universal property of `LoopCentralProduct`: a loop homomorphism `f : L₁ × L₂ →* Q` vanishing on
`centralDiag` descends to `LoopCentralProduct →* Q`. -/
def liftProd {Q : Type*} [Loop Q]
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    (f : L₁ × L₂ →* Q)
    (hf : ∀ p ∈ centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ, f p = 1) :
    LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ →* Q :=
  Loop.Quotient.lift (centralDiag_isNormalSubloop hZ₁ hZc₁ hZ₂ hZc₂ θ) f hf

@[simp]
theorem liftProd_mkHom {Q : Type*} [Loop Q]
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    (f : L₁ × L₂ →* Q)
    (hf : ∀ p ∈ centralDiag hZ₁ hZc₁ hZ₂ hZc₂ θ, f p = 1)
    (p : L₁ × L₂) :
    liftProd hZ₁ hZc₁ hZ₂ hZc₂ θ f hf (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ p) = f p := by
  rfl

/-- Canonical embedding `L₁ →* L₁ ∗ L₂` sending `x ↦ [(x, 1)]`. -/
def inl
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    L₁ →* LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ where
  toFun x := mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, 1)
  map_one' := map_one (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ)
  map_mul' x₁ x₂ := by
    rw [← map_mul (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ)]
    change mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x₁ * x₂, 1) =
      mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x₁ * x₂, 1 * 1)
    rw [mul_one]

/-- Canonical embedding `L₂ →* L₁ ∗ L₂` sending `y ↦ [(1, y)]`. -/
def inr
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    L₂ →* LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ where
  toFun y := mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, y)
  map_one' := map_one (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ)
  map_mul' y₁ y₂ := by
    rw [← map_mul (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ)]
    change mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, y₁ * y₂) =
      mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1 * 1, y₁ * y₂)
    rw [mul_one]

theorem inl_apply
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (x : L₁) :
    inl hZ₁ hZc₁ hZ₂ hZc₂ θ x = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, 1) := by
  rfl

theorem inr_apply
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (y : L₂) :
    inr hZ₁ hZc₁ hZ₂ hZc₂ θ y = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, y) := by
  rfl

@[simp]
theorem inl_mul_inr_eq_mkHom
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (x : L₁) (y : L₂) :
    inl hZ₁ hZc₁ hZ₂ hZc₂ θ x * inr hZ₁ hZc₁ hZ₂ hZc₂ θ y =
      mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, y) := by
  rw [inl_apply, inr_apply, ← map_mul]
  change mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x * 1, 1 * y) = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, y)
  rw [mul_one, one_mul]

private lemma fst_eq_of_mkHom_eq
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    {u₁ v₁ : L₁} {b : L₂}
    (h : mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (u₁, b) = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (v₁, b)) :
    u₁ = v₁ := by
  let _ := centralSubloopGroup hZ₁ hZc₁
  let _ := centralSubloopGroup hZ₂ hZc₂
  rw [mkHom_eq_mkHom_iff, mem_centralDiag_iff] at h
  rcases h with ⟨z, hz⟩
  have h2 : (((θ z : Z₂)⁻¹ : Z₂) : L₂) = 1 := by
    have hsnd := congrArg Prod.snd hz
    simpa [Prod.snd_ldiv, Loop.ldiv_self] using hsnd
  have hz1 : z = 1 :=
    θ.injective ((inv_eq_one.mp (Subtype.ext h2)).trans (map_one θ).symm)
  have h1 : Quasigroup.ldiv u₁ v₁ = 1 := by
    have hfst := congrArg Prod.fst hz
    simpa [Prod.fst_ldiv, hz1] using hfst.symm
  exact (mul_one u₁).symm.trans (Quasigroup.ldiv_eq_iff.mp h1)

private lemma snd_eq_of_mkHom_eq
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    {a : L₁} {u₂ v₂ : L₂}
    (h : mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (a, u₂) = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (a, v₂)) :
    u₂ = v₂ := by
  let _ := centralSubloopGroup hZ₁ hZc₁
  let _ := centralSubloopGroup hZ₂ hZc₂
  rw [mkHom_eq_mkHom_iff, mem_centralDiag_iff] at h
  rcases h with ⟨z, hz⟩
  have h1 : (z : L₁) = 1 := by
    have hfst := congrArg Prod.fst hz
    simpa [Prod.fst_ldiv, Loop.ldiv_self] using hfst
  have hz1 : z = 1 := Subtype.ext h1
  have h2 : Quasigroup.ldiv u₂ v₂ = 1 := by
    have hsnd := congrArg Prod.snd hz
    simpa [Prod.snd_ldiv, hz1, map_one, inv_one] using hsnd.symm
  exact (mul_one u₂).symm.trans (Quasigroup.ldiv_eq_iff.mp h2)

/-- The canonical embedding `inl : L₁ →* L₁ ∗ L₂` is injective. -/
theorem inl_injective
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Function.Injective (inl hZ₁ hZc₁ hZ₂ hZc₂ θ) :=
  fun _ _ h ↦ fst_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ h

/-- The canonical embedding `inr : L₂ →* L₁ ∗ L₂` is injective. -/
theorem inr_injective
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Function.Injective (inr hZ₁ hZc₁ hZ₂ hZc₂ θ) :=
  fun _ _ h ↦ snd_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ h

/-- Elements coming from `L₁` and `L₂` commute inside `L₁ ∗ L₂`. -/
theorem inl_mul_inr_comm
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (x : L₁) (y : L₂) :
    inl hZ₁ hZc₁ hZ₂ hZc₂ θ x * inr hZ₁ hZc₁ hZ₂ hZc₂ θ y =
      inr hZ₁ hZc₁ hZ₂ hZc₂ θ y * inl hZ₁ hZc₁ hZ₂ hZc₂ θ x := by
  rw [inl_mul_inr_eq_mkHom, inr_apply, inl_apply, ← map_mul]
  change mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, y) = mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1 * x, y * 1)
  rw [one_mul, mul_one]

/-- The central identification relation `inl (z : L₁) = inr ((θ z : Z₂) : L₂)` for `z : Z₁`
(`jonas18583.tex`, §2, L47). -/
theorem inl_coe_eq_inr_theta
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (z : Z₁) :
    inl hZ₁ hZc₁ hZ₂ hZc₂ θ (z : L₁) = inr hZ₁ hZc₁ hZ₂ hZc₂ θ ((θ z : Z₂) : L₂) := by
  let _ := centralSubloopGroup hZ₁ hZc₁
  let _ := centralSubloopGroup hZ₂ hZc₂
  rw [inl_apply, inr_apply, mkHom_eq_mkHom_iff, mem_centralDiag_iff]
  refine ⟨z⁻¹, Prod.ext ?_ ?_⟩
  · have hld : Quasigroup.ldiv (z : L₁) 1 = ((z⁻¹ : Z₁) : L₁) := by
      simpa using ldiv_coe_centralSubloop hZ₁ hZc₁ z 1
    exact hld.symm
  · have hinv : (θ z⁻¹)⁻¹ = θ z := by
      rw [map_inv, inv_inv]
    simp only [Prod.snd_ldiv, Loop.one_ldiv, hinv]

/-! ### 4. Center of the central product `L₁ ∗ L₂` (§2, L47) -/

private lemma mkHom_mem_center_of_mem_center
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    {a : L₁} {b : L₂} (ha : a ∈ Loop.center L₁) (hb : b ∈ Loop.center L₂) :
    mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (a, b) ∈
      Loop.center (LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ) := by
  have hab : (a, b) ∈ Loop.center (L₁ × L₂) := mem_center_prod_iff.mpr ⟨ha, hb⟩
  rcases Loop.mem_center_iff.mp hab with ⟨hnuc, hcomm⟩
  rcases Loop.mem_nucleus_iff.mp hnuc with ⟨hl, hm, hr⟩
  refine Loop.mem_center_iff.mpr ⟨Loop.mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q₁ q₂
    obtain ⟨x, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q₁
    obtain ⟨y, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q₂
    simp only [← map_mul, hl x y]
  · intro q₁ q₂
    obtain ⟨x, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q₁
    obtain ⟨y, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q₂
    simp only [← map_mul, hm x y]
  · intro q₁ q₂
    obtain ⟨x, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q₁
    obtain ⟨y, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q₂
    simp only [← map_mul, hr x y]
  · intro q
    obtain ⟨x, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q
    simp only [← map_mul, hcomm x]

/-- An element `[(a, b)]` lies in `Loop.center (L₁ ∗ L₂)` if and only if `a ∈ Loop.center L₁`
and `b ∈ Loop.center L₂`. -/
theorem mkHom_mem_center_iff
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (a : L₁) (b : L₂) :
    mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (a, b) ∈
        Loop.center (LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ) ↔
      a ∈ Loop.center L₁ ∧ b ∈ Loop.center L₂ := by
  constructor
  · intro hmem
    rcases Loop.mem_center_iff.mp hmem with ⟨hnuc, hcomm⟩
    rcases Loop.mem_nucleus_iff.mp hnuc with ⟨hl, hm, hr⟩
    refine ⟨Loop.mem_center_iff.mpr ⟨Loop.mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩,
      Loop.mem_center_iff.mpr ⟨Loop.mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro x y
      apply fst_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (b := b)
      have heq := hl (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, 1)) (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (y, 1))
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one] using heq
    · intro x y
      apply fst_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (b := b)
      have heq := hm (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, 1)) (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (y, 1))
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] using heq
    · intro x y
      apply fst_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (b := b)
      have heq := hr (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, 1)) (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (y, 1))
      simpa only [← map_mul, Prod.mk_mul_mk, one_mul] using heq
    · intro x
      apply fst_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (b := b)
      have heq := hcomm (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (x, 1))
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] using heq
    · intro x y
      apply snd_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (a := a)
      have heq := hl (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, x)) (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, y))
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one] using heq
    · intro x y
      apply snd_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (a := a)
      have heq := hm (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, x)) (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, y))
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] using heq
    · intro x y
      apply snd_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (a := a)
      have heq := hr (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, x)) (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, y))
      simpa only [← map_mul, Prod.mk_mul_mk, one_mul] using heq
    · intro x
      apply snd_eq_of_mkHom_eq hZ₁ hZc₁ hZ₂ hZc₂ θ (a := a)
      have heq := hcomm (mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ (1, x))
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] using heq
  · rintro ⟨ha, hb⟩
    exact mkHom_mem_center_of_mem_center hZ₁ hZc₁ hZ₂ hZc₂ θ ha hb

/-- Every element of the embedded central subloop `{(z, 1) | z ∈ Z₁}` lies in
`Loop.center (L₁ ∗ L₂)`. -/
theorem inl_coe_mem_center
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) (z : Z₁) :
    inl hZ₁ hZc₁ hZ₂ hZc₂ θ (z : L₁) ∈
      Loop.center (LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ) := by
  rw [inl_apply]
  exact mkHom_mem_center_of_mem_center hZ₁ hZc₁ hZ₂ hZc₂ θ (hZc₁ z.2) Loop.one_mem_center

/-- When `Z₁ = Loop.center L₁` and `Z₂ = Loop.center L₂`, the center of `L₁ ∗ L₂` is
precisely `{(z, 1) | z ∈ Z₁}` (`jonas18583.tex`, §2, L47). -/
theorem center_loopCentralProduct_eq
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul)
    (h₁ : Z₁ = Loop.center L₁) (h₂ : Z₂ = Loop.center L₂) :
    Loop.center (LoopCentralProduct hZ₁ hZc₁ hZ₂ hZc₂ θ) =
      Set.range (fun z : Z₁ ↦ inl hZ₁ hZc₁ hZ₂ hZc₂ θ (z : L₁)) := by
  let _ := centralSubloopGroup hZ₁ hZc₁
  let _ := centralSubloopGroup hZ₂ hZc₂
  ext q
  constructor
  · intro hq
    obtain ⟨⟨a, b⟩, rfl⟩ := mkHom_surjective hZ₁ hZc₁ hZ₂ hZc₂ θ q
    have hab := (mkHom_mem_center_iff hZ₁ hZc₁ hZ₂ hZc₂ θ a b).mp hq
    have ha : a ∈ Z₁ := h₁.symm ▸ hab.1
    have hb : b ∈ Z₂ := h₂.symm ▸ hab.2
    let z₂ : Z₁ := θ.symm ⟨b, hb⟩
    have hz₂ : ((θ z₂ : Z₂) : L₂) = b := by
      have hth : θ z₂ = ⟨b, hb⟩ := θ.apply_symm_apply ⟨b, hb⟩
      exact congrArg Subtype.val hth
    refine ⟨⟨a * (z₂ : L₁), hZ₁.mul_mem ha z₂.2⟩, ?_⟩
    dsimp only
    rw [map_mul, inl_coe_eq_inr_theta hZ₁ hZc₁ hZ₂ hZc₂ θ z₂, hz₂,
      inl_mul_inr_eq_mkHom hZ₁ hZc₁ hZ₂ hZc₂ θ a b]
  · rintro ⟨z, rfl⟩
    exact inl_coe_mem_center hZ₁ hZc₁ hZ₂ hZc₂ θ z

/-- The central embedding `z ↦ inl (z : L₁)` of `Z₁` into `L₁ ∗ L₂` is injective
(`jonas18583.tex`, §2, L47). -/
theorem centerEmbed_injective
    (θ : @MulEquiv Z₁ Z₂ (centralSubloopGroup hZ₁ hZc₁).toMul
      (centralSubloopGroup hZ₂ hZc₂).toMul) :
    Function.Injective (fun z : Z₁ ↦ inl hZ₁ hZc₁ hZ₂ hZc₂ θ (z : L₁)) :=
  (inl_injective hZ₁ hZc₁ hZ₂ hZc₂ θ).comp Subtype.coe_injective

end CentralProductAPI

/-! ### 5. Non-vacuity witness on non-associative octonion unit loops -/

section NonVacuity

private lemma negOne_mem_center_octonionUnitLoop :
    (⟨true, 0⟩ : Loop.OctonionUnitLoop) ∈ Loop.center Loop.OctonionUnitLoop := by
  have h0l : ∀ i : Fin 8, Loop.OctonionUnitLoop.octSign 0 i = false := by decide
  have h0r : ∀ i : Fin 8, Loop.OctonionUnitLoop.octSign i 0 = false := by decide
  have hi0l : ∀ i : Fin 8, Loop.OctonionUnitLoop.octIdx 0 i = i := by decide
  have hi0r : ∀ i : Fin 8, Loop.OctonionUnitLoop.octIdx i 0 = i := by decide
  refine Loop.mem_center_iff.mpr ⟨Loop.mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨sx, ix⟩ ⟨sy, iy⟩
    apply Loop.OctonionUnitLoop.ext
    · simp only [Loop.OctonionUnitLoop.mul_neg, Loop.OctonionUnitLoop.mul_idx, h0l, hi0l,
        Bool.xor_false]
      cases sx <;> cases sy <;> cases Loop.OctonionUnitLoop.octSign ix iy <;> rfl
    · simp only [Loop.OctonionUnitLoop.mul_idx, hi0l]
  · rintro ⟨sx, ix⟩ ⟨sy, iy⟩
    apply Loop.OctonionUnitLoop.ext
    · simp only [Loop.OctonionUnitLoop.mul_neg, Loop.OctonionUnitLoop.mul_idx, h0l, h0r, hi0l,
        hi0r, Bool.xor_false]
      cases sx <;> cases sy <;> cases Loop.OctonionUnitLoop.octSign ix iy <;> rfl
    · simp only [Loop.OctonionUnitLoop.mul_idx, hi0l, hi0r]
  · rintro ⟨sx, ix⟩ ⟨sy, iy⟩
    apply Loop.OctonionUnitLoop.ext
    · simp only [Loop.OctonionUnitLoop.mul_neg, Loop.OctonionUnitLoop.mul_idx, h0r, hi0r,
        Bool.xor_false]
      cases sx <;> cases sy <;> cases Loop.OctonionUnitLoop.octSign ix iy <;> rfl
    · simp only [Loop.OctonionUnitLoop.mul_idx, hi0r]
  · rintro ⟨sx, ix⟩
    apply Loop.OctonionUnitLoop.ext
    · simp only [Loop.OctonionUnitLoop.mul_neg, h0l, h0r, Bool.xor_false]
      exact Bool.xor_comm true sx
    · simp only [Loop.OctonionUnitLoop.mul_idx, hi0l, hi0r]

/-- Non-vacuity witness: the central product of two copies of the `16`-element non-associative
octonion unit loop along their full center `Z = Loop.center OctonionUnitLoop` is nontrivial,
non-associative, and has center equal to the embedded image of `Z`. -/
theorem nonvacuity_octonionUnitLoop_centralProduct :
    ∃ (L : Type) (_ : Loop L) (Z : Set L) (hZ : Loop.IsSubloop Z)
      (hZc : Z ⊆ Loop.center L)
      (θ : @MulEquiv Z Z (centralSubloopGroup hZ hZc).toMul
        (centralSubloopGroup hZ hZc).toMul),
      Nontrivial Z ∧
      Nontrivial (LoopCentralProduct hZ hZc hZ hZc θ) ∧
      (¬ ∀ a b c : LoopCentralProduct hZ hZc hZ hZc θ, (a * b) * c = a * (b * c)) ∧
      Loop.center (LoopCentralProduct hZ hZc hZ hZc θ) =
        Set.range (fun z : Z ↦ inl hZ hZc hZ hZc θ (z : L)) := by
  let hZ := Loop.isSubloop_center (L := Loop.OctonionUnitLoop)
  let hZc : Loop.center Loop.OctonionUnitLoop ⊆ Loop.center Loop.OctonionUnitLoop :=
    Set.Subset.rfl
  let _ := centralSubloopGroup hZ hZc
  refine ⟨Loop.OctonionUnitLoop, inferInstance, Loop.center Loop.OctonionUnitLoop, hZ, hZc,
    MulEquiv.refl _, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨(1 : Loop.OctonionUnitLoop), Loop.one_mem_center⟩,
      ⟨⟨true, 0⟩, negOne_mem_center_octonionUnitLoop⟩, ?_⟩⟩
    intro h
    have hv := congrArg (fun z : Loop.center Loop.OctonionUnitLoop ↦ z.1.neg) h
    revert hv
    decide
  · refine ⟨⟨1, inl hZ hZc hZ hZc (MulEquiv.refl _) ⟨false, 1⟩, ?_⟩⟩
    intro h
    have h1 : (1 : Loop.OctonionUnitLoop) = ⟨false, 1⟩ :=
      inl_injective hZ hZc hZ hZc (MulEquiv.refl _) (by simpa only [map_one] using h)
    have hidx := congrArg Loop.OctonionUnitLoop.idx h1
    revert hidx
    decide
  · intro hassoc
    apply Loop.OctonionUnitLoop.not_mul_assoc
    intro a b c
    apply inl_injective hZ hZc hZ hZc (MulEquiv.refl _)
    simpa only [map_mul] using hassoc
      (inl hZ hZc hZ hZc (MulEquiv.refl _) a)
      (inl hZ hZc hZ hZc (MulEquiv.refl _) b)
      (inl hZ hZc hZ hZc (MulEquiv.refl _) c)
  · exact center_loopCentralProduct_eq hZ hZc hZ hZc (MulEquiv.refl _) rfl rfl

end NonVacuity

end LoopCentralProduct

end Papers.arxiv_2603_20495
