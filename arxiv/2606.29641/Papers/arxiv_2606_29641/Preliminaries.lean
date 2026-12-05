module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihide Hanaki, Yuto Sakata, Hiroki
   Yoshino, "Classification of skew left braces with additive group isomorphic to the infinite
   dihedral group", arXiv:2606.29641, https://arxiv.org/abs/2606.29641. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.SkewBrace.Holomorph
public import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Preliminaries: Holomorphs, $\gamma$-Maps, and the Infinite Dihedral Group

This module formalizes the foundational preliminaries for classifying skew left braces whose
additive group is isomorphic to the infinite dihedral group $D_\infty$, proved in Lean with
standard axioms:

1. **Holomorphs, $\gamma$-maps, and skew left braces**: for any multiplicative group $G$, we define
   $\gamma$-maps $\gamma : G \to \mathrm{Aut}(G)$ satisfying
   $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$, the right conjugation action
   $\gamma^\varphi(a) = \varphi^{-1} \circ \gamma(\varphi(a)) \circ \varphi$, the quotient
   `GammaMapEquivClass G`, the circle skew left brace `GammaMapBrace γ` with
   $a \circ b = a \cdot \gamma(a)(b)$, and the bijections between
   `SkewLeftBraceIsoClass (Additive G)`, `Holomorph.RegularSubgroupConjClass (Additive G)`, and
   `GammaMapEquivClass G`.
2. **Coordinate calculus on $D_\infty$ and $\mathrm{Aut}(D_\infty)$**: on the canonical carrier
   `DihedralGroup 0`, we establish the $(a, s) = x^a y^s$ coordinates `(a : ℤ, s : ZMod 2)` with
   $(a, s)(b, t) = (a + (-1)^s b, s + t)$ and the parametrization
   $\mathrm{Aut}(D_\infty) = \{[b, t] \mid b \in \mathbb{Z},\, t \in \mathbb{Z}_2\}$ acting by
   $[b, t](a, s) = ((-1)^t a + b s, s)$, together with composition, inversion, and conjugation laws.

## Main declarations

* `Papers.arxiv_2606_29641.IsGammaMap`, `Papers.arxiv_2606_29641.GammaMap`,
  `Papers.arxiv_2606_29641.GammaMap.conjAct`, `Papers.arxiv_2606_29641.GammaMap.Equiv`,
  `Papers.arxiv_2606_29641.GammaMapEquivClass`, `Papers.arxiv_2606_29641.GammaMapBrace`.
* `Papers.arxiv_2606_29641.gammaMapEquivRegularSubgroup`,
  `Papers.arxiv_2606_29641.isoClassEquivRegularSubgroupConjClass'`,
  `Papers.arxiv_2606_29641.regularSubgroupConjClassEquivGammaMapClass`,
  `Papers.arxiv_2606_29641.isoClassEquivGammaMapClass`,
  `Papers.arxiv_2606_29641.nonempty_skewLeftBraceEquiv_gammaMapBrace_iff`,
  `Papers.arxiv_2606_29641.exists_gammaMap_skewLeftBraceEquiv`.
* `Papers.arxiv_2606_29641.DInf`, `Papers.arxiv_2606_29641.zmod2Sign`,
  `Papers.arxiv_2606_29641.zmod2ToInt`, `Papers.arxiv_2606_29641.dInfMk`,
  `Papers.arxiv_2606_29641.dInfCoordEquiv`, `Papers.arxiv_2606_29641.dInfAut`,
  `Papers.arxiv_2606_29641.dInfAutEquiv`, `Papers.arxiv_2606_29641.gammaP`,
  `Papers.arxiv_2606_29641.gammaQ`.

## Source correspondence

* `hsyB20260814.tex`, Section 2.1 (lines 90–129): `IsGammaMap`,
  `GammaMap`, `GammaMap.conjAct`, `GammaMapEquivClass`, `GammaMapBrace`, and Proposition 2.1
  (: `isoClassEquivRegularSubgroupConjClass'`,
  `regularSubgroupConjClassEquivGammaMapClass`, `isoClassEquivGammaMapClass`).
* `hsyB20260814.tex`, Section 2.2 (lines 130–157) and Section 4
  setup (lines 241–244): `DInf`, `dInfMk`, `dInfCoordEquiv`, Proposition 2.2 (:
  `dInfAut`, `dInfAutEquiv`, `dInfAut_mul`, `dInfAut_inv`, `dInfAut_conj`), `gammaP`, `gammaQ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_29641

open PaperLib (SkewLeftBraceEquiv)

/-! ### 1. $\gamma$-Maps and the Action of $\mathrm{Aut}(G)$ -/

section IsGammaMapSection

variable {G : Type*} [Group G]

/-- A map $\gamma : G \to \mathrm{Aut}(G)$ is a **$\gamma$-map** on $G$ if
$\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ holds for all $a, b \in G$. -/
def IsGammaMap (γ : G → MulAut G) : Prop := ∀ a b : G, γ (a * γ a b) = γ a * γ b

/-- Definitional equality for `IsGammaMap`. -/
theorem isGammaMap_def (γ : G → MulAut G) :
    IsGammaMap γ = ∀ a b : G, γ (a * γ a b) = γ a * γ b := rfl

@[simp, grind =] theorem isGammaMap_iff (γ : G → MulAut G) :
    IsGammaMap γ ↔ ∀ a b : G, γ (a * γ a b) = γ a * γ b := Iff.rfl

/-- Every $\gamma$-map sends $1 \in G$ to $\mathrm{id}_G \in \mathrm{Aut}(G)$. -/
theorem IsGammaMap.map_one {γ : G → MulAut G} (hγ : IsGammaMap γ) : γ 1 = 1 := by
  have h := hγ 1 1; rw [_root_.map_one, mul_one] at h
  calc γ 1 = (γ 1)⁻¹ * (γ 1 * γ 1) := (inv_mul_cancel_left (γ 1) (γ 1)).symm
    _ = (γ 1)⁻¹ * γ 1 := by rw [← h]
    _ = 1 := inv_mul_cancel (γ 1)

/-- Inversion identity for a $\gamma$-map: $\gamma(\gamma(a)^{-1}(a^{-1})) = \gamma(a)^{-1}$. -/
theorem IsGammaMap.map_inv_apply_inv {γ : G → MulAut G} (hγ : IsGammaMap γ) (a : G) :
    γ ((γ a)⁻¹ a⁻¹) = (γ a)⁻¹ := by
  have h := hγ a ((γ a)⁻¹ a⁻¹)
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, mul_inv_cancel, hγ.map_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end IsGammaMapSection

/-- Bundled $\gamma$-map $\gamma : G \to \mathrm{Aut}(G)$ satisfying
$\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ for all $a, b \in G$. -/
structure GammaMap (G : Type*) [Group G] where
  /-- The underlying function $G \to \mathrm{Aut}(G)$. -/
  toFun : G → MulAut G
  /-- The $\gamma$-map functional equation $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \gamma(b)$. -/
  map_mul_apply' : ∀ a b : G, toFun (a * toFun a b) = toFun a * toFun b

namespace GammaMap
section GammaMapAPI
variable {G : Type*} [Group G]

instance instFunLike : FunLike (GammaMap G) G (MulAut G) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (γ : GammaMap G) : γ.toFun = γ := rfl
@[simp] theorem mk_apply (f : G → MulAut G) (hf : ∀ a b : G, f (a * f a b) = f a * f b) (a : G) :
    (⟨f, hf⟩ : GammaMap G) a = f a := rfl

/-- Pointwise extensionality for bundled $\gamma$-maps. -/
@[ext] theorem ext {γ₁ γ₂ : GammaMap G} (h : ∀ a : G, γ₁ a = γ₂ a) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

/-- Every bundled `GammaMap G` satisfies `IsGammaMap`. -/
theorem isGammaMap (γ : GammaMap G) : IsGammaMap γ := γ.map_mul_apply'

/-- Defining functional equation $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \gamma(b)$. -/
theorem map_mul_apply (γ : GammaMap G) (a b : G) : γ (a * γ a b) = γ a * γ b :=
  γ.map_mul_apply' a b

/-- Every bundled $\gamma$-map maps $1 \in G$ to $1 \in \mathrm{Aut}(G)$. -/
@[simp, grind =] theorem map_one (γ : GammaMap G) : γ 1 = 1 := γ.isGammaMap.map_one

/-- Inversion identity $\gamma(\gamma(a)^{-1}(a^{-1})) = \gamma(a)^{-1}$. -/
theorem map_inv_apply_inv (γ : GammaMap G) (a : G) : γ ((γ a)⁻¹ a⁻¹) = (γ a)⁻¹ :=
  γ.isGammaMap.map_inv_apply_inv a

/-- Bundle a map $\gamma : G \to \mathrm{Aut}(G)$ satisfying `IsGammaMap γ` into `GammaMap G`. -/
def ofIsGammaMap (γ : G → MulAut G) (h : IsGammaMap γ) : GammaMap G := ⟨γ, by exact h⟩
/-- Definitional equality for `GammaMap.ofIsGammaMap`. -/
theorem ofIsGammaMap_def (γ : G → MulAut G) (h : IsGammaMap γ) : ofIsGammaMap γ h = ⟨γ, h⟩ := rfl
@[simp, grind =] theorem ofIsGammaMap_apply (γ : G → MulAut G) (h : IsGammaMap γ) (a : G) :
    ofIsGammaMap γ h a = γ a := rfl

variable (G) in
/-- The trivial $\gamma$-map sending every $a \in G$ to $\mathrm{id}_G \in \mathrm{Aut}(G)$. -/
def trivial : GammaMap G := ⟨fun _ ↦ 1, by simp⟩
/-- Definitional equality for `GammaMap.trivial`. -/
theorem trivial_def : trivial G = ⟨fun _ ↦ 1, fun _ _ ↦ (mul_one 1).symm⟩ := rfl
@[simp, grind =] theorem trivial_apply (a : G) : trivial G a = 1 := rfl
instance instInhabited : Inhabited (GammaMap G) := ⟨trivial G⟩

/-- Right conjugation action $\gamma^\varphi(a) = \varphi^{-1} \circ \gamma(\varphi(a)) \circ
\varphi$ of $\varphi \in \mathrm{Aut}(G)$ on $\gamma \in \mathrm{GammaMap}(G)$. -/
def conjAct (φ : MulAut G) (γ : GammaMap G) : GammaMap G where
  toFun a := φ⁻¹ * γ (φ a) * φ
  map_mul_apply' a b := by
    have harg : φ (a * (φ⁻¹ * γ (φ a) * φ) b) = φ a * γ (φ a) (φ b) := by
      rw [_root_.map_mul, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply,
        MulEquiv.apply_symm_apply]
    rw [harg, γ.map_mul_apply]; simp [mul_assoc]

/-- Definitional equality for `GammaMap.conjAct` applied to $a \in G$. -/
theorem conjAct_def (φ : MulAut G) (γ : GammaMap G) (a : G) :
    γ.conjAct φ a = φ⁻¹ * γ (φ a) * φ := rfl
@[simp, grind =] theorem conjAct_apply (φ : MulAut G) (γ : GammaMap G) (a : G) :
    γ.conjAct φ a = φ⁻¹ * γ (φ a) * φ := rfl
/-- Pointwise evaluation $(\gamma^\varphi(a))(b) = \varphi^{-1}(\gamma(\varphi(a))(\varphi(b)))$. -/
theorem conjAct_apply_apply (φ : MulAut G) (γ : GammaMap G) (a b : G) :
    (γ.conjAct φ a) b = φ⁻¹ (γ (φ a) (φ b)) := rfl
@[simp, grind =] theorem conjAct_one (γ : GammaMap G) : γ.conjAct 1 = γ := by ext a; simp
/-- Right-action composition law $(\gamma^\varphi)^\psi = \gamma^{\varphi \psi}$. -/
theorem conjAct_mul (φ ψ : MulAut G) (γ : GammaMap G) :
    (γ.conjAct φ).conjAct ψ = γ.conjAct (φ * ψ) := by ext a; simp [mul_assoc]
@[simp] theorem conjAct_inv_cancel (φ : MulAut G) (γ : GammaMap G) :
    (γ.conjAct φ).conjAct φ⁻¹ = γ := by rw [conjAct_mul, mul_inv_cancel, conjAct_one]
@[simp] theorem conjAct_cancel_inv (φ : MulAut G) (γ : GammaMap G) :
    (γ.conjAct φ⁻¹).conjAct φ = γ := by rw [conjAct_mul, inv_mul_cancel, conjAct_one]

/-- Equivalence relation $\gamma_1 \sim \gamma_2$ on `GammaMap G` induced by $\mathrm{Aut}(G)$. -/
def Equiv (γ₁ γ₂ : GammaMap G) : Prop := ∃ φ : MulAut G, γ₁.conjAct φ = γ₂
/-- Definitional equality for `GammaMap.Equiv`. -/
theorem equiv_def (γ₁ γ₂ : GammaMap G) : Equiv γ₁ γ₂ = ∃ φ : MulAut G, γ₁.conjAct φ = γ₂ := rfl
theorem equiv_iff (γ₁ γ₂ : GammaMap G) : Equiv γ₁ γ₂ ↔ ∃ φ : MulAut G, γ₁.conjAct φ = γ₂ := Iff.rfl
theorem equiv_refl (γ : GammaMap G) : Equiv γ γ := ⟨1, conjAct_one γ⟩
theorem equiv_symm {γ₁ γ₂ : GammaMap G} : Equiv γ₁ γ₂ → Equiv γ₂ γ₁ :=
  fun ⟨φ, h⟩ ↦ ⟨φ⁻¹, h ▸ conjAct_inv_cancel φ γ₁⟩
theorem equiv_trans {γ₁ γ₂ γ₃ : GammaMap G} : Equiv γ₁ γ₂ → Equiv γ₂ γ₃ → Equiv γ₁ γ₃ :=
  fun ⟨φ, h₁⟩ ⟨ψ, h₂⟩ ↦ ⟨φ * ψ, h₂ ▸ h₁ ▸ (conjAct_mul φ ψ γ₁).symm⟩

variable (G) in
/-- Setoid on `GammaMap G` defined by `GammaMap.Equiv`. -/
instance instSetoid : Setoid (GammaMap G) := ⟨Equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

end GammaMapAPI
end GammaMap

/-- Quotient type of $\sim$-equivalence classes of $\gamma$-maps on $G$. -/
def GammaMapEquivClass (G : Type*) [Group G] : Type _ := Quotient (GammaMap.instSetoid G)

namespace GammaMapEquivClass
section EquivClassAPI
variable {G : Type*} [Group G]
/-- Project a bundled $\gamma$-map $\gamma$ to its equivalence class in `GammaMapEquivClass G`. -/
def mk (γ : GammaMap G) : GammaMapEquivClass G := Quotient.mk (GammaMap.instSetoid G) γ
/-- Definitional equality for `GammaMapEquivClass.mk`. -/
theorem mk_def (γ : GammaMap G) : mk γ = Quotient.mk (GammaMap.instSetoid G) γ := rfl
theorem mk_surjective : Function.Surjective (mk (G := G)) := Quotient.mk_surjective
@[simp, grind =] theorem mk_eq_iff {γ₁ γ₂ : GammaMap G} : mk γ₁ = mk γ₂ ↔ GammaMap.Equiv γ₁ γ₂ :=
  Quotient.eq
end EquivClassAPI
end GammaMapEquivClass

/-! ### 2. Skew Left Brace Associated to a $\gamma$-Map and Holomorph Bijections -/

/-- Carrier wrapper equipping $G$ with the skew left brace structure associated to
$\gamma : \mathrm{GammaMap}(G)$, with group addition and circle multiplication
$a \circ b = a \cdot \gamma(a)(b)$. -/
structure GammaMapBrace {G : Type*} [Group G] (γ : GammaMap G) where
  /-- Wrap an element of $G$ into `GammaMapBrace γ`. -/
  ofMul ::
  /-- Extract the underlying element of $G$. -/
  toMul : G

section GammaMapBraceSection
variable {G : Type*} [Group G]

namespace GammaMapBrace
variable {γ : GammaMap G}

/-- Extensionality for `GammaMapBrace γ`. -/
@[ext] theorem ext {x y : GammaMapBrace γ} (h : x.toMul = y.toMul) : x = y := by
  cases x; cases y; cases h; rfl
@[simp, grind =] theorem ofMul_toMul (x : GammaMapBrace γ) : ofMul x.toMul = x := rfl

/-- Additive group structure on `GammaMapBrace γ` inherited from the group operation of $G$. -/
instance instAddGroup (γ : GammaMap G) : AddGroup (GammaMapBrace γ) where
  zero := ⟨1⟩; add x y := ⟨x.toMul * y.toMul⟩; neg x := ⟨x.toMul⁻¹⟩
  sub x y := ⟨x.toMul * y.toMul⁻¹⟩; nsmul n x := ⟨x.toMul ^ n⟩; zsmul n x := ⟨x.toMul ^ n⟩
  add_assoc x y z := by exact ext (mul_assoc x.toMul y.toMul z.toMul)
  zero_add x := by exact ext (one_mul x.toMul)
  add_zero x := by exact ext (mul_one x.toMul)
  neg_add_cancel x := by exact ext (inv_mul_cancel x.toMul)
  sub_eq_add_neg _ _ := by rfl
  nsmul_zero x := by exact ext (pow_zero x.toMul)
  nsmul_succ n x := by exact ext (pow_succ x.toMul n)
  zsmul_zero' x := by exact ext (zpow_zero x.toMul)
  zsmul_succ' n x := by exact ext (DivInvMonoid.zpow_succ' n x.toMul)
  zsmul_neg' n x := by exact ext (DivInvMonoid.zpow_neg' n x.toMul)

@[simp, grind =] theorem toMul_zero : (0 : GammaMapBrace γ).toMul = 1 := rfl
@[simp, grind =] theorem toMul_add (x y : GammaMapBrace γ) : (x + y).toMul = x.toMul * y.toMul :=
  rfl
@[simp, grind =] theorem toMul_neg (x : GammaMapBrace γ) : (-x).toMul = x.toMul⁻¹ := rfl
@[simp, grind =] theorem toMul_sub (x y : GammaMapBrace γ) : (x - y).toMul = x.toMul * y.toMul⁻¹ :=
  rfl
theorem ofMul_add_ofMul (a b : G) : (ofMul a : GammaMapBrace γ) + ofMul b = ofMul (a * b) := rfl

/-- Multiplicative group structure on `GammaMapBrace γ` with $a \circ b = a \cdot \gamma(a)(b)$. -/
instance instGroup (γ : GammaMap G) : Group (GammaMapBrace γ) where
  one := ⟨1⟩; mul x y := ⟨x.toMul * γ x.toMul y.toMul⟩; inv x := ⟨(γ x.toMul)⁻¹ x.toMul⁻¹⟩
  mul_assoc x y z := by
    apply ext
    change (x.toMul * γ x.toMul y.toMul) * γ (x.toMul * γ x.toMul y.toMul) z.toMul =
      x.toMul * γ x.toMul (y.toMul * γ y.toMul z.toMul)
    rw [γ.map_mul_apply, MulAut.mul_apply, _root_.map_mul, mul_assoc]
  one_mul x := by
    apply ext; change 1 * γ 1 x.toMul = x.toMul; rw [γ.map_one, MulAut.one_apply, one_mul]
  mul_one x := by apply ext; change x.toMul * γ x.toMul 1 = x.toMul; rw [_root_.map_one, mul_one]
  inv_mul_cancel x := by
    apply ext; change (γ x.toMul)⁻¹ x.toMul⁻¹ * γ ((γ x.toMul)⁻¹ x.toMul⁻¹) x.toMul = 1
    rw [γ.map_inv_apply_inv, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]

@[simp, grind =] theorem toMul_one : (1 : GammaMapBrace γ).toMul = 1 := rfl
@[simp, grind =] theorem toMul_mul (x y : GammaMapBrace γ) :
    (x * y).toMul = x.toMul * γ x.toMul y.toMul := rfl
@[simp, grind =] theorem toMul_inv (x : GammaMapBrace γ) : x⁻¹.toMul = (γ x.toMul)⁻¹ x.toMul⁻¹ :=
  rfl
theorem ofMul_mul_ofMul (a b : G) : (ofMul a : GammaMapBrace γ) * ofMul b = ofMul (a * γ a b) := rfl

/-- `GammaMapBrace γ` is a skew left brace. -/
instance instSkewLeftBrace (γ : GammaMap G) : SkewLeftBrace (GammaMapBrace γ) where
  mul_add x y z := ext <| by
    simp only [toMul_mul, toMul_add, toMul_sub, _root_.map_mul, mul_assoc, inv_mul_cancel_left]

/-- Canonical additive isomorphism `(GammaMapBrace γ, +) ≃+ Additive G`. -/
def addEquiv (γ : GammaMap G) : GammaMapBrace γ ≃+ Additive G :=
  ⟨⟨fun x ↦ Additive.ofMul x.toMul, fun g ↦ ofMul (Additive.toMul g), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
@[simp, grind =] theorem addEquiv_apply (γ : GammaMap G) (x : GammaMapBrace γ) :
    addEquiv γ x = Additive.ofMul x.toMul := rfl
@[simp, grind =] theorem addEquiv_symm_apply (γ : GammaMap G) (g : Additive G) :
    (addEquiv γ).symm g = ofMul (Additive.toMul g) := rfl
end GammaMapBrace

/-- Isomorphism class in `SkewLeftBraceIsoClass (Additive G)` of `GammaMapBrace γ`. -/
def GammaMap.toIsoClass (γ : GammaMap G) : SkewLeftBraceIsoClass (Additive G) :=
  SkewLeftBraceIsoClass.ofAddEquiv (GammaMapBrace.addEquiv γ)
/-- Definitional equality for `GammaMap.toIsoClass`. -/
theorem GammaMap.toIsoClass_def (γ : GammaMap G) :
    γ.toIsoClass = SkewLeftBraceIsoClass.ofAddEquiv (GammaMapBrace.addEquiv γ) := rfl

/-- Two $\gamma$-maps define isomorphic skew left braces if and only if they are equivalent under
the conjugation action of $\mathrm{Aut}(G)$. -/
theorem nonempty_skewLeftBraceEquiv_gammaMapBrace_iff {γ₁ γ₂ : GammaMap G} :
    Nonempty (SkewLeftBraceEquiv (GammaMapBrace γ₁) (GammaMapBrace γ₂)) ↔
      GammaMap.Equiv γ₁ γ₂ := by
  constructor
  · rintro ⟨e⟩
    let ψ : MulAut G :=
      { toFun := fun a ↦ (e (GammaMapBrace.ofMul a)).toMul
        invFun := fun b ↦ (e.symm (GammaMapBrace.ofMul b)).toMul
        left_inv := fun a ↦ congrArg GammaMapBrace.toMul (e.symm_apply_apply ⟨a⟩)
        right_inv := fun b ↦ congrArg GammaMapBrace.toMul (e.apply_symm_apply ⟨b⟩)
        map_mul' := fun a b ↦ congrArg GammaMapBrace.toMul (e.map_add ⟨a⟩ ⟨b⟩) }
    have hmul : ∀ a b : G, ψ (γ₁ a b) = γ₂ (ψ a) (ψ b) := fun a b ↦ by
      have hm := congrArg GammaMapBrace.toMul (e.map_mul ⟨a⟩ ⟨b⟩)
      change ψ (a * γ₁ a b) = ψ a * γ₂ (ψ a) (ψ b) at hm
      exact mul_left_cancel ((_root_.map_mul ψ a (γ₁ a b)).symm.trans hm)
    refine ⟨ψ⁻¹, ?_⟩
    ext a b; rw [GammaMap.conjAct_apply_apply, inv_inv, hmul (ψ⁻¹ a) (ψ⁻¹ b)]
    simp only [MulAut.inv_apply, MulEquiv.apply_symm_apply]
  · rintro ⟨φ, rfl⟩
    refine ⟨{
      toFun := fun x ↦ GammaMapBrace.ofMul (φ⁻¹ x.toMul)
      invFun := fun y ↦ GammaMapBrace.ofMul (φ y.toMul)
      left_inv := fun x ↦ GammaMapBrace.ext <| by
        change φ (φ⁻¹ x.toMul) = x.toMul; rw [MulAut.inv_apply, φ.apply_symm_apply]
      right_inv := fun y ↦ GammaMapBrace.ext <| by
        change φ⁻¹ (φ y.toMul) = y.toMul; rw [MulAut.inv_apply, φ.symm_apply_apply]
      map_add' := fun x y ↦ GammaMapBrace.ext (_root_.map_mul φ⁻¹ x.toMul y.toMul)
      map_mul' := fun x y ↦ GammaMapBrace.ext <| by
        change φ⁻¹ (x.toMul * γ₁ x.toMul y.toMul) =
          φ⁻¹ x.toMul * (γ₁.conjAct φ (φ⁻¹ x.toMul)) (φ⁻¹ y.toMul)
        rw [_root_.map_mul, GammaMap.conjAct_apply_apply]
        simp only [MulAut.inv_apply, MulEquiv.apply_symm_apply] }⟩

/-- Every skew left brace $A$ equipped with an additive isomorphism
$e : A \simeq_+ \mathrm{Additive}(G)$ is isomorphic as a skew left brace to `GammaMapBrace γ` for
some $\gamma : \mathrm{GammaMap}(G)$. -/
theorem exists_gammaMap_skewLeftBraceEquiv {A : Type*} [SkewLeftBrace A]
    (e : A ≃+ Additive G) :
    ∃ γ : GammaMap G, Nonempty (SkewLeftBraceEquiv A (GammaMapBrace γ)) := by
  let f : G → AddAut (Additive G) := fun a ↦
    e.symm.trans ((SkewLeftBrace.lambdaAddAut (e.symm (Additive.ofMul a))).trans e)
  let α : G → MulAut G := fun a ↦
    { toFun := fun b ↦ Additive.toMul (f a (Additive.ofMul b))
      invFun := fun b ↦ Additive.toMul ((f a).symm (Additive.ofMul b))
      left_inv := fun b ↦ by dsimp only; rw [ofMul_toMul, AddEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun b ↦ by dsimp only; rw [ofMul_toMul, AddEquiv.apply_symm_apply, toMul_ofMul]
      map_mul' := fun b c ↦ by rw [ofMul_mul, map_add, toMul_add] }
  have hα_apply : ∀ a b : G, α a b = Additive.toMul
      (e (SkewLeftBrace.lambdaFun (e.symm (Additive.ofMul a)) (e.symm (Additive.ofMul b)))) :=
    fun _ _ ↦ rfl
  have hmul_toMul : ∀ u v : A, Additive.toMul (e (u * v)) =
      Additive.toMul (e u) * α (Additive.toMul (e u)) (Additive.toMul (e v)) := fun u v ↦ by
    rw [SkewLeftBrace.mul_eq_add_lambdaFun, map_add e, toMul_add, hα_apply,
      ofMul_toMul, ofMul_toMul, e.symm_apply_apply, e.symm_apply_apply]
  have hα : IsGammaMap α := fun a b ↦ by
    ext c
    let u : A := e.symm (Additive.ofMul a)
    let v : A := e.symm (Additive.ofMul b)
    have huv : e.symm (Additive.ofMul (a * α a b)) = u * v := by
      apply e.injective; rw [e.apply_symm_apply]; apply Additive.toMul.injective
      rw [toMul_ofMul, hmul_toMul u v]
      change a * α a b = Additive.toMul (e (e.symm (Additive.ofMul a))) *
        α (Additive.toMul (e (e.symm (Additive.ofMul a))))
          (Additive.toMul (e (e.symm (Additive.ofMul b))))
      rw [e.apply_symm_apply, e.apply_symm_apply, toMul_ofMul, toMul_ofMul]
    change α (a * α a b) c = α a (α b c)
    rw [hα_apply, huv, SkewLeftBrace.lambdaFun_mul, hα_apply, hα_apply, ofMul_toMul,
      e.symm_apply_apply]
  exact ⟨GammaMap.ofIsGammaMap α hα, ⟨{
    toFun := fun u ↦ GammaMapBrace.ofMul (Additive.toMul (e u))
    invFun := fun x ↦ e.symm (Additive.ofMul x.toMul)
    left_inv := fun u ↦ by dsimp only; rw [ofMul_toMul, e.symm_apply_apply]
    right_inv := fun x ↦ GammaMapBrace.ext (by dsimp only; rw [e.apply_symm_apply, toMul_ofMul])
    map_add' := fun u v ↦ GammaMapBrace.ext (by rw [map_add e]; rfl)
    map_mul' := fun u v ↦ GammaMapBrace.ext (hmul_toMul u v) }⟩⟩

variable (G) in
/-- Canonical multiplicative isomorphism $G \simeq_* \mathrm{Multiplicative}(\mathrm{Additive}(G))$.
-/
def mulEquivMultAdd : G ≃* Multiplicative (Additive G) :=
  ⟨⟨fun g ↦ Multiplicative.ofAdd (Additive.ofMul g),
    fun x ↦ Additive.toMul (Multiplicative.toAdd x), fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Regular subgroup $\{(a, \gamma(a)) \mid a \in G\} \le \mathrm{Hol}(G)$ associated to a
$\gamma$-map $\gamma : \mathrm{GammaMap}(G)$. -/
def GammaMap.toRegularSubgroup (γ : GammaMap G) : Holomorph.RegularSubgroup (Additive G) :=
  ⟨{ carrier :=
       { z | z.right = MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm z.left)) }
     one_mem' := by
       change (1 : Holomorph (Multiplicative (Additive G))).right =
         MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm 1))
       rw [_root_.map_one, γ.map_one]; ext x; rfl
     mul_mem' := by
       intro z w hz hw
       change z.right = _ at hz; change w.right = _ at hw
       change z.right * w.right =
         MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm (z.left * z.right w.left)))
       have hleft : (mulEquivMultAdd G).symm (z.left * z.right w.left) =
           (mulEquivMultAdd G).symm z.left *
             γ ((mulEquivMultAdd G).symm z.left) ((mulEquivMultAdd G).symm w.left) := by
         rw [_root_.map_mul, hz]; rfl
       rw [hleft, hz, hw, γ.map_mul_apply, _root_.map_mul]
     inv_mem' := by
       intro z hz
       change z.right = _ at hz
       change z.right⁻¹ =
         MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm (z.right⁻¹ z.left⁻¹)))
       have hleft : (mulEquivMultAdd G).symm (z.right⁻¹ z.left⁻¹) =
           (γ ((mulEquivMultAdd G).symm z.left))⁻¹ ((mulEquivMultAdd G).symm z.left)⁻¹ := by
         rw [hz, ← _root_.map_inv]; rfl
       rw [hleft, hz, γ.map_inv_apply_inv, _root_.map_inv] },
   by
     rw [Holomorph.isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
     refine ⟨eq_bot_iff.mpr fun z hz ↦ ?_, fun x ↦ ⟨⟨SemidirectProduct.mk x
       (MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm x))), rfl⟩, rfl⟩⟩
     rw [Subgroup.mem_inf, Holomorph.mem_autSubgroup_iff] at hz
     rcases hz with ⟨hzr, hzl⟩
     change z.right =
       MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm z.left)) at hzr
     rw [hzl, _root_.map_one, γ.map_one] at hzr
     exact SemidirectProduct.ext hzl (hzr.trans (by ext; rfl))⟩

theorem GammaMap.mem_toRegularSubgroup_iff (γ : GammaMap G)
    (z : Holomorph (Multiplicative (Additive G))) :
    z ∈ γ.toRegularSubgroup.1 ↔
      z.right = MulAut.congr (mulEquivMultAdd G) (γ ((mulEquivMultAdd G).symm z.left)) := Iff.rfl

/-- Construct a bundled `GammaMap G` from a regular subgroup $H \le \mathrm{Hol}(G)$ via its
unique graph parametrization $H = \{(a, \lambda_a) \mid a \in G\}$. -/
noncomputable def GammaMap.ofRegularSubgroup
    (H : Holomorph.RegularSubgroup (Additive G)) : GammaMap G where
  toFun a := MulAut.congr (mulEquivMultAdd G).symm (H.2.lambda (mulEquivMultAdd G a))
  map_mul_apply' a b := by
    have harg : mulEquivMultAdd G
        (a * MulAut.congr (mulEquivMultAdd G).symm (H.2.lambda (mulEquivMultAdd G a)) b) =
        mulEquivMultAdd G a * H.2.lambda (mulEquivMultAdd G a) (mulEquivMultAdd G b) := rfl
    rw [harg, H.2.lambda_mul_apply, _root_.map_mul]

@[simp, grind =] theorem GammaMap.ofRegularSubgroup_apply
    (H : Holomorph.RegularSubgroup (Additive G)) (a : G) :
    GammaMap.ofRegularSubgroup H a =
      MulAut.congr (mulEquivMultAdd G).symm (H.2.lambda (mulEquivMultAdd G a)) := rfl

@[simp] theorem GammaMap.ofRegularSubgroup_toRegularSubgroup (γ : GammaMap G) :
    ofRegularSubgroup γ.toRegularSubgroup = γ := by
  ext a b
  have hmem : (SemidirectProduct.mk (mulEquivMultAdd G a)
      (MulAut.congr (mulEquivMultAdd G) (γ a)) :
      Holomorph (Multiplicative (Additive G))) ∈ γ.toRegularSubgroup.1 := by
    rw [mem_toRegularSubgroup_iff]; rfl
  have hlam : γ.toRegularSubgroup.2.lambda (mulEquivMultAdd G a) =
      MulAut.congr (mulEquivMultAdd G) (γ a) :=
    γ.toRegularSubgroup.2.lambda_eq_right_of_mem hmem
  rw [ofRegularSubgroup_apply, hlam]; rfl

@[simp] theorem GammaMap.toRegularSubgroup_ofRegularSubgroup
    (H : Holomorph.RegularSubgroup (Additive G)) :
    (ofRegularSubgroup H).toRegularSubgroup = H := by
  apply Subtype.ext; ext z
  rw [mem_toRegularSubgroup_iff, H.2.mem_iff_eq_mk_lambda, ofRegularSubgroup_apply]
  exact ⟨fun hz ↦ SemidirectProduct.ext rfl
      (MulEquiv.ext fun x ↦ congrArg (fun f : MulAut _ ↦ f x) hz),
    fun hz ↦ by rw [congrArg SemidirectProduct.right hz]; ext x; rfl⟩

variable (G) in
/-- Canonical bijection between $\gamma$-maps on $G$ and regular subgroups of $\mathrm{Hol}(G)$. -/
noncomputable def gammaMapEquivRegularSubgroup :
    GammaMap G ≃ Holomorph.RegularSubgroup (Additive G) :=
  ⟨GammaMap.toRegularSubgroup, GammaMap.ofRegularSubgroup,
    GammaMap.ofRegularSubgroup_toRegularSubgroup, GammaMap.toRegularSubgroup_ofRegularSubgroup⟩
@[simp, grind =] theorem gammaMapEquivRegularSubgroup_apply (γ : GammaMap G) :
    gammaMapEquivRegularSubgroup G γ = γ.toRegularSubgroup := rfl
@[simp, grind =] theorem gammaMapEquivRegularSubgroup_symm_apply
    (H : Holomorph.RegularSubgroup (Additive G)) :
    (gammaMapEquivRegularSubgroup G).symm H = GammaMap.ofRegularSubgroup H := rfl

private theorem ofRegularSubgroup_conj_inr (γ : GammaMap G) (φ : MulAut G) :
    GammaMap.ofRegularSubgroup
      ⟨γ.toRegularSubgroup.1.map (MulAut.conj
          (SemidirectProduct.inr (MulAut.congr (mulEquivMultAdd G) φ⁻¹))).toMonoidHom,
       γ.toRegularSubgroup.2.conj_inr (MulAut.congr (mulEquivMultAdd G) φ⁻¹)⟩ = γ.conjAct φ := by
  let β : MulAut (Multiplicative (Additive G)) := MulAut.congr (mulEquivMultAdd G) φ⁻¹
  ext a b
  have hlam := γ.toRegularSubgroup.2.conj_inr_lambda β (mulEquivMultAdd G a)
  have hmem : (SemidirectProduct.mk (β⁻¹ (mulEquivMultAdd G a))
      (MulAut.congr (mulEquivMultAdd G) (γ (φ a))) :
      Holomorph (Multiplicative (Additive G))) ∈ γ.toRegularSubgroup.1 := by
    rw [GammaMap.mem_toRegularSubgroup_iff]; dsimp only
    have harg : (mulEquivMultAdd G).symm (β⁻¹ (mulEquivMultAdd G a)) = φ a := by simp [β]
    rw [harg]
  have hlam1 : γ.toRegularSubgroup.2.lambda (β⁻¹ (mulEquivMultAdd G a)) =
      MulAut.congr (mulEquivMultAdd G) (γ (φ a)) :=
    γ.toRegularSubgroup.2.lambda_eq_right_of_mem hmem
  rw [GammaMap.ofRegularSubgroup_apply]
  change MulAut.congr (mulEquivMultAdd G).symm
    ((γ.toRegularSubgroup.2.conj_inr β).lambda (mulEquivMultAdd G a)) b = (γ.conjAct φ a) b
  rw [hlam, hlam1]; simp [β, GammaMap.conjAct_apply]

/-- Two $\gamma$-maps are $\mathrm{Aut}(G)$-equivalent iff their regular subgroups are conjugate. -/
theorem GammaMap.equiv_iff_holomorph_conj {γ₁ γ₂ : GammaMap G} :
    GammaMap.Equiv γ₁ γ₂ ↔ ∃ z : Holomorph (Multiplicative (Additive G)),
      γ₁.toRegularSubgroup.1.map (MulAut.conj z).toMonoidHom = γ₂.toRegularSubgroup.1 := by
  rw [γ₁.toRegularSubgroup.2.exists_holomorph_conj_iff_exists_aut_conj]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩; refine ⟨MulAut.congr (mulEquivMultAdd G) φ⁻¹, ?_⟩
    have hsub := congrArg (fun γ ↦ γ.toRegularSubgroup.1) (ofRegularSubgroup_conj_inr γ₁ φ)
    rwa [GammaMap.toRegularSubgroup_ofRegularSubgroup] at hsub
  · rintro ⟨β, hβ⟩
    let φ : MulAut G := (MulAut.congr (mulEquivMultAdd G).symm β)⁻¹
    have hβ' : MulAut.congr (mulEquivMultAdd G) φ⁻¹ = β := by ext x; simp [φ]
    refine ⟨φ, ?_⟩
    rw [← ofRegularSubgroup_conj_inr γ₁ φ, ← GammaMap.ofRegularSubgroup_toRegularSubgroup γ₂]
    exact congrArg GammaMap.ofRegularSubgroup (Subtype.ext (by rw [hβ']; exact hβ))

variable (G) in
/-- Bijection from skew left brace isomorphism classes to regular subgroup conjugacy classes. -/
noncomputable def isoClassEquivRegularSubgroupConjClass' :
    SkewLeftBraceIsoClass (Additive G) ≃ Holomorph.RegularSubgroupConjClass (Additive G) :=
  (SkewLeftBrace.isoClassEquivRegularSubgroupConjClass (Additive G)).symm

variable (G) in
/-- Bijection from regular subgroup conjugacy classes to $\gamma$-map equivalence classes. -/
noncomputable def regularSubgroupConjClassEquivGammaMapClass :
    Holomorph.RegularSubgroupConjClass (Additive G) ≃ GammaMapEquivClass G where
  toFun := Quotient.lift (fun H ↦ GammaMapEquivClass.mk (GammaMap.ofRegularSubgroup H))
    (fun H₁ H₂ hconj ↦ by
      rw [GammaMapEquivClass.mk_eq_iff, GammaMap.equiv_iff_holomorph_conj,
        GammaMap.toRegularSubgroup_ofRegularSubgroup, GammaMap.toRegularSubgroup_ofRegularSubgroup]
      exact hconj)
  invFun := Quotient.lift
    (fun γ ↦ Quotient.mk (Holomorph.regularSubgroupConjSetoid (Additive G)) γ.toRegularSubgroup)
    (fun _ _ h ↦ Quotient.sound (GammaMap.equiv_iff_holomorph_conj.mp h))
  left_inv c := by
    induction c using Quotient.inductionOn with | h H =>
    change Quotient.mk (Holomorph.regularSubgroupConjSetoid (Additive G))
      (GammaMap.ofRegularSubgroup H).toRegularSubgroup = _
    rw [GammaMap.toRegularSubgroup_ofRegularSubgroup]
  right_inv c := by
    induction c using Quotient.inductionOn with | h γ =>
    change GammaMapEquivClass.mk (GammaMap.ofRegularSubgroup γ.toRegularSubgroup) = _
    rw [GammaMap.ofRegularSubgroup_toRegularSubgroup]; rfl

@[simp] theorem GammaMap.toIsoClass_eq_iff {γ₁ γ₂ : GammaMap G} :
    γ₁.toIsoClass = γ₂.toIsoClass ↔ GammaMap.Equiv γ₁ γ₂ := by
  rw [GammaMap.toIsoClass_def, GammaMap.toIsoClass_def, SkewLeftBraceIsoClass.ofAddEquiv_eq_iff,
    nonempty_skewLeftBraceEquiv_gammaMapBrace_iff]

theorem GammaMap.toIsoClass_surjective : Function.Surjective (GammaMap.toIsoClass (G := G)) := by
  intro c; induction c using Quotient.inductionOn with | h B =>
  obtain ⟨γ, ⟨e⟩⟩ := exists_gammaMap_skewLeftBraceEquiv B.addEquiv
  have hB : Quotient.mk (SkewLeftBraceOn.isoSetoid (Additive G)) B =
      SkewLeftBraceIsoClass.ofAddEquiv B.addEquiv :=
    Quotient.sound ⟨SkewLeftBraceOn.equivOfAddEquiv B.addEquiv⟩
  exact ⟨γ, by
    rw [hB, GammaMap.toIsoClass_def, SkewLeftBraceIsoClass.ofAddEquiv_eq_iff]; exact ⟨e.symm⟩⟩

variable (G) in
/-- Canonical bijection between isomorphism classes of skew left braces with additive group $G$
and $\sim$-equivalence classes of $\gamma$-maps on $G$. -/
noncomputable def isoClassEquivGammaMapClass :
    SkewLeftBraceIsoClass (Additive G) ≃ GammaMapEquivClass G :=
  (Equiv.ofBijective
    (Quotient.lift GammaMap.toIsoClass (fun _ _ h ↦ GammaMap.toIsoClass_eq_iff.mpr h))
    ⟨fun c₁ c₂ h ↦ by
       induction c₁ using Quotient.inductionOn with | h γ₁ =>
       induction c₂ using Quotient.inductionOn with | h γ₂ =>
       exact GammaMapEquivClass.mk_eq_iff.mpr (GammaMap.toIsoClass_eq_iff.mp h),
     fun c ↦ by
       obtain ⟨γ, rfl⟩ := GammaMap.toIsoClass_surjective c
       exact ⟨GammaMapEquivClass.mk γ, rfl⟩⟩).symm

/-- Compatibility of `isoClassEquivGammaMapClass` with `GammaMap.toIsoClass`. -/
@[simp, grind =] theorem isoClassEquivGammaMapClass_symm_mk (γ : GammaMap G) :
    (isoClassEquivGammaMapClass G).symm (GammaMapEquivClass.mk γ) = γ.toIsoClass := rfl
@[simp, grind =] theorem isoClassEquivGammaMapClass_toIsoClass (γ : GammaMap G) :
    isoClassEquivGammaMapClass G γ.toIsoClass = GammaMapEquivClass.mk γ := by
  rw [← isoClassEquivGammaMapClass_symm_mk]; exact (isoClassEquivGammaMapClass G).apply_symm_apply _
end GammaMapBraceSection

/-! ### 3. The Infinite Dihedral Group $D_\infty$ in $(a, s)$ Coordinates -/

section InfiniteDihedral

/-- Canonical carrier for the infinite dihedral group $D_\infty$, realized as `DihedralGroup 0`. -/
abbrev DInf : Type := DihedralGroup 0

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 := by revert s; decide

/-- Sign map $s \mapsto (-1)^s \in \mathbb{Z}$ on $s \in \mathbb{Z}_2 = \mathtt{ZMod\ 2}$. -/
def zmod2Sign (s : ZMod 2) : ℤ := (-1 : ℤ) ^ s.val

/-- Definitional equality for `zmod2Sign`. -/
theorem zmod2Sign_def (s : ZMod 2) : zmod2Sign s = (-1 : ℤ) ^ s.val := rfl
@[simp, grind =] theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl
@[simp, grind =] theorem zmod2Sign_one : zmod2Sign 1 = -1 := rfl
theorem zmod2Sign_eq_ite (s : ZMod 2) : zmod2Sign s = if s = 0 then 1 else -1 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> decide
theorem zmod2Sign_add (s t : ZMod 2) : zmod2Sign (s + t) = zmod2Sign s * zmod2Sign t := by
  revert s t; decide
theorem zmod2Sign_sub (s t : ZMod 2) : zmod2Sign (s - t) = zmod2Sign s * zmod2Sign t := by
  revert s t; decide
/-- Negation invariance `(-1)^(-s) = (-1)^s` on `ZMod 2`. -/
@[grind =] theorem zmod2Sign_neg (s : ZMod 2) : zmod2Sign (-s) = zmod2Sign s := by revert s; decide
@[simp, grind =] theorem zmod2Sign_mul_self (s : ZMod 2) : zmod2Sign s * zmod2Sign s = 1 := by
  revert s; decide
@[simp, grind =] theorem zmod2Sign_sq (s : ZMod 2) : zmod2Sign s ^ 2 = 1 := by revert s; decide
theorem zmod2Sign_add_one (s : ZMod 2) : zmod2Sign (s + 1) = -zmod2Sign s := by revert s; decide
theorem neg_one_pow_val_add_one (s : ZMod 2) : (-1 : ℤ) ^ (s.val + 1) = -zmod2Sign s := by
  revert s; decide

/-- On an integer cast $(a : \mathtt{ZMod\ 2})$, `zmod2Sign` is $1$ when $a$ is even and $-1$ when
$a$ is odd. -/
theorem zmod2Sign_intCast (a : ℤ) : zmod2Sign (a : ZMod 2) = if Even a then 1 else -1 := by
  have h0 : (a : ZMod 2) = 0 ↔ Even a := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; rfl
  by_cases ha : Even a
  · rw [ite_eq_left ha, zmod2Sign_eq_ite, ite_eq_left (h0.mpr ha)]
  · rw [ite_eq_right ha, zmod2Sign_eq_ite, ite_eq_right (mt h0.mp ha)]

/-- Sign invariance on negated integer casts into `ZMod 2`. -/
theorem zmod2Sign_intCast_neg (a : ℤ) :
    zmod2Sign ((-a : ℤ) : ZMod 2) = zmod2Sign (a : ZMod 2) := by rw [Int.cast_neg, zmod2Sign_neg]
/-- Even integer casts $(2k : \mathtt{ZMod\ 2})$ have `zmod2Sign` equal to $1$. -/
theorem zmod2Sign_intCast_two_mul (k : ℤ) : zmod2Sign ((2 * k : ℤ) : ZMod 2) = 1 := by
  rw [zmod2Sign_intCast, ite_eq_left ⟨k, two_mul k⟩]
/-- Odd integer casts $(2k + 1 : \mathtt{ZMod\ 2})$ have `zmod2Sign` equal to $-1$. -/
theorem zmod2Sign_intCast_two_mul_add_one (k : ℤ) :
    zmod2Sign ((2 * k + 1 : ℤ) : ZMod 2) = -1 := by
  rw [zmod2Sign_intCast, ite_eq_right]; rw [even_iff_two_dvd]; omega

/-- Canonical embedding $\mathbb{Z}_2 = \{0, 1\} \hookrightarrow \mathbb{Z}$ sending $0 \mapsto 0$
and $1 \mapsto 1$. -/
def zmod2ToInt (s : ZMod 2) : ℤ := (s.val : ℤ)

/-- Definitional equality for `zmod2ToInt`. -/
theorem zmod2ToInt_def (s : ZMod 2) : zmod2ToInt s = (s.val : ℤ) := rfl
@[simp, grind =] theorem zmod2ToInt_zero : zmod2ToInt 0 = 0 := rfl
@[simp, grind =] theorem zmod2ToInt_one : zmod2ToInt 1 = 1 := rfl
theorem zmod2ToInt_eq_ite (s : ZMod 2) : zmod2ToInt s = if s = 0 then 0 else 1 := by
  revert s; decide
/-- Negation invariance of `zmod2ToInt` on `ZMod 2`. -/
@[grind =] theorem zmod2ToInt_neg (s : ZMod 2) : zmod2ToInt (-s) = zmod2ToInt s := by
  revert s; decide
@[simp, grind =] theorem intCast_zmod2ToInt (s : ZMod 2) : (zmod2ToInt s : ZMod 2) = s := by
  rw [zmod2ToInt_def, Int.cast_natCast, ZMod.natCast_zmod_val]
theorem zmod2ToInt_mul (s t : ZMod 2) : zmod2ToInt (s * t) = zmod2ToInt s * zmod2ToInt t := by
  revert s t; decide
@[simp, grind =] theorem zmod2ToInt_mul_self (s : ZMod 2) :
    zmod2ToInt s * zmod2ToInt s = zmod2ToInt s := by revert s; decide
theorem zmod2ToInt_add (s t : ZMod 2) :
    zmod2ToInt (s + t) = zmod2ToInt s + zmod2ToInt t - 2 * zmod2ToInt s * zmod2ToInt t := by
  revert s t; decide

/-- Algebraic identity $(-1)^s = 1 - 2s$ relating `zmod2Sign` and `zmod2ToInt`. -/
theorem zmod2Sign_eq_one_sub_two_mul_zmod2ToInt (s : ZMod 2) :
    zmod2Sign s = 1 - 2 * zmod2ToInt s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> decide

/-- Element $(a, s) = x^a y^s \in D_\infty$ (`DihedralGroup 0`) for $a \in \mathbb{Z}$ and
$s \in \mathbb{Z}_2$, where $x = \mathtt{r\ 1}$ and $y = \mathtt{sr\ 0}$. -/
def dInfMk (a : ℤ) (s : ZMod 2) : DihedralGroup 0 := if s = 0 then .r a else .sr (-a)
/-- Definitional equality for `dInfMk`. -/
theorem dInfMk_def (a : ℤ) (s : ZMod 2) : dInfMk a s = if s = 0 then .r a else .sr (-a) := rfl
theorem dInfMk_zero_right (a : ℤ) : dInfMk a 0 = .r a := rfl
theorem dInfMk_one_right (a : ℤ) : dInfMk a 1 = .sr (-a) := rfl

/-- First coordinate $a \in \mathbb{Z}$ of an element $(a, s) = x^a y^s \in D_\infty$. -/
def dInfFst : DihedralGroup 0 → ℤ | .r a => ZMod.cast a | .sr a => -ZMod.cast a
/-- Second coordinate $s \in \mathbb{Z}_2$ of an element $(a, s) = x^a y^s \in D_\infty$. -/
def dInfSnd : DihedralGroup 0 → ZMod 2 | .r _ => 0 | .sr _ => 1

@[simp, grind =] theorem dInfFst_r (a : ZMod 0) : dInfFst (.r a) = ZMod.cast a := rfl
@[simp, grind =] theorem dInfFst_sr (a : ZMod 0) : dInfFst (.sr a) = -ZMod.cast a := rfl
@[simp, grind =] theorem dInfSnd_r (a : ZMod 0) : dInfSnd (.r a) = 0 := rfl
@[simp, grind =] theorem dInfSnd_sr (a : ZMod 0) : dInfSnd (.sr a) = 1 := rfl
@[simp, grind =] theorem dInfFst_dInfMk (a : ℤ) (s : ZMod 2) : dInfFst (dInfMk a s) = a :=
  (zmod2_eq_zero_or_one s).elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ neg_neg a)
@[simp, grind =] theorem dInfSnd_dInfMk (a : ℤ) (s : ZMod 2) : dInfSnd (dInfMk a s) = s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> rfl
@[simp, grind =] theorem dInfMk_dInfFst_dInfSnd : ∀ g : DihedralGroup 0,
    dInfMk (dInfFst g) (dInfSnd g) = g
  | .r _ => rfl
  | .sr a => congrArg (DihedralGroup.sr (n := 0)) (neg_neg a)

/-- Coordinate bijection $\mathbb{Z} \times \mathbb{Z}_2 \simeq D_\infty$. -/
def dInfCoordEquiv : ℤ × ZMod 2 ≃ DihedralGroup 0 :=
  ⟨fun p ↦ dInfMk p.1 p.2, fun g ↦ (dInfFst g, dInfSnd g),
    fun p ↦ Prod.ext (dInfFst_dInfMk p.1 p.2) (dInfSnd_dInfMk p.1 p.2), dInfMk_dInfFst_dInfSnd⟩
@[simp, grind =] theorem dInfCoordEquiv_apply (p : ℤ × ZMod 2) :
    dInfCoordEquiv p = dInfMk p.1 p.2 := rfl
@[simp, grind =] theorem dInfCoordEquiv_symm_apply (g : DihedralGroup 0) :
    dInfCoordEquiv.symm g = (dInfFst g, dInfSnd g) := rfl
@[simp, grind =] theorem dInfMk_inj {a b : ℤ} {s t : ZMod 2} :
    dInfMk a s = dInfMk b t ↔ a = b ∧ s = t :=
  ⟨fun h ↦ ⟨by simpa using congrArg dInfFst h, by simpa using congrArg dInfSnd h⟩,
   fun ⟨ha, hs⟩ ↦ ha ▸ hs ▸ rfl⟩
@[simp, grind =] theorem dInfMk_zero_zero : dInfMk 0 0 = 1 := rfl
@[simp, grind =] theorem dInfFst_one : dInfFst 1 = 0 := rfl
@[simp, grind =] theorem dInfSnd_one : dInfSnd 1 = 0 := rfl
@[simp, grind =] theorem dInfMk_eq_one_iff {a : ℤ} {s : ZMod 2} :
    dInfMk a s = 1 ↔ a = 0 ∧ s = 0 := by rw [← dInfMk_zero_zero, dInfMk_inj]

/-- Multiplication in $(a, s)$ coordinates: $(a, s)(b, t) = (a + (-1)^s b, s + t)$. -/
@[simp, grind =] theorem dInfMk_mul (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * dInfMk b t = dInfMk (a + zmod2Sign s * b) (s + t) := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact congrArg (DihedralGroup.r (n := 0)) (by change a + b = a + 1 * b; ring)
  · exact congrArg (DihedralGroup.sr (n := 0)) (by change -b - a = -(a + 1 * b); ring)
  · exact congrArg (DihedralGroup.sr (n := 0)) (by change -a + b = -(a + -1 * b); ring)
  · rw [show ((1 : ZMod 2) + 1) = 0 by decide]
    exact congrArg (DihedralGroup.r (n := 0)) (by change -b - -a = a + -1 * b; ring)

/-- Group inverse in $(a, s)$ coordinates on $D_\infty$: $(a, s)^{-1} = (-(-1)^s a, s)$. -/
@[simp, grind =] theorem dInfMk_inv (a : ℤ) (s : ZMod 2) :
    (dInfMk a s)⁻¹ = dInfMk (-zmod2Sign s * a) s := by
  apply mul_left_cancel (a := dInfMk a s)
  rw [mul_inv_cancel, dInfMk_mul, ← dInfMk_zero_zero, dInfMk_inj]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> refine ⟨by simp, by decide⟩

/-- Universal quantification over $D_\infty$ in $(a, s)$ coordinates. -/
theorem forall_dInf_iff {P : DihedralGroup 0 → Prop} :
    (∀ g : DihedralGroup 0, P g) ↔ ∀ (a : ℤ) (s : ZMod 2), P (dInfMk a s) :=
  ⟨fun h a s ↦ h (dInfMk a s), fun h g ↦ dInfMk_dInfFst_dInfSnd g ▸ h (dInfFst g) (dInfSnd g)⟩
/-- Defining relation $y^2 = 1$ for $y = (0, 1) \in D_\infty$. -/
theorem dInfMk_zero_one_sq : dInfMk 0 1 ^ 2 = 1 := by rw [sq, dInfMk_mul]; decide
/-- Defining relation $y x = x^{-1} y$ for $x = (1, 0)$ and $y = (0, 1)$ in $D_\infty$. -/
theorem dInfMk_zero_one_mul_one_zero : dInfMk 0 1 * dInfMk 1 0 = (dInfMk 1 0)⁻¹ * dInfMk 0 1 := by
  simp
/-- Integer powers of $x = (1, 0)$ satisfy $x^a = (a, 0)$. -/
theorem dInfMk_one_zero_zpow (a : ℤ) : dInfMk 1 0 ^ a = dInfMk a 0 :=
  DihedralGroup.r_one_zpow (n := 0) a
/-- Generator factorization $x^a y^s = (a, s)$ in $D_\infty$. -/
theorem dInfMk_one_zero_zpow_mul_zero_one_pow (a : ℤ) (s : ZMod 2) :
    dInfMk 1 0 ^ a * dInfMk 0 1 ^ s.val = dInfMk a s := by
  rw [dInfMk_one_zero_zpow]; rcases zmod2_eq_zero_or_one s with rfl | rfl
  · change dInfMk a 0 * dInfMk 0 1 ^ 0 = dInfMk a 0; rw [pow_zero, mul_one]
  · change dInfMk a 0 * dInfMk 0 1 ^ 1 = dInfMk a 1
    rw [pow_one, dInfMk_mul, zmod2Sign_zero, mul_zero, add_zero, zero_add]

/-! ### 4. Automorphism Group $\mathrm{Aut}(D_\infty)$ and Coordinate Projections -/

/-- Automorphism $[b, t] \in \mathrm{Aut}(D_\infty)$ (`MulAut (DihedralGroup 0)`) acting in
$(a, s)$ coordinates by $[b, t](a, s) = ((-1)^t a + b s, s)$ for $b \in \mathbb{Z}$ and
$t \in \mathbb{Z}_2$. -/
def dInfAut (b : ℤ) (t : ZMod 2) : MulAut (DihedralGroup 0) where
  toFun g := dInfMk (zmod2Sign t * dInfFst g + b * zmod2ToInt (dInfSnd g)) (dInfSnd g)
  invFun g :=
    dInfMk (zmod2Sign t * dInfFst g + (-zmod2Sign t * b) * zmod2ToInt (dInfSnd g)) (dInfSnd g)
  left_inv g := by
    dsimp only; simp only [dInfFst_dInfMk, dInfSnd_dInfMk]
    have h : zmod2Sign t * (zmod2Sign t * dInfFst g + b * zmod2ToInt (dInfSnd g)) +
        -zmod2Sign t * b * zmod2ToInt (dInfSnd g) = dInfFst g := by
      calc _ = (zmod2Sign t * zmod2Sign t) * dInfFst g := by ring
        _ = dInfFst g := by rw [zmod2Sign_mul_self, one_mul]
    rw [h, dInfMk_dInfFst_dInfSnd]
  right_inv g := by
    dsimp only; simp only [dInfFst_dInfMk, dInfSnd_dInfMk]
    have h : zmod2Sign t * (zmod2Sign t * dInfFst g + -zmod2Sign t * b * zmod2ToInt (dInfSnd g)) +
        b * zmod2ToInt (dInfSnd g) = dInfFst g := by
      calc _ = (zmod2Sign t * zmod2Sign t) * dInfFst g +
          (1 - zmod2Sign t * zmod2Sign t) * b * zmod2ToInt (dInfSnd g) := by ring
        _ = dInfFst g := by rw [zmod2Sign_mul_self]; ring
    rw [h, dInfMk_dInfFst_dInfSnd]
  map_mul' x y := by
    rw [← dInfMk_dInfFst_dInfSnd x, ← dInfMk_dInfFst_dInfSnd y]
    generalize dInfFst x = a, dInfSnd x = u, dInfFst y = c, dInfSnd y = v
    simp only [dInfMk_mul, dInfFst_dInfMk, dInfSnd_dInfMk]
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
      refine congrArg (fun z ↦ dInfMk z _) (by simp [h11]; ring)

@[simp, grind =] theorem dInfAut_apply_dInfMk (b : ℤ) (t : ZMod 2) (a : ℤ) (s : ZMod 2) :
    dInfAut b t (dInfMk a s) = dInfMk (zmod2Sign t * a + b * zmod2ToInt s) s := by
  change dInfMk (zmod2Sign t * dInfFst (dInfMk a s) + b * zmod2ToInt (dInfSnd (dInfMk a s)))
      (dInfSnd (dInfMk a s)) = _
  rw [dInfFst_dInfMk, dInfSnd_dInfMk]

/-- First parameter $b \in \mathbb{Z}$ of $\varphi = [b, t] \in \mathrm{Aut}(D_\infty)$. -/
def autP (φ : MulAut (DihedralGroup 0)) : ℤ := dInfFst (φ (dInfMk 0 1))
/-- Definitional equality for `autP`. -/
theorem autP_def (φ : MulAut (DihedralGroup 0)) : autP φ = dInfFst (φ (dInfMk 0 1)) := rfl
/-- Second parameter $t \in \mathbb{Z}_2$ of $\varphi = [b, t] \in \mathrm{Aut}(D_\infty)$. -/
def autQ (φ : MulAut (DihedralGroup 0)) : ZMod 2 := if dInfFst (φ (dInfMk 1 0)) = 1 then 0 else 1
/-- Definitional equality for `autQ`. -/
theorem autQ_def (φ : MulAut (DihedralGroup 0)) :
    autQ φ = if dInfFst (φ (dInfMk 1 0)) = 1 then 0 else 1 := rfl
@[simp, grind =] theorem autP_dInfAut (b : ℤ) (t : ZMod 2) : autP (dInfAut b t) = b := by
  rw [autP_def, dInfAut_apply_dInfMk, dInfFst_dInfMk]; simp
@[simp, grind =] theorem autQ_dInfAut (b : ℤ) (t : ZMod 2) : autQ (dInfAut b t) = t := by
  rw [autQ_def, dInfAut_apply_dInfMk, dInfFst_dInfMk]
  rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp

/-- Every automorphism of $D_\infty$ is equal to `[autP φ, autQ φ]`. -/
@[simp, grind =] theorem dInfAut_autP_autQ (φ : MulAut (DihedralGroup 0)) :
    dInfAut (autP φ) (autQ φ) = φ := by
  let g := (DihedralGroup.affineMulEquivMulAut (by decide : 0 ≠ 1) (by decide : 0 ≠ 2)).symm φ
  have hφ : φ = DihedralGroup.autOfAffine 0 g := by
    rw [← DihedralGroup.affineMulEquivMulAut_apply (by decide : 0 ≠ 1) (by decide : 0 ≠ 2) g]
    exact ((DihedralGroup.affineMulEquivMulAut _ _).apply_symm_apply φ).symm
  let c : ℤ := ZMod.cast g.left.toAdd
  suffices hex : ∃ (b : ℤ) (t : ZMod 2), φ = dInfAut b t by
    rcases hex with ⟨b, t, rfl⟩; rw [autP_dInfAut, autQ_dInfAut]
  rcases Int.units_eq_one_or g.right with hu | hu
  · refine ⟨-c, 0, ?_⟩; ext (i | i)
    · rw [hφ, DihedralGroup.autOfAffine_r, hu, Units.val_one]
      exact congrArg (DihedralGroup.r (n := 0))
        (by change (1 : ℤ) * ZMod.cast i = 1 * ZMod.cast i + -c * 0; ring)
    · rw [hφ, DihedralGroup.autOfAffine_sr, hu, Units.val_one]
      exact congrArg (DihedralGroup.sr (n := 0))
        (by change (1 : ℤ) * ZMod.cast i + c = -(1 * -(ZMod.cast i) + -c * 1); ring)
  · refine ⟨-c, 1, ?_⟩
    have hv : (g.right : ZMod 0) = -1 := by rw [hu]; rfl
    ext (i | i)
    · rw [hφ, DihedralGroup.autOfAffine_r, hv]
      exact congrArg (DihedralGroup.r (n := 0))
        (by change (-1 : ℤ) * ZMod.cast i = -1 * ZMod.cast i + -c * 0; ring)
    · rw [hφ, DihedralGroup.autOfAffine_sr, hv]
      exact congrArg (DihedralGroup.sr (n := 0))
        (by change (-1 : ℤ) * ZMod.cast i + c = -(-1 * -(ZMod.cast i) + -c * 1); ring)

/-- Coordinate bijection $\mathbb{Z} \times \mathbb{Z}_2 \simeq \mathrm{Aut}(D_\infty)$. -/
def dInfAutEquiv : ℤ × ZMod 2 ≃ MulAut (DihedralGroup 0) :=
  ⟨fun p ↦ dInfAut p.1 p.2, fun φ ↦ (autP φ, autQ φ),
    fun p ↦ Prod.ext (autP_dInfAut p.1 p.2) (autQ_dInfAut p.1 p.2), dInfAut_autP_autQ⟩
@[simp, grind =] theorem dInfAutEquiv_apply (p : ℤ × ZMod 2) : dInfAutEquiv p = dInfAut p.1 p.2 :=
  rfl
@[simp, grind =] theorem dInfAutEquiv_symm_apply (φ : MulAut (DihedralGroup 0)) :
    dInfAutEquiv.symm φ = (autP φ, autQ φ) := rfl
/-- Exhaustiveness of $(b, t) \mapsto [b, t]$ on $\mathrm{Aut}(D_\infty)$. -/
theorem range_dInfAut : Set.range (fun p : ℤ × ZMod 2 ↦ dInfAut p.1 p.2) = Set.univ :=
  dInfAutEquiv.range_eq_univ
@[simp, grind =] theorem dInfAut_inj {a b : ℤ} {s t : ZMod 2} :
    dInfAut a s = dInfAut b t ↔ a = b ∧ s = t :=
  ⟨fun h ↦ ⟨by simpa using congrArg autP h, by simpa using congrArg autQ h⟩,
   fun ⟨ha, hs⟩ ↦ ha ▸ hs ▸ rfl⟩
@[simp, grind =] theorem dInfAut_zero_zero : dInfAut 0 0 = 1 := by
  ext g; rw [← dInfMk_dInfFst_dInfSnd g, dInfAut_apply_dInfMk]; simp
@[simp, grind =] theorem autP_one : autP 1 = 0 := by rw [← dInfAut_zero_zero, autP_dInfAut]
@[simp, grind =] theorem autQ_one : autQ 1 = 0 := by rw [← dInfAut_zero_zero, autQ_dInfAut]

/-- Composition law in $\mathrm{Aut}(D_\infty)$: $[a, s][b, t] = [a + (-1)^s b, s + t]$. -/
theorem dInfAut_mul (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfAut a s * dInfAut b t = dInfAut (a + zmod2Sign s * b) (s + t) := by
  ext g; rw [← dInfMk_dInfFst_dInfSnd g, MulAut.mul_apply]
  simp only [dInfAut_apply_dInfMk, zmod2Sign_add]
  exact congrArg (fun x ↦ dInfMk x (dInfSnd g)) (by ring)

/-- Inversion law in $\mathrm{Aut}(D_\infty)$: $[a, s]^{-1} = [-(-1)^s a, s]$. -/
theorem dInfAut_inv (a : ℤ) (s : ZMod 2) : (dInfAut a s)⁻¹ = dInfAut (-zmod2Sign s * a) s := by
  apply mul_left_cancel (a := dInfAut a s)
  rw [mul_inv_cancel, dInfAut_mul, ← dInfAut_zero_zero, dInfAut_inj]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> refine ⟨by simp, by decide⟩

/-- Inversion law in $\mathrm{Aut}(D_\infty)$ with $(-1)^{s + 1}$:
$[a, s]^{-1} = [(-1)^{s + 1} a, s]$. -/
theorem dInfAut_inv' (a : ℤ) (s : ZMod 2) :
    (dInfAut a s)⁻¹ = dInfAut ((-1 : ℤ) ^ (s.val + 1) * a) s := by
  rw [neg_one_pow_val_add_one, dInfAut_inv]

/-- Conjugation law in $\mathrm{Aut}(D_\infty)$:
$[b, t]^{-1} [a, s] [b, t] = [(-1)^t a - (-1)^t b + (-1)^{s + t} b, s]$. -/
theorem dInfAut_conj (b : ℤ) (t : ZMod 2) (a : ℤ) (s : ZMod 2) :
    (dInfAut b t)⁻¹ * dInfAut a s * dInfAut b t =
      dInfAut (zmod2Sign t * a - zmod2Sign t * b + zmod2Sign (s + t) * b) s := by
  rw [dInfAut_inv, dInfAut_mul, dInfAut_mul, zmod2Sign_add, zmod2Sign_add]
  refine congrArg₂ dInfAut (by ring) ?_
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one t with rfl | rfl <;> decide

/-- Conjugation law in $\mathrm{Aut}(D_\infty)$ with $(-1)^{t + 1}$:
$[b, t]^{-1} [a, s] [b, t] = [(-1)^t a + (-1)^{t + 1} b + (-1)^{s + t} b, s]$. -/
theorem dInfAut_conj' (b : ℤ) (t : ZMod 2) (a : ℤ) (s : ZMod 2) :
    (dInfAut b t)⁻¹ * dInfAut a s * dInfAut b t =
      dInfAut (zmod2Sign t * a + (-1 : ℤ) ^ (t.val + 1) * b + zmod2Sign (s + t) * b) s := by
  rw [neg_one_pow_val_add_one, dInfAut_conj]; exact congrArg (fun x ↦ dInfAut x s) (by ring)

/-- First coordinate $p : D_\infty \to \mathbb{Z}$ in $\gamma(a, s) = [p(a, s), q(a, s)]$. -/
def gammaP (γ : DihedralGroup 0 → MulAut (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) : ℤ :=
  autP (γ (dInfMk a s))
/-- Definitional equality for `gammaP`. -/
theorem gammaP_def (γ : DihedralGroup 0 → MulAut (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) :
    gammaP γ a s = autP (γ (dInfMk a s)) := rfl
/-- Second coordinate $q : D_\infty \to \mathbb{Z}_2$ in $\gamma(a, s) = [p(a, s), q(a, s)]$. -/
def gammaQ (γ : DihedralGroup 0 → MulAut (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) : ZMod 2 :=
  autQ (γ (dInfMk a s))
/-- Definitional equality for `gammaQ`. -/
theorem gammaQ_def (γ : DihedralGroup 0 → MulAut (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) :
    gammaQ γ a s = autQ (γ (dInfMk a s)) := rfl
/-- Coordinate decomposition $\gamma(a, s) = [p(a, s), q(a, s)]$. -/
theorem apply_dInfMk_eq_dInfAut (γ : DihedralGroup 0 → MulAut (DihedralGroup 0))
    (a : ℤ) (s : ZMod 2) : γ (dInfMk a s) = dInfAut (gammaP γ a s) (gammaQ γ a s) :=
  (dInfAut_autP_autQ (γ (dInfMk a s))).symm
@[simp, grind =] theorem gammaP_zero_zero (γ : GammaMap (DihedralGroup 0)) : gammaP γ 0 0 = 0 := by
  rw [gammaP_def, dInfMk_zero_zero, γ.map_one, autP_one]
@[simp, grind =] theorem gammaQ_zero_zero (γ : GammaMap (DihedralGroup 0)) : gammaQ γ 0 0 = 0 := by
  rw [gammaQ_def, dInfMk_zero_zero, γ.map_one, autQ_one]

/-- Pointwise coordinate extensionality for bundled $\gamma$-maps on $D_\infty$. -/
theorem gammaMap_ext_pq {γ₁ γ₂ : GammaMap (DihedralGroup 0)}
    (hp : ∀ (a : ℤ) (s : ZMod 2), gammaP γ₁ a s = gammaP γ₂ a s)
    (hq : ∀ (a : ℤ) (s : ZMod 2), gammaQ γ₁ a s = gammaQ γ₂ a s) : γ₁ = γ₂ := by
  ext g
  rw [← dInfMk_dInfFst_dInfSnd g, apply_dInfMk_eq_dInfAut γ₁, apply_dInfMk_eq_dInfAut γ₂, hp, hq]

/-- Evaluation of the conjugated $\gamma$-map $\gamma^{[b, t]}$ at $(a, s) \in D_\infty$. -/
theorem conjAct_dInfAut_apply_dInfMk (b : ℤ) (t : ZMod 2)
    (γ : GammaMap (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) :
    (γ.conjAct (dInfAut b t)) (dInfMk a s) =
      dInfAut (zmod2Sign t * gammaP γ (zmod2Sign t * a + b * zmod2ToInt s) s - zmod2Sign t * b +
          zmod2Sign (gammaQ γ (zmod2Sign t * a + b * zmod2ToInt s) s + t) * b)
        (gammaQ γ (zmod2Sign t * a + b * zmod2ToInt s) s) := by
  rw [GammaMap.conjAct_apply, dInfAut_apply_dInfMk, apply_dInfMk_eq_dInfAut γ, dInfAut_conj]

/-- First coordinate $p$ of $\gamma^{[b, t]}(a, s)$. -/
theorem gammaP_conjAct_dInfAut (b : ℤ) (t : ZMod 2)
    (γ : GammaMap (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) :
    gammaP (γ.conjAct (dInfAut b t)) a s =
      zmod2Sign t * gammaP γ (zmod2Sign t * a + b * zmod2ToInt s) s - zmod2Sign t * b +
        zmod2Sign (gammaQ γ (zmod2Sign t * a + b * zmod2ToInt s) s + t) * b := by
  rw [gammaP_def, conjAct_dInfAut_apply_dInfMk, autP_dInfAut]

/-- Second coordinate $q$ of $\gamma^{[b, t]}(a, s)$. -/
theorem gammaQ_conjAct_dInfAut (b : ℤ) (t : ZMod 2)
    (γ : GammaMap (DihedralGroup 0)) (a : ℤ) (s : ZMod 2) :
    gammaQ (γ.conjAct (dInfAut b t)) a s = gammaQ γ (zmod2Sign t * a + b * zmod2ToInt s) s := by
  rw [gammaQ_def, conjAct_dInfAut_apply_dInfMk, autQ_dInfAut]

end InfiniteDihedral

end Papers.arxiv_2606_29641

end
