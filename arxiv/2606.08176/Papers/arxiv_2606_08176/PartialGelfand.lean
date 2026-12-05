module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Misselbeck-Wessel, Iosif Petrakis,
   "Constructive Stone representations for separated swap and Boolean algebras",
   arXiv:2606.08176, https://arxiv.org/abs/2606.08176. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2606_08176.ExtensionalSubsets

/-!
# Boolean-Valued Partial Functions and the Partial Gelfand Transform

Sections 4 and 5 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone
representations for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under
standard Lean axioms.

## Main declarations

- `PartialMap`, `StrExtPartialMap`, `PartialBoolDual`, `StrExtBoolDual`, `StrExtBoolBidual`:
  partial functions `𝑭(X, Y)`, strongly extensional partial functions `𝑭^{se}(X, Y)`, partial
  Boolean duals `𝑿^*` and `𝑿^⊛`, second dual `𝑿^{⊛⊛}`, and operations `∼, +, ∨, ·, ∧`.
- `ComplSet.charDual`, `partialBoolDualSetExtIneq`, `strExtBoolDualSetExtIneq`,
  `extSetSetExtIneq`, `complSetSetExtIneq`: strong extensionality of characteristic maps and
  extensional inequalities on `𝑿^*`, `𝑿^⊛`, `ℰ(X)`, and `ℰ^)( (X)`.
- `chiBMap`, `deltaBMap`, `complSetEquivStrExtBoolDual`: mutual inverse equivalence between
  `ℰ^)( (X)` and `𝑿^⊛`.
- `totalGelfandBMap`, `partialGelfandBMap`, `partialGelfandBMap_isEmbedding`: total and partial
  Boolean Gelfand transforms and proof that `x ↦ x̂` embeds `X` into `𝑿^{⊛⊛}`.

## Source correspondence

- Section 4: `\label{def: extpartialfunction}`,
  `\label{rem: basicequal}`.
- Section 5: `\label{prp: extcompl2}`, `\label{prp: pGelfand}`.

## Formalization Notes

None (symmetry `Ineq4` from `SetIneq` is used in `\label{rem: seops}`(i) and
`\label{prp: extcompl2}` as noted in `ExtensionalSubsets.lean`).
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v w

/-! ### Section 4: Boolean-valued partial functions and induced inequalities -/

/-- Equivalence between `twoSet.eqv` and equality on `TwoElem`. -/
@[simp] theorem twoSet_eqv_eq (a b : TwoElem) : twoSet.eqv a b ↔ a = b := Subtype.ext_iff.symm

/-- Equivalence between `twoSet.ineq` and `≠` on `TwoElem`. -/
@[simp] theorem twoSet_ineq_ne (a b : TwoElem) : twoSet.ineq a b ↔ a ≠ b :=
  not_congr Subtype.ext_iff.symm

/-- A partial function `𝒇 = (dom(𝒇), f) ∈ 𝑭(X, Y)` defined on an extensional subset of `X`. -/
structure PartialMap (X : BSet.{u}) (Y : BSet.{v}) : Type (max u v) where
  /-- Extensional domain `dom(𝒇) ∈ ℰ(X)`. -/
  dom : ExtSet X
  /-- Underlying total Bishop map `dom(𝒇) → Y`. -/
  toBMap : BMap dom.toBSet Y

section PartialMapAPI
variable {X : BSet.{u}} {Y : BSet.{v}} {Z : BSet.{w}}

/-- Evaluation of a partial function `𝒇` at `x ∈ dom(𝒇)`. -/
def PartialMap.apply (f : PartialMap X Y) (x : X) (hx : x ∈ f.dom) : Y := f.toBMap ⟨x, hx⟩

@[simp] theorem PartialMap.mk_apply (A : ExtSet X) (f : BMap A.toBSet Y) (x : X) (hx : x ∈ A) :
    (PartialMap.mk A f).apply x hx = f ⟨x, hx⟩ := rfl

theorem PartialMap.apply_eqv (f : PartialMap X Y) {x y : X} (hx : x ∈ f.dom) (hy : y ∈ f.dom)
    (hxy : X.eqv x y) : Y.eqv (f.apply x hx) (f.apply y hy) := f.toBMap.map_eqv hxy

/-- Total identity partial function `(X, id_X) ∈ 𝑭(X, X)`. -/
def PartialMap.id (X : BSet.{u}) : PartialMap X X :=
  ⟨ExtSet.univ X, ⟨Subtype.val, fun _ _ h ↦ h⟩⟩

/-- Composition `𝒈 ∘ 𝒇` of partial functions on `{x ∈ dom(𝒇) | f(x) ∈ dom(𝒈)}`. -/
def PartialMap.comp (g : PartialMap Y Z) (f : PartialMap X Y) : PartialMap X Z where
  dom := ⟨fun x ↦ ∃ hx : x ∈ f.dom, f.apply x hx ∈ g.dom, fun _ _ hxy ⟨hx, hgx⟩ ↦
    have hy : _ := f.dom.mem_of_eqv hxy hx
    ⟨hy, g.dom.mem_of_eqv (f.apply_eqv hx hy hxy) hgx⟩⟩
  toBMap := ⟨fun x ↦ g.apply (f.apply x.1 x.2.choose) x.2.choose_spec,
    fun _ _ hxy ↦ g.apply_eqv _ _ (f.apply_eqv _ _ hxy)⟩

@[simp] theorem PartialMap.mem_comp_dom (g : PartialMap Y Z) (f : PartialMap X Y) (x : X) :
    x ∈ (g.comp f).dom ↔ ∃ hx : x ∈ f.dom, f.apply x hx ∈ g.dom := Iff.rfl

theorem PartialMap.comp_apply (g : PartialMap Y Z) (f : PartialMap X Y) (x : X)
    (hxf : x ∈ f.dom) (hfg : f.apply x hxf ∈ g.dom) :
    Z.eqv ((g.comp f).apply x ⟨hxf, hfg⟩) (g.apply (f.apply x hxf) hfg) :=
  g.apply_eqv _ _ (f.apply_eqv _ _ (X.eqv_refl x))

/-- A partial function `𝒇` is total if `dom(𝒇) =_{ℰ(X)} X`. -/
def PartialMap.IsTotal (f : PartialMap X Y) : Prop := ExtSet.Eqv f.dom (ExtSet.univ X)

@[simp] theorem PartialMap.isTotal_iff (f : PartialMap X Y) : f.IsTotal ↔ ∀ x : X, x ∈ f.dom :=
  ⟨fun ⟨_, h⟩ x ↦ h (X.eqv_refl x), fun h ↦ ⟨fun x _ ↦ X.eqv_refl x, fun x _ ↦ h x⟩⟩

/-- Extension order `𝒇 ≤ 𝒈` on `𝑭(X, Y)`. -/
instance instLEPartialMap (X : BSet.{u}) (Y : BSet.{v}) : LE (PartialMap X Y) where
  le f g := f.dom ⊆ g.dom ∧
    ∀ (x : X) (hxf : x ∈ f.dom) (hxg : x ∈ g.dom), Y.eqv (f.apply x hxf) (g.apply x hxg)

@[simp] theorem PartialMap.le_def (f g : PartialMap X Y) :
    (f ≤ g) ↔ f.dom ⊆ g.dom ∧
      ∀ (x : X) (hxf : x ∈ f.dom) (hxg : x ∈ g.dom), Y.eqv (f.apply x hxf) (g.apply x hxg) :=
  Iff.rfl

theorem PartialMap.le_refl (f : PartialMap X Y) : f ≤ f :=
  ⟨fun _ h ↦ h, fun x _ _ ↦ Y.eqv_refl (f.apply x _)⟩

theorem PartialMap.le_trans {f g h : PartialMap X Y} (h₁ : f ≤ g) (h₂ : g ≤ h) : f ≤ h :=
  ⟨fun _ hx ↦ h₂.1 (h₁.1 hx),
   fun x hxf hxh ↦ Y.eqv_trans (h₁.2 x hxf (h₁.1 hxf)) (h₂.2 x (h₁.1 hxf) hxh)⟩

/-- Equality `𝒇 =_{𝑭(X,Y)} 𝒈 :↔ 𝒇 ≤ 𝒈 ∧ 𝒈 ≤ 𝒇` on partial functions. -/
def PartialMap.Eqv (f g : PartialMap X Y) : Prop := f ≤ g ∧ g ≤ f

theorem PartialMap.eqv_def (f g : PartialMap X Y) : PartialMap.Eqv f g ↔ f ≤ g ∧ g ≤ f := Iff.rfl

@[refl] theorem PartialMap.eqv_refl (f : PartialMap X Y) : PartialMap.Eqv f f :=
  ⟨PartialMap.le_refl f, PartialMap.le_refl f⟩
@[symm] theorem PartialMap.eqv_symm {f g : PartialMap X Y} (h : PartialMap.Eqv f g) :
    PartialMap.Eqv g f := ⟨h.2, h.1⟩
theorem PartialMap.eqv_trans {f g h : PartialMap X Y}
    (h₁ : PartialMap.Eqv f g) (h₂ : PartialMap.Eqv g h) : PartialMap.Eqv f h :=
  ⟨PartialMap.le_trans h₁.1 h₂.1, PartialMap.le_trans h₂.2 h₁.2⟩

theorem PartialMap.dom_eq_of_eqv {f g : PartialMap X Y} (h : PartialMap.Eqv f g) :
    f.dom = g.dom := ExtSet.ext_iff_eqv.mpr ⟨h.1.1, h.2.1⟩

/-- Partial function space `𝑭(X, Y)` as a Bishop set. -/
abbrev PartialMap.funBSet (X : BSet.{u}) (Y : BSet.{v}) : BSet.{max u v} :=
  ⟨PartialMap X Y, ⟨PartialMap.Eqv, ⟨PartialMap.eqv_refl, PartialMap.eqv_symm,
    PartialMap.eqv_trans⟩⟩⟩

end PartialMapAPI

/-- Strong extensionality of a partial function `𝒇 : X ⇀ Y` on its domain. -/
def PartialMap.IsStrExt {X : SetIneq.{u}} {Y : SetIneq.{v}}
    (f : PartialMap X.toBSet Y.toBSet) : Prop :=
  BMap.IsStrExt (X := f.dom.toSetIneq) (Y := Y) f.toBMap

theorem PartialMap.isStrExt_iff {X : SetIneq.{u}} {Y : SetIneq.{v}}
    (f : PartialMap X.toBSet Y.toBSet) :
    f.IsStrExt ↔ ∀ ⦃x y : X⦄ (hx : x ∈ f.dom) (hy : y ∈ f.dom),
      Y.ineq (f.apply x hx) (f.apply y hy) → X.ineq x y :=
  ⟨fun h _ _ hx hy hne ↦ h (x := ⟨_, hx⟩) (x' := ⟨_, hy⟩) hne,
   fun h x y hne ↦ h x.2 y.2 hne⟩

/-- Strongly extensional partial function `𝒇 ∈ 𝑭^{se}(X, Y)`. -/
structure StrExtPartialMap (X : SetIneq.{u}) (Y : SetIneq.{v}) : Type (max u v)
    extends PartialMap X.toBSet Y.toBSet where
  /-- Strong extensionality of `toBMap` on `dom`. -/
  str_ext' : PartialMap.IsStrExt toPartialMap

section StrExtPartialMapAPI
variable {X : SetIneq.{u}} {Y : SetIneq.{v}} {Z : SetIneq.{w}}

theorem StrExtPartialMap.str_ext (f : StrExtPartialMap X Y) {x y : X}
    (hx : x ∈ f.dom) (hy : y ∈ f.dom) (h : Y.ineq (f.apply x hx) (f.apply y hy)) : X.ineq x y :=
  f.str_ext' (x := ⟨x, hx⟩) (x' := ⟨y, hy⟩) h

/-- Identity strongly extensional partial map `(X, id_X)`. -/
def StrExtPartialMap.id (X : SetIneq.{u}) : StrExtPartialMap X X :=
  ⟨PartialMap.id X.toBSet, fun _ _ h ↦ h⟩

/-- Composition of strongly extensional partial maps. -/
def StrExtPartialMap.comp (g : StrExtPartialMap Y Z) (f : StrExtPartialMap X Y) :
    StrExtPartialMap X Z :=
  ⟨g.toPartialMap.comp f.toPartialMap, fun x y h ↦
    f.str_ext x.2.choose y.2.choose (g.str_ext x.2.choose_spec y.2.choose_spec h)⟩

/-- Equality on `𝑭^{se}(X, Y)` inherited from `𝑭(X, Y)`. -/
def StrExtPartialMap.Eqv (f g : StrExtPartialMap X Y) : Prop :=
  PartialMap.Eqv f.toPartialMap g.toPartialMap

theorem StrExtPartialMap.eqv_def (f g : StrExtPartialMap X Y) :
    StrExtPartialMap.Eqv f g ↔ PartialMap.Eqv f.toPartialMap g.toPartialMap := Iff.rfl

/-- Strongly extensional partial function space `𝑭^{se}(X, Y)` as a Bishop set. -/
abbrev StrExtPartialMap.funBSet (X : SetIneq.{u}) (Y : SetIneq.{v}) : BSet.{max u v} :=
  ⟨StrExtPartialMap X Y, ⟨StrExtPartialMap.Eqv,
    ⟨fun f ↦ PartialMap.eqv_refl f.toPartialMap, PartialMap.eqv_symm, PartialMap.eqv_trans⟩⟩⟩

end StrExtPartialMapAPI

/-- Partial Boolean dual `𝑿^* := 𝑭(X, 𝔻2)` of a Bishop set `X`. -/
abbrev PartialBoolDual (X : BSet.{u}) : Type u := PartialMap X twoSet.toBSet

/-- Strongly extensional partial Boolean dual `𝑿^⊛ := 𝑭^{se}(X, 𝔻2)` of `X : SetIneq`. -/
abbrev StrExtBoolDual (X : SetIneq.{u}) : Type u := StrExtPartialMap X twoSet.toSetIneq

section BoolDualOps
variable {X : BSet.{u}}

/-- Bitwise complement `∼𝒇 := 1 - 𝒇` on `𝑿^*` with domain `dom(𝒇)`. -/
def PartialBoolDual.bitNot (f : PartialBoolDual X) : PartialBoolDual X where
  dom := f.dom
  toBMap := twoSwapStrExt.toBMap.comp f.toBMap

/-- Binary operation lifting `op : 𝔻2 → 𝔻2 → 𝔻2` to `𝑿^*` on `dom(𝒇) ∩ dom(𝒈)`. -/
def PartialBoolDual.liftBin (op : TwoElem → TwoElem → TwoElem)
    (f g : PartialBoolDual X) : PartialBoolDual X where
  dom := f.dom ∩ g.dom
  toBMap := ⟨fun x ↦ op (f.apply x.1 x.2.1) (g.apply x.1 x.2.2), fun x y hxy ↦ by
    have hf : f.apply x.1 x.2.1 = f.apply y.1 y.2.1 := Subtype.ext (f.apply_eqv _ _ hxy)
    have hg : g.apply x.1 x.2.2 = g.apply y.1 y.2.2 := Subtype.ext (g.apply_eqv _ _ hxy)
    exact congrArg Subtype.val (congrArg₂ op hf hg)⟩

/-- Addition modulo 2 (`𝒇 + 𝒈`) on `𝑿^*`. -/
def PartialBoolDual.add (f g : PartialBoolDual X) : PartialBoolDual X :=
  PartialBoolDual.liftBin twoAdd f g

/-- Pointwise join (`𝒇 ∨ 𝒈 := max{𝒇, 𝒈}`) on `𝑿^*`. -/
def PartialBoolDual.sup (f g : PartialBoolDual X) : PartialBoolDual X :=
  PartialBoolDual.liftBin twoSup f g

/-- Pointwise meet (`𝒇 ∧ 𝒈 := min{𝒇, 𝒈}`) on `𝑿^*`. -/
def PartialBoolDual.inf (f g : PartialBoolDual X) : PartialBoolDual X :=
  PartialBoolDual.liftBin twoInf f g

/-- Pointwise product (`𝒇 · 𝒈 := 𝒇 ∧ 𝒈`) on `𝑿^*`. -/
abbrev PartialBoolDual.mul (f g : PartialBoolDual X) : PartialBoolDual X :=
  PartialBoolDual.inf f g

@[simp] theorem PartialBoolDual.dom_bitNot (f : PartialBoolDual X) : f.bitNot.dom = f.dom := rfl
@[simp] theorem PartialBoolDual.bitNot_apply (f : PartialBoolDual X) (x : X) (hx : x ∈ f.dom) :
    f.bitNot.apply x hx = twoSwap (f.apply x hx) := rfl
@[simp] theorem PartialBoolDual.dom_liftBin (op : TwoElem → TwoElem → TwoElem)
    (f g : PartialBoolDual X) : (PartialBoolDual.liftBin op f g).dom = f.dom ∩ g.dom := rfl
@[simp] theorem PartialBoolDual.liftBin_apply (op : TwoElem → TwoElem → TwoElem)
    (f g : PartialBoolDual X) (x : X) (hx : x ∈ f.dom ∩ g.dom) :
    (PartialBoolDual.liftBin op f g).apply x hx = op (f.apply x hx.1) (g.apply x hx.2) := rfl
@[simp] theorem PartialBoolDual.dom_add (f g : PartialBoolDual X) :
    (f.add g).dom = f.dom ∩ g.dom := rfl
@[simp] theorem PartialBoolDual.dom_sup (f g : PartialBoolDual X) :
    (f.sup g).dom = f.dom ∩ g.dom := rfl
@[simp] theorem PartialBoolDual.dom_inf (f g : PartialBoolDual X) :
    (f.inf g).dom = f.dom ∩ g.dom := rfl

end BoolDualOps

/-- Characteristic map `𝛘_𝑨 := (dom(𝑨), χ_𝑨)` of `𝑨 ∈ ℰ^)( (X)` belongs to `𝑿^⊛`. -/
noncomputable def ComplSet.charDual {X : SetIneq.{u}} (A : ComplSet X) : StrExtBoolDual X where
  dom := A.dom
  toBMap := A.charMap
  str_ext' := fun x y hne ↦ by
    rcases x.2 with hxp | hxn <;> rcases y.2 with hyp | hyn
    · exact False.elim (hne (by simp [hxp, hyp]))
    · exact A.disj hxp hyn
    · exact X.ineq_symm (A.disj hyp hxn)
    · exact False.elim (hne (by simp [hxn, hyn]))

@[simp] theorem ComplSet.dom_charDual {X : SetIneq.{u}} (A : ComplSet X) :
    A.charDual.dom = A.dom := rfl
@[simp] theorem ComplSet.charDual_apply {X : SetIneq.{u}} (A : ComplSet X) (x : X)
    (hx : x ∈ A.dom) : A.charDual.apply x hx = A.charMap ⟨x, hx⟩ := rfl

section StrExtBoolDualOps
variable {X : SetIneq.{u}}

/-- Closure of `𝑿^⊛` under `∼𝒇`. -/
def StrExtBoolDual.bitNot (f : StrExtBoolDual X) : StrExtBoolDual X :=
  ⟨PartialBoolDual.bitNot f.toPartialMap, fun _ _ h ↦ f.str_ext' (twoSwapStrExt.str_ext h)⟩

/-- Closure of `𝑿^⊛` under any binary Boolean operation `op : 𝔻2 → 𝔻2 → 𝔻2`. -/
def StrExtBoolDual.liftBin (op : TwoElem → TwoElem → TwoElem)
    (f g : StrExtBoolDual X) : StrExtBoolDual X where
  toPartialMap := PartialBoolDual.liftBin op f.toPartialMap g.toPartialMap
  str_ext' := fun x y h ↦ by
    have hdisj := (twoBinStrExt op).str_ext
      (x := (f.apply x.1 x.2.1, g.apply x.1 x.2.2))
      (x' := (f.apply y.1 y.2.1, g.apply y.1 y.2.2)) h
    exact hdisj.elim (fun hf ↦ f.str_ext x.2.1 y.2.1 hf) (fun hg ↦ g.str_ext x.2.2 y.2.2 hg)

/-- Closure of `𝑿^⊛` under `+`. -/
def StrExtBoolDual.add (f g : StrExtBoolDual X) : StrExtBoolDual X :=
  StrExtBoolDual.liftBin twoAdd f g

/-- Closure of `𝑿^⊛` under `∨`. -/
def StrExtBoolDual.sup (f g : StrExtBoolDual X) : StrExtBoolDual X :=
  StrExtBoolDual.liftBin twoSup f g

/-- Closure of `𝑿^⊛` under `∧`. -/
def StrExtBoolDual.inf (f g : StrExtBoolDual X) : StrExtBoolDual X :=
  StrExtBoolDual.liftBin twoInf f g

/-- Closure of `𝑿^⊛` under `·`. -/
abbrev StrExtBoolDual.mul (f g : StrExtBoolDual X) : StrExtBoolDual X :=
  StrExtBoolDual.inf f g

end StrExtBoolDualOps

/-- Three-conjunct formulation `𝒇 =_{𝑿^*} 𝒈` of equality on Boolean-valued partial functions. -/
def PartialBoolDual.SimEqv {X : BSet.{u}} (f g : PartialBoolDual X) : Prop :=
  ∀ x : X, (x ∈ f.dom → x ∈ g.dom) ∧ (x ∈ g.dom → x ∈ f.dom) ∧
    ∀ (hxf : x ∈ f.dom) (hxg : x ∈ g.dom), twoSet.eqv (f.apply x hxf) (g.apply x hxg)

/-- Equivalence between `PartialBoolDual.SimEqv` (`=_{𝑿^*}`) and `PartialMap.Eqv`. -/
theorem PartialBoolDual.simEqv_iff_eqv {X : BSet.{u}} (f g : PartialBoolDual X) :
    PartialBoolDual.SimEqv f g ↔ PartialMap.Eqv f g := by
  constructor
  · intro h
    exact ⟨⟨fun x hx ↦ (h x).1 hx, fun x hxf hxg ↦ (h x).2.2 hxf hxg⟩,
      ⟨fun x hx ↦ (h x).2.1 hx, fun x hxg hxf ↦ twoSet.eqv_symm ((h x).2.2 hxf hxg)⟩⟩
  · rintro ⟨⟨hfg, hval⟩, ⟨hgf, _⟩⟩ x
    exact ⟨@hfg x, @hgf x, fun hxf hxg ↦ hval x hxf hxg⟩

/-- Witness relation `x₀ : 𝒇 ≠_{𝑿^*} 𝒈` for strong inequality of Boolean partial functions. -/
def PartialBoolDual.WitnessesIneq {X : SetExtIneq.{u}} (x₀ : X)
    (f g : PartialBoolDual X.toBSet) : Prop :=
  (x₀ ∈ f.dom ∧ x₀ ∈ strongCompl X g.dom) ∨
    (x₀ ∈ g.dom ∧ x₀ ∈ strongCompl X f.dom) ∨
    ∃ (hxf : x₀ ∈ f.dom) (hxg : x₀ ∈ g.dom), twoSet.ineq (f.apply x₀ hxf) (g.apply x₀ hxg)

/-- Strong inequality `𝒇 ≠_{𝑿^*} 𝒈` on `𝑿^*` when `X : SetExtIneq`. -/
def PartialBoolDual.Ineq {X : SetExtIneq.{u}} (f g : PartialBoolDual X.toBSet) : Prop :=
  ∃ x₀ : X, PartialBoolDual.WitnessesIneq x₀ f g

theorem PartialBoolDual.ineq_def {X : SetExtIneq.{u}} (f g : PartialBoolDual X.toBSet) :
    PartialBoolDual.Ineq f g ↔ ∃ x₀ : X, PartialBoolDual.WitnessesIneq x₀ f g := Iff.rfl

section DualIneqProps
variable {X : SetExtIneq.{u}}

theorem PartialBoolDual.witnessesIneq_irrefl_eqv {x₀ : X} {f g : PartialBoolDual X.toBSet}
    (heqv : PartialMap.Eqv f g) (hw : PartialBoolDual.WitnessesIneq x₀ f g) : False := by
  rcases hw with ⟨hxf, hng⟩ | ⟨hxg, hnf⟩ | ⟨hxf, hxg, hne⟩
  · exact X.not_ineq_self x₀ (hng (heqv.1.1 hxf))
  · exact X.not_ineq_self x₀ (hnf (heqv.2.1 hxg))
  · exact twoSet.ineq_irrefl_eqv (heqv.1.2 x₀ hxf hxg) hne

theorem PartialBoolDual.witnessesIneq_symm {x₀ : X} {f g : PartialBoolDual X.toBSet}
    (hw : PartialBoolDual.WitnessesIneq x₀ f g) : PartialBoolDual.WitnessesIneq x₀ g f := by
  rcases hw with h₁ | h₂ | ⟨hxf, hxg, hne⟩
  · exact Or.inr (Or.inl h₁)
  · exact Or.inl h₂
  · exact Or.inr (Or.inr ⟨hxg, hxf, twoSet.ineq_symm hne⟩)

/-- Congruence of `x₀ : 𝒇 ≠_{𝑿^*} 𝒈` under `=_{𝑿^*}`. -/
theorem PartialBoolDual.witnessesIneq_congr {x₀ : X} {f f' g g' : PartialBoolDual X.toBSet}
    (hf : PartialMap.Eqv f f') (hg : PartialMap.Eqv g g')
    (hw : PartialBoolDual.WitnessesIneq x₀ f g) : PartialBoolDual.WitnessesIneq x₀ f' g' := by
  rcases hw with ⟨hxf, hng⟩ | ⟨hxg, hnf⟩ | ⟨hxf, hxg, hne⟩
  · exact Or.inl ⟨hf.1.1 hxf, fun a ha ↦ hng (hg.2.1 ha)⟩
  · exact Or.inr (Or.inl ⟨hg.1.1 hxg, fun a ha ↦ hnf (hf.2.1 ha)⟩)
  · refine Or.inr (Or.inr ⟨hf.1.1 hxf, hg.1.1 hxg, ?_⟩)
    exact twoSet.ineq_congr (hf.1.2 x₀ hxf (hf.1.1 hxf)) (hg.1.2 x₀ hxg (hg.1.1 hxg)) hne

/-- The strong inequality `𝒇 ≠_{𝑿^*} 𝒈` on `𝑿^*` is extensional (`Ineq2`). -/
theorem partialBoolDual_ineq_ext (X : SetExtIneq.{u}) :
    Ineq2 (PartialMap.funBSet X.toBSet twoSet.toBSet) PartialBoolDual.Ineq :=
  fun _ _ _ _ hf hg ⟨x₀, hw⟩ ↦ ⟨x₀, PartialBoolDual.witnessesIneq_congr hf hg hw⟩

/-- An extensional subset `A` of `X : SetExtIneq` is tight if `(A^{≠_X})^c ⊆ A`. -/
def ExtSet.IsTight (X : SetExtIneq.{u}) (A : ExtSet X.toBSet) : Prop :=
  weakCompl (strongCompl X A) ⊆ A

/-- If `dom(𝒇)` and `dom(𝒈)` are tight subsets of `X`, then `¬(𝒇 ≠_{𝑿^*} 𝒈)` implies
`𝒇 =_{𝑿^*} 𝒈`. -/
theorem PartialBoolDual.eqv_of_not_ineq_of_isTight {f g : PartialBoolDual X.toBSet}
    (hf : ExtSet.IsTight X f.dom) (hg : ExtSet.IsTight X g.dom)
    (hn : ¬ PartialBoolDual.Ineq f g) : PartialMap.Eqv f g := by
  refine (PartialBoolDual.simEqv_iff_eqv f g).mp fun x ↦ ⟨fun hxf ↦ ?_, fun hxg ↦ ?_, ?_⟩
  · exact hg fun a ha hxa ↦ hn ⟨x, Or.inl ⟨hxf, (strongCompl X g.dom).mem_of_eqv
      (X.eqv_symm hxa) ha⟩⟩
  · exact hf fun a ha hxa ↦ hn ⟨x, Or.inr (Or.inl ⟨hxg, (strongCompl X f.dom).mem_of_eqv
      (X.eqv_symm hxa) ha⟩)⟩
  · intro hxf hxg
    rcases twoElem_dichotomy (f.apply x hxf) with hf0 | hf1 <;>
      rcases twoElem_dichotomy (g.apply x hxg) with hg0 | hg1
    · simp [hf0, hg0]
    · exact False.elim (hn ⟨x, Or.inr (Or.inr ⟨hxf, hxg, by simp [hf0, hg1]⟩)⟩)
    · exact False.elim (hn ⟨x, Or.inr (Or.inr ⟨hxf, hxg, by simp [hf1, hg0]⟩)⟩)
    · simp [hf1, hg1]

end DualIneqProps

/-- Partial Boolean dual `𝑿^*` equipped with `=_{𝑿^*}` and `≠_{𝑿^*}` as a `SetExtIneq`. -/
abbrev partialBoolDualSetExtIneq (X : SetExtIneq.{u}) : SetExtIneq.{u} where
  toBSet := PartialMap.funBSet X.toBSet twoSet.toBSet
  ineq := PartialBoolDual.Ineq
  ineq_irrefl_eqv := fun _ _ he ⟨_, hw⟩ ↦ PartialBoolDual.witnessesIneq_irrefl_eqv he hw
  ineq_symm' := fun _ _ ⟨x₀, hw⟩ ↦ ⟨x₀, PartialBoolDual.witnessesIneq_symm hw⟩
  ineq_ext' := partialBoolDual_ineq_ext X

/-- Strongly extensional Boolean dual `𝑿^⊛` equipped with `=_{𝑿^⊛}` and `≠_{𝑿^⊛}` as a
`SetExtIneq`. -/
abbrev strExtBoolDualSetExtIneq (X : SetExtIneq.{u}) : SetExtIneq.{u} where
  toBSet := StrExtPartialMap.funBSet X.toSetIneq twoSet.toSetIneq
  ineq f g := PartialBoolDual.Ineq f.toPartialMap g.toPartialMap
  ineq_irrefl_eqv := fun _ _ he ⟨_, hw⟩ ↦ PartialBoolDual.witnessesIneq_irrefl_eqv he hw
  ineq_symm' := fun _ _ ⟨x₀, hw⟩ ↦ ⟨x₀, PartialBoolDual.witnessesIneq_symm hw⟩
  ineq_ext' := fun _ _ _ _ hf hg ⟨x₀, hw⟩ ↦ ⟨x₀, PartialBoolDual.witnessesIneq_congr hf hg hw⟩

/-- Second strongly extensional Boolean partial dual `𝑿^{⊛⊛} := [𝑿^⊛]^⊛` as a `SetExtIneq`. -/
abbrev strExtBoolBidual (X : SetExtIneq.{u}) : SetExtIneq.{u} :=
  strExtBoolDualSetExtIneq (strExtBoolDualSetExtIneq X)

/-- Carrier type of the second strongly extensional Boolean dual `𝑿^{⊛⊛}`. -/
abbrev StrExtBoolBidual (X : SetExtIneq.{u}) : Type u := strExtBoolBidual X

/-- Inequality `A ≠_{ℰ(X)} B` on extensional subsets of `X : SetExtIneq`. -/
def ExtSet.Ineq {X : SetExtIneq.{u}} (A B : ExtSet X.toBSet) : Prop :=
  ∃ x : X, (x ∈ A ∧ x ∈ strongCompl X B) ∨ (x ∈ B ∧ x ∈ strongCompl X A)

theorem ExtSet.ineq_def {X : SetExtIneq.{u}} (A B : ExtSet X.toBSet) :
    ExtSet.Ineq A B ↔ ∃ x : X, (x ∈ A ∧ x ∈ strongCompl X B) ∨ (x ∈ B ∧ x ∈ strongCompl X A) :=
  Iff.rfl

/-- Extensionality (`Ineq2`) of `≠_{ℰ(X)}` on `ℰ(X)`. -/
theorem extSet_ineq_ext (X : SetExtIneq.{u}) : Ineq2 (ExtSet.bset X.toBSet) ExtSet.Ineq :=
  fun _ _ _ _ hA hB ⟨x, hx⟩ ↦ ⟨x, hx.imp
    (fun ⟨hxA, hB'⟩ ↦ ⟨hA.1 hxA, fun _ hb ↦ hB' (hB.2 hb)⟩)
    (fun ⟨hxB, hA'⟩ ↦ ⟨hB.1 hxB, fun _ ha ↦ hA' (hA.2 ha)⟩)⟩

/-- The totality `ℰ(X)` of extensional subsets equipped with `=_{ℰ(X)}` and `≠_{ℰ(X)}`. -/
abbrev extSetSetExtIneq (X : SetExtIneq.{u}) : SetExtIneq.{u} where
  toBSet := ExtSet.bset X.toBSet
  ineq := ExtSet.Ineq
  ineq_irrefl_eqv := fun _ _ hAB ⟨x, hx⟩ ↦ hx.elim
    (fun ⟨hxA, hB'⟩ ↦ X.not_ineq_self x (hB' (hAB.1 hxA)))
    (fun ⟨hxB, hA'⟩ ↦ X.not_ineq_self x (hA' (hAB.2 hxB)))
  ineq_symm' := fun _ _ ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩
  ineq_ext' := extSet_ineq_ext X

/-- Induced equality `𝑨 ≃_{ℰ^)( (X)} 𝑩 :↔ 𝛘_𝑨 =_{𝑿^⊛} 𝛘_𝑩` on complemented subsets. -/
def ComplSet.SimEqv {X : SetIneq.{u}} (A B : ComplSet X) : Prop :=
  StrExtPartialMap.Eqv A.charDual B.charDual

/-- Induced strong inequality `𝑨 ≠_{ℰ^)( (X)} 𝑩 :↔ 𝛘_𝑨 ≠_{𝑿^⊛} 𝛘_𝑩` on complemented subsets. -/
def ComplSet.Ineq {X : SetExtIneq.{u}} (A B : ComplSet X.toSetIneq) : Prop :=
  (strExtBoolDualSetExtIneq X).ineq A.charDual B.charDual

/-- Witness predicate `x₀ : 𝑨 ≠_{ℰ^)( (X)} 𝑩` on complemented subsets. -/
def ComplSet.WitnessesIneq {X : SetExtIneq.{u}} (x₀ : X)
    (A B : ComplSet X.toSetIneq) : Prop :=
  PartialBoolDual.WitnessesIneq x₀ A.charDual.toPartialMap B.charDual.toPartialMap

/-- Equivalence `𝑨 ≃_{ℰ^)( (X)} 𝑩 ↔ 𝑨 =_{ℰ^)( (X)} 𝑩` on complemented subsets. -/
theorem ComplSet.simEqv_iff_eqv {X : SetIneq.{u}} (A B : ComplSet X) :
    ComplSet.SimEqv A B ↔ ComplSet.Eqv A B := by
  constructor
  · rintro ⟨⟨hAB, hval⟩, ⟨hBA, _⟩⟩
    refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · have hxB : x ∈ B.dom := hAB (Or.inl hx)
      have heq : A.charMap ⟨x, Or.inl hx⟩ = B.charMap ⟨x, hxB⟩ :=
        Subtype.ext (hval x (Or.inl hx) hxB)
      exact (B.charMap_eq_one_iff ⟨x, hxB⟩).mp (heq.symm.trans (A.charMap_eq_one_of_mem_pos _ hx))
    · have hxA : x ∈ A.dom := hBA (Or.inr hx)
      have heq : A.charMap ⟨x, hxA⟩ = B.charMap ⟨x, Or.inr hx⟩ :=
        Subtype.ext (hval x hxA (Or.inr hx))
      exact (A.charMap_eq_zero_iff ⟨x, hxA⟩).mp (heq.trans (B.charMap_eq_zero_of_mem_neg _ hx))
    · have hxA : x ∈ A.dom := hBA (Or.inl hx)
      have heq : A.charMap ⟨x, hxA⟩ = B.charMap ⟨x, Or.inl hx⟩ :=
        Subtype.ext (hval x hxA (Or.inl hx))
      exact (A.charMap_eq_one_iff ⟨x, hxA⟩).mp (heq.trans (B.charMap_eq_one_of_mem_pos _ hx))
    · have hxB : x ∈ B.dom := hAB (Or.inr hx)
      have heq : A.charMap ⟨x, Or.inr hx⟩ = B.charMap ⟨x, hxB⟩ :=
        Subtype.ext (hval x (Or.inr hx) hxB)
      exact (B.charMap_eq_zero_iff ⟨x, hxB⟩).mp (heq.symm.trans (A.charMap_eq_zero_of_mem_neg _ hx))
  · intro hAB
    cases ComplSet.ext_iff_eqv.mpr hAB
    exact PartialMap.eqv_refl _

/-- Explicit three-disjunct characterization of `𝑨 ≠_{ℰ^)( (X)} 𝑩`. -/
theorem ComplSet.ineq_iff {X : SetExtIneq.{u}} (A B : ComplSet X.toSetIneq) :
    ComplSet.Ineq A B ↔ ∃ x : X,
      (x ∈ A.pos ∪ A.neg ∧ x ∈ strongCompl X (B.pos ∪ B.neg)) ∨
      (x ∈ B.pos ∪ B.neg ∧ x ∈ strongCompl X (A.pos ∪ A.neg)) ∨
      ∃ (hxA : x ∈ A.dom) (hxB : x ∈ B.dom),
        twoSet.ineq (A.charMap ⟨x, hxA⟩) (B.charMap ⟨x, hxB⟩) := Iff.rfl

private theorem charMap_ineq_iff {X : SetIneq.{u}} (A B : ComplSet X) (x : X) :
    (∃ (hxA : x ∈ A.dom) (hxB : x ∈ B.dom),
      twoSet.ineq (A.charMap ⟨x, hxA⟩) (B.charMap ⟨x, hxB⟩)) ↔
      (x ∈ A.pos ∧ x ∈ B.neg) ∨ (x ∈ A.neg ∧ x ∈ B.pos) := by
  constructor
  · rintro ⟨hxA, hxB, hne⟩
    rcases hxA with hap | han <;> rcases hxB with hbp | hbn
    · exact False.elim (hne (by simp [hap, hbp]))
    · exact Or.inl ⟨hap, hbn⟩
    · exact Or.inr ⟨han, hbp⟩
    · exact False.elim (hne (by simp [han, hbn]))
  · rintro (⟨hap, hbn⟩ | ⟨han, hbp⟩)
    · exact ⟨Or.inl hap, Or.inr hbn, by simp [hap, hbn]⟩
    · exact ⟨Or.inr han, Or.inl hbp, by simp [han, hbp]⟩

section ComplSetIneqProps
variable {X : SetExtIneq.{u}}

/-- Extensionality (`Ineq2`) of `≠_{ℰ^)( (X)}` on `ℰ^)( (X)`. -/
theorem complSet_ineq_ext (X : SetExtIneq.{u}) : Ineq2 (ComplSet.bset X.toSetIneq) ComplSet.Ineq :=
  fun A A' B B' hA hB hne ↦ (strExtBoolDualSetExtIneq X).ineq_congr
    ((ComplSet.simEqv_iff_eqv A A').mpr hA) ((ComplSet.simEqv_iff_eqv B B').mpr hB) hne

/-- Complemented subsets `ℰ^)( (X)` equipped with `=_{ℰ^)( (X)}` and `≠_{ℰ^)( (X)}`. -/
abbrev complSetSetExtIneq (X : SetExtIneq.{u}) : SetExtIneq.{u} where
  toBSet := ComplSet.bset X.toSetIneq
  ineq := ComplSet.Ineq
  ineq_irrefl_eqv := fun A B hAB hne ↦
    (strExtBoolDualSetExtIneq X).ineq_irrefl_eqv ((ComplSet.simEqv_iff_eqv A B).mpr hAB) hne
  ineq_symm' := fun _ _ hne ↦ (strExtBoolDualSetExtIneq X).ineq_symm hne
  ineq_ext' := complSet_ineq_ext X

/-- Characterization: `𝑨` is total iff `1_𝑨 = 1_𝑿`. -/
theorem ComplSet.isTotal_iff_oneOf_eq_oneX (A : ComplSet X.toSetIneq) :
    A.IsTotal ↔ ComplSet.oneOf A = ComplSet.oneX X :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ComplSet.ext (fun x ↦ ⟨@h₁ x, @h₂ x⟩) (fun _ ↦ Iff.rfl),
   fun h ↦ ExtSet.ext_iff_eqv.mp (by simpa using congrArg ComplSet.pos h)⟩

/-- Characterization `𝑨 ≠_{ℰ^)( (X)} 0_𝑿 ↔ ∃ x, x ∈ dom(𝑨)^{≠_X} ∨ x ∈ A¹`. -/
theorem ComplSet.ineq_zeroX_iff (A : ComplSet X.toSetIneq) :
    ComplSet.Ineq A (ComplSet.zeroX X) ↔ ∃ x : X, x ∈ strongCompl X A.dom ∨ x ∈ A.pos := by
  rw [ComplSet.ineq_iff]
  refine exists_congr fun x ↦ ?_
  rw [charMap_ineq_iff]
  simp only [ComplSet.pos_zeroX, ComplSet.neg_zeroX, mem_strongCompl, ExtSet.mem_union,
    ExtSet.mem_univ, mem_strongEmpty, X.not_ineq_self, false_or, and_false, or_false, and_true]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h₂⟩ ↦ False.elim (X.not_ineq_self x (h₂ trivial)))
    (fun h' ↦ h'.elim (fun ⟨_, h₂⟩ ↦ Or.inl h₂) Or.inr),
    fun h ↦ h.elim (fun h₁ ↦ Or.inr (Or.inl ⟨trivial, h₁⟩)) (fun hp ↦ Or.inr (Or.inr hp))⟩

/-- Characterization `𝑨 ≠_{ℰ^)( (X)} 1_𝑿 ↔ ∃ x, x ∈ dom(𝑨)^{≠_X} ∨ x ∈ A⁰`. -/
theorem ComplSet.ineq_oneX_iff (A : ComplSet X.toSetIneq) :
    ComplSet.Ineq A (ComplSet.oneX X) ↔ ∃ x : X, x ∈ strongCompl X A.dom ∨ x ∈ A.neg := by
  rw [ComplSet.ineq_iff]
  refine exists_congr fun x ↦ ?_
  rw [charMap_ineq_iff]
  simp only [ComplSet.pos_oneX, ComplSet.neg_oneX, mem_strongCompl, ExtSet.mem_union,
    ExtSet.mem_univ, mem_strongEmpty, X.not_ineq_self, or_false, and_false, false_or, and_true]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h₂⟩ ↦ False.elim (X.not_ineq_self x (h₂ trivial)))
    (fun h' ↦ h'.elim (fun ⟨_, h₂⟩ ↦ Or.inl h₂) Or.inr),
    fun h ↦ h.elim (fun h₁ ↦ Or.inr (Or.inl ⟨trivial, h₁⟩)) (fun hn ↦ Or.inr (Or.inr hn))⟩

/-- Characterization: `𝑨` is inhabited iff `𝑨 ≠_{ℰ^)( (X)} 0_𝑨`. -/
theorem ComplSet.isInhabited_iff_ineq_zeroOf (A : ComplSet X.toSetIneq) :
    A.IsInhabited ↔ ComplSet.Ineq A (ComplSet.zeroOf A) := by
  rw [ComplSet.ineq_iff]
  refine exists_congr fun x ↦ ?_
  rw [charMap_ineq_iff]
  simp only [ComplSet.pos_zeroOf, ComplSet.neg_zeroOf, ComplSet.mem_dom, mem_strongCompl,
    ExtSet.mem_union, mem_strongEmpty, X.not_ineq_self, false_or, and_false, or_false]
  refine ⟨fun hp ↦ Or.inr (Or.inr ⟨hp, Or.inl hp⟩), ?_⟩
  rintro (⟨hxA, hnc⟩ | ⟨hxA, hnc⟩ | ⟨hp, _⟩)
  · exact False.elim (X.not_ineq_self x (hnc hxA))
  · exact False.elim (X.not_ineq_self x (hnc hxA))
  · exact hp

/-- Characterization: `𝑨` is coinhabited iff `𝑨 ≠_{ℰ^)( (X)} 1_𝑨`. -/
theorem ComplSet.isCoinhabited_iff_ineq_oneOf (A : ComplSet X.toSetIneq) :
    A.IsCoinhabited ↔ ComplSet.Ineq A (ComplSet.oneOf A) := by
  rw [ComplSet.ineq_iff]
  refine exists_congr fun x ↦ ?_
  rw [charMap_ineq_iff]
  simp only [ComplSet.pos_oneOf, ComplSet.neg_oneOf, ComplSet.mem_dom, mem_strongCompl,
    ExtSet.mem_union, mem_strongEmpty, X.not_ineq_self, or_false, and_false, false_or]
  refine ⟨fun hn ↦ Or.inr (Or.inr ⟨hn, Or.inr hn⟩), ?_⟩
  rintro (⟨hxA, hnc⟩ | ⟨hxA, hnc⟩ | ⟨hn, _⟩)
  · exact False.elim (X.not_ineq_self x (hnc hxA))
  · exact False.elim (X.not_ineq_self x (hnc hxA))
  · exact hn

end ComplSetIneqProps

/-- Domain of type-(II) join: `dom(𝑨) ∩ dom(𝑩) = dom(𝑨 ∨ 𝑩)`. -/
theorem ComplSet.dom_inter_eq_dom_sup {X : SetIneq.{u}} (A B : ComplSet X) :
    A.dom ∩ B.dom = (A ⊔ B).dom := by
  ext x; simp only [ComplSet.mem_dom, ComplSet.pos_sup, ComplSet.neg_sup, ExtSet.mem_union,
    ExtSet.mem_inter]; tauto

/-- Domain of type-(II) meet: `dom(𝑨) ∩ dom(𝑩) = dom(𝑨 ∧ 𝑩)`. -/
theorem ComplSet.dom_inter_eq_dom_inf {X : SetIneq.{u}} (A B : ComplSet X) :
    A.dom ∩ B.dom = (A ⊓ B).dom := by
  ext x; simp only [ComplSet.mem_dom, ComplSet.pos_inf, ComplSet.neg_inf, ExtSet.mem_union,
    ExtSet.mem_inter]; tauto

/-! ### Section 5: Bijection `ℰ^)( (X) ≃ 𝑿^⊛` and the partial Gelfand transform -/

/-- Characteristic assignment `χ : ℰ^)( (X) → 𝑿^⊛` as a Bishop map. -/
noncomputable def chiBMap (X : SetIneq.{u}) :
    BMap (ComplSet.bset X) (StrExtPartialMap.funBSet X twoSet.toSetIneq) where
  toFun := ComplSet.charDual
  map_eqv' := fun A B hAB ↦ (ComplSet.simEqv_iff_eqv A B).mpr hAB

/-- Inverse assignment `δ(𝒇) := ({a ∈ dom(𝒇) | f(a) = 1}, {a ∈ dom(𝒇) | f(a) = 0})`. -/
def deltaComplSet {X : SetIneq.{u}} (f : StrExtBoolDual X) : ComplSet X where
  pos := ⟨fun x ↦ ∃ hx : x ∈ f.dom, f.apply x hx = twoOne, fun _ _ hxy ⟨hx, hfx⟩ ↦
    have hy := f.dom.mem_of_eqv hxy hx
    ⟨hy, (Subtype.ext (f.apply_eqv hx hy hxy)).symm.trans hfx⟩⟩
  neg := ⟨fun x ↦ ∃ hx : x ∈ f.dom, f.apply x hx = twoZero, fun _ _ hxy ⟨hx, hfx⟩ ↦
    have hy := f.dom.mem_of_eqv hxy hx
    ⟨hy, (Subtype.ext (f.apply_eqv hx hy hxy)).symm.trans hfx⟩⟩
  disj' := fun _ ⟨hx, hfx⟩ _ ⟨hy, hfy⟩ ↦ f.str_ext hx hy (by simp [hfx, hfy])

@[simp] theorem mem_pos_deltaComplSet {X : SetIneq.{u}} (f : StrExtBoolDual X) (x : X) :
    x ∈ (deltaComplSet f).pos ↔ ∃ hx : x ∈ f.dom, f.apply x hx = twoOne := Iff.rfl

@[simp] theorem mem_neg_deltaComplSet {X : SetIneq.{u}} (f : StrExtBoolDual X) (x : X) :
    x ∈ (deltaComplSet f).neg ↔ ∃ hx : x ∈ f.dom, f.apply x hx = twoZero := Iff.rfl

/-- Inverse assignment `δ : 𝑿^⊛ → ℰ^)( (X)` as a Bishop map. -/
def deltaBMap (X : SetIneq.{u}) :
    BMap (StrExtPartialMap.funBSet X twoSet.toSetIneq) (ComplSet.bset X) where
  toFun := deltaComplSet
  map_eqv' := fun f g hfg ↦ by
    refine ComplSet.ext_iff_eqv.mp (ComplSet.ext (fun x ↦ ?_) (fun x ↦ ?_))
    · exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hfg.1.1 hx, (Subtype.ext (hfg.1.2 x hx (hfg.1.1 hx))).symm.trans hfx⟩,
        fun ⟨hx, hgx⟩ ↦ ⟨hfg.2.1 hx, (Subtype.ext (hfg.1.2 x (hfg.2.1 hx) hx)).trans hgx⟩⟩
    · exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hfg.1.1 hx, (Subtype.ext (hfg.1.2 x hx (hfg.1.1 hx))).symm.trans hfx⟩,
        fun ⟨hx, hgx⟩ ↦ ⟨hfg.2.1 hx, (Subtype.ext (hfg.1.2 x (hfg.2.1 hx) hx)).trans hgx⟩⟩

/-- Equivalence `ℰ^)( (X) =_{𝕍_0} 𝑿^⊛` witnessed by mutually inverse `chiBMap` and `deltaBMap`. -/
noncomputable def complSetEquivStrExtBoolDual (X : SetIneq.{u}) :
    BSetEquiv (ComplSet.bset X) (StrExtPartialMap.funBSet X twoSet.toSetIneq) where
  toFun := chiBMap X
  invFun := deltaBMap X
  left_inv A := by
    refine ComplSet.ext_iff_eqv.mp (ComplSet.ext (fun x ↦ ?_) (fun x ↦ ?_))
    · exact ⟨fun ⟨hx, hfx⟩ ↦ (A.charMap_eq_one_iff ⟨x, hx⟩).mp hfx,
        fun hp ↦ ⟨Or.inl hp, A.charMap_eq_one_of_mem_pos ⟨x, Or.inl hp⟩ hp⟩⟩
    · exact ⟨fun ⟨hx, hfx⟩ ↦ (A.charMap_eq_zero_iff ⟨x, hx⟩).mp hfx,
        fun hn ↦ ⟨Or.inr hn, A.charMap_eq_zero_of_mem_neg ⟨x, Or.inr hn⟩ hn⟩⟩
  right_inv f := by
    refine (PartialBoolDual.simEqv_iff_eqv _ _).mp fun x ↦ ⟨?_, ?_, ?_⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases twoElem_dichotomy (f.apply x hx) with h0 | h1
      · exact Or.inr ⟨hx, h0⟩
      · exact Or.inl ⟨hx, h1⟩
    · intro hxδ hxf
      rcases hxδ with ⟨_, h1⟩ | ⟨_, h0⟩
      · rw [twoSet_eqv_eq]
        exact ((deltaComplSet f).charMap_eq_one_of_mem_pos ⟨x, _⟩ ⟨hxf, h1⟩).trans h1.symm
      · rw [twoSet_eqv_eq]
        exact ((deltaComplSet f).charMap_eq_zero_of_mem_neg ⟨x, _⟩ ⟨hxf, h0⟩).trans h0.symm

/-- Total Boolean Gelfand transform `X → 𝔽(𝔽(X, 𝔻2), 𝔻2)` mapping `x ↦ (f ↦ f(x))`. -/
def totalGelfandBMap (X : BSet.{u}) :
    BMap X ((X.funSpace twoSet.toBSet).funSpace twoSet.toBSet) where
  toFun x := ⟨fun f ↦ f x, fun _ _ hfg ↦ hfg x⟩
  map_eqv' := fun _ _ hxy f ↦ f.map_eqv hxy

/-- Total strongly extensional function space `StrExtFun(X, Y)` as a `SetIneq`. -/
abbrev StrExtMap.funSetIneq (X : SetIneq.{u}) (Y : SetIneq.{v}) : SetIneq.{max u v} :=
  ⟨⟨StrExtMap X Y, StrExtMap.setoid X Y⟩, fun f g ↦ ∃ x : X, Y.ineq (f x) (g x),
   fun _ _ he ⟨x, hx⟩ ↦ Y.ineq_irrefl_eqv (he x) hx, fun _ _ ⟨x, hx⟩ ↦ ⟨x, Y.ineq_symm hx⟩⟩

/-- Restricted to strongly extensional total functions, the total Boolean Gelfand transform is
strongly extensional. -/
def totalStrExtGelfand (X : SetIneq.{u}) :
    StrExtMap X (StrExtMap.funSetIneq (StrExtMap.funSetIneq X twoSet.toSetIneq)
      twoSet.toSetIneq) :=
  ⟨⟨fun x ↦ ⟨⟨fun f ↦ f x, fun _ _ hfg ↦ hfg x⟩, fun _ _ hne ↦ ⟨x, hne⟩⟩,
    fun _ _ hxy f ↦ f.map_eqv hxy⟩, fun _ _ ⟨f, hne⟩ ↦ f.str_ext hne⟩

/-- Evaluation domain `𝑿^⊛_x := {𝒇 ∈ 𝑿^⊛ | x ∈ dom(𝒇)}` at `x ∈ X`. -/
def evalDom (X : SetExtIneq.{u}) (x : X) : ExtSet (strExtBoolDualSetExtIneq X).toBSet :=
  ⟨fun f ↦ x ∈ f.dom, fun _ _ hfg hxf ↦ hfg.1.1 hxf⟩

@[simp] theorem mem_evalDom (X : SetExtIneq.{u}) (x : X) (f : StrExtBoolDual X.toSetIneq) :
    f ∈ evalDom X x ↔ x ∈ f.dom := Iff.rfl

/-- Evaluation functional `x̂ = (𝑿^⊛_x, 𝒇 ↦ f(x)) ∈ 𝑿^{⊛⊛}` at `x ∈ X`. -/
def partialGelfandEval (X : SetExtIneq.{u}) (x : X) : StrExtBoolBidual X where
  dom := evalDom X x
  toBMap := ⟨fun f ↦ f.1.apply x f.2, fun f g hfg ↦ hfg.1.2 x f.2 g.2⟩
  str_ext' := fun f g hne ↦ ⟨x, Or.inr (Or.inr ⟨f.2, g.2, hne⟩)⟩

/-- Point-separating complemented subset `({x}, {x}^{≠_X}) ∈ ℰ^)( (X)`. -/
def pointSepComplSet (X : SetExtIneq.{u}) (x : X) : ComplSet X.toSetIneq where
  pos := ExtSet.singleton X.toBSet x
  neg := strongCompl X (ExtSet.singleton X.toBSet x)
  disj' := fun _ hz _ hz' ↦ X.ineq_symm (hz' hz)

/-- Point-separating partial Boolean dual element `x̄ = ({x} ∪ {x}^{≠_X}, x̄) ∈ 𝑿^⊛`. -/
noncomputable def pointSepDual (X : SetExtIneq.{u}) (x : X) : StrExtBoolDual X.toSetIneq :=
  (pointSepComplSet X x).charDual

/-- Partial Gelfand transform `x ↦ x̂` from `X` to `𝑿^{⊛⊛}` as a Bishop map. -/
def partialGelfandBMap (X : SetExtIneq.{u}) : BMap X.toBSet (strExtBoolBidual X).toBSet where
  toFun := partialGelfandEval X
  map_eqv' := fun _ _ hxy ↦
    (PartialBoolDual.simEqv_iff_eqv _ _).mp fun f ↦
      ⟨fun hxf ↦ f.dom.mem_of_eqv hxy hxf,
       fun hyf ↦ f.dom.mem_of_eqv (X.eqv_symm hxy) hyf,
       fun hxf hyf ↦ f.apply_eqv hxf hyf hxy⟩

/-- The partial Gelfand transform `X → 𝑿^{⊛⊛}` is a Bishop embedding
(`x̂ =_{𝑿^{⊛⊛}} ŷ → x =_X y`). -/
theorem partialGelfandBMap_isEmbedding (X : SetExtIneq.{u}) :
    (partialGelfandBMap X).IsEmbedding := by
  intro x y hxy
  have hmem_x : pointSepDual X x ∈ evalDom X x := Or.inl (X.eqv_refl x)
  have hmem_y : pointSepDual X x ∈ evalDom X y := hxy.1.1 hmem_x
  have hval : (pointSepComplSet X x).charMap ⟨x, hmem_x⟩ =
      (pointSepComplSet X x).charMap ⟨y, hmem_y⟩ := Subtype.ext (hxy.1.2 _ hmem_x hmem_y)
  have hx1 : (pointSepComplSet X x).charMap ⟨x, hmem_x⟩ = twoOne :=
    (pointSepComplSet X x).charMap_eq_one_of_mem_pos ⟨x, hmem_x⟩ (X.eqv_refl x)
  have hy_pos : y ∈ (pointSepComplSet X x).pos :=
    ((pointSepComplSet X x).charMap_eq_one_iff ⟨y, hmem_y⟩).mp (hval.symm.trans hx1)
  exact X.eqv_symm hy_pos

end Papers.arxiv_2606_08176
