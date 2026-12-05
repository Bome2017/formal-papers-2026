module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla and Hugo Luiz Mariano,
"Relating forcing relations", arXiv:2605.26896v1 (2026-05-26), https://arxiv.org/abs/2605.26896v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2605.26896/README.md.
-/

public import PaperLib.SetTheory.Forcing.CohenCollapse
public import PaperLib.SetTheory.IteratedProperForcing.ModelWellOrder

/-!
# Poset Forcing, $\mathbb{P}$-Names, and Generic Extensions

Section 1 (first half) of Smykalla and Mariano, *Relating forcing relations* (`arXiv:2605.26896`,
dated 2026-05-26): forcing posets (including `(ℕ, ≥, 0)` and Cohen forcing `P_κ`), dense,
predense, and dense-below subsets, filters and `M`-generic filters, $\mathbb{P}$-names, the
generic valuation `nameVal` and generic extension `M[G]`, the 9-clause recursive forcing relation
`⊩*` on $\mathbb{P}$-names (and its equivalence with `ZFClass.Forces`), the Truth Lemma, and
basic properties of generic extensions (`G ∈ M[G]`, `M[G] ⊨ ZFC`, ordinal preservation, and
minimality).

## Main declarations

- `ZFPosetElem`, `instPreorderZFPosetElem`, `instOrderTopZFPosetElem`:
  preorder and top-element structure induced by `ZFSet.IsZFForcingPoset pSet leSet one`.
- `NatDualForcing`, `isZFForcingPoset_omega`, `CohenForcing`:
  Examples 1.2 and 1.3 (`(ℕ, ≥, 0)` and Cohen forcing `Add(ℵ₀, ℕ × κ, Bool)` for `ℵ₁ < κ`).
- `IsZFDense`, `IsZFPredense`, `IsZFDenseBelow`, `IsZFFilter`:
  set-theoretic forcing density, predensity, density below a condition, and filters inside `M`,
  with bridges to `Forcing.IsDense`, `Forcing.IsPredense`, `Forcing.IsDenseBelow`, and
  `Order.PFilter`.
- `IsPName`, `nameDom`, `pruneName`, `isDef_isPName`,
  `IsZFModel.pruneName_mem_and_def`, `mem_genericExtension_iff_exists_isPName`:
  $\mathbb{P}$-names, domain extraction, pruning of arbitrary names in `M`, and `M[G]`
  representation via $\mathbb{P}$-names.
- `SetFormula`, `PNameForcesEq`, `PNameForcesMem`,
  `PNameForces`, `pNameForces_iff_forces`,
  `forcingWithPosets_sound_and_complete`, `genericExtension_properties`:
  the 9-clause forcing relation on $\mathbb{P}$-names, equivalence with `ZFClass.Forces`,
  Truth Lemma (`Lemma forcingwithposetslemma`), and generic extension properties
  (`Lemma extensaoncrescemt`).

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, Section 1, L99–206):
  - `Def \ref{forcingposetdef}` (L99–101), `Ex` (L103–107), `Ex \ref{Cohenforcingdef}` (L109–113).
  - `Def` (L115–141): dense, predense, dense below `p`, filter, `P`-generic over `M`.
  - `Def \ref{Pnamesdef}` (L143–156): `P`-names `M^P`, evaluation `x_G`, generic extension `M[G]`.
  - `Def \ref{forcingestreladef}` (L159–181): 9-clause recursive forcing relation `⊩*`.
  - `Lemma \ref{forcingwithposetslemma}` (L183–192), `Lemma \ref{extensaoncrescemt}` (L195–206).
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Ordinal

/-! ### 1. Forcing Posets and Concrete Examples -/


/-- The carrier type `{p : ZFSet // p ∈ pSet}` of elements of an internal forcing poset
`(pSet, leSet, one)`. -/
@[ext]
structure ZFPosetElem (pSet : ZFSet.{u}) where
  /-- The underlying set inside `pSet`. -/
  val : ZFSet.{u}
  /-- Membership witness in `pSet`. -/
  mem : val ∈ pSet

section PosetBridge

variable {pSet leSet one : ZFSet.{u}}

/-- Preorder on `ZFPosetElem pSet` induced by `(leSet, one)` satisfying `IsZFForcingPoset`. -/
@[instance_reducible]
def instPreorderZFPosetElem (hP : IsZFForcingPoset pSet leSet one) :
    Preorder (ZFPosetElem pSet) where
  le p q := pair p.val q.val ∈ leSet
  le_refl p := hP.2.2.1 p.val p.mem
  le_trans p q r hpq hqr := hP.2.2.2.1 p.val p.mem q.val q.mem r.val r.mem hpq hqr

/-- Greatest element `⟨one, ...⟩` on `ZFPosetElem pSet` from `IsZFForcingPoset`. -/
@[instance_reducible]
def instOrderTopZFPosetElem (hP : IsZFForcingPoset pSet leSet one) :
    @OrderTop (ZFPosetElem pSet) (instPreorderZFPosetElem hP).toLE :=
  let _ : LE (ZFPosetElem pSet) := (instPreorderZFPosetElem hP).toLE
  { top := ⟨one, hP.1⟩
    le_top := fun p ↦ hP.2.2.2.2 p.val p.mem }

/-- Characterization of `≤` on `ZFPosetElem pSet`. -/
theorem zfPosetElem_le_iff (hP : IsZFForcingPoset pSet leSet one)
    {p q : ZFPosetElem pSet} :
    @LE.le (ZFPosetElem pSet) (instPreorderZFPosetElem hP).toLE p q ↔
      pair p.val q.val ∈ leSet :=
  Iff.rfl

/-- Order relation for `(ω, ≥, 0)` inside `ZFSet`. -/
noncomputable def omegaDualLe : ZFSet.{u} :=
  (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet).sep fun z ↦
    ∃ n m : Ordinal.{u}, m ≤ n ∧ z = pair n.toZFSet m.toZFSet

/-- `(ω, ≥, 0)` as an internal set-theoretic forcing poset `IsZFForcingPoset`. -/
theorem isZFForcingPoset_omega :
    IsZFForcingPoset Ordinal.omega0.toZFSet omegaDualLe (0 : Ordinal.{u}).toZFSet := by
  refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos, ZFSet.sep_subset, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hp
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hp⟩, n, n, le_rfl, rfl⟩
  · intro p hp q hq r hr hpq hqr
    obtain ⟨_, n₁, m₁, h1, e1⟩ := ZFSet.mem_sep.mp hpq
    obtain ⟨_, n₂, m₂, h2, e2⟩ := ZFSet.mem_sep.mp hqr
    obtain ⟨rfl, rfl⟩ := pair_injective e1
    obtain ⟨hm, rfl⟩ := pair_injective e2
    have hmn : m₁ = n₂ := Ordinal.toZFSet_injective hm
    subst hmn
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hr⟩, n₁, m₂, h2.trans h1, rfl⟩
  · intro p hp
    obtain ⟨n, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hp
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hp, Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos⟩,
      n, 0, (bot_le : (0 : Ordinal.{u}) ≤ n), rfl⟩

end PosetBridge



/-- Example 1.2: The natural numbers with the reverse inequality `(ℕ, ≥, 0)` form a forcing
preorder with greatest element `OrderDual.toDual 0`. -/
abbrev NatDualForcing : Type := ℕᵒᵈ

/-- Verification that `NatDualForcing` has greatest element `0` (`OrderDual.toDual 0`). -/
@[simp]
theorem natDualForcing_top : (⊤ : NatDualForcing) = OrderDual.toDual 0 := rfl

/-- Example 1.3 (`Cohenforcingdef`): Cohen forcing `P_κ` consisting of finite partial functions
`ω × κ →. 2` ordered by reverse inclusion (`f ≤ g ↔ g ⊆ f`), for any cardinal `κ > ℵ₁`. -/
abbrev CohenForcing (κ : Cardinal.{u}) : Type u :=
  AddPoset ℵ₀ (ℕ × κ.ord.ToType) Bool

section CohenForcing

variable (κ : Cardinal.{u})

/-- Reverse-inclusion characterization of `≤` in `CohenForcing κ`. -/
theorem cohenForcing_le_iff {f g : CohenForcing κ} :
    f ≤ g ↔ g.toPFun.Dom ⊆ f.toPFun.Dom ∧
      ∀ x (hg : x ∈ g.toPFun.Dom) (hf : x ∈ f.toPFun.Dom),
        f.toPFun.fn x hf = g.toPFun.fn x hg :=
  AddPoset.le_iff_dom_subset_and_fn_eq

/-- For every cardinal `κ > ℵ₁`, `CohenForcing κ` is a separative forcing poset satisfying
the countable chain condition, with domain cardinality `κ`. -/
theorem cohenForcing_properties (hκ : (Cardinal.aleph 1 : Cardinal.{u}) < κ) :
    IsSeparative (CohenForcing κ) ∧ HasCCC (CohenForcing κ) ∧
      #(ℕ × κ.ord.ToType) = κ := by
  refine ⟨isSeparative_addPoset le_rfl,
    instHasCCCAddPosetAleph0, ?_⟩
  simp only [Cardinal.mk_prod, Cardinal.mk_denumerable, Cardinal.mk_toType, Cardinal.card_ord,
    Cardinal.lift_aleph0, Cardinal.lift_uzero]
  have hinf : ℵ₀ ≤ κ := (Cardinal.aleph0_le_aleph 1).trans hκ.le
  exact Cardinal.aleph0_mul_eq hinf

end CohenForcing


/-! ### 2. Density, Predensity, Filters, and Genericity Inside `M` -/


section ZFDensity

variable (pSet leSet one : ZFSet.{u})

/-- Set-theoretic density of `D ⊆ pSet` in `(pSet, leSet)` (Definition 1.4). -/
def IsZFDense (D : ZFSet.{u}) : Prop :=
  D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet

/-- Set-theoretic compatibility of `p, q ∈ pSet` in `(pSet, leSet)`. -/
def IsZFCompat (p q : ZFSet.{u}) : Prop :=
  ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet

/-- Set-theoretic predensity of `D ⊆ pSet` in `(pSet, leSet)` (Definition 1.5). -/
def IsZFPredense (D : ZFSet.{u}) : Prop :=
  D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, IsZFCompat pSet leSet p d

/-- Set-theoretic density of `D ⊆ pSet` below `p ∈ pSet` (Definition 1.6). -/
def IsZFDenseBelow (p D : ZFSet.{u}) : Prop :=
  D ⊆ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ∃ d ∈ D, ZFSet.pair d q ∈ leSet

/-- Set-theoretic filter on `(pSet, leSet, one)` (Definition 1.7). -/
def IsZFFilter (G : Set ZFSet.{u}) : Prop :=
  (∀ p ∈ G, p ∈ pSet) ∧
  one ∈ G ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) ∧
  (∀ p ∈ pSet, ∀ q ∈ G, ZFSet.pair q p ∈ leSet → p ∈ G)

variable {pSet leSet one}

/-- Bridge: `IsZFDense` coincides with `Forcing.IsDense` on `ZFPosetElem pSet`. -/
theorem isZFDense_iff_forcingIsDense (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {D : ZFSet.{u}} (hDsub : D ⊆ pSet) :
    IsZFDense pSet leSet D ↔
      @Forcing.IsDense (ZFPosetElem pSet) (instPreorderZFPosetElem hP)
        {p : ZFPosetElem pSet | p.val ∈ D} := by
  let _ : Preorder (ZFPosetElem pSet) := instPreorderZFPosetElem hP
  refine ⟨fun ⟨_, hd⟩ p ↦ ?_, fun hd ↦ ⟨hDsub, fun p hp ↦ ?_⟩⟩
  · obtain ⟨d, hdD, hdp⟩ := hd p.val p.mem
    exact ⟨⟨d, hDsub hdD⟩, hdp, hdD⟩
  · obtain ⟨d, hdp, hdD⟩ := hd ⟨p, hp⟩
    exact ⟨d.val, hdD, hdp⟩

/-- Bridge: `IsZFPredense` coincides with `Forcing.IsPredense` on `ZFPosetElem pSet`. -/
theorem isZFPredense_iff_forcingIsPredense (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {D : ZFSet.{u}} (hDsub : D ⊆ pSet) :
    IsZFPredense pSet leSet D ↔
      @Forcing.IsPredense (ZFPosetElem pSet) (instPreorderZFPosetElem hP)
        {p : ZFPosetElem pSet | p.val ∈ D} := by
  let _ : Preorder (ZFPosetElem pSet) := instPreorderZFPosetElem hP
  refine ⟨fun ⟨_, hp⟩ p ↦ ?_, fun hp ↦ ⟨hDsub, fun p hpm ↦ ?_⟩⟩
  · obtain ⟨d, hdD, r, hr, hrp, hrd⟩ := hp p.val p.mem
    exact ⟨⟨d, hDsub hdD⟩, hdD, ⟨r, hr⟩, hrp, hrd⟩
  · obtain ⟨d, hdD, r, hrp, hrd⟩ := hp ⟨p, hpm⟩
    exact ⟨d.val, hdD, r.val, r.mem, hrp, hrd⟩

/-- Bridge: `IsZFDenseBelow` coincides with `Forcing.IsDenseBelow` on `ZFPosetElem pSet`.
-/
theorem isZFDenseBelow_iff_forcingIsDenseBelow (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {p : ZFPosetElem pSet} {D : ZFSet.{u}} (hDsub : D ⊆ pSet) :
    IsZFDenseBelow pSet leSet p.val D ↔
      @Forcing.IsDenseBelow (ZFPosetElem pSet) (instPreorderZFPosetElem hP) p
        {q : ZFPosetElem pSet | q.val ∈ D} := by
  let _ : Preorder (ZFPosetElem pSet) := instPreorderZFPosetElem hP
  refine ⟨fun ⟨_, hd⟩ q hqp ↦ ?_, fun hd ↦ ⟨hDsub, fun q hq hqp ↦ ?_⟩⟩
  · obtain ⟨d, hdD, hdq⟩ := hd q.val q.mem hqp
    exact ⟨⟨d, hDsub hdD⟩, hdq, hdD⟩
  · obtain ⟨d, hdq, hdD⟩ := hd ⟨q, hq⟩ hqp
    exact ⟨d.val, hdD, hdq⟩

/-- Unpacking characterization of `ZFClass.IsGenericFilter` matching Definition 1.8. -/
theorem isGenericFilter_iff_paper {M : ZFClass.{u}} {G : Set ZFSet.{u}} :
    M.IsGenericFilter pSet leSet one G ↔
      IsZFFilter pSet leSet one G ∧
      ∀ D ∈ M, IsZFDense pSet leSet D → ∃ d ∈ G, d ∈ D := by
  constructor
  · rintro ⟨hsub, hone, hup, hdir, hgen⟩
    refine ⟨⟨hsub, hone, hdir, fun p hp q hq hqp ↦ hup q hq p hp hqp⟩, fun D hDM hD ↦ ?_⟩
    exact hgen D hDM hD.1 hD.2
  · rintro ⟨⟨hsub, hone, hdir, hup⟩, hgen⟩
    exact ⟨hsub, hone, fun p hp q hq hqp ↦ hup q hq p hp hqp, hdir,
      fun D hDM hDsub hD ↦ hgen D hDM ⟨hDsub, hD⟩⟩

/-- Every `IsZFFilter` corresponds bijectively to an `Order.PFilter` on `ZFPosetElem pSet`.
-/
theorem isZFFilter_iff_pfilter (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {G : Set ZFSet.{u}} (hGsub : ∀ p ∈ G, p ∈ pSet) :
    IsZFFilter pSet leSet one G ↔
      ∃ F : @Order.PFilter (ZFPosetElem pSet) (instPreorderZFPosetElem hP),
        ∀ p : ZFPosetElem pSet, p ∈ F ↔ p.val ∈ G := by
  let _ : Preorder (ZFPosetElem pSet) := instPreorderZFPosetElem hP
  constructor
  · rintro ⟨_, hone, hdir, hup⟩
    refine ⟨(@Order.IsPFilter.of_def (ZFPosetElem pSet) _
        {p : ZFPosetElem pSet | p.val ∈ G}
        ⟨⟨one, hP.1⟩, hone⟩
        (fun x hx y hy ↦ by
          obtain ⟨r, hrG, hrp, hrq⟩ := hdir x.val hx y.val hy
          exact ⟨⟨r, hGsub r hrG⟩, hrG, hrp, hrq⟩)
        (fun {x y} hxy hx ↦ hup y.val y.mem x.val hx hxy)).toPFilter,
      fun _ ↦ Iff.rfl⟩
  · rintro ⟨F, hFG⟩
    refine ⟨hGsub, (hFG ⟨one, hP.1⟩).mp (F.mem_of_le (hP.2.2.2.2 F.nonempty.some.val
        F.nonempty.some.mem) F.nonempty.some_mem),
      fun p hp q hq ↦ ?_, fun p hp q hq hqp ↦ ?_⟩
    · obtain ⟨r, hrF, hrp, hrq⟩ := F.directed ⟨p, hGsub p hp⟩ ((hFG _).mpr hp)
        ⟨q, hGsub q hq⟩ ((hFG _).mpr hq)
      exact ⟨r.val, (hFG r).mp hrF, hrp, hrq⟩
    · exact (hFG ⟨p, hp⟩).mp (F.mem_of_le hqp ((hFG ⟨q, hGsub q hq⟩).mpr hq))

end ZFDensity


/-! ### 3. $\mathbb{P}$-Names, Domain Extraction, Pruning, and Generic Extensions -/


/-- Domain projection `dom(τ) = {σ | ∃ p, ⟨σ, p⟩ ∈ τ}` of a forcing name. -/
noncomputable def nameDom (τ : ZFSet.{u}) : ZFSet.{u} :=
  τ.sUnion.sUnion.sep fun σ ↦ ∃ p, pair σ p ∈ τ

/-- Membership characterization for `nameDom`. -/
@[simp, grind =]
theorem mem_nameDom_iff {τ σ : ZFSet.{u}} :
    σ ∈ nameDom τ ↔ ∃ p, pair σ p ∈ τ := by
  rw [nameDom, mem_sep]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨p, hp⟩ ↦ ⟨?_, p, hp⟩⟩
  exact mem_sUnion.mpr ⟨{σ}, mem_sUnion.mpr ⟨pair σ p, hp, mem_insert _ _⟩,
    mem_singleton.mpr rfl⟩

/-- Every element of `nameDom τ` has strictly smaller von Neumann rank than `τ`. -/
theorem rank_lt_of_mem_nameDom {σ τ : ZFSet.{u}} (h : σ ∈ nameDom τ) : σ.rank < τ.rank :=
  let ⟨_, hp⟩ := mem_nameDom_iff.mp h
  rank_lt_of_pair_mem hp

/-- Recursive predicate `IsPName pSet τ`: `τ` is a `pSet`-name iff every element of `τ`
is an ordered pair `(σ, p)` where `σ` is a `pSet`-name and `p ∈ pSet` (Definition 1.9). -/
def IsPName (pSet : ZFSet.{u}) : ZFSet.{u} → Prop :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ∀ z (hz : z ∈ τ), ∃ σ p : ZFSet.{u}, ∃ h : pair σ p = z,
      p ∈ pSet ∧ ih σ (rank_lt_of_pair_mem (h.symm ▸ hz))

/-- Unfolding characterization of `IsPName`. -/
theorem isPName_iff {pSet τ : ZFSet.{u}} :
    IsPName pSet τ ↔ ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, z = pair σ p ∧ p ∈ pSet ∧ IsPName pSet σ := by
  conv_lhs => rw [IsPName, WellFounded.fix_eq]
  refine forall₂_congr fun z hz ↦ ?_
  constructor
  · rintro ⟨σ, p, rfl, hp, hσ⟩
    exact ⟨σ, p, rfl, hp, hσ⟩
  · rintro ⟨σ, p, rfl, hp, hσ⟩
    exact ⟨σ, p, rfl, hp, hσ⟩

/-- Every canonical check-name `checkName one x` is a `pSet`-name whenever `one ∈ pSet`. -/
theorem checkName_isPName {pSet one : ZFSet.{u}} (hone : one ∈ pSet) (x : ZFSet.{u}) :
    IsPName pSet (checkName one x) := by
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    rw [isPName_iff]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_checkName_iff.mp hz
    exact ⟨checkName one y, one, rfl, hone, ih y (rank_lt_of_mem hy)⟩

/-- Pruning recursion mapping any set `τ` to a `pSet`-name by discarding pairs whose second
coordinate is not in `pSet` and recursively pruning first coordinates. -/
noncomputable def pruneName (pSet : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ sp : ZFSet.{u} × ZFSet.{u}, sp.2 ∈ pSet ∧ pair sp.1 sp.2 = z.1 then
        {pair (ih (Classical.choose h).1
          (rank_lt_of_pair_mem ((Classical.choose_spec h).2 ▸ z.2)))
          (Classical.choose h).2}
      else ∅

/-- Membership characterization for `pruneName`. -/
theorem mem_pruneName_iff {pSet τ w : ZFSet.{u}} :
    w ∈ pruneName pSet τ ↔
      ∃ σ : ZFSet.{u}, ∃ p ∈ pSet, pair σ p ∈ τ ∧ pair (pruneName pSet σ) p = w := by
  classical
  conv_lhs => rw [pruneName, WellFounded.fix_eq]
  simp only [mem_iUnion]
  refine ⟨fun ⟨⟨z, hz⟩, hw⟩ ↦ ?_, fun ⟨σ, p, hp, hmem, hw⟩ ↦ ?_⟩
  · split_ifs at hw with h
    · have hs := Classical.choose_spec h
      exact ⟨(Classical.choose h).1, (Classical.choose h).2, hs.1, hs.2.symm ▸ hz,
        (mem_singleton.mp hw).symm⟩
    · exact (notMem_empty _ hw).elim
  · refine ⟨⟨pair σ p, hmem⟩, ?_⟩
    have hex : ∃ sp : ZFSet.{u} × ZFSet.{u}, sp.2 ∈ pSet ∧ pair sp.1 sp.2 = pair σ p :=
      ⟨(σ, p), hp, rfl⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have hsp := pair_injective (Classical.choose_spec hex).2
    change w = pair (pruneName pSet (Classical.choose hex).1) (Classical.choose hex).2
    rw [hsp.1, hsp.2, hw]

/-- `pruneName pSet τ` is always a `pSet`-name. -/
theorem pruneName_isPName (pSet τ : ZFSet.{u}) : IsPName pSet (pruneName pSet τ) := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isPName_iff]
    intro z hz
    obtain ⟨σ, p, hp, hmem, rfl⟩ := mem_pruneName_iff.mp hz
    exact ⟨pruneName pSet σ, p, rfl, hp, ih σ (rank_lt_of_pair_mem hmem)⟩

/-- Pruning acts as the identity on sets that are already `pSet`-names. -/
theorem pruneName_eq_self {pSet τ : ZFSet.{u}} (hτ : IsPName pSet τ) :
    pruneName pSet τ = τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isPName_iff] at hτ
    ext z
    rw [mem_pruneName_iff]
    refine ⟨fun ⟨σ, p, _, hmem, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨σ', p', heq, _, hσ'⟩ := hτ (pair σ p) hmem
      obtain ⟨rfl, rfl⟩ := pair_injective heq
      rw [← hw, ih σ (rank_lt_of_pair_mem hmem) hσ']
      exact hmem
    · obtain ⟨σ, p, heq, hp, hσ⟩ := hτ z hz
      exact ⟨σ, p, hp, heq ▸ hz, heq ▸ congrArg (fun a ↦ pair a p)
        (ih σ (rank_lt_of_pair_mem (heq ▸ hz)) hσ)⟩

/-- Evaluating `pruneName pSet τ` yields the exact same generic valuation as `τ` whenever
`G ⊆ pSet`. -/
theorem nameVal_pruneName {G : Set ZFSet.{u}} {pSet : ZFSet.{u}} (hGsub : ∀ p ∈ G, p ∈ pSet)
    (τ : ZFSet.{u}) : nameVal G (pruneName pSet τ) = nameVal G τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    ext y
    rw [mem_nameVal_iff, mem_nameVal_iff]
    constructor
    · rintro ⟨σ', p, hpG, hmem, hval⟩
      obtain ⟨σ, q, _, hσq, heq⟩ := mem_pruneName_iff.mp hmem
      obtain ⟨h1, h2⟩ := pair_injective heq
      exact ⟨σ, q, h2 ▸ hpG, hσq, by rw [← hval, ← h1, ih σ (rank_lt_of_pair_mem hσq)]⟩
    · rintro ⟨σ, p, hpG, hσp, rfl⟩
      exact ⟨pruneName pSet σ, p, hpG,
        mem_pruneName_iff.mpr ⟨σ, p, hGsub p hpG, hσp, rfl⟩,
        ih σ (rank_lt_of_pair_mem hσp)⟩

/-- Every condition `p ∈ pSet` forces `τ = pruneName pSet τ` (without requiring generic filters).
-/
theorem forcesEq_pruneName {pSet leSet one : ZFSet.{u}} (hP : IsZFForcingPoset pSet leSet one)
    {p : ZFSet.{u}} (hp : p ∈ pSet) (τ : ZFSet.{u}) :
    ForcesEq pSet leSet p τ (pruneName pSet τ) := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p with
  | h τ ih =>
    refine forcesEq_iff.mpr ⟨hp, fun σ s hσ q hq _ hqs ↦ ?_, fun π t hπ q hq _ hqt ↦ ?_⟩
    · have hs : s ∈ pSet := (pair_mem_prod.mp (hP.2.1 hqs)).2
      exact ⟨q, hq, hP.2.2.1 q hq, pruneName pSet σ, s,
        mem_pruneName_iff.mpr ⟨σ, s, hs, hσ, rfl⟩, hqs,
        ih σ (rank_lt_of_pair_mem hσ) hq⟩
    · obtain ⟨σ, s, _, hσs, heq⟩ := mem_pruneName_iff.mp hπ
      obtain ⟨rfl, rfl⟩ := pair_injective heq
      exact ⟨q, hq, hP.2.2.1 q hq, σ, s, hσs, hqt,
        ih σ (rank_lt_of_pair_mem hσs) hq⟩



private def IsPNameTable (pSet T E : ZFSet.{u}) : Prop :=
  T.IsTransitive ∧ E ⊆ T ∧
  ∀ x ∈ T, x ∈ E ↔ ∀ z ∈ x, ∃ σ p, z = ZFSet.pair σ p ∧ p ∈ pSet ∧ σ ∈ E

private lemma isPNameTable_sound {pSet T E : ZFSet.{u}} (htab : IsPNameTable pSet T E) :
    ∀ x ∈ T, x ∈ E ↔ IsPName pSet x := by
  intro x
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    intro hx
    rw [htab.2.2 x hx, isPName_iff]
    refine forall₂_congr fun z hz ↦
      exists_congr fun σ ↦ exists_congr fun p ↦ and_congr_right fun heq ↦
      and_congr_right fun _ ↦ ?_
    exact ih σ (ZFSet.rank_lt_of_pair_mem (heq ▸ hz))
      (ZFClass.pair_left_mem_of_isTransitive htab.1 (htab.1.mem_trans (heq ▸ hz) hx))

/-- Uniform definability of `IsPName pSet x` in any transitive ZF model `M`. -/
theorem isDef_isPName {M : ZFClass.{u}} (hM : M.IsZFModel) {pSet : ZFSet.{u}} (hpM : pSet ∈ M) :
    IsDef M 1 (fun xs ↦ IsPName pSet (xs 0).1) := by
  let htr := hM.isTransitiveClass
  have hdPair := zfDef_isPair.toIsDef hM
  have hdStep : IsDef M 2 (fun xs ↦
      ∀ z ∈ (xs 1).1, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ (xs 0).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h z hz ↦ h z.1 hz,
        fun h z hz ↦ h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩ hz⟩) <|
      IsDef.all ((IsDef.of_mem 0 2).imp (IsDef.ex (IsDef.ex <|
        (hdPair.relabel ![1, 0, 2]).and ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and
          (IsDef.of_mem 1 3)))))
  have hdTab : IsDef M 2 (fun xs ↦ IsPNameTable pSet (xs 0).1 (xs 1).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [IsPNameTable, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h x hx ↦ (h x.1 hx).trans (forall₂_congr fun z hzx ↦ ?_),
         fun h x hx ↦ (h ⟨x, htr.mem_of_mem (xs 0).2 hx⟩ hx).trans
           (forall₂_congr fun z hzx ↦ ?_)⟩
      · constructor
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem x.2 (hz ▸ hzx))⟩,
            ⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem x.2 (hz ▸ hzx))⟩, hz, hp, hσ⟩
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨σ.1, p.1, hz, hp, hσ⟩
      · constructor
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨σ.1, p.1, hz, hp, hσ⟩
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨⟨σ, pair_left_mem_of_isTransitive htr
              (htr.mem_of_mem (htr.mem_of_mem (xs 0).2 hx) (hz ▸ hzx))⟩,
            ⟨p, pair_right_mem_of_isTransitive htr
              (htr.mem_of_mem (htr.mem_of_mem (xs 0).2 hx) (hz ▸ hzx))⟩, hz, hp, hσ⟩) <|
      (zfDef_isTrans.toIsDef hM).relabel ![0] |>.and <|
      ((zfDef_sub.toIsDef hM).relabel ![1, 0]).and <|
      IsDef.all ((IsDef.of_mem 0 1).imp ((IsDef.of_mem 0 2).iff (hdStep.relabel ![2, 0])))
  refine IsDef.congr (fun xs ↦ ?_)
    (IsDef.ex (IsDef.ex ((IsDef.of_mem 2 1).and ((hdTab.relabel ![1, 0]).and (IsDef.of_mem 2 0)))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro hpn
    let T := (insert (xs 0).1 (xs 0).1.transitiveClosure)
    have hTM : T ∈ M := (hM.insert_transitiveClosure_mem (xs 0).2).1
    have hTtr : T.IsTransitive := isTransitive_insert_tc (xs 0).1
    let Pow := T.powerset.sep (· ∈ M)
    have hPowM : Pow ∈ M := hM.satisfiesPowerset T hTM
    let Closed (X : ZFSet.{u}) : Prop :=
      ∀ x ∈ T, (∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ X) → x ∈ X
    let 𝒞 := Pow.sep Closed
    have h𝒞M : 𝒞 ∈ M :=
      (IsDef.all_mem htr ⟨T, hTM⟩ ((hdStep.relabel ![1, 0]).imp (IsDef.of_mem 0 1))).sep_mem
        htr hM.satisfiesComprehension hPowM
    let E₀ := T.sep fun x ↦ ∀ X ∈ 𝒞, x ∈ X
    have hE₀M : E₀ ∈ M :=
      (IsDef.all_mem htr ⟨𝒞, h𝒞M⟩ (IsDef.of_mem 1 0)).sep_mem htr hM.satisfiesComprehension hTM
    let ΦE₀ := T.sep fun x ↦
      ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ E₀
    have hΦM : ΦE₀ ∈ M :=
      (IsDef.sep_mem htr hM.satisfiesComprehension hTM
        (P := fun x : ZFSet.{u} ↦
          ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ E₀)
        ((hdStep.fix ⟨E₀, hE₀M⟩).congr fun _ ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val]))
    have hstep_mono : ∀ {A B : ZFSet.{u}}, A ⊆ B → ∀ x : ZFSet.{u},
        (∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ A) →
        (∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ B) :=
      fun hAB _ h z hz ↦ let ⟨σ, p, heq, hp, hσ⟩ := h z hz; ⟨σ, p, heq, hp, hAB hσ⟩
    have hΦsub : ΦE₀ ⊆ E₀ := fun x hx ↦ by
      obtain ⟨hxT, hst⟩ := ZFSet.mem_sep.mp hx
      refine ZFSet.mem_sep.mpr ⟨hxT, fun X hX ↦ ?_⟩
      have hEX : E₀ ⊆ X := fun y hy ↦ (ZFSet.mem_sep.mp hy).2 X hX
      exact (ZFSet.mem_sep.mp hX).2 x hxT (hstep_mono hEX x hst)
    have hΦ𝒞 : ΦE₀ ∈ 𝒞 := ZFSet.mem_sep.mpr
      ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hΦM⟩,
        fun x hxT hst ↦ ZFSet.mem_sep.mpr ⟨hxT, hstep_mono hΦsub x hst⟩⟩
    have hE₀sub : E₀ ⊆ ΦE₀ := fun x hx ↦ (ZFSet.mem_sep.mp hx).2 ΦE₀ hΦ𝒞
    have htab : IsPNameTable pSet T E₀ := ⟨hTtr, ZFSet.sep_subset, fun x hxT ↦ by
      constructor
      · intro hxE z hz
        obtain ⟨σ, p, heq, hp, hσ⟩ := (ZFSet.mem_sep.mp (hE₀sub hxE)).2 z hz
        exact ⟨σ.1, p.1, heq, hp, hσ⟩
      · intro hst
        refine hΦsub (ZFSet.mem_sep.mpr ⟨hxT, fun z hz ↦ ?_⟩)
        obtain ⟨σ, p, heq, hp, hσ⟩ := hst z hz
        have hσM := pair_left_mem_of_isTransitive htr
          (htr.mem_of_mem (htr.mem_of_mem hTM hxT) (heq ▸ hz))
        have hpM' := pair_right_mem_of_isTransitive htr
          (htr.mem_of_mem (htr.mem_of_mem hTM hxT) (heq ▸ hz))
        exact ⟨⟨σ, hσM⟩, ⟨p, hpM'⟩, heq, hp, hσ⟩⟩
    have hxT : (xs 0).1 ∈ T := ZFSet.mem_insert_iff.mpr (.inl rfl)
    exact ⟨⟨T, hTM⟩, ⟨E₀, hE₀M⟩, hxT, htab, (isPNameTable_sound htab _ hxT).mpr hpn⟩
  · rintro ⟨E, T, hxT, htab, hxE⟩
    exact (isPNameTable_sound htab _ hxT).mp hxE

/-- Internal membership and definability of `pruneName pSet τ` in any transitive ZF model
`M` containing `pSet`. -/
theorem IsZFModel.pruneName_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) :
    (∀ τ ∈ M, pruneName pSet τ ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = pruneName pSet (xs 0).1) := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g w ↦
    ∃ σ p σ' : ZFSet.{u}, ZFSet.pair σ p ∈ u ∧ p ∈ pSet ∧
      ZFSet.pair σ σ' ∈ g ∧ w = ZFSet.pair σ' p
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPM := zfDef_pairMem.toIsDef hM
  have hQdef : IsDef M 3 fun xs ↦ Q (xs 0).1 (xs 1).1 (xs 2).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [Q, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨σ, p, σ', hσp, hpP, hpair, hw⟩
        exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσp)⟩,
          ⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσp)⟩,
          ⟨σ', pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hpair)⟩,
          hσp, hpP, hpair, hw⟩
      · rintro ⟨σ, p, σ', hσp, hpP, hpair, hw⟩
        exact ⟨σ.1, p.1, σ'.1, hσp, hpP, hpair, hw⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPM.relabel ![2, 1, 3]).and <|
      (IsDef.of_mem_const 1 ⟨pSet, hpM⟩).and <|
      (hdPM.relabel ![2, 0, 4]).and (hdPair.relabel ![0, 1, 5])))
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion.prod pSet
  have hBmem : ∀ g ∈ M, B g ∈ M := fun g hg ↦
    hrud.prod_mem (hrud.sUnion_mem (hrud.sUnion_mem hg)) hpM
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hbound : ∀ u g w, Q u g w → w ∈ B g := fun _ _ _ ⟨_, p, σ', _, hpP, hpair, hw⟩ ↦
    hw ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hpP⟩
  have hrecEq : ∀ τ : ZFSet.{u}, wfRecStep step τ = pruneName pSet τ := fun τ ↦ by
    induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h τ ih =>
      rw [wfRecStep_eq]; ext w; rw [mem_pruneName_iff]
      simp only [step, Q, B, ZFSet.mem_sep]
      constructor
      · rintro ⟨_, σ, p, σ', hσp, hpP, hpair, rfl⟩
        obtain ⟨⟨y, hy⟩, heq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp heq)
        have hσ'eq : σ' = wfRecStep step y := h2
        have hy_eq : wfRecStep step y = pruneName pSet y :=
          ih y (ZFSet.rank_lt_of_pair_mem (h1 ▸ hσp))
        exact ⟨σ, p, hpP, hσp, by rw [hσ'eq, hy_eq, h1]⟩
      · rintro ⟨σ, p, hpP, hσp, rfl⟩
        have hσtc : σ ∈ τ.transitiveClosure :=
          (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_singleton.mpr rfl) <|
            (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_insert _ _)
              (ZFSet.subset_transitiveClosure τ hσp)
        have hpair : ZFSet.pair σ (pruneName pSet σ) ∈ ZFSet.iUnion
            (fun y : τ.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}) :=
          ZFSet.mem_iUnion.mpr ⟨⟨σ, hσtc⟩,
            ZFSet.mem_singleton.mpr (by rw [ih σ (ZFSet.rank_lt_of_pair_mem hσp)])⟩
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hpP⟩,
          σ, p, pruneName pSet σ, hσp, hpP, hpair, rfl⟩
  have hstepMem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M := fun u hu g hg ↦
    ((hQdef.fix ⟨u, hu⟩).fix ⟨g, hg⟩).sep_mem htr hM.satisfiesComprehension (hBmem g hg)
  have hstepDef : IsDef M 3 fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1 :=
    ((htr.isDef_eq_of_mem_iff
      (f := fun ps : Fin 2 → M ↦ (B (ps 1).1).sep (Q (ps 0).1 (ps 1).1))
      (fun ps ↦ hstepMem _ (ps 0).2 _ (ps 1).2)
      (Q := fun ps z ↦ Q (ps 0).1 (ps 1).1 z)
      (hQdef.relabel ![1, 2, 0])
      (fun ps z ↦ ⟨fun h ↦ (ZFSet.mem_sep.mp h).2,
        fun h ↦ ZFSet.mem_sep.mpr ⟨hbound _ _ _ h, h⟩⟩)).relabel ![2, 0, 1])
  obtain ⟨hmem, hdef⟩ := hM.wfRecStep_mem_and_def hstepMem hstepDef
  exact ⟨fun τ hτ ↦ hrecEq τ ▸ hmem τ hτ, hdef.congr fun _ ↦ by rw [hrecEq]⟩

/-- Generic extension `M[G]` (Definition 1.11) coincides with `{val_G(ẋ) | ẋ ∈ M^P}` for any
filter `G ⊆ pSet`. -/
theorem mem_genericExtension_iff_exists_isPName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) {G : Set ZFSet.{u}} (hGsub : ∀ p ∈ G, p ∈ pSet)
    {y : ZFSet.{u}} :
    y ∈ M.genericExtension G ↔ ∃ τ ∈ M, IsPName pSet τ ∧ ZFSet.nameVal G τ = y := by
  rw [mem_genericExtension_iff]
  refine ⟨fun ⟨τ, hτM, hval⟩ ↦ ?_, fun ⟨τ, hτM, _, hval⟩ ↦ ⟨τ, hτM, hval⟩⟩
  exact ⟨pruneName pSet τ, (IsZFModel.pruneName_mem_and_def hM hpM).1 τ hτM,
    pruneName_isPName pSet τ, (nameVal_pruneName hGsub τ).trans hval⟩


/-! ### 4. The 9-Clause Recursive Forcing Relation `⊩*` on $\mathbb{P}$-Names and Truth Lemma -/


/-- Syntactic first-order set formulas in `n` free variables with explicit connectives
`¬, ∧, ∨, →, ↔, ∀, ∃`, matching Definition 1.13 (`forcingestreladef`) and Definition 1.15
(`Booleanvaluedmodeldef`). -/
inductive SetFormula : ℕ → Type where
  | falsum {n} : SetFormula n
  | equal {n} (i j : Fin n) : SetFormula n
  | mem {n} (i j : Fin n) : SetFormula n
  | not {n} (φ : SetFormula n) : SetFormula n
  | and {n} (φ ψ : SetFormula n) : SetFormula n
  | or {n} (φ ψ : SetFormula n) : SetFormula n
  | imp {n} (φ ψ : SetFormula n) : SetFormula n
  | iff {n} (φ ψ : SetFormula n) : SetFormula n
  | all {n} (φ : SetFormula (n + 1)) : SetFormula n
  | ex {n} (φ : SetFormula (n + 1)) : SetFormula n

namespace SetFormula

/-- Translate `SetFormula n` into Mathlib's `Language.set.BoundedFormula Empty n`. -/
def toBoundedFormula : ∀ {n : ℕ}, SetFormula n → Language.set.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal i j => (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j))
  | _, .mem i j => (Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j))
  | _, .not φ => (toBoundedFormula φ).not
  | _, .and φ ψ => (toBoundedFormula φ) ⊓ (toBoundedFormula ψ)
  | _, .or φ ψ => (toBoundedFormula φ) ⊔ (toBoundedFormula ψ)
  | _, .imp φ ψ => (toBoundedFormula φ).imp (toBoundedFormula ψ)
  | _, .iff φ ψ => (toBoundedFormula φ).iff (toBoundedFormula ψ)
  | _, .all φ => (toBoundedFormula φ).all
  | _, .ex φ => (toBoundedFormula φ).ex

/-- Tarski realization of `SetFormula n` in a transitive class `N : ZFClass.{u}`. -/
def Realize (N : ZFClass.{u}) : ∀ {n : ℕ}, SetFormula n → (Fin n → N) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, xs => (xs i).1 = (xs j).1
  | _, .mem i j, xs => (xs i).1 ∈ (xs j).1
  | _, .not φ, xs => ¬ Realize N φ xs
  | _, .and φ ψ, xs => Realize N φ xs ∧ Realize N ψ xs
  | _, .or φ ψ, xs => Realize N φ xs ∨ Realize N ψ xs
  | _, .imp φ ψ, xs => Realize N φ xs → Realize N ψ xs
  | _, .iff φ ψ, xs => Realize N φ xs ↔ Realize N ψ xs
  | _, .all φ, xs => ∀ a : N, Realize N φ (Fin.snoc xs a)
  | _, .ex φ, xs => ∃ a : N, Realize N φ (Fin.snoc xs a)

/-- `SetFormula.Realize` agrees identically with `(toBoundedFormula φ).Realize Empty.elim`. -/
theorem realize_iff_toBoundedFormula (N : ZFClass.{u}) :
    ∀ {n : ℕ} (φ : SetFormula n) (xs : Fin n → N),
      Realize N φ xs ↔ φ.toBoundedFormula.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal i j, xs => by
    simp [Realize, toBoundedFormula, Subtype.ext_iff]
  | _, .mem i j, xs => by
    simp [Realize, toBoundedFormula, Term.realize_bdMem]
  | _, .not φ, xs => by
    simpa [Realize, toBoundedFormula] using (realize_iff_toBoundedFormula N φ xs).not
  | _, .and φ ψ, xs => by
    simp [Realize, toBoundedFormula, realize_iff_toBoundedFormula N φ xs,
      realize_iff_toBoundedFormula N ψ xs]
  | _, .or φ ψ, xs => by
    simp [Realize, toBoundedFormula, realize_iff_toBoundedFormula N φ xs,
      realize_iff_toBoundedFormula N ψ xs]
  | _, .imp φ ψ, xs => by
    simp [Realize, toBoundedFormula, realize_iff_toBoundedFormula N φ xs,
      realize_iff_toBoundedFormula N ψ xs]
  | _, .iff φ ψ, xs => by
    simp [Realize, toBoundedFormula, realize_iff_toBoundedFormula N φ xs,
      realize_iff_toBoundedFormula N ψ xs]
  | _, .all φ, xs => by
    simp only [Realize, toBoundedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ realize_iff_toBoundedFormula N φ (Fin.snoc xs a)
  | _, .ex φ, xs => by
    simp only [Realize, toBoundedFormula, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ realize_iff_toBoundedFormula N φ (Fin.snoc xs a)

end SetFormula

/-- Well-founded rank measure used to terminate the mutual recursion of `PNameForcesEq` and
`PNameForcesMem`. -/
noncomputable def atomicMeasure (k : Bool × ZFSet.{u} × ZFSet.{u}) :
    Ordinal.{u} × (Fin 2 × (Ordinal.{u} × Fin 3)) :=
  match k with
  | (true, x, y) => (max x.rank y.rank, 1, min x.rank y.rank, 1)
  | (false, x, y) =>
      if x.rank < y.rank then (y.rank, 0, 0, 0)
      else (x.rank, 1, y.rank, 2)

/-- Well-founded termination relation on `(Bool × ZFSet × ZFSet)` induced by `atomicMeasure`. -/
def atomicRel :
    (Bool × ZFSet.{u} × ZFSet.{u}) → (Bool × ZFSet.{u} × ZFSet.{u}) → Prop :=
  InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))) atomicMeasure

lemma wf_atomicRel : WellFounded (atomicRel.{u}) :=
  InvImage.wf atomicMeasure
    (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)))

lemma atomicRel_mem_left_eq {x y z : ZFSet.{u}}
    (hz : z ∈ nameDom x ∪ nameDom y) :
    atomicRel (false, z, x) (true, x, y) := by
  have hzmax : z.rank < max x.rank y.rank := by
    rcases ZFSet.mem_union.mp hz with hzx | hzy
    · exact (rank_lt_of_mem_nameDom hzx).trans_le (le_max_left _ _)
    · exact (rank_lt_of_mem_nameDom hzy).trans_le (le_max_right _ _)
  dsimp [atomicRel, InvImage, atomicMeasure]
  split_ifs with hzx
  · rcases lt_or_eq_of_le (le_max_left x.rank y.rank) with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [← heq]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (by decide))
  · have hxy : x.rank < y.rank := by
      by_contra! hyx
      rw [max_eq_left hyx] at hzmax
      exact hzx hzmax
    rw [max_eq_right hxy.le]
    exact Prod.Lex.left _ _ (hzmax.trans_eq (max_eq_right hxy.le))

lemma atomicRel_mem_right_eq {x y z : ZFSet.{u}}
    (hz : z ∈ nameDom x ∪ nameDom y) :
    atomicRel (false, z, y) (true, x, y) := by
  have h1 : atomicRel (false, z, y) (true, y, x) :=
    atomicRel_mem_left_eq (by
      rw [ZFSet.mem_union] at hz ⊢
      exact hz.symm)
  simpa [atomicRel, InvImage, atomicMeasure, max_comm, min_comm] using h1

lemma atomicRel_eq_mem {x y z : ZFSet.{u}} (hz : z ∈ nameDom y) :
    atomicRel (true, x, z) (false, x, y) := by
  have hzy : z.rank < y.rank := rank_lt_of_mem_nameDom hz
  dsimp [atomicRel, InvImage, atomicMeasure]
  split_ifs with hxy
  · exact Prod.Lex.left _ _ (max_lt hxy hzy)
  · have hyx : y.rank ≤ x.rank := le_of_not_gt hxy
    have hzx : z.rank ≤ x.rank := hzy.le.trans hyx
    rw [max_eq_left hzx, min_eq_right hzx]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hzy))

lemma atomicRel_mem_left_eq_k {k : Bool × ZFSet.{u} × ZFSet.{u}} (hk : k.1 = true)
    {z : ZFSet.{u}} (hz : z ∈ nameDom k.2.1 ∪ nameDom k.2.2) :
    atomicRel (false, z, k.2.1) k := by
  rcases k with ⟨_ | _, x, y⟩
  · cases hk
  · exact atomicRel_mem_left_eq hz

lemma atomicRel_mem_right_eq_k {k : Bool × ZFSet.{u} × ZFSet.{u}} (hk : k.1 = true)
    {z : ZFSet.{u}} (hz : z ∈ nameDom k.2.1 ∪ nameDom k.2.2) :
    atomicRel (false, z, k.2.2) k := by
  rcases k with ⟨_ | _, x, y⟩
  · cases hk
  · exact atomicRel_mem_right_eq hz

lemma atomicRel_eq_mem_k {k : Bool × ZFSet.{u} × ZFSet.{u}} (hk : k.1 = false)
    {z t : ZFSet.{u}} (hzt : ZFSet.pair z t ∈ k.2.2) :
    atomicRel (true, k.2.1, z) k := by
  rcases k with ⟨_ | _, x, y⟩
  · exact atomicRel_eq_mem (mem_nameDom_iff.mpr ⟨t, hzt⟩)
  · cases hk

/-- Mutually recursive atomic forcing predicate unifying `PNameForcesEq` (`true`) and
`PNameForcesMem` (`false`). -/
noncomputable def pNameForcesAtomic (pSet leSet : ZFSet.{u}) :
    (Bool × ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop :=
  WellFounded.fix wf_atomicRel fun k ih p ↦
    if hEq : k.1 = true then
      p ∈ pSet ∧
      ∀ z, ∀ hz : z ∈ nameDom k.2.1 ∪ nameDom k.2.2,
        ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
          (ih (false, z, k.2.1) (atomicRel_mem_left_eq_k hEq hz) q ↔
           ih (false, z, k.2.2) (atomicRel_mem_right_eq_k hEq hz) q)
    else
      p ∈ pSet ∧
      ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ z t,
          ∃ hzt : ZFSet.pair z t ∈ k.2.2, ZFSet.pair r t ∈ leSet ∧
            ih (true, k.2.1, z)
              (atomicRel_eq_mem_k (Bool.eq_false_iff.mpr hEq) hzt) r

/-- Recursive equality forcing `p ⊩* (x = y)` matching Definition 1.13 clause (1). -/
noncomputable def PNameForcesEq (pSet leSet p x y : ZFSet.{u}) : Prop :=
  pNameForcesAtomic pSet leSet (true, x, y) p

/-- Recursive membership forcing `p ⊩* (x ∈ y)` matching Definition 1.13 clause (2). -/
noncomputable def PNameForcesMem (pSet leSet p x y : ZFSet.{u}) : Prop :=
  pNameForcesAtomic pSet leSet (false, x, y) p

/-- Clause (1) of Definition 1.13 (`forcingestreladef`). -/
theorem pNameForcesEq_iff {pSet leSet p x y : ZFSet.{u}} :
    PNameForcesEq pSet leSet p x y ↔
      p ∈ pSet ∧
      ∀ z ∈ nameDom x ∪ nameDom y, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        (PNameForcesMem pSet leSet q z x ↔ PNameForcesMem pSet leSet q z y) := by
  conv_lhs => rw [PNameForcesEq, pNameForcesAtomic, WellFounded.fix_eq]
  simp only [↓reduceDIte]
  rfl

/-- Clause (2) of Definition 1.13 (`forcingestreladef`). -/
theorem pNameForcesMem_iff {pSet leSet p x y : ZFSet.{u}} :
    PNameForcesMem pSet leSet p x y ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ z t,
          ZFSet.pair z t ∈ y ∧ ZFSet.pair r t ∈ leSet ∧ PNameForcesEq pSet leSet r x z := by
  conv_lhs => rw [PNameForcesMem, pNameForcesAtomic, WellFounded.fix_eq]
  simp only [Bool.false_eq_true, ↓reduceDIte]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma forcesMem_congr_right_aux {pSet leSet one p x y z : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hmem : ZFSet.ForcesMem pSet leSet p x y) (heq : ZFSet.ForcesEq pSet leSet p y z) :
    ZFSet.ForcesMem pSet leSet p x z := by
  refine ⟨hmem.1, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁q, π, t, hπ, hr₁t, hEq₁⟩ := hmem.2 q hq hqp
  have hr₁p : ZFSet.pair r₁ p ∈ leSet := hP.2.2.2.1 r₁ hr₁ q hq p hmem.1 hr₁q hqp
  have heqr₁ := (ZFSet.forcesEq_iff.mp (heq.mono hP hr₁ hr₁p)).2.1
  obtain ⟨r₂, hr₂, hr₂r₁, ρ, s, hρ, hr₂s, hEq₂⟩ :=
    heqr₁ π t hπ r₁ hr₁ (hP.2.2.1 r₁ hr₁) hr₁t
  exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, ρ, s, hρ, hr₂s,
    ZFSet.forcesEq_trans hP (hEq₁.mono hP hr₂ hr₂r₁) hEq₂⟩

/-- `PNameForcesEq` and `PNameForcesMem` agree identically with `ZFSet.ForcesEq` and
`ZFSet.ForcesMem` for every forcing poset `hP`. -/
theorem pNameForcesAtomic_iff {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    ∀ k : Bool × ZFSet.{u} × ZFSet.{u}, ∀ p : ZFSet.{u},
      pNameForcesAtomic pSet leSet k p ↔
        if k.1 = true then ZFSet.ForcesEq pSet leSet p k.2.1 k.2.2
        else ZFSet.ForcesMem pSet leSet p k.2.1 k.2.2 := by
  intro k
  induction k using wf_atomicRel.induction with
  | h k ih =>
    rcases k with ⟨b, x, y⟩
    cases b with
    | false =>
      intro p
      simp only [Bool.false_eq_true, ↓reduceIte]
      change PNameForcesMem pSet leSet p x y ↔ ZFSet.ForcesMem pSet leSet p x y
      rw [pNameForcesMem_iff, ZFSet.forcesMem_iff]
      refine and_congr_right fun _ ↦
        forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦
        exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        exists_congr fun z ↦ exists_congr fun t ↦ and_congr_right fun hzt ↦
        and_congr_right fun _ ↦ ?_
      exact ih (true, x, z) (atomicRel_eq_mem (mem_nameDom_iff.mpr ⟨t, hzt⟩)) r
    | true =>
      intro p
      simp only [↓reduceIte]
      change PNameForcesEq pSet leSet p x y ↔ ZFSet.ForcesEq pSet leSet p x y
      rw [pNameForcesEq_iff]
      have hih_eq : ∀ z (hz : z ∈ nameDom x ∪ nameDom y) (q : ZFSet.{u}),
          (PNameForcesMem pSet leSet q z x ↔ PNameForcesMem pSet leSet q z y) ↔
            (ZFSet.ForcesMem pSet leSet q z x ↔ ZFSet.ForcesMem pSet leSet q z y) := by
        intro z hz q
        have hx := ih (false, z, x) (atomicRel_mem_left_eq hz) q
        have hy := ih (false, z, y) (atomicRel_mem_right_eq hz) q
        simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
        exact iff_congr hx hy
      have hrw : (∀ z ∈ nameDom x ∪ nameDom y, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
            (PNameForcesMem pSet leSet q z x ↔ PNameForcesMem pSet leSet q z y)) ↔
          (∀ z ∈ nameDom x ∪ nameDom y, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
            (ZFSet.ForcesMem pSet leSet q z x ↔ ZFSet.ForcesMem pSet leSet q z y)) :=
        forall₂_congr fun z hz ↦ forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ hih_eq z hz q
      rw [hrw]
      constructor
      · rintro ⟨hp, hall⟩
        refine ZFSet.forcesEq_iff.mpr ⟨hp, fun σ s hσ q hq hqp hqs ↦ ?_,
            fun π t hπ q hq hqp hqt ↦ ?_⟩
        · have hmemx : ZFSet.ForcesMem pSet leSet q σ x :=
            ⟨hq, fun q' hq' hq'q ↦ ⟨q', hq', hP.2.2.1 q' hq', σ, s, hσ,
              hP.2.2.2.1 q' hq' q hq s (ZFSet.pair_mem_prod.mp (hP.2.1 hqs)).2 hq'q hqs,
              ZFSet.forcesEq_refl hP hq' σ⟩⟩
          have hmemy := (hall σ (ZFSet.mem_union.mpr (.inl (mem_nameDom_iff.mpr ⟨s, hσ⟩)))
            q hq hqp).mp hmemx
          exact hmemy.2 q hq (hP.2.2.1 q hq)
        · have hmemy : ZFSet.ForcesMem pSet leSet q π y :=
            ⟨hq, fun q' hq' hq'q ↦ ⟨q', hq', hP.2.2.1 q' hq', π, t, hπ,
              hP.2.2.2.1 q' hq' q hq t (ZFSet.pair_mem_prod.mp (hP.2.1 hqt)).2 hq'q hqt,
              ZFSet.forcesEq_refl hP hq' π⟩⟩
          have hmemx := (hall π (ZFSet.mem_union.mpr (.inr (mem_nameDom_iff.mpr ⟨t, hπ⟩)))
            q hq hqp).mpr hmemy
          obtain ⟨r, hr, hrq, σ, s, hσ, hrs, hEq⟩ := hmemx.2 q hq (hP.2.2.1 q hq)
          exact ⟨r, hr, hrq, σ, s, hσ, hrs, ZFSet.forcesEq_symm hEq⟩
      · intro hEq
        refine ⟨hEq.mem_pSet, fun z _ q hq hqp ↦ ?_⟩
        have hqEq := hEq.mono hP hq hqp
        exact ⟨fun hmx ↦ forcesMem_congr_right_aux hP hmx hqEq,
          fun hmy ↦ forcesMem_congr_right_aux hP hmy (ZFSet.forcesEq_symm hqEq)⟩

/-- `PNameForcesEq` agrees with `ZFSet.ForcesEq`. -/
theorem pNameForcesEq_iff_forcesEq {pSet leSet one p x y : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    PNameForcesEq pSet leSet p x y ↔ ZFSet.ForcesEq pSet leSet p x y := by
  simpa [PNameForcesEq] using pNameForcesAtomic_iff hP (true, x, y) p

/-- `PNameForcesMem` agrees with `ZFSet.ForcesMem`. -/
theorem pNameForcesMem_iff_forcesMem {pSet leSet one p x y : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    PNameForcesMem pSet leSet p x y ↔ ZFSet.ForcesMem pSet leSet p x y := by
  simpa [PNameForcesMem] using pNameForcesAtomic_iff hP (false, x, y) p

/-- The exact 9-clause recursive forcing relation `p ⊩* φ(ẋ)` of Definition 1.13
(`forcingestreladef`) over `P`-names in `M`. -/
noncomputable def PNameForces (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) (p : ZFSet.{u}) :
    ∀ {n : ℕ}, SetFormula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, τ => PNameForcesEq pSet leSet p (τ i).1 (τ j).1
  | _, .mem i j, τ => PNameForcesMem pSet leSet p (τ i).1 (τ j).1
  | _, .and φ ψ, τ => PNameForces M pSet leSet p φ τ ∧ PNameForces M pSet leSet p ψ τ
  | _, .not φ, τ => p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ¬ PNameForces M pSet leSet q φ τ
  | _, .imp φ ψ, τ => p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ¬ (PNameForces M pSet leSet q φ τ ∧
        (q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ¬ PNameForces M pSet leSet r ψ τ))
  | _, .or φ ψ, τ => p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
        (PNameForces M pSet leSet r φ τ ∨ PNameForces M pSet leSet r ψ τ)
  | _, .iff φ ψ, τ =>
      p ∈ pSet ∧
      (∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ¬ (PNameForces M pSet leSet q φ τ ∧
          (q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ¬ PNameForces M pSet leSet r ψ τ))) ∧
      (∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
        ¬ ((r ∈ pSet ∧ ∀ s ∈ pSet, ZFSet.pair s r ∈ leSet → ¬ PNameForces M pSet leSet s φ τ) ∧
          PNameForces M pSet leSet r ψ τ))
  | _, .all φ, τ =>
      p ∈ pSet ∧ ∀ σ : M, IsPName pSet σ.1 → PNameForces M pSet leSet p φ (Fin.snoc τ σ)
  | _, .ex φ, τ =>
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ σ : M, IsPName pSet σ.1 ∧ PNameForces M pSet leSet r φ (Fin.snoc τ σ)

/-- Clause (5) unfolding of `PNameForces` using `.not ψ`. -/
theorem pNameForces_imp_iff {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {n : ℕ}
    (φ ψ : SetFormula n) (τ : Fin n → M) :
    PNameForces M pSet leSet p (φ.imp ψ) τ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ¬ (PNameForces M pSet leSet q φ τ ∧ PNameForces M pSet leSet q (.not ψ) τ) :=
  Iff.rfl

/-- Clause (7) unfolding of `PNameForces` using `.not φ` and `.not ψ`. -/
theorem pNameForces_iff_iff {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {n : ℕ}
    (φ ψ : SetFormula n) (τ : Fin n → M) :
    PNameForces M pSet leSet p (φ.iff ψ) τ ↔
      p ∈ pSet ∧
      (∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ¬ (PNameForces M pSet leSet q φ τ ∧ PNameForces M pSet leSet q (.not ψ) τ)) ∧
      (∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
        ¬ (PNameForces M pSet leSet r (.not φ) τ ∧ PNameForces M pSet leSet r ψ τ)) :=
  Iff.rfl

/-- Congruence of `ZFClass.Forces` under pointwise `ZFSet.ForcesEq` of names. -/
theorem Forces.congr_eq {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) {τ₁ τ₂ : Fin n → M},
      (∀ i, ZFSet.ForcesEq pSet leSet p (τ₁ i).1 (τ₂ i).1) →
      Forces M pSet leSet one p φ τ₁ → Forces M pSet leSet one p φ τ₂
  | _, .falsum, _, _, _, h => h.elim
  | _, .equal t₁ t₂, τ₁, τ₂, heq, h =>
    ZFSet.forcesEq_trans hP (ZFSet.forcesEq_symm (heq _))
      (ZFSet.forcesEq_trans hP h (heq _))
  | _, .rel R ts, τ₁, τ₂, heq, h => by
    cases R
    exact forcesMem_congr_right_aux hP
      (ZFSet.forcesMem_congr_left hP h (heq _)) (heq _)
  | _, .imp φ₁ φ₂, τ₁, τ₂, heq, h =>
    ⟨h.1, fun q hq hqp h1 ↦
      have heqq : ∀ i, ZFSet.ForcesEq pSet leSet q (τ₁ i).1 (τ₂ i).1 :=
        fun i ↦ (heq i).mono hP hq hqp
      Forces.congr_eq hP φ₂ heqq (h.2 q hq hqp
        (Forces.congr_eq hP φ₁ (fun i ↦ ZFSet.forcesEq_symm (heqq i)) h1))⟩
  | _, .all φ, τ₁, τ₂, heq, h =>
    ⟨h.1, fun σ ↦ Forces.congr_eq hP φ (fun i ↦ Fin.lastCases
      (by simp [ZFSet.forcesEq_refl hP h.1 σ.1]) (fun j ↦ by simpa using heq j) i) (h.2 σ)⟩

/-- `PNameForces` coincides identically with `ZFClass.Forces` on `φ.toBoundedFormula` in any
transitive ZF model `M` containing `pSet`. -/
theorem pNameForces_iff_forces {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) {p : ZFSet.{u}} :
    ∀ {n : ℕ} (φ : SetFormula n) (τ : Fin n → M),
      PNameForces M pSet leSet p φ τ ↔
        Forces M pSet leSet one p φ.toBoundedFormula τ := by
  intro n φ
  induction φ generalizing p with
  | falsum => intro τ; rfl
  | equal i j => intro τ; exact pNameForcesEq_iff_forcesEq hP
  | mem i j => intro τ; exact pNameForcesMem_iff_forcesMem hP
  | and φ ψ ihφ ihψ =>
    intro τ
    change (PNameForces M pSet leSet p φ τ ∧ PNameForces M pSet leSet p ψ τ) ↔
      Forces M pSet leSet one p (φ.toBoundedFormula ⊓ ψ.toBoundedFormula) τ
    rw [ihφ, ihψ, ← forces_inf_iff hP]
  | not φ ih =>
    intro τ
    change (p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ¬ PNameForces M pSet leSet q φ τ) ↔
      Forces M pSet leSet one p φ.toBoundedFormula.not τ
    rw [forces_not_iff]
    exact and_congr_right fun _ ↦
      forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ (ih τ).not
  | imp φ ψ ihφ ihψ =>
    intro τ
    rw [pNameForces_imp_iff]
    have hnot : ∀ q : ZFSet.{u},
        PNameForces M pSet leSet q (.not ψ) τ ↔
          Forces M pSet leSet one q ψ.toBoundedFormula.not τ := fun q ↦ by
      change (q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ¬ PNameForces M pSet leSet r ψ τ) ↔
        Forces M pSet leSet one q ψ.toBoundedFormula.not τ
      rw [forces_not_iff]
      exact and_congr_right fun _ ↦
        forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦ (ihψ τ).not
    change _ ↔ Forces M pSet leSet one p (φ.toBoundedFormula.imp ψ.toBoundedFormula) τ
    rw [forces_imp]
    constructor
    · rintro ⟨hp, hno⟩
      refine ⟨hp, fun q hq hqp hφ ↦ Forces.of_dense hP hq fun r hr hrq ↦ ?_⟩
      by_contra! hnot_r
      have hrp : ZFSet.pair r p ∈ leSet := hP.2.2.2.1 r hr q hq p hp hrq hqp
      refine hno r hr hrp ⟨(ihφ τ).mpr (hφ.mono hP hr hrq), (hnot r).mpr ?_⟩
      rw [forces_not_iff]
      exact ⟨hr, fun s hs hsr ↦ hnot_r s hs hsr⟩
    · rintro ⟨hp, himp⟩
      refine ⟨hp, fun q hq hqp ⟨hφq, hnq⟩ ↦ ?_⟩
      have h2 := himp q hq hqp ((ihφ τ).mp hφq)
      exact (forces_not_iff.mp ((hnot q).mp hnq)).2 q hq (hP.2.2.1 q hq) h2
  | or φ ψ ihφ ihψ =>
    intro τ
    change (p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          (PNameForces M pSet leSet r φ τ ∨ PNameForces M pSet leSet r ψ τ)) ↔
      Forces M pSet leSet one p (φ.toBoundedFormula.not.imp ψ.toBoundedFormula) τ
    rw [forces_imp]
    constructor
    · rintro ⟨hp, hd⟩
      refine ⟨hp, fun q hq hqp hnφ ↦ ?_⟩
      rw [forces_not_iff] at hnφ
      refine Forces.of_dense hP hq fun q' hq' hq'q ↦ ?_
      obtain ⟨r, hr, hrq', hdisj⟩ := hd q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
      rcases hdisj with hφ | hψ
      · exact (hnφ.2 r hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q) ((ihφ τ).mp hφ)).elim
      · exact ⟨r, hr, hrq', (ihψ τ).mp hψ⟩
    · rintro ⟨hp, himp⟩
      refine ⟨hp, fun q hq hqp ↦ ?_⟩
      by_cases hnot : ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          Forces M pSet leSet one r φ.toBoundedFormula τ
      · obtain ⟨r, hr, hrq, hφ⟩ := hnot
        exact ⟨r, hr, hrq, Or.inl ((ihφ τ).mpr hφ)⟩
      · push Not at hnot
        have hnφ : Forces M pSet leSet one q φ.toBoundedFormula.not τ :=
          forces_not_iff.mpr ⟨hq, hnot⟩
        exact ⟨q, hq, hP.2.2.1 q hq, Or.inr ((ihψ τ).mpr (himp q hq hqp hnφ))⟩
  | iff φ ψ ihφ ihψ =>
    intro τ
    rw [pNameForces_iff_iff]
    have hnotφ : ∀ q : ZFSet.{u},
        PNameForces M pSet leSet q (.not φ) τ ↔
          Forces M pSet leSet one q φ.toBoundedFormula.not τ := fun q ↦ by
      change (q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ¬ PNameForces M pSet leSet r φ τ) ↔
        Forces M pSet leSet one q φ.toBoundedFormula.not τ
      rw [forces_not_iff]
      exact and_congr_right fun _ ↦
        forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦ (ihφ τ).not
    have hnotψ : ∀ q : ZFSet.{u},
        PNameForces M pSet leSet q (.not ψ) τ ↔
          Forces M pSet leSet one q ψ.toBoundedFormula.not τ := fun q ↦ by
      change (q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ¬ PNameForces M pSet leSet r ψ τ) ↔
        Forces M pSet leSet one q ψ.toBoundedFormula.not τ
      rw [forces_not_iff]
      exact and_congr_right fun _ ↦
        forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦ (ihψ τ).not
    change _ ↔ Forces M pSet leSet one p
      ((φ.toBoundedFormula.imp ψ.toBoundedFormula) ⊓ (ψ.toBoundedFormula.imp φ.toBoundedFormula)) τ
    rw [forces_inf_iff hP, forces_imp, forces_imp]
    constructor
    · rintro ⟨hp, h1, h2⟩
      refine ⟨⟨hp, fun q hq hqp hφ ↦ Forces.of_dense hP hq fun r hr hrq ↦ ?_⟩,
        ⟨hp, fun q hq hqp hψ ↦ Forces.of_dense hP hq fun r hr hrq ↦ ?_⟩⟩
      · by_contra! hnot_r
        have hrp : ZFSet.pair r p ∈ leSet := hP.2.2.2.1 r hr q hq p hp hrq hqp
        refine h1 r hr hrp ⟨(ihφ τ).mpr (hφ.mono hP hr hrq), (hnotψ r).mpr ?_⟩
        rw [forces_not_iff]
        exact ⟨hr, fun s hs hsr ↦ hnot_r s hs hsr⟩
      · by_contra! hnot_r
        have hrp : ZFSet.pair r p ∈ leSet := hP.2.2.2.1 r hr q hq p hp hrq hqp
        refine h2 r hr hrp ⟨(hnotφ r).mpr ?_, (ihψ τ).mpr (hψ.mono hP hr hrq)⟩
        rw [forces_not_iff]
        exact ⟨hr, fun s hs hsr ↦ hnot_r s hs hsr⟩
    · rintro ⟨⟨hp, himp1⟩, ⟨_, himp2⟩⟩
      refine ⟨hp, fun q hq hqp ⟨hφ, hnψ⟩ ↦ ?_, fun r hr hrp ⟨hnφ, hψ⟩ ↦ ?_⟩
      · have hψq := himp1 q hq hqp ((ihφ τ).mp hφ)
        exact (forces_not_iff.mp ((hnotψ q).mp hnψ)).2 q hq (hP.2.2.1 q hq) hψq
      · have hφr := himp2 r hr hrp ((ihψ τ).mp hψ)
        exact (forces_not_iff.mp ((hnotφ r).mp hnφ)).2 r hr (hP.2.2.1 r hr) hφr
  | all φ ih =>
    intro τ
    change (p ∈ pSet ∧ ∀ σ : M, IsPName pSet σ.1 →
        PNameForces M pSet leSet p φ (Fin.snoc τ σ)) ↔
      Forces M pSet leSet one p φ.toBoundedFormula.all τ
    rw [forces_all]
    refine and_congr_right fun hp ↦ ⟨fun hall σ ↦ ?_, fun hall σ _ ↦ (ih _).mpr (hall σ)⟩
    let σ' : M := ⟨pruneName pSet σ.1, (IsZFModel.pruneName_mem_and_def hM hpM).1 σ.1 σ.2⟩
    have hσ' := (ih (Fin.snoc τ σ')).mp (hall σ' (pruneName_isPName pSet σ.1))
    exact Forces.congr_eq hP _ (fun i ↦ Fin.lastCases
      (by simpa using ZFSet.forcesEq_symm (forcesEq_pruneName hP hp σ.1))
      (fun j ↦ by simpa using ZFSet.forcesEq_refl hP hp (τ j).1) i) hσ'
  | ex φ ih =>
    intro τ
    change (p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ σ : M, IsPName pSet σ.1 ∧ PNameForces M pSet leSet r φ (Fin.snoc τ σ)) ↔
      Forces M pSet leSet one p φ.toBoundedFormula.ex τ
    rw [forces_ex_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦
      exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨σ, _, hφ⟩; exact ⟨σ, (ih _).mp hφ⟩
    · rintro ⟨σ, hφ⟩
      let σ' : M := ⟨pruneName pSet σ.1, (IsZFModel.pruneName_mem_and_def hM hpM).1 σ.1 σ.2⟩
      refine ⟨σ', pruneName_isPName pSet σ.1, (ih _).mpr ?_⟩
      exact Forces.congr_eq hP _ (fun i ↦ Fin.lastCases
        (by simpa using forcesEq_pruneName hP hr σ.1)
        (fun j ↦ by simpa using ZFSet.forcesEq_refl hP hr (τ j).1) i) hφ

/-- **Lemma `forcingwithposetslemma`** (Truth Lemma, Section 1, L183–192): for a forcing poset
`(pSet, leSet, one) ∈ M`, `M`-generic filter `G`, `SetFormula φ`, and `P`-names `τ`:
1. If `p ∈ G` and `p ⊩* φ(τ)`, then `M[G] ⊨ φ(val_G(τ))`.
2. If `M[G] ⊨ φ(val_G(τ))`, then there exists `p ∈ G` with `p ⊩* φ(τ)`. -/
theorem forcingWithPosets_sound_and_complete {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) :
    (∀ p ∈ G, PNameForces M pSet leSet p φ τ →
      SetFormula.Realize (M.genericExtension G) φ
        (fun i ↦ ⟨ZFSet.nameVal G (τ i).1,
          mem_genericExtension_iff.mpr ⟨(τ i).1, (τ i).2, rfl⟩⟩)) ∧
    (SetFormula.Realize (M.genericExtension G) φ
        (fun i ↦ ⟨ZFSet.nameVal G (τ i).1,
          mem_genericExtension_iff.mpr ⟨(τ i).1, (τ i).2, rfl⟩⟩) →
      ∃ p ∈ G, PNameForces M pSet leSet p φ τ) := by
  have htruth :=
    forces_iff_realize_genericExtension hM hP hpM hleM honeM hG φ.toBoundedFormula τ
  rw [← SetFormula.realize_iff_toBoundedFormula] at htruth
  constructor
  · intro p hpG hpF
    exact htruth.mpr ⟨p, hpG, (pNameForces_iff_forces hM hP hpM φ τ).mp hpF⟩
  · intro hreal
    obtain ⟨p, hpG, hpF⟩ := htruth.mp hreal
    exact ⟨p, hpG, (pNameForces_iff_forces hM hP hpM φ τ).mpr hpF⟩

/-- **Lemma `extensaoncrescemt`** (Properties of generic extensions, Section 1, L195–206):
for any transitive ZFC model `M`, `(pSet, leSet, one) ∈ M`, and `M`-generic filter `G`:
1. `G` is coded by a set `gSet ∈ M[G]`;
2. `M[G]` is a transitive ZFC model;
3. `M ⊆ M[G]` and `M` and `M[G]` have the exact same ordinals;
4. (Minimality) Every transitive ZFC model `N ⊇ M` containing `gSet` satisfies `M[G] ⊆ N`. -/
theorem genericExtension_properties {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (∃ gSet ∈ M.genericExtension G,
      (∀ p, p ∈ gSet ↔ p ∈ G) ∧
      ∀ N : ZFClass.{u}, N.IsZFCModel → M ⊆ N → gSet ∈ N → M.genericExtension G ⊆ N) ∧
    (M.genericExtension G).IsZFCModel ∧
    M ⊆ M.genericExtension G ∧
    (∀ α : Ordinal.{u}, α.toZFSet ∈ M.genericExtension G ↔ α.toZFSet ∈ M) :=
  ⟨exists_gSet_and_minimal hM.isZFModel hpM honeM hG,
   isZFCModel_genericExtension_proof hM hP hpM hleM honeM hG,
   subset_genericExtension hM.isZFModel honeM hG,
   toZFSet_mem_genericExtension_iff hM.isZFModel honeM hG⟩



end Papers.arxiv_2605_26896
