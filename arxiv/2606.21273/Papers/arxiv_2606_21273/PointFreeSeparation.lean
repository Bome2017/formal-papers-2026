module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Aravantinos-Sotiropoulos, Panagis
   Karazeris, Joshua Wrigley, "Locales in presheaf toposes vs. presheaves of locales",
   arXiv:2606.21273 (v1), https://arxiv.org/abs/2606.21273v1. Original paper copyright (c) 2026
   the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Order.Category.FrameColimit
public import PaperLib.Order.Frame.Subframe
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Papers.arxiv_2606_21273.IdealAdjunctions

/-!
# Point-Free Local Compactness, Compactness, Closed Maps, and Hausdorff Frames

Section-level point-free topological predicates, way-below ideal characterizations, closed localic
maps, and Hausdorff frames under standard Lean axioms for *Locales in presheaf toposes vs.
presheaves of locales* (Vasileios Aravantinos-Sotiropoulos, Panagis Karazeris, Joshua Wrigley,
`arXiv:2606.21273v1`).

1. **Continuous lattices and local compactness**: `wayBelowIdeal` ($\twoheaddownarrow x$),
   Johnstone's left-adjoint characterization `isContinuousPreorder_iff_exists_gc_idealSup`,
   `IsLocallyCompactFrame`, and the dual directed-supremum characterization
   `preserves_wayBelow_iff_rightAdjoint_map_directed_sSup`.
2. **Stable local compactness and compactness**: `IsStablyLocallyCompactFrame`,
   `isStablyLocallyCompactFrame_iff_exists_inf_gc`, `IsCompactFrame`,
   `isCompactFrame_iff_forall_idealSup_eq_top`, `IsStablyCompactFrame`, and
   `isStablyCompactFrame_of_isCoherentFrame`.
3. **Closed frame homomorphisms and Hausdorff frames**: `IsClosedFrameHom`, `IsHausdorffFrame`,
   Hausdorffness of `ULift Prop`, `Prop`, `Bool`, and `ULift Bool`, binary-coproduct order
   comparison `coprod_hom_le_of_inl_inr`, and non-Hausdorffness of the three-element Sierpiński
   frame (`not_isHausdorffFrame_ulift_fin_three`, `not_isHausdorffFrame_fin_three`).

## Main declarations

- `Papers.arxiv_2606_21273.wayBelowIdeal`,
  `Papers.arxiv_2606_21273.isContinuousPreorder_iff_gc_wayBelowIdeal`,
  `Papers.arxiv_2606_21273.isContinuousPreorder_iff_exists_gc_idealSup`,
  `Papers.arxiv_2606_21273.IsLocallyCompactFrame`,
  `Papers.arxiv_2606_21273.preserves_wayBelow_iff_rightAdjoint_map_directed_sSup`
- `Papers.arxiv_2606_21273.IsStablyLocallyCompactFrame`,
  `Papers.arxiv_2606_21273.isStablyLocallyCompactFrame_iff_exists_inf_gc`,
  `Papers.arxiv_2606_21273.IsCompactFrame`,
  `Papers.arxiv_2606_21273.isCompactFrame_iff_forall_idealSup_eq_top`,
  `Papers.arxiv_2606_21273.IsStablyCompactFrame`
- `Papers.arxiv_2606_21273.IsClosedFrameHom`, `Papers.arxiv_2606_21273.IsHausdorffFrame`,
  `Papers.arxiv_2606_21273.isHausdorffFrame_ulift_prop`,
  `Papers.arxiv_2606_21273.isHausdorffFrame_prop`,
  `Papers.arxiv_2606_21273.isHausdorffFrame_bool`,
  `Papers.arxiv_2606_21273.isHausdorffFrame_ulift_bool`,
  `Papers.arxiv_2606_21273.coprod_hom_le_of_inl_inr`,
  `Papers.arxiv_2606_21273.isIso_coprod_desc_id_of_isInitial`,
  `Papers.arxiv_2606_21273.not_isHausdorffFrame_fin_three`,
  `Papers.arxiv_2606_21273.not_isHausdorffFrame_ulift_fin_three`

## Source correspondence

- Section 1 (`internal_frames.tex`, lines 203–211): way-below segments $\twoheaddownarrow x$
  (`wayBelowIdeal`), Johnstone VII.2.1 (`isContinuousPreorder_iff_gc_wayBelowIdeal`,
  `isContinuousPreorder_iff_exists_gc_idealSup`), and `IsLocallyCompactFrame`.
- Section 3.1 (`internal_frames.tex`, Remark 3.3, lines 684–687):
  `preserves_wayBelow_iff_rightAdjoint_map_directed_sSup`.
- Section 3.2 (`internal_frames.tex`, lines 742–745, 774–776): `IsStablyLocallyCompactFrame` and
  `isStablyLocallyCompactFrame_iff_exists_inf_gc`.
- Section 3.3 (`internal_frames.tex`, lines 789–798, 817–819): `IsCompactFrame`,
  `isCompactFrame_iff_forall_idealSup_eq_top`, and `IsStablyCompactFrame`.
- Section 3.4 (`internal_frames.tex`, lines 838–870): `IsClosedFrameHom`, `IsHausdorffFrame`,
  `isHausdorffFrame_ulift_bool`, and `not_isHausdorffFrame_ulift_fin_three`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2606_21273

/-! ### 3. Local Compactness, Stable Local Compactness, Compactness, and Hausdorff Frames -/

section WayBelowAndLocalCompactness

private def idealOfDirected {L : Type u} [Preorder L] {D : Set L}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) : Order.Ideal L where
  carrier := {z : L | ∃ d ∈ D, z ≤ d}
  lower' := fun _ _ hzy ⟨d, hd, hy⟩ ↦ ⟨d, hd, hzy.trans hy⟩
  nonempty' := let ⟨d, hd⟩ := hne; ⟨d, d, hd, le_rfl⟩
  directed' := by
    rintro x₁ ⟨d₁, hd₁, hx₁⟩ x₂ ⟨d₂, hd₂, hx₂⟩
    obtain ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
    exact ⟨d, ⟨d, hd, le_rfl⟩, hx₁.trans h₁, hx₂.trans h₂⟩

private lemma idealSup_idealOfDirected {L : Type u} [CompleteLattice L] {D : Set L}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    idealSup (idealOfDirected hne hdir) = sSup D :=
  le_antisymm
    (sSup_le fun _ ⟨_, hd, hz⟩ ↦ hz.trans (le_sSup hd))
    (sSup_le fun d hd ↦ le_sSup (s := (idealOfDirected hne hdir : Set L)) ⟨d, hd, le_rfl⟩)

/-- The way-below ideal $\twoheaddownarrow x = \{y \in L \mid y \ll x\}$ on any complete lattice
$L$. -/
def wayBelowIdeal {L : Type u} [CompleteLattice L] (x : L) : Order.Ideal L where
  carrier := {y : L | Order.WayBelow y x}
  lower' := by intro a b hba ha; exact ha.mono hba le_rfl
  nonempty' := by exact ⟨⊥, Order.bot_wayBelow x⟩
  directed' := by intro a ha b hb; exact ⟨a ⊔ b, ha.sup_left hb, le_sup_left, le_sup_right⟩

theorem wayBelowIdeal_def {L : Type u} [CompleteLattice L] (x : L) :
    (wayBelowIdeal x : Set L) = {y : L | Order.WayBelow y x} := rfl
@[simp, grind =] theorem mem_wayBelowIdeal_iff {L : Type u} [CompleteLattice L] {x y : L} :
    y ∈ wayBelowIdeal x ↔ Order.WayBelow y x := Iff.rfl

/-- `wayBelowIdeal` is monotone. -/
theorem wayBelowIdeal_mono {L : Type u} [CompleteLattice L] :
    Monotone (wayBelowIdeal (L := L)) := fun _ _ hxy _ hy ↦ hy.mono le_rfl hxy

/-- `wayBelowIdeal` bundled as `L →o Order.Ideal L`. -/
def wayBelowIdealOrderHom {L : Type u} [CompleteLattice L] : L →o Order.Ideal L where
  toFun := wayBelowIdeal
  monotone' := wayBelowIdeal_mono

theorem wayBelowIdealOrderHom_def {L : Type u} [CompleteLattice L] :
    (wayBelowIdealOrderHom : L →o Order.Ideal L) = ⟨wayBelowIdeal, wayBelowIdeal_mono⟩ := rfl
@[simp, grind =] theorem wayBelowIdealOrderHom_apply {L : Type u} [CompleteLattice L] (x : L) :
    wayBelowIdealOrderHom x = wayBelowIdeal x := rfl

/-- Any left adjoint `lam : L → Order.Ideal L` to `idealSup` necessarily agrees with
`wayBelowIdeal` at every element `x : L`. -/
theorem eq_wayBelowIdeal_of_gc_idealSup {L : Type u} [CompleteLattice L]
    {lam : L → Order.Ideal L} (hgc : GaloisConnection lam idealSup) (x : L) :
    lam x = wayBelowIdeal x := by
  ext y
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_wayBelowIdeal_iff, Order.wayBelow_iff_sSup]
  refine ⟨fun hy S hne hdir hxS ↦ ?_, fun hy ↦ ?_⟩
  · exact (hgc x (idealOfDirected hne hdir)).mpr
      (hxS.trans_eq (idealSup_idealOfDirected hne hdir).symm) hy
  · obtain ⟨d, hd, hyd⟩ := hy (lam x).nonempty (lam x).directed ((hgc x (lam x)).mp le_rfl)
    exact (lam x).lower hyd hd

/-- Johnstone's ideal characterization of continuous complete lattices: `L` satisfies
`Order.IsContinuousPreorder L` if and only if `wayBelowIdeal` is left adjoint to `idealSup`. -/
theorem isContinuousPreorder_iff_gc_wayBelowIdeal {L : Type u} [CompleteLattice L] :
    Order.IsContinuousPreorder L ↔ GaloisConnection (wayBelowIdeal (L := L)) idealSup := by
  refine ⟨fun h x I ↦ ?_, fun hgc ↦ Order.isContinuousPreorder_iff.mpr ?_⟩
  · refine ⟨fun hle ↦ (Order.sSup_wayBelow_eq x).symm.trans_le (sSup_le_sSup hle),
      fun hxI y hy ↦ ?_⟩
    obtain ⟨d, hd, hyd⟩ := Order.wayBelow_iff_sSup.mp hy I.nonempty I.directed hxI
    exact I.lower hyd hd
  · refine ⟨fun a ↦ (wayBelowIdeal a).nonempty, fun a ↦ (wayBelowIdeal a).directed, fun a ↦ ?_⟩
    exact ⟨fun _ hx ↦ hx.le, fun b hb ↦ ((hgc a (wayBelowIdeal a)).mp le_rfl).trans (sSup_le hb)⟩

/-- A complete lattice `L` is continuous if and only if `idealSup : Order.Ideal L → L` admits a
monotone left adjoint `lam : L →o Order.Ideal L`. -/
theorem isContinuousPreorder_iff_exists_gc_idealSup {L : Type u} [CompleteLattice L] :
    Order.IsContinuousPreorder L ↔
      ∃ lam : L →o Order.Ideal L, GaloisConnection lam idealSup := by
  rw [isContinuousPreorder_iff_gc_wayBelowIdeal]
  refine ⟨fun hgc ↦ ⟨wayBelowIdealOrderHom, hgc⟩, ?_⟩
  rintro ⟨lam, hgc⟩
  have heq : ⇑lam = wayBelowIdeal := funext (eq_wayBelowIdeal_of_gc_idealSup hgc)
  rwa [← heq]

/-- A frame `L` is *locally compact* if its underlying complete lattice is continuous
(`Order.IsContinuousPreorder L`). -/
def IsLocallyCompactFrame (L : Type u) [Order.Frame L] : Prop :=
  Order.IsContinuousPreorder L

theorem isLocallyCompactFrame_def (L : Type u) [Order.Frame L] :
    IsLocallyCompactFrame L = Order.IsContinuousPreorder L := rfl
@[simp, grind =] theorem isLocallyCompactFrame_iff {L : Type u} [Order.Frame L] :
    IsLocallyCompactFrame L ↔ Order.IsContinuousPreorder L := Iff.rfl

/-- Ideal-supremum left-adjoint characterization of `IsLocallyCompactFrame`. -/
theorem isLocallyCompactFrame_iff_exists_gc_idealSup {L : Type u} [Order.Frame L] :
    IsLocallyCompactFrame L ↔ ∃ lam : L →o Order.Ideal L, GaloisConnection lam idealSup :=
  isContinuousPreorder_iff_exists_gc_idealSup

/-- On a continuous complete lattice `A`, a supremum-preserving map `f : sSupHom A B` preserves the
way-below relation if and only if its right adjoint `f.rightAdjoint` preserves nonempty directed
suprema. -/
theorem preserves_wayBelow_iff_rightAdjoint_map_directed_sSup {A B : Type u}
    [CompleteLattice A] [CompleteLattice B] [Order.IsContinuousPreorder A] (f : sSupHom A B) :
    (∀ ⦃w u : A⦄, Order.WayBelow w u → Order.WayBelow (f w) (f u)) ↔
      ∀ ⦃D : Set B⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        f.rightAdjoint (sSup D) = sSup (f.rightAdjoint '' D) := by
  refine ⟨fun hwb D hne hdir ↦ ?_, fun hdir_adj w u hw ↦ ?_⟩
  · refine le_antisymm ?_
      (sSup_le <| by rintro _ ⟨d, hd, rfl⟩; exact f.gc.monotone_u (le_sSup hd))
    let u : A := f.rightAdjoint (sSup D)
    change u ≤ sSup (f.rightAdjoint '' D)
    rw [← Order.sSup_wayBelow_eq u]
    refine sSup_le fun w hw ↦ ?_
    obtain ⟨d, hd, hfwd⟩ := Order.wayBelow_iff_sSup.mp (hwb hw) hne hdir
      (f.apply_rightAdjoint_le (sSup D))
    exact (f.le_rightAdjoint_iff.mpr hfwd).trans (le_sSup ⟨d, hd, rfl⟩)
  · rw [Order.wayBelow_iff_sSup]
    intro D hne hdir hfu
    have hu_le : u ≤ sSup (f.rightAdjoint '' D) :=
      (f.le_rightAdjoint_iff.mpr hfu).trans_eq (hdir_adj hne hdir)
    have hdir' : DirectedOn (· ≤ ·) (f.rightAdjoint '' D) := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
      exact ⟨f.rightAdjoint d, ⟨d, hd, rfl⟩, f.gc.monotone_u h₁, f.gc.monotone_u h₂⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, hwd⟩ :=
      Order.wayBelow_iff_sSup.mp hw (hne.image _) hdir' hu_le
    exact ⟨d, hd, f.le_rightAdjoint_iff.mp hwd⟩

end WayBelowAndLocalCompactness

section StableAndCompactFrames

/-- A frame `L` is *stably locally compact* if it is continuous and its way-below relation is
closed under binary meets (`x₁ ≪ y₁ → x₂ ≪ y₂ → x₁ ⊓ x₂ ≪ y₁ ⊓ y₂`). -/
def IsStablyLocallyCompactFrame (L : Type u) [Order.Frame L] : Prop :=
  Order.IsContinuousPreorder L ∧
    ∀ ⦃x₁ y₁ x₂ y₂ : L⦄, Order.WayBelow x₁ y₁ → Order.WayBelow x₂ y₂ →
      Order.WayBelow (x₁ ⊓ x₂) (y₁ ⊓ y₂)

theorem isStablyLocallyCompactFrame_def (L : Type u) [Order.Frame L] :
    IsStablyLocallyCompactFrame L =
      (Order.IsContinuousPreorder L ∧
        ∀ ⦃x₁ y₁ x₂ y₂ : L⦄, Order.WayBelow x₁ y₁ → Order.WayBelow x₂ y₂ →
          Order.WayBelow (x₁ ⊓ x₂) (y₁ ⊓ y₂)) := rfl
@[simp, grind =] theorem isStablyLocallyCompactFrame_iff {L : Type u} [Order.Frame L] :
    IsStablyLocallyCompactFrame L ↔
      Order.IsContinuousPreorder L ∧
        ∀ ⦃x₁ y₁ x₂ y₂ : L⦄, Order.WayBelow x₁ y₁ → Order.WayBelow x₂ y₂ →
          Order.WayBelow (x₁ ⊓ x₂) (y₁ ⊓ y₂) := Iff.rfl

/-- Every stably locally compact frame is locally compact. -/
theorem IsStablyLocallyCompactFrame.isLocallyCompactFrame {L : Type u} [Order.Frame L]
    (h : IsStablyLocallyCompactFrame L) : IsLocallyCompactFrame L := h.1

/-- Ideal left-adjoint characterization of stable local compactness: `L` is stably locally compact
if and only if `idealSup` admits a left adjoint `lam : L →o Order.Ideal L` preserving binary
infima. -/
theorem isStablyLocallyCompactFrame_iff_exists_inf_gc {L : Type u} [Order.Frame L] :
    IsStablyLocallyCompactFrame L ↔
      ∃ lam : L →o Order.Ideal L,
        GaloisConnection lam idealSup ∧ ∀ u w : L, lam (u ⊓ w) = lam u ⊓ lam w := by
  refine ⟨fun ⟨hcont, hinf⟩ ↦ ?_, ?_⟩
  · refine ⟨wayBelowIdealOrderHom, isContinuousPreorder_iff_gc_wayBelowIdeal.mp hcont, fun u w ↦ ?_⟩
    refine le_antisymm
      (le_inf (wayBelowIdeal_mono inf_le_left) (wayBelowIdeal_mono inf_le_right)) ?_
    rintro z ⟨hzu, hzw⟩
    simpa only [wayBelowIdealOrderHom_apply, mem_wayBelowIdeal_iff, inf_idem] using hinf hzu hzw
  · rintro ⟨lam, hgc, hinf⟩
    have hlam : ∀ a : L, lam a = wayBelowIdeal a := eq_wayBelowIdeal_of_gc_idealSup hgc
    refine ⟨isContinuousPreorder_iff_exists_gc_idealSup.mpr ⟨lam, hgc⟩,
      fun x₁ y₁ x₂ y₂ hx₁ hx₂ ↦ ?_⟩
    have hmem : x₁ ⊓ x₂ ∈ wayBelowIdeal y₁ ⊓ wayBelowIdeal y₂ :=
      ⟨hx₁.mono inf_le_left le_rfl, hx₂.mono inf_le_right le_rfl⟩
    rw [← hlam y₁, ← hlam y₂, ← hinf y₁ y₂, hlam (y₁ ⊓ y₂), mem_wayBelowIdeal_iff] at hmem
    exact hmem

/-- A frame `L` is *compact* if its top element `⊤` is compact (`IsCompactElement (⊤ : L)`). -/
def IsCompactFrame (L : Type u) [Order.Frame L] : Prop :=
  IsCompactElement (⊤ : L)

theorem isCompactFrame_def (L : Type u) [Order.Frame L] :
    IsCompactFrame L = IsCompactElement (⊤ : L) := rfl
@[simp, grind =] theorem isCompactFrame_iff {L : Type u} [Order.Frame L] :
    IsCompactFrame L ↔ IsCompactElement (⊤ : L) := Iff.rfl

/-- Ideal-equalizer characterization of compactness: a frame `L` is compact if and only if every
ideal `I : Order.Ideal L` with `idealSup I = ⊤` equals the top ideal `⊤`. -/
theorem isCompactFrame_iff_forall_idealSup_eq_top {L : Type u} [Order.Frame L] :
    IsCompactFrame L ↔ ∀ I : Order.Ideal L, idealSup I = ⊤ → I = ⊤ := by
  refine ⟨fun hcpt I hI ↦ ?_, fun hall D u hne hdir hlub htop ↦ ?_⟩
  · obtain ⟨d, hd, htop_d⟩ :=
      hcpt (I : Set L) (sSup (I : Set L)) I.nonempty I.directed (isLUB_sSup _) hI.symm.le
    exact Order.Ideal.top_mem_iff_eq_top.mp (top_le_iff.mp htop_d ▸ hd)
  · have hsup : idealSup (idealOfDirected hne hdir) = ⊤ := by
      rw [idealSup_idealOfDirected hne hdir]; exact top_le_iff.mp (hlub.sSup_eq ▸ htop)
    have hmem : (⊤ : L) ∈ idealOfDirected hne hdir := by rw [hall _ hsup]; trivial
    exact hmem

/-- A frame `L` is *stably compact* if it is both stably locally compact and compact. -/
def IsStablyCompactFrame (L : Type u) [Order.Frame L] : Prop :=
  IsStablyLocallyCompactFrame L ∧ IsCompactFrame L

theorem isStablyCompactFrame_def (L : Type u) [Order.Frame L] :
    IsStablyCompactFrame L = (IsStablyLocallyCompactFrame L ∧ IsCompactFrame L) := rfl
@[simp, grind =] theorem isStablyCompactFrame_iff {L : Type u} [Order.Frame L] :
    IsStablyCompactFrame L ↔ IsStablyLocallyCompactFrame L ∧ IsCompactFrame L := Iff.rfl

/-- Every coherent frame (`Order.IsCoherentFrame`) is stably compact. -/
theorem isStablyCompactFrame_of_isCoherentFrame {L : Type u} [Order.Frame L]
    [Order.IsCoherentFrame L] : IsStablyCompactFrame L := by
  refine ⟨⟨inferInstance, fun x₁ y₁ x₂ y₂ hx₁ hx₂ ↦ ?_⟩, Order.IsCoherentFrame.isCompactElement_top⟩
  have hex : ∀ {x y : L}, Order.WayBelow x y → ∃ k : L, IsCompactElement k ∧ k ≤ y ∧ x ≤ k := by
    intro x y hxy
    let K : Set L := {k : L | IsCompactElement k ∧ k ≤ y}
    have hne : K.Nonempty := ⟨⊥, IsCompactElement.bot, bot_le⟩
    have hdir : DirectedOn (· ≤ ·) K := fun k₁ hk₁ k₂ hk₂ ↦
      ⟨k₁ ⊔ k₂, ⟨hk₁.1.sup hk₂.1, sup_le hk₁.2 hk₂.2⟩, le_sup_left, le_sup_right⟩
    obtain ⟨k, hk, hxk⟩ := Order.wayBelow_iff_sSup.mp hxy hne hdir (sSup_compact_le_eq y).ge
    exact ⟨k, hk.1, hk.2, hxk⟩
  obtain ⟨k₁, hk₁, hk₁y, hxk₁⟩ := hex hx₁
  obtain ⟨k₂, hk₂, hk₂y, hxk₂⟩ := hex hx₂
  exact ((Order.IsCoherentFrame.isCompactElement_inf hk₁ hk₂).wayBelow_of_le
    (inf_le_inf hk₁y hk₂y)).mono (inf_le_inf hxk₁ hxk₂) le_rfl

end StableAndCompactFrames

section ClosedMapsAndHausdorffFrames

/-- A frame homomorphism $f : L \to M$ defines a *closed* localic map if its right adjoint $f_*$
satisfies Frobenius co-reciprocity $f_*(u \vee f(v)) = f_*(u) \vee v$ for all $u \in M$ and
$v \in L$. -/
def IsClosedFrameHom {L M : Type u} [Order.Frame L] [Order.Frame M] (f : FrameHom L M) : Prop :=
  ∀ (u : M) (v : L), f.rightAdjoint (u ⊔ f v) = f.rightAdjoint u ⊔ v

theorem isClosedFrameHom_def {L M : Type u} [Order.Frame L] [Order.Frame M] (f : FrameHom L M) :
    IsClosedFrameHom f = ∀ (u : M) (v : L), f.rightAdjoint (u ⊔ f v) = f.rightAdjoint u ⊔ v := rfl
@[simp, grind =] theorem isClosedFrameHom_iff {L M : Type u} [Order.Frame L] [Order.Frame M]
    {f : FrameHom L M} :
    IsClosedFrameHom f ↔ ∀ (u : M) (v : L), f.rightAdjoint (u ⊔ f v) = f.rightAdjoint u ⊔ v :=
  Iff.rfl

/-- For every frame homomorphism `f`, `f.rightAdjoint u ⊔ v ≤ f.rightAdjoint (u ⊔ f v)`. -/
theorem le_rightAdjoint_sup_apply {L M : Type u} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) (u : M) (v : L) :
    f.rightAdjoint u ⊔ v ≤ f.rightAdjoint (u ⊔ f v) :=
  sup_le (f.gc.monotone_u le_sup_left)
    ((f.le_rightAdjoint_apply v).trans (f.gc.monotone_u le_sup_right))

/-- `IsClosedFrameHom f` holds iff `f.rightAdjoint (u ⊔ f v) ≤ f.rightAdjoint u ⊔ v` for all `u`,
`v`. -/
theorem isClosedFrameHom_iff_le {L M : Type u} [Order.Frame L] [Order.Frame M]
    {f : FrameHom L M} :
    IsClosedFrameHom f ↔ ∀ (u : M) (v : L), f.rightAdjoint (u ⊔ f v) ≤ f.rightAdjoint u ⊔ v :=
  forall₂_congr fun u v ↦
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (le_rightAdjoint_sup_apply f u v)⟩

/-- The identity frame homomorphism is closed. -/
theorem isClosedFrameHom_id {L : Type u} [Order.Frame L] :
    IsClosedFrameHom (FrameHom.id L) := fun _ _ ↦ by simp

/-- Closed frame homomorphisms are stable under composition. -/
theorem IsClosedFrameHom.comp {L M N : Type u} [Order.Frame L] [Order.Frame M] [Order.Frame N]
    {g : FrameHom M N} {f : FrameHom L M}
    (hg : IsClosedFrameHom g) (hf : IsClosedFrameHom f) :
    IsClosedFrameHom (g.comp f) := fun u v ↦ by
  simp only [FrameHom.rightAdjoint_comp, sInfHom.comp_apply, FrameHom.comp_apply, hg u (f v),
    hf (g.rightAdjoint u) v]

/-- Every bijective frame homomorphism is closed. -/
theorem isClosedFrameHom_of_bijective {L M : Type u} [Order.Frame L] [Order.Frame M]
    {f : FrameHom L M} (hf : Function.Bijective f) :
    IsClosedFrameHom f := by
  let e : L ≃o M := Frm.orderIsoOfBijective (Frm.ofHom f) hf
  have hgc : GaloisConnection f e.symm := fun x u ↦ by
    change e x ≤ u ↔ x ≤ e.symm u; exact e.le_symm_apply.symm
  have hadj : ∀ u : M, f.rightAdjoint u = e.symm u := fun u ↦
    le_antisymm (e.le_symm_apply.mpr (f.apply_rightAdjoint_le u))
      (f.le_rightAdjoint_iff.mpr ((hgc (e.symm u) u).mpr le_rfl))
  intro u v
  have hfv : f v = e v := rfl
  rw [hadj, hadj, hfv, map_sup, e.symm_apply_apply]

/-- Every isomorphism in `Frm.{u}` has a closed underlying `FrameHom`. -/
theorem isClosedFrameHom_of_isIso {X Y : Frm.{u}} (f : X ⟶ Y) [IsIso f] :
    IsClosedFrameHom f.hom :=
  isClosedFrameHom_of_bijective ((Frm.isIso_iff_bijective f).mp inferInstance)

/-- Every order isomorphism `e : L ≃o M` between frames induces a closed frame homomorphism. -/
theorem isClosedFrameHom_orderIso {L M : Type u} [Order.Frame L] [Order.Frame M] (e : L ≃o M) :
    IsClosedFrameHom (e : FrameHom L M) :=
  isClosedFrameHom_of_bijective e.bijective

/-- Precomposing with an isomorphism in `Frm.{u}` preserves and reflects `IsClosedFrameHom`. -/
theorem isClosedFrameHom_comp_left_iff {X' X Y : Frm.{u}} (i : X' ≅ X) (f : X ⟶ Y) :
    IsClosedFrameHom (i.hom ≫ f).hom ↔ IsClosedFrameHom f.hom :=
  ⟨fun h ↦ by
    have h' := h.comp (isClosedFrameHom_of_isIso i.inv)
    rwa [← Frm.hom_comp, Iso.inv_hom_id_assoc] at h',
    fun h ↦ h.comp (isClosedFrameHom_of_isIso i.hom)⟩

/-- Postcomposing with an isomorphism in `Frm.{u}` preserves and reflects `IsClosedFrameHom`. -/
theorem isClosedFrameHom_comp_right_iff {X Y Y' : Frm.{u}} (f : X ⟶ Y) (j : Y ≅ Y') :
    IsClosedFrameHom (f ≫ j.hom).hom ↔ IsClosedFrameHom f.hom :=
  ⟨fun h ↦ by
    have h' := (isClosedFrameHom_of_isIso j.inv).comp h
    rwa [← Frm.hom_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h',
    fun h ↦ (isClosedFrameHom_of_isIso j.hom).comp h⟩

/-- Arrow-isomorphism invariance of `IsClosedFrameHom`. -/
theorem isClosedFrameHom_arrowIso_iff {X Y X' Y' : Frm.{u}} (i : X ≅ X') (j : Y ≅ Y')
    (f : X ⟶ Y) (f' : X' ⟶ Y') (hcomm : f ≫ j.hom = i.hom ≫ f') :
    IsClosedFrameHom f.hom ↔ IsClosedFrameHom f'.hom := by
  rw [← isClosedFrameHom_comp_right_iff f j, hcomm, isClosedFrameHom_comp_left_iff i f']

/-- Order-isomorphism precomposition invariance of `IsClosedFrameHom`. -/
theorem OrderIso.isClosedFrameHom_comp_left_iff {L' L M : Type u} [Order.Frame L']
    [Order.Frame L] [Order.Frame M] (e : L' ≃o L) (f : FrameHom L M) :
    IsClosedFrameHom (f.comp (e : FrameHom L' L)) ↔ IsClosedFrameHom f :=
  Papers.arxiv_2606_21273.isClosedFrameHom_comp_left_iff
    (Frm.Iso.mk (α := Frm.of L') (β := Frm.of L) e) (Frm.ofHom f)

/-- Order-isomorphism postcomposition invariance of `IsClosedFrameHom`. -/
theorem OrderIso.isClosedFrameHom_comp_right_iff {L M M' : Type u} [Order.Frame L]
    [Order.Frame M] [Order.Frame M'] (f : FrameHom L M) (e : M ≃o M') :
    IsClosedFrameHom ((e : FrameHom M M').comp f) ↔ IsClosedFrameHom f :=
  Papers.arxiv_2606_21273.isClosedFrameHom_comp_right_iff
    (Frm.ofHom f) (Frm.Iso.mk (α := Frm.of M) (β := Frm.of M') e)

/-- A frame `L` is *Hausdorff* (as a locale, its diagonal is closed) if its categorical codiagonal
$\nabla_L : L \amalg L \to L$ in `Frm` satisfies `IsClosedFrameHom`. -/
def IsHausdorffFrame (L : Type u) [Order.Frame L] : Prop :=
  IsClosedFrameHom (coprod.desc (𝟙 (Frm.of L)) (𝟙 (Frm.of L))).hom

theorem isHausdorffFrame_def (L : Type u) [Order.Frame L] :
    IsHausdorffFrame L =
      IsClosedFrameHom (coprod.desc (𝟙 (Frm.of L)) (𝟙 (Frm.of L))).hom := rfl
@[simp, grind =] theorem isHausdorffFrame_iff {L : Type u} [Order.Frame L] :
    IsHausdorffFrame L ↔
      IsClosedFrameHom (coprod.desc (𝟙 (Frm.of L)) (𝟙 (Frm.of L))).hom := Iff.rfl

/-- `IsHausdorffFrame` is invariant under order isomorphism of frames in `Type u`. -/
theorem OrderIso.isHausdorffFrame_iff {L M : Type u} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) : IsHausdorffFrame L ↔ IsHausdorffFrame M := by
  let i : Frm.of L ≅ Frm.of M := Frm.Iso.mk e
  have hcomm :
      coprod.desc (𝟙 (Frm.of L)) (𝟙 (Frm.of L)) ≫ i.hom =
        (coprod.mapIso i i).hom ≫ coprod.desc (𝟙 (Frm.of M)) (𝟙 (Frm.of M)) := by
    ext <;> simp
  exact isClosedFrameHom_arrowIso_iff (coprod.mapIso i i) i _ _ hcomm

/-- For any initial object `X` with a binary self-coproduct, the codiagonal
`coprod.desc (𝟙 X) (𝟙 X) : X ⨿ X ⟶ X` is an isomorphism. -/
theorem isIso_coprod_desc_id_of_isInitial {C : Type*} [Category* C] {X : C}
    [HasBinaryCoproduct X X] (hX : IsInitial X) :
    IsIso (coprod.desc (𝟙 X) (𝟙 X)) :=
  ({ hom := coprod.desc (𝟙 X) (𝟙 X)
     inv := coprod.inl
     hom_inv_id := coprod.hom_ext (by simp) (by simpa using hX.hom_ext coprod.inl coprod.inr)
     inv_hom_id := coprod.inl_desc (𝟙 X) (𝟙 X) } : X ⨿ X ≅ X).isIso_hom

/-- The initial two-element frame `ULift.{u} Prop` in `Frm.{u}` is Hausdorff. -/
theorem isHausdorffFrame_ulift_prop : IsHausdorffFrame (ULift.{u} Prop) := by
  have hIso : IsIso (coprod.desc (𝟙 (Frm.of (ULift.{u} Prop))) (𝟙 (Frm.of (ULift.{u} Prop)))) :=
    isIso_coprod_desc_id_of_isInitial Frm.isInitialProp
  exact isClosedFrameHom_of_isIso _

/-- The frame `Prop` of truth values is Hausdorff. -/
theorem isHausdorffFrame_prop : IsHausdorffFrame Prop :=
  (OrderIso.isHausdorffFrame_iff
    ({ toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl } : ULift.{0} Prop ≃o Prop)).mp
    isHausdorffFrame_ulift_prop.{0}

private noncomputable def propOrderIsoBool : Prop ≃o Bool := by
  classical
  exact
    { toFun := fun p ↦ decide p
      invFun := fun b ↦ b = true
      left_inv := fun p ↦ propext decide_eq_true_iff
      right_inv := fun b ↦ by cases b <;> simp
      map_rel_iff' := fun {p q} ↦ by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] }

/-- The two-element Boolean frame `Bool` is Hausdorff. -/
theorem isHausdorffFrame_bool : IsHausdorffFrame Bool :=
  (OrderIso.isHausdorffFrame_iff propOrderIsoBool).mp isHausdorffFrame_prop

/-- The universe-lifted two-element Boolean frame `ULift.{u} Bool` is Hausdorff. -/
theorem isHausdorffFrame_ulift_bool : IsHausdorffFrame (ULift.{u} Bool) := by
  let e : ULift.{u} Prop ≃o ULift.{u} Bool :=
    { toFun := fun p ↦ .up (propOrderIsoBool p.down)
      invFun := fun b ↦ .up (propOrderIsoBool.symm b.down)
      left_inv := fun p ↦ ULift.ext (propOrderIsoBool.symm_apply_apply p.down)
      right_inv := fun b ↦ ULift.ext (propOrderIsoBool.apply_symm_apply b.down)
      map_rel_iff' := propOrderIsoBool.map_rel_iff' }
  exact (OrderIso.isHausdorffFrame_iff e).mp isHausdorffFrame_ulift_prop.{u}

/-- Order-comparison principle for morphisms out of a binary coproduct `X ⨿ Y` in `Frm`: if
`f, g : X ⨿ Y ⟶ Z` satisfy `(inl ≫ f).hom ≤ (inl ≫ g).hom` and `(inr ≫ f).hom ≤ (inr ≫ g).hom`,
then `f.hom ≤ g.hom` pointwise on `X ⨿ Y`. -/
theorem coprod_hom_le_of_inl_inr {X Y Z : Frm.{u}} [HasBinaryCoproduct X Y]
    {f g : X ⨿ Y ⟶ Z}
    (hinl : (coprod.inl ≫ f).hom ≤ (coprod.inl ≫ g).hom)
    (hinr : (coprod.inr ≫ f).hom ≤ (coprod.inr ≫ g).hom) :
    f.hom ≤ g.hom := by
  let W : Frm.{u} := X ⨿ Y
  have hsub : Order.IsSubframe {w : W | f.hom w ≤ g.hom w} := by
    refine ⟨by simp only [Set.mem_ofPred_eq, map_top, le_rfl], fun a b ha hb ↦ ?_, fun U hU ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, map_inf]; exact inf_le_inf ha hb
    · simp only [Set.mem_ofPred_eq, map_sSup]
      exact sSup_le <| by rintro _ ⟨u, hu, rfl⟩; exact (hU hu).trans (le_sSup ⟨u, hu, rfl⟩)
  let S₀ : Subframe W := Subframe.ofSet _ hsub
  let inlH : FrameHom X W := (coprod.inl : X ⟶ X ⨿ Y).hom
  let inrH : FrameHom Y W := (coprod.inr : Y ⟶ X ⨿ Y).hom
  let inl₀ : FrameHom X S₀ :=
    { toFun := fun x ↦ ⟨inlH x, hinl x⟩
      map_inf' := fun a b ↦ Subtype.ext (map_inf inlH a b)
      map_top' := Subtype.ext (map_top inlH)
      map_sSup' := fun U ↦ Subtype.ext <| by
        change inlH (sSup U) =
          ((sSup ((fun x : X ↦ (⟨inlH x, hinl x⟩ : S₀)) '' U) : S₀) : W)
        rw [Subframe.val_sSup, map_sSup, ← Set.image_comp]; rfl }
  let inr₀ : FrameHom Y S₀ :=
    { toFun := fun y ↦ ⟨inrH y, hinr y⟩
      map_inf' := fun a b ↦ Subtype.ext (map_inf inrH a b)
      map_top' := Subtype.ext (map_top inrH)
      map_sSup' := fun U ↦ Subtype.ext <| by
        change inrH (sSup U) =
          ((sSup ((fun y : Y ↦ (⟨inrH y, hinr y⟩ : S₀)) '' U) : S₀) : W)
        rw [Subframe.val_sSup, map_sSup, ← Set.image_comp]; rfl }
  let d : X ⨿ Y ⟶ Frm.of S₀ := coprod.desc (Frm.ofHom inl₀) (Frm.ofHom inr₀)
  have hd : d ≫ Frm.ofHom S₀.subtype = 𝟙 (X ⨿ Y) := by
    refine coprod.hom_ext ?_ ?_
    · rw [← Category.assoc, coprod.inl_desc, Category.comp_id]; rfl
    · rw [← Category.assoc, coprod.inr_desc, Category.comp_id]; rfl
  intro w
  have hw : ((d w : S₀) : W) = w := ConcreteCategory.congr_hom (C := Frm.{u}) hd w
  exact hw ▸ (d w).2

private def uliftFinThreeHomOne : FrameHom (ULift.{u} (Fin 3)) (ULift.{u} Bool) where
  toFun x := .up (decide (x.down = 2))
  map_inf' := by rintro ⟨a⟩ ⟨b⟩; refine ULift.ext ?_; fin_cases a <;> fin_cases b <;> decide
  map_top' := ULift.ext (by decide)
  map_sSup' S := by
    have hgc : GaloisConnection
        (fun x : ULift.{u} (Fin 3) ↦ ULift.up.{u} (decide (x.down = 2)))
        (fun b : ULift.{u} Bool ↦ ULift.up.{u} (if b.down then (2 : Fin 3) else 1)) := by
      intro ⟨x⟩ ⟨b⟩
      change decide (x = 2) ≤ b ↔ x ≤ (if b then (2 : Fin 3) else 1)
      fin_cases x <;> cases b <;> decide
    simpa only [sSup_image] using hgc.l_sSup

private def uliftFinThreeHomTwo : FrameHom (ULift.{u} (Fin 3)) (ULift.{u} Bool) where
  toFun x := .up (decide ((1 : Fin 3) ≤ x.down))
  map_inf' := by rintro ⟨a⟩ ⟨b⟩; refine ULift.ext ?_; fin_cases a <;> fin_cases b <;> decide
  map_top' := ULift.ext (by decide)
  map_sSup' S := by
    have hgc : GaloisConnection
        (fun x : ULift.{u} (Fin 3) ↦ ULift.up.{u} (decide ((1 : Fin 3) ≤ x.down)))
        (fun b : ULift.{u} Bool ↦ ULift.up.{u} (if b.down then (2 : Fin 3) else 0)) := by
      intro ⟨x⟩ ⟨b⟩
      change decide ((1 : Fin 3) ≤ x) ≤ b ↔ x ≤ (if b then (2 : Fin 3) else 0)
      fin_cases x <;> cases b <;> decide
    simpa only [sSup_image] using hgc.l_sSup

/-- The universe-lifted three-element Sierpiński frame `ULift.{u} (Fin 3)` is not Hausdorff. -/
theorem not_isHausdorffFrame_ulift_fin_three : ¬ IsHausdorffFrame (ULift.{u} (Fin 3)) := by
  intro hH
  let X : Frm.{u} := Frm.of (ULift.{u} (Fin 3))
  let Y : Frm.{u} := Frm.of (ULift.{u} Bool)
  let inl : X ⟶ X ⨿ X := coprod.inl
  let inr : X ⟶ X ⨿ X := coprod.inr
  let codiag : X ⨿ X ⟶ X := coprod.desc (𝟙 X) (𝟙 X)
  have hinl_codiag : ∀ x : ULift.{u} (Fin 3), codiag.hom (inl.hom x) = x := fun x ↦
    ConcreteCategory.congr_hom (C := Frm.{u}) (coprod.inl_desc (𝟙 X) (𝟙 X)) x
  have hinr_codiag : ∀ x : ULift.{u} (Fin 3), codiag.hom (inr.hom x) = x := fun x ↦
    ConcreteCategory.congr_hom (C := Frm.{u}) (coprod.inr_desc (𝟙 X) (𝟙 X)) x
  have hclosed :
      codiag.hom.rightAdjoint (ULift.up (0 : Fin 3) ⊔ codiag.hom (inl.hom (ULift.up 1))) =
        codiag.hom.rightAdjoint (ULift.up 0) ⊔ inl.hom (ULift.up 1) :=
    hH (ULift.up 0) (inl.hom (ULift.up 1))
  have h01 : (ULift.up.{u} (0 : Fin 3) ⊔ ULift.up.{u} (1 : Fin 3)) = ULift.up 1 :=
    ULift.ext (by decide)
  rw [hinl_codiag, h01] at hclosed
  have hinr_le : inr.hom (ULift.up 1) ≤
      codiag.hom.rightAdjoint (ULift.up 0) ⊔ inl.hom (ULift.up 1) := by
    rw [← hclosed, codiag.hom.le_rightAdjoint_iff, hinr_codiag]
  let f₁ : X ⟶ Y := Frm.ofHom uliftFinThreeHomOne.{u}
  let f₂ : X ⟶ Y := Frm.ofHom uliftFinThreeHomTwo.{u}
  let q : X ⨿ X ⟶ Y := coprod.desc f₁ f₂
  have hq_le : q.hom ≤ (codiag ≫ f₂).hom := by
    refine coprod_hom_le_of_inl_inr.{u} ?_ ?_
    · intro ⟨x⟩
      have hx₁ : (inl ≫ q).hom ⟨x⟩ = uliftFinThreeHomOne ⟨x⟩ :=
        ConcreteCategory.congr_hom (C := Frm.{u}) (coprod.inl_desc f₁ f₂) ⟨x⟩
      have hx₂ : (inl ≫ (codiag ≫ f₂)).hom ⟨x⟩ = uliftFinThreeHomTwo ⟨x⟩ := by
        rw [← Category.assoc]
        exact ConcreteCategory.congr_hom (C := Frm.{u})
          (by simp [inl, codiag] : (inl ≫ codiag) ≫ f₂ = f₂) ⟨x⟩
      rw [hx₁, hx₂]
      change decide (x = 2) ≤ decide ((1 : Fin 3) ≤ x)
      fin_cases x <;> decide
    · intro ⟨x⟩
      have hx₁ : (inr ≫ q).hom ⟨x⟩ = uliftFinThreeHomTwo ⟨x⟩ :=
        ConcreteCategory.congr_hom (C := Frm.{u}) (coprod.inr_desc f₁ f₂) ⟨x⟩
      have hx₂ : (inr ≫ (codiag ≫ f₂)).hom ⟨x⟩ = uliftFinThreeHomTwo ⟨x⟩ := by
        rw [← Category.assoc]
        exact ConcreteCategory.congr_hom (C := Frm.{u})
          (by simp [inr, codiag] : (inr ≫ codiag) ≫ f₂ = f₂) ⟨x⟩
      rw [hx₁, hx₂]
  have hq_inr : q.hom (inr.hom (ULift.up 1)) = ULift.up true :=
    ConcreteCategory.congr_hom (C := Frm.{u}) (coprod.inr_desc f₁ f₂) (ULift.up 1)
  have hq_inl : q.hom (inl.hom (ULift.up 1)) = ULift.up false :=
    ConcreteCategory.congr_hom (C := Frm.{u}) (coprod.inl_desc f₁ f₂) (ULift.up 1)
  have hq_adj : q.hom (codiag.hom.rightAdjoint (ULift.up 0)) ≤ ULift.up false :=
    (hq_le _).trans <|
      OrderHomClass.mono uliftFinThreeHomTwo (codiag.hom.apply_rightAdjoint_le (ULift.up 0))
  have hbad : (ULift.up.{u} true : ULift.{u} Bool) ≤ ULift.up false := by
    calc (ULift.up.{u} true : ULift.{u} Bool)
        = q.hom (inr.hom (ULift.up 1)) := hq_inr.symm
      _ ≤ q.hom (codiag.hom.rightAdjoint (ULift.up 0) ⊔ inl.hom (ULift.up 1)) :=
          OrderHomClass.mono q.hom hinr_le
      _ = q.hom (codiag.hom.rightAdjoint (ULift.up 0)) ⊔ q.hom (inl.hom (ULift.up 1)) :=
          map_sup q.hom _ _
      _ ≤ ULift.up false ⊔ ULift.up false := by
          rw [hq_inl]; exact sup_le_sup_right hq_adj _
      _ = ULift.up false := sup_idem _
  exact absurd (hbad : (true : Bool) ≤ false) (by decide)

/-- The three-element Sierpiński frame `Fin 3` is not Hausdorff. -/
theorem not_isHausdorffFrame_fin_three : ¬ IsHausdorffFrame (Fin 3) :=
  fun h ↦ not_isHausdorffFrame_ulift_fin_three.{0}
    ((OrderIso.isHausdorffFrame_iff
      ({ toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl } :
        Fin 3 ≃o ULift.{0} (Fin 3))).mp h)

end ClosedMapsAndHausdorffFrames

end Papers.arxiv_2606_21273
