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


public import PaperLib.Order.Category.FrameLimit
public import PaperLib.Order.FormalTopology.BasicCover
public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.UpperLower.Functoriality
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Order.Category.Frm
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Category.Semilat
public import Mathlib.Order.Ideal

/-!
# Ideal Generation, Direct-Image Functoriality, and Concrete Lattice Adjunctions

Order-ideal generation, direct/inverse image Galois connections, and concrete category adjunctions
under standard Lean axioms for *Locales in presheaf toposes vs. presheaves of locales*
(Vasileios Aravantinos-Sotiropoulos, Panagis Karazeris, Joshua Wrigley, `arXiv:2606.21273v1`).

1. **Ideal generation and functoriality**: generated ideals `idealSpan` ($\langle S \rangle$),
   binary-intersection stability `idealSpan_inter_of_isLowerSet` for downward-closed subsets and
   the counterexample `idealSpan_inter_ne_inf_fin_three` on `Fin 3`, direct and inverse ideal
   images `idealMap` ($f[-]$) and `idealComap` ($f^{-1}[-]$), Galois transfer
   `idealMap_le_iff_of_gc`, `gc_idealMap_idealComap` ($f[-] \dashv f^{-1}[-]$), `idealMapSupHom`,
   `idealMapFrameHom`, and `exists_idealComap_not_map_sup`.
2. **Ideal suprema and concrete category adjunctions**: `idealSup`, `idealSupFrameHom`,
   `powerSetAdjunction` ($P \dashv u : \mathbf{SupLat} \to \mathbf{Set}$), `lowerSetAdjunction`
   ($D \dashv u : \mathbf{SupLat} \to \mathbf{Pos}$), `idlSupLatAdjunction`
   ($\mathrm{Idl} \dashv u : \mathbf{SupLat} \to \mathbf{JSLat}$), `idlFrmAdjunction`
   ($\mathrm{Idl} \dashv u : \mathbf{Frm} \to \mathbf{BddDistLat}$), and the five-element diamond
   lattice `DiamondM3` ($M_3$) witnessing `not_distrib_ideal_diamondM3`.

## Main declarations

- `Papers.arxiv_2606_21273.idealSpan`,
  `Papers.arxiv_2606_21273.idealSpan_inter_of_isLowerSet`,
  `Papers.arxiv_2606_21273.idealSpan_inter_ne_inf_fin_three`
- `Papers.arxiv_2606_21273.idealMap`, `Papers.arxiv_2606_21273.idealMapOrderHom`,
  `Papers.arxiv_2606_21273.idealMap_le_iff_of_gc`, `Papers.arxiv_2606_21273.idealComap`,
  `Papers.arxiv_2606_21273.gc_idealMap_idealComap`,
  `Papers.arxiv_2606_21273.idealMapSupHom`, `Papers.arxiv_2606_21273.idealMapFrameHom`,
  `Papers.arxiv_2606_21273.exists_idealComap_not_map_sup`
- `Papers.arxiv_2606_21273.idealSup`, `Papers.arxiv_2606_21273.idealSupFrameHom`,
  `Papers.arxiv_2606_21273.gc_idealSup_principal`, `Papers.arxiv_2606_21273.idealSup_principal`
- `Papers.arxiv_2606_21273.powerSetFunctor`, `Papers.arxiv_2606_21273.forgetSupLatToType`,
  `Papers.arxiv_2606_21273.powerSetAdjunction`,
  `Papers.arxiv_2606_21273.lowerSetFunctor`, `Papers.arxiv_2606_21273.forgetSupLatToPartOrd`,
  `Papers.arxiv_2606_21273.lowerSetAdjunction`,
  `Papers.arxiv_2606_21273.idlSupLatFunctor`,
  `Papers.arxiv_2606_21273.forgetSupLatToSemilatSup`,
  `Papers.arxiv_2606_21273.idlSupLatAdjunction`,
  `Papers.arxiv_2606_21273.idlFrmFunctor`, `Papers.arxiv_2606_21273.forgetFrmToBddDistLat`,
  `Papers.arxiv_2606_21273.idlFrmAdjunction`, `Papers.arxiv_2606_21273.DiamondM3`,
  `Papers.arxiv_2606_21273.not_distrib_ideal_diamondM3`

## Source correspondence

- Section 1 (`internal_frames.tex`, lines 190–201): ideals $\mathrm{Idl}\, L$, generated ideals
  $\langle S \rangle$ (`idealSpan`), direct and inverse images $f[-] \dashv f^{-1}[-]$
  (`idealMap`, `idealComap`, `gc_idealMap_idealComap`, `idealMapFrameHom`).
- Section 2 (`internal_frames.tex`, Corollaries 2.4, 2.6, 2.9, lines 449–475, 529–539): concrete
  base adjunctions `powerSetAdjunction`, `lowerSetAdjunction`, `idlSupLatAdjunction`, and
  `idlFrmAdjunction`, together with `forgetFrmToSemilatSup` and `forgetFrmToPartOrd`.
- Section 3.2 (`internal_frames.tex`, Lemma 3.6, lines 745–755): `idealSpan_inter_of_isLowerSet`.

## Formalization Notes

- Section 1 (`internal_frames.tex`, line 200) writes that for a morphism $f : L \to M$ of
  distributive lattices, $f^{-1}[-]$ is a frame morphism. In fact $f^{-1}[-]$ is the right adjoint
  in $f[-] \dashv f^{-1}[-]$ and need not preserve binary joins (`exists_idealComap_not_map_sup` on
  the diagonal `BoundedLatticeHom Bool (Bool × Bool)`), whereas the direct-image map $f[-]$ is a
  frame homomorphism (`idealMapFrameHom`) when $f$ is a bounded lattice homomorphism.
- Section 2, Corollary 2.9 (`internal_frames.tex`, line 537) writes an adjunction
  $\mathrm{Idl} \dashv u : \mathbf{Frm} \to \mathbf{JSLat}$. For a general bounded join-semilattice
  (or even a non-distributive bounded lattice such as $M_3$), $\mathrm{Idl}(L)$ need not satisfy
  distributivity (`not_distrib_ideal_diamondM3`); the adjunction lands in $\mathbf{SupLat}$ on
  $\mathbf{JSLat}$ (`idlSupLatAdjunction`) and restricts to $\mathbf{Frm}$ on
  $\mathbf{BddDistLat}$ (`idlFrmAdjunction`).
- Section 3.2, Lemma 3.6 (`internal_frames.tex`, lines 745–755) states
  $\langle S \cap T \rangle = \langle S \rangle \cap \langle T \rangle$ for arbitrary subsets
  $S, T \subseteq L$ of a distributive lattice, using $s_i \wedge t_j \in S \cap T$ in the proof.
  Without downward closure of $S$ and $T$, this fails on the bounded distributive lattice `Fin 3`
  (`idealSpan_inter_ne_inf_fin_three`); it holds whenever $S$ and $T$ are lower sets
  (`idealSpan_inter_of_isLowerSet`), which covers all unions of ideals used downstream.
-/

@[expose] public section

universe u

open CategoryTheory

namespace Papers.arxiv_2606_21273

/-! ### 1. Ideal Generation, Direct and Inverse Images, and Galois Transfer -/

section IdealSpan

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The order ideal $\langle S \rangle$ generated by a subset $S \subseteq L$ of a join-semilattice
with bottom, consisting of all elements bounded above by a finite join of elements of $S$. -/
def idealSpan (S : Set L) : Order.Ideal L where
  carrier := {x : L | ∃ F : Finset L, (F : Set L) ⊆ S ∧ x ≤ F.sup id}
  lower' := by rintro x y hyx ⟨F, hFS, hxF⟩; exact ⟨F, hFS, hyx.trans hxF⟩
  nonempty' := by exact ⟨⊥, ∅, by simp, by simp⟩
  directed' := by
    classical
    rintro x ⟨F₁, hF₁, hx⟩ y ⟨F₂, hF₂, hy⟩
    refine ⟨x ⊔ y, ⟨F₁ ∪ F₂, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂
    · rw [Finset.sup_union]; exact sup_le_sup hx hy

theorem idealSpan_def (S : Set L) :
    (idealSpan S : Set L) = {x : L | ∃ F : Finset L, (F : Set L) ⊆ S ∧ x ≤ F.sup id} := rfl
@[simp, grind =] theorem mem_idealSpan_iff {S : Set L} {x : L} :
    x ∈ idealSpan S ↔ ∃ F : Finset L, (F : Set L) ⊆ S ∧ x ≤ F.sup id := Iff.rfl

/-- Every generator in `S` belongs to `idealSpan S`. -/
theorem subset_idealSpan (S : Set L) : S ⊆ (idealSpan S : Set L) := fun x hx ↦
  ⟨{x}, by simpa using hx, by simp⟩

/-- `idealSpan S` is the least ideal containing `S`. -/
@[simp, grind =] theorem idealSpan_le_iff {S : Set L} {I : Order.Ideal L} :
    idealSpan S ≤ I ↔ S ⊆ (I : Set L) := by
  refine ⟨fun h ↦ (subset_idealSpan S).trans h, fun h x ⟨F, hFS, hxF⟩ ↦ ?_⟩
  exact I.lower hxF ((Order.Ideal.finsetSup_mem_iff I).mpr fun a ha ↦ h (hFS ha))

/-- Monotone Galois connection between `idealSpan` and underlying-set coercion. -/
theorem gc_idealSpan_coe : GaloisConnection (idealSpan (L := L)) SetLike.coe :=
  fun _ _ ↦ idealSpan_le_iff

@[simp, grind =] theorem idealSpan_coe (I : Order.Ideal L) : idealSpan (I : Set L) = I :=
  le_antisymm (idealSpan_le_iff.mpr Set.Subset.rfl) (subset_idealSpan (I : Set L))

@[simp, grind =] theorem idealSpan_empty : idealSpan (∅ : Set L) = ⊥ :=
  le_antisymm (idealSpan_le_iff.mpr (Set.empty_subset _)) bot_le

@[simp, grind =] theorem idealSpan_singleton (x : L) :
    idealSpan ({x} : Set L) = Order.Ideal.principal x :=
  le_antisymm
    (idealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr Order.Ideal.mem_principal_self))
    (Order.Ideal.principal_le_iff.mpr (subset_idealSpan _ (Set.mem_singleton x)))

/-- `idealSpan` is monotone with respect to subset inclusion. -/
theorem idealSpan_mono {S T : Set L} (hST : S ⊆ T) : idealSpan S ≤ idealSpan T :=
  gc_idealSpan_coe.monotone_l hST

/-- `idealSpan` sends binary unions to binary joins of ideals. -/
theorem idealSpan_union (S T : Set L) : idealSpan (S ∪ T) = idealSpan S ⊔ idealSpan T :=
  gc_idealSpan_coe.l_sup

/-- `idealSpan` sends arbitrary indexed unions to indexed suprema of ideals. -/
theorem idealSpan_iUnion {ι : Sort*} (f : ι → Set L) :
    idealSpan (⋃ i, f i) = ⨆ i, idealSpan (f i) := by
  simpa only [Set.iSup_eq_iUnion] using gc_idealSpan_coe.l_iSup (f := f)

/-- Every indexed join of ideals equals `idealSpan` of the union of their underlying sets. -/
theorem iSup_eq_idealSpan_iUnion {ι : Sort*} (J : ι → Order.Ideal L) :
    (⨆ i, J i) = idealSpan (⋃ i, (J i : Set L)) := by
  rw [idealSpan_iUnion]; simp_rw [idealSpan_coe]

/-- Every ideal is the supremum of the principal ideals of its elements. -/
theorem eq_iSup_principal (I : Order.Ideal L) : I = ⨆ x ∈ I, Order.Ideal.principal x :=
  le_antisymm (fun x hx ↦ le_iSup₂ (f := fun (y : L) (_ : y ∈ I) ↦ Order.Ideal.principal y) x hx
    Order.Ideal.mem_principal_self) (iSup₂_le fun _ hx ↦ Order.Ideal.principal_le_iff.mpr hx)

/-- Two `sSupHom`s out of `Order.Ideal L` are equal if they agree on all principal ideals. -/
theorem sSupHom_ideal_ext {M : Type*} [CompleteLattice M]
    {φ₁ φ₂ : sSupHom (Order.Ideal L) M}
    (h : ∀ x : L, φ₁ (Order.Ideal.principal x) = φ₂ (Order.Ideal.principal x)) :
    φ₁ = φ₂ := by
  ext I
  conv_lhs => rw [eq_iSup_principal I]
  conv_rhs => rw [eq_iSup_principal I]
  simp_rw [map_iSup, h]

end IdealSpan

section IdealSpanDistrib

/-- In a distributive lattice with bottom, `idealSpan` commutes with binary intersections of
downward-closed subsets (`IsLowerSet`). -/
theorem idealSpan_inter_of_isLowerSet {L : Type u} [DistribLattice L] [OrderBot L]
    {S T : Set L} (hS : IsLowerSet S) (hT : IsLowerSet T) :
    idealSpan (S ∩ T) = idealSpan S ⊓ idealSpan T := by
  refine le_antisymm
    (le_inf (idealSpan_mono Set.inter_subset_left) (idealSpan_mono Set.inter_subset_right)) ?_
  rintro x ⟨⟨F₁, hF₁, hx₁⟩, ⟨F₂, hF₂, hx₂⟩⟩
  have hle₁ : x ≤ F₁.sup (fun a ↦ x ⊓ a) :=
    (le_inf le_rfl hx₁).trans_eq (F₁.sup_inf_distrib_left id x)
  refine (idealSpan (S ∩ T)).lower hle₁ ((Order.Ideal.finsetSup_mem_iff _).mpr fun a ha ↦ ?_)
  have hle₂ : x ⊓ a ≤ F₂.sup (fun b ↦ (x ⊓ a) ⊓ b) :=
    (le_inf le_rfl (inf_le_left.trans hx₂)).trans_eq (F₂.sup_inf_distrib_left id (x ⊓ a))
  refine (idealSpan (S ∩ T)).lower hle₂ ((Order.Ideal.finsetSup_mem_iff _).mpr fun b hb ↦ ?_)
  exact subset_idealSpan (S ∩ T)
    ⟨hS (inf_le_left.trans inf_le_right) (hF₁ ha), hT inf_le_right (hF₂ hb)⟩

/-- Without downward-closure hypotheses, `idealSpan (S ∩ T) = idealSpan S ⊓ idealSpan T` fails on
the bounded distributive lattice `Fin 3` (e.g. for `S = {1}` and `T = {2}`). -/
theorem idealSpan_inter_ne_inf_fin_three :
    ∃ S T : Set (Fin 3), idealSpan (S ∩ T) ≠ idealSpan S ⊓ idealSpan T := by
  refine ⟨{1}, {2}, fun h ↦ ?_⟩
  have hmem : (1 : Fin 3) ∈ idealSpan ({1} : Set (Fin 3)) ⊓ idealSpan ({2} : Set (Fin 3)) :=
    ⟨subset_idealSpan _ (Set.mem_singleton 1),
      (idealSpan ({2} : Set (Fin 3))).lower (by decide : (1 : Fin 3) ≤ 2)
        (subset_idealSpan _ (Set.mem_singleton 2))⟩
  rw [← h] at hmem
  have hemp : ({1} : Set (Fin 3)) ∩ {2} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hx⟩; exact absurd hx (by decide)
  rw [hemp, idealSpan_empty] at hmem
  exact absurd (Order.Ideal.mem_principal.mp hmem) (by decide)

end IdealSpanDistrib

section IdealMapAndComap

variable {L M N : Type u} [SemilatticeSup L] [OrderBot L] [SemilatticeSup M] [OrderBot M]
  [SemilatticeSup N] [OrderBot N]

/-- Direct-image ideal $f[I] = \{y \in M \mid \exists x \in I,\; y \le f(x)\}$ of an order ideal
$I$ along a monotone map $f : L \to_{\mathrm{o}} M$. -/
def idealMap (f : L →o M) (I : Order.Ideal L) : Order.Ideal M where
  carrier := {y : M | ∃ x ∈ I, y ≤ f x}
  lower' := by rintro y z hzy ⟨x, hx, hyfx⟩; exact ⟨x, hx, hzy.trans hyfx⟩
  nonempty' := by exact ⟨⊥, ⊥, I.bot_mem, bot_le⟩
  directed' := by
    rintro y₁ ⟨x₁, hx₁, hy₁⟩ y₂ ⟨x₂, hx₂, hy₂⟩
    exact ⟨y₁ ⊔ y₂, ⟨x₁ ⊔ x₂, I.sup_mem hx₁ hx₂,
      sup_le (hy₁.trans (f.monotone le_sup_left)) (hy₂.trans (f.monotone le_sup_right))⟩,
      le_sup_left, le_sup_right⟩

theorem idealMap_def (f : L →o M) (I : Order.Ideal L) :
    (idealMap f I : Set M) = {y : M | ∃ x ∈ I, y ≤ f x} := rfl
@[simp, grind =] theorem mem_idealMap_iff {f : L →o M} {I : Order.Ideal L} {y : M} :
    y ∈ idealMap f I ↔ ∃ x ∈ I, y ≤ f x := Iff.rfl

/-- `idealMap f I` coincides with the ideal generated by `f '' I`. -/
theorem idealMap_eq_idealSpan_image (f : L →o M) (I : Order.Ideal L) :
    idealMap f I = idealSpan (f '' (I : Set L)) := by
  refine le_antisymm ?_ (idealSpan_le_iff.mpr ?_)
  · rintro y ⟨x, hx, hy⟩
    exact (idealSpan (f '' (I : Set L))).lower hy (subset_idealSpan _ ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, le_rfl⟩

@[simp, grind =] theorem idealMap_id (I : Order.Ideal L) :
    idealMap (OrderHom.id : L →o L) I = I := by
  ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ I.lower hxy hy, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- Covariant composition law `idealMap (g.comp f) I = idealMap g (idealMap f I)`. -/
theorem idealMap_comp (g : M →o N) (f : L →o M) (I : Order.Ideal L) :
    idealMap (g.comp f) I = idealMap g (idealMap f I) := by
  ext z; simp only [SetLike.mem_coe, mem_idealMap_iff]
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨f x, ⟨x, hx, le_rfl⟩, hz⟩,
    fun ⟨y, ⟨x, hx, hy⟩, hz⟩ ↦ ⟨x, hx, hz.trans (g.monotone hy)⟩⟩

@[simp, grind =] theorem idealMap_principal (f : L →o M) (x : L) :
    idealMap f (Order.Ideal.principal x) = Order.Ideal.principal (f x) := by
  ext y; simp only [SetLike.mem_coe, mem_idealMap_iff, Order.Ideal.mem_principal]
  exact ⟨fun ⟨z, hzx, hy⟩ ↦ hy.trans (f.monotone hzx), fun hy ↦ ⟨x, le_rfl, hy⟩⟩

/-- For any bottom-preserving monotone homomorphism `f`, `idealMap (f : L →o M) ⊥ = ⊥`. -/
@[simp] theorem idealMap_bot {F : Type*} [FunLike F L M] [OrderHomClass F L M] [BotHomClass F L M]
    (f : F) : idealMap (f : L →o M) ⊥ = ⊥ := by
  rw [← Order.Ideal.principal_bot, idealMap_principal, OrderHomClass.coe_coe, map_bot,
    Order.Ideal.principal_bot]

/-- `idealMap f` is monotone in its ideal argument. -/
theorem idealMap_mono (f : L →o M) {I₁ I₂ : Order.Ideal L} (h : I₁ ≤ I₂) :
    idealMap f I₁ ≤ idealMap f I₂ := fun _ ⟨x, hx, hy⟩ ↦ ⟨x, h hx, hy⟩

/-- Pointwise inequality of monotone maps induces inclusion of direct-image ideals. -/
theorem idealMap_mono_left {f₁ f₂ : L →o M} (hf : f₁ ≤ f₂) (I : Order.Ideal L) :
    idealMap f₁ I ≤ idealMap f₂ I := fun _ ⟨x, hx, hy⟩ ↦ ⟨x, hx, hy.trans (hf x)⟩

/-- `idealMap f` bundled as `Order.Ideal L →o Order.Ideal M`. -/
def idealMapOrderHom (f : L →o M) : Order.Ideal L →o Order.Ideal M where
  toFun := idealMap f
  monotone' _ _ h := idealMap_mono f h

theorem idealMapOrderHom_def (f : L →o M) :
    idealMapOrderHom f = ⟨idealMap f, fun _ _ h ↦ idealMap_mono f h⟩ := rfl
@[simp, grind =] theorem idealMapOrderHom_apply (f : L →o M) (I : Order.Ideal L) :
    idealMapOrderHom f I = idealMap f I := rfl

/-- For any binary-join-preserving homomorphism `f`, `idealMap` preserves binary joins `⊔`. -/
theorem idealMap_sup {F : Type*} [FunLike F L M] [SupHomClass F L M]
    (f : F) (I₁ I₂ : Order.Ideal L) :
    idealMap (f : L →o M) (I₁ ⊔ I₂) =
      idealMap (f : L →o M) I₁ ⊔ idealMap (f : L →o M) I₂ := by
  refine le_antisymm ?_ (sup_le (idealMap_mono _ le_sup_left) (idealMap_mono _ le_sup_right))
  rintro y ⟨x, ⟨x₁, hx₁, x₂, hx₂, hx⟩, hy⟩
  exact ⟨f x₁, ⟨x₁, hx₁, le_rfl⟩, f x₂, ⟨x₂, hx₂, le_rfl⟩,
    hy.trans ((OrderHomClass.mono f hx).trans_eq (map_sup f x₁ x₂))⟩

/-- Galois connection transfer to ideal direct images: if $g \dashv f$ between $M$ and $L$, then
`idealMap g J ≤ I ↔ J ≤ idealMap f I`. -/
theorem idealMap_le_iff_of_gc {g : M →o L} {f : L →o M} (hgc : GaloisConnection g f)
    {J : Order.Ideal M} {I : Order.Ideal L} :
    idealMap g J ≤ I ↔ J ≤ idealMap f I := by
  refine ⟨fun h y hy ↦ ⟨g y, h ⟨y, hy, le_rfl⟩, (hgc y (g y)).mp le_rfl⟩,
    fun h x ⟨y, hy, hxgy⟩ ↦ ?_⟩
  obtain ⟨z, hzI, hyfz⟩ := h hy
  exact I.lower (hxgy.trans ((hgc y z).mpr hyfz)) hzI

/-- A Galois connection $g \dashv f$ lifts to `idealMap g ⊣ idealMap f` on ideals. -/
theorem gc_idealMap_of_gc {g : M →o L} {f : L →o M} (hgc : GaloisConnection g f) :
    GaloisConnection (idealMap g) (idealMap f) := fun _ _ ↦ idealMap_le_iff_of_gc hgc

/-- Unbundled monotone-function version of the Galois transfer on ideal direct images. -/
theorem idealMap_mk_le_iff_of_gc {g : M → L} {f : L → M} (hg : Monotone g) (hf : Monotone f)
    (hgc : GaloisConnection g f) {J : Order.Ideal M} {I : Order.Ideal L} :
    idealMap ⟨g, hg⟩ J ≤ I ↔ J ≤ idealMap ⟨f, hf⟩ I :=
  idealMap_le_iff_of_gc (g := ⟨g, hg⟩) (f := ⟨f, hf⟩) hgc

/-- Inverse-image ideal $f^{-1}[J]$ of an ideal $J \subseteq M$ along a `SupBotHom L M`. -/
def idealComap (f : SupBotHom L M) (J : Order.Ideal M) : Order.Ideal L where
  carrier := f ⁻¹' (J : Set M)
  lower' := by intro x y hyx hx; exact J.lower (OrderHomClass.mono f hyx) hx
  nonempty' := by refine ⟨⊥, ?_⟩; change f ⊥ ∈ J; rw [map_bot]; exact J.bot_mem
  directed' := by
    intro x hx y hy; refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
    change f (x ⊔ y) ∈ J; rw [map_sup]; exact J.sup_mem hx hy

theorem idealComap_def (f : SupBotHom L M) (J : Order.Ideal M) :
    (idealComap f J : Set L) = f ⁻¹' (J : Set M) := rfl
@[simp, grind =] theorem mem_idealComap_iff {f : SupBotHom L M} {J : Order.Ideal M} {x : L} :
    x ∈ idealComap f J ↔ f x ∈ J := Iff.rfl
@[simp, grind =] theorem idealComap_id (I : Order.Ideal L) :
    idealComap (SupBotHom.id L) I = I := by ext x; rfl

/-- Contravariant functoriality of `idealComap` under composition of `SupBotHom`s. -/
theorem idealComap_comp (g : SupBotHom M N) (f : SupBotHom L M) (K : Order.Ideal N) :
    idealComap (g.comp f) K = idealComap f (idealComap g K) := rfl

/-- Fundamental adjunction $f[-] \dashv f^{-1}[-]$ (`idealMap ⊣ idealComap`) for any
`f : SupBotHom L M`. -/
theorem gc_idealMap_idealComap (f : SupBotHom L M) :
    GaloisConnection (idealMap (f : L →o M)) (idealComap f) :=
  fun _ J ↦ ⟨fun h _ hx ↦ h ⟨_, hx, le_rfl⟩, fun h _ ⟨_, hx, hyfx⟩ ↦ J.lower hyfx (h hx)⟩

/-- `idealMap` along `f : SupBotHom L M` bundled as a supremum-preserving map `sSupHom`. -/
def idealMapSupHom (f : SupBotHom L M) : sSupHom (Order.Ideal L) (Order.Ideal M) where
  toFun := idealMap (f : L →o M)
  map_sSup' 𝒮 := by simpa only [sSup_image] using (gc_idealMap_idealComap f).l_sSup

theorem idealMapSupHom_def (f : SupBotHom L M) :
    ⇑(idealMapSupHom f) = idealMap (f : L →o M) := rfl
@[simp, grind =] theorem idealMapSupHom_apply (f : SupBotHom L M) (I : Order.Ideal L) :
    idealMapSupHom f I = idealMap (f : L →o M) I := rfl
@[simp] theorem idealMapSupHom_id :
    idealMapSupHom (SupBotHom.id L) = sSupHom.id (Order.Ideal L) := by
  ext I : 1; exact idealMap_id I

/-- `idealMapSupHom` preserves composition of `SupBotHom`s. -/
theorem idealMapSupHom_comp (g : SupBotHom M N) (f : SupBotHom L M) :
    idealMapSupHom (g.comp f) = (idealMapSupHom g).comp (idealMapSupHom f) := by
  ext I : 1; exact idealMap_comp (g : M →o N) (f : L →o M) I

end IdealMapAndComap

section IdealMapFrameHom

/-- For a bounded lattice homomorphism `f : BoundedLatticeHom L M` between bounded distributive
lattices, the direct-image map `idealMap` is a frame homomorphism `FrameHom`. -/
def idealMapFrameHom {L M : Type u} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] (f : BoundedLatticeHom L M) :
    FrameHom (Order.Ideal L) (Order.Ideal M) where
  toFun := idealMap (f : L →o M)
  map_inf' I₁ I₂ := by
    refine le_antisymm
      (le_inf (idealMap_mono _ inf_le_left) (idealMap_mono _ inf_le_right)) ?_
    rintro y ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
    exact ⟨x₁ ⊓ x₂, ⟨I₁.lower inf_le_left hx₁, I₂.lower inf_le_right hx₂⟩,
      (le_inf hy₁ hy₂).trans_eq (map_inf f x₁ x₂).symm⟩
  map_top' := by
    refine top_unique fun y _ ↦ ⟨⊤, trivial, ?_⟩
    change y ≤ f ⊤; rw [map_top]; exact le_top
  map_sSup' 𝒮 := (idealMapSupHom f.toSupBotHom).map_sSup' 𝒮

theorem idealMapFrameHom_def {L M : Type u} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] (f : BoundedLatticeHom L M) :
    ⇑(idealMapFrameHom f) = idealMap (f : L →o M) := rfl
@[simp, grind =] theorem idealMapFrameHom_apply {L M : Type u} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] (f : BoundedLatticeHom L M) (I : Order.Ideal L) :
    idealMapFrameHom f I = idealMap (f : L →o M) I := rfl
@[simp] theorem idealMapFrameHom_id {L : Type u} [DistribLattice L] [BoundedOrder L] :
    idealMapFrameHom (BoundedLatticeHom.id L) = FrameHom.id (Order.Ideal L) := by
  ext I : 1; exact idealMap_id I

/-- `idealMapFrameHom` preserves composition of `BoundedLatticeHom`s. -/
theorem idealMapFrameHom_comp {L M N : Type u} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] [DistribLattice N] [BoundedOrder N]
    (g : BoundedLatticeHom M N) (f : BoundedLatticeHom L M) :
    idealMapFrameHom (g.comp f) = (idealMapFrameHom g).comp (idealMapFrameHom f) := by
  ext I : 1; exact idealMap_comp (g : M →o N) (f : L →o M) I

private def boolDiagHom : BoundedLatticeHom Bool (Bool × Bool) where
  toFun b := (b, b)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Counterexample showing that for a bounded lattice homomorphism `f : BoundedLatticeHom L M`
between bounded distributive lattices, `idealComap` need not preserve binary joins `⊔`. -/
theorem exists_idealComap_not_map_sup :
    ∃ (f : BoundedLatticeHom Bool (Bool × Bool)) (J₁ J₂ : Order.Ideal (Bool × Bool)),
      idealComap f.toSupBotHom (J₁ ⊔ J₂) ≠
        idealComap f.toSupBotHom J₁ ⊔ idealComap f.toSupBotHom J₂ := by
  refine ⟨boolDiagHom, Order.Ideal.principal (true, false), Order.Ideal.principal (false, true),
    fun h ↦ ?_⟩
  have hmem : true ∈ idealComap boolDiagHom.toSupBotHom
      (Order.Ideal.principal (true, false) ⊔ Order.Ideal.principal (false, true)) :=
    mem_idealComap_iff.mpr ⟨(true, false), Order.Ideal.mem_principal_self,
      (false, true), Order.Ideal.mem_principal_self, le_rfl⟩
  rw [h, Order.Ideal.mem_sup] at hmem
  obtain ⟨b₁, hb₁, b₂, hb₂, hle⟩ := hmem
  have hb₁_eq : b₁ = false := by
    have h₁ : (b₁, b₁) ≤ (true, false) := Order.Ideal.mem_principal.mp hb₁
    cases b₁
    · rfl
    · exact absurd h₁.2 (by decide)
  have hb₂_eq : b₂ = false := by
    have h₂ : (b₂, b₂) ≤ (false, true) := Order.Ideal.mem_principal.mp hb₂
    cases b₂
    · rfl
    · exact absurd h₂.1 (by decide)
  rw [hb₁_eq, hb₂_eq] at hle
  exact absurd hle (by decide)

end IdealMapFrameHom

/-! ### 2. Ideal Supremum Homomorphisms and Concrete Category Adjunctions -/

section IdealSup

private lemma gc_sSup_principal {L : Type u} [CompleteLattice L] :
    GaloisConnection (fun I : Order.Ideal L ↦ sSup (I : Set L)) Order.Ideal.principal :=
  fun _ _ ↦ ⟨fun h _ hy ↦ (le_sSup hy).trans h, fun h ↦ sSup_le fun _ hy ↦ h hy⟩

/-- The supremum homomorphism $\bigvee : \mathrm{Idl}(L) \to L$ sending an order ideal $I$ of a
complete lattice $L$ to $\sup I$. -/
def idealSup {L : Type u} [CompleteLattice L] : sSupHom (Order.Ideal L) L where
  toFun I := sSup (I : Set L)
  map_sSup' 𝒮 := by simpa only [sSup_image] using (gc_sSup_principal (L := L)).l_sSup

theorem idealSup_def {L : Type u} [CompleteLattice L] (I : Order.Ideal L) :
    idealSup I = sSup (I : Set L) := rfl
@[grind =] theorem idealSup_apply {L : Type u} [CompleteLattice L] (I : Order.Ideal L) :
    idealSup I = sSup (I : Set L) := rfl

/-- `idealSup` is left adjoint to `Order.Ideal.principal` on any complete lattice `L`. -/
theorem gc_idealSup_principal {L : Type u} [CompleteLattice L] :
    GaloisConnection (idealSup (L := L)) Order.Ideal.principal := gc_sSup_principal

@[simp, grind =] theorem idealSup_principal {L : Type u} [CompleteLattice L] (x : L) :
    idealSup (Order.Ideal.principal x) = x :=
  le_antisymm (sSup_le fun _ hy ↦ hy) (le_sSup Order.Ideal.mem_principal_self)

@[simp, grind =] theorem idealSup_idealSpan {L : Type u} [CompleteLattice L] (S : Set L) :
    idealSup (idealSpan S) = sSup S :=
  le_antisymm
    (sSup_le fun _ ⟨_, hFS, hxF⟩ ↦ hxF.trans (Finset.sup_le fun _ ha ↦ le_sSup (hFS ha)))
    (sSup_le fun _ hx ↦ le_sSup (subset_idealSpan S hx))

/-- Naturality of `idealSup` with respect to any `sSupHom` $\varphi : L \to M$. -/
theorem idealSup_idealMap {L M : Type u} [CompleteLattice L] [CompleteLattice M]
    (φ : sSupHom L M) (I : Order.Ideal L) :
    idealSup (idealMap (φ : L →o M) I) = φ (idealSup I) := by
  refine le_antisymm (sSup_le fun _ ⟨x, hx, hy⟩ ↦ hy.trans (OrderHomClass.mono φ (le_sSup hx))) ?_
  rw [idealSup_apply, map_sSup]
  exact sSup_le <| by rintro _ ⟨x, hx, rfl⟩; exact le_sSup (mem_idealMap_iff.mpr ⟨x, hx, le_rfl⟩)

/-- On a frame `L`, the ideal supremum map $\bigvee : \mathrm{Idl}(L) \to L$ is a frame
homomorphism. -/
def idealSupFrameHom {L : Type u} [Order.Frame L] : FrameHom (Order.Ideal L) L where
  toFun := idealSup
  map_inf' I J := by
    refine le_antisymm
      (le_inf (sSup_le_sSup Set.inter_subset_left) (sSup_le_sSup Set.inter_subset_right)) ?_
    calc sSup (I : Set L) ⊓ sSup (J : Set L)
        = ⨆ x ∈ (I : Set L), x ⊓ sSup (J : Set L) := sSup_inf_eq
      _ = ⨆ x ∈ (I : Set L), ⨆ y ∈ (J : Set L), x ⊓ y :=
          iSup_congr fun _ ↦ iSup_congr fun _ ↦ inf_sSup_eq
      _ ≤ sSup ((I ⊓ J : Order.Ideal L) : Set L) :=
          iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
            le_sSup ⟨I.lower inf_le_left hx, J.lower inf_le_right hy⟩
  map_top' := by change sSup ((⊤ : Order.Ideal L) : Set L) = ⊤; simp
  map_sSup' 𝒮 := idealSup.map_sSup' 𝒮

theorem idealSupFrameHom_def {L : Type u} [Order.Frame L] :
    ⇑(idealSupFrameHom (L := L)) = ⇑(idealSup (L := L)) := rfl
@[simp, grind =] theorem idealSupFrameHom_apply {L : Type u} [Order.Frame L] (I : Order.Ideal L) :
    idealSupFrameHom I = sSup (I : Set L) := rfl

end IdealSup

section ConcreteAdjunctions

/-- Direct-image `sSupHom` $S \mapsto f '' S$ between power-set suplattices. -/
def setImageSupHom {X Y : Type u} (f : X → Y) : sSupHom (Set X) (Set Y) where
  toFun S := f '' S
  map_sSup' 𝒮 := by
    have hgc : GaloisConnection (Set.image f) (Set.preimage f) := fun _ _ ↦ Set.image_subset_iff
    simpa only [sSup_image] using hgc.l_sSup

@[simp, grind =] theorem setImageSupHom_apply {X Y : Type u} (f : X → Y) (S : Set X) :
    setImageSupHom f S = f '' S := rfl

/-- Free suplattice extension $S \mapsto \sup (g '' S)$ of a map $g : X \to L$. -/
def setLiftSupHom {X L : Type u} [CompleteLattice L] (g : X → L) : sSupHom (Set X) L where
  toFun S := sSup (g '' S)
  map_sSup' 𝒮 := by
    have hgc : GaloisConnection (fun S : Set X ↦ sSup (g '' S)) (fun y : L ↦ {x : X | g x ≤ y}) :=
      fun _ _ ↦ sSup_le_iff.trans Set.forall_mem_image
    simpa only [sSup_image] using hgc.l_sSup

@[simp, grind =] theorem setLiftSupHom_apply {X L : Type u} [CompleteLattice L] (g : X → L)
    (S : Set X) : setLiftSupHom g S = sSup (g '' S) := rfl

/-- Covariant power-set functor $P : \mathbf{Set} \to \mathbf{SupLat}$. -/
def powerSetFunctor : Type u ⥤ FormalTopology.SupLat.{u} where
  obj X := FormalTopology.SupLat.of (Set X)
  map f := FormalTopology.SupLat.ofHom (setImageSupHom (f : _ → _))
  map_id _ := by ext S y; simp
  map_comp _ _ := by ext S z; simp

theorem powerSetFunctor_def (X : Type u) :
    powerSetFunctor.obj X = FormalTopology.SupLat.of (Set X) := rfl
@[grind =] theorem powerSetFunctor_obj (X : Type u) :
    (powerSetFunctor.obj X : Type u) = Set X := rfl
@[simp, grind =] theorem powerSetFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (S : Set X) :
    (powerSetFunctor.map f).hom S = (f : X → Y) '' S := rfl

/-- Forgetful functor $u : \mathbf{SupLat} \to \mathbf{Set}$. -/
def forgetSupLatToType : FormalTopology.SupLat.{u} ⥤ Type u where
  obj L := L.carrier
  map φ := TypeCat.ofHom (fun x ↦ φ.hom x)

theorem forgetSupLatToType_def (L : FormalTopology.SupLat.{u}) :
    forgetSupLatToType.obj L = (L : Type u) := rfl
@[grind =] theorem forgetSupLatToType_obj (L : FormalTopology.SupLat.{u}) :
    forgetSupLatToType.obj L = (L : Type u) := rfl
@[simp, grind =] theorem forgetSupLatToType_map_apply {L M : FormalTopology.SupLat.{u}}
    (φ : L ⟶ M) (x : L) : forgetSupLatToType.map φ x = φ.hom x := rfl

/-- Free suplattice adjunction $P \dashv u : \mathbf{SupLat} \to \mathbf{Set}$ between
`powerSetFunctor` and `forgetSupLatToType`. -/
def powerSetAdjunction : powerSetFunctor.{u} ⊣ forgetSupLatToType.{u} where
  unit :=
    { app := fun X ↦ TypeCat.ofHom (fun x : X ↦ ({x} : Set X))
      naturality := fun _ _ f ↦ by
        ext x
        change ({(f : _ → _) x} : Set _) = (f : _ → _) '' ({x} : Set _)
        simp }
  counit :=
    { app := fun L ↦ ⟨setLiftSupHom (X := L.carrier) (L := L.carrier) id⟩
      naturality := fun L M φ ↦ FormalTopology.SupLat.ext fun (S : Set L.carrier) ↦ by
        change sSup (id '' ((fun x : L.carrier ↦ φ.hom x) '' S)) = φ.hom (sSup (id '' S))
        rw [Set.image_id, Set.image_id]
        exact (map_sSup φ.hom S).symm }
  left_triangle_components X := FormalTopology.SupLat.ext fun (S : Set X) ↦ by
    change sSup (id '' ((fun x : X ↦ ({x} : Set X)) '' S)) = S
    rw [Set.image_id]
    ext y; simp
  right_triangle_components L := by
    ext (x : L.carrier)
    change sSup (id '' ({x} : Set L.carrier)) = x
    rw [Set.image_id]; simp

@[grind =] theorem powerSetAdjunction_unit_app_apply (X : Type u) (x : X) :
    powerSetAdjunction.unit.app X x = ({x} : Set X) := rfl
@[grind =] theorem powerSetAdjunction_counit_app_apply (L : FormalTopology.SupLat.{u})
    (S : Set L) : (powerSetAdjunction.counit.app L).hom S = sSup S := by
  change sSup (id '' S) = sSup S; rw [Set.image_id]

/-- Covariant down-closed subset functor $D : \mathbf{Pos} \to \mathbf{SupLat}$. -/
def lowerSetFunctor : PartOrd.{u} ⥤ FormalTopology.SupLat.{u} where
  obj P := FormalTopology.SupLat.of (LowerSet P)
  map f := FormalTopology.SupLat.ofHom (LowerSet.existsMap f.hom)
  map_id _ := by ext I x; simp
  map_comp _ _ := by ext I z; simp

theorem lowerSetFunctor_def (P : PartOrd.{u}) :
    lowerSetFunctor.obj P = FormalTopology.SupLat.of (LowerSet P) := rfl
@[grind =] theorem lowerSetFunctor_obj (P : PartOrd.{u}) :
    (lowerSetFunctor.obj P : Type u) = LowerSet P := rfl
@[simp, grind =] theorem lowerSetFunctor_map_apply {P Q : PartOrd.{u}} (f : P ⟶ Q)
    (I : LowerSet P) : (lowerSetFunctor.map f).hom I = LowerSet.existsMap f.hom I := rfl

/-- Forgetful functor $u : \mathbf{SupLat} \to \mathbf{Pos}$. -/
def forgetSupLatToPartOrd : FormalTopology.SupLat.{u} ⥤ PartOrd.{u} where
  obj L := PartOrd.of L.carrier
  map φ := PartOrd.ofHom (φ.hom : _ →o _)

theorem forgetSupLatToPartOrd_def (L : FormalTopology.SupLat.{u}) :
    forgetSupLatToPartOrd.obj L = PartOrd.of L := rfl
@[grind =] theorem forgetSupLatToPartOrd_obj (L : FormalTopology.SupLat.{u}) :
    (forgetSupLatToPartOrd.obj L : Type u) = L := rfl
@[simp, grind =] theorem forgetSupLatToPartOrd_map_apply {L M : FormalTopology.SupLat.{u}}
    (φ : L ⟶ M) (x : L) : forgetSupLatToPartOrd.map φ x = φ.hom x := rfl

/-- Down-set completion adjunction $D \dashv u : \mathbf{SupLat} \to \mathbf{Pos}$ between
`lowerSetFunctor` and `forgetSupLatToPartOrd`. -/
def lowerSetAdjunction : lowerSetFunctor.{u} ⊣ forgetSupLatToPartOrd.{u} where
  unit :=
    { app := fun P ↦ PartOrd.ofHom (LowerSet.iicOrderHom (α := P.carrier))
      naturality := fun _ _ f ↦ PartOrd.ext fun p ↦ (LowerSet.existsMap_Iic f.hom p).symm }
  counit :=
    { app := fun L ↦ ⟨LowerSet.liftSup (OrderHom.id : L.carrier →o L.carrier)⟩
      naturality := fun L M φ ↦ FormalTopology.SupLat.Hom.ext <|
        LowerSet.sSupHom_ext_Iic fun (x : L.carrier) ↦ by
          change LowerSet.liftSup (OrderHom.id : M.carrier →o M.carrier)
              (LowerSet.existsMap (φ.hom : L.carrier →o M.carrier) (LowerSet.Iic x)) =
            φ.hom (LowerSet.liftSup (OrderHom.id : L.carrier →o L.carrier) (LowerSet.Iic x))
          rw [LowerSet.existsMap_Iic, LowerSet.liftSup_Iic, LowerSet.liftSup_Iic]; rfl }
  left_triangle_components P := FormalTopology.SupLat.Hom.ext <|
    LowerSet.sSupHom_ext_Iic fun (p : P.carrier) ↦ by
      change LowerSet.liftSup (OrderHom.id : (LowerSet P.carrier) →o (LowerSet P.carrier))
          (LowerSet.existsMap (LowerSet.iicOrderHom (α := P.carrier)) (LowerSet.Iic p)) =
        LowerSet.Iic p
      rw [LowerSet.existsMap_Iic, LowerSet.liftSup_Iic]; rfl
  right_triangle_components L := PartOrd.ext fun (x : L.carrier) ↦ by
    change LowerSet.liftSup (OrderHom.id : L.carrier →o L.carrier) (LowerSet.Iic x) = x
    exact LowerSet.liftSup_Iic OrderHom.id x

@[grind =] theorem lowerSetAdjunction_unit_app_apply (P : PartOrd.{u}) (p : P) :
    lowerSetAdjunction.unit.app P p = LowerSet.Iic p := rfl
@[grind =] theorem lowerSetAdjunction_counit_app_apply (L : FormalTopology.SupLat.{u})
    (I : LowerSet L) : (lowerSetAdjunction.counit.app L).hom I = sSup (I : Set L) := by
  change LowerSet.liftSup (OrderHom.id : L.carrier →o L.carrier) I = sSup (I : Set L)
  rw [LowerSet.liftSup_def]; exact congrArg sSup (Set.image_id _)

/-- Principal-ideal map `Order.Ideal.principal` bundled as a `SupBotHom`. -/
def principalSupBotHom (L : Type u) [SemilatticeSup L] [OrderBot L] :
    SupBotHom L (Order.Ideal L) where
  toFun := Order.Ideal.principal
  map_sup' a b := by
    ext x
    simp only [Order.Ideal.coe_sup, Set.mem_ofPred_eq, SetLike.mem_coe, Order.Ideal.mem_principal]
    exact ⟨fun h ↦ ⟨a, le_rfl, b, le_rfl, h⟩,
      fun ⟨i, hia, j, hjb, hx⟩ ↦ hx.trans (sup_le_sup hia hjb)⟩
  map_bot' := Order.Ideal.principal_bot

theorem principalSupBotHom_def (L : Type u) [SemilatticeSup L] [OrderBot L] :
    ⇑(principalSupBotHom L) = Order.Ideal.principal := rfl
@[simp, grind =] theorem principalSupBotHom_apply {L : Type u} [SemilatticeSup L] [OrderBot L]
    (x : L) : principalSupBotHom L x = Order.Ideal.principal x := rfl

/-- Principal-ideal map `Order.Ideal.principal` bundled as a `BoundedLatticeHom` on a bounded
distributive lattice. -/
def principalBoundedLatticeHom (D : Type u) [DistribLattice D] [BoundedOrder D] :
    BoundedLatticeHom D (Order.Ideal D) where
  toFun := Order.Ideal.principal
  map_sup' := (principalSupBotHom D).map_sup'
  map_inf' a b := by ext x; simp [le_inf_iff]
  map_top' := Order.Ideal.principal_top
  map_bot' := Order.Ideal.principal_bot

theorem principalBoundedLatticeHom_def (D : Type u) [DistribLattice D] [BoundedOrder D] :
    ⇑(principalBoundedLatticeHom D) = Order.Ideal.principal := rfl
@[simp, grind =] theorem principalBoundedLatticeHom_apply {D : Type u} [DistribLattice D]
    [BoundedOrder D] (d : D) : principalBoundedLatticeHom D d = Order.Ideal.principal d := rfl

/-- Taking `idealSup` of the direct image of `I` along `principalSupBotHom L` recovers `I`. -/
theorem idealSup_idealMap_principal {L : Type u} [SemilatticeSup L] [OrderBot L]
    (I : Order.Ideal L) :
    idealSup (idealMap (principalSupBotHom L : L →o Order.Ideal L) I) = I :=
  le_antisymm
    (sSup_le fun _ ⟨_, hy, hK⟩ ↦ hK.trans (Order.Ideal.principal_le_iff.mpr hy))
    fun x hx ↦ le_sSup (s := (idealMap (principalSupBotHom L : L →o Order.Ideal L) I :
      Set (Order.Ideal L))) (mem_idealMap_iff.mpr ⟨x, hx, le_rfl⟩) Order.Ideal.mem_principal_self

/-- Covariant ideal functor $\mathrm{Idl} : \mathbf{JSLat} \to \mathbf{SupLat}$. -/
def idlSupLatFunctor : SemilatSupCat.{u} ⥤ FormalTopology.SupLat.{u} where
  obj X := FormalTopology.SupLat.of (Order.Ideal X)
  map f := FormalTopology.SupLat.ofHom
    (idealMapSupHom (ConcreteCategory.hom (C := SemilatSupCat.{u}) f))
  map_id _ := FormalTopology.SupLat.ext idealMap_id
  map_comp {X Y Z} f g := FormalTopology.SupLat.ext
    (idealMap_comp
      ((ConcreteCategory.hom (C := SemilatSupCat.{u}) g : SupBotHom Y Z) : (Y : Type u) →o Z)
      ((ConcreteCategory.hom (C := SemilatSupCat.{u}) f : SupBotHom X Y) : (X : Type u) →o Y))

theorem idlSupLatFunctor_def (X : SemilatSupCat.{u}) :
    idlSupLatFunctor.obj X = FormalTopology.SupLat.of (Order.Ideal X) := rfl
@[grind =] theorem idlSupLatFunctor_obj (X : SemilatSupCat.{u}) :
    (idlSupLatFunctor.obj X : Type u) = Order.Ideal X := rfl
@[simp, grind =] theorem idlSupLatFunctor_map_apply {X Y : SemilatSupCat.{u}} (f : X ⟶ Y)
    (I : Order.Ideal X) : (idlSupLatFunctor.map f).hom I =
      idealMap ((ConcreteCategory.hom (C := SemilatSupCat.{u}) f : SupBotHom X Y) :
        (X : Type u) →o (Y : Type u)) I := rfl

/-- Forgetful functor $u : \mathbf{SupLat} \to \mathbf{JSLat}$. -/
def forgetSupLatToSemilatSup : FormalTopology.SupLat.{u} ⥤ SemilatSupCat.{u} where
  obj L := SemilatSupCat.of L.carrier
  map φ := (φ.hom : SupBotHom _ _)

theorem forgetSupLatToSemilatSup_def (L : FormalTopology.SupLat.{u}) :
    forgetSupLatToSemilatSup.obj L = SemilatSupCat.of L := rfl
@[grind =] theorem forgetSupLatToSemilatSup_obj (L : FormalTopology.SupLat.{u}) :
    (forgetSupLatToSemilatSup.obj L : Type u) = L := rfl
@[simp, grind =] theorem forgetSupLatToSemilatSup_map_apply {L M : FormalTopology.SupLat.{u}}
    (φ : L ⟶ M) (x : L) : forgetSupLatToSemilatSup.map φ x = φ.hom x := rfl

/-- Ideal completion adjunction $\mathrm{Idl} \dashv u : \mathbf{SupLat} \to \mathbf{JSLat}$
between `idlSupLatFunctor` and `forgetSupLatToSemilatSup`. -/
def idlSupLatAdjunction : idlSupLatFunctor.{u} ⊣ forgetSupLatToSemilatSup.{u} where
  unit :=
    { app := fun X ↦ ConcreteCategory.ofHom (C := SemilatSupCat.{u}) (principalSupBotHom X.X)
      naturality := fun X Y f ↦ SupBotHom.ext fun x ↦
        (idealMap_principal
          ((ConcreteCategory.hom (C := SemilatSupCat.{u}) f : SupBotHom X Y) :
            X.X →o Y.X) x).symm }
  counit :=
    { app := fun L ↦ ⟨idealSup (L := L.carrier)⟩
      naturality := fun L M φ ↦ FormalTopology.SupLat.ext fun (I : Order.Ideal L.carrier) ↦
        idealSup_idealMap (L := L.carrier) (M := M.carrier) φ.hom I }
  left_triangle_components X := FormalTopology.SupLat.ext fun (I : Order.Ideal X.X) ↦
    idealSup_idealMap_principal I
  right_triangle_components L := SupBotHom.ext fun (x : L.carrier) ↦ idealSup_principal x

@[grind =] theorem idlSupLatAdjunction_unit_app_apply (X : SemilatSupCat.{u}) (x : X) :
    idlSupLatAdjunction.unit.app X x = Order.Ideal.principal x := rfl
@[grind =] theorem idlSupLatAdjunction_counit_app_apply (L : FormalTopology.SupLat.{u})
    (I : Order.Ideal L) : (idlSupLatAdjunction.counit.app L).hom I = idealSup I := rfl

/-- Covariant ideal-frame functor $\mathrm{Idl} : \mathbf{BddDistLat} \to \mathbf{Frm}$. -/
def idlFrmFunctor : BddDistLat.{u} ⥤ Frm.{u} where
  obj D := Frm.of (Order.Ideal D)
  map {D E} f := Frm.ofHom (idealMapFrameHom (L := (D : Type u)) (M := (E : Type u)) f.hom)
  map_id _ := Frm.ext idealMap_id
  map_comp {D E G} f g := Frm.ext
    (idealMap_comp (g.hom : (E : Type u) →o (G : Type u)) (f.hom : (D : Type u) →o (E : Type u)))

theorem idlFrmFunctor_def (D : BddDistLat.{u}) :
    idlFrmFunctor.obj D = Frm.of (Order.Ideal D) := rfl
@[grind =] theorem idlFrmFunctor_obj (D : BddDistLat.{u}) :
    (idlFrmFunctor.obj D : Type u) = Order.Ideal D := rfl
@[simp, grind =] theorem idlFrmFunctor_map_apply {D E : BddDistLat.{u}} (f : D ⟶ E)
    (I : Order.Ideal D) :
    idlFrmFunctor.map f I = idealMap (f.hom : (D : Type u) →o (E : Type u)) I := rfl

/-- Forgetful functor $u : \mathbf{Frm} \to \mathbf{BddDistLat}$. -/
def forgetFrmToBddDistLat : Frm.{u} ⥤ BddDistLat.{u} where
  obj L := BddDistLat.of L.carrier
  map f := BddDistLat.ofHom f.hom

theorem forgetFrmToBddDistLat_def (L : Frm.{u}) :
    forgetFrmToBddDistLat.obj L = BddDistLat.of L := rfl
@[grind =] theorem forgetFrmToBddDistLat_obj (L : Frm.{u}) :
    (forgetFrmToBddDistLat.obj L : Type u) = L := rfl
@[simp, grind =] theorem forgetFrmToBddDistLat_map_apply {L M : Frm.{u}} (f : L ⟶ M) (x : L) :
    forgetFrmToBddDistLat.map f x = f x := rfl

/-- Ideal-frame adjunction $\mathrm{Idl} \dashv u : \mathbf{Frm} \to \mathbf{BddDistLat}$ between
`idlFrmFunctor` and `forgetFrmToBddDistLat`. -/
def idlFrmAdjunction : idlFrmFunctor.{u} ⊣ forgetFrmToBddDistLat.{u} where
  unit :=
    { app := fun D ↦ ConcreteCategory.ofHom (C := BddDistLat.{u})
        (principalBoundedLatticeHom (D : Type u))
      naturality := fun D E f ↦ BddDistLat.ext fun d ↦
        (idealMap_principal (f.hom : (D : Type u) →o (E : Type u)) d).symm }
  counit :=
    { app := fun L ↦ ConcreteCategory.ofHom (C := Frm.{u}) (idealSupFrameHom (L := L.carrier))
      naturality := fun L M f ↦ Frm.ext fun (I : Order.Ideal L.carrier) ↦
        idealSup_idealMap (L := L.carrier) (M := M.carrier)
          (f.hom : sSupHom L.carrier M.carrier) I }
  left_triangle_components D := Frm.ext fun (I : Order.Ideal (D : Type u)) ↦
    idealSup_idealMap_principal I
  right_triangle_components L := BddDistLat.ext fun (x : L.carrier) ↦ idealSup_principal x

@[grind =] theorem idlFrmAdjunction_unit_app_apply (D : BddDistLat.{u}) (d : D) :
    idlFrmAdjunction.unit.app D d = Order.Ideal.principal d := rfl
@[grind =] theorem idlFrmAdjunction_counit_app_apply (L : Frm.{u}) (I : Order.Ideal L) :
    idlFrmAdjunction.counit.app L I = idealSup I := rfl

/-- Forgetful functor $\mathbf{Frm} \to \mathbf{JSLat}$. -/
def forgetFrmToSemilatSup : Frm.{u} ⥤ SemilatSupCat.{u} where
  obj L := SemilatSupCat.of L.carrier
  map f := (f.hom : SupBotHom _ _)

theorem forgetFrmToSemilatSup_def (L : Frm.{u}) :
    forgetFrmToSemilatSup.obj L = SemilatSupCat.of L := rfl
@[grind =] theorem forgetFrmToSemilatSup_obj (L : Frm.{u}) :
    (forgetFrmToSemilatSup.obj L : Type u) = L := rfl
@[simp, grind =] theorem forgetFrmToSemilatSup_map_apply {L M : Frm.{u}} (f : L ⟶ M) (x : L) :
    forgetFrmToSemilatSup.map f x = f x := rfl

/-- Forgetful functor $\mathbf{Frm} \to \mathbf{Pos}$. -/
def forgetFrmToPartOrd : Frm.{u} ⥤ PartOrd.{u} where
  obj L := PartOrd.of L.carrier
  map f := PartOrd.ofHom (f.hom : _ →o _)

theorem forgetFrmToPartOrd_def (L : Frm.{u}) :
    forgetFrmToPartOrd.obj L = PartOrd.of L := rfl
@[grind =] theorem forgetFrmToPartOrd_obj (L : Frm.{u}) :
    (forgetFrmToPartOrd.obj L : Type u) = L := rfl
@[simp, grind =] theorem forgetFrmToPartOrd_map_apply {L M : Frm.{u}} (f : L ⟶ M) (x : L) :
    forgetFrmToPartOrd.map f x = f x := rfl

end ConcreteAdjunctions

section DiamondM3

/-- The five-element non-distributive modular diamond lattice $M_3 = \{\bot, a, b, c, \top\}$ in
`Type u`, whose pairwise distinct atoms `a`, `b`, `c` satisfy $a \vee b = a \vee c = b \vee c =
\top$ and $a \wedge b = a \wedge c = b \wedge c = \bot$. -/
inductive DiamondM3 : Type u
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

namespace DiamondM3

/-- Partial order relation on `DiamondM3`: `x ≤ y ↔ x = bot ∨ y = top ∨ x = y`. -/
def le (x y : DiamondM3.{u}) : Prop := x = .bot ∨ y = .top ∨ x = y

theorem le_def (x y : DiamondM3.{u}) : le x y = (x = .bot ∨ y = .top ∨ x = y) := rfl

/-- Binary join on `DiamondM3`. -/
def sup : DiamondM3.{u} → DiamondM3.{u} → DiamondM3.{u}
  | .bot, y => y
  | x, .bot => x
  | x, y => if x = y then x else .top

/-- Binary meet on `DiamondM3`. -/
def inf : DiamondM3.{u} → DiamondM3.{u} → DiamondM3.{u}
  | .top, y => y
  | x, .top => x
  | x, y => if x = y then x else .bot

instance instLattice : Lattice DiamondM3.{u} where
  le := le
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [le]
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> simp [le, sup]
  le_sup_right x y := by cases x <;> cases y <;> simp [le, sup]
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [le, sup]
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> simp [le, inf]
  inf_le_right x y := by cases x <;> cases y <;> simp [le, inf]
  le_inf x y z hzx hzy := by cases x <;> cases y <;> cases z <;> simp_all [le, inf]

instance instBoundedOrder : BoundedOrder DiamondM3.{u} where
  top := .top
  le_top _ := Or.inr (Or.inl rfl)
  bot := .bot
  bot_le _ := Or.inl rfl

@[simp, grind =] theorem le_iff {x y : DiamondM3.{u}} :
    x ≤ y ↔ x = .bot ∨ y = .top ∨ x = y := Iff.rfl
@[simp] theorem bot_eq : (⊥ : DiamondM3.{u}) = .bot := rfl
@[simp] theorem top_eq : (⊤ : DiamondM3.{u}) = .top := rfl

end DiamondM3

/-- For the bounded join-semilattice `DiamondM3` (an object of `SemilatSupCat`), the complete
lattice `Order.Ideal DiamondM3` fails binary distributivity, hence is not a frame. -/
theorem not_distrib_ideal_diamondM3 :
    ∃ I J K : Order.Ideal DiamondM3.{u}, I ⊓ (J ⊔ K) ≠ (I ⊓ J) ⊔ (I ⊓ K) := by
  refine ⟨Order.Ideal.principal .a, Order.Ideal.principal .b, Order.Ideal.principal .c, fun h ↦ ?_⟩
  have hmem : (DiamondM3.a : DiamondM3.{u}) ∈
      Order.Ideal.principal .a ⊓ (Order.Ideal.principal .b ⊔ Order.Ideal.principal .c) :=
    ⟨Order.Ideal.mem_principal_self,
      ⟨.b, Order.Ideal.mem_principal_self, .c, Order.Ideal.mem_principal_self,
        Or.inr (Or.inl rfl)⟩⟩
  rw [h, Order.Ideal.mem_sup] at hmem
  obtain ⟨x, ⟨hxa, hxb⟩, y, ⟨hya, hyc⟩, ha_le⟩ := hmem
  have hx : x = .bot := by
    have h₁ := Order.Ideal.mem_principal.mp hxa
    have h₂ := Order.Ideal.mem_principal.mp hxb
    cases x <;> simp_all
  have hy : y = .bot := by
    have h₁ := Order.Ideal.mem_principal.mp hya
    have h₂ := Order.Ideal.mem_principal.mp hyc
    cases y <;> simp_all
  rw [hx, hy] at ha_le
  rcases DiamondM3.le_iff.mp ha_le with h₀ | h₀ | h₀ <;> cases h₀

end DiamondM3


end Papers.arxiv_2606_21273
