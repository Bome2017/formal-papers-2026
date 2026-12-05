module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.Defs

import PaperLib.ModelTheory.Fraisse.NesetrilRodl
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.RelClasses

/-!
# Ordered Graph Ramsey Theorem

Formalization of the ordered graph Ramsey theorem (`thm:41`, Section 5.2 of
Azócar Carvajal–Basu–Reiher–Rödl–Santos–Schacht, *Canonical Ramsey theorem for graphs with clean
intersections*, `arXiv:2606.16955`), derived from the unrestricted relational Nešetřil–Rödl theorem
(`FirstOrder.Language.nesetrilRodl_relational`).

## Main declarations

* `OrdGraphRamseyArrow`: the ordered graph partition arrow `G ⟶ (B)^F_r` asserting that every
  `r`-coloring of `OrderedIndCopy F G` admits an ordered induced copy `ι : OrderedIndCopy B G`
  monochromatic on `{ι.comp f | f : OrderedIndCopy F B}`.
* `ordGraphRamseyArrow_def`, `ordGraphRamseyArrow_iff`: definitional characterization of
  `OrdGraphRamseyArrow`.
* `exists_ordered_graph_ramsey`: for all finite ordered simple graphs `F` and `B` and every
  `r : ℕ`, there exists a finite ordered simple graph `G` satisfying `OrdGraphRamseyArrow F B G r`.

## Source correspondence

In `canonical-clean.tex`:
* `\label{thm:41}`: `exists_ordered_graph_ramsey` (`OrdGraphRamseyArrow`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph PaperLib.FirstOrder.Language

/-! ### Ordered Graph Partition Arrow -/

/-- The ordered graph Ramsey partition arrow `G ⟶ (B)^F_r`: every `Fin r`-coloring of ordered
induced copies of `F` in `G` admits an ordered induced copy `ι : OrderedIndCopy B G` monochromatic
on `{ι.comp f | f : OrderedIndCopy F B}`. -/
def OrdGraphRamseyArrow {W V₁ V₂ : Type*} [LinearOrder W] [LinearOrder V₁] [LinearOrder V₂]
    (F : SimpleGraph W) (B : SimpleGraph V₁) (G : SimpleGraph V₂) (r : ℕ) : Prop :=
  ∀ φ : OrderedIndCopy F G → Fin r, ∃ ι : OrderedIndCopy B G,
    ∀ f₁ f₂ : OrderedIndCopy F B, φ (ι.comp f₁) = φ (ι.comp f₂)

/-- Definitional equality for `OrdGraphRamseyArrow`. -/
theorem ordGraphRamseyArrow_def {W V₁ V₂ : Type*} [LinearOrder W] [LinearOrder V₁]
    [LinearOrder V₂] (F : SimpleGraph W) (B : SimpleGraph V₁) (G : SimpleGraph V₂) (r : ℕ) :
    OrdGraphRamseyArrow F B G r =
      (∀ φ : OrderedIndCopy F G → Fin r, ∃ ι : OrderedIndCopy B G,
        ∀ f₁ f₂ : OrderedIndCopy F B, φ (ι.comp f₁) = φ (ι.comp f₂)) :=
  rfl

@[simp]
theorem ordGraphRamseyArrow_iff {W V₁ V₂ : Type*} [LinearOrder W] [LinearOrder V₁]
    [LinearOrder V₂] {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {r : ℕ} :
    OrdGraphRamseyArrow F B G r ↔
      ∀ φ : OrderedIndCopy F G → Fin r, ∃ ι : OrderedIndCopy B G,
        ∀ f₁ f₂ : OrderedIndCopy F B, φ (ι.comp f₁) = φ (ι.comp f₂) :=
  Iff.rfl

/-! ### Relational Language Reduction to Nešetřil–Rödl -/

@[reducible]
private def ordGraphRel : ℕ → Type
  | 0 => Empty
  | 1 => Empty
  | 2 => Fin 2
  | _ + 3 => Empty

@[reducible]
private def ordGraphLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := ordGraphRel

private instance instIsRelationalOrdGraphLang : ordGraphLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

@[instance_reducible]
private def ordGraphStructure {α : Type*} [LinearOrder α] (H : SimpleGraph α) :
    ordGraphLang.Structure α where
  funMap {_} := isEmptyElim
  RelMap {n} R x :=
    match n with
    | 0 => Empty.elim R
    | 1 => Empty.elim R
    | 2 =>
      match R with
      | ⟨0, _⟩ => x 0 < x 1
      | ⟨1, _⟩ => H.Adj (x 0) (x 1)
    | _ + 3 => Empty.elim R

private lemma ordGraphStructure_rel_zero {α : Type*} [LinearOrder α] (H : SimpleGraph α)
    (v : Fin 2 → α) :
    (ordGraphStructure H).RelMap (0 : Fin 2) v ↔ v 0 < v 1 :=
  Iff.rfl

private lemma ordGraphStructure_rel_one {α : Type*} [LinearOrder α] (H : SimpleGraph α)
    (v : Fin 2 → α) :
    (ordGraphStructure H).RelMap (1 : Fin 2) v ↔ H.Adj (v 0) (v 1) :=
  Iff.rfl

private lemma ordGraphStructure_isLinearlyOrderedRel {α : Type*} [LinearOrder α]
    (H : SimpleGraph α) :
    @IsLinearlyOrderedRel ordGraphLang (0 : Fin 2) α
      (ordGraphStructure H) := by
  let _ := ordGraphStructure H
  rw [isLinearlyOrderedRel_iff]
  refine ⟨fun x h ↦ lt_irrefl x ((ordGraphStructure_rel_zero H ![x, x]).mp h),
    fun x y z hxy hyz ↦ (ordGraphStructure_rel_zero H ![x, z]).mpr
      (lt_trans ((ordGraphStructure_rel_zero H ![x, y]).mp hxy)
        ((ordGraphStructure_rel_zero H ![y, z]).mp hyz)),
    fun x y hxy ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact Or.inl ((ordGraphStructure_rel_zero H ![x, y]).mpr hlt)
  · exact Or.inr ((ordGraphStructure_rel_zero H ![y, x]).mpr hgt)

private def copyToEmb {W V : Type*} [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {G : SimpleGraph V} (f : OrderedIndCopy F G) :
    @FirstOrder.Language.Embedding ordGraphLang W V
      (ordGraphStructure F) (ordGraphStructure G) :=
  let _ := ordGraphStructure F
  let _ := ordGraphStructure G
  { toFun := f
    inj' := f.injective
    map_fun' := fun {_} fn ↦ isEmptyElim fn
    map_rel' := fun {n} R x ↦ by
      cases n with
      | zero => exact Empty.elim R
      | succ n₁ =>
        cases n₁ with
        | zero => exact Empty.elim R
        | succ n₂ =>
          cases n₂ with
          | zero =>
            rcases R with ⟨_ | _ | k, hk⟩
            · exact f.strictMono.lt_iff_lt
            · exact f.map_adj_iff
            · omega
          | succ _ => exact Empty.elim R }

@[instance_reducible]
private noncomputable def inducedLinearOrder {V₂ : Type*} [instV₂ : ordGraphLang.Structure V₂]
    (hV₂lin : @IsLinearlyOrderedRel ordGraphLang (0 : Fin 2) V₂ instV₂) :
    LinearOrder V₂ :=
  let r : V₂ → V₂ → Prop := fun x y ↦ instV₂.RelMap (0 : Fin 2) ![x, y]
  let hsto : IsStrictTotalOrder V₂ r :=
    { irrefl := fun x h ↦ hV₂lin.irrefl x h
      trans := fun _ _ _ h₁ h₂ ↦ hV₂lin.trans h₁ h₂
      trichotomous := fun x y hxy hyx ↦ by
        rcases hV₂lin.trichotomous x y with h | rfl | h
        · exact (hxy h).elim
        · rfl
        · exact (hyx h).elim }
  @linearOrderOfSTO V₂ r hsto (Classical.decRel r)

private lemma inducedLinearOrder_lt_iff {V₂ : Type*} [instV₂ : ordGraphLang.Structure V₂]
    (hV₂lin : @IsLinearlyOrderedRel ordGraphLang (0 : Fin 2) V₂ instV₂)
    (u v : V₂) :
    @LT.lt V₂ (inducedLinearOrder hV₂lin).toLT u v ↔ instV₂.RelMap (0 : Fin 2) ![u, v] := by
  let _ := inducedLinearOrder hV₂lin
  exact Iff.rfl

private def inducedGraph {V₂ : Type*} [instV₂ : ordGraphLang.Structure V₂] :
    SimpleGraph V₂ where
  Adj u v := u ≠ v ∧ instV₂.RelMap (1 : Fin 2) ![u, v] ∧ instV₂.RelMap (1 : Fin 2) ![v, u]
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma emb_rel_iff {α V₂ : Type*} [LinearOrder α] (H : SimpleGraph α)
    [instV₂ : ordGraphLang.Structure V₂]
    (e : @FirstOrder.Language.Embedding ordGraphLang α V₂ (ordGraphStructure H) instV₂)
    (R : Fin 2) (x y : α) :
    instV₂.RelMap R ![e x, e y] ↔ (ordGraphStructure H).RelMap R ![x, y] := by
  let _ := ordGraphStructure H
  have hcomp : e ∘ ![x, y] = ![e x, e y] := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [← hcomp]
  exact @FirstOrder.Language.Embedding.map_rel ordGraphLang α V₂ (ordGraphStructure H) instV₂
    e 2 R ![x, y]

private noncomputable def embToCopy {α V₂ : Type*} [LinearOrder α] (H : SimpleGraph α)
    [instV₂ : ordGraphLang.Structure V₂]
    (hV₂lin : @IsLinearlyOrderedRel ordGraphLang (0 : Fin 2) V₂ instV₂)
    (e : @FirstOrder.Language.Embedding ordGraphLang α V₂ (ordGraphStructure H) instV₂) :
    @OrderedIndCopy α V₂ _ (inducedLinearOrder hV₂lin).toPreorder H inducedGraph :=
  let _ := ordGraphStructure H
  let _ := inducedLinearOrder hV₂lin
  OrderedIndCopy.ofStrictMono e
    (fun x y hxy ↦ (inducedLinearOrder_lt_iff hV₂lin (e x) (e y)).mpr
      ((emb_rel_iff H e (0 : Fin 2) x y).mpr ((ordGraphStructure_rel_zero H ![x, y]).mpr hxy)))
    (fun {u v} ↦ by
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · exact (ordGraphStructure_rel_one H ![u, v]).mp
          ((emb_rel_iff H e (1 : Fin 2) u v).mp hadj.2.1)
      · refine ⟨fun h ↦ H.ne_of_adj hadj (e.injective h), ?_, ?_⟩
        · exact (emb_rel_iff H e (1 : Fin 2) u v).mpr
            ((ordGraphStructure_rel_one H ![u, v]).mpr hadj)
        · exact (emb_rel_iff H e (1 : Fin 2) v u).mpr
            ((ordGraphStructure_rel_one H ![v, u]).mpr hadj.symm))

/-- Ordered graph Ramsey theorem (`thm:41`): for all finite ordered simple graphs `F` and `B` and
every `r : ℕ`, there exists a finite ordered simple graph `G` such that `G ⟶ (B)^F_r`. -/
theorem exists_ordered_graph_ramsey {W V₁ : Type*} [Finite W] [LinearOrder W]
    [Finite V₁] [LinearOrder V₁] (F : SimpleGraph W) (B : SimpleGraph V₁) (r : ℕ) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (_ : LinearOrder V₂) (G : SimpleGraph V₂),
      OrdGraphRamseyArrow F B G r := by
  let instW := ordGraphStructure F
  let instV₁ := ordGraphStructure B
  have hF : @IsLinearlyOrderedRel ordGraphLang (0 : Fin 2) W instW :=
    ordGraphStructure_isLinearlyOrderedRel F
  have hB : @IsLinearlyOrderedRel ordGraphLang (0 : Fin 2) V₁ instV₁ :=
    ordGraphStructure_isLinearlyOrderedRel B
  obtain ⟨V₂, hV₂fin, instV₂, hV₂lin, harrow⟩ :=
    @nesetrilRodl_relational ordGraphLang instIsRelationalOrdGraphLang
      (0 : Fin 2) W V₁ _ _ instW instV₁ hF hB r
  let _ := instV₂
  let instLO := inducedLinearOrder hV₂lin
  let G : SimpleGraph V₂ := inducedGraph
  refine ⟨V₂, hV₂fin, instLO, G, ?_⟩
  rw [ordGraphRamseyArrow_iff]
  intro φ
  let χ : (@FirstOrder.Language.Embedding ordGraphLang W V₂ instW instV₂) → Fin r :=
    fun e ↦ φ (embToCopy F hV₂lin e)
  obtain ⟨g, hg⟩ :=
    (@relPartitionArrow_iff ordGraphLang W V₁ V₂ instW instV₁ instV₂ r).mp
      harrow χ
  let ι : OrderedIndCopy B G := embToCopy B hV₂lin g
  refine ⟨ι, fun f₁ f₂ ↦ ?_⟩
  have hcomp : ∀ f : OrderedIndCopy F B,
      ι.comp f = embToCopy F hV₂lin
        (@FirstOrder.Language.Embedding.comp ordGraphLang W V₁ instW instV₁ V₂ instV₂
          g (copyToEmb f)) := fun f ↦ OrderedIndCopy.ext fun _ ↦ rfl
  rw [hcomp f₁, hcomp f₂]
  exact hg (copyToEmb f₁) (copyToEmb f₂)

end Papers.arxiv_2606_16955
