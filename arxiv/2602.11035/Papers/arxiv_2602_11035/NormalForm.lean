module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Simon Perdrix,
   Sophie Tourret, "Towards Term-based Verification of Diagrammatic Equivalence",
   arXiv:2602.11035, https://arxiv.org/abs/2602.11035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11035.Syntax

import Mathlib.Tactic.Linarith

/-!
# Normal Forms and Normalizing Map `NF` for State-and-Effect-Free PROs

This module formalizes normal forms and the normalizing map `NF` from Section 3.1
(`main.tex:318-392`) of *Towards Term-based Verification of Diagrammatic Equivalence*
(`arXiv:2602.11035`).

## Main definitions

* `Layer` and `layerTerm`: single layers `L^k_ℓ(g) := id_k ⊗ (g ⊗ id_ℓ)` (`main.tex:325`).
* `RawTerm.IsNormalForm` and `Term.IsNormalForm`: the set `⟨Σ⟩^nf` of terms in normal form
  (Definition 1, `def:nf`, `main.tex:339-341`).
* `NFRep`, `NFRep.seq` (`•`), `NFRep.par` (`⋆`), `NFRep.ofRaw`, and `nf`: the normalizing map
  `NF : ⟨Σ⟩ → ⟨Σ⟩^nf` (Definition 2, `def:nfmap`, `main.tex:351-376`).

## Main results

* `nf_isNormalForm`: `NF(t) ∈ ⟨Σ⟩^nf` for every term `t` over a state-and-effect-free signature.
* `nf_of_isNormalForm`: Lemma 1 (`lem:nfnfterm`, `main.tex:381-383`), `NF(t) = t` for every
  `t ∈ ⟨Σ⟩^nf`.
* `NFRep.seq_assoc`, `NFRep.par_assoc`, `NFRep.par_eq_seq`, `NFRep.par_id_left_seq`,
  `NFRep.par_id_right_seq`, `NFRep.seq_layer_comm`: algebraic laws of `•` and `⋆` backing
  invariance of `NF` under the rewriting system `R`.
-/

public section

namespace Papers.arxiv_2602_11035

universe u

/-! ### Layers `L^k_ℓ(g)` (`main.tex:325-335`) -/

/-- A single layer `L^k_ℓ(g) := id_k ⊗ (g ⊗ id_ℓ)` characterized by upper width `k`,
lower width `ℓ`, and generator `g ∈ Σ` (`main.tex:325`). -/
@[ext]
structure Layer (S : Signature.{u}) where
  /-- Upper width `k`. -/
  upper : ℕ
  /-- Lower width `ℓ`. -/
  lower : ℕ
  /-- Generator `g ∈ Σ`. -/
  gen : S.Gen

namespace Layer

variable {S : Signature.{u}}

/-- The domain `k + dom(g) + ℓ` of a layer `L^k_ℓ(g)`. -/
@[expose]
def dom (L : Layer S) : ℕ := L.upper + S.dom L.gen + L.lower

/-- The codomain `k + cod(g) + ℓ` of a layer `L^k_ℓ(g)`. -/
@[expose]
def cod (L : Layer S) : ℕ := L.upper + S.cod L.gen + L.lower

/-- The height `k + dom(g)` of a layer `L^k_ℓ(g)` (`main.tex:325`). -/
@[expose]
def height (L : Layer S) : ℕ := L.upper + S.dom L.gen

/-- Raw syntax tree `id_k ⊗ (g ⊗ id_ℓ)` of a layer. -/
@[expose]
def toRaw (L : Layer S) : RawTerm S.Gen :=
  .par (.id L.upper) (.par (.gen L.gen) (.id L.lower))

/-- Well-formed term `L^k_ℓ(g) := id_k ⊗ (g ⊗ id_ℓ)` of a layer. -/
@[expose]
def toTerm (L : Layer S) : Term S :=
  ⟨L.toRaw, ⟨trivial, trivial, trivial⟩⟩

/-- Shift the upper width of a layer by `n`. -/
@[expose]
def shiftUpper (n : ℕ) (L : Layer S) : Layer S :=
  ⟨L.upper + n, L.lower, L.gen⟩

/-- Shift the lower width of a layer by `n`. -/
@[expose]
def shiftLower (n : ℕ) (L : Layer S) : Layer S :=
  ⟨L.upper, L.lower + n, L.gen⟩

theorem dom_mk (k ℓ : ℕ) (g : S.Gen) :
    (Layer.mk (S := S) k ℓ g).dom = k + S.dom g + ℓ := rfl
theorem cod_mk (k ℓ : ℕ) (g : S.Gen) :
    (Layer.mk (S := S) k ℓ g).cod = k + S.cod g + ℓ := rfl
theorem height_mk (k ℓ : ℕ) (g : S.Gen) :
    (Layer.mk (S := S) k ℓ g).height = k + S.dom g := rfl
theorem height_eq (L : Layer S) : L.height = L.upper + S.dom L.gen := rfl
theorem toTerm_raw (L : Layer S) : L.toTerm.raw = L.toRaw := rfl
@[simp] theorem shiftUpper_upper (n : ℕ) (L : Layer S) : (L.shiftUpper n).upper = L.upper + n := rfl
@[simp] theorem shiftUpper_lower (n : ℕ) (L : Layer S) : (L.shiftUpper n).lower = L.lower := rfl
@[simp] theorem shiftUpper_gen (n : ℕ) (L : Layer S) : (L.shiftUpper n).gen = L.gen := rfl
theorem shiftUpper_mk (n k ℓ : ℕ) (g : S.Gen) :
    (Layer.mk (S := S) k ℓ g).shiftUpper n = ⟨k + n, ℓ, g⟩ := rfl

@[simp] theorem toRaw_dom (L : Layer S) : L.toRaw.dom S = L.dom := by
  cases L; simp [toRaw, dom, Nat.add_assoc]

@[simp] theorem toRaw_cod (L : Layer S) : L.toRaw.cod S = L.cod := by
  cases L; simp [toRaw, cod, Nat.add_assoc]

@[simp] theorem toTerm_dom (L : Layer S) : L.toTerm.dom = L.dom := L.toRaw_dom
@[simp] theorem toTerm_cod (L : Layer S) : L.toTerm.cod = L.cod := L.toRaw_cod

@[simp] theorem shiftUpper_dom (n : ℕ) (L : Layer S) : (L.shiftUpper n).dom = n + L.dom := by
  cases L; simp [shiftUpper, dom]; omega

@[simp] theorem shiftUpper_cod (n : ℕ) (L : Layer S) : (L.shiftUpper n).cod = n + L.cod := by
  cases L; simp [shiftUpper, cod]; omega

@[simp] theorem shiftUpper_height (n : ℕ) (L : Layer S) :
    (L.shiftUpper n).height = L.height + n := by
  cases L; simp [shiftUpper, height]; omega

@[simp] theorem shiftLower_dom (n : ℕ) (L : Layer S) : (L.shiftLower n).dom = L.dom + n := by
  cases L; simp [shiftLower, dom]; omega

@[simp] theorem shiftLower_cod (n : ℕ) (L : Layer S) : (L.shiftLower n).cod = L.cod + n := by
  cases L; simp [shiftLower, cod]; omega

@[simp] theorem shiftLower_height (n : ℕ) (L : Layer S) :
    (L.shiftLower n).height = L.height := rfl

@[simp] theorem shiftUpper_shiftUpper (m n : ℕ) (L : Layer S) :
    (L.shiftUpper n).shiftUpper m = L.shiftUpper (n + m) := by
  cases L; ext <;> simp [shiftUpper, Nat.add_assoc]

@[simp] theorem shiftLower_shiftLower (m n : ℕ) (L : Layer S) :
    (L.shiftLower n).shiftLower m = L.shiftLower (n + m) := by
  cases L; ext <;> simp [shiftLower, Nat.add_assoc]

@[simp] theorem shiftUpper_shiftLower (m n : ℕ) (L : Layer S) :
    (L.shiftLower n).shiftUpper m = (L.shiftUpper m).shiftLower n := rfl

end Layer

/-- Raw syntax tree for a layer `id_k ⊗ (g ⊗ id_ℓ)`. -/
@[expose]
def layerRaw {Gen : Type u} (k ℓ : ℕ) (g : Gen) : RawTerm Gen :=
  .par (.id k) (.par (.gen g) (.id ℓ))

/-- The layer term `L^k_ℓ(g) := id_k ⊗ (g ⊗ id_ℓ)` (`main.tex:325`). -/
@[expose]
def layerTerm {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) : Term S :=
  (Layer.mk k ℓ g).toTerm

theorem layerRaw_eq {Gen : Type u} (k ℓ : ℕ) (g : Gen) :
    layerRaw k ℓ g = .par (.id k) (.par (.gen g) (.id ℓ)) := rfl

theorem Layer.toRaw_eq {S : Signature.{u}} (L : Layer S) :
    L.toRaw = layerRaw L.upper L.lower L.gen := rfl

theorem Layer.toTerm_eq {S : Signature.{u}} (L : Layer S) :
    L.toTerm = layerTerm L.upper L.lower L.gen := rfl

theorem layerTerm_eq {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    layerTerm (S := S) k ℓ g = Term.par (Term.id k) (Term.par (Term.gen g) (Term.id ℓ)) := rfl

@[simp] theorem layerRaw_dom {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerRaw k ℓ g).dom S = k + S.dom g + ℓ := by
  simp [layerRaw, Nat.add_assoc]

@[simp] theorem layerRaw_cod {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerRaw k ℓ g).cod S = k + S.cod g + ℓ := by
  simp [layerRaw, Nat.add_assoc]

@[simp] theorem layerRaw_gens {Gen : Type u} (k ℓ : ℕ) (g : Gen) :
    (layerRaw k ℓ g).gens = {g} := by
  simp [layerRaw]

@[simp] theorem layerRaw_maxAbsDef {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerRaw k ℓ g).maxAbsDef S = (S.defect g).natAbs := by
  simp [layerRaw]

@[simp] theorem layerRaw_not_isId {Gen : Type u} (k ℓ : ℕ) (g : Gen) :
    ¬ (layerRaw k ℓ g).isId := False.elim

@[simp] theorem layerTerm_raw {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerTerm (S := S) k ℓ g).raw = layerRaw k ℓ g := rfl

@[simp] theorem layerTerm_dom {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerTerm (S := S) k ℓ g).dom = k + S.dom g + ℓ :=
  (Layer.mk k ℓ g).toTerm_dom

@[simp] theorem layerTerm_cod {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerTerm (S := S) k ℓ g).cod = k + S.cod g + ℓ :=
  (Layer.mk k ℓ g).toTerm_cod

/-! ### Normal forms `⟨Σ⟩^nf` (Definition 1, `def:nf`, `main.tex:339-341`) -/

/-- A non-empty right-nested sequence of layers in normal form with leading height `h`
(`main.tex:339-341`). -/
inductive RawTerm.IsNFLayers (S : Signature.{u}) : ℕ → RawTerm S.Gen → Prop
  | single (k ℓ : ℕ) (g : S.Gen) :
      IsNFLayers S (k + S.dom g) (layerRaw k ℓ g)
  | cons (k ℓ : ℕ) (g : S.Gen) {h : ℕ} {rest : RawTerm S.Gen}
      (hrest : IsNFLayers S h rest) (hlt : k < h) :
      IsNFLayers S (k + S.dom g) (.seq (layerRaw k ℓ g) rest)

/-- Raw normal form predicate `⟨Σ⟩^nf` (Definition 1, `def:nf`, `main.tex:339-341`). -/
inductive RawTerm.IsNormalForm (S : Signature.{u}) : RawTerm S.Gen → Prop
  | id (n : ℕ) : IsNormalForm S (.id n)
  | layers {h : ℕ} {t : RawTerm S.Gen} : IsNFLayers S h t → IsNormalForm S t

/-- A well-formed term `t ∈ ⟨Σ⟩` is in normal form (`t ∈ ⟨Σ⟩^nf`, Definition 1, `def:nf`,
`main.tex:339-341`). -/
def Term.IsNormalForm {S : Signature.{u}} (t : Term S) : Prop :=
  t.raw.IsNormalForm S

/-- Characterization of `Term.IsNormalForm` in terms of `RawTerm.IsNormalForm`. -/
theorem Term.isNormalForm_iff {S : Signature.{u}} (t : Term S) :
    t.IsNormalForm ↔ t.raw.IsNormalForm S := by rfl

/-- Every identity term `id_n` is in normal form. -/
theorem Term.isNormalForm_id {S : Signature.{u}} (n : ℕ) :
    (Term.id (S := S) n).IsNormalForm :=
  RawTerm.IsNormalForm.id n

/-- Every single layer `L^k_ℓ(g)` is in normal form. -/
theorem Term.isNormalForm_layer {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    (layerTerm (S := S) k ℓ g).IsNormalForm :=
  RawTerm.IsNormalForm.layers (RawTerm.IsNFLayers.single k ℓ g)

/-! ### Layer-list operations `layerInsert`, `layerListSeq` (`def:nfmap`, `main.tex:351-376`) -/

/-- Well-typedness of a list of layers starting at domain `d` (`main.tex:335`). -/
def LayerListWF {S : Signature.{u}} : ℕ → List (Layer S) → Prop
  | _, [] => True
  | d, L :: Ls => L.dom = d ∧ LayerListWF L.cod Ls

/-- Codomain of a layer list starting from `d`. -/
@[expose]
def layerListCod {S : Signature.{u}} : ℕ → List (Layer S) → ℕ
  | d, [] => d
  | _, L :: Ls => layerListCod L.cod Ls

/-- Normal-form ordering condition on a list of layers (`main.tex:340`). -/
def LayerListSorted {S : Signature.{u}} : List (Layer S) → Prop
  | [] => True
  | [_] => True
  | L₁ :: L₂ :: Ls => L₁.upper < L₂.height ∧ LayerListSorted (L₂ :: Ls)

/-- Convert a non-empty list of layers `L :: Ls` into its raw syntax tree `L⃗^{ks}_{ℓs}(gs)`
(`main.tex:329-333`). -/
@[expose]
def layerListToRaw {S : Signature.{u}} : Layer S → List (Layer S) → RawTerm S.Gen
  | L, [] => L.toRaw
  | L, L' :: Ls => .seq L.toRaw (layerListToRaw L' Ls)

/-- Well-formedness of `layerListToRaw L Ls`. -/
theorem layerListToRaw_wf {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S))
    (hwf : LayerListWF L.cod Ls) : (layerListToRaw L Ls).WellFormed S := by
  induction Ls generalizing L with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons L' Ls ih =>
    rcases hwf with ⟨hdom', hwf'⟩
    refine ⟨⟨trivial, trivial, trivial⟩, ih L' hwf', ?_⟩
    cases Ls with
    | nil => simp [layerListToRaw, hdom']
    | cons L'' Ls'' => simp [layerListToRaw, hdom']

/-- Convert a well-formed non-empty list of layers into a well-formed `Term S`. -/
def layerListToTerm {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S))
    (hwf : LayerListWF L.cod Ls) : Term S :=
  ⟨layerListToRaw L Ls, layerListToRaw_wf L Ls hwf⟩

@[simp] theorem layerListToRaw_dom {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S)) :
    (layerListToRaw L Ls).dom S = L.dom := by
  cases Ls <;> simp [layerListToRaw]

theorem layerListToRaw_cod {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S)) :
    (layerListToRaw L Ls).cod S = layerListCod L.cod Ls := by
  induction Ls generalizing L with
  | nil => simp [layerListToRaw, layerListCod]
  | cons L' Ls ih => simpa [layerListToRaw, layerListCod] using ih L'

theorem layerListToRaw_isNFLayers {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S))
    (hsort : LayerListSorted (L :: Ls)) :
    (layerListToRaw L Ls).IsNFLayers S L.height := by
  induction Ls generalizing L with
  | nil => exact RawTerm.IsNFLayers.single L.upper L.lower L.gen
  | cons L' Ls ih =>
    rcases hsort with ⟨hlt, hsort'⟩
    exact RawTerm.IsNFLayers.cons L.upper L.lower L.gen (ih L' hsort') hlt

/-- Insert a single layer `L` before a list of layers `Ls`, commuting past layers whose height
is `≤ L.upper` (`main.tex:365-369`). -/
@[expose]
def layerInsert {S : Signature.{u}} (L : Layer S) : List (Layer S) → List (Layer S)
  | [] => [L]
  | L₂ :: Ls =>
    if L.upper < L₂.height then
      L :: L₂ :: Ls
    else
      let L₂' : Layer S := ⟨L₂.upper, L₂.lower + S.dom L.gen - S.cod L.gen, L₂.gen⟩
      let L' : Layer S := ⟨L.upper + S.cod L₂.gen - S.dom L₂.gen, L.lower, L.gen⟩
      L₂' :: layerInsert L' Ls

/-- Sequential composition of two layer lists via repeated `layerInsert` (`main.tex:370`). -/
@[expose]
def layerListSeq {S : Signature.{u}} : List (Layer S) → List (Layer S) → List (Layer S)
  | [], ys => ys
  | L :: xs, ys => layerInsert L (layerListSeq xs ys)

@[simp] theorem layerListCod_nil {S : Signature.{u}} (d : ℕ) :
    layerListCod (S := S) d [] = d := rfl

@[simp] theorem layerListCod_cons {S : Signature.{u}} (d : ℕ) (L : Layer S) (Ls : List (Layer S)) :
    layerListCod d (L :: Ls) = layerListCod L.cod Ls := rfl

@[simp] theorem layerListToRaw_nil {S : Signature.{u}} (L : Layer S) :
    layerListToRaw L [] = L.toRaw := rfl

@[simp] theorem layerListToRaw_cons {S : Signature.{u}} (L L' : Layer S) (Ls : List (Layer S)) :
    layerListToRaw L (L' :: Ls) = .seq L.toRaw (layerListToRaw L' Ls) := rfl

@[simp] theorem layerInsert_nil {S : Signature.{u}} (L : Layer S) :
    layerInsert L [] = [L] := rfl

theorem layerInsert_cons_lt {S : Signature.{u}} {L L₂ : Layer S} (Ls : List (Layer S))
    (h : L.upper < L₂.height) :
    layerInsert L (L₂ :: Ls) = L :: L₂ :: Ls := by
  simp [layerInsert, h]

@[simp] theorem layerListSeq_nil {S : Signature.{u}} (ys : List (Layer S)) :
    layerListSeq [] ys = ys := rfl

@[simp] theorem layerListSeq_cons {S : Signature.{u}} (L : Layer S)
    (xs ys : List (Layer S)) :
    layerListSeq (L :: xs) ys = layerInsert L (layerListSeq xs ys) := rfl

private theorem layerListWF_map_shiftUpper {S : Signature.{u}} (n d : ℕ) (Ls : List (Layer S))
    (h : LayerListWF d Ls) :
    LayerListWF (n + d) (Ls.map (·.shiftUpper n)) ∧
      layerListCod (n + d) (Ls.map (·.shiftUpper n)) = n + layerListCod d Ls := by
  induction Ls generalizing d with
  | nil => exact ⟨trivial, rfl⟩
  | cons L Ls ih =>
    rcases h with ⟨hdom, hLs⟩
    subst hdom
    have hrec := ih L.cod hLs
    exact ⟨⟨by simp, by simpa using hrec.1⟩, by simpa [layerListCod] using hrec.2⟩

private theorem layerListWF_map_shiftLower {S : Signature.{u}} (n d : ℕ) (Ls : List (Layer S))
    (h : LayerListWF d Ls) :
    LayerListWF (d + n) (Ls.map (·.shiftLower n)) ∧
      layerListCod (d + n) (Ls.map (·.shiftLower n)) = layerListCod d Ls + n := by
  induction Ls generalizing d with
  | nil => exact ⟨trivial, rfl⟩
  | cons L Ls ih =>
    rcases h with ⟨hdom, hLs⟩
    subst hdom
    have hrec := ih L.cod hLs
    exact ⟨⟨by simp, by simpa using hrec.1⟩, by simpa [layerListCod] using hrec.2⟩

private theorem layerListSorted_map_shiftUpper {S : Signature.{u}} (n : ℕ) (Ls : List (Layer S))
    (h : LayerListSorted Ls) : LayerListSorted (Ls.map (·.shiftUpper n)) := by
  induction Ls with
  | nil => trivial
  | cons L Ls ih =>
    cases Ls with
    | nil => trivial
    | cons L₂ Ls =>
      rcases h with ⟨hlt, htail⟩
      refine ⟨?_, ih htail⟩
      simp only [Layer.shiftUpper, Layer.height] at hlt ⊢
      omega

private theorem layerListSorted_map_shiftLower {S : Signature.{u}} (n : ℕ) (Ls : List (Layer S))
    (h : LayerListSorted Ls) : LayerListSorted (Ls.map (·.shiftLower n)) := by
  induction Ls with
  | nil => trivial
  | cons L Ls ih =>
    cases Ls with
    | nil => trivial
    | cons L₂ Ls =>
      rcases h with ⟨hlt, htail⟩
      exact ⟨hlt, ih htail⟩

private theorem layerListWF_append {S : Signature.{u}} {d : ℕ} (xs ys : List (Layer S))
    (hxs : LayerListWF d xs) (hys : LayerListWF (layerListCod d xs) ys) :
    LayerListWF d (xs ++ ys) ∧
      layerListCod d (xs ++ ys) = layerListCod (layerListCod d xs) ys := by
  induction xs generalizing d with
  | nil => exact ⟨hys, rfl⟩
  | cons L xs ih =>
    rcases hxs with ⟨hdom, hxs'⟩
    have hrec := ih hxs' hys
    exact ⟨⟨hdom, hrec.1⟩, hrec.2⟩

private theorem layerInsert_wf_and_cod {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S))
    (hwf : LayerListWF L.cod Ls) :
    LayerListWF L.dom (layerInsert L Ls) ∧
      layerListCod L.dom (layerInsert L Ls) = layerListCod L.cod Ls := by
  induction Ls generalizing L with
  | nil => simp [layerInsert, LayerListWF, layerListCod]
  | cons L₂ Ls ih =>
    unfold layerInsert
    split_ifs with hlt
    · exact ⟨⟨rfl, hwf⟩, rfl⟩
    · rcases hwf with ⟨hL₂dom, hLs⟩
      have hge : L₂.upper + S.dom L₂.gen ≤ L.upper := Nat.le_of_not_lt hlt
      have hmatch : L.upper + S.cod L.gen + L.lower = L₂.upper + S.dom L₂.gen + L₂.lower :=
        hL₂dom.symm
      let L₂' : Layer S := ⟨L₂.upper, L₂.lower + S.dom L.gen - S.cod L.gen, L₂.gen⟩
      let L' : Layer S := ⟨L.upper + S.cod L₂.gen - S.dom L₂.gen, L.lower, L.gen⟩
      have hL₂'_dom : L₂'.dom = L.dom := by simp only [L₂', Layer.dom]; omega
      have hL'_dom : L'.dom = L₂'.cod := by simp only [L', L₂', Layer.dom, Layer.cod]; omega
      have hL'_cod : L'.cod = L₂.cod := by simp only [L', Layer.cod]; omega
      have hrec := ih L' (hL'_cod.symm ▸ hLs)
      refine ⟨⟨hL₂'_dom, ?_⟩, ?_⟩
      · simpa [hL'_dom] using hrec.1
      · simp only [layerListCod]
        rw [← hL'_dom]
        simpa [hL'_cod] using hrec.2

private theorem layerInsert_ne_nil {S : Signature.{u}} (L : Layer S) (Ls : List (Layer S)) :
    layerInsert L Ls ≠ [] := by
  cases Ls with
  | nil => simp [layerInsert]
  | cons L₂ Ls => unfold layerInsert; split_ifs <;> simp

private theorem layerInsert_head_height {S : Signature.{u}}
    (L : Layer S) (Ls : List (Layer S)) :
    ∃ H T, layerInsert L Ls = H :: T ∧
      (H.height = L.height ∨ (∃ L₂ T₂, Ls = L₂ :: T₂ ∧ H.height = L₂.height)) := by
  cases Ls with
  | nil => exact ⟨L, [], rfl, Or.inl rfl⟩
  | cons L₂ Ls =>
    unfold layerInsert
    split_ifs with hlt
    · exact ⟨L, L₂ :: Ls, rfl, Or.inl rfl⟩
    · refine ⟨⟨L₂.upper, L₂.lower + S.dom L.gen - S.cod L.gen, L₂.gen⟩, _, rfl, Or.inr ?_⟩
      exact ⟨L₂, Ls, rfl, rfl⟩

private theorem layerInsert_sorted {S : Signature.{u}} (hS : S.StateEffectFree)
    (L : Layer S) (Ls : List (Layer S)) (hwf : LayerListWF L.cod Ls)
    (hsort : LayerListSorted Ls) :
    LayerListSorted (layerInsert L Ls) := by
  induction Ls generalizing L with
  | nil => trivial
  | cons L₂ Ls ih =>
    unfold layerInsert
    split_ifs with hlt
    · exact ⟨hlt, hsort⟩
    · rcases hwf with ⟨hL₂dom, hLs⟩
      have hge : L₂.upper + S.dom L₂.gen ≤ L.upper := Nat.le_of_not_lt hlt
      have hmatch : L.upper + S.cod L.gen + L.lower = L₂.upper + S.dom L₂.gen + L₂.lower :=
        hL₂dom.symm
      let L₂' : Layer S := ⟨L₂.upper, L₂.lower + S.dom L.gen - S.cod L.gen, L₂.gen⟩
      let L' : Layer S := ⟨L.upper + S.cod L₂.gen - S.dom L₂.gen, L.lower, L.gen⟩
      have hL'_cod : L'.cod = L₂.cod := by simp only [L', Layer.cod]; omega
      have hsort_tail : LayerListSorted Ls := by
        cases Ls with
        | nil => trivial
        | cons _ _ => exact hsort.2
      have hrec := ih L' (hL'_cod.symm ▸ hLs) hsort_tail
      obtain ⟨H, T, hEq, hH⟩ := layerInsert_head_height L' Ls
      dsimp only
      rw [hEq] at hrec ⊢
      refine ⟨?_, hrec⟩
      rcases hH with hH1 | ⟨L₃, T₃, hLsEq, hH2⟩
      · have hdomL := hS.dom_pos L.gen
        have hcodL₂ := hS.cod_pos L₂.gen
        simp only [L', Layer.height] at hH1 ⊢
        omega
      · subst hLsEq
        change L₂.upper < H.height
        rw [hH2]
        exact hsort.1

private theorem layerListSeq_wf_and_cod {S : Signature.{u}} {d : ℕ}
    (xs ys : List (Layer S)) (hxs : LayerListWF d xs)
    (hys : LayerListWF (layerListCod d xs) ys) :
    LayerListWF d (layerListSeq xs ys) ∧
      layerListCod d (layerListSeq xs ys) = layerListCod (layerListCod d xs) ys := by
  induction xs generalizing d with
  | nil => exact ⟨hys, rfl⟩
  | cons L xs ih =>
    rcases hxs with ⟨hLdom, hxs'⟩
    have hrec := ih hxs' hys
    have hins := layerInsert_wf_and_cod L (layerListSeq xs ys) hrec.1
    subst hLdom
    exact ⟨hins.1, hins.2.trans hrec.2⟩

private theorem layerListSeq_sorted {S : Signature.{u}} (hS : S.StateEffectFree) {d : ℕ}
    (xs ys : List (Layer S)) (hxs : LayerListWF d xs)
    (hys : LayerListWF (layerListCod d xs) ys) (hsy : LayerListSorted ys) :
    LayerListSorted (layerListSeq xs ys) := by
  induction xs generalizing d with
  | nil => exact hsy
  | cons L xs ih =>
    rcases hxs with ⟨_, hxs'⟩
    have hrec_wf := (layerListSeq_wf_and_cod xs ys hxs' hys).1
    exact layerInsert_sorted hS L (layerListSeq xs ys) hrec_wf (ih hxs' hys)

private theorem layerListSeq_ne_nil_of_left {S : Signature.{u}} {xs ys : List (Layer S)}
    (h : xs ≠ []) : layerListSeq xs ys ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons L xs => exact layerInsert_ne_nil L _

private theorem layerListSeq_ne_nil_of_right {S : Signature.{u}} {xs ys : List (Layer S)}
    (h : ys ≠ []) : layerListSeq xs ys ≠ [] := by
  cases xs with
  | nil => exact h
  | cons L xs => exact layerInsert_ne_nil L _

private theorem layerListSeq_nil_right {S : Signature.{u}} (xs : List (Layer S))
    (hsort : LayerListSorted xs) : layerListSeq xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons L xs ih =>
    cases xs with
    | nil => rfl
    | cons L₂ xs =>
      simp only [layerListSeq] at ih ⊢
      rw [ih hsort.2]
      simp [layerInsert, hsort.1]

/-- Commutation law for `layerInsert` (`main.tex:365-369`): if `L₁.upper ≥ L₂.height`
and `L₁.cod = L₂.dom`, then `L₁ • (L₂ • ws) = L₂' • (L₁' • ws)`. -/
theorem layerInsert_comm {S : Signature.{u}} (hS : S.StateEffectFree)
    (L₁ L₂ : Layer S) (ws : List (Layer S))
    (h12 : L₁.cod = L₂.dom) (hge : L₂.height ≤ L₁.upper) (hws : LayerListWF L₂.cod ws) :
    layerInsert L₁ (layerInsert L₂ ws) =
      layerInsert ⟨L₂.upper, L₂.lower + S.dom L₁.gen - S.cod L₁.gen, L₂.gen⟩
        (layerInsert ⟨L₁.upper + S.cod L₂.gen - S.dom L₂.gen, L₁.lower, L₁.gen⟩ ws) := by
  induction ws generalizing L₁ L₂ with
  | nil =>
    have hdom1 := hS.dom_pos L₁.gen
    have hcod2 := hS.cod_pos L₂.gen
    have hnot : ¬ L₁.upper < L₂.height := Nat.not_lt.mpr hge
    have hlt : L₂.upper <
        (Layer.mk (L₁.upper + S.cod L₂.gen - S.dom L₂.gen) L₁.lower L₁.gen).height := by
      simp only [Layer.height] at hge ⊢; omega
    simp only [layerInsert, hnot, hlt, ↓reduceIte]
  | cons L₃ ws ih =>
    rcases hws with ⟨hL₃dom, hws'⟩
    have hdom1 := hS.dom_pos L₁.gen
    have hdom2 := hS.dom_pos L₂.gen
    have hcod2 := hS.cod_pos L₂.gen
    have hmatch12 : L₁.upper + S.cod L₁.gen + L₁.lower =
        L₂.upper + S.dom L₂.gen + L₂.lower := h12
    have hmatch23 : L₂.upper + S.cod L₂.gen + L₂.lower =
        L₃.upper + S.dom L₃.gen + L₃.lower := hL₃dom.symm
    let L₂' : Layer S := ⟨L₂.upper, L₂.lower + S.dom L₁.gen - S.cod L₁.gen, L₂.gen⟩
    let L₁' : Layer S := ⟨L₁.upper + S.cod L₂.gen - S.dom L₂.gen, L₁.lower, L₁.gen⟩
    by_cases h23 : L₂.upper < L₃.height
    · -- Case `L₂` does not commute past `L₃`
      have h12' : ¬ L₁.upper < L₂.height := Nat.not_lt.mpr hge
      by_cases h1'3 : L₁'.upper < L₃.height
      · have hlt21' : L₂'.upper < L₁'.height := by
          simp only [L₂', L₁', Layer.height] at hge ⊢; omega
        simp only [layerInsert, h23, h12', ↓reduceIte]
        have h1'3' : L₁.upper + S.cod L₂.gen - S.dom L₂.gen < L₃.height := h1'3
        have hlt21'' : L₂.upper < (Layer.mk (L₁.upper + S.cod L₂.gen - S.dom L₂.gen)
            L₁.lower L₁.gen).height := hlt21'
        simp only [layerInsert, h1'3', hlt21'', ↓reduceIte]
      · have h1'3' : ¬ L₁.upper + S.cod L₂.gen - S.dom L₂.gen < L₃.height := h1'3
        have h2'3 : L₂.upper <
            (Layer.mk L₃.upper (L₃.lower + S.dom L₁.gen - S.cod L₁.gen) L₃.gen).height := h23
        simp only [layerInsert, h23, h12', h1'3', h2'3, ↓reduceIte]
    · -- Case `L₂` commutes past `L₃`
      have hge23 : L₃.height ≤ L₂.upper := Nat.le_of_not_lt h23
      have hge13 : L₃.height ≤ L₁.upper := by
        simp only [Layer.height] at hge hge23 ⊢; omega
      have hge1'3 : L₃.height ≤ L₁.upper + S.cod L₂.gen - S.dom L₂.gen := by
        simp only [Layer.height] at hge hge23 ⊢; omega
      have hnot13 : ¬ L₁.upper <
          (Layer.mk L₃.upper (L₃.lower + S.dom L₂.gen - S.cod L₂.gen) L₃.gen).height :=
        Nat.not_lt.mpr hge13
      have hnot1'3 : ¬ L₁.upper + S.cod L₂.gen - S.dom L₂.gen < L₃.height :=
        Nat.not_lt.mpr hge1'3
      have hnot2'3 : ¬ L₂.upper <
          (Layer.mk L₃.upper (L₃.lower + S.dom L₁.gen - S.cod L₁.gen) L₃.gen).height :=
        Nat.not_lt.mpr hge23
      simp only [layerInsert, h23, hnot13, hnot1'3, hnot2'3, ↓reduceIte]
      congr 1
      · ext
        · rfl
        · dsimp only; simp only [Layer.height] at hge hge23; omega
        · rfl
      · let L₁'' : Layer S := ⟨L₁.upper + S.cod L₃.gen - S.dom L₃.gen, L₁.lower, L₁.gen⟩
        let L₂'' : Layer S := ⟨L₂.upper + S.cod L₃.gen - S.dom L₃.gen, L₂.lower, L₂.gen⟩
        have h12'' : L₁''.cod = L₂''.dom := by
          simp only [L₁'', L₂'', Layer.cod, Layer.dom, Layer.height] at hge hge23 ⊢; omega
        have hge'' : L₂''.height ≤ L₁''.upper := by
          simp only [L₁'', L₂'', Layer.height] at hge hge23 ⊢; omega
        have h2''cod : L₂''.cod = L₃.cod := by
          simp only [L₂'', Layer.cod, Layer.height] at hge23 ⊢; omega
        have hrec := ih L₁'' L₂'' h12'' hge'' (h2''cod.symm ▸ hws')
        refine hrec.trans (congrArg (layerInsert _) (congrArg (fun X ↦ layerInsert X ws) ?_))
        ext
        · dsimp only [L₁'', L₂'']; simp only [Layer.height] at hge hge23; omega
        · rfl
        · rfl

private theorem layerInsert_layerListSeq {S : Signature.{u}} (hS : S.StateEffectFree)
    (L : Layer S) (ys zs : List (Layer S))
    (hys : LayerListWF L.cod ys) (hzs : LayerListWF (layerListCod L.cod ys) zs) :
    layerListSeq (layerInsert L ys) zs = layerInsert L (layerListSeq ys zs) := by
  induction ys generalizing L with
  | nil => rfl
  | cons L₂ ys ih =>
    by_cases hlt : L.upper < L₂.height
    · simp only [layerInsert, hlt, ↓reduceIte, layerListSeq]
    · rcases hys with ⟨hL₂dom, hys'⟩
      have hge : L₂.height ≤ L.upper := Nat.le_of_not_lt hlt
      have hmatch : L.upper + S.cod L.gen + L.lower = L₂.upper + S.dom L₂.gen + L₂.lower :=
        hL₂dom.symm
      let L' : Layer S := ⟨L.upper + S.cod L₂.gen - S.dom L₂.gen, L.lower, L.gen⟩
      have hL'_cod : L'.cod = L₂.cod := by
        simp only [L', Layer.cod, Layer.height] at hge ⊢; omega
      simp only [layerInsert, hlt, ↓reduceIte, layerListSeq]
      rw [ih L' (hL'_cod.symm ▸ hys') (by simpa [layerListCod, hL'_cod] using hzs)]
      have hwf_yz : LayerListWF L₂.cod (layerListSeq ys zs) :=
        (layerListSeq_wf_and_cod ys zs hys' hzs).1
      exact (layerInsert_comm hS L L₂ (layerListSeq ys zs) hL₂dom.symm hge hwf_yz).symm

/-- Associativity of `layerListSeq` (`•`) on well-formed layer lists (`main.tex:370`). -/
theorem layerListSeq_assoc {S : Signature.{u}} (hS : S.StateEffectFree) {d : ℕ}
    (xs ys zs : List (Layer S))
    (hxs : LayerListWF d xs)
    (hys : LayerListWF (layerListCod d xs) ys)
    (hzs : LayerListWF (layerListCod (layerListCod d xs) ys) zs) :
    layerListSeq (layerListSeq xs ys) zs = layerListSeq xs (layerListSeq ys zs) := by
  induction xs generalizing d with
  | nil => rfl
  | cons L xs ih =>
    rcases hxs with ⟨hdom, hxs'⟩
    have hys' : LayerListWF (layerListCod L.cod xs) ys := hys
    have hzs' : LayerListWF (layerListCod (layerListCod L.cod xs) ys) zs := hzs
    have hxy := layerListSeq_wf_and_cod xs ys hxs' hys'
    simp only [layerListSeq]
    rw [layerInsert_layerListSeq hS L (layerListSeq xs ys) zs hxy.1 (by rw [hxy.2]; exact hzs')]
    rw [ih hxs' hys' hzs']

private theorem layerInsert_map_shiftUpper {S : Signature.{u}} (n : ℕ)
    (L : Layer S) (Ls : List (Layer S)) :
    layerInsert (L.shiftUpper n) (Ls.map (·.shiftUpper n)) =
      (layerInsert L Ls).map (·.shiftUpper n) := by
  induction Ls generalizing L with
  | nil => rfl
  | cons L₂ Ls ih =>
    simp only [List.map_cons, layerInsert]
    have hcmp : (L.shiftUpper n).upper < (L₂.shiftUpper n).height ↔ L.upper < L₂.height := by
      simp only [Layer.shiftUpper, Layer.height]; omega
    by_cases hlt : L.upper < L₂.height
    · simp only [hlt, hcmp.mpr hlt, ↓reduceIte, List.map_cons]
    · simp only [hlt, hcmp.not.mpr hlt, ↓reduceIte, List.map_cons]
      have hge : L₂.upper + S.dom L₂.gen ≤ L.upper := Nat.le_of_not_lt hlt
      congr 1
      have hL' : Layer.mk ((L.shiftUpper n).upper + S.cod (L₂.shiftUpper n).gen -
          S.dom (L₂.shiftUpper n).gen) (L.shiftUpper n).lower (L.shiftUpper n).gen =
          (Layer.mk (L.upper + S.cod L₂.gen - S.dom L₂.gen) L.lower L.gen).shiftUpper n := by
        ext
        · simp only [Layer.shiftUpper]; omega
        · rfl
        · rfl
      rw [hL', ih]

private theorem layerListSeq_map_shiftUpper {S : Signature.{u}} (n : ℕ)
    (xs ys : List (Layer S)) :
    layerListSeq (xs.map (·.shiftUpper n)) (ys.map (·.shiftUpper n)) =
      (layerListSeq xs ys).map (·.shiftUpper n) := by
  induction xs with
  | nil => rfl
  | cons L xs ih =>
    simp only [List.map_cons, layerListSeq, ih, layerInsert_map_shiftUpper]

private theorem layerInsert_map_shiftLower {S : Signature.{u}} (n : ℕ)
    (L : Layer S) (Ls : List (Layer S)) (hwf : LayerListWF L.cod Ls) :
    layerInsert (L.shiftLower n) (Ls.map (·.shiftLower n)) =
      (layerInsert L Ls).map (·.shiftLower n) := by
  induction Ls generalizing L with
  | nil => rfl
  | cons L₂ Ls ih =>
    rcases hwf with ⟨hL₂dom, hLs⟩
    simp only [List.map_cons, layerInsert]
    by_cases hlt : L.upper < L₂.height
    · have hcmp : (L.shiftLower n).upper < (L₂.shiftLower n).height := hlt
      simp only [hlt, hcmp, ↓reduceIte, List.map_cons]
    · have hge : L₂.upper + S.dom L₂.gen ≤ L.upper := Nat.le_of_not_lt hlt
      have hmatch : L.upper + S.cod L.gen + L.lower = L₂.upper + S.dom L₂.gen + L₂.lower :=
        hL₂dom.symm
      have hcmp : ¬ (L.shiftLower n).upper < (L₂.shiftLower n).height := hlt
      simp only [hlt, hcmp, ↓reduceIte, List.map_cons]
      congr 1
      · ext
        · rfl
        · simp only [Layer.shiftLower]; omega
        · rfl
      · let L' : Layer S := ⟨L.upper + S.cod L₂.gen - S.dom L₂.gen, L.lower, L.gen⟩
        have hL'_cod : L'.cod = L₂.cod := by simp only [L', Layer.cod]; omega
        exact ih L' (hL'_cod.symm ▸ hLs)

private theorem layerListSeq_map_shiftLower {S : Signature.{u}} (n : ℕ) {d : ℕ}
    (xs ys : List (Layer S)) (hxs : LayerListWF d xs)
    (hys : LayerListWF (layerListCod d xs) ys) :
    layerListSeq (xs.map (·.shiftLower n)) (ys.map (·.shiftLower n)) =
      (layerListSeq xs ys).map (·.shiftLower n) := by
  induction xs generalizing d with
  | nil => rfl
  | cons L xs ih =>
    rcases hxs with ⟨_, hxs'⟩
    have hxy := layerListSeq_wf_and_cod xs ys hxs' hys
    simp only [List.map_cons, layerListSeq, ih hxs' hys]
    exact layerInsert_map_shiftLower n L (layerListSeq xs ys) hxy.1

private theorem layerListSeq_append_disjoint {S : Signature.{u}} (hS : S.StateEffectFree)
    {d₁ d₂ : ℕ} (xs ys : List (Layer S))
    (hxs : LayerListWF d₁ xs) (hsortx : LayerListSorted xs)
    (hys : LayerListWF d₂ ys) (hsorty : LayerListSorted ys) :
    layerListSeq (xs.map (·.shiftLower d₂)) (ys.map (·.shiftUpper (layerListCod d₁ xs))) =
      xs.map (·.shiftLower d₂) ++ ys.map (·.shiftUpper (layerListCod d₁ xs)) := by
  induction xs generalizing d₁ with
  | nil => rfl
  | cons L xs ih =>
    rcases hxs with ⟨hLdom, hxs'⟩
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons L₂ ys =>
        simp only [List.map_cons, List.map_nil, layerListSeq, layerInsert, layerListCod,
          List.nil_append, List.cons_append]
        have hlt : (L.shiftLower d₂).upper < (L₂.shiftUpper L.cod).height := by
          have hcod := hS.cod_pos L.gen
          have hdom := hS.dom_pos L₂.gen
          simp only [Layer.shiftLower, Layer.shiftUpper, Layer.height, Layer.cod]
          omega
        simp only [hlt, ↓reduceIte]
    | cons L' xs =>
      rcases hsortx with ⟨hltLL', hsortx'⟩
      have hrec := ih hxs' hsortx'
      simp only [List.map_cons, layerListSeq, layerListCod] at hrec ⊢
      rw [hrec]
      simp only [List.cons_append, layerInsert]
      have hlt : (L.shiftLower d₂).upper < (L'.shiftLower d₂).height := hltLL'
      simp only [hlt, ↓reduceIte]

/-! ### Normal-form representation `NFRep` and normalizing map `nf` (`main.tex:351-376`) -/

/-- Structural normal-form representation: either `id_n` or a non-empty list of layers. -/
inductive NFRep (S : Signature.{u}) : Type u
  | id (n : ℕ) : NFRep S
  | layers (head : Layer S) (tail : List (Layer S)) : NFRep S

namespace NFRep

variable {S : Signature.{u}}

/-- Domain of a normal-form representation. -/
@[expose]
def dom : NFRep S → ℕ
  | .id n => n
  | .layers L _ => L.dom

/-- Codomain of a normal-form representation. -/
@[expose]
def cod : NFRep S → ℕ
  | .id n => n
  | .layers L Ls => layerListCod L.cod Ls

/-- Well-formedness of a normal-form representation. -/
def WellFormed : NFRep S → Prop
  | .id _ => True
  | .layers L Ls => LayerListWF L.cod Ls

theorem wellFormed_id (n : ℕ) : (NFRep.id (S := S) n).WellFormed := trivial

theorem wellFormed_single (L : Layer S) : (NFRep.layers L []).WellFormed := by
  cases L; trivial

/-- Normal-form sortedness of a normal-form representation. -/
def IsSorted : NFRep S → Prop
  | .id _ => True
  | .layers L Ls => LayerListSorted (L :: Ls)

/-- Convert an `NFRep` to a raw syntax tree. -/
@[expose]
def toRaw : NFRep S → RawTerm S.Gen
  | .id n => .id n
  | .layers L Ls => layerListToRaw L Ls

/-- Sequential composition `•` on normal-form representations (`main.tex:362-370`). -/
@[expose]
def seq : NFRep S → NFRep S → NFRep S
  | .id _, b => b
  | a, .id _ => a
  | .layers L₁ Ls₁, .layers L₂ Ls₂ =>
    match layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
    | [] => .id 0
    | h :: t => .layers h t

/-- Parallel composition `⋆` on normal-form representations (`main.tex:371-375`). -/
@[expose]
def par : NFRep S → NFRep S → NFRep S
  | .id n, .id m => .id (n + m)
  | .id n, .layers L Ls => .layers (L.shiftUpper n) (Ls.map (·.shiftUpper n))
  | .layers L Ls, .id n => .layers (L.shiftLower n) (Ls.map (·.shiftLower n))
  | .layers L₁ Ls₁, .layers L₂ Ls₂ =>
    let c := layerListCod L₁.cod Ls₁
    let d := L₂.dom
    .layers (L₁.shiftLower d)
      (Ls₁.map (·.shiftLower d) ++ (L₂ :: Ls₂).map (·.shiftUpper c))

/-- Compute the normal-form representation of any raw term (`main.tex:355-359`). -/
@[expose]
def ofRaw (S : Signature.{u}) : RawTerm S.Gen → NFRep S
  | .id n => .id n
  | .gen g => .layers ⟨0, 0, g⟩ []
  | .seq u v => seq (ofRaw S u) (ofRaw S v)
  | .par u v => par (ofRaw S u) (ofRaw S v)

@[simp] theorem cod_id (n : ℕ) : (NFRep.id (S := S) n).cod = n := rfl
@[simp] theorem cod_layers (L : Layer S) (Ls : List (Layer S)) :
    (NFRep.layers L Ls).cod = layerListCod L.cod Ls := rfl
@[simp] theorem toRaw_id (n : ℕ) : (NFRep.id (S := S) n).toRaw = .id n := rfl
@[simp] theorem toRaw_layers (L : Layer S) (Ls : List (Layer S)) :
    (NFRep.layers L Ls).toRaw = layerListToRaw L Ls := rfl
@[simp] theorem par_id_id (n m : ℕ) : NFRep.par (S := S) (.id n) (.id m) = .id (n + m) := rfl
@[simp] theorem par_id_layers (n : ℕ) (L : Layer S) (Ls : List (Layer S)) :
    NFRep.par (.id n) (.layers L Ls) = .layers (L.shiftUpper n) (Ls.map (·.shiftUpper n)) := rfl
@[simp] theorem par_layers_id (L : Layer S) (Ls : List (Layer S)) (n : ℕ) :
    NFRep.par (.layers L Ls) (.id n) = .layers (L.shiftLower n) (Ls.map (·.shiftLower n)) := rfl
theorem seq_layers_id (L : Layer S) (Ls : List (Layer S)) (n : ℕ) :
    NFRep.seq (.layers L Ls) (.id n) = .layers L Ls := rfl
theorem seq_single_layers_of_lt {L₁ L₂ : Layer S} (Ls₂ : List (Layer S))
    (h : L₁.upper < L₂.height) :
    NFRep.seq (.layers L₁ []) (.layers L₂ Ls₂) = .layers L₁ (L₂ :: Ls₂) := by
  simp [NFRep.seq, layerListSeq, layerInsert, h]
@[simp] theorem ofRaw_id (n : ℕ) : NFRep.ofRaw S (.id n) = .id n := rfl
@[simp] theorem ofRaw_gen (g : S.Gen) : NFRep.ofRaw S (.gen g) = .layers ⟨0, 0, g⟩ [] := rfl
@[simp] theorem ofRaw_seq (u v : RawTerm S.Gen) :
    NFRep.ofRaw S (.seq u v) = NFRep.seq (NFRep.ofRaw S u) (NFRep.ofRaw S v) := rfl
@[simp] theorem ofRaw_par (u v : RawTerm S.Gen) :
    NFRep.ofRaw S (.par u v) = NFRep.par (NFRep.ofRaw S u) (NFRep.ofRaw S v) := rfl

theorem toRaw_dom (a : NFRep S) : a.toRaw.dom S = a.dom := by
  cases a with
  | id n => rfl
  | layers L Ls => exact layerListToRaw_dom L Ls

theorem toRaw_cod (a : NFRep S) : a.toRaw.cod S = a.cod := by
  cases a with
  | id n => rfl
  | layers L Ls => exact layerListToRaw_cod L Ls

theorem toRaw_wf {a : NFRep S} (hwf : a.WellFormed) : a.toRaw.WellFormed S := by
  cases a with
  | id _ => trivial
  | layers L Ls => exact layerListToRaw_wf L Ls hwf

theorem toRaw_isNormalForm {a : NFRep S} (hsort : a.IsSorted) : a.toRaw.IsNormalForm S := by
  cases a with
  | id n => exact RawTerm.IsNormalForm.id n
  | layers L Ls => exact RawTerm.IsNormalForm.layers (layerListToRaw_isNFLayers L Ls hsort)

theorem toRaw_injective {a b : NFRep S} (h : a.toRaw = b.toRaw) : a = b := by
  induction a generalizing b with
  | id n =>
    cases b with
    | id m => simp only [toRaw, RawTerm.id.injEq] at h; rw [h]
    | layers L Ls => cases Ls <;> simp [toRaw, layerListToRaw, Layer.toRaw] at h
  | layers L Ls =>
    cases b with
    | id m => cases Ls <;> simp [toRaw, layerListToRaw, Layer.toRaw] at h
    | layers L' Ls' =>
      suffices ∀ (L₁ L₂ : Layer S) (t₁ t₂ : List (Layer S)),
          layerListToRaw L₁ t₁ = layerListToRaw L₂ t₂ → L₁ = L₂ ∧ t₁ = t₂ by
        obtain ⟨hL, hLs⟩ := this L L' Ls Ls' h
        rw [hL, hLs]
      intro L₁ L₂ t₁ t₂ hraw
      induction t₁ generalizing L₁ L₂ t₂ with
      | nil =>
        cases t₂ with
        | nil =>
          simp only [layerListToRaw, Layer.toRaw, RawTerm.par.injEq, RawTerm.id.injEq,
            RawTerm.gen.injEq] at hraw
          exact ⟨Layer.ext hraw.1 hraw.2.2 hraw.2.1, rfl⟩
        | cons _ _ => simp [layerListToRaw, Layer.toRaw] at hraw
      | cons x xs ih =>
        cases t₂ with
        | nil => simp [layerListToRaw, Layer.toRaw] at hraw
        | cons y ys =>
          simp only [layerListToRaw, RawTerm.seq.injEq, Layer.toRaw, RawTerm.par.injEq,
            RawTerm.id.injEq, RawTerm.gen.injEq] at hraw
          obtain ⟨hx, hxs⟩ := ih x y ys hraw.2
          exact ⟨Layer.ext hraw.1.1 hraw.1.2.2 hraw.1.2.1, by rw [hx, hxs]⟩

/-- Convert a well-formed `NFRep` into a `Term S`. -/
def toTerm (a : NFRep S) (hwf : a.WellFormed) : Term S :=
  ⟨a.toRaw, a.toRaw_wf hwf⟩

@[simp] theorem toTerm_raw (a : NFRep S) (hwf : a.WellFormed) : (a.toTerm hwf).raw = a.toRaw := by
  rfl

@[simp] theorem seq_id_left (n : ℕ) (b : NFRep S) : seq (.id n) b = b := rfl

theorem seq_id_right {a : NFRep S} {n : ℕ} (h : a.cod = n) : seq a (.id n) = a := by
  cases a with
  | id m => simp only [cod] at h; rw [h]; rfl
  | layers _ _ => rfl

theorem seq_wf_dom_cod {a b : NFRep S} (ha : a.WellFormed) (hb : b.WellFormed)
    (hmatch : a.cod = b.dom) :
    (seq a b).WellFormed ∧ (seq a b).dom = a.dom ∧ (seq a b).cod = b.cod := by
  cases a with
  | id n =>
    simp only [cod] at hmatch
    exact ⟨hb, hmatch.symm, rfl⟩
  | layers L₁ Ls₁ =>
    cases b with
    | id m =>
      simp only [dom] at hmatch
      exact ⟨ha, rfl, hmatch⟩
    | layers L₂ Ls₂ =>
      have h12 := layerListSeq_wf_and_cod (L₁ :: Ls₁) (L₂ :: Ls₂)
        ⟨rfl, ha⟩ ⟨hmatch.symm, hb⟩
      have hne : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) ≠ [] :=
        layerListSeq_ne_nil_of_left (by simp)
      cases hEq : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
      | nil => exact (hne hEq).elim
      | cons h t =>
        rw [hEq] at h12
        rcases h12 with ⟨⟨hhdom, htwf⟩, hcod⟩
        simp only [seq, hEq, WellFormed, dom, cod]
        refine ⟨htwf, hhdom, ?_⟩
        simpa [layerListCod] using hcod

theorem seq_isSorted (hS : S.StateEffectFree) {a b : NFRep S}
    (ha : a.WellFormed) (hb : b.WellFormed) (hmatch : a.cod = b.dom)
    (hsa : a.IsSorted) (hsb : b.IsSorted) :
    (seq a b).IsSorted := by
  cases a with
  | id _ => exact hsb
  | layers L₁ Ls₁ =>
    cases b with
    | id _ => exact hsa
    | layers L₂ Ls₂ =>
      have hne : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) ≠ [] :=
        layerListSeq_ne_nil_of_left (by simp)
      have hsort := layerListSeq_sorted hS (L₁ :: Ls₁) (L₂ :: Ls₂)
        ⟨rfl, ha⟩ ⟨hmatch.symm, hb⟩ hsb
      cases hEq : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
      | nil => exact (hne hEq).elim
      | cons h t => rw [hEq] at hsort; simp [seq, hEq, IsSorted, hsort]

theorem par_wf_dom_cod {a b : NFRep S} (ha : a.WellFormed) (hb : b.WellFormed) :
    (par a b).WellFormed ∧ (par a b).dom = a.dom + b.dom ∧ (par a b).cod = a.cod + b.cod := by
  cases a with
  | id n =>
    cases b with
    | id m => exact ⟨trivial, rfl, rfl⟩
    | layers L Ls =>
      have h := layerListWF_map_shiftUpper n L.cod Ls hb
      refine ⟨by simp only [par, WellFormed, Layer.shiftUpper_cod]; exact h.1,
        by simp [par, dom], ?_⟩
      simp only [par, cod, Layer.shiftUpper_cod]
      exact h.2
  | layers L Ls =>
    cases b with
    | id m =>
      have h := layerListWF_map_shiftLower m L.cod Ls ha
      refine ⟨by simp only [par, WellFormed, Layer.shiftLower_cod]; exact h.1,
        by simp [par, dom], ?_⟩
      simp only [par, cod, Layer.shiftLower_cod]
      exact h.2
    | layers L₂ Ls₂ =>
      have h1 := layerListWF_map_shiftLower L₂.dom L.cod Ls ha
      have h2 := layerListWF_map_shiftUpper (layerListCod L.cod Ls) L₂.dom (L₂ :: Ls₂) ⟨rfl, hb⟩
      have happ := layerListWF_append (Ls.map (·.shiftLower L₂.dom))
        ((L₂ :: Ls₂).map (·.shiftUpper (layerListCod L.cod Ls)))
        (by simpa using h1.1) (by simpa [h1.2, Nat.add_comm] using h2.1)
      refine ⟨?_, by simp [par, dom], ?_⟩
      · simpa [par, WellFormed, Layer.shiftLower_cod] using happ.1
      · simp only [par, cod, Layer.shiftLower_cod]
        rw [happ.2]
        have hcod1 : layerListCod (L.cod + L₂.dom) (Ls.map (·.shiftLower L₂.dom)) =
            layerListCod L.cod Ls + L₂.dom := h1.2
        rw [hcod1]
        simpa [layerListCod] using h2.2

private theorem layerListSorted_append_shifted {S : Signature.{u}} (hS : S.StateEffectFree)
    (L₁ : Layer S) (Ls₁ : List (Layer S)) (L₂ : Layer S) (Ls₂ : List (Layer S))
    (h1 : LayerListWF L₁.cod Ls₁) (hs1 : LayerListSorted (L₁ :: Ls₁))
    (hs2 : LayerListSorted (L₂ :: Ls₂)) :
    LayerListSorted ((L₁ :: Ls₁).map (·.shiftLower L₂.dom) ++
      (L₂ :: Ls₂).map (·.shiftUpper (layerListCod L₁.cod Ls₁))) := by
  induction Ls₁ generalizing L₁ with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, layerListCod]
    refine ⟨?_, layerListSorted_map_shiftUpper L₁.cod (L₂ :: Ls₂) hs2⟩
    have hcod1 := hS.cod_pos L₁.gen
    have hdom2 := hS.dom_pos L₂.gen
    simp only [Layer.shiftLower, Layer.shiftUpper, Layer.height, Layer.cod]
    omega
  | cons L₁' Ls₁ ih =>
    rcases h1 with ⟨_, h1'⟩
    rcases hs1 with ⟨hlt, hs1'⟩
    simp only [List.map_cons, List.cons_append, layerListCod]
    exact ⟨hlt, ih L₁' h1' hs1'⟩

theorem par_isSorted (hS : S.StateEffectFree) {a b : NFRep S}
    (ha : a.WellFormed) (hsa : a.IsSorted) (hsb : b.IsSorted) :
    (par a b).IsSorted := by
  cases a with
  | id n =>
    cases b with
    | id m => trivial
    | layers L Ls => exact layerListSorted_map_shiftUpper n (L :: Ls) hsb
  | layers L Ls =>
    cases b with
    | id m => exact layerListSorted_map_shiftLower m (L :: Ls) hsa
    | layers L₂ Ls₂ => exact layerListSorted_append_shifted hS L Ls L₂ Ls₂ ha hsa hsb

/-- Associativity of `NFRep.seq` (`•`) on well-formed normal forms (`main.tex:370`). -/
theorem seq_assoc (hS : S.StateEffectFree) {a b c : NFRep S}
    (ha : a.WellFormed) (hb : b.WellFormed) (hc : c.WellFormed)
    (hab : a.cod = b.dom) (hbc : b.cod = c.dom) :
    seq (seq a b) c = seq a (seq b c) := by
  cases a with
  | id _ => rfl
  | layers L₁ Ls₁ =>
    cases b with
    | id _ => rfl
    | layers L₂ Ls₂ =>
      cases c with
      | id n =>
        have hne12 : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) ≠ [] :=
          layerListSeq_ne_nil_of_left (by simp)
        cases h12 : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
        | nil => exact (hne12 h12).elim
        | cons h₁ t₁ => simp [seq, h12]
      | layers L₃ Ls₃ =>
        have hne12 : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) ≠ [] :=
          layerListSeq_ne_nil_of_left (by simp)
        have hne23 : layerListSeq (L₂ :: Ls₂) (L₃ :: Ls₃) ≠ [] :=
          layerListSeq_ne_nil_of_left (by simp)
        have hassoc := layerListSeq_assoc hS (L₁ :: Ls₁) (L₂ :: Ls₂) (L₃ :: Ls₃)
          ⟨rfl, ha⟩ ⟨hab.symm, hb⟩
          (by simpa [layerListCod] using (show LayerListWF (layerListCod L₂.cod Ls₂) (L₃ :: Ls₃)
            from ⟨hbc.symm, hc⟩))
        cases h12 : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
        | nil => exact (hne12 h12).elim
        | cons h₁ t₁ =>
          cases h23 : layerListSeq (L₂ :: Ls₂) (L₃ :: Ls₃) with
          | nil => exact (hne23 h23).elim
          | cons h₂ t₂ =>
            simp only [seq, h12, h23]
            rw [h12, h23] at hassoc
            rw [hassoc]

/-- Associativity of `NFRep.par` (`⋆`) on well-formed normal forms (`main.tex:371-375`). -/
theorem par_assoc {a b c : NFRep S} (ha : a.WellFormed) (hb : b.WellFormed) (hc : c.WellFormed) :
    par (par a b) c = par a (par b c) := by
  have hU : ∀ (x y : ℕ) (L : Layer S),
      L.shiftUpper (x + y) = (L.shiftUpper y).shiftUpper x := fun x y L ↦ by
    ext <;> simp only [Layer.shiftUpper]
    omega
  have hL : ∀ (x y : ℕ) (L : Layer S),
      (L.shiftLower x).shiftLower y = L.shiftLower (x + y) := fun x y L ↦
    Layer.shiftLower_shiftLower y x L
  cases a with
  | id n =>
    cases b with
    | id m =>
      cases c with
      | id k => simp [par, Nat.add_assoc]
      | layers L₃ Ls₃ =>
        simp only [par, layers.injEq, List.map_map]
        exact ⟨hU n m L₃, List.map_congr_left fun L _ ↦ hU n m L⟩
    | layers L₂ Ls₂ =>
      cases c with
      | id k =>
        simp only [par, layers.injEq, List.map_map]
        exact ⟨rfl, List.map_congr_left fun _ _ ↦ rfl⟩
      | layers L₃ Ls₃ =>
        have h2 := layerListWF_map_shiftUpper n L₂.cod Ls₂ hb
        simp only [par, layers.injEq, List.map_append, List.map_map, Layer.shiftUpper_cod,
          h2.2]
        refine ⟨rfl, ?_⟩
        congr 1
        exact List.map_congr_left fun L _ ↦ hU n (layerListCod L₂.cod Ls₂) L
  | layers L₁ Ls₁ =>
    cases b with
    | id m =>
      cases c with
      | id k =>
        simp only [par, layers.injEq, List.map_map]
        exact ⟨hL m k L₁, List.map_congr_left fun L _ ↦ hL m k L⟩
      | layers L₃ Ls₃ =>
        have h1 := layerListWF_map_shiftLower m L₁.cod Ls₁ ha
        simp only [par, layers.injEq, List.map_map, Layer.shiftLower_cod, Layer.shiftUpper_dom,
          h1.2]
        refine ⟨hL m L₃.dom L₁, ?_⟩
        congr 1
        · exact List.map_congr_left fun L _ ↦ hL m L₃.dom L
        · rw [← List.map_cons, List.map_map]
          exact List.map_congr_left fun L _ ↦ by
            simpa [Function.comp_apply] using hU (layerListCod L₁.cod Ls₁) m L
    | layers L₂ Ls₂ =>
      cases c with
      | id k =>
        simp only [par, layers.injEq, List.map_append, List.map_map, Layer.shiftLower_dom]
        refine ⟨hL L₂.dom k L₁, ?_⟩
        congr 1
        · exact List.map_congr_left fun L _ ↦ hL L₂.dom k L
        · rw [← List.map_cons, List.map_map]
          exact List.map_congr_left fun _ _ ↦ rfl
      | layers L₃ Ls₃ =>
        have h1 := layerListWF_map_shiftLower L₂.dom L₁.cod Ls₁ ha
        have h2 := layerListWF_map_shiftUpper (layerListCod L₁.cod Ls₁) L₂.dom (L₂ :: Ls₂) ⟨rfl, hb⟩
        have happ := layerListWF_append (Ls₁.map (·.shiftLower L₂.dom))
          ((L₂ :: Ls₂).map (·.shiftUpper (layerListCod L₁.cod Ls₁)))
          (by simpa using h1.1) (by simpa [h1.2, Nat.add_comm] using h2.1)
        have hcod12 : layerListCod (L₁.cod + L₂.dom)
            (Ls₁.map (·.shiftLower L₂.dom) ++
              (L₂ :: Ls₂).map (·.shiftUpper (layerListCod L₁.cod Ls₁))) =
            layerListCod L₁.cod Ls₁ + layerListCod L₂.cod Ls₂ := by
          rw [happ.2, h1.2]
          simpa [layerListCod] using h2.2
        simp only [par, layers.injEq, List.map_append, List.map_map, List.append_assoc,
          Layer.shiftLower_cod, Layer.shiftLower_dom, hcod12]
        refine ⟨hL L₂.dom L₃.dom L₁, ?_⟩
        congr 1
        · exact List.map_congr_left fun L _ ↦ hL L₂.dom L₃.dom L
        · simp only [List.map_cons, List.map_append, List.cons_append, List.map_map,
            Function.comp_apply, Layer.shiftUpper_shiftLower]
          congr 1
          congr 1
          · congr 1
            · exact hU (layerListCod L₁.cod Ls₁) (layerListCod L₂.cod Ls₂) L₃
            · exact List.map_congr_left fun L _ ↦
                hU (layerListCod L₁.cod Ls₁) (layerListCod L₂.cod Ls₂) L

/-- Interchange-split law for `NFRep.par` (`(R7)`):
`a ⋆ b = (a ⋆ id_{dom b}) • (id_{cod a} ⋆ b)`. -/
theorem par_eq_seq (hS : S.StateEffectFree) {a b : NFRep S}
    (ha : a.WellFormed) (hb : b.WellFormed) (hsa : a.IsSorted) (hsb : b.IsSorted) :
    par a b = seq (par a (.id b.dom)) (par (.id a.cod) b) := by
  cases a with
  | id n =>
    cases b with
    | id m => simp [par, dom, cod, seq]
    | layers L₂ Ls₂ => simp [par, dom, cod, seq]
  | layers L₁ Ls₁ =>
    cases b with
    | id m => simp [par, dom, cod, seq]
    | layers L₂ Ls₂ =>
      have hdisj := layerListSeq_append_disjoint hS (L₁ :: Ls₁) (L₂ :: Ls₂)
        ⟨rfl, ha⟩ hsa ⟨rfl, hb⟩ hsb
      simp only [par, dom, cod, seq, List.map_cons, List.cons_append, layerListCod] at hdisj ⊢
      rw [hdisj]

/-- Left identity-distributivity (`(R8)`): `id_n ⋆ (a • b) = (id_n ⋆ a) • (id_n ⋆ b)`. -/
theorem par_id_left_seq (n : ℕ) (a b : NFRep S) :
    par (.id n) (seq a b) = seq (par (.id n) a) (par (.id n) b) := by
  cases a with
  | id m => rfl
  | layers L₁ Ls₁ =>
    cases b with
    | id m => rfl
    | layers L₂ Ls₂ =>
      have hne : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) ≠ [] :=
        layerListSeq_ne_nil_of_left (by simp)
      have hmap := layerListSeq_map_shiftUpper n (L₁ :: Ls₁) (L₂ :: Ls₂)
      simp only [List.map_cons] at hmap
      simp only [seq, par]
      rw [hmap]
      cases hEq : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
      | nil => exact (hne hEq).elim
      | cons h t => simp

/-- Right identity-distributivity (`(R9)`): `(a • b) ⋆ id_n = (a ⋆ id_n) • (b ⋆ id_n)`. -/
theorem par_id_right_seq (n : ℕ) {a b : NFRep S}
    (ha : a.WellFormed) (hb : b.WellFormed) (hab : a.cod = b.dom) :
    par (seq a b) (.id n) = seq (par a (.id n)) (par b (.id n)) := by
  cases a with
  | id m => rfl
  | layers L₁ Ls₁ =>
    cases b with
    | id m => rfl
    | layers L₂ Ls₂ =>
      have hne : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) ≠ [] :=
        layerListSeq_ne_nil_of_left (by simp)
      have hmap := layerListSeq_map_shiftLower n (L₁ :: Ls₁) (L₂ :: Ls₂)
        ⟨rfl, ha⟩ (by simpa [layerListCod] using (show LayerListWF (layerListCod L₁.cod Ls₁)
          (L₂ :: Ls₂) from ⟨hab.symm, hb⟩))
      simp only [List.map_cons] at hmap
      simp only [seq, par]
      rw [hmap]
      cases hEq : layerListSeq (L₁ :: Ls₁) (L₂ :: Ls₂) with
      | nil => exact (hne hEq).elim
      | cons h t => simp

/-- Layer commutation on `NFRep.seq` (`(R10)` and `(R11)`). -/
theorem seq_layer_comm (hS : S.StateEffectFree) (L₁ L₂ : Layer S) (rest : NFRep S)
    (h12 : L₁.cod = L₂.dom) (hge : L₂.height ≤ L₁.upper)
    (hrest : rest.WellFormed) (h2r : L₂.cod = rest.dom) :
    seq (.layers L₁ []) (seq (.layers L₂ []) rest) =
      seq (.layers ⟨L₂.upper, L₂.lower + S.dom L₁.gen - S.cod L₁.gen, L₂.gen⟩ [])
        (seq (.layers ⟨L₁.upper + S.cod L₂.gen - S.dom L₂.gen, L₁.lower, L₁.gen⟩ []) rest) := by
  let L₂' : Layer S := ⟨L₂.upper, L₂.lower + S.dom L₁.gen - S.cod L₁.gen, L₂.gen⟩
  let L₁' : Layer S := ⟨L₁.upper + S.cod L₂.gen - S.dom L₂.gen, L₁.lower, L₁.gen⟩
  cases rest with
  | id m =>
    have hcomm := layerInsert_comm hS L₁ L₂ [] h12 hge trivial
    simp only [seq, layerListSeq]
    exact congrArg
      (fun xs ↦ match xs with | [] => NFRep.id (S := S) 0 | h :: t => NFRep.layers h t)
      (by simpa [layerInsert] using hcomm)
  | layers L₃ Ls₃ =>
    have hcomm := layerInsert_comm hS L₁ L₂ (L₃ :: Ls₃) h12 hge ⟨h2r.symm, hrest⟩
    have hneL : layerInsert L₂ (L₃ :: Ls₃) ≠ [] := layerInsert_ne_nil L₂ _
    have hneR : layerInsert L₁' (L₃ :: Ls₃) ≠ [] := layerInsert_ne_nil L₁' _
    simp only [seq, layerListSeq]
    cases hEqL : layerInsert L₂ (L₃ :: Ls₃) with
    | nil => exact (hneL hEqL).elim
    | cons a as =>
      cases hEqR : layerInsert L₁' (L₃ :: Ls₃) with
      | nil => exact (hneR hEqR).elim
      | cons b bs =>
        rw [hEqL, hEqR] at hcomm
        simp only [layerListSeq]
        rw [hcomm]

theorem ofRaw_wf_dom_cod {t : RawTerm S.Gen} (ht : t.WellFormed S) :
    (ofRaw S t).WellFormed ∧ (ofRaw S t).dom = t.dom S ∧ (ofRaw S t).cod = t.cod S := by
  induction t with
  | id n => exact ⟨trivial, rfl, rfl⟩
  | gen g =>
    exact ⟨trivial, by simp [ofRaw, dom, Layer.dom],
      by simp [ofRaw, cod, Layer.cod, layerListCod]⟩
  | seq u v ihu ihv =>
    rcases ht with ⟨hu, hv, huv⟩
    obtain ⟨wfu, domu, codu⟩ := ihu hu
    obtain ⟨wfv, domv, codv⟩ := ihv hv
    have hseq := seq_wf_dom_cod wfu wfv (by rw [codu, domv, huv])
    exact ⟨hseq.1, by rw [ofRaw, hseq.2.1, domu]; rfl, by rw [ofRaw, hseq.2.2, codv]; rfl⟩
  | par u v ihu ihv =>
    rcases ht with ⟨hu, hv⟩
    obtain ⟨wfu, domu, codu⟩ := ihu hu
    obtain ⟨wfv, domv, codv⟩ := ihv hv
    have hpar := par_wf_dom_cod wfu wfv
    exact ⟨hpar.1, by rw [ofRaw, hpar.2.1, domu, domv]; rfl,
      by rw [ofRaw, hpar.2.2, codu, codv]; rfl⟩

theorem ofRaw_isSorted (hS : S.StateEffectFree) {t : RawTerm S.Gen} (ht : t.WellFormed S) :
    (ofRaw S t).IsSorted := by
  induction t with
  | id _ => trivial
  | gen _ => trivial
  | seq u v ihu ihv =>
    rcases ht with ⟨hu, hv, huv⟩
    obtain ⟨wfu, _, codu⟩ := ofRaw_wf_dom_cod hu
    obtain ⟨wfv, domv, _⟩ := ofRaw_wf_dom_cod hv
    exact seq_isSorted hS wfu wfv (by rw [codu, domv, huv]) (ihu hu) (ihv hv)
  | par u v ihu ihv =>
    rcases ht with ⟨hu, hv⟩
    obtain ⟨wfu, _, _⟩ := ofRaw_wf_dom_cod hu
    exact par_isSorted hS wfu (ihu hu) (ihv hv)

@[simp] theorem ofRaw_layerRaw (k ℓ : ℕ) (g : S.Gen) :
    ofRaw S (layerRaw k ℓ g) = .layers ⟨k, ℓ, g⟩ [] := by
  simp [layerRaw, ofRaw, par, Layer.shiftUpper, Layer.shiftLower]

end NFRep

/-- The normalizing map `NF : ⟨Σ⟩ → ⟨Σ⟩^nf` (Definition 2, `def:nfmap`, `main.tex:351-376`). -/
def nf {S : Signature.{u}} (t : Term S) : Term S :=
  (NFRep.ofRaw S t.raw).toTerm (NFRep.ofRaw_wf_dom_cod t.wf).1

/-- Sequential normal-form composition `•` on terms (`main.tex:361-370`). -/
def nfSeq {S : Signature.{u}} (t₁ t₂ : Term S) (h : t₁.cod = t₂.dom) : Term S :=
  (NFRep.seq (NFRep.ofRaw S t₁.raw) (NFRep.ofRaw S t₂.raw)).toTerm
    (NFRep.seq_wf_dom_cod (NFRep.ofRaw_wf_dom_cod t₁.wf).1 (NFRep.ofRaw_wf_dom_cod t₂.wf).1
      (by
        rw [(NFRep.ofRaw_wf_dom_cod t₁.wf).2.2, (NFRep.ofRaw_wf_dom_cod t₂.wf).2.1]
        exact h)).1

/-- Parallel normal-form composition `⋆` on terms (`main.tex:371-375`). -/
def nfPar {S : Signature.{u}} (t₁ t₂ : Term S) : Term S :=
  (NFRep.par (NFRep.ofRaw S t₁.raw) (NFRep.ofRaw S t₂.raw)).toTerm
    (NFRep.par_wf_dom_cod (NFRep.ofRaw_wf_dom_cod t₁.wf).1 (NFRep.ofRaw_wf_dom_cod t₂.wf).1).1

theorem nf_raw {S : Signature.{u}} (t : Term S) :
    (nf t).raw = (NFRep.ofRaw S t.raw).toRaw := by rfl

@[simp] theorem nf_dom {S : Signature.{u}} (t : Term S) : (nf t).dom = t.dom := by
  simpa [nf, Term.dom_eq_raw_dom, NFRep.toTerm, NFRep.toRaw_dom] using
    (NFRep.ofRaw_wf_dom_cod t.wf).2.1

@[simp] theorem nf_cod {S : Signature.{u}} (t : Term S) : (nf t).cod = t.cod := by
  simpa [nf, Term.cod_eq_raw_cod, NFRep.toTerm, NFRep.toRaw_cod] using
    (NFRep.ofRaw_wf_dom_cod t.wf).2.2

/-- `NF(t)` is always in normal form when `S` is state-and-effect-free (`def:nfmap`). -/
theorem nf_isNormalForm {S : Signature.{u}} (hS : S.StateEffectFree) (t : Term S) :
    (nf t).IsNormalForm :=
  NFRep.toRaw_isNormalForm (NFRep.ofRaw_isSorted hS t.wf)

@[simp] theorem nf_id {S : Signature.{u}} (n : ℕ) : nf (Term.id (S := S) n) = Term.id n := by
  ext; rfl

@[simp] theorem nf_gen {S : Signature.{u}} (g : S.Gen) :
    nf (Term.gen (S := S) g) = layerTerm 0 0 g := by
  ext; rfl

@[simp] theorem nf_layer {S : Signature.{u}} (k ℓ : ℕ) (g : S.Gen) :
    nf (layerTerm (S := S) k ℓ g) = layerTerm k ℓ g := by
  ext
  rw [nf_raw, layerTerm_raw, NFRep.ofRaw_layerRaw]
  rfl

theorem nf_seq {S : Signature.{u}} (u v : Term S) (h : u.cod = v.dom) :
    nf (Term.seq u v h) = nfSeq u v h := by
  ext; rfl

theorem nf_par {S : Signature.{u}} (u v : Term S) :
    nf (Term.par u v) = nfPar u v := by
  ext; rfl

private theorem ofRaw_isNFLayers {S : Signature.{u}} {h : ℕ} {t : RawTerm S.Gen}
    (hnf : t.IsNFLayers S h) :
    ∃ L Ls, NFRep.ofRaw S t = .layers L Ls ∧ L.height = h ∧ (NFRep.ofRaw S t).toRaw = t := by
  induction hnf with
  | single k ℓ g =>
    refine ⟨⟨k, ℓ, g⟩, [], NFRep.ofRaw_layerRaw k ℓ g, rfl, ?_⟩
    rw [NFRep.ofRaw_layerRaw]; rfl
  | cons k ℓ g hrest hlt ih =>
    rcases ih with ⟨L₂, Ls₂, hof, hht, hraw⟩
    refine ⟨⟨k, ℓ, g⟩, L₂ :: Ls₂, ?_, rfl, ?_⟩
    · simp only [NFRep.ofRaw, NFRep.ofRaw_layerRaw, hof, NFRep.seq, layerListSeq, layerInsert]
      rw [hht]
      simp [hlt]
    · simp only [NFRep.ofRaw, NFRep.ofRaw_layerRaw, hof, NFRep.seq, layerListSeq, layerInsert]
      rw [hht]
      simp only [hlt, ↓reduceIte, NFRep.toRaw, layerListToRaw]
      rw [← hraw, hof]
      rfl

/-- **Lemma 1** (`lem:nfnfterm`, `main.tex:381-383`):
`NF(t) = t` for every term `t ∈ ⟨Σ⟩^nf` in normal form. -/
theorem nf_of_isNormalForm {S : Signature.{u}} {t : Term S} (ht : t.IsNormalForm) :
    nf t = t := by
  rcases t with ⟨raw, wf⟩
  ext
  rw [nf_raw]
  change (NFRep.ofRaw S raw).toRaw = raw
  cases ht with
  | id n => rfl
  | layers hnf =>
    obtain ⟨_, _, _, _, hraw⟩ := ofRaw_isNFLayers hnf
    exact hraw

/-- Two terms have equal `NF` if and only if they have equal `NFRep.ofRaw`. -/
theorem nf_eq_iff_ofRaw_eq {S : Signature.{u}} {t₁ t₂ : Term S} :
    nf t₁ = nf t₂ ↔ NFRep.ofRaw S t₁.raw = NFRep.ofRaw S t₂.raw := by
  constructor
  · intro h
    exact NFRep.toRaw_injective (congrArg Term.raw h)
  · intro h
    ext
    simp [nf_raw, h]

end Papers.arxiv_2602_11035
