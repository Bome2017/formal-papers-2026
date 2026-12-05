module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_14628.HypergraphModels

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Interaction Families and Boolean Flagship Models

This module formalizes Sections 2.3–2.4 of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`).

## Main declarations

- `InteractionFamily`, `InteractionFamily.evalMultiset`, `InteractionFamily.inducedModel`,
  `InteractionFamily.inducedLooplessModel`: permutation-invariant interaction families, canonical
  multiset evaluation, and induced hypergraphical models.
- `InteractionFamilyIso`, `InteractionFamilyIso.toModelIso`: isomorphisms of interaction families
  and induced model isomorphisms (Proposition 2.17).
- `vectorPottsFamily`: higher-order vector Potts interaction family (Example 2.18).
- `HypergraphicalModel.IsBoolean`, `InteractionFamily.IsBoolean`, `binaryReduction_iso`: boolean
  models/families and binary reduction (Remark 2.20).
- `parityIsingFamily`, `boolParityIsingFamily`, `parityIsing_iso_boolParityIsing`,
  `deltaPottsFamily`, `deltaPottsTwo_not_iso_parityIsing`, `andIsingFamily`: the Parity Ising,
  boolean Parity Ising, Delta Potts, and And Ising interaction families and their isomorphism /
  non-isomorphism relations (Propositions 2.23 and 2.25).

## Source correspondence

In `mainaxv.tex` (`arXiv:2608.14628v1`):
- `\label{def:family}`, `\label{def:modinst}`: `InteractionFamily`,
  `InteractionFamily.inducedModel`.
- `\label{def:modclassiso}`, `\label{prop:isoinstant}`: `InteractionFamilyIso`,
  `InteractionFamilyIso.toModelIso`.
- `\label{ex:vectorpotts}`: `vectorPottsFamily`.
- Definition (Boolean models/families), `\label{rem:binary_reduction}`:
  `HypergraphicalModel.IsBoolean`, `InteractionFamily.IsBoolean`, `binaryReduction_iso`.
- `\label{def:parisclass}`, Definition (boolean Parity Ising), `\label{prop:parisboiso}`:
  `parityIsingFamily`, `boolParityIsingFamily`, `parityIsing_iso_boolParityIsing`.
- `\label{def:delpottsfam}`, `\label{prop:potts_parity_noniso}`: `deltaPottsFamily`,
  `deltaPottsTwo_not_iso_parityIsing`.
- Definition (And Ising): `andIsingFamily`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Interaction Families and Induced Hypergraphical Models -/

/-- Definition 2.14 (`def:family`): An *interaction family* `I = (S, {Φ^k}_{k ≥ 0})` consists of
a family of permutation-invariant functions `phi k : (Fin k → S) → ℂ`. -/
structure InteractionFamily (S : Type*) where
  /-- The `k`-body interaction function `Φ^k : S^k → ℂ`. -/
  phi : (k : ℕ) → (Fin k → S) → ℂ
  /-- Permutation invariance of `Φ^k` for every `k ∈ ℕ`. -/
  symm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : Fin k → S), phi k (s ∘ σ) = phi k s

namespace InteractionFamily

section EvalAndInduced

variable {S S' V E : Type*}

private lemma phi_congr_length (I : InteractionFamily S) {m n : ℕ} (h : m = n)
    {f : Fin m → S} {g : Fin n → S} (hfg : ∀ i : Fin m, f i = g (Fin.cast h i)) :
    I.phi m f = I.phi n g := by
  subst h
  congr 1
  funext i
  exact hfg i

/-- Canonical evaluation of an interaction family `I` on any multiset `m : Multiset S`, defined by
lifting `l ↦ I.phi l.length (fun i ↦ l[i])` across list permutations. -/
def evalMultiset (I : InteractionFamily S) (m : Multiset S) : ℂ :=
  Quot.liftOn m (fun l ↦ I.phi l.length (fun i ↦ l[i])) fun l₁ l₂ hperm ↦ by
    have hlen : l₁.length = l₂.length := hperm.length_eq
    have h1 : I.phi l₁.length (fun i ↦ l₁[i]) =
        I.phi l₁.length (fun i ↦ l₂[Fin.cast hlen i]) := by
      refine (isSymmetric_iff_multiset_eq (I.phi l₁.length)).mp (I.symm l₁.length) _ _ ?_
      apply Multiset.coe_eq_coe.mpr
      have hl1 : List.ofFn (fun i : Fin l₁.length ↦ l₁[i]) = l₁ := by
        refine List.ext_getElem (by simp) fun n hn1 hn2 ↦ by simp
      have hl2 : List.ofFn (fun i : Fin l₁.length ↦ l₂[Fin.cast hlen i]) = l₂ := by
        refine List.ext_getElem (by simp [hlen]) fun n hn1 hn2 ↦ by simp
      rw [hl1, hl2]
      exact hperm
    exact h1.trans (I.phi_congr_length hlen fun _ ↦ rfl)

/-- Evaluating `I.evalMultiset` on a coerced list `l : List S`. -/
@[simp] lemma evalMultiset_coe (I : InteractionFamily S) (l : List S) :
    I.evalMultiset (l : Multiset S) = I.phi l.length (fun i ↦ l[i]) := by rfl

/-- Evaluating `I.evalMultiset` on the multiset of entries of a tuple `s : Fin k → S` recovers
`I.phi k s`. -/
lemma evalMultiset_ofFn (I : InteractionFamily S) {k : ℕ} (s : Fin k → S) :
    I.evalMultiset (List.ofFn s : Multiset S) = I.phi k s := by
  rw [evalMultiset_coe]
  exact I.phi_congr_length List.length_ofFn fun i ↦ by
    simp [Fin.getElem_fin, List.getElem_ofFn, Fin.cast]

/-- Evaluating `I.evalMultiset` on the empty multiset recovers `I.phi 0 Fin.elim0`. -/
@[simp] lemma evalMultiset_zero (I : InteractionFamily S) :
    I.evalMultiset 0 = I.phi 0 Fin.elim0 := by
  have h0 : (0 : Multiset S) = (List.ofFn (Fin.elim0 : Fin 0 → S) : Multiset S) := rfl
  rw [h0, evalMultiset_ofFn]

/-- Evaluating `I.evalMultiset` on `A.val.map s` via any enumeration `b : Fin #A ≃ A` of a finite
set `A : Finset α`. -/
lemma evalMultiset_finset_equiv {α : Type*} (I : InteractionFamily S) (A : Finset α)
    (s : α → S) (b : Fin #A ≃ A) :
    I.evalMultiset (A.val.map s) = I.phi #A (fun i ↦ s (b i).1) := by
  rw [← evalMultiset_ofFn]
  congr 1
  have hndA : A.val.Nodup := A.nodup
  have hndF : (List.ofFn (fun i : Fin #A ↦ (b i).1) : Multiset α).Nodup := by
    rw [Multiset.coe_nodup, List.nodup_ofFn]
    intro i j hij
    exact b.injective (Subtype.ext hij)
  have hm : A.val = (List.ofFn (fun i : Fin #A ↦ (b i).1) : Multiset α) := by
    refine (Multiset.Nodup.ext hndA hndF).mpr fun a ↦ ?_
    simp only [Finset.mem_val, Multiset.mem_coe, List.mem_ofFn]
    constructor
    · intro ha
      exact ⟨b.symm ⟨a, ha⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (b i).2
  rw [hm]
  simp [List.map_ofFn, Function.comp_def]

/-- Definition 2.15 (`def:modinst`): The hypergraphical model `M(H; I)` induced by an interaction
family `I` on a hypergraph `H`. -/
def inducedModel [DecidableEq E] (I : InteractionFamily S) (H : MultisetHypergraph V E) :
    HypergraphicalModel H S where
  phi e s := if he : e ∈ H.edges then I.evalMultiset (H.restrictState he s) else 0
  locality e he s s' hres := by
    simp only [he, ↓reduceDIte]
    exact congrArg I.evalMultiset hres
  duplicate_eq e₁ e₂ he₁ he₂ hinc s := by
    simp only [he₁, he₂, ↓reduceDIte]
    exact congrArg I.evalMultiset (H.restrictState_congr_inc he₁ he₂ hinc s)

/-- Evaluation of `(I.inducedModel H).phi` on an active edge `e ∈ H.edges`. -/
@[simp] lemma inducedModel_phi_of_mem [DecidableEq E] (I : InteractionFamily S)
    (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges) (s : H.verts → S) :
    (I.inducedModel H).phi e s = I.evalMultiset (H.restrictState he s) := by
  dsimp [inducedModel]
  simp only [he, ↓reduceDIte]

/-- Evaluation of `(I.inducedModel H).phi` on an inactive edge `e ∉ H.edges`. -/
@[simp] lemma inducedModel_phi_of_notMem [DecidableEq E] (I : InteractionFamily S)
    (H : MultisetHypergraph V E) {e : E} (he : e ∉ H.edges) (s : H.verts → S) :
    (I.inducedModel H).phi e s = 0 := by
  dsimp [inducedModel]
  simp only [he, ↓reduceDIte]

/-- The hypergraphical model induced by `I` on a canonical loopless `MultiHypergraph V E`. -/
@[expose] def inducedLooplessModel [DecidableEq E] (I : InteractionFamily S)
    (H : MultiHypergraph V E) :
    HypergraphicalModel (MultisetHypergraph.ofMultiHypergraph H) S :=
  I.inducedModel (MultisetHypergraph.ofMultiHypergraph H)

private lemma list_pmap_ofFn {α β : Type*} {p : α → Prop} :
    ∀ {k : ℕ} (g : Fin k → α) (f : ∀ a, p a → β) (h : ∀ a ∈ List.ofFn g, p a),
      (List.ofFn g).pmap f h =
        List.ofFn (fun i : Fin k ↦ f (g i) (h (g i) (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  | 0, _, _, _ => by simp
  | _ + 1, g, f, h => by
    simp only [List.ofFn_succ, List.pmap_cons]
    congr 1
    exact list_pmap_ofFn (fun i ↦ g i.succ) f fun a ha ↦ h a (by simp [List.ofFn_succ, ha])

/-- Evaluation of `(I.inducedLooplessModel H).phi` on an active edge `e ∈ H.edges` via any
enumeration `b : Fin #(H.inc e) ≃ H.inc e`. -/
lemma inducedLooplessModel_phi_equiv [DecidableEq E] (I : InteractionFamily S)
    (H : MultiHypergraph V E) {e : E} (he : e ∈ H.edges)
    (s : (MultisetHypergraph.ofMultiHypergraph H).verts → S) (b : Fin #(H.inc e) ≃ H.inc e) :
    (I.inducedLooplessModel H).phi e s =
      I.phi #(H.inc e) (fun i ↦ s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩) := by
  have he' : e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges := he
  rw [inducedLooplessModel,
    inducedModel_phi_of_mem I (MultisetHypergraph.ofMultiHypergraph H) he' s,
    ← evalMultiset_ofFn]
  congr 1
  rw [MultisetHypergraph.restrictState_def]
  have hnd : (List.ofFn (fun i : Fin #(H.inc e) ↦ (b i).1) : Multiset V).Nodup := by
    rw [Multiset.coe_nodup, List.nodup_ofFn]
    intro i j hij
    exact b.injective (Subtype.ext hij)
  have hm : (H.inc e).val = (List.ofFn (fun i : Fin #(H.inc e) ↦ (b i).1) : Multiset V) := by
    refine (Multiset.Nodup.ext (H.inc e).nodup hnd).mpr fun v ↦ ?_
    simp only [Finset.mem_val, Multiset.mem_coe, List.mem_ofFn]
    constructor
    · intro hv
      exact ⟨b.symm ⟨v, hv⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (b i).2
  have hpmap : ∀ (m : Multiset V)
      (hm' : ∀ v ∈ m, v ∈ (MultisetHypergraph.ofMultiHypergraph H).verts),
      m = (List.ofFn (fun i : Fin #(H.inc e) ↦ (b i).1) : Multiset V) →
      m.pmap (fun v hv ↦ s ⟨v, hv⟩) hm' =
        (List.ofFn (fun i : Fin #(H.inc e) ↦
          s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩) : Multiset S) := by
    intro m hm' heqm
    subst heqm
    have hcoe : (List.ofFn (fun i : Fin #(H.inc e) ↦ (b i).1) : Multiset V).pmap
        (fun v hv ↦ s ⟨v, hv⟩) hm' =
        (((List.ofFn fun i : Fin #(H.inc e) ↦ (b i).1).pmap (fun v hv ↦ s ⟨v, hv⟩)
          fun v hv ↦ hm' v (Multiset.mem_coe.mpr hv)) : Multiset S) := rfl
    rw [hcoe, list_pmap_ofFn]
  exact hpmap (H.inc e).val _ hm

end EvalAndInduced

end InteractionFamily

/-! ### 2. Isomorphism of Interaction Families (Definition 2.16 & Proposition 2.17) -/

/-- Definition 2.16 (`def:modclassiso`): Two interaction families `I` and `I'` are *isomorphic* if
there exist a spin bijection `spinEquiv : S ≃ S'` and real constants `alpha k ≠ 0`, `beta k` such
that `Φ^k(s) = α_k Ψ^k(f ∘ s) + β_k` for all `k ∈ ℕ` and `s : Fin k → S`. -/
structure InteractionFamilyIso {S S' : Type*}
    (I : InteractionFamily S) (I' : InteractionFamily S') where
  /-- Bijection `f : S ≃ S'` between spin value sets. -/
  spinEquiv : S ≃ S'
  /-- Nonzero real scaling constants `α_k`. -/
  alpha : ℕ → ℝ
  /-- Real shift constants `β_k`. -/
  beta : ℕ → ℝ
  /-- Non-vanishing of `α_k` for every `k ∈ ℕ`. -/
  alpha_ne_zero : ∀ k, alpha k ≠ 0
  /-- Linear relation `Φ^k(s) = α_k Ψ^k(f ∘ s) + β_k`. -/
  linear_rel : ∀ (k : ℕ) (s : Fin k → S),
    I.phi k s = (alpha k : ℂ) * I'.phi k (spinEquiv ∘ s) + (beta k : ℂ)

namespace InteractionFamilyIso

variable {S S' V E : Type*} {I : InteractionFamily S} {I' : InteractionFamily S'}

/-- An interaction family isomorphism preserves multiset evaluation linearly. -/
lemma evalMultiset_eq (iso : InteractionFamilyIso I I') (m : Multiset S) :
    I.evalMultiset m =
      (iso.alpha m.card : ℂ) * I'.evalMultiset (m.map iso.spinEquiv) + (iso.beta m.card : ℂ) := by
  induction m using Quot.inductionOn with
  | h l =>
    change I.evalMultiset (l : Multiset S) =
      (iso.alpha l.length : ℂ) * I'.evalMultiset ((l.map iso.spinEquiv : List S') : Multiset S') +
        (iso.beta l.length : ℂ)
    rw [InteractionFamily.evalMultiset_coe, InteractionFamily.evalMultiset_coe, iso.linear_rel]
    congr 2
    have hlen : (l.map iso.spinEquiv).length = l.length := List.length_map _
    have heq : ∀ (n : ℕ) (hn : n = l.length) (g : Fin n → S'),
        (∀ i : Fin n, g i = (iso.spinEquiv ∘ fun j : Fin l.length ↦ l[j]) (Fin.cast hn i)) →
        I'.phi n g = I'.phi l.length (iso.spinEquiv ∘ fun j : Fin l.length ↦ l[j]) := by
      rintro _ rfl g hg
      congr 1
      funext i
      exact hg i
    exact (heq _ hlen _ fun i ↦ by simp).symm

/-- Proposition 2.17 (`prop:isoinstant`): Isomorphic interaction families induce isomorphic
hypergraphical models `M(H; I) ≅ M(H; I')` on every hypergraph `H`, with linear parameters
`α_e = α_{|e|}` and `β_e = β_{|e|}`. -/
def toModelIso [DecidableEq E] (iso : InteractionFamilyIso I I') (H : MultisetHypergraph V E) :
    ModelIso (I.inducedModel H) (I'.inducedModel H) where
  graphIso := HypergraphIso.refl H
  spinEquiv := iso.spinEquiv
  alpha e := iso.alpha (H.inc e).card
  beta e := iso.beta (H.inc e).card
  alpha_ne_zero e _ := iso.alpha_ne_zero (H.inc e).card
  linear_rel e s := by
    have he : e.1 ∈ H.edges := e.2
    simp only [HypergraphIso.refl_vertEquiv, HypergraphIso.refl_edgeEquiv, Equiv.refl_apply,
      Equiv.refl_symm, InteractionFamily.inducedModel_phi_of_mem _ H he]
    rw [iso.evalMultiset_eq (H.restrictState he s), H.card_restrictState he s]
    congr 2
    rw [MultisetHypergraph.restrictState_def, MultisetHypergraph.restrictState_def,
      Multiset.map_pmap]

end InteractionFamilyIso

/-! ### 3. Higher-Order Vector Potts Example (Example 2.18) -/

/-- Example 2.18 (`ex:vectorpotts`): The higher-order vector Potts interaction family for `q > 0`,
with spin value set `{z : ℂ // z ^ q = 1}` (the `q`-th roots of unity) and interaction
`Φ^k(s) = ∏_{i=1}^k s_i`. -/
def vectorPottsFamily (q : ℕ) : InteractionFamily {z : ℂ // z ^ q = 1} where
  phi k s := ∏ i : Fin k, (s i : ℂ)
  symm _ σ _ := Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Evaluation formula for `vectorPottsFamily`. -/
@[simp] lemma vectorPottsFamily_phi (q k : ℕ) (s : Fin k → {z : ℂ // z ^ q = 1}) :
    (vectorPottsFamily q).phi k s = ∏ i : Fin k, (s i : ℂ) := by rfl

/-! ### 4. Boolean Models, Binary Reduction, and Three Flagship Interaction Families -/

/-- Definition 2.19 (Boolean Hypergraphical Model): Every active interaction function takes values
in `{0, 1}`. -/
def HypergraphicalModel.IsBoolean {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) : Prop :=
  ∀ e ∈ H.edges, ∀ s : H.verts → S, M.phi e s = 0 ∨ M.phi e s = 1

/-- Characterization of `HypergraphicalModel.IsBoolean`. -/
lemma HypergraphicalModel.isBoolean_iff {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) :
    M.IsBoolean ↔ ∀ e ∈ H.edges, ∀ s : H.verts → S, M.phi e s = 0 ∨ M.phi e s = 1 := by rfl

/-- Definition 2.19 (Boolean Interaction Family): Every `Φ^k` takes values in `{0, 1}`. -/
def InteractionFamily.IsBoolean {S : Type*} (I : InteractionFamily S) : Prop :=
  ∀ (k : ℕ) (s : Fin k → S), I.phi k s = 0 ∨ I.phi k s = 1

/-- Characterization of `InteractionFamily.IsBoolean`. -/
lemma InteractionFamily.isBoolean_iff {S : Type*} (I : InteractionFamily S) :
    I.IsBoolean ↔ ∀ (k : ℕ) (s : Fin k → S), I.phi k s = 0 ∨ I.phi k s = 1 := by rfl

/-- Evaluating a boolean interaction family on any multiset yields `0` or `1`. -/
lemma InteractionFamily.IsBoolean.evalMultiset_mem {S : Type*} {I : InteractionFamily S}
    (hI : I.IsBoolean) (m : Multiset S) :
    I.evalMultiset m = 0 ∨ I.evalMultiset m = 1 := by
  induction m using Quot.inductionOn with
  | h l => exact hI l.length _

/-- Any model induced by a boolean interaction family is boolean. -/
lemma InteractionFamily.IsBoolean.inducedModel {V E S : Type*} [DecidableEq E]
    {I : InteractionFamily S} (hI : I.IsBoolean) (H : MultisetHypergraph V E) :
    (I.inducedModel H).IsBoolean := fun e he s ↦ by
  rw [I.inducedModel_phi_of_mem H he s]
  exact hI.evalMultiset_mem _

/-- Remark 2.20 (`rem:binary_reduction`): Any interaction family whose interaction functions take
values in a two-element real set `{u, v}` with `u ≠ v` is isomorphic to a boolean interaction
family via the affine reduction `φ ↦ (φ - v) / (u - v)`. -/
noncomputable def binaryReductionFamily {S : Type*} (I : InteractionFamily S) (u v : ℝ) :
    InteractionFamily S where
  phi k s := (I.phi k s - (v : ℂ)) / ((u - v : ℝ) : ℂ)
  symm k σ s := by rw [I.symm k σ s]

/-- Remark 2.20 (`rem:binary_reduction`, boolean property and isomorphism): When `I` takes values
in `{u, v}` with `u ≠ v`, `binaryReductionFamily I u v` is boolean and isomorphic to `I`. -/
theorem binaryReduction_iso {S : Type*} (I : InteractionFamily S) {u v : ℝ} (huv : u ≠ v)
    (hbin : ∀ k s, I.phi k s = (u : ℂ) ∨ I.phi k s = (v : ℂ)) :
    (binaryReductionFamily I u v).IsBoolean ∧
      Nonempty (InteractionFamilyIso I (binaryReductionFamily I u v)) := by
  have hsub : ((u - v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr huv
  refine ⟨fun k s ↦ ?_, ⟨{
    spinEquiv := Equiv.refl S
    alpha := fun _ ↦ u - v
    beta := fun _ ↦ v
    alpha_ne_zero := fun _ ↦ sub_ne_zero.mpr huv
    linear_rel := fun k s ↦ by
      change I.phi k s =
        ((u - v : ℝ) : ℂ) * ((I.phi k s - (v : ℂ)) / ((u - v : ℝ) : ℂ)) + (v : ℂ)
      rw [mul_div_cancel₀ _ hsub, sub_add_cancel] }⟩⟩
  change (I.phi k s - (v : ℂ)) / ((u - v : ℝ) : ℂ) = 0 ∨
    (I.phi k s - (v : ℂ)) / ((u - v : ℝ) : ℂ) = 1
  rcases hbin k s with hu | hv
  · right
    rw [hu, ← Complex.ofReal_sub, div_self hsub]
  · left
    rw [hv, sub_self, zero_div]

/-! #### Flagship Family 1: Parity Ising and Boolean Parity Ising -/

/-- Definition 2.21 (`def:parisclass`): The Parity Ising interaction family `I^{Par-Is}` on spin
value set `S = ℤˣ = {-1, +1}` with `Φ^k(s) = ∏_{i=1}^k s_i`. -/
def parityIsingFamily : InteractionFamily ℤˣ where
  phi k s := ∏ i : Fin k, ((s i : ℤ) : ℂ)
  symm _ σ _ := Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Evaluation formula for `parityIsingFamily`. -/
@[simp] lemma parityIsingFamily_phi (k : ℕ) (s : Fin k → ℤˣ) :
    parityIsingFamily.phi k s = ∏ i : Fin k, ((s i : ℤ) : ℂ) := by rfl

/-- Multiset evaluation formula for `parityIsingFamily`. -/
lemma parityIsingFamily_evalMultiset (m : Multiset ℤˣ) :
    parityIsingFamily.evalMultiset m = (m.map fun x : ℤˣ ↦ ((x : ℤ) : ℂ)).prod := by
  induction m using Quot.inductionOn with
  | h l =>
    change parityIsingFamily.phi l.length (fun i ↦ l[i]) =
      ((l.map fun x : ℤˣ ↦ ((x : ℤ) : ℂ)) : List ℂ).prod
    rw [parityIsingFamily_phi, ← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun n hn1 hn2 ↦ ?_
    simp

/-- Definition 2.22 (Boolean Parity Ising): The boolean Parity Ising interaction family
`I^{B-Par-Is}` on spin value set `S = ZMod 2` with `Φ^k(s) = 1` iff `∑ s_i = 0` in `ZMod 2`. -/
def boolParityIsingFamily : InteractionFamily (ZMod 2) where
  phi k s := if (∑ i : Fin k, s i) = 0 then 1 else 0
  symm k σ s := by
    have hsum : ∑ i : Fin k, (s ∘ σ) i = ∑ i : Fin k, s i :=
      Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    rw [hsum]

/-- Evaluation formula for `boolParityIsingFamily`. -/
@[simp] lemma boolParityIsingFamily_phi (k : ℕ) (s : Fin k → ZMod 2) :
    boolParityIsingFamily.phi k s = if (∑ i : Fin k, s i) = 0 then 1 else 0 := by rfl

/-- `boolParityIsingFamily` is boolean. -/
lemma boolParityIsingFamily_isBoolean : boolParityIsingFamily.IsBoolean := fun k s ↦ by
  rw [boolParityIsingFamily_phi]
  split_ifs <;> simp

/-- Multiset evaluation formula for `boolParityIsingFamily`. -/
lemma boolParityIsingFamily_evalMultiset (m : Multiset (ZMod 2)) :
    boolParityIsingFamily.evalMultiset m = if m.sum = 0 then 1 else 0 := by
  induction m using Quot.inductionOn with
  | h l =>
    change boolParityIsingFamily.phi l.length (fun i ↦ l[i]) = if l.sum = 0 then 1 else 0
    rw [boolParityIsingFamily_phi]
    have hl : List.ofFn (fun i : Fin l.length ↦ l[i]) = l :=
      List.ext_getElem (by simp) fun n hn1 hn2 ↦ by simp
    have hsum : ∑ i : Fin l.length, l[i] = l.sum := by
      rw [← List.sum_ofFn, hl]
    rw [hsum]

/-- Bijection `ℤˣ ≃ ZMod 2` sending `1 ↦ 0` and `-1 ↦ 1`, i.e., `s ↦ (1 - s) / 2`. -/
@[expose] def paritySpinEquiv : ℤˣ ≃ ZMod 2 where
  toFun s := if s = 1 then 0 else 1
  invFun z := if z = 0 then 1 else -1
  left_inv s := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  right_inv z := by
    have hv : z.val < 2 := ZMod.val_lt z
    rw [← ZMod.natCast_zmod_val z]
    rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h <;> rw [h]
    · simp only [Nat.cast_zero]
      exact (by decide : (if (if (0 : ZMod 2) = 0 then (1 : ℤˣ) else -1) = 1 then
        (0 : ZMod 2) else 1) = 0)
    · simp only [Nat.cast_one]
      exact (by decide : (if (if (1 : ZMod 2) = 0 then (1 : ℤˣ) else -1) = 1 then
        (0 : ZMod 2) else 1) = 1)

/-- Action of `paritySpinEquiv` on `s : ℤˣ`. -/
lemma paritySpinEquiv_apply (s : ℤˣ) : paritySpinEquiv s = if s = 1 then 0 else 1 := by rfl

/-- Action of `paritySpinEquiv.symm` on `z : ZMod 2`. -/
lemma paritySpinEquiv_symm_apply (z : ZMod 2) :
    paritySpinEquiv.symm z = if z = 0 then 1 else -1 := by rfl

/-- `paritySpinEquiv 1 = 0`. -/
@[simp] lemma paritySpinEquiv_one : paritySpinEquiv 1 = 0 := by rfl

/-- `paritySpinEquiv (-1) = 1`. -/
@[simp] lemma paritySpinEquiv_neg_one : paritySpinEquiv (-1) = 1 := by
  decide

/-- `paritySpinEquiv.symm 0 = 1`. -/
@[simp] lemma paritySpinEquiv_symm_zero : paritySpinEquiv.symm 0 = 1 := by rfl

/-- `paritySpinEquiv.symm 1 = -1`. -/
@[simp] lemma paritySpinEquiv_symm_one : paritySpinEquiv.symm 1 = -1 := by
  decide

private lemma unitsInt_eq_neg_one_pow (s : ℤˣ) :
    ((s : ℤ) : ℂ) = (-1 : ℂ) ^ (paritySpinEquiv s).val := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · have hv : (1 : ZMod 2).val = 1 := by decide
    simp [hv]

private lemma neg_one_pow_sum_zmod2 {k : ℕ} (f : Fin k → ZMod 2) :
    (∏ i : Fin k, (-1 : ℂ) ^ (f i).val) =
      2 * (if (∑ i : Fin k, f i) = 0 then (1 : ℂ) else 0) - 1 := by
  have hprod : ∏ i : Fin k, (-1 : ℂ) ^ (f i).val = (-1 : ℂ) ^ (∑ i : Fin k, (f i).val) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hmod : ((∑ i : Fin k, (f i).val : ℕ) : ZMod 2) = ∑ i : Fin k, f i := by
    simp
  by_cases h0 : (∑ i : Fin k, f i) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
    rw [h0] at hmod
    have heven : Even (∑ i : Fin k, (f i).val) := by
      have hdvd : 2 ∣ ∑ i : Fin k, (f i).val := (ZMod.natCast_eq_zero_iff _ 2).mp hmod
      exact even_iff_two_dvd.mpr hdvd
    rw [heven.neg_one_pow]
    norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
    have hodd : Odd (∑ i : Fin k, (f i).val) := by
      rw [Nat.odd_iff]
      have hne : ¬ 2 ∣ ∑ i : Fin k, (f i).val := by
        intro hdvd
        exact h0 (hmod.symm.trans ((ZMod.natCast_eq_zero_iff _ 2).mpr hdvd))
      omega
    rw [hodd.neg_one_pow]
    norm_num

/-- Proposition 2.23 (`prop:parisboiso`): The Parity Ising interaction family `I^{Par-Is}` is
isomorphic to the boolean Parity Ising interaction family `I^{B-Par-Is}` with `α_k = 2` and
`β_k = -1`. -/
def parityIsing_iso_boolParityIsing :
    InteractionFamilyIso parityIsingFamily boolParityIsingFamily where
  spinEquiv := paritySpinEquiv
  alpha _ := 2
  beta _ := -1
  alpha_ne_zero _ := by norm_num
  linear_rel k s := by
    simp only [parityIsingFamily_phi, boolParityIsingFamily_phi, Function.comp_apply,
      Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
    have h1 : ∏ i : Fin k, ((s i : ℤ) : ℂ) =
        ∏ i : Fin k, (-1 : ℂ) ^ (paritySpinEquiv (s i)).val :=
      Finset.prod_congr rfl fun i _ ↦ unitsInt_eq_neg_one_pow (s i)
    rw [h1, neg_one_pow_sum_zmod2]
    ring

/-! #### Flagship Family 2: `q`-State Delta Potts -/

/-- Definition 2.24 (`def:delpottsfam`): The `q`-state Delta Potts interaction family
`I^{q-Potts}` on spin value set `S = ZMod q` (for `q > 0`) with `Φ^k(s) = 1` iff all entries of
`s` are equal. -/
def deltaPottsFamily (q : ℕ) : InteractionFamily (ZMod q) where
  phi k s := if ∀ i j : Fin k, s i = s j then 1 else 0
  symm k σ s := by
    have hiff : (∀ i j : Fin k, (s ∘ σ) i = (s ∘ σ) j) ↔ ∀ i j : Fin k, s i = s j := by
      constructor
      · intro h i j
        simpa using h (σ.symm i) (σ.symm j)
      · intro h i j
        exact h (σ i) (σ j)
    by_cases hp : ∀ i j : Fin k, s i = s j
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr hp)).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mp hc)).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]

/-- Evaluation formula for `deltaPottsFamily`. -/
@[simp] lemma deltaPottsFamily_phi (q k : ℕ) (s : Fin k → ZMod q) :
    (deltaPottsFamily q).phi k s = if ∀ i j : Fin k, s i = s j then 1 else 0 := by rfl

/-- `deltaPottsFamily q` is boolean. -/
lemma deltaPottsFamily_isBoolean (q : ℕ) : (deltaPottsFamily q).IsBoolean := fun k s ↦ by
  rw [deltaPottsFamily_phi]
  split_ifs <;> simp

/-- Multiset evaluation formula for `deltaPottsFamily`. -/
lemma deltaPottsFamily_evalMultiset (q : ℕ) (m : Multiset (ZMod q)) :
    (deltaPottsFamily q).evalMultiset m =
      if ∀ x ∈ m, ∀ y ∈ m, x = y then 1 else 0 := by
  induction m using Quot.inductionOn with
  | h l =>
    change (deltaPottsFamily q).evalMultiset (l : Multiset (ZMod q)) =
      if ∀ x ∈ (l : Multiset (ZMod q)), ∀ y ∈ (l : Multiset (ZMod q)), x = y then 1 else 0
    rw [InteractionFamily.evalMultiset_coe, deltaPottsFamily_phi]
    have hiff : (∀ i j : Fin l.length, l[i] = l[j]) ↔
        ∀ x ∈ (l : Multiset (ZMod q)), ∀ y ∈ (l : Multiset (ZMod q)), x = y := by
      simp only [Multiset.mem_coe]
      constructor
      · intro h x hx y hy
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
        exact h i j
      · intro h i j
        exact h l[i] (List.getElem_mem _) l[j] (List.getElem_mem _)
    by_cases hp : ∀ x ∈ (l : Multiset (ZMod q)), ∀ y ∈ (l : Multiset (ZMod q)), x = y
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr hp)).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mp hc)).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]

private lemma parityIsingFamily_phi_eq_units_prod (k : ℕ) (t : Fin k → ℤˣ) :
    parityIsingFamily.phi k t = (((∏ i : Fin k, t i : ℤˣ) : ℤ) : ℂ) := by
  rw [parityIsingFamily_phi]
  have h1 : (((∏ i : Fin k, t i : ℤˣ) : ℤ) : ℂ) =
      (((∏ i : Fin k, (t i : ℤ)) : ℤ) : ℂ) := by
    congr 1
    exact Units.coe_prod t Finset.univ
  rw [h1, Int.cast_prod]

/-- Proposition 2.25 (`prop:potts_parity_noniso`): The `q = 2` Delta Potts interaction family
`I^{2-Potts}` and the Parity Ising interaction family `I^{Par-Is}` are not isomorphic. -/
theorem deltaPottsTwo_not_iso_parityIsing :
    IsEmpty (InteractionFamilyIso (deltaPottsFamily 2) parityIsingFamily) := by
  classical
  refine ⟨fun iso ↦ ?_⟩
  let S₁ : Finset (Fin 3 → ZMod 2) :=
    Finset.univ.filter fun s ↦ (deltaPottsFamily 2).phi 3 s = 1
  let T₁ : Finset (Fin 3 → ℤˣ) :=
    Finset.univ.filter fun t ↦
      (iso.alpha 3 : ℂ) * parityIsingFamily.phi 3 t + (iso.beta 3 : ℂ) = 1
  have hcard : #S₁ = #T₁ := by
    refine Finset.card_bij (fun s _ ↦ iso.spinEquiv ∘ s) ?_ ?_ ?_
    · intro s hs
      simp only [S₁, T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [← iso.linear_rel 3 s]
      exact hs
    · intro s₁ _ s₂ _ h
      funext i
      exact iso.spinEquiv.injective (congrFun h i)
    · intro t ht
      refine ⟨iso.spinEquiv.symm ∘ t, ?_, ?_⟩
      · simp only [S₁, T₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [iso.linear_rel 3 (iso.spinEquiv.symm ∘ t)]
        have hcomp : iso.spinEquiv ∘ (iso.spinEquiv.symm ∘ t) = t := by
          funext i; simp
        rw [hcomp]
        exact ht
      · funext i; simp
  have hS₁ : S₁ = Finset.univ.filter (fun s : Fin 3 → ZMod 2 ↦ ∀ i j : Fin 3, s i = s j) := by
    ext s
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, deltaPottsFamily_phi]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by norm_num) h
  have hlhs : #S₁ = 2 := by
    rw [hS₁]
    decide
  rw [hlhs] at hcard
  have hval : ∀ t : Fin 3 → ℤˣ,
      parityIsingFamily.phi 3 t = 1 ∨ parityIsingFamily.phi 3 t = -1 := fun t ↦ by
    rw [parityIsingFamily_phi_eq_units_prod]
    rcases Int.units_eq_one_or (∏ i : Fin 3, t i) with h1 | hm1
    · left; rw [h1]; norm_num
    · right; rw [hm1]; norm_num
  have hα : (iso.alpha 3 : ℂ) ≠ 0 := by exact_mod_cast iso.alpha_ne_zero 3
  have hne : (iso.alpha 3 : ℂ) * 1 + (iso.beta 3 : ℂ) ≠
      (iso.alpha 3 : ℂ) * (-1) + (iso.beta 3 : ℂ) := by
    intro heq
    have : 2 * (iso.alpha 3 : ℂ) = 0 := by linear_combination heq
    exact hα (by simpa using this)
  let Tpos : Finset (Fin 3 → ℤˣ) := Finset.univ.filter fun t ↦ ∏ i : Fin 3, t i = 1
  let Tneg : Finset (Fin 3 → ℤˣ) := Finset.univ.filter fun t ↦ ∏ i : Fin 3, t i = -1
  have hpos : #Tpos = 4 := by decide
  have hneg : #Tneg = 4 := by decide
  have hphi_one : ∀ t : Fin 3 → ℤˣ, parityIsingFamily.phi 3 t = 1 ↔ ∏ i : Fin 3, t i = 1 := by
    intro t
    rw [parityIsingFamily_phi_eq_units_prod]
    rcases Int.units_eq_one_or (∏ i : Fin 3, t i) with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; exact iff_of_false (by norm_num) (by decide)
  have hphi_neg : ∀ t : Fin 3 → ℤˣ, parityIsingFamily.phi 3 t = -1 ↔ ∏ i : Fin 3, t i = -1 := by
    intro t
    rw [parityIsingFamily_phi_eq_units_prod]
    rcases Int.units_eq_one_or (∏ i : Fin 3, t i) with h1 | hm1
    · rw [h1]; exact iff_of_false (by norm_num) (by decide)
    · rw [hm1]; norm_num
  by_cases hc1 : (iso.alpha 3 : ℂ) * 1 + (iso.beta 3 : ℂ) = 1
  · have hT : T₁ = Tpos := by
      ext t
      simp only [T₁, Tpos, Finset.mem_filter, Finset.mem_univ, true_and, ← hphi_one t]
      rcases hval t with ht | ht <;> rw [ht]
      · exact iff_of_true hc1 rfl
      · have h2 : (iso.alpha 3 : ℂ) * (-1) + (iso.beta 3 : ℂ) ≠ 1 :=
          fun h ↦ hne (hc1.trans h.symm)
        exact iff_of_false h2 (by norm_num)
    rw [hT, hpos] at hcard
    omega
  · by_cases hcm1 : (iso.alpha 3 : ℂ) * (-1) + (iso.beta 3 : ℂ) = 1
    · have hT : T₁ = Tneg := by
        ext t
        simp only [T₁, Tneg, Finset.mem_filter, Finset.mem_univ, true_and, ← hphi_neg t]
        rcases hval t with ht | ht <;> rw [ht]
        · exact iff_of_false hc1 (by norm_num)
        · exact iff_of_true hcm1 rfl
      rw [hT, hneg] at hcard
      omega
    · have hT : T₁ = ∅ := by
        ext t
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rcases hval t with ht | ht <;> rw [ht]
        · exact hc1
        · exact hcm1
      rw [hT, Finset.card_empty] at hcard
      omega

/-! #### Flagship Family 3: And Ising -/

/-- Definition 2.26 (And Ising): The And Ising interaction family `I^{And-Is}` on spin value set
`S = ZMod 2 = {0, 1}` with `Φ^k(s) = ∏_{i=1}^k s_i` (equivalently `1` iff all spins equal `1`). -/
def andIsingFamily : InteractionFamily (ZMod 2) where
  phi k s := if ∀ i : Fin k, s i = 1 then 1 else 0
  symm k σ s := by
    have hiff : (∀ i : Fin k, (s ∘ σ) i = 1) ↔ ∀ i : Fin k, s i = 1 :=
      ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
    by_cases hp : ∀ i : Fin k, s i = 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr hp)).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mp hc)).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]

/-- Evaluation formula for `andIsingFamily`. -/
@[simp] lemma andIsingFamily_phi (k : ℕ) (s : Fin k → ZMod 2) :
    andIsingFamily.phi k s = if ∀ i : Fin k, s i = 1 then 1 else 0 := by rfl

/-- Product characterization of `andIsingFamily`: `Φ^k_{And-Is}(s) = ∏_{i=1}^k s_i`. -/
lemma andIsingFamily_phi_eq_prod (k : ℕ) (s : Fin k → ZMod 2) :
    andIsingFamily.phi k s = ∏ i : Fin k, ((s i).val : ℂ) := by
  rw [andIsingFamily_phi]
  have hv1 : ((1 : ZMod 2).val : ℂ) = 1 := by norm_num [ZMod.val_one]
  have hv0 : ((0 : ZMod 2).val : ℂ) = 0 := by norm_num [ZMod.val_zero]
  by_cases h : ∀ i : Fin k, s i = 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [h i, hv1]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi0 : s i = 0 := by
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact (h01 (s i)).resolve_right hi
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi0, hv0])

/-- `andIsingFamily` is boolean. -/
lemma andIsingFamily_isBoolean : andIsingFamily.IsBoolean := fun k s ↦ by
  rw [andIsingFamily_phi]
  split_ifs <;> simp

/-- Multiset evaluation formula for `andIsingFamily`. -/
lemma andIsingFamily_evalMultiset (m : Multiset (ZMod 2)) :
    andIsingFamily.evalMultiset m = if ∀ x ∈ m, x = 1 then 1 else 0 := by
  induction m using Quot.inductionOn with
  | h l =>
    change andIsingFamily.evalMultiset (l : Multiset (ZMod 2)) =
      if ∀ x ∈ (l : Multiset (ZMod 2)), x = 1 then 1 else 0
    rw [InteractionFamily.evalMultiset_coe, andIsingFamily_phi]
    have hiff : (∀ i : Fin l.length, l[i] = 1) ↔ ∀ x ∈ (l : Multiset (ZMod 2)), x = 1 := by
      simp only [Multiset.mem_coe]
      constructor
      · intro h x hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        exact h i
      · intro h i
        exact h l[i] (List.getElem_mem _)
    by_cases hp : ∀ x ∈ (l : Multiset (ZMod 2)), x = 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr hp)).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mp hc)).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]

end Papers.arxiv_2608_14628
