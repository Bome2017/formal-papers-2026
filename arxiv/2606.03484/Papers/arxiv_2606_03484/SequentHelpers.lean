module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic

/-!
# Tree-Sequent Structural Helpers for $\mathsf{CSGL}$

This module provides `Finset` insertion/erasure helpers, cumulative tree-sequent helper theorems
(`TreeSequent.root_extendLeaf`, `TreeSequent.isLeaf_insertAnt_iff`,
`TreeSequent.isLeaf_insertCon_iff`, `TreeSequent.isLeaf_mapLabels_iff`,
`TreeSequent.isLine_mapLabels_iff`), premise constructors (`TreeSequent.mkImpLPremiseLeft`,
`TreeSequent.mkImpLPremiseRight`, `TreeSequent.mkImpRPremise`), and label-relabeling equivariance
lemmas for `Papers.arxiv_2606_03484.Defs` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.mem_insertForm_self`,
  `Papers.arxiv_2606_03484.subset_insertForm`,
  `Papers.arxiv_2606_03484.insertForm_eraseForm_of_mem`: antecedent/consequent `insertForm` and
  `eraseForm` algebraic lemmas.
- `Papers.arxiv_2606_03484.TreeSequent.root_extendLeaf`,
  `Papers.arxiv_2606_03484.TreeSequent.isLeaf_mapLabels_iff`,
  `Papers.arxiv_2606_03484.TreeSequent.isLine_mapLabels_iff`: root, leaf, and line invariants
  under tree-sequent operations and relabelings.
- `Papers.arxiv_2606_03484.TreeSequent.mkImpLPremiseLeft`,
  `Papers.arxiv_2606_03484.TreeSequent.mkImpLPremiseRight`,
  `Papers.arxiv_2606_03484.TreeSequent.mkImpRPremise`: cumulative rule premise constructors.
- `Papers.arxiv_2606_03484.map_insertForm_equiv`,
  `Papers.arxiv_2606_03484.map_insertEdge_equiv`: equivariance of `insertForm` and
  `insertEdge` under label bijections.

## Source correspondence

- `sec-tree-sequents.tex`: supporting
  lemmas for cumulative tree-sequent inference rules and label renaming.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03484

section TreeSequentHelpers

universe u v v' w

variable {Atm : Type u} {Lab : Type v} {Lab' : Type v'}

theorem mem_insertForm_self (x : Lab) (φ : Formula Atm) (Γ : Finset (Lab × Formula Atm)) :
    (x, φ) ∈ insertForm x φ Γ := mem_insertForm_iff.mpr (Or.inl rfl)

theorem subset_insertForm (x : Lab) (φ : Formula Atm) (Γ : Finset (Lab × Formula Atm)) :
    Γ ⊆ insertForm x φ Γ := fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h)

theorem insertForm_eq_self_of_mem {x : Lab} {φ : Formula Atm} {Γ : Finset (Lab × Formula Atm)}
    (h : (x, φ) ∈ Γ) : insertForm x φ Γ = Γ := by
  ext p; simp only [mem_insertForm_iff, or_iff_right_iff_imp]; rintro rfl; exact h

theorem insertForm_idem (x : Lab) (φ : Formula Atm) (Γ : Finset (Lab × Formula Atm)) :
    insertForm x φ (insertForm x φ Γ) = insertForm x φ Γ :=
  insertForm_eq_self_of_mem (mem_insertForm_self x φ Γ)

theorem insertForm_comm (x : Lab) (φ : Formula Atm) (y : Lab) (ψ : Formula Atm)
    (Γ : Finset (Lab × Formula Atm)) :
    insertForm x φ (insertForm y ψ Γ) = insertForm y ψ (insertForm x φ Γ) := by
  ext p; simp only [mem_insertForm_iff]; tauto

theorem mem_insertEdge_self (x y : Lab) (T : Finset (Lab × Lab)) : (x, y) ∈ insertEdge x y T :=
  mem_insertEdge_iff.mpr (Or.inl rfl)

/-- Removes $(x, \varphi)$ from a labeled formula context. -/
noncomputable def eraseForm (x : Lab) (φ : Formula Atm)
    (Γ : Finset (Lab × Formula Atm)) : Finset (Lab × Formula Atm) := by
  classical exact Γ.erase (x, φ)

@[simp] theorem mem_eraseForm_iff {x : Lab} {φ : Formula Atm}
    {Γ : Finset (Lab × Formula Atm)} {p : Lab × Formula Atm} :
    p ∈ eraseForm x φ Γ ↔ p ≠ (x, φ) ∧ p ∈ Γ := by
  classical change p ∈ Γ.erase (x, φ) ↔ _; exact Finset.mem_erase

theorem insertForm_eraseForm_of_mem {x : Lab} {φ : Formula Atm}
    {Γ : Finset (Lab × Formula Atm)} (h : (x, φ) ∈ Γ) :
    insertForm x φ (eraseForm x φ Γ) = Γ := by
  classical
  ext p; rw [mem_insertForm_iff, mem_eraseForm_iff]
  exact ⟨fun hp ↦ hp.elim (· ▸ h) And.right, fun hp ↦
    if heq : p = (x, φ) then Or.inl heq else Or.inr ⟨heq, hp⟩⟩

theorem eq_eraseForm_of_notMem {x : Lab} {φ : Formula Atm}
    {Γ : Finset (Lab × Formula Atm)} (h : (x, φ) ∉ Γ) : Γ = eraseForm x φ Γ := by
  ext p; rw [mem_eraseForm_iff]; exact ⟨fun hp ↦ ⟨fun heq ↦ h (heq ▸ hp), hp⟩, And.right⟩

namespace TreeSequent

theorem fst_mem_labels_of_mem_rel {S : TreeSequent Atm Lab} {x y : Lab} (h : (x, y) ∈ S.rel) :
    x ∈ S.labels := mem_labels_iff.mpr (Or.inl (fst_mem_relLabels h))

theorem snd_mem_labels_of_mem_rel {S : TreeSequent Atm Lab} {x y : Lab} (h : (x, y) ∈ S.rel) :
    y ∈ S.labels := mem_labels_iff.mpr (Or.inl (snd_mem_relLabels h))

theorem mem_labels_of_mem_ant {S : TreeSequent Atm Lab} {x : Lab} {φ : Formula Atm}
    (h : (x, φ) ∈ S.ant) : x ∈ S.labels :=
  mem_labels_iff.mpr (Or.inr (mem_seqFormLabels_iff.mpr (Or.inl (mem_formLabels_iff.mpr ⟨φ, h⟩))))

theorem mem_labels_of_mem_con {S : TreeSequent Atm Lab} {x : Lab} {φ : Formula Atm}
    (h : (x, φ) ∈ S.con) : x ∈ S.labels :=
  mem_labels_iff.mpr (Or.inr (mem_seqFormLabels_iff.mpr (Or.inr (mem_formLabels_iff.mpr ⟨φ, h⟩))))

@[simp] theorem rel_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).rel = ∅ := rfl
@[simp] theorem ant_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).ant = ∅ := rfl
@[simp] theorem con_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).con = {(x, φ)} := rfl

@[simp] theorem rel_insertAnt (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertAnt x hx φ).rel = S.rel := rfl
@[simp] theorem ant_insertAnt (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertAnt x hx φ).ant = insertForm x φ S.ant := rfl
@[simp] theorem con_insertAnt (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertAnt x hx φ).con = S.con := rfl

@[simp] theorem rel_insertCon (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertCon x hx φ).rel = S.rel := rfl
@[simp] theorem ant_insertCon (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertCon x hx φ).ant = S.ant := rfl
@[simp] theorem con_insertCon (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) : (S.insertCon x hx φ).con = insertForm x φ S.con := rfl

@[simp] theorem rel_extendLeaf (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) : (S.extendLeaf x y hx hy).rel = insertEdge x y S.rel := rfl
@[simp] theorem ant_extendLeaf (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) : (S.extendLeaf x y hx hy).ant = S.ant := rfl
@[simp] theorem con_extendLeaf (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) : (S.extendLeaf x y hx hy).con = S.con := rfl

theorem isLeaf_insertAnt_iff (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) {z : Lab} : (S.insertAnt x hx φ).IsLeaf z ↔ S.IsLeaf z := by
  rw [isLeaf_iff, isLeaf_iff, labels_insertAnt, rel_insertAnt]

theorem isLeaf_insertCon_iff (S : TreeSequent Atm Lab) (x : Lab) (hx : x ∈ S.labels)
    (φ : Formula Atm) {z : Lab} : (S.insertCon x hx φ).IsLeaf z ↔ S.IsLeaf z := by
  rw [isLeaf_iff, isLeaf_iff, labels_insertCon, rel_insertCon]

@[simp] theorem root_extendLeaf (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) : (S.extendLeaf x y hx hy).root = S.root := by
  symm; rw [← eq_root_iff_forall_existsUnique_walk]
  refine ⟨(S.mem_labels_extendLeaf_iff x y hx hy).mpr (Or.inr S.root_mem_labels), fun z hz ↦ ?_⟩
  have hsub : S.rel ⊆ (S.extendLeaf x y hx hy).rel := subset_insertEdge x y S.rel
  have hry : S.root ≠ y := fun h ↦ hy (h ▸ S.root_mem_labels)
  have no_out_y : ∀ w, (y, w) ∉ (S.extendLeaf x y hx hy).rel :=
    (S.isLeaf_extendLeaf_self x y hx hy).2
  have walk_split : ∀ {u v : Lab} {p : List Lab},
      IsRelWalk (S.extendLeaf x y hx hy).rel u v p →
      IsRelWalk S.rel u v p ∨ (v = y ∧ ∃ q, p = q ++ [y] ∧ IsRelWalk S.rel u x q) := by
    intro u v p hp; induction hp with
    | nil u => exact Or.inl (.nil u)
    | @cons a b _ _ hab hs ih =>
        rcases mem_insertEdge_iff.mp hab with hpair | habS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          cases hs with
          | nil => exact Or.inr ⟨rfl, [a], rfl, .nil a⟩
          | cons hbw _ => exact False.elim (no_out_y _ hbw)
        · exact ih.elim (Or.inl ∘ .cons habS) fun h ↦ by
            obtain ⟨rfl, q, hp_eq, hqS⟩ := h
            exact Or.inr ⟨rfl, a :: q, by simp [hp_eq], .cons habS hqS⟩
  rcases (S.mem_labels_extendLeaf_iff x y hx hy).mp hz with rfl | hzS
  · obtain ⟨px, hpx, hpx_uniq⟩ := S.existsUnique_walk_from_root hx
    refine ⟨px ++ [z], (hpx.mono hsub).snoc (mem_insertEdge_self x z S.rel), fun p' hp' ↦ ?_⟩
    rcases walk_split hp' with hp'S | ⟨_, q, rfl, hqS⟩
    · obtain ⟨_, _, _, huv, _⟩ := hp'S.unsnoc_of_ne hry.symm
      exact False.elim (hy (S.snd_mem_labels_of_mem_rel huv))
    · rw [hpx_uniq q hqS]
  · obtain ⟨pz, hpz, hpz_uniq⟩ := S.existsUnique_walk_from_root hzS
    exact ⟨pz, hpz.mono hsub, fun p' hp' ↦
      (walk_split hp').elim (hpz_uniq p') fun ⟨rfl, _⟩ ↦ False.elim (hy hzS)⟩

/-- Constructs the premise $\mathcal{T}, \Gamma, x : \varphi \vdash x : \psi, \Delta$ of an
$\to\mathsf{R}$ step from conclusion $\mathcal{T}, \Gamma \vdash x : \varphi \to \psi, \Delta$. -/
noncomputable def mkImpRPremise (S : TreeSequent Atm Lab) (Δ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hcon : S.con = insertForm x (φ.imp ψ) Δ) :
    TreeSequent Atm Lab :=
  have hseq : seqFormLabels (insertForm x φ S.ant) (insertForm x ψ Δ) =
      seqFormLabels S.ant S.con := by
    rw [hcon]; ext z
    simp only [mem_seqFormLabels_insertForm_left, mem_seqFormLabels_insertForm_right]; tauto
  { rel := S.rel, ant := insertForm x φ S.ant, con := insertForm x ψ Δ
    isRelTree_rel := S.isRelTree_rel
    formLabels_subset := fun hne ↦ hseq ▸ S.formLabels_subset hne
    card_formLabels_eq_one := fun hemp ↦ hseq ▸ S.card_formLabels_eq_one hemp }

/-- Constructs the left premise $\mathcal{T}, \Gamma, x : \psi \vdash \Delta$ of an $\to\mathsf{L}$
step from conclusion $\mathcal{T}, \Gamma, x : \varphi \to \psi \vdash \Delta$. -/
noncomputable def mkImpLPremiseLeft (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hant : S.ant = insertForm x (φ.imp ψ) Γ) :
    TreeSequent Atm Lab :=
  have hseq : seqFormLabels (insertForm x ψ Γ) S.con = seqFormLabels S.ant S.con := by
    rw [hant]; ext z; simp only [mem_seqFormLabels_insertForm_left]
  { rel := S.rel, ant := insertForm x ψ Γ, con := S.con
    isRelTree_rel := S.isRelTree_rel
    formLabels_subset := fun hne ↦ hseq ▸ S.formLabels_subset hne
    card_formLabels_eq_one := fun hemp ↦ hseq ▸ S.card_formLabels_eq_one hemp }

/-- Constructs the right premise $\mathcal{T}, \Gamma \vdash x : \varphi, \Delta$ of an
$\to\mathsf{L}$ step from conclusion $\mathcal{T}, \Gamma, x : \varphi \to \psi \vdash \Delta$. -/
noncomputable def mkImpLPremiseRight (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hant : S.ant = insertForm x (φ.imp ψ) Γ) :
    TreeSequent Atm Lab :=
  have hseq : seqFormLabels Γ (insertForm x φ S.con) = seqFormLabels S.ant S.con := by
    rw [hant]; ext z
    simp only [mem_seqFormLabels_insertForm_left, mem_seqFormLabels_insertForm_right]
  { rel := S.rel, ant := Γ, con := insertForm x φ S.con
    isRelTree_rel := S.isRelTree_rel
    formLabels_subset := fun hne ↦ hseq ▸ S.formLabels_subset hne
    card_formLabels_eq_one := fun hemp ↦ hseq ▸ S.card_formLabels_eq_one hemp }

@[simp] theorem rel_mkImpRPremise (S : TreeSequent Atm Lab) (Δ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.con = insertForm x (φ.imp ψ) Δ) :
    (S.mkImpRPremise Δ x φ ψ h).rel = S.rel := rfl
@[simp] theorem ant_mkImpRPremise (S : TreeSequent Atm Lab) (Δ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.con = insertForm x (φ.imp ψ) Δ) :
    (S.mkImpRPremise Δ x φ ψ h).ant = insertForm x φ S.ant := rfl
@[simp] theorem con_mkImpRPremise (S : TreeSequent Atm Lab) (Δ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.con = insertForm x (φ.imp ψ) Δ) :
    (S.mkImpRPremise Δ x φ ψ h).con = insertForm x ψ Δ := rfl
@[simp] theorem labels_mkImpRPremise (S : TreeSequent Atm Lab) (Δ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hcon : S.con = insertForm x (φ.imp ψ) Δ) :
    (S.mkImpRPremise Δ x φ ψ hcon).labels = S.labels := by
  ext z; simp only [mem_labels_iff, rel_mkImpRPremise, ant_mkImpRPremise, con_mkImpRPremise,
    mem_seqFormLabels_insertForm_left, mem_seqFormLabels_insertForm_right, hcon]; tauto

@[simp] theorem rel_mkImpLPremiseLeft (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseLeft Γ x φ ψ h).rel = S.rel := rfl
@[simp] theorem ant_mkImpLPremiseLeft (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseLeft Γ x φ ψ h).ant = insertForm x ψ Γ := rfl
@[simp] theorem con_mkImpLPremiseLeft (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseLeft Γ x φ ψ h).con = S.con := rfl
@[simp] theorem labels_mkImpLPremiseLeft (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hant : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseLeft Γ x φ ψ hant).labels = S.labels := by
  ext z; simp only [mem_labels_iff, rel_mkImpLPremiseLeft, ant_mkImpLPremiseLeft,
    con_mkImpLPremiseLeft, mem_seqFormLabels_insertForm_left, hant]

@[simp] theorem rel_mkImpLPremiseRight (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseRight Γ x φ ψ h).rel = S.rel := rfl
@[simp] theorem ant_mkImpLPremiseRight (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseRight Γ x φ ψ h).ant = Γ := rfl
@[simp] theorem con_mkImpLPremiseRight (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (h : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseRight Γ x φ ψ h).con = insertForm x φ S.con := rfl
@[simp] theorem labels_mkImpLPremiseRight (S : TreeSequent Atm Lab) (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hant : S.ant = insertForm x (φ.imp ψ) Γ) :
    (S.mkImpLPremiseRight Γ x φ ψ hant).labels = S.labels := by
  ext z; simp only [mem_labels_iff, rel_mkImpLPremiseRight, ant_mkImpLPremiseRight,
    con_mkImpLPremiseRight, mem_seqFormLabels_insertForm_left, mem_seqFormLabels_insertForm_right,
    hant]

theorem rel_mapLabels (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    (S.mapLabels σ).rel = S.rel.map (Equiv.prodCongr σ σ).toEmbedding := rfl
theorem ant_mapLabels (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    (S.mapLabels σ).ant =
      S.ant.map (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding := rfl
theorem con_mapLabels (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    (S.mapLabels σ).con =
      S.con.map (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding := rfl

@[simp] theorem mem_rel_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') {a b : Lab'} :
    (a, b) ∈ (S.mapLabels σ).rel ↔ (σ.symm a, σ.symm b) ∈ S.rel := by
  rw [rel_mapLabels]; simp [Finset.mem_map_equiv]

@[simp] theorem mem_ant_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') {a : Lab'}
    {φ : Formula Atm} : (a, φ) ∈ (S.mapLabels σ).ant ↔ (σ.symm a, φ) ∈ S.ant := by
  rw [ant_mapLabels]; simp [Finset.mem_map_equiv]

@[simp] theorem mem_con_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') {a : Lab'}
    {φ : Formula Atm} : (a, φ) ∈ (S.mapLabels σ).con ↔ (σ.symm a, φ) ∈ S.con := by
  rw [con_mapLabels]; simp [Finset.mem_map_equiv]

@[simp high] theorem mem_labels_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab')
    {a : Lab'} :
    a ∈ (S.mapLabels σ).labels ↔ σ.symm a ∈ S.labels := by
  simp only [mem_labels_iff, mem_relLabels_iff, mem_seqFormLabels_iff, mem_formLabels_iff,
    mem_rel_mapLabels_iff, mem_ant_mapLabels_iff, mem_con_mapLabels_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨b, hb⟩ | ⟨φ, hφ⟩ | ⟨φ, hφ⟩)
    · exact Or.inl ⟨σ.symm b, hb⟩
    · exact Or.inr (Or.inl ⟨φ, hφ⟩)
    · exact Or.inr (Or.inr ⟨φ, hφ⟩)
  · rintro (⟨w, hw⟩ | ⟨φ, hφ⟩ | ⟨φ, hφ⟩)
    · exact Or.inl ⟨σ w, by simpa using hw⟩
    · exact Or.inr (Or.inl ⟨φ, hφ⟩)
    · exact Or.inr (Or.inr ⟨φ, hφ⟩)

@[simp high] theorem isLeaf_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') {x : Lab} :
    (S.mapLabels σ).IsLeaf (σ x) ↔ S.IsLeaf x := by
  simp only [TreeSequent.isLeaf_iff, mem_labels_mapLabels_iff, mem_rel_mapLabels_iff,
    σ.symm_apply_apply]
  exact ⟨fun ⟨hx, hout⟩ ↦ ⟨hx, fun y hxy ↦ hout (σ y) (by simpa using hxy)⟩,
    fun ⟨hx, hout⟩ ↦ ⟨hx, fun y' hxy' ↦ hout (σ.symm y') hxy'⟩⟩

@[simp] theorem isLine_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    (S.mapLabels σ).IsLine ↔ S.IsLine := by
  simp only [isLine_iff_outDegree_le_one, mem_labels_mapLabels_iff, mem_rel_mapLabels_iff]
  exact ⟨fun h x hx y₁ y₂ h₁ h₂ ↦ σ.injective (h (σ x) (by simpa using hx) (σ y₁) (σ y₂)
      (by simpa using h₁) (by simpa using h₂)),
    fun h x' hx' y₁' y₂' h₁' h₂' ↦ σ.symm.injective (h (σ.symm x') hx' (σ.symm y₁') (σ.symm y₂')
      h₁' h₂')⟩

/-- Semantic satisfaction of tree sequents is preserved under weakening. -/
theorem SatisfiedBy.mono {S S' : TreeSequent Atm Lab} {M : GLModel.{u, w} Atm}
    {μ : Assignment Lab M} (hrel : S.rel ⊆ S'.rel) (hant : S.ant ⊆ S'.ant)
    (hcon : S.con ⊆ S'.con) (hS : S.SatisfiedBy M μ) : S'.SatisfiedBy M μ := fun ⟨hR', hA'⟩ ↦ by
  obtain ⟨y, ψ, hy, hsat⟩ :=
    hS ⟨fun a b hab ↦ hR' a b (hrel hab), fun a φ ha ↦ hA' a φ (hant ha)⟩
  exact ⟨y, ψ, hcon hy, hsat⟩

theorem IsValidUniv.mono {S S' : TreeSequent Atm Lab} (hrel : S.rel ⊆ S'.rel)
    (hant : S.ant ⊆ S'.ant) (hcon : S.con ⊆ S'.con) (hS : IsValidUniv.{u, v, w} S) :
    IsValidUniv.{u, v, w} S' := fun M μ ↦ (hS M μ).mono hrel hant hcon

theorem IsValid.mono {S S' : TreeSequent Atm Lab} (hrel : S.rel ⊆ S'.rel)
    (hant : S.ant ⊆ S'.ant) (hcon : S.con ⊆ S'.con) (hS : S.IsValid) : S'.IsValid :=
  IsValidUniv.mono.{u, v, 0} hrel hant hcon hS

end TreeSequent

theorem map_insertForm_equiv (σ : Lab ≃ Lab') (x : Lab) (φ : Formula Atm)
    (Γ : Finset (Lab × Formula Atm)) :
    (insertForm x φ Γ).map (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding =
      insertForm (σ x) φ (Γ.map (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding) := by
  ext ⟨a, ψ⟩
  simp only [Finset.mem_map_equiv, mem_insertForm_iff, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Prod.mk.injEq,
    σ.symm_apply_eq]

theorem map_insertEdge_equiv (σ : Lab ≃ Lab') (x y : Lab) (T : Finset (Lab × Lab)) :
    (insertEdge x y T).map (Equiv.prodCongr σ σ).toEmbedding =
      insertEdge (σ x) (σ y) (T.map (Equiv.prodCongr σ σ).toEmbedding) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_map_equiv, mem_insertEdge_iff, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq, σ.symm_apply_eq]

end TreeSequentHelpers

end Papers.arxiv_2606_03484
