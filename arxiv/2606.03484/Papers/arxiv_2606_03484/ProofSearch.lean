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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2606_03484.SequentHelpers
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic

/-!
# Terminating Linearized Proof-Search, Saturation, and Independence

This module formalizes saturated and stable tree sequents, interior saturation, the cumulative
$\Box_{\mathsf{DB}}$ extension operator, the schematic $\Box_{\mathsf{DB}}$ rule, the global
diagonal-formula termination measure, the terminating proof-search procedure $\mathsf{prove}$, and
its equivalence with cumulative provability `CanProve` and execution traces `EvalProve` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.TreeSequent.IsSaturated`,
  `Papers.arxiv_2606_03484.TreeSequent.IsStable`,
  `Papers.arxiv_2606_03484.TreeSequent.IsInteriorSaturated`,
  `Papers.arxiv_2606_03484.TreeSequent.extendBoxDB`, and
  `Papers.arxiv_2606_03484.BoxDBSchematicRule`: saturation, stability, interior saturation,
  cumulative $\Box_{\mathsf{DB}}$ premise extension, and the schematic $\Box_{\mathsf{DB}}$ rule.
- `Papers.arxiv_2606_03484.prove`, `Papers.arxiv_2606_03484.CanProve`, and
  `Papers.arxiv_2606_03484.EvalProve`: well-founded terminating proof-search procedure,
  cumulative provability predicate, and relational execution trace proving independence from
  tie-breaking order and fresh-label selection (`EvalProve.eq_prove`, `prove_mapLabels`).

## Source correspondence

- `sec-proof-search.tex`: `TreeSequent.IsSaturated`, `TreeSequent.IsStable`,
  `BoxDBSchematicRule`, `prove`, `CanProve`, `EvalProve`, and `prove_mapLabels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

universe u v

section SaturationAndBoxDB

namespace TreeSequent

variable {Atm : Type u} {Lab : Type v}

theorem not_mem_ant_of_notMem_labels {S : TreeSequent Atm Lab} {y : Lab} (hy : y ∉ S.labels)
    (φ : Formula Atm) : (y, φ) ∉ S.ant := fun h ↦ hy (S.mem_labels_of_mem_ant h)
theorem not_mem_con_of_notMem_labels {S : TreeSequent Atm Lab} {y : Lab} (hy : y ∉ S.labels)
    (φ : Formula Atm) : (y, φ) ∉ S.con := fun h ↦ hy (S.mem_labels_of_mem_con h)
theorem not_mem_rel_right_of_notMem_labels {S : TreeSequent Atm Lab} {y : Lab} (hy : y ∉ S.labels)
    (x : Lab) : (x, y) ∉ S.rel := fun h ↦ hy (S.snd_mem_labels_of_mem_rel h)

@[simp] theorem size_initSequent (x : Lab) (φ : Formula Atm) : (initSequent x φ).size = 1 := by
  rw [size_def, rel_initSequent, ant_initSequent, con_initSequent]; simp

/-- Every tree sequent has $|\mathsf{Lab}(S)| = |\mathcal{T}| + 1$. -/
theorem card_labels (S : TreeSequent Atm Lab) : S.labels.card = S.rel.card + 1 := by
  classical
  by_cases hne : S.rel.Nonempty
  · have hroot : S.root ∈ S.labels := S.root_mem_labels
    have hbij : S.rel.card = (S.labels.erase S.root).card := by
      refine Finset.card_bij (fun e _ ↦ e.2) (fun ⟨a, b⟩ hab ↦ ?_)
        (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h ↦ ?_) (fun v hv ↦ ?_)
      · exact Finset.mem_erase.mpr ⟨fun hbr ↦ S.not_mem_rel_root a (hbr ▸ hab),
          S.snd_mem_labels_of_mem_rel hab⟩
      · dsimp only at h; subst h
        have hb_ne : b₁ ≠ S.isRelTree_rel.root hne := by
          rw [← root_eq_of_nonempty hne]; exact fun hbr ↦ S.not_mem_rel_root a₁ (hbr ▸ h₁)
        obtain ⟨_, _, hu_uniq⟩ :=
          S.isRelTree_rel.existsUnique_parent hne (snd_mem_relLabels h₁) hb_ne
        exact Prod.ext ((hu_uniq a₁ h₁).trans (hu_uniq a₂ h₂).symm) rfl
      · obtain ⟨hvr, hvl⟩ := Finset.mem_erase.mp hv
        rw [labels_eq_relLabels_of_nonempty hne] at hvl; rw [root_eq_of_nonempty hne] at hvr
        obtain ⟨u, huv, _⟩ := S.isRelTree_rel.existsUnique_parent hne hvl hvr
        exact ⟨(u, v), huv, rfl⟩
    have herase := Finset.card_erase_of_mem hroot
    have hpos : 1 ≤ S.labels.card := Finset.card_pos.mpr S.labels_nonempty
    omega
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [labels_eq_singleton_root_of_empty hemp, hemp]; simp

/-- Two tree sequents with the same relational tree and $\Gamma_1 \subseteq \Gamma_2$,
$\Delta_1 \subseteq \Delta_2$ have identical label sets. -/
theorem labels_eq_of_rel_eq_of_subset {S₁ S₂ : TreeSequent Atm Lab} (hrel : S₁.rel = S₂.rel)
    (hant : S₁.ant ⊆ S₂.ant) (hcon : S₁.con ⊆ S₂.con) : S₁.labels = S₂.labels := by
  by_cases hne : S₁.rel.Nonempty
  · rw [labels_eq_relLabels_of_nonempty hne, labels_eq_relLabels_of_nonempty (hrel ▸ hne), hrel]
  · have hemp₁ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hemp₂ : S₂.rel = ∅ := hrel ▸ hemp₁
    have hsub : S₁.labels ⊆ S₂.labels := by
      rw [labels_eq_seqFormLabels_of_empty hemp₁, labels_eq_seqFormLabels_of_empty hemp₂]
      intro z hz
      rcases mem_seqFormLabels_iff.mp hz with h | h <;> obtain ⟨φ, hφ⟩ := mem_formLabels_iff.mp h
      · exact mem_seqFormLabels_iff.mpr (Or.inl (mem_formLabels_iff.mpr ⟨φ, hant hφ⟩))
      · exact mem_seqFormLabels_iff.mpr (Or.inr (mem_formLabels_iff.mpr ⟨φ, hcon hφ⟩))
    exact Finset.eq_of_subset_of_card_le hsub (by simp [S₁.card_labels, S₂.card_labels, hrel])

/-- Saturation predicate on a tree sequent: conditions $(\mathsf{id})$, $(\bot\mathsf{L})$,
$(\to\mathsf{L})$, $(\to\mathsf{R})$, and $(\Box 4\mathsf{L})$ hold globally. -/
@[expose] def IsSaturated (S : TreeSequent Atm Lab) : Prop :=
  (∀ (x : Lab) (p : Atm), (x, .var p) ∈ S.ant → (x, .var p) ∉ S.con) ∧
    (∀ (x : Lab) (φ : Formula Atm), (x, φ.box) ∈ S.ant → (x, φ.box) ∉ S.con) ∧
    (∀ x : Lab, (x, .bot) ∉ S.ant) ∧
    (∀ (x : Lab) (φ ψ : Formula Atm), (x, φ.imp ψ) ∈ S.ant → (x, ψ) ∈ S.ant ∨ (x, φ) ∈ S.con) ∧
    (∀ (x : Lab) (φ ψ : Formula Atm), (x, φ.imp ψ) ∈ S.con → (x, φ) ∈ S.ant ∧ (x, ψ) ∈ S.con) ∧
    (∀ (x y : Lab) (φ : Formula Atm),
      (x, y) ∈ S.rel → (x, φ.box) ∈ S.ant → (y, φ.box) ∈ S.ant ∧ (y, φ) ∈ S.ant)

lemma isSaturated_def (S : TreeSequent Atm Lab) : S.IsSaturated =
    ((∀ (x : Lab) (p : Atm), (x, .var p) ∈ S.ant → (x, .var p) ∉ S.con) ∧
      (∀ (x : Lab) (φ : Formula Atm), (x, φ.box) ∈ S.ant → (x, φ.box) ∉ S.con) ∧
      (∀ x : Lab, (x, .bot) ∉ S.ant) ∧
      (∀ (x : Lab) (φ ψ : Formula Atm), (x, φ.imp ψ) ∈ S.ant → (x, ψ) ∈ S.ant ∨ (x, φ) ∈ S.con) ∧
      (∀ (x : Lab) (φ ψ : Formula Atm), (x, φ.imp ψ) ∈ S.con → (x, φ) ∈ S.ant ∧ (x, ψ) ∈ S.con) ∧
      (∀ (x y : Lab) (φ : Formula Atm),
        (x, y) ∈ S.rel → (x, φ.box) ∈ S.ant → (y, φ.box) ∈ S.ant ∧ (y, φ) ∈ S.ant)) := rfl

@[simp, grind =] theorem isSaturated_iff {S : TreeSequent Atm Lab} : S.IsSaturated ↔
    (∀ (x : Lab) (p : Atm), (x, .var p) ∈ S.ant → (x, .var p) ∉ S.con) ∧
      (∀ (x : Lab) (φ : Formula Atm), (x, φ.box) ∈ S.ant → (x, φ.box) ∉ S.con) ∧
      (∀ x : Lab, (x, .bot) ∉ S.ant) ∧
      (∀ (x : Lab) (φ ψ : Formula Atm), (x, φ.imp ψ) ∈ S.ant → (x, ψ) ∈ S.ant ∨ (x, φ) ∈ S.con) ∧
      (∀ (x : Lab) (φ ψ : Formula Atm), (x, φ.imp ψ) ∈ S.con → (x, φ) ∈ S.ant ∧ (x, ψ) ∈ S.con) ∧
      (∀ (x y : Lab) (φ : Formula Atm),
        (x, y) ∈ S.rel → (x, φ.box) ∈ S.ant → (y, φ.box) ∈ S.ant ∧ (y, φ) ∈ S.ant) := Iff.rfl

/-- Every saturated tree sequent is non-initial. -/
theorem not_isInitial_of_isSaturated {S : TreeSequent Atm Lab} (h : S.IsSaturated) :
    ¬ S.IsInitial := by
  rcases h with ⟨hid₁, hid₂, hbot, -, -, -⟩
  rintro (⟨x, p, ha, hc⟩ | ⟨x, φ, ha, hc⟩ | ⟨x, hba⟩)
  · exact hid₁ x p ha hc
  · exact hid₂ x φ ha hc
  · exact hbot x hba

theorem IsSaturated.not_isInitial {S : TreeSequent Atm Lab} (h : S.IsSaturated) : ¬ S.IsInitial :=
  not_isInitial_of_isSaturated h

/-- Propagation of $\Box \varphi$ along reflexive-transitive relational paths in a saturated
sequent. -/
theorem IsSaturated.box_reflTransGen {S : TreeSequent Atm Lab} (h : S.IsSaturated) {u v : Lab}
    {φ : Formula Atm} (hrel : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ S.rel) u v)
    (hant : (u, φ.box) ∈ S.ant) : (v, φ.box) ∈ S.ant := by
  induction hrel with | refl => exact hant | tail _ e ih => exact (h.2.2.2.2.2 _ _ φ e ih).1

/-- Stability predicate on a tree sequent: saturated with no consequent $\Box$-formula at a leaf. -/
@[expose] def IsStable (S : TreeSequent Atm Lab) : Prop :=
  S.IsSaturated ∧ ∀ (x : Lab) (φ : Formula Atm), S.IsLeaf x → (x, φ.box) ∉ S.con

lemma isStable_def (S : TreeSequent Atm Lab) : S.IsStable =
    (S.IsSaturated ∧ ∀ (x : Lab) (φ : Formula Atm), S.IsLeaf x → (x, φ.box) ∉ S.con) := rfl
@[simp, grind =] theorem isStable_iff {S : TreeSequent Atm Lab} : S.IsStable ↔
    S.IsSaturated ∧ ∀ (x : Lab) (φ : Formula Atm), S.IsLeaf x → (x, φ.box) ∉ S.con := Iff.rfl
theorem IsStable.isSaturated {S : TreeSequent Atm Lab} (h : S.IsStable) : S.IsSaturated := h.1
theorem IsStable.not_isInitial {S : TreeSequent Atm Lab} (h : S.IsStable) : ¬ S.IsInitial :=
  h.1.not_isInitial
theorem isStable_initSequent_bot (x : Lab) : (initSequent (Atm := Atm) x .bot).IsStable := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp

/-- Interior saturation: saturation conditions hold at all non-leaf labels and along all edges
targeting non-leaf labels. -/
@[expose] def IsInteriorSaturated (S : TreeSequent Atm Lab) : Prop :=
  (∀ u ∈ S.labels, ¬ S.IsLeaf u →
    (∀ p : Atm, (u, .var p) ∈ S.ant → (u, .var p) ∉ S.con) ∧
      (∀ φ : Formula Atm, (u, φ.box) ∈ S.ant → (u, φ.box) ∉ S.con) ∧ (u, .bot) ∉ S.ant ∧
      (∀ φ ψ : Formula Atm, (u, φ.imp ψ) ∈ S.ant → (u, ψ) ∈ S.ant ∨ (u, φ) ∈ S.con) ∧
      (∀ φ ψ : Formula Atm, (u, φ.imp ψ) ∈ S.con → (u, φ) ∈ S.ant ∧ (u, ψ) ∈ S.con)) ∧
    (∀ (u v : Lab) (φ : Formula Atm),
      (u, v) ∈ S.rel → ¬ S.IsLeaf v → (u, φ.box) ∈ S.ant → (v, φ.box) ∈ S.ant ∧ (v, φ) ∈ S.ant)

lemma isInteriorSaturated_def (S : TreeSequent Atm Lab) : S.IsInteriorSaturated =
    ((∀ u ∈ S.labels, ¬ S.IsLeaf u →
      (∀ p : Atm, (u, .var p) ∈ S.ant → (u, .var p) ∉ S.con) ∧
        (∀ φ : Formula Atm, (u, φ.box) ∈ S.ant → (u, φ.box) ∉ S.con) ∧ (u, .bot) ∉ S.ant ∧
        (∀ φ ψ : Formula Atm, (u, φ.imp ψ) ∈ S.ant → (u, ψ) ∈ S.ant ∨ (u, φ) ∈ S.con) ∧
        (∀ φ ψ : Formula Atm, (u, φ.imp ψ) ∈ S.con → (u, φ) ∈ S.ant ∧ (u, ψ) ∈ S.con)) ∧
      (∀ (u v : Lab) (φ : Formula Atm),
        (u, v) ∈ S.rel → ¬ S.IsLeaf v → (u, φ.box) ∈ S.ant →
          (v, φ.box) ∈ S.ant ∧ (v, φ) ∈ S.ant)) := rfl

@[simp, grind =] theorem isInteriorSaturated_iff {S : TreeSequent Atm Lab} :
    S.IsInteriorSaturated ↔
      (∀ u ∈ S.labels, ¬ S.IsLeaf u →
        (∀ p : Atm, (u, .var p) ∈ S.ant → (u, .var p) ∉ S.con) ∧
          (∀ φ : Formula Atm, (u, φ.box) ∈ S.ant → (u, φ.box) ∉ S.con) ∧ (u, .bot) ∉ S.ant ∧
          (∀ φ ψ : Formula Atm, (u, φ.imp ψ) ∈ S.ant → (u, ψ) ∈ S.ant ∨ (u, φ) ∈ S.con) ∧
          (∀ φ ψ : Formula Atm, (u, φ.imp ψ) ∈ S.con → (u, φ) ∈ S.ant ∧ (u, ψ) ∈ S.con)) ∧
        (∀ (u v : Lab) (φ : Formula Atm),
          (u, v) ∈ S.rel → ¬ S.IsLeaf v → (u, φ.box) ∈ S.ant →
            (v, φ.box) ∈ S.ant ∧ (v, φ) ∈ S.ant) := Iff.rfl

/-- Initial input sequents $\vdash x : \varphi$ are vacuously interior-saturated. -/
theorem isInteriorSaturated_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).IsInteriorSaturated := by
  refine ⟨fun u hu hnl ↦ ?_, fun _ _ _ huv ↦ by simp at huv⟩
  rw [labels_initSequent, Finset.mem_singleton] at hu
  exact False.elim (hnl ((isLeaf_initSequent_iff x φ).mpr hu))

/-- End-active initial sequent predicate: the principal formula of $\mathsf{id}_1$,
$\mathsf{id}_2$, or $\bot\mathsf{L}$ occurs at a leaf label. -/
@[expose] def IsLeafInitial (S : TreeSequent Atm Lab) : Prop :=
  ∃ x : Lab, S.IsLeaf x ∧
    ((∃ p : Atm, (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con) ∨
      (∃ φ : Formula Atm, (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con) ∨ (x, .bot) ∈ S.ant)

lemma isLeafInitial_def (S : TreeSequent Atm Lab) : S.IsLeafInitial =
    ∃ x : Lab, S.IsLeaf x ∧
      ((∃ p : Atm, (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con) ∨
        (∃ φ : Formula Atm, (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con) ∨ (x, .bot) ∈ S.ant) := rfl
@[simp, grind =] theorem isLeafInitial_iff {S : TreeSequent Atm Lab} : S.IsLeafInitial ↔
    ∃ x : Lab, S.IsLeaf x ∧
      ((∃ p : Atm, (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con) ∨
        (∃ φ : Formula Atm, (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con) ∨ (x, .bot) ∈ S.ant) :=
  Iff.rfl
theorem IsLeafInitial.isInitial {S : TreeSequent Atm Lab} (h : S.IsLeafInitial) : S.IsInitial := by
  rcases h with ⟨x, -, ⟨p, hp⟩ | ⟨φ, hφ⟩ | hbot⟩
  · exact Or.inl ⟨x, p, hp⟩
  · exact Or.inr (Or.inl ⟨x, φ, hφ⟩)
  · exact Or.inr (Or.inr ⟨x, hbot⟩)

theorem IsInteriorSaturated.isLeafInitial_of_isInitial {S : TreeSequent Atm Lab}
    (hInt : S.IsInteriorSaturated) (hInit : S.IsInitial) : S.IsLeafInitial := by
  rcases hInit with ⟨x, p, ha, hc⟩ | ⟨x, φ, ha, hc⟩ | ⟨x, hbot⟩
  · refine ⟨x, ?_, Or.inl ⟨p, ha, hc⟩⟩
    by_contra hnl; exact (hInt.1 x (S.mem_labels_of_mem_ant ha) hnl).1 p ha hc
  · refine ⟨x, ?_, Or.inr (Or.inl ⟨φ, ha, hc⟩)⟩
    by_contra hnl; exact (hInt.1 x (S.mem_labels_of_mem_ant ha) hnl).2.1 φ ha hc
  · refine ⟨x, ?_, Or.inr (Or.inr hbot)⟩
    by_contra hnl; exact (hInt.1 x (S.mem_labels_of_mem_ant hbot) hnl).2.2.1 hbot

theorem IsInteriorSaturated.isLeaf_of_impL {S : TreeSequent Atm Lab}
    (hInt : S.IsInteriorSaturated) {x : Lab} {φ ψ : Formula Atm}
    (hmem : (x, φ.imp ψ) ∈ S.ant) (hψ : (x, ψ) ∉ S.ant) (hφ : (x, φ) ∉ S.con) : S.IsLeaf x := by
  by_contra hnl
  exact ((hInt.1 x (S.mem_labels_of_mem_ant hmem) hnl).2.2.2.1 φ ψ hmem).elim hψ hφ

theorem IsInteriorSaturated.isLeaf_of_impR {S : TreeSequent Atm Lab}
    (hInt : S.IsInteriorSaturated) {x : Lab} {φ ψ : Formula Atm}
    (hmem : (x, φ.imp ψ) ∈ S.con) (hcond : (x, φ) ∉ S.ant ∨ (x, ψ) ∉ S.con) : S.IsLeaf x := by
  by_contra hnl
  have ⟨h₁, h₂⟩ := (hInt.1 x (S.mem_labels_of_mem_con hmem) hnl).2.2.2.2 φ ψ hmem
  exact hcond.elim (· h₁) (· h₂)

theorem IsInteriorSaturated.isLeaf_of_box4L {S : TreeSequent Atm Lab}
    (hInt : S.IsInteriorSaturated) {x y : Lab} {φ : Formula Atm}
    (hant : (x, φ.box) ∈ S.ant) (hrel : (x, y) ∈ S.rel)
    (hcond : (y, φ.box) ∉ S.ant ∨ (y, φ) ∉ S.ant) : S.IsLeaf y := by
  by_contra hnl
  have ⟨h₁, h₂⟩ := hInt.2 x y φ hrel hnl hant
  exact hcond.elim (· h₁) (· h₂)

theorem IsInteriorSaturated.insertAnt_of_isLeaf {S : TreeSequent Atm Lab}
    (hInt : S.IsInteriorSaturated) {x : Lab} (hxLeaf : S.IsLeaf x) (φ : Formula Atm) :
    (S.insertAnt x hxLeaf.1 φ).IsInteriorSaturated := by
  refine ⟨fun u hu hnl ↦ ?_, fun u v ψ huv hnl hant ↦ ?_⟩
  · rw [labels_insertAnt] at hu; rw [isLeaf_insertAnt_iff] at hnl
    have hux : u ≠ x := fun h ↦ hnl (h ▸ hxLeaf)
    have hant_iff : ∀ χ, (u, χ) ∈ (S.insertAnt x hxLeaf.1 φ).ant ↔ (u, χ) ∈ S.ant := fun χ ↦ by
      simp [hux]
    have hcon_eq : (S.insertAnt x hxLeaf.1 φ).con = S.con := rfl
    simp only [hant_iff, hcon_eq]; exact hInt.1 u hu hnl
  · rw [isLeaf_insertAnt_iff] at hnl
    have huv' : (u, v) ∈ S.rel := huv
    have hux : u ≠ x := fun h ↦ hxLeaf.2 v (h ▸ huv')
    have hant' : (u, ψ.box) ∈ S.ant := (mem_insertForm_iff.mp (by simpa using hant)).elim
      (fun heq ↦ False.elim (hux (Prod.mk.inj heq).1)) id
    have ⟨h₁, h₂⟩ := hInt.2 u v ψ huv' hnl hant'
    exact ⟨by simp [h₁], by simp [h₂]⟩

theorem IsInteriorSaturated.insertCon_of_isLeaf {S : TreeSequent Atm Lab}
    (hInt : S.IsInteriorSaturated) {x : Lab} (hxLeaf : S.IsLeaf x) (φ : Formula Atm) :
    (S.insertCon x hxLeaf.1 φ).IsInteriorSaturated := by
  refine ⟨fun u hu hnl ↦ ?_, fun u v ψ huv hnl hant ↦ ?_⟩
  · rw [labels_insertCon] at hu; rw [isLeaf_insertCon_iff] at hnl
    have hux : u ≠ x := fun h ↦ hnl (h ▸ hxLeaf)
    have hant_eq : (S.insertCon x hxLeaf.1 φ).ant = S.ant := rfl
    have hcon_iff : ∀ χ, (u, χ) ∈ (S.insertCon x hxLeaf.1 φ).con ↔ (u, χ) ∈ S.con := fun χ ↦ by
      simp [hux]
    simp only [hant_eq, hcon_iff]; exact hInt.1 u hu hnl
  · rw [isLeaf_insertCon_iff] at hnl; exact hInt.2 u v ψ huv hnl hant

/-- Bottom-up $\Box_{\mathsf{DB}}$ / $\Box\mathsf{R}$ premise constructor extending $x$ by a fresh
leaf $y$ with diagonal formula $y : \Box \varphi$ in the antecedent and $y : \varphi$ in the
consequent. -/
@[expose] noncomputable def extendBoxDB (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) : TreeSequent Atm Lab :=
  ((S.extendLeaf x y hx hy).insertAnt y
    ((S.mem_labels_extendLeaf_iff x y hx hy).mpr (Or.inl rfl)) φ.box).insertCon y
    (by rw [labels_insertAnt]; exact (S.mem_labels_extendLeaf_iff x y hx hy).mpr (Or.inl rfl)) φ

lemma extendBoxDB_def (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) : S.extendBoxDB x y hx hy φ =
      ((S.extendLeaf x y hx hy).insertAnt y
        ((S.mem_labels_extendLeaf_iff x y hx hy).mpr (Or.inl rfl)) φ.box).insertCon y
        (by rw [labels_insertAnt]
            exact (S.mem_labels_extendLeaf_iff x y hx hy).mpr (Or.inl rfl)) φ := rfl

@[simp] theorem rel_extendBoxDB (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hx hy φ).rel = insertEdge x y S.rel := rfl
@[simp] theorem ant_extendBoxDB (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hx hy φ).ant = insertForm y φ.box S.ant := rfl
@[simp] theorem con_extendBoxDB (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hx hy φ).con = insertForm y φ S.con := rfl

theorem mem_labels_extendBoxDB_iff (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) {z : Lab} :
    z ∈ (S.extendBoxDB x y hx hy φ).labels ↔ z = y ∨ z ∈ S.labels := by
  rw [extendBoxDB, labels_insertCon, labels_insertAnt, mem_labels_extendLeaf_iff]

@[simp] theorem root_extendBoxDB (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) : (S.extendBoxDB x y hx hy φ).root = S.root := by
  simp [extendBoxDB]

theorem isLeaf_extendBoxDB_self (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) : (S.extendBoxDB x y hx hy φ).IsLeaf y := by
  rw [extendBoxDB, isLeaf_insertCon_iff, isLeaf_insertAnt_iff]
  exact S.isLeaf_extendLeaf_self x y hx hy

theorem isLeaf_extendBoxDB_iff (S : TreeSequent Atm Lab) (x y : Lab) (hxLeaf : S.IsLeaf x)
    (hy : y ∉ S.labels) (φ : Formula Atm) {z : Lab} :
    (S.extendBoxDB x y hxLeaf.1 hy φ).IsLeaf z ↔ z = y ∨ (S.IsLeaf z ∧ z ≠ x) := by
  rw [isLeaf_iff, mem_labels_extendBoxDB_iff, rel_extendBoxDB]
  refine ⟨fun ⟨hz_mem, hz_out⟩ ↦ ?_, ?_⟩
  · rcases hz_mem with rfl | hzS
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hzS, fun w hzw ↦ hz_out w (mem_insertEdge_iff.mpr (Or.inr hzw))⟩,
        fun hzx ↦ hz_out y (mem_insertEdge_iff.mpr (Or.inl (by rw [hzx])))⟩
  · rintro (rfl | ⟨⟨hzS, hz_out⟩, hzx⟩)
    · exact ⟨Or.inl rfl, fun w hw ↦ (mem_insertEdge_iff.mp hw).elim
        (fun heq ↦ hy ((Prod.mk.inj heq).1 ▸ hxLeaf.1))
        (fun hm ↦ hy (S.fst_mem_labels_of_mem_rel hm))⟩
    · exact ⟨Or.inr hzS, fun w hw ↦ (mem_insertEdge_iff.mp hw).elim
        (fun heq ↦ hzx (Prod.mk.inj heq).1) (hz_out w)⟩

theorem IsLine.extendBoxDB {S : TreeSequent Atm Lab} (hL : S.IsLine) {x y : Lab}
    (hxLeaf : S.IsLeaf x) (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hxLeaf.1 hy φ).IsLine := by
  rw [TreeSequent.extendBoxDB, isLine_insertCon_iff, isLine_insertAnt_iff]
  exact hL.extendLeaf hxLeaf hy

theorem IsSaturated.isInteriorSaturated_extendBoxDB {S : TreeSequent Atm Lab}
    (hSat : S.IsSaturated) {x y : Lab} (hxLeaf : S.IsLeaf x) (hy : y ∉ S.labels)
    (φ : Formula Atm) : (S.extendBoxDB x y hxLeaf.1 hy φ).IsInteriorSaturated := by
  have hyLeaf := S.isLeaf_extendBoxDB_self x y hxLeaf.1 hy φ
  refine ⟨fun u _ hnl ↦ ?_, fun u v ψ huv hnl hant ↦ ?_⟩
  · have huy : u ≠ y := fun h ↦ hnl (h ▸ hyLeaf)
    have hant_iff : ∀ χ, (u, χ) ∈ (S.extendBoxDB x y hxLeaf.1 hy φ).ant ↔ (u, χ) ∈ S.ant :=
      fun χ ↦ by simp [huy]
    have hcon_iff : ∀ χ, (u, χ) ∈ (S.extendBoxDB x y hxLeaf.1 hy φ).con ↔ (u, χ) ∈ S.con :=
      fun χ ↦ by simp [huy]
    simp only [hant_iff, hcon_iff]
    exact ⟨hSat.1 u, hSat.2.1 u, hSat.2.2.1 u, hSat.2.2.2.1 u, hSat.2.2.2.2.1 u⟩
  · have hvy : v ≠ y := fun h ↦ hnl (h ▸ hyLeaf)
    have huv' : (u, v) ∈ S.rel := (mem_insertEdge_iff.mp huv).elim
      (fun heq ↦ False.elim (hvy (Prod.mk.inj heq).2)) id
    have huy : u ≠ y := fun h ↦ hy (h ▸ S.fst_mem_labels_of_mem_rel huv')
    have hant' : (u, ψ.box) ∈ S.ant := (mem_insertForm_iff.mp hant).elim
      (fun heq ↦ False.elim (huy (Prod.mk.inj heq).1)) id
    have ⟨h₁, h₂⟩ := hSat.2.2.2.2.2 u v ψ huv' hant'
    exact ⟨mem_insertForm_iff.mpr (Or.inr h₁), mem_insertForm_iff.mpr (Or.inr h₂)⟩

@[simp] theorem size_extendBoxDB (S : TreeSequent Atm Lab) (x y : Lab) (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hx hy φ).size = S.size + 3 := by
  classical
  have hrel := Finset.card_insert_of_notMem (S.not_mem_rel_right_of_notMem_labels hy x)
  have hant := Finset.card_insert_of_notMem (S.not_mem_ant_of_notMem_labels hy φ.box)
  have hcon := Finset.card_insert_of_notMem (S.not_mem_con_of_notMem_labels hy φ)
  change (insert (x, y) S.rel).card + (insert (y, φ.box) S.ant).card +
    (insert (y, φ) S.con).card = S.rel.card + S.ant.card + S.con.card + 3
  omega

section MapLabels

variable {Lab' : Type*}

@[simp high] theorem isInitial_mapLabels_iff (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    (S.mapLabels σ).IsInitial ↔ S.IsInitial := by
  simp only [isInitial_iff, mem_ant_mapLabels_iff, mem_con_mapLabels_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨x, p, h⟩ | ⟨x, φ, h⟩ | ⟨x, h⟩)
    · exact Or.inl ⟨σ.symm x, p, h⟩
    · exact Or.inr (Or.inl ⟨σ.symm x, φ, h⟩)
    · exact Or.inr (Or.inr ⟨σ.symm x, h⟩)
  · rintro (⟨x, p, h⟩ | ⟨x, φ, h⟩ | ⟨x, h⟩)
    · exact Or.inl ⟨σ x, p, by simpa using h⟩
    · exact Or.inr (Or.inl ⟨σ x, φ, by simpa using h⟩)
    · exact Or.inr (Or.inr ⟨σ x, by simpa using h⟩)

theorem mapLabels_symm_mapLabels (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    (S.mapLabels σ).mapLabels σ.symm = S := by ext ⟨a, b⟩ <;> simp

theorem mapLabels_eq_self_of_eqOn (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab)
    (hfix : ∀ z ∈ S.labels, σ z = z) : S.mapLabels σ = S := by
  have hsymm : ∀ z ∈ S.labels, σ.symm z = z := fun z hz ↦ (σ.eq_symm_apply.mpr (hfix z hz)).symm
  have hmem_inv : ∀ {z}, σ.symm z ∈ S.labels → σ.symm z = z := fun {z} ha ↦ by
    have h1 := hfix (σ.symm z) ha; rw [σ.apply_symm_apply] at h1; exact h1.symm
  ext ⟨a, b⟩
  · simp only [mem_rel_mapLabels_iff]
    exact ⟨fun h ↦ by
        rwa [hmem_inv (S.fst_mem_labels_of_mem_rel h),
          hmem_inv (S.snd_mem_labels_of_mem_rel h)] at h,
      fun h ↦ by
        rwa [hsymm a (S.fst_mem_labels_of_mem_rel h), hsymm b (S.snd_mem_labels_of_mem_rel h)]⟩
  · simp only [mem_ant_mapLabels_iff]
    exact ⟨fun h ↦ by rwa [hmem_inv (S.mem_labels_of_mem_ant h)] at h,
      fun h ↦ by rwa [hsymm a (S.mem_labels_of_mem_ant h)]⟩
  · simp only [mem_con_mapLabels_iff]
    exact ⟨fun h ↦ by rwa [hmem_inv (S.mem_labels_of_mem_con h)] at h,
      fun h ↦ by rwa [hsymm a (S.mem_labels_of_mem_con h)]⟩

theorem mapLabels_insertAnt (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') (x : Lab)
    (hx : x ∈ S.labels) (φ : Formula Atm) :
    (S.insertAnt x hx φ).mapLabels σ =
      (S.mapLabels σ).insertAnt (σ x) (by rw [mem_labels_mapLabels_iff]; simpa using hx) φ := by
  ext ⟨a, b⟩ <;> simp [mem_insertForm_iff, σ.symm_apply_eq]

theorem mapLabels_insertCon (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') (x : Lab)
    (hx : x ∈ S.labels) (φ : Formula Atm) :
    (S.insertCon x hx φ).mapLabels σ =
      (S.mapLabels σ).insertCon (σ x) (by rw [mem_labels_mapLabels_iff]; simpa using hx) φ := by
  ext ⟨a, b⟩ <;> simp [mem_insertForm_iff, σ.symm_apply_eq]

theorem mapLabels_extendBoxDB (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') (x y : Lab)
    (hx : x ∈ S.labels) (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hx hy φ).mapLabels σ =
      (S.mapLabels σ).extendBoxDB (σ x) (σ y)
        (by rw [mem_labels_mapLabels_iff]; simpa using hx)
        (by rw [mem_labels_mapLabels_iff]; simpa using hy) φ := by
  ext ⟨a, b⟩ <;> simp [mem_insertEdge_iff, mem_insertForm_iff, σ.symm_apply_eq]

end MapLabels

end TreeSequent

/-- Schematic $\Box_{\mathsf{DB}}^{\dagger}$ inference rule: from conclusion
$\mathcal{T}, \Gamma \vdash x : \Box \varphi_1, \dots, x : \Box \varphi_n, \Delta_0$ with leaf $x$,
pairwise distinct fresh labels $y_1, \dots, y_n \notin \mathsf{Lab}(S)$, and $\Delta_0$ containing
no $\Box$-formula at $x$, derives the $n$ premises
$\mathcal{T}, xRy_i, \Gamma, y_i : \Box \varphi_i \vdash y_i : \varphi_i, \Sigma_{\Box \varphi_i},
\Delta_0$ where $\Sigma_{\Box \varphi_i} = \{x : \Box \varphi_1, \dots, x : \Box \varphi_n\}
\setminus \{x : \Box \varphi_i\}$. -/
@[expose] def BoxDBSchematicRule {Atm : Type u} {Lab : Type v} (S : TreeSequent Atm Lab)
    (premises : List (TreeSequent Atm Lab)) : Prop :=
  ∃ (x : Lab) (Δ₀ : Finset (Lab × Formula Atm)) (items : List (Formula Atm × Lab)),
    items ≠ [] ∧ S.IsLeaf x ∧ (∀ φ : Formula Atm, (x, φ.box) ∉ Δ₀) ∧
      (items.map Prod.fst).Nodup ∧ (items.map Prod.snd).Nodup ∧ (∀ p ∈ items, p.2 ∉ S.labels) ∧
      (∀ q : Lab × Formula Atm, q ∈ S.con ↔ q ∈ Δ₀ ∨ ∃ p ∈ items, q = (x, p.1.box)) ∧
      ∃ hplen : premises.length = items.length,
        ∀ i (hi : i < items.length),
          let φᵢ := (items[i]'hi).1
          let yᵢ := (items[i]'hi).2
          let Pᵢ := premises[i]'(hplen ▸ hi)
          Pᵢ.rel = insertEdge x yᵢ S.rel ∧ Pᵢ.ant = insertForm yᵢ φᵢ.box S.ant ∧
            ∀ q : Lab × Formula Atm, q ∈ Pᵢ.con ↔
              q = (yᵢ, φᵢ) ∨ q ∈ Δ₀ ∨ (∃ p ∈ items, p.1 ≠ φᵢ ∧ q = (x, p.1.box))

lemma boxDBSchematicRule_def {Atm : Type u} {Lab : Type v} (S : TreeSequent Atm Lab)
    (premises : List (TreeSequent Atm Lab)) :
    BoxDBSchematicRule S premises =
      ∃ (x : Lab) (Δ₀ : Finset (Lab × Formula Atm)) (items : List (Formula Atm × Lab)),
        items ≠ [] ∧ S.IsLeaf x ∧ (∀ φ : Formula Atm, (x, φ.box) ∉ Δ₀) ∧
          (items.map Prod.fst).Nodup ∧ (items.map Prod.snd).Nodup ∧ (∀ p ∈ items, p.2 ∉ S.labels) ∧
          (∀ q : Lab × Formula Atm, q ∈ S.con ↔ q ∈ Δ₀ ∨ ∃ p ∈ items, q = (x, p.1.box)) ∧
          ∃ hplen : premises.length = items.length,
            ∀ i (hi : i < items.length),
              let φᵢ := (items[i]'hi).1
              let yᵢ := (items[i]'hi).2
              let Pᵢ := premises[i]'(hplen ▸ hi)
              Pᵢ.rel = insertEdge x yᵢ S.rel ∧ Pᵢ.ant = insertForm yᵢ φᵢ.box S.ant ∧
                ∀ q : Lab × Formula Atm, q ∈ Pᵢ.con ↔
                  q = (yᵢ, φᵢ) ∨ q ∈ Δ₀ ∨ (∃ p ∈ items, p.1 ≠ φᵢ ∧ q = (x, p.1.box)) := rfl

section BoxDBExample

/-- Conclusion sequent $xRy, x : A \vdash x : \Box B, y : \Box C, y : \Box D$ of the two-premise
$\Box_{\mathsf{DB}}$ example. -/
noncomputable def boxDBExampleConclusion {Atm : Type u} {Lab : Type v} {x y : Lab} (hxy : x ≠ y)
    (A B C D : Formula Atm) : TreeSequent Atm Lab where
  rel := {(x, y)}
  ant := {(x, A)}
  con := insertForm x B.box (insertForm y C.box {(y, D.box)})
  isRelTree_rel := isRelTree_singleton hxy
  formLabels_subset := fun _ z hz ↦ by
    simp only [mem_seqFormLabels_iff, mem_formLabels_iff, Finset.mem_singleton,
      mem_insertForm_iff] at hz
    rcases hz with ⟨_, h⟩ | ⟨_, h | h | h⟩ <;> rw [(Prod.mk.inj h).1]
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
  card_formLabels_eq_one := fun hemp ↦ False.elim (Finset.singleton_ne_empty _ hemp)

/-- Premise $xRy, yRz_1, x : A, z_1 : \Box C \vdash z_1 : C, x : \Box B, y : \Box D$ of the
two-premise $\Box_{\mathsf{DB}}$ example. -/
noncomputable def boxDBExamplePremise₁ {Atm : Type u} {Lab : Type v} {x y z₁ : Lab}
    (hxy : x ≠ y) (hxz₁ : x ≠ z₁) (hyz₁ : y ≠ z₁) (A B C D : Formula Atm) :
    TreeSequent Atm Lab :=
  let base := boxDBExampleConclusion hxy A B C D
  have hy_mem : y ∈ base.labels :=
    base.snd_mem_labels_of_mem_rel (Finset.mem_singleton_self (x, y))
  have hz₁_notMem : z₁ ∉ base.labels := by
    rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(x, y), Finset.mem_singleton_self _⟩]
    intro hz; rcases mem_relLabels_iff.mp hz with ⟨_, h | h⟩
    · exact hxz₁ (Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm
    · exact hyz₁ (Prod.mk.inj (Finset.mem_singleton.mp h)).2.symm
  { rel := insertEdge y z₁ {(x, y)}
    ant := insertForm z₁ C.box {(x, A)}
    con := insertForm z₁ C (insertForm x B.box {(y, D.box)})
    isRelTree_rel := (base.extendLeaf y z₁ hy_mem hz₁_notMem).isRelTree_rel
    formLabels_subset := fun _ u hu ↦ by
      simp only [mem_seqFormLabels_iff, mem_formLabels_iff, mem_insertForm_iff,
        Finset.mem_singleton] at hu
      rcases hu with ⟨_, h | h⟩ | ⟨_, h | h | h⟩ <;> rw [(Prod.mk.inj h).1]
      · exact snd_mem_relLabels (mem_insertEdge_iff.mpr (Or.inl rfl))
      · exact fst_mem_relLabels (mem_insertEdge_iff.mpr (Or.inr (Finset.mem_singleton_self _)))
      · exact snd_mem_relLabels (mem_insertEdge_iff.mpr (Or.inl rfl))
      · exact fst_mem_relLabels (mem_insertEdge_iff.mpr (Or.inr (Finset.mem_singleton_self _)))
      · exact fst_mem_relLabels (mem_insertEdge_iff.mpr (Or.inl rfl))
    card_formLabels_eq_one := fun hemp ↦
      False.elim (Finset.ne_empty_of_mem (mem_insertEdge_iff.mpr (Or.inl rfl)) hemp) }

/-- Verification of the concrete two-premise $\Box_{\mathsf{DB}}$ example with principal formulas
$y : \Box C$ and $y : \Box D$. -/
theorem boxDBSchematicRule_example {Atm : Type u} {Lab : Type v} {x y z₁ z₂ : Lab}
    (hxy : x ≠ y) (hxz₁ : x ≠ z₁) (hyz₁ : y ≠ z₁) (hxz₂ : x ≠ z₂) (hyz₂ : y ≠ z₂)
    (hz₁₂ : z₁ ≠ z₂) (A B C D : Formula Atm) (hCD : C ≠ D) :
    BoxDBSchematicRule (boxDBExampleConclusion hxy A B C D)
      [boxDBExamplePremise₁ hxy hxz₁ hyz₁ A B C D,
        boxDBExamplePremise₁ hxy hxz₂ hyz₂ A B D C] := by
  let S := boxDBExampleConclusion hxy A B C D
  have hS_labels : ∀ u : Lab, u ∈ S.labels ↔ u = x ∨ u = y := fun u ↦ by
    rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(x, y), Finset.mem_singleton_self _⟩]
    simp only [S, boxDBExampleConclusion, mem_relLabels_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h₁ ↦ Or.inl (Prod.mk.inj h₁).1)
        (fun h₂ ↦ Or.inr (Prod.mk.inj h₂).2),
      fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨y, Or.inl rfl⟩) (fun hy ↦ hy ▸ ⟨x, Or.inr rfl⟩)⟩
  refine ⟨y, {(x, B.box)}, [(C, z₁), (D, z₂)], List.cons_ne_nil _ _, ?_, ?_,
    by simp [hCD], by simp [hz₁₂], ?_, ?_, ⟨rfl, ?_⟩⟩
  · exact ⟨(hS_labels y).mpr (Or.inr rfl),
      fun _ hwy ↦ hxy (Prod.mk.inj (Finset.mem_singleton.mp hwy)).1.symm⟩
  · intro _ hmem; exact hxy (Prod.mk.inj (Finset.mem_singleton.mp hmem)).1.symm
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hS_labels]; rintro (rfl | rfl) <;> [exact hxz₁ rfl; exact hyz₁ rfl]
    · rw [List.mem_singleton.mp hp', hS_labels]
      rintro (rfl | rfl) <;> [exact hxz₂ rfl; exact hyz₂ rfl]
  · intro q; simp [boxDBExampleConclusion, mem_insertForm_iff]
  · intro i hi
    match i, hi with
    | 0, _ =>
        exact ⟨rfl, rfl, fun q ↦ by simp [boxDBExamplePremise₁, mem_insertForm_iff, Ne.symm hCD]⟩
    | 1, _ =>
        exact ⟨rfl, rfl, fun q ↦ by simp [boxDBExamplePremise₁, mem_insertForm_iff, hCD]⟩

/-- Unconditional concrete witness of `BoxDBSchematicRule` on `ℕ`-labeled formulas. -/
theorem boxDBSchematicRule_nat_witness :
    BoxDBSchematicRule
      (boxDBExampleConclusion (Atm := ℕ) (Lab := ℕ) (x := 0) (y := 1) (by decide)
        (.var 0) (.var 1) (.var 2) (.var 3))
      [boxDBExamplePremise₁ (x := 0) (y := 1) (z₁ := 2) (by decide) (by decide) (by decide)
        (.var 0) (.var 1) (.var 2) (.var 3),
        boxDBExamplePremise₁ (x := 0) (y := 1) (z₁ := 3) (by decide) (by decide) (by decide)
          (.var 0) (.var 1) (.var 3) (.var 2)] :=
  boxDBSchematicRule_example (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.var 0) (.var 1) (.var 2) (.var 3) (by decide)

end BoxDBExample

end SaturationAndBoxDB

section AlgorithmProve

namespace TreeSequent

variable {Atm : Type u} {Lab : Type v}

/-- Combined subformula set $\bigcup_{(u, \chi) \in \Gamma \cup \Delta} \mathsf{sufo}(\chi)$ of all
formulas occurring in $S$. -/
noncomputable def seqSubformulas (S : TreeSequent Atm Lab) : Finset (Formula Atm) := by
  classical exact (S.ant ∪ S.con).biUnion fun p ↦ p.2.subformulas

@[simp, grind =] theorem mem_seqSubformulas_iff {S : TreeSequent Atm Lab} {θ : Formula Atm} :
    θ ∈ S.seqSubformulas ↔
      ∃ (u : Lab) (χ : Formula Atm), ((u, χ) ∈ S.ant ∨ (u, χ) ∈ S.con) ∧ θ ∈ χ.subformulas := by
  classical change θ ∈ (S.ant ∪ S.con).biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_union, Prod.exists]

theorem mem_seqSubformulas_of_mem_ant {S : TreeSequent Atm Lab} {u : Lab} {χ : Formula Atm}
    (h : (u, χ) ∈ S.ant) : χ ∈ S.seqSubformulas :=
  mem_seqSubformulas_iff.mpr ⟨u, χ, Or.inl h, χ.self_mem_subformulas⟩
theorem mem_seqSubformulas_of_mem_con {S : TreeSequent Atm Lab} {u : Lab} {χ : Formula Atm}
    (h : (u, χ) ∈ S.con) : χ ∈ S.seqSubformulas :=
  mem_seqSubformulas_iff.mpr ⟨u, χ, Or.inr h, χ.self_mem_subformulas⟩
@[simp] theorem seqSubformulas_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).seqSubformulas = φ.subformulas := by ext θ; simp

/-- Finite set of all leaf labels of $S$. -/
noncomputable def leaves (S : TreeSequent Atm Lab) : Finset Lab := by
  classical exact S.labels.filter fun l ↦ ∀ y : Lab, (l, y) ∉ S.rel

@[simp, grind =] theorem mem_leaves_iff {S : TreeSequent Atm Lab} {l : Lab} :
    l ∈ S.leaves ↔ S.IsLeaf l := by
  classical change l ∈ S.labels.filter _ ↔ _; rw [Finset.mem_filter, isLeaf_iff]

/-- Applicable $(\to\mathsf{L})$ candidates $(x, \varphi, \psi)$ on $S$. -/
noncomputable def impLCandidates (S : TreeSequent Atm Lab) :
    Finset (Lab × Formula Atm × Formula Atm) := by
  classical
  exact (S.labels ×ˢ (S.seqSubformulas ×ˢ S.seqSubformulas)).filter fun t ↦
    (t.1, t.2.1.imp t.2.2) ∈ S.ant ∧ (t.1, t.2.2) ∉ S.ant ∧ (t.1, t.2.1) ∉ S.con

@[simp, grind =] theorem mem_impLCandidates_iff {S : TreeSequent Atm Lab} {x : Lab}
    {φ ψ : Formula Atm} :
    (x, φ, ψ) ∈ S.impLCandidates ↔
      (x, φ.imp ψ) ∈ S.ant ∧ (x, ψ) ∉ S.ant ∧ (x, φ) ∉ S.con := by
  classical
  change (x, φ, ψ) ∈ (S.labels ×ˢ (S.seqSubformulas ×ˢ S.seqSubformulas)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact fun ⟨hm, _, _⟩ ↦ ⟨S.mem_labels_of_mem_ant hm,
    mem_seqSubformulas_iff.mpr ⟨x, _, Or.inl hm, Formula.left_mem_subformulas_imp _ _⟩,
    mem_seqSubformulas_iff.mpr ⟨x, _, Or.inl hm, Formula.right_mem_subformulas_imp _ _⟩⟩

/-- Applicable $(\to\mathsf{R})$ candidates $(x, \varphi, \psi)$ on $S$. -/
noncomputable def impRCandidates (S : TreeSequent Atm Lab) :
    Finset (Lab × Formula Atm × Formula Atm) := by
  classical
  exact (S.labels ×ˢ (S.seqSubformulas ×ˢ S.seqSubformulas)).filter fun t ↦
    (t.1, t.2.1.imp t.2.2) ∈ S.con ∧ ((t.1, t.2.1) ∉ S.ant ∨ (t.1, t.2.2) ∉ S.con)

@[simp, grind =] theorem mem_impRCandidates_iff {S : TreeSequent Atm Lab} {x : Lab}
    {φ ψ : Formula Atm} :
    (x, φ, ψ) ∈ S.impRCandidates ↔
      (x, φ.imp ψ) ∈ S.con ∧ ((x, φ) ∉ S.ant ∨ (x, ψ) ∉ S.con) := by
  classical
  change (x, φ, ψ) ∈ (S.labels ×ˢ (S.seqSubformulas ×ˢ S.seqSubformulas)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact fun ⟨hm, _⟩ ↦ ⟨S.mem_labels_of_mem_con hm,
    mem_seqSubformulas_iff.mpr ⟨x, _, Or.inr hm, Formula.left_mem_subformulas_imp _ _⟩,
    mem_seqSubformulas_iff.mpr ⟨x, _, Or.inr hm, Formula.right_mem_subformulas_imp _ _⟩⟩

/-- Applicable $(\Box 4\mathsf{L})$ candidates $(x, y, \varphi)$ on $S$. -/
noncomputable def box4LCandidates (S : TreeSequent Atm Lab) :
    Finset (Lab × Lab × Formula Atm) := by
  classical
  exact (S.labels ×ˢ (S.labels ×ˢ S.seqSubformulas)).filter fun t ↦
    (t.1, t.2.2.box) ∈ S.ant ∧ (t.1, t.2.1) ∈ S.rel ∧
      ((t.2.1, t.2.2.box) ∉ S.ant ∨ (t.2.1, t.2.2) ∉ S.ant)

@[simp, grind =] theorem mem_box4LCandidates_iff {S : TreeSequent Atm Lab} {x y : Lab}
    {φ : Formula Atm} :
    (x, y, φ) ∈ S.box4LCandidates ↔
      (x, φ.box) ∈ S.ant ∧ (x, y) ∈ S.rel ∧ ((y, φ.box) ∉ S.ant ∨ (y, φ) ∉ S.ant) := by
  classical
  change (x, y, φ) ∈ (S.labels ×ˢ (S.labels ×ˢ S.seqSubformulas)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact fun ⟨ha, hr, _⟩ ↦ ⟨S.mem_labels_of_mem_ant ha, S.snd_mem_labels_of_mem_rel hr,
    mem_seqSubformulas_iff.mpr ⟨x, φ.box, Or.inl ha, Formula.mem_subformulas_box_self φ⟩⟩

/-- Leaf $\Box$-targets $(x, \varphi)$ such that $x$ is a leaf of $S$ and $x : \Box \varphi \in
\Delta$. -/
noncomputable def leafBoxTargets (S : TreeSequent Atm Lab) : Finset (Lab × Formula Atm) := by
  classical exact (S.leaves ×ˢ S.seqSubformulas).filter fun t ↦ (t.1, t.2.box) ∈ S.con

@[simp, grind =] theorem mem_leafBoxTargets_iff {S : TreeSequent Atm Lab} {x : Lab}
    {φ : Formula Atm} :
    (x, φ) ∈ S.leafBoxTargets ↔ S.IsLeaf x ∧ (x, φ.box) ∈ S.con := by
  classical
  change (x, φ) ∈ (S.leaves ×ˢ S.seqSubformulas).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, mem_leaves_iff]
  exact ⟨fun ⟨⟨hx, _⟩, hc⟩ ↦ ⟨hx, hc⟩, fun ⟨hx, hc⟩ ↦
    ⟨⟨hx, mem_seqSubformulas_iff.mpr ⟨x, φ.box, Or.inr hc, Formula.mem_subformulas_box_self φ⟩⟩,
      hc⟩⟩

/-- When $S$ is not initial and no $(\to\mathsf{L})$, $(\to\mathsf{R})$, or $(\Box 4\mathsf{L})$
rule is non-redundantly applicable, $S$ is saturated. -/
theorem isSaturated_of_no_candidates {S : TreeSequent Atm Lab} (hInit : ¬ S.IsInitial)
    (hImpL : ¬ S.impLCandidates.Nonempty) (hImpR : ¬ S.impRCandidates.Nonempty)
    (hBox4L : ¬ S.box4LCandidates.Nonempty) : S.IsSaturated := by
  refine ⟨fun x p ha hc ↦ hInit (Or.inl ⟨x, p, ha, hc⟩),
    fun x φ ha hc ↦ hInit (Or.inr (Or.inl ⟨x, φ, ha, hc⟩)),
    fun x hb ↦ hInit (Or.inr (Or.inr ⟨x, hb⟩)), ?_, ?_, ?_⟩
  · intro x φ ψ hmem; by_contra h; push Not at h
    exact hImpL ⟨(x, φ, ψ), mem_impLCandidates_iff.mpr ⟨hmem, h.1, h.2⟩⟩
  · intro x φ ψ hmem; by_contra h
    have h' : (x, φ) ∉ S.ant ∨ (x, ψ) ∉ S.con := by classical exact not_and_or.mp h
    exact hImpR ⟨(x, φ, ψ), mem_impRCandidates_iff.mpr ⟨hmem, h'⟩⟩
  · intro x y φ hrel hant; by_contra h
    have h' : (y, φ.box) ∉ S.ant ∨ (y, φ) ∉ S.ant := by classical exact not_and_or.mp h
    exact hBox4L ⟨(x, y, φ), mem_box4LCandidates_iff.mpr ⟨hant, hrel, h'⟩⟩

theorem leafBoxTargets_nonempty_of_isSaturated_not_isStable {S : TreeSequent Atm Lab}
    (hSat : S.IsSaturated) (hNoStab : ¬ S.IsStable) : S.leafBoxTargets.Nonempty := by
  by_contra hemp
  exact hNoStab ⟨hSat, fun x φ hx hcon ↦ hemp ⟨(x, φ), mem_leafBoxTargets_iff.mpr ⟨hx, hcon⟩⟩⟩

theorem seqSubformulas_insertAnt_eq {S : TreeSequent Atm Lab} {x : Lab} (hx : x ∈ S.labels)
    {φ : Formula Atm} (hφ : φ ∈ S.seqSubformulas) :
    (S.insertAnt x hx φ).seqSubformulas = S.seqSubformulas := by
  ext θ; simp only [mem_seqSubformulas_iff, ant_insertAnt, con_insertAnt, mem_insertForm_iff]
  refine ⟨fun ⟨u, χ, h, hθ⟩ ↦ ?_, fun ⟨u, χ, h, hθ⟩ ↦ ⟨u, χ, h.imp Or.inr id, hθ⟩⟩
  rcases h with (heq | ha) | hc
  · rw [(Prod.mk.inj heq).2] at hθ
    obtain ⟨v, ψ, hvψ, hφψ⟩ := mem_seqSubformulas_iff.mp hφ
    exact ⟨v, ψ, hvψ, Formula.mem_subformulas_trans hθ hφψ⟩
  · exact ⟨u, χ, Or.inl ha, hθ⟩
  · exact ⟨u, χ, Or.inr hc, hθ⟩

theorem seqSubformulas_insertCon_eq {S : TreeSequent Atm Lab} {x : Lab} (hx : x ∈ S.labels)
    {φ : Formula Atm} (hφ : φ ∈ S.seqSubformulas) :
    (S.insertCon x hx φ).seqSubformulas = S.seqSubformulas := by
  ext θ; simp only [mem_seqSubformulas_iff, ant_insertCon, con_insertCon, mem_insertForm_iff]
  refine ⟨fun ⟨u, χ, h, hθ⟩ ↦ ?_, fun ⟨u, χ, h, hθ⟩ ↦ ⟨u, χ, h.imp id Or.inr, hθ⟩⟩
  rcases h with ha | (heq | hc)
  · exact ⟨u, χ, Or.inl ha, hθ⟩
  · rw [(Prod.mk.inj heq).2] at hθ
    obtain ⟨v, ψ, hvψ, hφψ⟩ := mem_seqSubformulas_iff.mp hφ
    exact ⟨v, ψ, hvψ, Formula.mem_subformulas_trans hθ hφψ⟩
  · exact ⟨u, χ, Or.inr hc, hθ⟩

theorem seqSubformulas_extendBoxDB_eq {S : TreeSequent Atm Lab} {x y : Lab} (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) {φ : Formula Atm} (hcon : (x, φ.box) ∈ S.con) :
    (S.extendBoxDB x y hx hy φ).seqSubformulas = S.seqSubformulas := by
  have hbox : φ.box ∈ S.seqSubformulas := S.mem_seqSubformulas_of_mem_con hcon
  have hφ : φ ∈ S.seqSubformulas :=
    mem_seqSubformulas_iff.mpr ⟨x, φ.box, Or.inr hcon, Formula.mem_subformulas_box_self φ⟩
  have hEL : (S.extendLeaf x y hx hy).seqSubformulas = S.seqSubformulas := rfl
  rw [extendBoxDB, seqSubformulas_insertCon_eq, seqSubformulas_insertAnt_eq, hEL]
  · rwa [hEL]
  · rwa [seqSubformulas_insertAnt_eq _ (hEL ▸ hbox), hEL]

/-- Active ancestor $\Box$-subformulas reaching label $l$ along `S.rel`. -/
noncomputable def activeLeafBoxes (S : TreeSequent Atm Lab) (l : Lab) : Finset (Formula Atm) := by
  classical
  exact S.seqSubformulas.filter fun χ ↦
    (∃ ψ : Formula Atm, χ = ψ.box) ∧
      ∃ u ∈ S.labels, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ S.rel) u l ∧ (u, χ) ∈ S.ant

@[simp, grind =] theorem mem_activeLeafBoxes_iff {S : TreeSequent Atm Lab} {l : Lab}
    {χ : Formula Atm} :
    χ ∈ S.activeLeafBoxes l ↔
      χ ∈ S.seqSubformulas ∧ (∃ ψ : Formula Atm, χ = ψ.box) ∧
        ∃ u ∈ S.labels, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ S.rel) u l ∧ (u, χ) ∈ S.ant := by
  classical change χ ∈ S.seqSubformulas.filter _ ↔ _; simp

theorem card_activeLeafBoxes_le (S : TreeSequent Atm Lab) (l : Lab) :
    (S.activeLeafBoxes l).card ≤ S.seqSubformulas.card :=
  Finset.card_le_card fun _ hχ ↦ (mem_activeLeafBoxes_iff.mp hχ).1

theorem card_ant_le_labels_mul_seqSubformulas (S : TreeSequent Atm Lab) :
    S.ant.card ≤ S.labels.card * S.seqSubformulas.card := by
  classical
  have hsub : S.ant ⊆ S.labels ×ˢ S.seqSubformulas := fun ⟨u, χ⟩ h ↦
    Finset.mem_product.mpr ⟨S.mem_labels_of_mem_ant h, S.mem_seqSubformulas_of_mem_ant h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_product _ _).le

theorem card_con_le_labels_mul_seqSubformulas (S : TreeSequent Atm Lab) :
    S.con.card ≤ S.labels.card * S.seqSubformulas.card := by
  classical
  have hsub : S.con ⊆ S.labels ×ˢ S.seqSubformulas := fun ⟨u, χ⟩ h ↦
    Finset.mem_product.mpr ⟨S.mem_labels_of_mem_con h, S.mem_seqSubformulas_of_mem_con h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_product _ _).le

/-- Primary well-founded termination measure $\Phi_1(S)$ summing remaining inactive $\Box$-formulas
over all leaves of $S$. -/
noncomputable def termPhi1 (S : TreeSequent Atm Lab) : ℕ :=
  ∑ l ∈ S.leaves, (S.seqSubformulas.card - (S.activeLeafBoxes l).card)

/-- Secondary well-founded termination measure $\Phi_2(S)$ bounding remaining formula insertions at
fixed labels. -/
noncomputable def termPhi2 (S : TreeSequent Atm Lab) : ℕ :=
  2 * S.labels.card * S.seqSubformulas.card - (S.ant.card + S.con.card)

lemma termPhi2_def (S : TreeSequent Atm Lab) :
    S.termPhi2 = 2 * S.labels.card * S.seqSubformulas.card - (S.ant.card + S.con.card) := by rfl

private lemma termPhi_same_rel_lt {S S' : TreeSequent Atm Lab}
    (hseq : S'.seqSubformulas = S.seqSubformulas) (hrel : S'.rel = S.rel)
    (hlab : S'.labels = S.labels) (hant : S.ant ⊆ S'.ant)
    (hcard_lt : S.ant.card + S.con.card < S'.ant.card + S'.con.card) :
    Prod.Lex (· < ·) (· < ·) (S'.termPhi1, S'.termPhi2) (S.termPhi1, S.termPhi2) := by
  have hleaves : S'.leaves = S.leaves := by
    ext l; rw [mem_leaves_iff, mem_leaves_iff, isLeaf_iff, isLeaf_iff, hlab, hrel]
  have hphi1_le : S'.termPhi1 ≤ S.termPhi1 := by
    rw [termPhi1, termPhi1, hleaves, hseq]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hsub : S.activeLeafBoxes l ⊆ S'.activeLeafBoxes l := fun χ hχ ↦ by
      obtain ⟨h₁, hbox, u, hu, hwalk, huant⟩ := mem_activeLeafBoxes_iff.mp hχ
      exact mem_activeLeafBoxes_iff.mpr ⟨hseq ▸ h₁, hbox, u, hlab ▸ hu, hrel ▸ hwalk, hant huant⟩
    have := Finset.card_le_card hsub; omega
  rcases Nat.lt_or_eq_of_le hphi1_le with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; refine Prod.Lex.right _ ?_
    have h₁ := S'.card_ant_le_labels_mul_seqSubformulas
    have h₂ := S'.card_con_le_labels_mul_seqSubformulas
    have htwo : 2 * S'.labels.card * S'.seqSubformulas.card =
        S'.labels.card * S'.seqSubformulas.card + S'.labels.card * S'.seqSubformulas.card := by
      rw [Nat.two_mul, Nat.add_mul]
    have hbound : S'.ant.card + S'.con.card ≤ 2 * S'.labels.card * S'.seqSubformulas.card := by
      omega
    rw [termPhi2, termPhi2, hlab, hseq]; rw [hlab, hseq] at hbound; omega

private lemma reflTransGen_mono {T₁ T₂ : Finset (Lab × Lab)} (hsub : T₁ ⊆ T₂) {u v : Lab}
    (h : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₁) u v) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₂) u v := by
  induction h with | refl => exact .refl | tail _ e ih => exact ih.tail (hsub e)

/-- Crucial diagonal-formula strict growth: extending a saturated sequent $S$ at leaf $x$ for
$x : \Box \varphi \in \Delta$ strictly increases the number of active $\Box$-subformulas at the new
leaf $y$. -/
theorem card_activeLeafBoxes_extendBoxDB_gt {S : TreeSequent Atm Lab} (hSat : S.IsSaturated)
    {x y : Lab} {φ : Formula Atm} (hxLeaf : S.IsLeaf x) (hcon : (x, φ.box) ∈ S.con)
    (hy : y ∉ S.labels) :
    (S.activeLeafBoxes x).card + 1 ≤
      ((S.extendBoxDB x y hxLeaf.1 hy φ).activeLeafBoxes y).card := by
  classical
  let S' := S.extendBoxDB x y hxLeaf.1 hy φ
  have hseq : S'.seqSubformulas = S.seqSubformulas :=
    S.seqSubformulas_extendBoxDB_eq hxLeaf.1 hy hcon
  have hsub : S.activeLeafBoxes x ⊆ S'.activeLeafBoxes y := fun χ hχ ↦ by
    obtain ⟨h₁, hbox, u, hu, hwalk, huant⟩ := mem_activeLeafBoxes_iff.mp hχ
    exact mem_activeLeafBoxes_iff.mpr ⟨hseq ▸ h₁, hbox, u,
      (S.mem_labels_extendBoxDB_iff x y hxLeaf.1 hy φ).mpr (Or.inr hu),
      (reflTransGen_mono (subset_insertEdge x y S.rel) hwalk).tail
        (mem_insertEdge_iff.mpr (Or.inl rfl)),
      mem_insertForm_iff.mpr (Or.inr huant)⟩
  have hmem_new : φ.box ∈ S'.activeLeafBoxes y :=
    mem_activeLeafBoxes_iff.mpr ⟨hseq ▸ S.mem_seqSubformulas_of_mem_con hcon, ⟨φ, rfl⟩,
      y, (S.mem_labels_extendBoxDB_iff x y hxLeaf.1 hy φ).mpr (Or.inl rfl), .refl,
      mem_insertForm_iff.mpr (Or.inl rfl)⟩
  have hnot_old : φ.box ∉ S.activeLeafBoxes x := fun hold ↦ by
    obtain ⟨-, -, u, -, hwalk, huant⟩ := mem_activeLeafBoxes_iff.mp hold
    exact hSat.2.1 x φ (hSat.box_reflTransGen hwalk huant) hcon
  have hcard := Finset.card_le_card (Finset.insert_subset hmem_new hsub)
  rwa [Finset.card_insert_of_notMem hnot_old] at hcard

theorem termPhi1_extendBoxDB_lt {S : TreeSequent Atm Lab} (hSat : S.IsSaturated)
    {x y : Lab} {φ : Formula Atm} (hxLeaf : S.IsLeaf x) (hcon : (x, φ.box) ∈ S.con)
    (hy : y ∉ S.labels) :
    (S.extendBoxDB x y hxLeaf.1 hy φ).termPhi1 < S.termPhi1 := by
  classical
  set S' := S.extendBoxDB x y hxLeaf.1 hy φ
  have hseq : S'.seqSubformulas = S.seqSubformulas :=
    S.seqSubformulas_extendBoxDB_eq hxLeaf.1 hy hcon
  have hx_mem : x ∈ S.leaves := mem_leaves_iff.mpr hxLeaf
  have hy_notMem : y ∉ S.leaves.erase x := fun h ↦
    hy (mem_leaves_iff.mp (Finset.mem_of_mem_erase h)).1
  have hleaves_eq : S'.leaves = insert y (S.leaves.erase x) := by
    ext z; rw [mem_leaves_iff, S.isLeaf_extendBoxDB_iff x y hxLeaf hy φ, Finset.mem_insert,
      Finset.mem_erase, mem_leaves_iff, and_comm]
  have hsum_S' : S'.termPhi1 =
      (S.seqSubformulas.card - (S'.activeLeafBoxes y).card) +
        ∑ l ∈ S.leaves.erase x, (S.seqSubformulas.card - (S'.activeLeafBoxes l).card) := by
    rw [termPhi1, hleaves_eq, hseq, Finset.sum_insert hy_notMem]
  have hsum_S : S.termPhi1 =
      (S.seqSubformulas.card - (S.activeLeafBoxes x).card) +
        ∑ l ∈ S.leaves.erase x, (S.seqSubformulas.card - (S.activeLeafBoxes l).card) := by
    rw [termPhi1, ← Finset.add_sum_erase _ _ hx_mem]
  have hrest_le :
      (∑ l ∈ S.leaves.erase x, (S.seqSubformulas.card - (S'.activeLeafBoxes l).card)) ≤
        ∑ l ∈ S.leaves.erase x, (S.seqSubformulas.card - (S.activeLeafBoxes l).card) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hsub : S.activeLeafBoxes l ⊆ S'.activeLeafBoxes l := fun χ hχ ↦ by
      obtain ⟨h₁, hbox, u, hu, hwalk, huant⟩ := mem_activeLeafBoxes_iff.mp hχ
      exact mem_activeLeafBoxes_iff.mpr ⟨hseq ▸ h₁, hbox, u,
        (S.mem_labels_extendBoxDB_iff x y hxLeaf.1 hy φ).mpr (Or.inr hu),
        reflTransGen_mono (subset_insertEdge x y S.rel) hwalk,
        mem_insertForm_iff.mpr (Or.inr huant)⟩
    have := Finset.card_le_card hsub; omega
  have hstrict : (S.activeLeafBoxes x).card + 1 ≤ (S'.activeLeafBoxes y).card :=
    card_activeLeafBoxes_extendBoxDB_gt hSat hxLeaf hcon hy
  have hbound_y : (S'.activeLeafBoxes y).card ≤ S.seqSubformulas.card :=
    hseq ▸ S'.card_activeLeafBoxes_le y
  rw [hsum_S', hsum_S]; omega

theorem term_impL_left {S : TreeSequent Atm Lab} {c : Lab × Formula Atm × Formula Atm}
    (hc : c ∈ S.impLCandidates) :
    let hmem := (mem_impLCandidates_iff.mp hc).1
    let S₁ := S.insertAnt c.1 (S.mem_labels_of_mem_ant hmem) c.2.2
    Prod.Lex (· < ·) (· < ·) (S₁.termPhi1, S₁.termPhi2) (S.termPhi1, S.termPhi2) := by
  classical
  obtain ⟨hmem, hψ, -⟩ := mem_impLCandidates_iff.mp hc
  have hx := S.mem_labels_of_mem_ant hmem
  have hsub : c.2.2 ∈ S.seqSubformulas := mem_seqSubformulas_iff.mpr
    ⟨c.1, c.2.1.imp c.2.2, Or.inl hmem, Formula.right_mem_subformulas_imp _ _⟩
  refine termPhi_same_rel_lt (S.seqSubformulas_insertAnt_eq hx hsub) rfl
    (S.labels_insertAnt c.1 hx c.2.2) (fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h)) ?_
  have hcard : ((S.insertAnt c.1 hx c.2.2).ant).card = S.ant.card + 1 :=
    Finset.card_insert_of_notMem hψ
  change S.ant.card + S.con.card < (S.insertAnt c.1 hx c.2.2).ant.card + S.con.card; omega

theorem term_impL_right {S : TreeSequent Atm Lab} {c : Lab × Formula Atm × Formula Atm}
    (hc : c ∈ S.impLCandidates) :
    let hmem := (mem_impLCandidates_iff.mp hc).1
    let S₂ := S.insertCon c.1 (S.mem_labels_of_mem_ant hmem) c.2.1
    Prod.Lex (· < ·) (· < ·) (S₂.termPhi1, S₂.termPhi2) (S.termPhi1, S.termPhi2) := by
  classical
  obtain ⟨hmem, -, hφ⟩ := mem_impLCandidates_iff.mp hc
  have hx := S.mem_labels_of_mem_ant hmem
  have hsub : c.2.1 ∈ S.seqSubformulas := mem_seqSubformulas_iff.mpr
    ⟨c.1, c.2.1.imp c.2.2, Or.inl hmem, Formula.left_mem_subformulas_imp _ _⟩
  refine termPhi_same_rel_lt (S.seqSubformulas_insertCon_eq hx hsub) rfl
    (S.labels_insertCon c.1 hx c.2.1) (Finset.Subset.refl _) ?_
  have hcard : ((S.insertCon c.1 hx c.2.1).con).card = S.con.card + 1 :=
    Finset.card_insert_of_notMem hφ
  change S.ant.card + S.con.card < S.ant.card + (S.insertCon c.1 hx c.2.1).con.card; omega

theorem term_impR {S : TreeSequent Atm Lab} {c : Lab × Formula Atm × Formula Atm}
    (hc : c ∈ S.impRCandidates) :
    let hmem := (mem_impRCandidates_iff.mp hc).1
    let hx := S.mem_labels_of_mem_con hmem
    let S' := (S.insertAnt c.1 hx c.2.1).insertCon c.1
      (by rw [labels_insertAnt]; exact hx) c.2.2
    Prod.Lex (· < ·) (· < ·) (S'.termPhi1, S'.termPhi2) (S.termPhi1, S.termPhi2) := by
  classical
  obtain ⟨hmem, hcond⟩ := mem_impRCandidates_iff.mp hc
  have hx := S.mem_labels_of_mem_con hmem
  set S₁ := S.insertAnt c.1 hx c.2.1
  set S₂ := S₁.insertCon c.1 (by rw [labels_insertAnt]; exact hx) c.2.2
  have hφ_sub : c.2.1 ∈ S.seqSubformulas := mem_seqSubformulas_iff.mpr
    ⟨c.1, c.2.1.imp c.2.2, Or.inr hmem, Formula.left_mem_subformulas_imp _ _⟩
  have hseq₁ : S₁.seqSubformulas = S.seqSubformulas := S.seqSubformulas_insertAnt_eq hx hφ_sub
  have hψ_sub : c.2.2 ∈ S₁.seqSubformulas := hseq₁.symm ▸ mem_seqSubformulas_iff.mpr
    ⟨c.1, c.2.1.imp c.2.2, Or.inr hmem, Formula.right_mem_subformulas_imp _ _⟩
  refine termPhi_same_rel_lt ((S₁.seqSubformulas_insertCon_eq _ hψ_sub).trans hseq₁) rfl
    (by rw [S₁.labels_insertCon, S.labels_insertAnt])
    (fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h)) ?_
  change S.ant.card + S.con.card < S₂.ant.card + S₂.con.card
  have hant_le := Finset.card_le_card (show S.ant ⊆ S₂.ant from
    fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h))
  have hcon_le := Finset.card_le_card (show S.con ⊆ S₂.con from
    fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h))
  rcases hcond with hφ | hψ
  · have : S₂.ant.card = S.ant.card + 1 := Finset.card_insert_of_notMem hφ; omega
  · have : S₂.con.card = S.con.card + 1 := Finset.card_insert_of_notMem hψ; omega

theorem term_box4L {S : TreeSequent Atm Lab} {c : Lab × Lab × Formula Atm}
    (hc : c ∈ S.box4LCandidates) :
    let hrel := (mem_box4LCandidates_iff.mp hc).2.1
    let hy := S.snd_mem_labels_of_mem_rel hrel
    let S' := (S.insertAnt c.2.1 hy c.2.2.box).insertAnt c.2.1
      (by rw [labels_insertAnt]; exact hy) c.2.2
    Prod.Lex (· < ·) (· < ·) (S'.termPhi1, S'.termPhi2) (S.termPhi1, S.termPhi2) := by
  classical
  obtain ⟨hant, hrel, hcond⟩ := mem_box4LCandidates_iff.mp hc
  have hy := S.snd_mem_labels_of_mem_rel hrel
  set S₁ := S.insertAnt c.2.1 hy c.2.2.box
  set S₂ := S₁.insertAnt c.2.1 (by rw [labels_insertAnt]; exact hy) c.2.2
  have hseq₁ : S₁.seqSubformulas = S.seqSubformulas :=
    S.seqSubformulas_insertAnt_eq hy (S.mem_seqSubformulas_of_mem_ant hant)
  have hφ_sub : c.2.2 ∈ S₁.seqSubformulas := hseq₁.symm ▸ mem_seqSubformulas_iff.mpr
    ⟨c.1, c.2.2.box, Or.inl hant, Formula.mem_subformulas_box_self _⟩
  refine termPhi_same_rel_lt ((S₁.seqSubformulas_insertAnt_eq _ hφ_sub).trans hseq₁) rfl
    (by rw [S₁.labels_insertAnt, S.labels_insertAnt])
    (fun _ h ↦ mem_insertForm_iff.mpr (Or.inr (mem_insertForm_iff.mpr (Or.inr h)))) ?_
  change S.ant.card + S.con.card < S₂.ant.card + S₂.con.card
  have hle₁ := Finset.card_le_card (show S.ant ⊆ S₁.ant from
    fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h))
  have hle₂ := Finset.card_le_card (show S₁.ant ⊆ S₂.ant from
    fun _ h ↦ mem_insertForm_iff.mpr (Or.inr h))
  have hcon_eq : S₂.con = S.con := rfl
  rcases hcond with hbox_not | hφ_not
  · have : S₁.ant.card = S.ant.card + 1 := Finset.card_insert_of_notMem hbox_not
    rw [hcon_eq]; omega
  · by_cases hφ_S₁ : (c.2.1, c.2.2) ∈ S₁.ant
    · rcases mem_insertForm_iff.mp hφ_S₁ with heq | hm
      · have := congrArg Formula.symbolLength (Prod.mk.inj heq).2; simp at this
      · exact False.elim (hφ_not hm)
    · have : S₂.ant.card = S₁.ant.card + 1 := Finset.card_insert_of_notMem hφ_S₁
      rw [hcon_eq]; omega

end TreeSequent

/-- Pairs each element of a list with a pairwise-distinct fresh label outside `avoid`. -/
noncomputable def assignFreshLabels {Lab : Type v} [Infinite Lab] {α : Type*} :
    List α → Finset Lab → List (α × Lab) × Finset Lab
  | [], avoid => ([], avoid)
  | a :: as, avoid => by
      classical
      let y := (Infinite.exists_notMem_finset avoid).choose
      let r := assignFreshLabels as (insert y avoid)
      exact ((a, y) :: r.1, r.2)

theorem assignFreshLabels_mem {Lab : Type v} [Infinite Lab] {α : Type*} :
    ∀ (as : List α) (avoid : Finset Lab) {a : α} {y : Lab},
      (a, y) ∈ (assignFreshLabels as avoid).1 → a ∈ as ∧ y ∉ avoid
  | [], _, _, _, h => by simp [assignFreshLabels] at h
  | b :: bs, avoid, a, y, h => by
      classical
      let z := (Infinite.exists_notMem_finset avoid).choose
      have hz : z ∉ avoid := (Infinite.exists_notMem_finset avoid).choose_spec
      change (a, y) ∈ (b, z) :: (assignFreshLabels bs (insert z avoid)).1 at h
      rcases List.mem_cons.mp h with heq | htl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨List.mem_cons_self, hz⟩
      · obtain ⟨hmem, hy⟩ := assignFreshLabels_mem bs (insert z avoid) htl
        exact ⟨List.mem_cons_of_mem _ hmem, fun hya ↦ hy (Finset.mem_insert_of_mem hya)⟩

theorem assignFreshLabels_complete {Lab : Type v} [Infinite Lab] {α : Type*} :
    ∀ (as : List α) (avoid : Finset Lab) {a : α},
      a ∈ as → ∃ y : Lab, (a, y) ∈ (assignFreshLabels as avoid).1
  | [], _, _, h => by simp at h
  | b :: bs, avoid, a, h => by
      classical
      let z := (Infinite.exists_notMem_finset avoid).choose
      change ∃ y, (a, y) ∈ (b, z) :: (assignFreshLabels bs (insert z avoid)).1
      rcases List.mem_cons.mp h with rfl | htl
      · exact ⟨z, List.mem_cons_self⟩
      · obtain ⟨y, hy⟩ := assignFreshLabels_complete bs (insert z avoid) htl
        exact ⟨y, List.mem_cons_of_mem _ hy⟩

/-- Terminating linearized depth-first proof-search procedure $\mathsf{prove}(S)$. -/
noncomputable def prove {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) : Bool := by
  classical
  exact
    if hInit : S.IsInitial then true
    else if hStab : S.IsStable then false
    else if hImpL : S.impLCandidates.Nonempty then
      let c := hImpL.choose
      have hmem := (TreeSequent.mem_impLCandidates_iff.mp hImpL.choose_spec).1
      let hx := S.mem_labels_of_mem_ant hmem
      prove (S.insertAnt c.1 hx c.2.2) && prove (S.insertCon c.1 hx c.2.1)
    else if hImpR : S.impRCandidates.Nonempty then
      let c := hImpR.choose
      have hmem := (TreeSequent.mem_impRCandidates_iff.mp hImpR.choose_spec).1
      let hx := S.mem_labels_of_mem_con hmem
      prove ((S.insertAnt c.1 hx c.2.1).insertCon c.1
        ((S.labels_insertAnt c.1 hx c.2.1).symm ▸ hx) c.2.2)
    else if hBox4L : S.box4LCandidates.Nonempty then
      let c := hBox4L.choose
      have hrel := (TreeSequent.mem_box4LCandidates_iff.mp hBox4L.choose_spec).2.1
      let hy := S.snd_mem_labels_of_mem_rel hrel
      prove ((S.insertAnt c.2.1 hy c.2.2.box).insertAnt c.2.1
        ((S.labels_insertAnt c.2.1 hy c.2.2.box).symm ▸ hy) c.2.2)
    else
      let tagged := (assignFreshLabels S.leafBoxTargets.attach.toList S.labels).1
      tagged.attach.any fun ⟨⟨⟨⟨x, φ⟩, hmem⟩, y⟩, htag⟩ ↦
        have hxLeaf : S.IsLeaf x := (TreeSequent.mem_leafBoxTargets_iff.mp hmem).1
        have hy : y ∉ S.labels := (assignFreshLabels_mem _ _ htag).2
        prove (S.extendBoxDB x y hxLeaf.1 hy φ)
termination_by (S.termPhi1, S.termPhi2)
decreasing_by
  · exact TreeSequent.term_impL_left hImpL.choose_spec
  · exact TreeSequent.term_impL_right hImpL.choose_spec
  · exact TreeSequent.term_impR hImpR.choose_spec
  · exact TreeSequent.term_box4L hBox4L.choose_spec
  · exact Prod.Lex.left _ _ (TreeSequent.termPhi1_extendBoxDB_lt
      (TreeSequent.isSaturated_of_no_candidates hInit hImpL hImpR hBox4L)
      (TreeSequent.mem_leafBoxTargets_iff.mp hmem).1
      (TreeSequent.mem_leafBoxTargets_iff.mp hmem).2
      (assignFreshLabels_mem _ _ htag).2)

/-- Cumulative inductive provability predicate corresponding to successful executions of
$\mathsf{prove}$. -/
inductive CanProve {Atm : Type u} {Lab : Type v} : TreeSequent Atm Lab → Prop
  | init {S : TreeSequent Atm Lab} (h : S.IsInitial) : CanProve S
  | impL {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
      (hmem : (x, φ.imp ψ) ∈ S.ant)
      (h₁ : CanProve (S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ))
      (h₂ : CanProve (S.insertCon x (S.mem_labels_of_mem_ant hmem) φ)) : CanProve S
  | impR {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
      (hmem : (x, φ.imp ψ) ∈ S.con)
      (h : CanProve ((S.insertAnt x (S.mem_labels_of_mem_con hmem) φ).insertCon x
        (by rw [TreeSequent.labels_insertAnt]; exact S.mem_labels_of_mem_con hmem) ψ)) : CanProve S
  | box4L {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
      (hant : (x, φ.box) ∈ S.ant) (hrel : (x, y) ∈ S.rel)
      (h : CanProve ((S.insertAnt y (S.snd_mem_labels_of_mem_rel hrel) φ.box).insertAnt y
        (by rw [TreeSequent.labels_insertAnt]; exact S.snd_mem_labels_of_mem_rel hrel) φ)) :
      CanProve S
  | boxDB {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
      (hxLeaf : S.IsLeaf x) (hcon : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels)
      (h : CanProve (S.extendBoxDB x y hxLeaf.1 hy φ)) : CanProve S

namespace CanProve

variable {Atm : Type u} {Lab : Type v}

/-- Formula-weakening admissibility on fixed relational trees in `CanProve`. -/
theorem mono_ant_con {S₁ S₂ : TreeSequent Atm Lab} (h : CanProve S₁) (hrel : S₁.rel = S₂.rel)
    (hant : S₁.ant ⊆ S₂.ant) (hcon : S₁.con ⊆ S₂.con) : CanProve S₂ := by
  induction h generalizing S₂ with
  | init hInit =>
      refine .init ?_
      rcases hInit with ⟨x, p, ha, hc⟩ | ⟨x, φ, ha, hc⟩ | ⟨x, hb⟩
      · exact Or.inl ⟨x, p, hant ha, hcon hc⟩
      · exact Or.inr (Or.inl ⟨x, φ, hant ha, hcon hc⟩)
      · exact Or.inr (Or.inr ⟨x, hant hb⟩)
  | impL hmem _ _ ih₁ ih₂ =>
      exact .impL (hant hmem)
        (ih₁ hrel (fun _ hp ↦ (mem_insertForm_iff.mp hp).elim
          (fun h ↦ mem_insertForm_iff.mpr (Or.inl h))
          (fun hm ↦ mem_insertForm_iff.mpr (Or.inr (hant hm)))) hcon)
        (ih₂ hrel hant (fun _ hp ↦ (mem_insertForm_iff.mp hp).elim
          (fun h ↦ mem_insertForm_iff.mpr (Or.inl h))
          (fun hm ↦ mem_insertForm_iff.mpr (Or.inr (hcon hm)))))
  | impR hmem _ ih =>
      exact .impR (hcon hmem) (ih hrel
        (fun _ hp ↦ (mem_insertForm_iff.mp hp).elim
          (fun h ↦ mem_insertForm_iff.mpr (Or.inl h))
          (fun hm ↦ mem_insertForm_iff.mpr (Or.inr (hant hm))))
        (fun _ hp ↦ (mem_insertForm_iff.mp hp).elim
          (fun h ↦ mem_insertForm_iff.mpr (Or.inl h))
          (fun hm ↦ mem_insertForm_iff.mpr (Or.inr (hcon hm)))))
  | box4L ha hr _ ih =>
      refine .box4L (hant ha) (hrel ▸ hr) (ih hrel ?_ hcon)
      intro _ hp
      rcases mem_insertForm_iff.mp hp with rfl | hm
      · exact mem_insertForm_iff.mpr (Or.inl rfl)
      · rcases mem_insertForm_iff.mp hm with rfl | hm'
        · exact mem_insertForm_iff.mpr (Or.inr (mem_insertForm_iff.mpr (Or.inl rfl)))
        · exact mem_insertForm_iff.mpr (Or.inr (mem_insertForm_iff.mpr (Or.inr (hant hm'))))
  | @boxDB S₀ x y φ hxLeaf hc hy _ ih =>
      have hlab := TreeSequent.labels_eq_of_rel_eq_of_subset hrel hant hcon
      exact .boxDB ⟨hlab ▸ hxLeaf.1, fun z hz ↦ hxLeaf.2 z (hrel.symm ▸ hz)⟩ (hcon hc)
        (hlab ▸ hy) (ih (by simp [hrel])
          (fun _ hp ↦ (mem_insertForm_iff.mp hp).elim
            (fun h ↦ mem_insertForm_iff.mpr (Or.inl h))
            (fun hm ↦ mem_insertForm_iff.mpr (Or.inr (hant hm))))
          (fun _ hp ↦ (mem_insertForm_iff.mp hp).elim
            (fun h ↦ mem_insertForm_iff.mpr (Or.inl h))
            (fun hm ↦ mem_insertForm_iff.mpr (Or.inr (hcon hm)))))

/-- Relabeling invariance of `CanProve`. -/
theorem mapLabels {Lab' : Type*} {S : TreeSequent Atm Lab} (σ : Lab ≃ Lab') (h : CanProve S) :
    CanProve (S.mapLabels σ) := by
  induction h with
  | @init S₀ hInit => exact .init ((S₀.isInitial_mapLabels_iff σ).mpr hInit)
  | @impL S₀ x φ ψ hmem _ _ ih₁ ih₂ =>
      have hx := S₀.mem_labels_of_mem_ant hmem
      rw [S₀.mapLabels_insertAnt σ x hx ψ] at ih₁
      rw [S₀.mapLabels_insertCon σ x hx φ] at ih₂
      exact .impL (by simpa using hmem) ih₁ ih₂
  | @impR S₀ x φ ψ hmem _ ih =>
      have hx := S₀.mem_labels_of_mem_con hmem
      rw [(S₀.insertAnt x hx φ).mapLabels_insertCon σ x
        (by rw [TreeSequent.labels_insertAnt]; exact hx) ψ] at ih
      simp only [S₀.mapLabels_insertAnt σ x hx φ] at ih
      exact .impR (by simpa using hmem) ih
  | @box4L S₀ x y φ hant hrel _ ih =>
      have hy := S₀.snd_mem_labels_of_mem_rel hrel
      have hant' : (σ x, φ.box) ∈ (S₀.mapLabels σ).ant := by simpa using hant
      have hrel' : (σ x, σ y) ∈ (S₀.mapLabels σ).rel := by simpa using hrel
      rw [(S₀.insertAnt y hy φ.box).mapLabels_insertAnt σ y
        (by rw [TreeSequent.labels_insertAnt]; exact hy) φ] at ih
      simp only [S₀.mapLabels_insertAnt σ y hy φ.box] at ih
      exact .box4L hant' hrel' ih
  | @boxDB S₀ x y φ hxLeaf hcon hy _ ih =>
      have hxLeaf' : (S₀.mapLabels σ).IsLeaf (σ x) := (S₀.isLeaf_mapLabels_iff σ).mpr hxLeaf
      have hy' : σ y ∉ (S₀.mapLabels σ).labels := by
        rw [TreeSequent.mem_labels_mapLabels_iff, σ.symm_apply_apply]; exact hy
      rw [S₀.mapLabels_extendBoxDB σ x y hxLeaf.1 hy φ] at ih
      exact .boxDB hxLeaf' (by simpa using hcon) hy' ih

@[simp, grind =] theorem mapLabels_iff {Lab' : Type*} (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    CanProve (S.mapLabels σ) ↔ CanProve S :=
  ⟨fun h ↦ S.mapLabels_symm_mapLabels σ ▸ h.mapLabels σ.symm, fun h ↦ h.mapLabels σ⟩

/-- Fresh-label alpha-equivalence for `extendBoxDB` in `CanProve`. -/
theorem extendBoxDB_of_notMem {S : TreeSequent Atm Lab} {x y₁ y₂ : Lab} {φ : Formula Atm}
    (hx : x ∈ S.labels) (hy₁ : y₁ ∉ S.labels) (hy₂ : y₂ ∉ S.labels)
    (h : CanProve (S.extendBoxDB x y₁ hx hy₁ φ)) :
    CanProve (S.extendBoxDB x y₂ hx hy₂ φ) := by
  classical
  set σ : Lab ≃ Lab := Equiv.swap y₁ y₂
  have hfix : ∀ z ∈ S.labels, σ z = z := fun z hz ↦
    Equiv.swap_apply_of_ne_of_ne (fun h₁ ↦ hy₁ (h₁ ▸ hz)) (fun h₂ ↦ hy₂ (h₂ ▸ hz))
  have hS : S.mapLabels σ = S := S.mapLabels_eq_self_of_eqOn σ hfix
  have h' := h.mapLabels σ
  rw [S.mapLabels_extendBoxDB σ x y₁ hx hy₁ φ] at h'
  have hyσ : σ y₁ = y₂ := Equiv.swap_apply_left y₁ y₂
  have heq : (S.mapLabels σ).extendBoxDB (σ x) (σ y₁)
      (by rw [TreeSequent.mem_labels_mapLabels_iff]; simpa using hx)
      (by rw [TreeSequent.mem_labels_mapLabels_iff]; simpa using hy₁) φ =
      S.extendBoxDB x y₂ hx hy₂ φ := by
    ext ⟨a, b⟩ <;> simp [hS, hfix x hx, hyσ]
  rwa [heq] at h'

/-- Invertibility of $(\to\mathsf{L})$ in `CanProve`. -/
theorem impL_iff {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (hmem : (x, φ.imp ψ) ∈ S.ant) :
    CanProve S ↔
      CanProve (S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ) ∧
        CanProve (S.insertCon x (S.mem_labels_of_mem_ant hmem) φ) :=
  ⟨fun h ↦ ⟨h.mono_ant_con rfl (fun _ hp ↦ mem_insertForm_iff.mpr (Or.inr hp))
      (Finset.Subset.refl _),
    h.mono_ant_con rfl (Finset.Subset.refl _)
      (fun _ hp ↦ mem_insertForm_iff.mpr (Or.inr hp))⟩,
    fun ⟨h₁, h₂⟩ ↦ .impL hmem h₁ h₂⟩

/-- Invertibility of $(\to\mathsf{R})$ in `CanProve`. -/
theorem impR_iff {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (hmem : (x, φ.imp ψ) ∈ S.con) :
    CanProve S ↔
      CanProve ((S.insertAnt x (S.mem_labels_of_mem_con hmem) φ).insertCon x
        (by rw [TreeSequent.labels_insertAnt]; exact S.mem_labels_of_mem_con hmem) ψ) :=
  ⟨fun h ↦ h.mono_ant_con rfl (fun _ hp ↦ mem_insertForm_iff.mpr (Or.inr hp))
      (fun _ hp ↦ mem_insertForm_iff.mpr (Or.inr hp)), .impR hmem⟩

/-- Invertibility of $(\Box 4\mathsf{L})$ in `CanProve`. -/
theorem box4L_iff {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hant : (x, φ.box) ∈ S.ant) (hrel : (x, y) ∈ S.rel) :
    CanProve S ↔
      CanProve ((S.insertAnt y (S.snd_mem_labels_of_mem_rel hrel) φ.box).insertAnt y
        (by rw [TreeSequent.labels_insertAnt]; exact S.snd_mem_labels_of_mem_rel hrel) φ) :=
  ⟨fun h ↦ h.mono_ant_con rfl
      (fun _ hp ↦ mem_insertForm_iff.mpr (Or.inr (mem_insertForm_iff.mpr (Or.inr hp))))
      (Finset.Subset.refl _), .box4L hant hrel⟩

/-- Characterization of `CanProve` on saturated sequents: provable iff some leaf $\Box$-formula
unpacks to a provable `extendBoxDB` premise for all fresh labels. -/
theorem iff_exists_boxDB_of_isSaturated_exists {S : TreeSequent Atm Lab} (hSat : S.IsSaturated) :
    CanProve S ↔
      ∃ (x : Lab) (φ : Formula Atm) (hx : S.IsLeaf x),
        (x, φ.box) ∈ S.con ∧
          (∃ (y : Lab) (hy : y ∉ S.labels), CanProve (S.extendBoxDB x y hx.1 hy φ)) ∧
          (∀ (y : Lab) (hy : y ∉ S.labels), CanProve (S.extendBoxDB x y hx.1 hy φ)) := by
  refine ⟨fun h ↦ ?_, fun ⟨x, φ, hx, hcon, ⟨y, hy, hyP⟩, _⟩ ↦ .boxDB hx hcon hy hyP⟩
  induction h with
  | init hInit => exact False.elim (hSat.not_isInitial hInit)
  | @impL S' x φ ψ hmem _ _ ih₁ ih₂ =>
      rcases hSat.2.2.2.1 x φ ψ hmem with hψ | hφ
      · have heq : S'.insertAnt x (S'.mem_labels_of_mem_ant hmem) ψ = S' := by
          ext p; · rfl
          · simp only [TreeSequent.ant_insertAnt, mem_insertForm_iff]; grind
          · rfl
        exact heq ▸ ih₁ (heq.symm ▸ hSat)
      · have heq : S'.insertCon x (S'.mem_labels_of_mem_ant hmem) φ = S' := by
          ext p; · rfl
          · rfl
          · simp only [TreeSequent.con_insertCon, mem_insertForm_iff]; grind
        exact heq ▸ ih₂ (heq.symm ▸ hSat)
  | @impR S' x φ ψ hmem _ ih =>
      obtain ⟨hφ, hψ⟩ := hSat.2.2.2.2.1 x φ ψ hmem
      have heq : (S'.insertAnt x (S'.mem_labels_of_mem_con hmem) φ).insertCon x
          (by rw [TreeSequent.labels_insertAnt]; exact S'.mem_labels_of_mem_con hmem) ψ = S' := by
        ext p; · rfl
        · simp only [TreeSequent.ant_insertAnt, TreeSequent.ant_insertCon, mem_insertForm_iff]
          grind
        · simp only [TreeSequent.con_insertAnt, TreeSequent.con_insertCon, mem_insertForm_iff]
          grind
      exact heq ▸ ih (heq.symm ▸ hSat)
  | @box4L S' x y φ hant hrel _ ih =>
      obtain ⟨h₁, h₂⟩ := hSat.2.2.2.2.2 x y φ hrel hant
      have heq : (S'.insertAnt y (S'.snd_mem_labels_of_mem_rel hrel) φ.box).insertAnt y
          (by rw [TreeSequent.labels_insertAnt]
              exact S'.snd_mem_labels_of_mem_rel hrel) φ = S' := by
        ext p; · rfl
        · simp only [TreeSequent.ant_insertAnt, mem_insertForm_iff]; grind
        · rfl
      exact heq ▸ ih (heq.symm ▸ hSat)
  | @boxDB S' x y φ hxLeaf hcon hy h' _ =>
      exact ⟨x, φ, hxLeaf, hcon, ⟨y, hy, h'⟩,
        fun y' hy' ↦ h'.extendBoxDB_of_notMem hxLeaf.1 hy hy'⟩

theorem iff_exists_boxDB_of_isSaturated [Infinite Lab] {S : TreeSequent Atm Lab}
    (hSat : S.IsSaturated) :
    CanProve S ↔
      ∃ (x : Lab) (φ : Formula Atm) (hx : S.IsLeaf x),
        (x, φ.box) ∈ S.con ∧
          ∀ (y : Lab) (hy : y ∉ S.labels), CanProve (S.extendBoxDB x y hx.1 hy φ) := by
  rw [iff_exists_boxDB_of_isSaturated_exists hSat]
  refine ⟨fun ⟨x, φ, hx, hcon, _, hall⟩ ↦ ⟨x, φ, hx, hcon, hall⟩,
    fun ⟨x, φ, hx, hcon, hall⟩ ↦ ⟨x, φ, hx, hcon, ?_, hall⟩⟩
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S.labels
  exact ⟨y, hy, hall y hy⟩

/-- No stable sequent is provable in `CanProve`. -/
theorem not_of_isStable {S : TreeSequent Atm Lab} (hStab : S.IsStable) : ¬ CanProve S := fun h ↦ by
  obtain ⟨x, φ, hx, hcon, -⟩ := (iff_exists_boxDB_of_isSaturated_exists hStab.1).mp h
  exact hStab.2 x φ hx hcon

end CanProve

/-- Non-deterministic relational execution trace of $\mathsf{prove}$ under arbitrary tie-breaking
choice of applicable formulas and arbitrary fresh labels. -/
inductive EvalProve {Atm : Type u} {Lab : Type v} : TreeSequent Atm Lab → Bool → Prop
  | init {S : TreeSequent Atm Lab} (h : S.IsInitial) : EvalProve S true
  | stable {S : TreeSequent Atm Lab} (h : S.IsStable) : EvalProve S false
  | impL {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm} {b₁ b₂ : Bool}
      (hNoInit : ¬ S.IsInitial) (hNoStab : ¬ S.IsStable)
      (hmem : (x, φ.imp ψ) ∈ S.ant) (hψ : (x, ψ) ∉ S.ant) (hφ : (x, φ) ∉ S.con)
      (h₁ : EvalProve (S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ) b₁)
      (h₂ : EvalProve (S.insertCon x (S.mem_labels_of_mem_ant hmem) φ) b₂) :
      EvalProve S (b₁ && b₂)
  | impL_short {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
      (hNoInit : ¬ S.IsInitial) (hNoStab : ¬ S.IsStable)
      (hmem : (x, φ.imp ψ) ∈ S.ant) (hψ : (x, ψ) ∉ S.ant) (hφ : (x, φ) ∉ S.con)
      (h₁ : EvalProve (S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ) false) :
      EvalProve S false
  | impR {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm} {b : Bool}
      (hNoInit : ¬ S.IsInitial) (hNoStab : ¬ S.IsStable)
      (hmem : (x, φ.imp ψ) ∈ S.con) (hcond : (x, φ) ∉ S.ant ∨ (x, ψ) ∉ S.con)
      (h : EvalProve ((S.insertAnt x (S.mem_labels_of_mem_con hmem) φ).insertCon x
        (by rw [TreeSequent.labels_insertAnt]; exact S.mem_labels_of_mem_con hmem) ψ) b) :
      EvalProve S b
  | box4L {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm} {b : Bool}
      (hNoInit : ¬ S.IsInitial) (hNoStab : ¬ S.IsStable)
      (hant : (x, φ.box) ∈ S.ant) (hrel : (x, y) ∈ S.rel)
      (hcond : (y, φ.box) ∉ S.ant ∨ (y, φ) ∉ S.ant)
      (h : EvalProve ((S.insertAnt y (S.snd_mem_labels_of_mem_rel hrel) φ.box).insertAnt y
        (by rw [TreeSequent.labels_insertAnt]; exact S.snd_mem_labels_of_mem_rel hrel) φ) b) :
      EvalProve S b
  | boxDB {S : TreeSequent Atm Lab} (branches : List (Lab × Formula Atm × Lab × Bool))
      (hSat : S.IsSaturated) (hNoStab : ¬ S.IsStable)
      (hComplete : ∀ (x : Lab) (φ : Formula Atm),
        S.IsLeaf x → (x, φ.box) ∈ S.con → ∃ y b, (x, φ, y, b) ∈ branches)
      (hValid : ∀ x φ y b, (x, φ, y, b) ∈ branches →
        S.IsLeaf x ∧ (x, φ.box) ∈ S.con ∧ y ∉ S.labels)
      (hEval : ∀ x φ y b (hmem : (x, φ, y, b) ∈ branches),
        EvalProve (S.extendBoxDB x y (hValid x φ y b hmem).1.1 (hValid x φ y b hmem).2.2 φ) b) :
      EvalProve S (branches.any fun e ↦ e.2.2.2)
  | boxDB_short {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
      (hSat : S.IsSaturated) (hNoStab : ¬ S.IsStable)
      (hx : S.IsLeaf x) (hcon : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels)
      (h : EvalProve (S.extendBoxDB x y hx.1 hy φ) true) : EvalProve S true

/-- Every valid execution trace of $\mathsf{prove}$ evaluates to `true` iff `CanProve S` holds. -/
theorem EvalProve.iff_canProve {Atm : Type u} {Lab : Type v} {S : TreeSequent Atm Lab} {b : Bool}
    (h : EvalProve S b) : b = true ↔ CanProve S := by
  induction h with
  | init hInit => exact ⟨fun _ ↦ .init hInit, fun _ ↦ rfl⟩
  | stable hStab =>
      exact ⟨fun hb ↦ Bool.noConfusion hb, fun hc ↦ False.elim (CanProve.not_of_isStable hStab hc)⟩
  | impL _ _ hmem _ _ _ _ ih₁ ih₂ =>
      rw [Bool.and_eq_true, ih₁, ih₂, ← CanProve.impL_iff hmem]
  | impL_short _ _ hmem _ _ _ ih₁ =>
      exact ⟨fun hb ↦ Bool.noConfusion hb,
        fun hc ↦ Bool.noConfusion (ih₁.mpr ((CanProve.impL_iff hmem).mp hc).1)⟩
  | impR _ _ hmem _ _ ih => rw [ih, ← CanProve.impR_iff hmem]
  | box4L _ _ hant hrel _ _ ih => rw [ih, ← CanProve.box4L_iff hant hrel]
  | boxDB branches hSat _ hComplete hValid _ ih =>
      rw [List.any_eq_true]
      refine ⟨fun ⟨⟨x, φ, y, b'⟩, hmem, hb'⟩ ↦ ?_, fun hc ↦ ?_⟩
      · obtain ⟨hx, hcon, hy⟩ := hValid x φ y b' hmem
        exact .boxDB hx hcon hy ((ih x φ y b' hmem).mp hb')
      · obtain ⟨x, φ, hx, hcon, _, hall⟩ :=
          (CanProve.iff_exists_boxDB_of_isSaturated_exists hSat).mp hc
        obtain ⟨y, b', hmem⟩ := hComplete x φ hx hcon
        obtain ⟨_, _, hy⟩ := hValid x φ y b' hmem
        exact ⟨(x, φ, y, b'), hmem, (ih x φ y b' hmem).mpr (hall y hy)⟩
  | boxDB_short _ _ hx hcon hy _ ih =>
      exact ⟨fun _ ↦ .boxDB hx hcon hy (ih.mp rfl), fun _ ↦ rfl⟩

/-- The recursive function `prove S` always produces a valid `EvalProve` trace. -/
theorem evalProve_prove {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) : EvalProve S (prove S) := by
  classical
  rw [prove.eq_def]
  split_ifs with hInit hStab hImpL hImpR hBox4L
  · exact .init hInit
  · exact .stable hStab
  · obtain ⟨hmem, hψ, hφ⟩ := TreeSequent.mem_impLCandidates_iff.mp hImpL.choose_spec
    exact .impL hInit hStab hmem hψ hφ (evalProve_prove _) (evalProve_prove _)
  · obtain ⟨hmem, hcond⟩ := TreeSequent.mem_impRCandidates_iff.mp hImpR.choose_spec
    exact .impR hInit hStab hmem hcond (evalProve_prove _)
  · obtain ⟨hant, hrel, hcond⟩ := TreeSequent.mem_box4LCandidates_iff.mp hBox4L.choose_spec
    exact .box4L hInit hStab hant hrel hcond (evalProve_prove _)
  · have hSat := TreeSequent.isSaturated_of_no_candidates hInit hImpL hImpR hBox4L
    let tagged := (assignFreshLabels S.leafBoxTargets.attach.toList S.labels).1
    let branches : List (Lab × Formula Atm × Lab × Bool) :=
      tagged.attach.map fun ⟨⟨⟨⟨x, φ⟩, hmem⟩, y⟩, htag⟩ ↦
        have hxLeaf : S.IsLeaf x := (TreeSequent.mem_leafBoxTargets_iff.mp hmem).1
        have hy : y ∉ S.labels := (assignFreshLabels_mem _ _ htag).2
        (x, φ, y, prove (S.extendBoxDB x y hxLeaf.1 hy φ))
    have hany : (tagged.attach.any fun ⟨⟨⟨⟨x, φ⟩, hmem⟩, y⟩, htag⟩ ↦
        have hxLeaf : S.IsLeaf x := (TreeSequent.mem_leafBoxTargets_iff.mp hmem).1
        have hy : y ∉ S.labels := (assignFreshLabels_mem _ _ htag).2
        prove (S.extendBoxDB x y hxLeaf.1 hy φ)) = branches.any (fun e ↦ e.2.2.2) := by
      simp [branches, List.any_map, Function.comp_def]
    rw [hany]
    have hValid : ∀ x φ y b, (x, φ, y, b) ∈ branches →
        S.IsLeaf x ∧ (x, φ.box) ∈ S.con ∧ y ∉ S.labels := by
      intro x φ y b hmem_b
      obtain ⟨⟨⟨⟨⟨x', φ'⟩, hmem_t⟩, y'⟩, htag⟩, -, heq⟩ := List.mem_map.mp hmem_b
      rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
      rcases Prod.mk.inj heq' with ⟨rfl, heq''⟩
      rcases Prod.mk.inj heq'' with ⟨rfl, _⟩
      obtain ⟨hxLeaf, hcon⟩ := TreeSequent.mem_leafBoxTargets_iff.mp hmem_t
      exact ⟨hxLeaf, hcon, (assignFreshLabels_mem _ _ htag).2⟩
    refine .boxDB branches hSat hStab (fun x φ hx hcon ↦ ?_) hValid
      (fun x φ y b hmem_b ↦ ?_)
    · have hmem_t : (x, φ) ∈ S.leafBoxTargets :=
        TreeSequent.mem_leafBoxTargets_iff.mpr ⟨hx, hcon⟩
      have hmem_l : (⟨(x, φ), hmem_t⟩ : {p // p ∈ S.leafBoxTargets}) ∈
          S.leafBoxTargets.attach.toList :=
        Finset.mem_toList.mpr (Finset.mem_attach _ _)
      obtain ⟨y, htag⟩ := assignFreshLabels_complete _ S.labels hmem_l
      exact ⟨y, prove (S.extendBoxDB x y hx.1 (assignFreshLabels_mem _ _ htag).2 φ),
        List.mem_map.mpr ⟨⟨(⟨(x, φ), hmem_t⟩, y), htag⟩, List.mem_attach _ _, rfl⟩⟩
    · obtain ⟨⟨⟨⟨⟨x', φ'⟩, hmem_t⟩, y'⟩, htag⟩, -, heq⟩ := List.mem_map.mp hmem_b
      rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
      rcases Prod.mk.inj heq' with ⟨rfl, heq''⟩
      rcases Prod.mk.inj heq'' with ⟨rfl, rfl⟩
      exact evalProve_prove
        (S.extendBoxDB x' y' (hValid x' φ' y' _ hmem_b).1.1 (hValid x' φ' y' _ hmem_b).2.2 φ')
termination_by (S.termPhi1, S.termPhi2)
decreasing_by
  · exact TreeSequent.term_impL_left hImpL.choose_spec
  · exact TreeSequent.term_impL_right hImpL.choose_spec
  · exact TreeSequent.term_impR hImpR.choose_spec
  · exact TreeSequent.term_box4L hBox4L.choose_spec
  · exact Prod.Lex.left _ _ (TreeSequent.termPhi1_extendBoxDB_lt
      (TreeSequent.isSaturated_of_no_candidates hInit hImpL hImpR hBox4L)
      (hValid x' φ' y' _ hmem_b).1 (hValid x' φ' y' _ hmem_b).2.1
      (hValid x' φ' y' _ hmem_b).2.2)

/-- `prove S = true` holds if and only if `CanProve S`. -/
@[simp, grind =] theorem prove_eq_true_iff_canProve {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) : prove S = true ↔ CanProve S :=
  (evalProve_prove S).iff_canProve
@[simp] theorem prove_eq_false_iff_not_canProve {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) : prove S = false ↔ ¬ CanProve S := by
  rw [← Bool.not_eq_true, prove_eq_true_iff_canProve]
/-- Choice and fresh-label independence: every valid execution trace of $\mathsf{prove}$ produces
the exact same Boolean output as `prove S`. -/
theorem EvalProve.eq_prove {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {S : TreeSequent Atm Lab} {b : Bool} (h : EvalProve S b) : b = prove S :=
  Bool.eq_iff_iff.mpr (h.iff_canProve.trans (prove_eq_true_iff_canProve S).symm)
/-- Label-bijection invariance of `prove`. -/
@[simp, grind =] theorem prove_mapLabels {Atm : Type u} {Lab : Type v} {Lab' : Type*}
    [Infinite Lab] [Infinite Lab'] (S : TreeSequent Atm Lab) (σ : Lab ≃ Lab') :
    prove (S.mapLabels σ) = prove S := Bool.eq_iff_iff.mpr <| by simp
theorem prove_of_isInitial {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {S : TreeSequent Atm Lab} (h : S.IsInitial) : prove S = true :=
  (prove_eq_true_iff_canProve S).mpr (.init h)
theorem prove_of_isStable {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {S : TreeSequent Atm Lab} (h : S.IsStable) : prove S = false :=
  (prove_eq_false_iff_not_canProve S).mpr (CanProve.not_of_isStable h)
/-- Concrete evaluation: `prove` refutes $\vdash x : \bot$. -/
@[simp] theorem prove_initSequent_bot {Atm : Type u} {Lab : Type v} [Infinite Lab] (x : Lab) :
    prove (TreeSequent.initSequent (Atm := Atm) x .bot) = false :=
  prove_of_isStable (TreeSequent.isStable_initSequent_bot x)
/-- Concrete evaluation: `prove` proves Löb's axiom $\Box(\Box p \to p) \to \Box p$ for any atomic
proposition $p$, exercising $(\to\mathsf{R})$, $(\Box_{\mathsf{DB}})$, $(\Box 4\mathsf{L})$,
$(\to\mathsf{L})$, $(\mathsf{id}_1)$, and $(\mathsf{id}_2)$. -/
theorem prove_initSequent_lob_var {Atm : Type u} {Lab : Type v} [Infinite Lab] (x : Lab)
    (p : Atm) :
    prove (TreeSequent.initSequent x
      (((Formula.var p).box.imp (Formula.var p)).box.imp (Formula.var p).box)) = true := by
  rw [prove_eq_true_iff_canProve]
  let φ : Formula Atm := Formula.var p
  let L : Formula Atm := (φ.box.imp φ).box
  refine .impR (show (x, L.imp φ.box) ∈ (TreeSequent.initSequent x (L.imp φ.box)).con from
    Finset.mem_singleton_self _) ?_
  set S₁ := ((TreeSequent.initSequent x (L.imp φ.box)).insertAnt x
    (by simp) L).insertCon x (by rw [TreeSequent.labels_insertAnt]; simp) φ.box
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S₁.labels
  have hxLeaf₁ : S₁.IsLeaf x := by
    rw [TreeSequent.isLeaf_insertCon_iff, TreeSequent.isLeaf_insertAnt_iff,
      TreeSequent.isLeaf_initSequent_iff]
  refine .boxDB hxLeaf₁ (mem_insertForm_iff.mpr (Or.inl rfl)) hy ?_
  set S₂ := S₁.extendBoxDB x y hxLeaf₁.1 hy φ
  have hrel₂ : (x, y) ∈ S₂.rel := mem_insertEdge_iff.mpr (Or.inl rfl)
  refine .box4L (mem_insertForm_iff.mpr (Or.inr (mem_insertForm_iff.mpr (Or.inl rfl)))) hrel₂ ?_
  set S₃ := (S₂.insertAnt y (S₂.snd_mem_labels_of_mem_rel hrel₂) L).insertAnt y
    (by rw [TreeSequent.labels_insertAnt]; exact S₂.snd_mem_labels_of_mem_rel hrel₂) (φ.box.imp φ)
  refine .impL (show (y, φ.box.imp φ) ∈ S₃.ant from mem_insertForm_iff.mpr (Or.inl rfl))
    (.init (Or.inl ⟨y, p, mem_insertForm_iff.mpr (Or.inl rfl),
      mem_insertForm_iff.mpr (Or.inl rfl)⟩))
    (.init (Or.inr (Or.inl ⟨y, φ, mem_insertForm_iff.mpr (Or.inr (mem_insertForm_iff.mpr
      (Or.inr (mem_insertForm_iff.mpr (Or.inl rfl))))),
      mem_insertForm_iff.mpr (Or.inl rfl)⟩)))

end AlgorithmProve
end Papers.arxiv_2606_03484
