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

public import Papers.arxiv_2606_03484.CalculusAdmissibility
public import Papers.arxiv_2606_03484.ProofSearch
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Semantic Completeness, Cut Admissibility, and Rule Invertibility in $\mathsf{CSGL}$

This module establishes unconditional semantic completeness of the labeled tree-sequent calculus
$\mathsf{CSGL}$ over arbitrary tree sequents when infinitely many labels are available, constructs
finite relational countermodels from globally saturated unprovable tree sequents, and derives the
full structural characterization of $\mathsf{CSGL}$: general identity provability, invertibility of
all non-initial rules (including $\Box\mathsf{R}$), height-preserving admissibility of weakening,
admissibility of cut, and soundness and completeness for Gödel–Löb logic formulas under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.nonempty_csglProof_of_isValid`,
  `Papers.arxiv_2606_03484.csgl_provable_iff_isValid`: semantic completeness and exact semantic
  characterization of $\mathsf{CSGL}$ provability on arbitrary `TreeSequent`s.
- `Papers.arxiv_2606_03484.CSGLProof.boxR_inv`,
  `Papers.arxiv_2606_03484.isInvertible_boxRRule`,
  `Papers.arxiv_2606_03484.isInvertible_nonInitialRules`: invertibility of $\Box\mathsf{R}$ and
  all non-initial inference rules of $\mathsf{CSGL}$.
- `Papers.arxiv_2606_03484.CSGLProof.cut`,
  `Papers.arxiv_2606_03484.isAdmissible_cutRule`: cut constructor and admissibility of
  $\mathsf{cut}$ in $\mathsf{CSGL}$.
- `Papers.arxiv_2606_03484.isValid_iff_provable_initSequent`,
  `Papers.arxiv_2606_03484.tree_sequent_calculus_properties`: formula validity characterization
  and complete five-part summary of the structural properties of $\mathsf{CSGL}$.

## Source correspondence

- `sec-tree-sequents.tex`: `nonempty_csglProof_id_general`, `isInvertible_boxRRule`,
  `isInvertible_nonInitialRules`, `isAdmissible_cutRule`, `CSGLProof.cut`,
  `isValid_iff_provable_initSequent`, and `tree_sequent_calculus_properties`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

section SemanticCompleteness

universe u v w

variable {Atm : Type u} {Lab : Type v}

private lemma depth_eq_of_rel_eq {S₁ S₂ : TreeSequent Atm Lab} (hrel : S₁.rel = S₂.rel)
    (u : Lab) : S₁.depth u = S₂.depth u := by
  cases S₁; cases S₂; dsimp only at hrel; subst hrel; rfl

private lemma walk_subset_labels {S : TreeSequent Atm Lab} {u v : Lab} {p : List Lab}
    (hu : u ∈ S.labels) (hp : IsRelWalk S.rel u v p) : ∀ z ∈ p, z ∈ S.labels := by
  induction hp with
  | nil _ =>
      intro z hz
      exact (List.mem_singleton.mp hz) ▸ hu
  | cons hab _ ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact hu
      · exact ih (S.snd_mem_labels_of_mem_rel hab) z htl

private lemma depth_le_card_rel (S : TreeSequent Atm Lab) {z : Lab} (hz : z ∈ S.labels) :
    S.depth z ≤ S.rel.card := by
  classical
  obtain ⟨p, hp, _⟩ := S.existsUnique_walk_from_root hz
  have hnd : p.Nodup := S.isRelTree_rel.nodup_of_walk hp
  have hsub : p.toFinset ⊆ S.labels := fun x hx ↦
    walk_subset_labels S.root_mem_labels hp x (List.mem_toFinset.mp hx)
  have hlen : p.length ≤ S.labels.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  have hdep := S.depth_eq_walk_length_sub_one hp
  have hcard := S.card_labels
  omega

private lemma depth_extendBoxDB_of_mem (S : TreeSequent Atm Lab) {x y : Lab} (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) {z : Lab} (hz : z ∈ S.labels) :
    (S.extendBoxDB x y hx hy φ).depth z = S.depth z := by
  obtain ⟨p, hp, _⟩ := S.existsUnique_walk_from_root hz
  let S' := S.extendBoxDB x y hx hy φ
  have hp' : IsRelWalk S'.rel S'.root z p := by
    rw [S.root_extendBoxDB x y hx hy φ]
    exact hp.mono (subset_insertEdge x y S.rel)
  rw [S'.depth_eq_walk_length_sub_one hp', S.depth_eq_walk_length_sub_one hp]

private lemma depth_extendBoxDB_self (S : TreeSequent Atm Lab) {x y : Lab} (hx : x ∈ S.labels)
    (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hx hy φ).depth y = S.depth x + 1 := by
  let S' := S.extendBoxDB x y hx hy φ
  have hxy : (x, y) ∈ S'.rel := mem_insertEdge_self x y S.rel
  rw [S'.depth_eq_add_one_of_mem_rel hxy, depth_extendBoxDB_of_mem S hx hy φ hx]

private lemma reflTransGen_mono_rel {T₁ T₂ : Finset (Lab × Lab)} (hsub : T₁ ⊆ T₂) {u v : Lab}
    (h : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₁) u v) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₂) u v := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (hsub e)

private lemma activeLeafBoxes_subset_of_step {S S' : TreeSequent Atm Lab}
    (hseq : S'.seqSubformulas = S.seqSubformulas) (hlab : S.labels ⊆ S'.labels)
    (hrel : S.rel ⊆ S'.rel) (hant : S.ant ⊆ S'.ant) (z : Lab) :
    S.activeLeafBoxes z ⊆ S'.activeLeafBoxes z := fun χ hχ ↦ by
  obtain ⟨h₁, hbox, u, hu, hwalk, huant⟩ := TreeSequent.mem_activeLeafBoxes_iff.mp hχ
  exact TreeSequent.mem_activeLeafBoxes_iff.mpr
    ⟨hseq ▸ h₁, hbox, u, hlab hu, reflTransGen_mono_rel hrel hwalk, hant huant⟩

private lemma card_activeLeafBoxes_extendBoxDB_gt_any {S : TreeSequent Atm Lab}
    (hSat : S.IsSaturated) {x y : Lab} {φ : Formula Atm} (hx : x ∈ S.labels)
    (hcon : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels) :
    (S.activeLeafBoxes x).card + 1 ≤
      ((S.extendBoxDB x y hx hy φ).activeLeafBoxes y).card := by
  classical
  let S' := S.extendBoxDB x y hx hy φ
  have hseq : S'.seqSubformulas = S.seqSubformulas :=
    S.seqSubformulas_extendBoxDB_eq hx hy hcon
  have hsub : S.activeLeafBoxes x ⊆ S'.activeLeafBoxes y := fun χ hχ ↦ by
    obtain ⟨h₁, hbox, u, hu, hwalk, huant⟩ := TreeSequent.mem_activeLeafBoxes_iff.mp hχ
    exact TreeSequent.mem_activeLeafBoxes_iff.mpr
      ⟨hseq ▸ h₁, hbox, u, (S.mem_labels_extendBoxDB_iff x y hx hy φ).mpr (Or.inr hu),
        (reflTransGen_mono_rel (subset_insertEdge x y S.rel) hwalk).tail
          (mem_insertEdge_self x y S.rel),
        subset_insertForm y φ.box S.ant huant⟩
  have hmem_new : φ.box ∈ S'.activeLeafBoxes y :=
    TreeSequent.mem_activeLeafBoxes_iff.mpr
      ⟨hseq ▸ S.mem_seqSubformulas_of_mem_con hcon, ⟨φ, rfl⟩, y,
        (S.mem_labels_extendBoxDB_iff x y hx hy φ).mpr (Or.inl rfl), .refl,
        mem_insertForm_self y φ.box S.ant⟩
  have hnot_old : φ.box ∉ S.activeLeafBoxes x := fun hold ↦ by
    obtain ⟨-, -, u, -, hwalk, huant⟩ := TreeSequent.mem_activeLeafBoxes_iff.mp hold
    exact hSat.2.1 x φ (hSat.box_reflTransGen hwalk huant) hcon
  have hcard := Finset.card_le_card (Finset.insert_subset hmem_new hsub)
  rwa [Finset.card_insert_of_notMem hnot_old] at hcard

private lemma card_activeLeafBoxes_lt_of_box_con {S : TreeSequent Atm Lab} (hSat : S.IsSaturated)
    {x : Lab} {φ : Formula Atm} (hcon : (x, φ.box) ∈ S.con) :
    (S.activeLeafBoxes x).card + 1 ≤ S.seqSubformulas.card := by
  classical
  have hmem : φ.box ∈ S.seqSubformulas := S.mem_seqSubformulas_of_mem_con hcon
  have hnot : φ.box ∉ S.activeLeafBoxes x := fun hold ↦ by
    obtain ⟨-, -, u, -, hwalk, huant⟩ := TreeSequent.mem_activeLeafBoxes_iff.mp hold
    exact hSat.2.1 x φ (hSat.box_reflTransGen hwalk huant) hcon
  have hsub : S.activeLeafBoxes x ⊆ S.seqSubformulas :=
    fun _ hχ ↦ (TreeSequent.mem_activeLeafBoxes_iff.mp hχ).1
  have hcard := Finset.card_le_card (Finset.insert_subset hmem hsub)
  rwa [Finset.card_insert_of_notMem hnot] at hcard

private noncomputable def unwitnessedBoxes (U : Finset (Formula Atm)) (S : TreeSequent Atm Lab)
    (u : Lab) : Finset (Formula Atm) := by
  classical exact U.filter fun χ ↦ ∀ v : Lab, (u, v) ∈ S.rel → (v, χ) ∉ S.con

private lemma mem_unwitnessedBoxes_iff {U : Finset (Formula Atm)} {S : TreeSequent Atm Lab}
    {u : Lab} {χ : Formula Atm} :
    χ ∈ unwitnessedBoxes U S u ↔
      χ ∈ U ∧ ∀ v : Lab, (u, v) ∈ S.rel → (v, χ) ∉ S.con := by
  classical change χ ∈ U.filter _ ↔ _; simp

private lemma unwitnessedBoxes_anti {U : Finset (Formula Atm)} {S S' : TreeSequent Atm Lab}
    (hrel : S.rel ⊆ S'.rel) (hcon : S.con ⊆ S'.con) (u : Lab) :
    unwitnessedBoxes U S' u ⊆ unwitnessedBoxes U S u := fun χ hχ ↦ by
  obtain ⟨hU, hwit⟩ := mem_unwitnessedBoxes_iff.mp hχ
  exact mem_unwitnessedBoxes_iff.mpr ⟨hU, fun v huv hvc ↦ hwit v (hrel huv) (hcon hvc)⟩

private lemma card_unwitnessedBoxes_le (U : Finset (Formula Atm)) (S : TreeSequent Atm Lab)
    (u : Lab) : (unwitnessedBoxes U S u).card ≤ U.card :=
  Finset.card_le_card fun _ hχ ↦ (mem_unwitnessedBoxes_iff.mp hχ).1

private noncomputable def treePot (U : Finset (Formula Atm)) (D : ℕ)
    (S : TreeSequent Atm Lab) : ℕ :=
  ∑ u ∈ S.labels, (unwitnessedBoxes U S u).card * (U.card + 1) ^ (D - S.depth u)

private lemma lex_same_rel_lt {U : Finset (Formula Atm)} {D : ℕ} {S S' : TreeSequent Atm Lab}
    (hseq : S'.seqSubformulas = S.seqSubformulas) (hrel : S'.rel = S.rel)
    (hlab : S'.labels = S.labels) (hcon : S.con ⊆ S'.con)
    (hcard_lt : S.ant.card + S.con.card < S'.ant.card + S'.con.card) :
    Prod.Lex (· < ·) (· < ·) (treePot U D S', S'.termPhi2) (treePot U D S, S.termPhi2) := by
  have hpot_le : treePot U D S' ≤ treePot U D S := by
    rw [treePot, treePot, hlab]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [depth_eq_of_rel_eq hrel u]
    exact Nat.mul_le_mul_right _
      (Finset.card_le_card (unwitnessedBoxes_anti (hrel ▸ Finset.Subset.refl _) hcon u))
  rcases Nat.lt_or_eq_of_le hpot_le with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]
    refine Prod.Lex.right _ ?_
    have h₁ := S'.card_ant_le_labels_mul_seqSubformulas
    have h₂ := S'.card_con_le_labels_mul_seqSubformulas
    have htwo : 2 * S'.labels.card * S'.seqSubformulas.card =
        S'.labels.card * S'.seqSubformulas.card + S'.labels.card * S'.seqSubformulas.card := by
      rw [Nat.two_mul, Nat.add_mul]
    have hbound : S'.ant.card + S'.con.card ≤ 2 * S'.labels.card * S'.seqSubformulas.card := by
      omega
    rw [TreeSequent.termPhi2_def, TreeSequent.termPhi2_def, hlab, hseq]
    rw [hlab, hseq] at hbound
    omega

private lemma treePot_extendBoxDB_lt {U : Finset (Formula Atm)} {D : ℕ} {S : TreeSequent Atm Lab}
    {x y : Lab} {φ : Formula Atm} (hx : x ∈ S.labels) (hy : y ∉ S.labels)
    (hφU : φ ∈ U) (hunwit : ∀ v : Lab, (x, v) ∈ S.rel → (v, φ) ∉ S.con)
    (hdepth : S.depth x + 1 ≤ D) :
    treePot U D (S.extendBoxDB x y hx hy φ) < treePot U D S := by
  classical
  set S' := S.extendBoxDB x y hx hy φ
  set B := U.card
  have hlabels : S'.labels = insert y S.labels := by
    ext z
    rw [S.mem_labels_extendBoxDB_iff x y hx hy φ, Finset.mem_insert]
  have hpot_S' : treePot U D S' =
      (unwitnessedBoxes U S' y).card * (B + 1) ^ (D - S'.depth y) +
        ((unwitnessedBoxes U S' x).card * (B + 1) ^ (D - S'.depth x) +
          ∑ u ∈ S.labels.erase x,
            (unwitnessedBoxes U S' u).card * (B + 1) ^ (D - S'.depth u)) := by
    rw [treePot, hlabels, Finset.sum_insert hy, ← Finset.add_sum_erase _ _ hx]
  have hpot_S : treePot U D S =
      (unwitnessedBoxes U S x).card * (B + 1) ^ (D - S.depth x) +
        ∑ u ∈ S.labels.erase x,
          (unwitnessedBoxes U S u).card * (B + 1) ^ (D - S.depth u) := by
    rw [treePot, ← Finset.add_sum_erase _ _ hx]
  have hrest_le :
      (∑ u ∈ S.labels.erase x,
        (unwitnessedBoxes U S' u).card * (B + 1) ^ (D - S'.depth u)) ≤
      ∑ u ∈ S.labels.erase x,
        (unwitnessedBoxes U S u).card * (B + 1) ^ (D - S.depth u) := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have huS : u ∈ S.labels := Finset.mem_of_mem_erase hu
    rw [depth_extendBoxDB_of_mem S hx hy φ huS]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card
      (unwitnessedBoxes_anti (subset_insertEdge x y S.rel) (subset_insertForm y φ S.con) u))
  have hφ_mem : φ ∈ unwitnessedBoxes U S x := mem_unwitnessedBoxes_iff.mpr ⟨hφU, hunwit⟩
  have hφ_not : φ ∉ unwitnessedBoxes U S' x := fun hm ↦
    (mem_unwitnessedBoxes_iff.mp hm).2 y (mem_insertEdge_self x y S.rel)
      (mem_insertForm_self y φ S.con)
  have hcx : (unwitnessedBoxes U S' x).card + 1 ≤ (unwitnessedBoxes U S x).card := by
    have hsub := unwitnessedBoxes_anti (U := U) (S := S) (S' := S')
      (subset_insertEdge x y S.rel) (subset_insertForm y φ S.con) x
    have hcard := Finset.card_le_card (Finset.insert_subset hφ_mem hsub)
    rwa [Finset.card_insert_of_notMem hφ_not] at hcard
  have hcy : (unwitnessedBoxes U S' y).card ≤ B := card_unwitnessedBoxes_le U S' y
  have hdep_x : S'.depth x = S.depth x := depth_extendBoxDB_of_mem S hx hy φ hx
  have hdep_y : S'.depth y = S.depth x + 1 := depth_extendBoxDB_self S hx hy φ
  set k := D - (S.depth x + 1)
  have hk_x : D - S.depth x = k + 1 := by omega
  set P := (B + 1) ^ k
  have hP_pos : 1 ≤ P := Nat.one_le_pow k (B + 1) (Nat.succ_pos B)
  have hpow_y : (B + 1) ^ (D - (S.depth x + 1)) = P := rfl
  have hpow_x : (B + 1) ^ (D - S.depth x) = (B + 1) * P := by
    rw [hk_x, Nat.pow_succ, Nat.mul_comm]
  rw [hpot_S', hpot_S, hdep_x, hdep_y, hpow_y, hpow_x]
  have hy_bound : (unwitnessedBoxes U S' y).card * P ≤ B * P := Nat.mul_le_mul_right P hcy
  have hx_bound : ((unwitnessedBoxes U S' x).card + 1) * ((B + 1) * P) ≤
      (unwitnessedBoxes U S x).card * ((B + 1) * P) := Nat.mul_le_mul_right _ hcx
  have hexpand : ((unwitnessedBoxes U S' x).card + 1) * ((B + 1) * P) =
      (unwitnessedBoxes U S' x).card * ((B + 1) * P) + B * P + P := by ring
  omega

private noncomputable def unwitnessedConBoxTargets (S : TreeSequent Atm Lab) :
    Finset (Lab × Formula Atm) := by
  classical
  exact (S.labels ×ˢ S.seqSubformulas).filter fun t ↦
    (t.1, t.2.box) ∈ S.con ∧ ∀ v : Lab, (t.1, v) ∈ S.rel → (v, t.2) ∉ S.con

private lemma mem_unwitnessedConBoxTargets_iff {S : TreeSequent Atm Lab} {x : Lab}
    {φ : Formula Atm} :
    (x, φ) ∈ unwitnessedConBoxTargets S ↔
      (x, φ.box) ∈ S.con ∧ ∀ v : Lab, (x, v) ∈ S.rel → (v, φ) ∉ S.con := by
  classical
  change (x, φ) ∈ (S.labels ×ˢ S.seqSubformulas).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact fun ⟨hc, _⟩ ↦ ⟨S.mem_labels_of_mem_con hc,
    TreeSequent.mem_seqSubformulas_iff.mpr
      ⟨x, φ.box, Or.inr hc, Formula.mem_subformulas_box_self φ⟩⟩

private structure SatState (S₀ S : TreeSequent Atm Lab) : Prop where
  unprovable : ¬ Nonempty (CSGLProof S)
  rel_sub : S₀.rel ⊆ S.rel
  ant_sub : S₀.ant ⊆ S.ant
  con_sub : S₀.con ⊆ S.con
  seq_eq : S.seqSubformulas = S₀.seqSubformulas
  depth_le : ∀ z ∈ S.labels, S.depth z ≤ S₀.rel.card + (S.activeLeafBoxes z).card

private lemma exists_globally_saturated_of_unprovable [Infinite Lab] {S₀ : TreeSequent Atm Lab}
    (hNoProof : ¬ Nonempty (CSGLProof S₀)) :
    ∃ S : TreeSequent Atm Lab,
      S₀.rel ⊆ S.rel ∧ S₀.ant ⊆ S.ant ∧ S₀.con ⊆ S.con ∧ S.IsSaturated ∧
        ∀ (x : Lab) (φ : Formula Atm),
          (x, φ.box) ∈ S.con → ∃ v : Lab, (x, v) ∈ S.rel ∧ (v, φ) ∈ S.con := by
  classical
  set U := S₀.seqSubformulas
  set D := S₀.rel.card + U.card
  let relMeas : TreeSequent Atm Lab → TreeSequent Atm Lab → Prop :=
    InvImage (Prod.Lex (· < ·) (· < ·)) (fun S ↦ (treePot U D S, S.termPhi2))
  have hwf : WellFounded relMeas :=
    InvImage.wf (fun S ↦ (treePot U D S, S.termPhi2))
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have hrec : ∀ S : TreeSequent Atm Lab, SatState S₀ S →
      ∃ T : TreeSequent Atm Lab,
        S₀.rel ⊆ T.rel ∧ S₀.ant ⊆ T.ant ∧ S₀.con ⊆ T.con ∧ T.IsSaturated ∧
          ∀ (x : Lab) (φ : Formula Atm),
            (x, φ.box) ∈ T.con → ∃ v : Lab, (x, v) ∈ T.rel ∧ (v, φ) ∈ T.con := by
    refine hwf.fix fun S ih hst ↦ ?_
    have hInit : ¬ S.IsInitial := fun hI ↦ hst.unprovable (CSGLProof.ofIsInitial hI)
    by_cases hImpL : S.impLCandidates.Nonempty
    · obtain ⟨⟨x, φ, ψ⟩, hc⟩ := hImpL
      obtain ⟨hmem, hψ, hφ⟩ := TreeSequent.mem_impLCandidates_iff.mp hc
      have hx : x ∈ S.labels := S.mem_labels_of_mem_ant hmem
      set S₁ := S.insertAnt x hx ψ
      set S₂ := S.insertCon x hx φ
      have hψ_sub : ψ ∈ S.seqSubformulas := TreeSequent.mem_seqSubformulas_iff.mpr
        ⟨x, φ.imp ψ, Or.inl hmem, Formula.right_mem_subformulas_imp φ ψ⟩
      have hφ_sub : φ ∈ S.seqSubformulas := TreeSequent.mem_seqSubformulas_iff.mpr
        ⟨x, φ.imp ψ, Or.inl hmem, Formula.left_mem_subformulas_imp φ ψ⟩
      have hseq₁ : S₁.seqSubformulas = S.seqSubformulas := S.seqSubformulas_insertAnt_eq hx hψ_sub
      have hseq₂ : S₂.seqSubformulas = S.seqSubformulas := S.seqSubformulas_insertCon_eq hx hφ_sub
      by_cases hp₁ : Nonempty (CSGLProof S₁)
      · obtain ⟨d₁⟩ := hp₁
        have hunp₂ : ¬ Nonempty (CSGLProof S₂) := fun ⟨d₂⟩ ↦
          hst.unprovable ⟨CSGLProof.impL_cum hmem d₁ d₂⟩
        have hlt₂ : relMeas S₂ S := lex_same_rel_lt hseq₂ rfl (S.labels_insertCon x hx φ)
          (subset_insertForm x φ S.con) (by
            have hcard : S₂.con.card = S.con.card + 1 := Finset.card_insert_of_notMem hφ
            change S.ant.card + S.con.card < S.ant.card + S₂.con.card; omega)
        refine ih S₂ hlt₂ ⟨hunp₂, hst.rel_sub, hst.ant_sub,
          hst.con_sub.trans (subset_insertForm x φ S.con), hseq₂.trans hst.seq_eq, fun z hz ↦ ?_⟩
        rw [S.labels_insertCon x hx φ] at hz
        have hsub_act := activeLeafBoxes_subset_of_step hseq₂
          (S.labels_insertCon x hx φ ▸ Finset.Subset.refl _) (Finset.Subset.refl _)
          (Finset.Subset.refl _) z
        have hcard_act := Finset.card_le_card hsub_act
        have hdep := hst.depth_le z hz
        change S.depth z ≤ _
        omega
      · have hlt₁ : relMeas S₁ S := lex_same_rel_lt hseq₁ rfl (S.labels_insertAnt x hx ψ)
          (Finset.Subset.refl _) (by
            have hcard : S₁.ant.card = S.ant.card + 1 := Finset.card_insert_of_notMem hψ
            change S.ant.card + S.con.card < S₁.ant.card + S.con.card; omega)
        refine ih S₁ hlt₁ ⟨hp₁, hst.rel_sub, hst.ant_sub.trans (subset_insertForm x ψ S.ant),
          hst.con_sub, hseq₁.trans hst.seq_eq, fun z hz ↦ ?_⟩
        rw [S.labels_insertAnt x hx ψ] at hz
        have hsub_act := activeLeafBoxes_subset_of_step hseq₁
          (S.labels_insertAnt x hx ψ ▸ Finset.Subset.refl _) (Finset.Subset.refl _)
          (subset_insertForm x ψ S.ant) z
        have hcard_act := Finset.card_le_card hsub_act
        have hdep := hst.depth_le z hz
        change S.depth z ≤ _
        omega
    · by_cases hImpR : S.impRCandidates.Nonempty
      · obtain ⟨⟨x, φ, ψ⟩, hc⟩ := hImpR
        obtain ⟨hmem, hcond⟩ := TreeSequent.mem_impRCandidates_iff.mp hc
        have hx : x ∈ S.labels := S.mem_labels_of_mem_con hmem
        set T₀ := S.insertAnt x hx φ
        set S₁ := T₀.insertCon x (by rw [S.labels_insertAnt]; exact hx) ψ
        have hφ_sub : φ ∈ S.seqSubformulas := TreeSequent.mem_seqSubformulas_iff.mpr
          ⟨x, φ.imp ψ, Or.inr hmem, Formula.left_mem_subformulas_imp φ ψ⟩
        have hseq₀ : T₀.seqSubformulas = S.seqSubformulas := S.seqSubformulas_insertAnt_eq hx hφ_sub
        have hψ_sub : ψ ∈ T₀.seqSubformulas := hseq₀.symm ▸ TreeSequent.mem_seqSubformulas_iff.mpr
          ⟨x, φ.imp ψ, Or.inr hmem, Formula.right_mem_subformulas_imp φ ψ⟩
        have hseq₁ : S₁.seqSubformulas = S.seqSubformulas :=
          (T₀.seqSubformulas_insertCon_eq _ hψ_sub).trans hseq₀
        have hlab₁ : S₁.labels = S.labels := by rw [T₀.labels_insertCon, S.labels_insertAnt]
        have hunp₁ : ¬ Nonempty (CSGLProof S₁) := fun ⟨d₁⟩ ↦
          hst.unprovable ⟨CSGLProof.impR_cum hmem d₁⟩
        have hlt₁ : relMeas S₁ S := lex_same_rel_lt hseq₁ rfl hlab₁
          (subset_insertForm x ψ S.con) (by
            have ha_le := Finset.card_le_card (show S.ant ⊆ S₁.ant from
              subset_insertForm x φ S.ant)
            have hc_le := Finset.card_le_card (show S.con ⊆ S₁.con from
              subset_insertForm x ψ S.con)
            rcases hcond with hφn | hψn
            · have : S₁.ant.card = S.ant.card + 1 := Finset.card_insert_of_notMem hφn; omega
            · have : S₁.con.card = S.con.card + 1 := Finset.card_insert_of_notMem hψn; omega)
        refine ih S₁ hlt₁ ⟨hunp₁, hst.rel_sub, hst.ant_sub.trans (subset_insertForm x φ S.ant),
          hst.con_sub.trans (subset_insertForm x ψ S.con), hseq₁.trans hst.seq_eq, fun z hz ↦ ?_⟩
        rw [hlab₁] at hz
        have hsub_act := activeLeafBoxes_subset_of_step hseq₁ (hlab₁ ▸ Finset.Subset.refl _)
          (Finset.Subset.refl _) (subset_insertForm x φ S.ant) z
        have hcard_act := Finset.card_le_card hsub_act
        have hdep := hst.depth_le z hz
        change S.depth z ≤ _
        omega
      · by_cases hBox4L : S.box4LCandidates.Nonempty
        · obtain ⟨⟨x, y, φ⟩, hc⟩ := hBox4L
          obtain ⟨hant, hrel, hcond⟩ := TreeSequent.mem_box4LCandidates_iff.mp hc
          have hy : y ∈ S.labels := S.snd_mem_labels_of_mem_rel hrel
          set T₀ := S.insertAnt y hy φ.box
          set S₁ := T₀.insertAnt y (by rw [S.labels_insertAnt]; exact hy) φ
          have hseq₀ : T₀.seqSubformulas = S.seqSubformulas :=
            S.seqSubformulas_insertAnt_eq hy (S.mem_seqSubformulas_of_mem_ant hant)
          have hφ_sub : φ ∈ T₀.seqSubformulas := hseq₀.symm ▸
            TreeSequent.mem_seqSubformulas_iff.mpr
              ⟨x, φ.box, Or.inl hant, Formula.mem_subformulas_box_self φ⟩
          have hseq₁ : S₁.seqSubformulas = S.seqSubformulas :=
            (T₀.seqSubformulas_insertAnt_eq _ hφ_sub).trans hseq₀
          have hlab₁ : S₁.labels = S.labels := by rw [T₀.labels_insertAnt, S.labels_insertAnt]
          have hant_sub₁ : S.ant ⊆ S₁.ant := fun _ hp ↦
            subset_insertForm y φ T₀.ant (subset_insertForm y φ.box S.ant hp)
          have hunp₁ : ¬ Nonempty (CSGLProof S₁) := fun ⟨d₁⟩ ↦
            hst.unprovable ⟨CSGLProof.fourL_cum hrel hant
              (CSGLProof.boxL_cum hrel (subset_insertForm y φ.box S.ant hant) d₁)⟩
          have hlt₁ : relMeas S₁ S := lex_same_rel_lt hseq₁ rfl hlab₁ (Finset.Subset.refl _) (by
            change S.ant.card + S.con.card < S₁.ant.card + S.con.card
            have hle₀ := Finset.card_le_card (show S.ant ⊆ T₀.ant from
              subset_insertForm y φ.box S.ant)
            have hle₁ := Finset.card_le_card (show T₀.ant ⊆ S₁.ant from
              subset_insertForm y φ T₀.ant)
            rcases hcond with hbn | hφn
            · have : T₀.ant.card = S.ant.card + 1 := Finset.card_insert_of_notMem hbn; omega
            · by_cases hφT₀ : (y, φ) ∈ T₀.ant
              · rcases mem_insertForm_iff.mp hφT₀ with heq | hm
                · have := congrArg Formula.symbolLength (Prod.mk.inj heq).2; simp at this
                · exact False.elim (hφn hm)
              · have : S₁.ant.card = T₀.ant.card + 1 := Finset.card_insert_of_notMem hφT₀; omega)
          refine ih S₁ hlt₁ ⟨hunp₁, hst.rel_sub, hst.ant_sub.trans hant_sub₁, hst.con_sub,
            hseq₁.trans hst.seq_eq, fun z hz ↦ ?_⟩
          rw [hlab₁] at hz
          have hsub_act := activeLeafBoxes_subset_of_step hseq₁ (hlab₁ ▸ Finset.Subset.refl _)
            (Finset.Subset.refl _) hant_sub₁ z
          have hcard_act := Finset.card_le_card hsub_act
          have hdep := hst.depth_le z hz
          change S.depth z ≤ _
          omega
        · have hSat : S.IsSaturated :=
            TreeSequent.isSaturated_of_no_candidates hInit hImpL hImpR hBox4L
          by_cases hUnwit : (unwitnessedConBoxTargets S).Nonempty
          · obtain ⟨⟨x, φ⟩, hmem_t⟩ := hUnwit
            obtain ⟨hcon, hunwit⟩ := mem_unwitnessedConBoxTargets_iff.mp hmem_t
            have hx : x ∈ S.labels := S.mem_labels_of_mem_con hcon
            obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S.labels
            set S₁ := S.extendBoxDB x y hx hy φ
            have hunp₁ : ¬ Nonempty (CSGLProof S₁) := fun ⟨d₁⟩ ↦
              hst.unprovable ⟨CSGLProof.boxR_cum hcon hy d₁⟩
            have hφU : φ ∈ U := by
              rw [show U = S₀.seqSubformulas from rfl, ← hst.seq_eq]
              exact TreeSequent.mem_seqSubformulas_iff.mpr
                ⟨x, φ.box, Or.inr hcon, Formula.mem_subformulas_box_self φ⟩
            have hact_lt : (S.activeLeafBoxes x).card + 1 ≤ U.card := by
              rw [show U = S₀.seqSubformulas from rfl, ← hst.seq_eq]
              exact card_activeLeafBoxes_lt_of_box_con hSat hcon
            have hdepth_x : S.depth x + 1 ≤ D := by
              have hdx := hst.depth_le x hx
              omega
            have hlt₁ : relMeas S₁ S :=
              Prod.Lex.left _ _ (treePot_extendBoxDB_lt hx hy hφU hunwit hdepth_x)
            have hseq₁ : S₁.seqSubformulas = S.seqSubformulas :=
              S.seqSubformulas_extendBoxDB_eq hx hy hcon
            refine ih S₁ hlt₁ ⟨hunp₁, hst.rel_sub.trans (subset_insertEdge x y S.rel),
              hst.ant_sub.trans (subset_insertForm y φ.box S.ant),
              hst.con_sub.trans (subset_insertForm y φ S.con),
              hseq₁.trans hst.seq_eq, fun z hz ↦ ?_⟩
            rcases (S.mem_labels_extendBoxDB_iff x y hx hy φ).mp hz with hzy | hzS
            · rw [hzy, depth_extendBoxDB_self S hx hy φ]
              have hgt : (S.activeLeafBoxes x).card + 1 ≤ (S₁.activeLeafBoxes y).card :=
                card_activeLeafBoxes_extendBoxDB_gt_any hSat hx hcon hy
              have hdx := hst.depth_le x hx
              omega
            · rw [depth_extendBoxDB_of_mem S hx hy φ hzS]
              have hsub_act := activeLeafBoxes_subset_of_step hseq₁
                (fun w hw ↦ (S.mem_labels_extendBoxDB_iff x y hx hy φ).mpr (Or.inr hw))
                (subset_insertEdge x y S.rel) (subset_insertForm y φ.box S.ant) z
              have hcard_act := Finset.card_le_card hsub_act
              have hdz := hst.depth_le z hzS
              omega
          · refine ⟨S, hst.rel_sub, hst.ant_sub, hst.con_sub, hSat, fun x φ hcon ↦ ?_⟩
            by_contra hno
            push Not at hno
            exact hUnwit ⟨(x, φ), mem_unwitnessedConBoxTargets_iff.mpr ⟨hcon, hno⟩⟩
  refine hrec S₀ ⟨hNoProof, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, rfl,
    fun z hz ↦ ?_⟩
  have := depth_le_card_rel S₀ hz
  omega

private lemma not_isValid_of_globally_saturated {S₀ S : TreeSequent Atm Lab}
    (hrel : S₀.rel ⊆ S.rel) (hant : S₀.ant ⊆ S.ant) (hcon : S₀.con ⊆ S.con)
    (hSat : S.IsSaturated)
    (hBox : ∀ (x : Lab) (φ : Formula Atm),
      (x, φ.box) ∈ S.con → ∃ v : Lab, (x, v) ∈ S.rel ∧ (v, φ) ∈ S.con) :
    ¬ S₀.IsValid := by
  classical
  let W := {z : Lab // z ∈ S.labels}
  have : Nonempty W := ⟨⟨S.root, S.root_mem_labels⟩⟩
  have : Finite W := S.labels.finite_toSet
  let E : W → W → Prop := fun a b ↦ (a.1, b.1) ∈ S.rel
  have htrans_val : ∀ {a b : W}, Relation.TransGen E a b →
      Relation.TransGen (fun x y : Lab ↦ (x, y) ∈ S.rel) a.1 b.1 := by
    intro a b hab
    induction hab with
    | single e => exact .single e
    | tail _ e ih => exact ih.tail e
  have hAcyc : ∀ w : W, ¬ Relation.TransGen E w w := fun w hw ↦
    S.isRelTree_rel.transGen_irrefl w.1 (htrans_val hw)
  let val : Atm → Set W := fun p ↦ {w : W | (w.1, .var p) ∈ S.ant}
  let M_sub : GLModel.{u, v} Atm := GLModel.ofTransClosure E hAcyc val
  have htruth : ∀ (φ : Formula Atm) (w : W),
      ((w.1, φ) ∈ S.ant → M_sub.Satisfies w φ) ∧
        ((w.1, φ) ∈ S.con → ¬ M_sub.Satisfies w φ) := by
    intro φ
    induction φ with
    | var p =>
        exact fun w ↦ ⟨fun ha ↦ ha, fun hc hsat ↦ hSat.1 w.1 p hsat hc⟩
    | bot =>
        exact fun w ↦ ⟨fun ha ↦ False.elim (hSat.2.2.1 w.1 ha),
          fun _ ↦ M_sub.not_satisfies_bot w⟩
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
        refine fun w ↦ ⟨fun ha hsat₁ ↦ ?_, fun hc himp ↦ ?_⟩
        · rcases hSat.2.2.2.1 w.1 ψ₁ ψ₂ ha with hψ₂ | hψ₁
          · exact (ih₂ w).1 hψ₂
          · exact False.elim ((ih₁ w).2 hψ₁ hsat₁)
        · obtain ⟨hψ₁, hψ₂⟩ := hSat.2.2.2.2.1 w.1 ψ₁ ψ₂ hc
          exact (ih₂ w).2 hψ₂ (himp ((ih₁ w).1 hψ₁))
    | box ψ ih =>
        refine fun w ↦ ⟨fun ha u hwu ↦ ?_, fun hc hbox ↦ ?_⟩
        · have htrans : Relation.TransGen (fun x y : Lab ↦ (x, y) ∈ S.rel) w.1 u.1 :=
            htrans_val hwu
          have hu_ant : (u.1, ψ) ∈ S.ant := by
            cases htrans with
            | single e => exact (hSat.2.2.2.2.2 w.1 u.1 ψ e ha).2
            | @tail b _ hwb ebu =>
                have hrefl : Relation.ReflTransGen (fun x y : Lab ↦ (x, y) ∈ S.rel) w.1 b :=
                  hwb.to_reflTransGen
                exact (hSat.2.2.2.2.2 b u.1 ψ ebu (hSat.box_reflTransGen hrefl ha)).2
          exact (ih u).1 hu_ant
        · obtain ⟨v, hwv, hvc⟩ := hBox w.1 ψ hc
          let u : W := ⟨v, S.snd_mem_labels_of_mem_rel hwv⟩
          have hwu : (w, u) ∈ M_sub.rel := Relation.TransGen.single hwv
          exact (ih u).2 hvc (hbox u hwu)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let M₀ : GLModel.{u, 0} Atm := M_sub.reindex e
  let rW : W := ⟨S.root, S.root_mem_labels⟩
  let μ : Assignment Lab M₀ := fun z ↦ if hz : z ∈ S.labels then e ⟨z, hz⟩ else e rW
  intro hValid
  obtain ⟨y, ψ, hy_con, hsat⟩ := hValid M₀ μ ⟨fun a b hab ↦ by
    have habS : (a, b) ∈ S.rel := hrel hab
    have ha : a ∈ S.labels := S.fst_mem_labels_of_mem_rel habS
    have hb : b ∈ S.labels := S.snd_mem_labels_of_mem_rel habS
    simp only [μ, ha, hb, ↓reduceDIte]
    change (e.symm (e ⟨a, ha⟩), e.symm (e ⟨b, hb⟩)) ∈ M_sub.rel
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact Relation.TransGen.single habS, fun a χ ha_ant ↦ by
    have haS : (a, χ) ∈ S.ant := hant ha_ant
    have ha : a ∈ S.labels := S.mem_labels_of_mem_ant haS
    simp only [μ, ha, ↓reduceDIte]
    exact (M_sub.reindex_satisfies_iff e ⟨a, ha⟩ χ).mpr ((htruth χ ⟨a, ha⟩).1 haS)⟩
  have hyS : (y, ψ) ∈ S.con := hcon hy_con
  have hy : y ∈ S.labels := S.mem_labels_of_mem_con hyS
  simp only [μ, hy, ↓reduceDIte] at hsat
  exact (htruth ψ ⟨y, hy⟩).2 hyS ((M_sub.reindex_satisfies_iff e ⟨y, hy⟩ ψ).mp hsat)

/-- Semantic completeness of $\mathsf{CSGL}$ over arbitrary tree sequents: every semantically valid
tree sequent admits a finite $\mathsf{CSGL}$ proof when infinitely many labels are available. -/
theorem nonempty_csglProof_of_isValid [Infinite Lab] {S : TreeSequent Atm Lab} (h : S.IsValid) :
    Nonempty (CSGLProof S) := by
  by_contra hNoProof
  obtain ⟨T, hrel, hant, hcon, hSat, hBox⟩ := exists_globally_saturated_of_unprovable hNoProof
  exact not_isValid_of_globally_saturated hrel hant hcon hSat hBox h

/-- Exact semantic characterization of $\mathsf{CSGL}$ provability on tree sequents under
infinitely many labels: a tree sequent is provable in $\mathsf{CSGL}$ if and only if it is valid. -/
theorem csgl_provable_iff_isValid [Infinite Lab] (S : TreeSequent Atm Lab) :
    Nonempty (CSGLProof S) ↔ S.IsValid :=
  ⟨fun ⟨d⟩ ↦ d.isValid, nonempty_csglProof_of_isValid⟩

/-- Equivalence of universe-$w$ validity and universe-$0$ validity for arbitrary tree sequents when
infinitely many labels are available. -/
theorem TreeSequent.isValidUniv_iff_isValid [Infinite Lab] (S : TreeSequent Atm Lab) :
    TreeSequent.IsValidUniv.{u, v, w} S ↔ S.IsValid := by
  refine ⟨fun h M μ ↦ ?_, fun h ↦ ?_⟩
  · let e : M.World ≃ ULift.{w, 0} M.World := (Equiv.ulift.{w, 0}).symm
    let M' : GLModel.{u, w} Atm := M.reindex e
    intro ⟨hR, hA⟩
    obtain ⟨y, ψ, hy, hsat⟩ := h M' (fun z ↦ e (μ z)) ⟨fun a b hab ↦ by
      change (e.symm (e (μ a)), e.symm (e (μ b))) ∈ M.rel
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact hR a b hab, fun a χ ha ↦ by
      rw [GLModel.reindex_satisfies_iff]
      exact hA a χ ha⟩
    rw [GLModel.reindex_satisfies_iff] at hsat
    exact ⟨y, ψ, hy, hsat⟩
  · obtain ⟨d⟩ := nonempty_csglProof_of_isValid h
    exact d.isValidUniv.{u, v, w}

end SemanticCompleteness

section StructuralPropertiesPart2

universe u v

variable {Atm : Type u} {Lab : Type v}

/-- General identity provability in $\mathsf{CSGL}$: every tree sequent of the form
$\mathcal{T}, \Gamma, x : \varphi \vdash x : \varphi, \Delta$ is provable in $\mathsf{CSGL}$. -/
theorem nonempty_csglProof_id_general {S : TreeSequent Atm Lab} (x : Lab) (φ : Formula Atm)
    (ha : (x, φ) ∈ S.ant) (hc : (x, φ) ∈ S.con) : Nonempty (CSGLProof S) :=
  ⟨CSGLProof.id_general x φ ha hc⟩

/-- Semantic invertibility of $\Box\mathsf{R}$: whenever $S$ is valid and `boxRRule Ps S` holds,
the sole premise `Ps 0` is also valid. -/
theorem isValid_of_boxRRule {Ps : Fin 1 → TreeSequent Atm Lab} {S : TreeSequent Atm Lab}
    (hR : boxRRule Ps S) (hValid : S.IsValid) : (Ps 0).IsValid := by
  obtain ⟨Δ, x, y, φ, _, hcon, hr₀, ha₀, hc₀⟩ := hR
  intro M μ ⟨hR₀, hA₀⟩
  have hxy : (μ x, μ y) ∈ M.rel := hR₀ x y (hr₀ ▸ mem_insertEdge_self x y S.rel)
  obtain ⟨z, ψ, hz_con, hsat⟩ := hValid M μ
    ⟨fun a b hab ↦ hR₀ a b (hr₀ ▸ subset_insertEdge x y S.rel hab),
      fun a χ ha ↦ hA₀ a χ (ha₀ ▸ subset_insertForm y φ.box S.ant ha)⟩
  rcases mem_insertForm_iff.mp (hcon ▸ hz_con) with hpair | hzΔ
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨y, φ, hc₀ ▸ mem_insertForm_self y φ Δ, hsat (μ y) hxy⟩
  · exact ⟨z, ψ, hc₀ ▸ subset_insertForm y φ Δ hzΔ, hsat⟩

/-- Inverse constructor for $\Box\mathsf{R}$: transforms a $\mathsf{CSGL}$ proof of the conclusion
$\mathcal{T}, \Gamma \vdash x : \Box \varphi, \Delta$ into a $\mathsf{CSGL}$ proof of the premise
$\mathcal{T}, xRy, \Gamma, y : \Box \varphi \vdash y : \varphi, \Delta$. -/
noncomputable def CSGLProof.boxR_inv [Infinite Lab] {S S₁ : TreeSequent Atm Lab}
    (Δ : Finset (Lab × Formula Atm)) (x y : Lab) (φ : Formula Atm) (hy : y ∉ S.labels)
    (hcon : S.con = insertForm x φ.box Δ) (hrel₁ : S₁.rel = insertEdge x y S.rel)
    (hant₁ : S₁.ant = insertForm y φ.box S.ant) (hcon₁ : S₁.con = insertForm y φ Δ)
    (d : CSGLProof S) : CSGLProof S₁ :=
  Classical.choice <| nonempty_csglProof_of_isValid <|
    isValid_of_boxRRule (Ps := fun _ ↦ S₁) ⟨Δ, x, y, φ, hy, hcon, hrel₁, hant₁, hcon₁⟩ d.isValid

/-- Invertibility of the modal right rule $\Box\mathsf{R}$ in $\mathsf{CSGL}$ under infinitely many
labels. -/
theorem isInvertible_boxRRule [Infinite Lab] :
    (boxRRule (Atm := Atm) (Lab := Lab)).IsInvertible := by
  intro i P₀ S₁ ⟨Ps, ⟨Δ, x, y, φ, hy, hcon, hr₁, ha₁, hc₁⟩, hPs⟩ hne
  fin_cases i
  subst hPs
  obtain ⟨d₀⟩ := hne 0
  exact ⟨d₀.boxR_inv Δ x y φ hy hcon hr₁ ha₁ hc₁⟩

/-- Invertibility of $\to\mathsf{L}$ in $\mathsf{CSGL}$ under infinitely many labels. -/
theorem isInvertible_impLRule [Infinite Lab] :
    (impLRule (Atm := Atm) (Lab := Lab)).IsInvertible :=
  isHPInvertible_impLRule.isInvertible

/-- Invertibility of $\mathsf{4L}$ in $\mathsf{CSGL}$ under infinitely many labels. -/
theorem isInvertible_fourLRule [Infinite Lab] :
    (fourLRule (Atm := Atm) (Lab := Lab)).IsInvertible :=
  isHPInvertible_fourLRule.isInvertible

/-- Invertibility of $\to\mathsf{R}$ in $\mathsf{CSGL}$ under infinitely many labels. -/
theorem isInvertible_impRRule [Infinite Lab] :
    (impRRule (Atm := Atm) (Lab := Lab)).IsInvertible :=
  isHPInvertible_impRRule.isInvertible

/-- Invertibility of $\Box\mathsf{L}$ in $\mathsf{CSGL}$ under infinitely many labels. -/
theorem isInvertible_boxLRule [Infinite Lab] :
    (boxLRule (Atm := Atm) (Lab := Lab)).IsInvertible :=
  isHPInvertible_boxLRule.isInvertible

/-- Combined invertibility of all five non-initial rules ($\to\mathsf{L}$, $\mathsf{4L}$,
$\to\mathsf{R}$, $\Box\mathsf{L}$, and $\Box\mathsf{R}$) of $\mathsf{CSGL}$ under infinitely many
labels. -/
theorem isInvertible_nonInitialRules [Infinite Lab] :
    (impLRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (fourLRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (impRRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (boxLRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (boxRRule (Atm := Atm) (Lab := Lab)).IsInvertible :=
  ⟨isInvertible_impLRule, isInvertible_fourLRule, isInvertible_impRRule, isInvertible_boxLRule,
    isInvertible_boxRRule⟩

/-- Admissibility of weakening $\mathsf{w}$ in $\mathsf{CSGL}$ under infinitely many labels. -/
theorem isAdmissible_wkRule [Infinite Lab] :
    (wkRule (Atm := Atm) (Lab := Lab)).IsAdmissible :=
  isHPAdmissible_wkRule.isAdmissible

/-- Semantic soundness of the binary cut rule $\mathsf{cut}$ on tree sequents. -/
theorem isValid_of_cutRule {Ps : Fin 2 → TreeSequent Atm Lab} {S : TreeSequent Atm Lab}
    (hR : cutRule Ps S) (h₀ : (Ps 0).IsValid) (h₁ : (Ps 1).IsValid) : S.IsValid := by
  obtain ⟨x, φ, hr₀, ha₀, hc₀, hr₁, ha₁, hc₁⟩ := hR
  intro M μ ⟨hRel, hAnt⟩
  obtain ⟨z, ψ, hz_con, hsat⟩ := h₀ M μ ⟨hr₀ ▸ hRel, ha₀ ▸ hAnt⟩
  rcases mem_insertForm_iff.mp (hc₀ ▸ hz_con) with hpair | hzS
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨w, θ, hw_con, hsat'⟩ := h₁ M μ ⟨hr₁ ▸ hRel, fun a χ hm ↦ by
      rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hp | hmS
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hsat
      · exact hAnt a χ hmS⟩
    exact ⟨w, θ, hc₁ ▸ hw_con, hsat'⟩
  · exact ⟨z, ψ, hzS, hsat⟩

/-- Cut elimination constructor in $\mathsf{CSGL}$: combines proofs of $\mathcal{T}, \Gamma \vdash
x : \varphi, \Delta$ and $\mathcal{T}, \Gamma, x : \varphi \vdash \Delta$ into a cut-free proof of
$\mathcal{T}, \Gamma \vdash \Delta$. -/
noncomputable def CSGLProof.cut [Infinite Lab] {Ps : Fin 2 → TreeSequent Atm Lab}
    {S : TreeSequent Atm Lab} (hR : cutRule Ps S) (d₀ : CSGLProof (Ps 0))
    (d₁ : CSGLProof (Ps 1)) : CSGLProof S :=
  Classical.choice <| nonempty_csglProof_of_isValid <|
    isValid_of_cutRule hR d₀.isValid d₁.isValid

/-- Admissibility of the cut rule $\mathsf{cut}$ in $\mathsf{CSGL}$ under infinitely many labels. -/
theorem isAdmissible_cutRule [Infinite Lab] :
    (cutRule (Atm := Atm) (Lab := Lab)).IsAdmissible := by
  intro Ps S hR hne
  exact ⟨CSGLProof.cut hR (Classical.choice (hne 0)) (Classical.choice (hne 1))⟩

/-- Soundness and completeness of $\mathsf{CSGL}$ for Gödel–Löb logic formulas: $\varphi$ is valid
if and only if the initial sequent $\vdash x : \varphi$ is provable in $\mathsf{CSGL}$. -/
theorem isValid_iff_provable_initSequent [Infinite Lab] (x : Lab) (φ : Formula Atm) :
    φ.IsValid ↔ Nonempty (CSGLProof (TreeSequent.initSequent x φ)) :=
  (TreeSequent.isValid_initSequent_iff x φ).symm.trans (csgl_provable_iff_isValid _).symm

/-- Unified five-part structural characterization of the labeled tree-sequent calculus
$\mathsf{CSGL}$:
(1) general identity sequents $\mathcal{T}, \Gamma, x : \varphi \vdash x : \varphi, \Delta$ are
provable;
(2) all non-initial rules ($\to\mathsf{L}$, $\mathsf{4L}$, $\to\mathsf{R}$, $\Box\mathsf{L}$, and
$\Box\mathsf{R}$) are invertible;
(3) weakening $\mathsf{w}$ is height-preserving admissible;
(4) cut $\mathsf{cut}$ is admissible; and
(5) $\varphi$ is valid if and only if $\vdash x : \varphi$ is provable in $\mathsf{CSGL}$. -/
theorem tree_sequent_calculus_properties [Infinite Lab] :
    (∀ (S : TreeSequent Atm Lab) (x : Lab) (φ : Formula Atm),
      (x, φ) ∈ S.ant → (x, φ) ∈ S.con → Nonempty (CSGLProof S)) ∧
    ((impLRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (fourLRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (impRRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (boxLRule (Atm := Atm) (Lab := Lab)).IsInvertible ∧
      (boxRRule (Atm := Atm) (Lab := Lab)).IsInvertible) ∧
    (wkRule (Atm := Atm) (Lab := Lab)).IsHPAdmissible ∧
    (cutRule (Atm := Atm) (Lab := Lab)).IsAdmissible ∧
    (∀ (x : Lab) (φ : Formula Atm),
      φ.IsValid ↔ Nonempty (CSGLProof (TreeSequent.initSequent x φ))) :=
  ⟨fun _ x φ ha hc ↦ nonempty_csglProof_id_general x φ ha hc,
    isInvertible_nonInitialRules,
    isHPAdmissible_wkRule,
    isAdmissible_cutRule,
    isValid_iff_provable_initSequent⟩

/-- Concrete non-vacuity witness exercising cut admissibility on `ℕ`-labeled Löb Modus Ponens:
cutting $\vdash 0 : \Box(\Box p \to p) \to \Box p$ against
$0 : \Box(\Box p \to p) \to \Box p \vdash 0 : (\Box(\Box p \to p) \to \Box p)$ yields a cut-free
proof of $\vdash 0 : \Box(\Box p \to p) \to \Box p$. -/
theorem csgl_cut_nat_witness (p : Atm) :
    let lob : Formula Atm := (((Formula.var p).box.imp (.var p)).box.imp (Formula.var p).box)
    let C : TreeSequent Atm ℕ := TreeSequent.initSequent 0 lob
    let P₁ : TreeSequent Atm ℕ := C.insertAnt 0 (by simp [C]) lob
    cutRule (fun i : Fin 2 ↦ if i = 0 then C else P₁) C ∧
      Nonempty (CSGLProof C) := by
  intro lob C P₁
  have hcut : cutRule (fun i : Fin 2 ↦ if i = 0 then C else P₁) C :=
    ⟨0, lob, rfl, rfl, by ext q; simp [C], rfl, rfl, rfl⟩
  have d₀ : CSGLProof C := lobExampleProof (x := 0) (y := 1) (by decide) p
  have d₁ : CSGLProof P₁ := CSGLProof.id_general 0 lob
    (mem_insertForm_self 0 lob C.ant) (Finset.mem_singleton_self (0, lob))
  exact ⟨hcut, ⟨CSGLProof.cut hcut (by simpa using d₀) (by simpa using d₁)⟩⟩

end StructuralPropertiesPart2

end Papers.arxiv_2606_03484
