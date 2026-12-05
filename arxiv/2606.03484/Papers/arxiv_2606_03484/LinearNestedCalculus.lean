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

public import Papers.arxiv_2606_03484.Calculus
public import Papers.arxiv_2606_03484.LinearNested
public import Papers.arxiv_2606_03484.ProofSearch

/-!
# Linear Nested Sequent Calculus, Soundness, and Proof-Search Extraction

This module formalizes the linear nested sequent calculus extracted from linearized proof-search,
height-preserving weakening admissibility, bidirectional translation between linear nested proofs
and line-like end-active $\mathsf{CSGL}$ proofs, semantic soundness, and direct extraction of linear
nested proofs from successful proof-search under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.LNSCalcProof`: inductive proof trees of the linear nested sequent
  calculus extracted from linearized proof-search, with `LNSCalcProof.height`,
  `LNSCalcProof.wk_hp`, `LNSCalcProof.wk`, and `LNSCalcProof.toCSGLProof`.
- `Papers.arxiv_2606_03484.lnsCalcProof_sound`, `Papers.arxiv_2606_03484.lnsCalc_sound`:
  semantic soundness of `LNSCalcProof` across all `GLModel`s.
- `Papers.arxiv_2606_03484.CSGLProof.toLNSCalcProof`,
  `Papers.arxiv_2606_03484.csglProof_of_evalProve_true`,
  `Papers.arxiv_2606_03484.csglProof_of_prove_eq_true`,
  `Papers.arxiv_2606_03484.lnsCalcProof_of_prove_line`,
  `Papers.arxiv_2606_03484.lnsCalcProof_of_prove_eq_true`,
  `Papers.arxiv_2606_03484.lnsCalcProof_of_canProve_initSequent`: bidirectional translation with
  line-like end-active $\mathsf{CSGL}$ proofs and direct extraction from `prove` and `CanProve`.
- `Papers.arxiv_2606_03484.lnsCalcProof_lob_witness`: non-vacuity witness for Löb's axiom.

## Source correspondence

- `sec-proof-search.tex` (paragraph "A Note on Linear Nested
  Sequents"): `LNSCalcProof`, `LNSCalcProof.toCSGLProof`,
  `CSGLProof.toLNSCalcProof`, `lnsCalcProof_sound`, `lnsCalc_sound`, and
  `lnsCalcProof_of_prove_eq_true`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

section LinearNestedCalculus

universe u v

variable {Atm : Type u} {Lab : Type v}

/-- Inductive proof trees of the linear nested sequent calculus extracted from linearized
proof-search. -/
inductive LNSCalcProof : LinearNestedSequent Atm → Type u
  /-- Atomic identity $\mathsf{id}_1$ at the active rightmost component. -/
  | id1 {G : LinearNestedSequent Atm} (p : Atm) (ha : .var p ∈ G.lastAnt)
      (hc : .var p ∈ G.lastCon) : LNSCalcProof G
  /-- Modal identity $\mathsf{id}_2$ at the active rightmost component. -/
  | id2 {G : LinearNestedSequent Atm} (φ : Formula Atm) (ha : φ.box ∈ G.lastAnt)
      (hc : φ.box ∈ G.lastCon) : LNSCalcProof G
  /-- Falsum left rule $\bot\mathsf{L}$ at the active rightmost component. -/
  | botL {G : LinearNestedSequent Atm} (ha : .bot ∈ G.lastAnt) : LNSCalcProof G
  /-- Cumulative left implication rule $\to\mathsf{L}$ at the active rightmost component. -/
  | impL {G G₁ G₂ : LinearNestedSequent Atm} (φ ψ : Formula Atm)
      (hpre₁ : G₁.prefixComps = G.prefixComps) (hpre₂ : G₂.prefixComps = G.prefixComps)
      (ha : φ.imp ψ ∈ G.lastAnt)
      (hant₁ : G₁.lastAnt = G.lastAnt) (hcon₁ : G₁.lastCon = insertFormula φ G.lastCon)
      (hant₂ : G₂.lastAnt = insertFormula ψ G.lastAnt) (hcon₂ : G₂.lastCon = G.lastCon)
      (d₁ : LNSCalcProof G₁) (d₂ : LNSCalcProof G₂) : LNSCalcProof G
  /-- Cumulative transitivity propagation rule $\mathsf{4L}$ from penultimate to last component. -/
  | fourL {G G₁ : LinearNestedSequent Atm} (G₀ : LinearNestedSequent Atm)
      (Z W : Finset (Formula Atm)) (φ : Formula Atm)
      (hG : G = G₀.snoc Z W) (hbox : φ.box ∈ G₀.lastAnt)
      (hG₁ : G₁ = G₀.snoc (insertFormula φ.box Z) W) (d₁ : LNSCalcProof G₁) : LNSCalcProof G
  /-- Cumulative right implication rule $\to\mathsf{R}$ at the active rightmost component. -/
  | impR {G G₁ : LinearNestedSequent Atm} (φ ψ : Formula Atm)
      (hpre₁ : G₁.prefixComps = G.prefixComps) (hc : φ.imp ψ ∈ G.lastCon)
      (hant₁ : G₁.lastAnt = insertFormula φ G.lastAnt)
      (hcon₁ : G₁.lastCon = insertFormula ψ G.lastCon)
      (d₁ : LNSCalcProof G₁) : LNSCalcProof G
  /-- Cumulative modal left rule $\Box\mathsf{L}$ from penultimate to last component. -/
  | boxL {G G₁ : LinearNestedSequent Atm} (G₀ : LinearNestedSequent Atm)
      (Z W : Finset (Formula Atm)) (φ : Formula Atm)
      (hG : G = G₀.snoc Z W) (hbox : φ.box ∈ G₀.lastAnt)
      (hG₁ : G₁ = G₀.snoc (insertFormula φ Z) W) (d₁ : LNSCalcProof G₁) : LNSCalcProof G
  /-- Cumulative modal right rule $\Box\mathsf{R}$ creating a new rightmost component
  $\Box \varphi \vdash \varphi$. -/
  | boxR {G G₁ : LinearNestedSequent Atm} (φ : Formula Atm) (hc : φ.box ∈ G.lastCon)
      (hG₁ : G₁ = G.snoc {φ.box} {φ}) (d₁ : LNSCalcProof G₁) : LNSCalcProof G

namespace LNSCalcProof

/-- Height (maximal branch depth) of an `LNSCalcProof` derivation. -/
def height : {G : LinearNestedSequent Atm} → LNSCalcProof G → ℕ
  | _, .id1 _ _ _ | _, .id2 _ _ _ | _, .botL _ => 1
  | _, .impL _ _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, .fourL _ _ _ _ _ _ _ d₁ | _, .impR _ _ _ _ _ _ d₁
  | _, .boxL _ _ _ _ _ _ _ d₁ | _, .boxR _ _ _ d₁ => d₁.height + 1

@[simp] theorem height_id1 {G : LinearNestedSequent Atm} (p : Atm) (ha : .var p ∈ G.lastAnt)
    (hc : .var p ∈ G.lastCon) : (id1 p ha hc).height = 1 := by rfl
@[simp] theorem height_id2 {G : LinearNestedSequent Atm} (φ : Formula Atm)
    (ha : φ.box ∈ G.lastAnt) (hc : φ.box ∈ G.lastCon) : (id2 φ ha hc).height = 1 := by rfl
@[simp] theorem height_botL {G : LinearNestedSequent Atm} (ha : .bot ∈ G.lastAnt) :
    (botL ha).height = 1 := by rfl
@[simp] theorem height_impL {G G₁ G₂ : LinearNestedSequent Atm} (φ ψ : Formula Atm)
    (hp₁ : G₁.prefixComps = G.prefixComps) (hp₂ : G₂.prefixComps = G.prefixComps)
    (ha : φ.imp ψ ∈ G.lastAnt) (ha₁ : G₁.lastAnt = G.lastAnt)
    (hc₁ : G₁.lastCon = insertFormula φ G.lastCon) (ha₂ : G₂.lastAnt = insertFormula ψ G.lastAnt)
    (hc₂ : G₂.lastCon = G.lastCon) (d₁ : LNSCalcProof G₁) (d₂ : LNSCalcProof G₂) :
    (impL φ ψ hp₁ hp₂ ha ha₁ hc₁ ha₂ hc₂ d₁ d₂).height = max d₁.height d₂.height + 1 := by rfl
@[simp] theorem height_fourL {G G₁ : LinearNestedSequent Atm} (G₀ : LinearNestedSequent Atm)
    (Z W : Finset (Formula Atm)) (φ : Formula Atm) (hG : G = G₀.snoc Z W)
    (hbox : φ.box ∈ G₀.lastAnt) (hG₁ : G₁ = G₀.snoc (insertFormula φ.box Z) W)
    (d₁ : LNSCalcProof G₁) : (fourL G₀ Z W φ hG hbox hG₁ d₁).height = d₁.height + 1 := by rfl
@[simp] theorem height_impR {G G₁ : LinearNestedSequent Atm} (φ ψ : Formula Atm)
    (hp₁ : G₁.prefixComps = G.prefixComps) (hc : φ.imp ψ ∈ G.lastCon)
    (ha₁ : G₁.lastAnt = insertFormula φ G.lastAnt) (hc₁ : G₁.lastCon = insertFormula ψ G.lastCon)
    (d₁ : LNSCalcProof G₁) : (impR φ ψ hp₁ hc ha₁ hc₁ d₁).height = d₁.height + 1 := by rfl
@[simp] theorem height_boxL {G G₁ : LinearNestedSequent Atm} (G₀ : LinearNestedSequent Atm)
    (Z W : Finset (Formula Atm)) (φ : Formula Atm) (hG : G = G₀.snoc Z W)
    (hbox : φ.box ∈ G₀.lastAnt) (hG₁ : G₁ = G₀.snoc (insertFormula φ Z) W)
    (d₁ : LNSCalcProof G₁) : (boxL G₀ Z W φ hG hbox hG₁ d₁).height = d₁.height + 1 := by rfl
@[simp] theorem height_boxR {G G₁ : LinearNestedSequent Atm} (φ : Formula Atm)
    (hc : φ.box ∈ G.lastCon) (hG₁ : G₁ = G.snoc {φ.box} {φ}) (d₁ : LNSCalcProof G₁) :
    (boxR φ hc hG₁ d₁).height = d₁.height + 1 := by rfl

theorem height_pos {G : LinearNestedSequent Atm} (d : LNSCalcProof G) : 0 < d.height := by
  cases d <;> simp [height]

private def splitSnocWeakening {G₀ G' : LinearNestedSequent Atm} {Z W : Finset (Formula Atm)}
    (h : (G₀.snoc Z W).IsWeakeningOf G') :
    {G₀' : LinearNestedSequent Atm //
      G' = G₀'.snoc G'.lastAnt G'.lastCon ∧ G₀.IsWeakeningOf G₀' ∧
        Z ⊆ G'.lastAnt ∧ W ⊆ G'.lastCon} := by
  have hpre_len : G₀.toList.length = G'.prefixComps.length := by simpa using h.1.length_eq
  have hne_pre : G'.prefixComps ≠ [] := List.ne_nil_of_length_pos (by
    rw [← hpre_len, LinearNestedSequent.length_toList]; exact G₀.length_pos)
  let G₀' : LinearNestedSequent Atm :=
    ⟨G'.prefixComps.dropLast, (G'.prefixComps.getLast hne_pre).1,
      (G'.prefixComps.getLast hne_pre).2⟩
  have hG'_eq : G' = G₀'.snoc G'.lastAnt G'.lastCon :=
    LinearNestedSequent.ext (List.dropLast_append_getLast hne_pre).symm rfl rfl
  have ⟨hw₀, hZ, hW⟩ := (hG'_eq ▸ h).of_snoc
  exact ⟨G₀', hG'_eq, hw₀, hZ, hW⟩

/-- Height-preserving componentwise weakening admissibility in `LNSCalcProof`. -/
noncomputable def wk_hp {G G' : LinearNestedSequent Atm} (d : LNSCalcProof G)
    (h : G.IsWeakeningOf G') : {d' : LNSCalcProof G' // d'.height ≤ d.height} :=
  match d with
  | .id1 p ha hc => ⟨.id1 p (h.2.1 ha) (h.2.2 hc), le_rfl⟩
  | .id2 φ ha hc => ⟨.id2 φ (h.2.1 ha) (h.2.2 hc), le_rfl⟩
  | .botL ha => ⟨.botL (h.2.1 ha), le_rfl⟩
  | .impL φ ψ hpre₁ hpre₂ ha hant₁ hcon₁ hant₂ hcon₂ d₁ d₂ =>
      let G₁' : LinearNestedSequent Atm := ⟨G'.prefixComps, G'.lastAnt, insertFormula φ G'.lastCon⟩
      let G₂' : LinearNestedSequent Atm := ⟨G'.prefixComps, insertFormula ψ G'.lastAnt, G'.lastCon⟩
      let ⟨d₁', hd₁'⟩ := d₁.wk_hp ⟨hpre₁ ▸ h.1, hant₁ ▸ h.2.1, hcon₁ ▸ insertFormula_mono h.2.2⟩
      let ⟨d₂', hd₂'⟩ := d₂.wk_hp ⟨hpre₂ ▸ h.1, hant₂ ▸ insertFormula_mono h.2.1, hcon₂ ▸ h.2.2⟩
      ⟨.impL (G₁ := G₁') (G₂ := G₂') φ ψ rfl rfl (h.2.1 ha) rfl rfl rfl rfl d₁' d₂',
        Nat.succ_le_succ (max_le (le_trans hd₁' (le_max_left _ _))
          (le_trans hd₂' (le_max_right _ _)))⟩
  | .fourL _ _ _ φ hG hbox hG₁ d₁ =>
      let ⟨G₀', hG'_eq, hw₀, hZ, hW⟩ := splitSnocWeakening (hG ▸ h)
      let ⟨d₁', hd₁'⟩ := d₁.wk_hp (hG₁ ▸ hw₀.snoc (insertFormula_mono hZ) hW)
      ⟨.fourL G₀' G'.lastAnt G'.lastCon φ hG'_eq (hw₀.2.1 hbox) rfl d₁', Nat.succ_le_succ hd₁'⟩
  | .impR φ ψ hpre₁ hc hant₁ hcon₁ d₁ =>
      let G₁' : LinearNestedSequent Atm :=
        ⟨G'.prefixComps, insertFormula φ G'.lastAnt, insertFormula ψ G'.lastCon⟩
      let ⟨d₁', hd₁'⟩ := d₁.wk_hp
        ⟨hpre₁ ▸ h.1, hant₁ ▸ insertFormula_mono h.2.1, hcon₁ ▸ insertFormula_mono h.2.2⟩
      ⟨.impR (G₁ := G₁') φ ψ rfl (h.2.2 hc) rfl rfl d₁', Nat.succ_le_succ hd₁'⟩
  | .boxL _ _ _ φ hG hbox hG₁ d₁ =>
      let ⟨G₀', hG'_eq, hw₀, hZ, hW⟩ := splitSnocWeakening (hG ▸ h)
      let ⟨d₁', hd₁'⟩ := d₁.wk_hp (hG₁ ▸ hw₀.snoc (insertFormula_mono hZ) hW)
      ⟨.boxL G₀' G'.lastAnt G'.lastCon φ hG'_eq (hw₀.2.1 hbox) rfl d₁', Nat.succ_le_succ hd₁'⟩
  | .boxR φ hc hG₁ d₁ =>
      let ⟨d₁', hd₁'⟩ := d₁.wk_hp (hG₁ ▸ h.snoc (Finset.Subset.refl _) (Finset.Subset.refl _))
      ⟨.boxR φ (h.2.2 hc) rfl d₁', Nat.succ_le_succ hd₁'⟩

/-- Componentwise weakening admissibility in `LNSCalcProof`. -/
noncomputable def wk {G G' : LinearNestedSequent Atm} (h : G.IsWeakeningOf G')
    (d : LNSCalcProof G) : LNSCalcProof G' := (d.wk_hp h).1

private lemma cast_exists_csgl {S₁ S₂ : TreeSequent Atm Lab} (h : S₁ = S₂)
    (hex : ∃ p : CSGLProof S₁, p.IsLineLike ∧ p.IsEndActive) :
    ∃ p : CSGLProof S₂, p.IsLineLike ∧ p.IsEndActive := by subst h; exact hex

private lemma toCSGLProof_aux [Infinite Lab] {G : LinearNestedSequent Atm} (d : LNSCalcProof G) :
    ∀ (xs : List Lab) (hlen : xs.length = G.length) (hnd : xs.Nodup)
      (hneSingle : G.length = 1 → G.HasNonemptyLast),
      ∃ p : CSGLProof (G.toTreeSequent xs hlen hnd hneSingle), p.IsLineLike ∧ p.IsEndActive := by
  induction d with
  | @id1 G p ha hc =>
      intro xs hlen hnd hne
      exact ⟨.id1 _ p (mem_ant_last_toTreeSequent hlen hnd hne ha)
        (mem_con_last_toTreeSequent hlen hnd hne hc),
        G.isLine_toTreeSequent xs hlen hnd hne,
        (G.isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl⟩
  | @id2 G φ ha hc =>
      intro xs hlen hnd hne
      exact ⟨.id2 _ φ (mem_ant_last_toTreeSequent hlen hnd hne ha)
        (mem_con_last_toTreeSequent hlen hnd hne hc),
        G.isLine_toTreeSequent xs hlen hnd hne,
        (G.isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl⟩
  | @botL G ha =>
      intro xs hlen hnd hne
      exact ⟨.botL _ (mem_ant_last_toTreeSequent hlen hnd hne ha),
        G.isLine_toTreeSequent xs hlen hnd hne,
        (G.isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl⟩
  | @impL G G₁ G₂ φ ψ hpre₁ hpre₂ ha hant₁ hcon₁ hant₂ hcon₂ _ _ ih₁ ih₂ =>
      intro xs hlen hnd hne
      have haS := mem_ant_last_toTreeSequent hlen hnd hne ha
      have hlen₁ : xs.length = G₁.length := by
        simpa [LinearNestedSequent.length_def, hpre₁] using hlen
      have hlen₂ : xs.length = G₂.length := by
        simpa [LinearNestedSequent.length_def, hpre₂] using hlen
      have hne₁ : G₁.length = 1 → G₁.HasNonemptyLast := fun _ ↦ Or.inl ⟨φ.imp ψ, hant₁ ▸ ha⟩
      have hne₂ : G₂.length = 1 → G₂.HasNonemptyLast := fun _ ↦
        Or.inl ⟨ψ, hant₂ ▸ mem_insertFormula_self ψ G.lastAnt⟩
      obtain ⟨d_con, hL_con, hE_con⟩ := cast_exists_csgl
        (toTreeSequent_eq_insertCon_last hlen hnd hne hpre₁ φ hant₁ hcon₁ hlen₁ hne₁)
        (ih₁ xs hlen₁ hnd hne₁)
      obtain ⟨d_ant, hL_ant, hE_ant⟩ := cast_exists_csgl
        (toTreeSequent_eq_insertAnt_last hlen hnd hne hpre₂ ψ hant₂ hcon₂ hlen₂ hne₂)
        (ih₂ xs hlen₂ hnd hne₂)
      exact ⟨CSGLProof.impL_cum haS d_ant d_con, CSGLProof.isLineLike_impL_cum haS hL_ant hL_con,
        CSGLProof.isEndActive_impL_cum haS
          ((G.isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl) hE_ant hE_con⟩
  | @fourL G G₁ G₀ Z W φ hG hbox hG₁ _ ih₁ =>
      intro xs hlen hnd hne; subst hG hG₁
      obtain ⟨x, hrelS, hboxS⟩ := penultimate_edge_and_ant hlen hnd hne hbox
      have hlen₁ : xs.length = (G₀.snoc (insertFormula φ.box Z) W).length := by simpa using hlen
      have hne₁ : (G₀.snoc (insertFormula φ.box Z) W).length = 1 →
          (G₀.snoc (insertFormula φ.box Z) W).HasNonemptyLast :=
        fun _ ↦ Or.inl ⟨φ.box, mem_insertFormula_self φ.box Z⟩
      obtain ⟨d₁', hL₁, hE₁⟩ := cast_exists_csgl
        (toTreeSequent_eq_insertAnt_last hlen hnd hne
          (G' := G₀.snoc (insertFormula φ.box Z) W) rfl φ.box rfl rfl hlen₁ hne₁)
        (ih₁ xs hlen₁ hnd hne₁)
      exact ⟨CSGLProof.fourL_cum hrelS hboxS d₁', CSGLProof.isLineLike_fourL_cum hrelS hboxS hL₁,
        CSGLProof.isEndActive_fourL_cum hrelS hboxS
          (((G₀.snoc Z W).isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl) hE₁⟩
  | @impR G G₁ φ ψ hpre₁ hc hant₁ hcon₁ _ ih₁ =>
      intro xs hlen hnd hne
      have hcS := mem_con_last_toTreeSequent hlen hnd hne hc
      let GMid : LinearNestedSequent Atm := ⟨G.prefixComps, insertFormula φ G.lastAnt, G.lastCon⟩
      have hlenM : xs.length = GMid.length := by
        simpa [GMid, LinearNestedSequent.length_def] using hlen
      have hneM : GMid.length = 1 → GMid.HasNonemptyLast := fun _ ↦
        Or.inl ⟨φ, mem_insertFormula_self φ G.lastAnt⟩
      have hlen₁ : xs.length = G₁.length := by
        simpa [LinearNestedSequent.length_def, hpre₁] using hlen
      have hne₁ : G₁.length = 1 → G₁.HasNonemptyLast := fun _ ↦
        Or.inl ⟨φ, hant₁ ▸ mem_insertFormula_self φ G.lastAnt⟩
      have heqM :=
        toTreeSequent_eq_insertAnt_last hlen hnd hne (G' := GMid) rfl φ rfl rfl hlenM hneM
      have heq₁ := toTreeSequent_eq_insertCon_last hlenM hnd hneM (G' := G₁) hpre₁ ψ hant₁ hcon₁
        hlen₁ hne₁
      have hfull : G₁.toTreeSequent xs hlen₁ hnd hne₁ =
          ((G.toTreeSequent xs hlen hnd hne).insertAnt _
            ((G.toTreeSequent xs hlen hnd hne).mem_labels_of_mem_con hcS) φ).insertCon _
            (by rw [TreeSequent.labels_insertAnt]; exact
              (G.toTreeSequent xs hlen hnd hne).mem_labels_of_mem_con hcS) ψ := by
        rw [heq₁]; congr 1
      obtain ⟨d₁', hL₁, hE₁⟩ := cast_exists_csgl hfull (ih₁ xs hlen₁ hnd hne₁)
      exact ⟨CSGLProof.impR_cum hcS d₁', CSGLProof.isLineLike_impR_cum hcS hL₁,
        CSGLProof.isEndActive_impR_cum hcS
          ((G.isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl) hE₁⟩
  | @boxL G G₁ G₀ Z W φ hG hbox hG₁ _ ih₁ =>
      intro xs hlen hnd hne; subst hG hG₁
      obtain ⟨x, hrelS, hboxS⟩ := penultimate_edge_and_ant hlen hnd hne hbox
      have hlen₁ : xs.length = (G₀.snoc (insertFormula φ Z) W).length := by simpa using hlen
      have hne₁ : (G₀.snoc (insertFormula φ Z) W).length = 1 →
          (G₀.snoc (insertFormula φ Z) W).HasNonemptyLast :=
        fun _ ↦ Or.inl ⟨φ, mem_insertFormula_self φ Z⟩
      obtain ⟨d₁', hL₁, hE₁⟩ := cast_exists_csgl
        (toTreeSequent_eq_insertAnt_last hlen hnd hne
          (G' := G₀.snoc (insertFormula φ Z) W) rfl φ rfl rfl hlen₁ hne₁)
        (ih₁ xs hlen₁ hnd hne₁)
      exact ⟨CSGLProof.boxL_cum hrelS hboxS d₁', CSGLProof.isLineLike_boxL_cum hrelS hboxS hL₁,
        CSGLProof.isEndActive_boxL_cum hrelS hboxS
          (((G₀.snoc Z W).isLeaf_toTreeSequent_iff xs hlen hnd hne).mpr rfl) hE₁⟩
  | @boxR G G₁ φ hc hG₁ _ ih₁ =>
      intro xs hlen hnd hne; subst hG₁
      set S := G.toTreeSequent xs hlen hnd hne
      have hne_xs : xs ≠ [] := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
      have hcS := mem_con_last_toTreeSequent hlen hnd hne hc
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S.labels
      have hy_xs : y ∉ xs := fun h ↦ hy ((G.labels_toTreeSequent xs hlen hnd hne).mpr h)
      have hnd' : (xs ++ [y]).Nodup := List.nodup_append.mpr
        ⟨hnd, List.nodup_singleton y, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun heq ↦ hy_xs (heq ▸ ha)⟩
      have hlen₁ : (xs ++ [y]).length = (G.snoc {φ.box} {φ}).length := by simp [hlen]
      have hne₁ : (G.snoc {φ.box} {φ}).length = 1 → (G.snoc {φ.box} {φ}).HasNonemptyLast :=
        fun _ ↦ Or.inl ⟨φ.box, Finset.mem_singleton_self _⟩
      have hS₁_eq := toTreeSequent_snoc_extendBoxDB hlen hnd hne hy φ
        (hx_mem := S.mem_labels_of_mem_con hcS) hnd' hlen₁ hne₁
      obtain ⟨d₁', hL₁, hE₁⟩ := cast_exists_csgl hS₁_eq (ih₁ (xs ++ [y]) hlen₁ hnd' hne₁)
      exact ⟨CSGLProof.boxR_cum hcS hy d₁',
        CSGLProof.isLineLike_boxR_cum hcS hy (G.isLine_toTreeSequent xs hlen hnd hne) hL₁,
        CSGLProof.isEndActive_boxR_cum hcS hy hE₁⟩

/-- Forward translation: every `LNSCalcProof` of `G` translates to a line-like, end-active
$\mathsf{CSGL}$ proof of `G.toTreeSequent` over any duplicate-free label chain. -/
noncomputable def toCSGLProof [Infinite Lab] {G : LinearNestedSequent Atm} (d : LNSCalcProof G)
    (xs : List Lab) (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) :
    {p : CSGLProof (G.toTreeSequent xs hlen hnd hneSingle) // p.IsLineLike ∧ p.IsEndActive} :=
  ⟨Classical.choose (d.toCSGLProof_aux xs hlen hnd hneSingle),
    Classical.choose_spec (d.toCSGLProof_aux xs hlen hnd hneSingle)⟩

end LNSCalcProof

/-- Semantic soundness of the linear nested sequent calculus: every provable linear nested sequent
is valid across all `GLModel`s. -/
theorem lnsCalcProof_sound {G : LinearNestedSequent Atm} (d : LNSCalcProof G) : G.IsValid := by
  classical
  let xs : List ℕ := List.range G.length
  by_cases hne1 : G.length = 1 → G.HasNonemptyLast
  · exact (G.isValid_toTreeSequent_iff xs List.length_range List.nodup_range hne1).mp
      (d.toCSGLProof xs List.length_range List.nodup_range hne1).1.isValid
  · push Not at hne1; obtain ⟨hlen1, hemp⟩ := hne1; exfalso
    have hpre : G.prefixComps = [] := List.length_eq_zero_iff.mp (by
      rw [LinearNestedSequent.length_def] at hlen1; omega)
    have hA_emp : G.lastAnt = ∅ := Finset.not_nonempty_iff_eq_empty.mp (not_or.mp hemp).1
    have hC_emp : G.lastCon = ∅ := Finset.not_nonempty_iff_eq_empty.mp (not_or.mp hemp).2
    cases d with
    | id1 _ h _ | id2 _ h _ | botL h | impL _ _ _ _ h _ _ _ _ _ _ => simp [hA_emp] at h
    | impR _ _ _ h _ _ _ | boxR _ h _ _ => simp [hC_emp] at h
    | fourL G₀ _ _ _ hG _ _ _ | boxL G₀ _ _ _ hG _ _ _ =>
        have := congrArg LinearNestedSequent.prefixComps hG; rw [hpre] at this
        exact G₀.toList_ne_nil (by simpa using this.symm)

/-- Soundness of the extracted linear nested sequent calculus for formulas: if $\vdash \varphi$
is provable in `LNSCalcProof`, then $\varphi$ is valid in Gödel–Löb logic. -/
theorem lnsCalc_sound (φ : Formula Atm)
    (h : Nonempty (LNSCalcProof (LinearNestedSequent.init φ))) : φ.IsValid :=
  (LinearNestedSequent.isValid_init_iff φ).mp (lnsCalcProof_sound (Classical.choice h))

end LinearNestedCalculus

section BackwardAndExtraction

universe u v
variable {Atm : Type u} {Lab : Type v}

/-- Backward translation: every line-like, end-active $\mathsf{CSGL}$ proof translates to an
`LNSCalcProof` of the corresponding linear nested sequent. -/
noncomputable def CSGLProof.toLNSCalcProof {S : TreeSequent Atm Lab} (d : CSGLProof S)
    (hL : d.IsLineLike) (hE : d.IsEndActive) : LNSCalcProof (S.toLNS hL.conclusion_isLine) :=
  match d with
  | .id1 x p ha hc =>
      have hx := (S.isLeaf_iff_eq_uniqueLeaf hL.conclusion_isLine).mp hE
      .id1 p (by rw [TreeSequent.lastAnt_toLNS, mem_slice_iff, ← hx]; exact ha)
        (by rw [TreeSequent.lastCon_toLNS, mem_slice_iff, ← hx]; exact hc)
  | .id2 x φ ha hc =>
      have hx := (S.isLeaf_iff_eq_uniqueLeaf hL.conclusion_isLine).mp hE
      .id2 φ (by rw [TreeSequent.lastAnt_toLNS, mem_slice_iff, ← hx]; exact ha)
        (by rw [TreeSequent.lastCon_toLNS, mem_slice_iff, ← hx]; exact hc)
  | .botL x ha =>
      have hx := (S.isLeaf_iff_eq_uniqueLeaf hL.conclusion_isLine).mp hE
      .botL (by rw [TreeSequent.lastAnt_toLNS, mem_slice_iff, ← hx]; exact ha)
  | @CSGLProof.impL _ _ _ S₁ S₂ Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d₁ d₂ =>
      have hS := hL.conclusion_isLine
      have hx_mem : x ∈ S.labels := S.mem_labels_of_mem_ant (ha ▸ mem_insertForm_self x _ Γ)
      have hxLeaf : S.IsLeaf x := ⟨hx_mem, fun w hw ↦ hE.1.2 w (hr₁ ▸ hw)⟩
      have ha_mem : φ.imp ψ ∈ (S.toLNS hS).lastAnt := by
        rw [S.lastAnt_toLNS hS, mem_slice_iff, ← (S.isLeaf_iff_eq_uniqueLeaf hS).mp hxLeaf, ha]
        exact mem_insertForm_self x (φ.imp ψ) Γ
      let G₁' : LinearNestedSequent Atm :=
        ⟨(S.toLNS hS).prefixComps, (S.toLNS hS).lastAnt, insertFormula φ (S.toLNS hS).lastCon⟩
      let G₂' : LinearNestedSequent Atm :=
        ⟨(S.toLNS hS).prefixComps, insertFormula ψ (S.toLNS hS).lastAnt, (S.toLNS hS).lastCon⟩
      have hw_ant : (S₁.toLNS hL.2.1.conclusion_isLine).IsWeakeningOf G₂' := by
        have hw := toLNS_weakening_of_subset hL.2.1.conclusion_isLine
          ((S.isLine_insertAnt_iff x hx_mem ψ).mpr hS) hr₁ (fun q hq ↦ by
            rcases mem_insertForm_iff.mp (ha₁ ▸ hq) with rfl | hΓ
            · exact mem_insertForm_self x ψ S.ant
            · exact subset_insertForm x ψ S.ant (ha ▸ subset_insertForm x (φ.imp ψ) Γ hΓ))
          (hc₁ ▸ Finset.Subset.refl _)
        rwa [toLNS_insertAnt_leaf hS hxLeaf ψ] at hw
      have hw_con : (S₂.toLNS hL.2.2.conclusion_isLine).IsWeakeningOf G₁' := by
        have hw := toLNS_weakening_of_subset hL.2.2.conclusion_isLine
          ((S.isLine_insertCon_iff x hx_mem φ).mpr hS) hr₂
          (fun q hq ↦ ha ▸ subset_insertForm x (φ.imp ψ) Γ (ha₂ ▸ hq))
          (hc₂ ▸ Finset.Subset.refl _)
        rwa [toLNS_insertCon_leaf hS hxLeaf φ] at hw
      .impL (G₁ := G₁') (G₂ := G₂') φ ψ rfl rfl ha_mem rfl rfl rfl rfl
        ((d₂.toLNSCalcProof hL.2.2 hE.2.2.2).wk hw_con)
        ((d₁.toLNSCalcProof hL.2.1 hE.2.2.1).wk hw_ant)
  | @CSGLProof.fourL _ _ _ S₁ x y φ hxy hbox hr₁ ha₁ hc₁ d₁ =>
      have hS := hL.conclusion_isLine
      have hyLeaf : S.IsLeaf y := ⟨S.snd_mem_labels_of_mem_rel hxy, fun w hw ↦ hE.1.2 w (hr₁ ▸ hw)⟩
      have hex :=
        mem_lineWalk_rel_unique_parent hS ((S.isLeaf_iff_eq_uniqueLeaf hS).mp hyLeaf ▸ hxy)
      let G₀ := Classical.choose hex; have hG₀ := Classical.choose_spec hex
      have hw : (S₁.toLNS hL.2.conclusion_isLine).IsWeakeningOf
          (G₀.snoc (insertFormula φ.box (slice S.ant (S.uniqueLeaf hS)))
            (slice S.con (S.uniqueLeaf hS))) := by
        rw [← toLNS_snoc_insertAnt hS hyLeaf φ.box hG₀.1]
        exact toLNS_weakening_of_subset hL.2.conclusion_isLine _ hr₁
          (ha₁ ▸ Finset.Subset.refl _) (hc₁ ▸ Finset.Subset.refl _)
      .fourL G₀ (slice S.ant (S.uniqueLeaf hS)) (slice S.con (S.uniqueLeaf hS)) φ hG₀.1
        (hG₀.2 φ.box hbox) rfl ((d₁.toLNSCalcProof hL.2 hE.2).wk hw)
  | @CSGLProof.impR _ _ _ S₁ Δ x φ ψ hcon hr₁ ha₁ hc₁ d₁ =>
      have hS := hL.conclusion_isLine
      have hx_mem : x ∈ S.labels := S.mem_labels_of_mem_con (hcon ▸ mem_insertForm_self x _ Δ)
      have hxLeaf : S.IsLeaf x := ⟨hx_mem, fun w hw ↦ hE.1.2 w (hr₁ ▸ hw)⟩
      have hc_mem : φ.imp ψ ∈ (S.toLNS hS).lastCon := by
        rw [S.lastCon_toLNS hS, mem_slice_iff, ← (S.isLeaf_iff_eq_uniqueLeaf hS).mp hxLeaf, hcon]
        exact mem_insertForm_self x (φ.imp ψ) Δ
      let SMid := S.insertAnt x hx_mem φ
      have hLMid : SMid.IsLine := (S.isLine_insertAnt_iff x hx_mem φ).mpr hS
      have hxLeafMid : SMid.IsLeaf x := (S.isLeaf_insertAnt_iff x hx_mem φ).mpr hxLeaf
      let S₂ := SMid.insertCon x hxLeafMid.1 ψ
      have hLS₂ : S₂.IsLine := (SMid.isLine_insertCon_iff x hxLeafMid.1 ψ).mpr hLMid
      let G₁' : LinearNestedSequent Atm :=
        ⟨(S.toLNS hS).prefixComps, insertFormula φ (S.toLNS hS).lastAnt,
          insertFormula ψ (S.toLNS hS).lastCon⟩
      have hw : (S₁.toLNS hL.2.conclusion_isLine).IsWeakeningOf G₁' := by
        rw [← show S₂.toLNS hLS₂ = G₁' by
          rw [toLNS_insertCon_leaf hLMid hxLeafMid ψ, toLNS_insertAnt_leaf hS hxLeaf φ]]
        refine toLNS_weakening_of_subset hL.2.conclusion_isLine hLS₂ hr₁
          (ha₁ ▸ Finset.Subset.refl _) fun q hq ↦ ?_
        rcases mem_insertForm_iff.mp (hc₁ ▸ hq) with rfl | hΔ
        · exact mem_insertForm_self x ψ S.con
        · exact subset_insertForm x ψ S.con (hcon ▸ subset_insertForm x (φ.imp ψ) Δ hΔ)
      .impR (G₁ := G₁') φ ψ rfl hc_mem rfl rfl ((d₁.toLNSCalcProof hL.2 hE.2).wk hw)
  | @CSGLProof.boxL _ _ _ S₁ x y φ hxy hbox hr₁ ha₁ hc₁ d₁ =>
      have hS := hL.conclusion_isLine
      have hyLeaf : S.IsLeaf y := ⟨S.snd_mem_labels_of_mem_rel hxy, fun w hw ↦ hE.1.2 w (hr₁ ▸ hw)⟩
      have hex :=
        mem_lineWalk_rel_unique_parent hS ((S.isLeaf_iff_eq_uniqueLeaf hS).mp hyLeaf ▸ hxy)
      let G₀ := Classical.choose hex; have hG₀ := Classical.choose_spec hex
      have hw : (S₁.toLNS hL.2.conclusion_isLine).IsWeakeningOf
          (G₀.snoc (insertFormula φ (slice S.ant (S.uniqueLeaf hS)))
            (slice S.con (S.uniqueLeaf hS))) := by
        rw [← toLNS_snoc_insertAnt hS hyLeaf φ hG₀.1]
        exact toLNS_weakening_of_subset hL.2.conclusion_isLine _ hr₁
          (ha₁ ▸ Finset.Subset.refl _) (hc₁ ▸ Finset.Subset.refl _)
      .boxL G₀ (slice S.ant (S.uniqueLeaf hS)) (slice S.con (S.uniqueLeaf hS)) φ hG₀.1
        (hG₀.2 φ.box hbox) rfl ((d₁.toLNSCalcProof hL.2 hE.2).wk hw)
  | @CSGLProof.boxR _ _ _ S₁ Δ x y φ hy hcon hr₁ ha₁ hc₁ d₁ =>
      have hS := hL.conclusion_isLine; have hS₁ := hL.2.conclusion_isLine
      have hxLeaf : S.IsLeaf x := ⟨S.mem_labels_of_mem_con (hcon ▸ mem_insertForm_self x _ Δ),
        fun z hxz ↦ by
          have hout := TreeSequent.isLine_iff_outDegree_le_one.mp hS₁ x
            (S₁.fst_mem_labels_of_mem_rel (hr₁ ▸ mem_insertEdge_self x y S.rel)) z y
            (hr₁ ▸ subset_insertEdge x y S.rel hxz) (hr₁ ▸ mem_insertEdge_self x y S.rel)
          exact hy (hout ▸ S.snd_mem_labels_of_mem_rel hxz)⟩
      have hc_mem : φ.box ∈ (S.toLNS hS).lastCon := by
        rw [S.lastCon_toLNS hS, mem_slice_iff, ← (S.isLeaf_iff_eq_uniqueLeaf hS).mp hxLeaf, hcon]
        exact mem_insertForm_self x φ.box Δ
      have hw : (S₁.toLNS hS₁).IsWeakeningOf ((S.toLNS hS).snoc {φ.box} {φ}) := by
        rw [← toLNS_extendBoxDB hS hxLeaf hy φ]
        refine toLNS_weakening_of_subset hS₁ (hS.extendBoxDB hxLeaf hy φ) hr₁
          (ha₁ ▸ Finset.Subset.refl _) fun q hq ↦ ?_
        rcases mem_insertForm_iff.mp (hc₁ ▸ hq) with rfl | hΔ
        · exact mem_insertForm_self y φ S.con
        · exact subset_insertForm y φ S.con (hcon ▸ subset_insertForm x φ.box Δ hΔ)
      .boxR φ hc_mem rfl ((d₁.toLNSCalcProof hL.2 hE.2).wk hw)

/-- Extraction of a line-like, end-active $\mathsf{CSGL}$ proof from any successful `EvalProve`
execution trace on an interior-saturated line tree sequent. -/
theorem csglProof_of_evalProve_true {S : TreeSequent Atm Lab} {b : Bool}
    (hEval : EvalProve S b) (hb : b = true) (hL : S.IsLine) (hInt : S.IsInteriorSaturated) :
    ∃ d : CSGLProof S, d.IsLineLike ∧ d.IsEndActive := by
  induction hEval with
  | init hInit =>
      obtain ⟨x, hxLeaf, ⟨p, ha, hc⟩ | ⟨φ, ha, hc⟩ | hbot⟩ :=
        hInt.isLeafInitial_of_isInitial hInit
      · exact ⟨.id1 x p ha hc, hL, hxLeaf⟩
      · exact ⟨.id2 x φ ha hc, hL, hxLeaf⟩
      · exact ⟨.botL x hbot, hL, hxLeaf⟩
  | stable _ | impL_short _ _ _ _ _ _ _ => cases hb
  | impL _ _ hmem hψ hφ _ _ ih₁ ih₂ =>
      obtain ⟨hb₁, hb₂⟩ := Bool.and_eq_true_iff.mp hb
      have hxLeaf := hInt.isLeaf_of_impL hmem hψ hφ
      obtain ⟨d₁, hL₁, hE₁⟩ := ih₁ hb₁ ((TreeSequent.isLine_insertAnt_iff _ _ _ _).mpr hL)
        (hInt.insertAnt_of_isLeaf hxLeaf _)
      obtain ⟨d₂, hL₂, hE₂⟩ := ih₂ hb₂ ((TreeSequent.isLine_insertCon_iff _ _ _ _).mpr hL)
        (hInt.insertCon_of_isLeaf hxLeaf _)
      exact ⟨CSGLProof.impL_cum hmem d₁ d₂, CSGLProof.isLineLike_impL_cum hmem hL₁ hL₂,
        CSGLProof.isEndActive_impL_cum hmem hxLeaf hE₁ hE₂⟩
  | @impR S₀ x φ ψ _ _ _ hmem hcond _ ih =>
      have hxLeaf := hInt.isLeaf_of_impR hmem hcond
      have hL₁ := (S₀.isLine_insertAnt_iff x hxLeaf.1 φ).mpr hL
      have hxLeaf₁ := (S₀.isLeaf_insertAnt_iff x hxLeaf.1 φ).mpr hxLeaf
      obtain ⟨d₁, hL_d₁, hE_d₁⟩ := ih hb ((TreeSequent.isLine_insertCon_iff _ _ _ _).mpr hL₁)
        ((hInt.insertAnt_of_isLeaf hxLeaf φ).insertCon_of_isLeaf hxLeaf₁ ψ)
      exact ⟨CSGLProof.impR_cum hmem d₁, CSGLProof.isLineLike_impR_cum hmem hL_d₁,
        CSGLProof.isEndActive_impR_cum hmem hxLeaf hE_d₁⟩
  | @box4L S₀ x y φ _ _ _ hant hrel hcond _ ih =>
      have hyLeaf := hInt.isLeaf_of_box4L hant hrel hcond
      set S₁ := S₀.insertAnt y hyLeaf.1 φ.box
      have hL₁ : S₁.IsLine := (S₀.isLine_insertAnt_iff y hyLeaf.1 φ.box).mpr hL
      have hyLeaf₁ : S₁.IsLeaf y := (S₀.isLeaf_insertAnt_iff y hyLeaf.1 φ.box).mpr hyLeaf
      obtain ⟨d₁, hL_d₁, hE_d₁⟩ := ih hb ((S₁.isLine_insertAnt_iff y hyLeaf₁.1 φ).mpr hL₁)
        ((hInt.insertAnt_of_isLeaf hyLeaf φ.box).insertAnt_of_isLeaf hyLeaf₁ φ)
      have hrel₁ : (x, y) ∈ S₁.rel := hrel
      have hant₁ : (x, φ.box) ∈ S₁.ant := subset_insertForm y φ.box S₀.ant hant
      exact ⟨CSGLProof.fourL_cum hrel hant (CSGLProof.boxL_cum hrel₁ hant₁ d₁),
        CSGLProof.isLineLike_fourL_cum hrel hant (CSGLProof.isLineLike_boxL_cum hrel₁ hant₁ hL_d₁),
        CSGLProof.isEndActive_fourL_cum hrel hant hyLeaf
          (CSGLProof.isEndActive_boxL_cum hrel₁ hant₁ hyLeaf₁ hE_d₁)⟩
  | boxDB branches hSat _ _ hValid _ ih =>
      obtain ⟨⟨x, φ, y, b'⟩, hmem, hb'⟩ := List.any_eq_true.mp hb
      obtain ⟨hxLeaf, hcon, hy⟩ := hValid x φ y b' hmem
      obtain ⟨d₁, hL₁, hE₁⟩ := ih x φ y b' hmem hb' (hL.extendBoxDB hxLeaf hy φ)
        (hSat.isInteriorSaturated_extendBoxDB hxLeaf hy φ)
      exact ⟨CSGLProof.boxR_cum hcon hy d₁, CSGLProof.isLineLike_boxR_cum hcon hy hL hL₁,
        CSGLProof.isEndActive_boxR_cum hcon hy hE₁⟩
  | boxDB_short hSat _ hxLeaf hcon hy _ ih =>
      obtain ⟨d₁, hL₁, hE₁⟩ := ih rfl (hL.extendBoxDB hxLeaf hy _)
        (hSat.isInteriorSaturated_extendBoxDB hxLeaf hy _)
      exact ⟨CSGLProof.boxR_cum hcon hy d₁, CSGLProof.isLineLike_boxR_cum hcon hy hL hL₁,
        CSGLProof.isEndActive_boxR_cum hcon hy hE₁⟩

/-- Extraction of a line-like, end-active $\mathsf{CSGL}$ proof whenever `prove S = true` on an
interior-saturated line tree sequent `S`. -/
theorem csglProof_of_prove_eq_true [Infinite Lab] {S : TreeSequent Atm Lab}
    (hp : prove S = true) (hL : S.IsLine) (hInt : S.IsInteriorSaturated) :
    ∃ d : CSGLProof S, d.IsLineLike ∧ d.IsEndActive :=
  csglProof_of_evalProve_true (evalProve_prove S) hp hL hInt

/-- Extraction of an `LNSCalcProof` for `S.toLNS hL` whenever `prove S = true` on an
interior-saturated line tree sequent `S`. -/
theorem lnsCalcProof_of_prove_line [Infinite Lab] {S : TreeSequent Atm Lab}
    (hp : prove S = true) (hL : S.IsLine) (hInt : S.IsInteriorSaturated) :
    Nonempty (LNSCalcProof (S.toLNS hL)) := by
  obtain ⟨d, hLd, hEd⟩ := csglProof_of_prove_eq_true hp hL hInt
  exact ⟨d.toLNSCalcProof hLd hEd⟩

/-- Direct extraction of a linear nested sequent proof of $\vdash \varphi$ whenever proof-search
succeeds on the initial sequent $\vdash x : \varphi$. -/
theorem lnsCalcProof_of_prove_eq_true [Infinite Lab] (x : Lab) (φ : Formula Atm)
    (hp : prove (TreeSequent.initSequent x φ) = true) :
    Nonempty (LNSCalcProof (LinearNestedSequent.init φ)) := by
  have h := lnsCalcProof_of_prove_line hp (TreeSequent.isLine_initSequent x φ)
    (TreeSequent.isInteriorSaturated_initSequent x φ)
  rwa [TreeSequent.toLNS_initSequent x φ] at h

/-- Direct extraction of a linear nested sequent proof of $\vdash \varphi$ from cumulative
provability `CanProve (initSequent x φ)`. -/
theorem lnsCalcProof_of_canProve_initSequent [Infinite Lab] (x : Lab) (φ : Formula Atm)
    (h : CanProve (TreeSequent.initSequent x φ)) :
    Nonempty (LNSCalcProof (LinearNestedSequent.init φ)) :=
  lnsCalcProof_of_prove_eq_true x φ ((prove_eq_true_iff_canProve _).mpr h)

/-- Concrete non-vacuity witness: extracting an `LNSCalcProof` of Löb's axiom
$\vdash \Box(\Box p \to p) \to \Box p$ from `prove` and certifying its validity. -/
theorem lnsCalcProof_lob_witness (p : Atm) :
    let lob : Formula Atm := (((Formula.var p).box.imp (.var p)).box.imp (Formula.var p).box)
    Nonempty (LNSCalcProof (LinearNestedSequent.init lob)) ∧ lob.IsValid := by
  intro lob
  have hLNS : Nonempty (LNSCalcProof (LinearNestedSequent.init lob)) :=
    lnsCalcProof_of_prove_eq_true (Lab := ℕ) 0 lob (prove_initSequent_lob_var 0 p)
  exact ⟨hLNS, lnsCalc_sound lob hLNS⟩

end BackwardAndExtraction

end Papers.arxiv_2606_03484
