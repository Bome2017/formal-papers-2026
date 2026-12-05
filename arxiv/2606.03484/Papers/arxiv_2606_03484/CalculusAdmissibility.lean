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
import Mathlib.Tactic.FinCases

/-!
# Structural Properties of $\mathsf{CSGL}$: Weakening and Invertibility

This module formalizes height-preserving admissibility of weakening (`CSGLProof.wk_hp`,
`isHPAdmissible_wkRule`) and height-preserving invertibility of $\mathsf{4L}$, $\Box\mathsf{L}$,
$\to\mathsf{R}$, and $\to\mathsf{L}$ (`CSGLProof.fourL_inv_hp`, `CSGLProof.boxL_inv_hp`,
`CSGLProof.impR_inv_hp`, `CSGLProof.impL_inv_left_hp`, `CSGLProof.impL_inv_right_hp`, and the
corresponding `SequentRule.IsHPInvertible` theorems) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.CSGLProof.wk_hp`, `Papers.arxiv_2606_03484.isHPAdmissible_wkRule`:
  height-preserving weakening admissibility.
- `Papers.arxiv_2606_03484.isHPInvertible_fourLRule`,
  `Papers.arxiv_2606_03484.isHPInvertible_boxLRule`,
  `Papers.arxiv_2606_03484.isHPInvertible_impRRule`,
  `Papers.arxiv_2606_03484.isHPInvertible_impLRule`: height-preserving rule invertibility.

## Source correspondence

- `sec-tree-sequents.tex`: `CSGLProof.wk_hp`, `isHPAdmissible_wkRule`,
  `isHPInvertible_fourLRule`, `isHPInvertible_boxLRule`, `isHPInvertible_impRRule`, and
  `isHPInvertible_impLRule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03484

section StructuralPropertiesPart1

universe u v

variable {Atm : Type u} {Lab : Type v}

namespace CSGLProof

/-- General identity admissibility: every tree sequent containing $x : \varphi$ in both its
antecedent and consequent admits a $\mathsf{CSGL}$ proof. -/
noncomputable def id_general {S : TreeSequent Atm Lab} (x : Lab) (φ : Formula Atm)
    (ha : (x, φ) ∈ S.ant) (hc : (x, φ) ∈ S.con) : CSGLProof S :=
  match φ with
  | .var p => .id1 x p ha hc
  | .bot => .botL x ha
  | .box ψ => .id2 x ψ ha hc
  | .imp ψ₁ ψ₂ =>
      have hx : x ∈ S.labels := S.mem_labels_of_mem_ant ha
      let S₁ := (S.insertAnt x hx ψ₁).insertCon x (by rw [S.labels_insertAnt]; exact hx) ψ₂
      impR_cum hc <|
        impL_cum (subset_insertForm x ψ₁ S.ant ha)
          (id_general x ψ₂ (mem_insertForm_self x ψ₂ S₁.ant) (mem_insertForm_self x ψ₂ S.con))
          (id_general x ψ₁ (mem_insertForm_self x ψ₁ S.ant) (mem_insertForm_self x ψ₁ S₁.con))

private lemma wk_hp_aux [Infinite Lab] : ∀ (n : ℕ) {S S' : TreeSequent Atm Lab}
    (d : CSGLProof S), d.height ≤ n → S.rel ⊆ S'.rel → S.ant ⊆ S'.ant → S.con ⊆ S'.con →
    ∃ d' : CSGLProof S', d'.height ≤ d.height := by
  intro n; induction n with
  | zero => intro _ _ d hd; exact False.elim (Nat.not_le_of_gt d.height_pos hd)
  | succ n ih =>
      intro S S' d hd hrel hant hcon
      cases d with
      | id1 x p ha hc => exact ⟨.id1 (S := S') x p (hant ha) (hcon hc), le_rfl⟩
      | id2 x φ ha hc => exact ⟨.id2 (S := S') x φ (hant ha) (hcon hc), le_rfl⟩
      | botL x ha => exact ⟨.botL (S := S') x (hant ha), le_rfl⟩
      | impL Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d₁ d₂ =>
          simp only [height_impL] at hd
          have hx_imp : (x, φ.imp ψ) ∈ S'.ant := hant (ha ▸ mem_insertForm_self x (φ.imp ψ) Γ)
          have hΓ : Γ ⊆ S'.ant := fun _ hm ↦ hant (ha ▸ subset_insertForm x (φ.imp ψ) Γ hm)
          have hx' : x ∈ S'.labels := S'.mem_labels_of_mem_ant hx_imp
          obtain ⟨d₁', hd₁'⟩ := ih d₁ (by omega) (S' := S'.insertAnt x hx' ψ) (hr₁ ▸ hrel)
            (fun p hm ↦ by
              rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with rfl | hmΓ
              · exact mem_insertForm_self x ψ S'.ant
              · exact subset_insertForm x ψ S'.ant (hΓ hmΓ))
            (hc₁ ▸ hcon)
          obtain ⟨d₂', hd₂'⟩ := ih d₂ (by omega) (S' := S'.insertCon x hx' φ) (hr₂ ▸ hrel)
            (ha₂ ▸ hΓ)
            (fun p hm ↦ by
              rcases mem_insertForm_iff.mp (hc₂ ▸ hm) with rfl | hmC
              · exact mem_insertForm_self x φ S'.con
              · exact subset_insertForm x φ S'.con (hcon hmC))
          exact ⟨impL_cum hx_imp d₁' d₂', by simp only [height_impL_cum, height_impL]; omega⟩
      | fourL x y φ hxy hbox hr₁ ha₁ hc₁ d₁ =>
          simp only [height_fourL] at hd
          have hxy' : (x, y) ∈ S'.rel := hrel hxy
          obtain ⟨d₁', hd₁'⟩ := ih d₁ (by omega)
            (S' := S'.insertAnt y (S'.snd_mem_labels_of_mem_rel hxy') φ.box) (hr₁ ▸ hrel)
            (fun p hm ↦ by
              rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with rfl | hmA
              · exact mem_insertForm_self y φ.box S'.ant
              · exact subset_insertForm y φ.box S'.ant (hant hmA))
            (hc₁ ▸ hcon)
          exact ⟨fourL_cum hxy' (hant hbox) d₁',
            by simp only [height_fourL_cum, height_fourL]; omega⟩
      | impR Δ x φ ψ hcon_eq hr₁ ha₁ hc₁ d₁ =>
          simp only [height_impR] at hd
          have hx_imp : (x, φ.imp ψ) ∈ S'.con := hcon (hcon_eq ▸ mem_insertForm_self x (φ.imp ψ) Δ)
          have hΔ : Δ ⊆ S'.con := fun _ hm ↦ hcon (hcon_eq ▸ subset_insertForm x (φ.imp ψ) Δ hm)
          have hx' : x ∈ S'.labels := S'.mem_labels_of_mem_con hx_imp
          obtain ⟨d₁', hd₁'⟩ := ih d₁ (by omega)
            (S' := (S'.insertAnt x hx' φ).insertCon x (by rw [S'.labels_insertAnt]; exact hx') ψ)
            (hr₁ ▸ hrel)
            (fun p hm ↦ by
              rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with rfl | hmA
              · exact mem_insertForm_self x φ S'.ant
              · exact subset_insertForm x φ S'.ant (hant hmA))
            (fun p hm ↦ by
              rcases mem_insertForm_iff.mp (hc₁ ▸ hm) with rfl | hmΔ
              · exact mem_insertForm_self x ψ S'.con
              · exact subset_insertForm x ψ S'.con (hΔ hmΔ))
          exact ⟨impR_cum hx_imp d₁', by simp only [height_impR_cum, height_impR]; omega⟩
      | boxL x y φ hxy hbox hr₁ ha₁ hc₁ d₁ =>
          simp only [height_boxL] at hd
          have hxy' : (x, y) ∈ S'.rel := hrel hxy
          obtain ⟨d₁', hd₁'⟩ := ih d₁ (by omega)
            (S' := S'.insertAnt y (S'.snd_mem_labels_of_mem_rel hxy') φ) (hr₁ ▸ hrel)
            (fun p hm ↦ by
              rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with rfl | hmA
              · exact mem_insertForm_self y φ S'.ant
              · exact subset_insertForm y φ S'.ant (hant hmA))
            (hc₁ ▸ hcon)
          exact ⟨boxL_cum hxy' (hant hbox) d₁', by simp only [height_boxL_cum, height_boxL]; omega⟩
      | @boxR _ S₁ Δ x y φ hy hcon_eq hr₁ ha₁ hc₁ d₁ =>
          classical
          simp only [height_boxR] at hd
          have hx_box : (x, φ.box) ∈ S.con := hcon_eq ▸ mem_insertForm_self x φ.box Δ
          have hx_S : x ∈ S.labels := S.mem_labels_of_mem_con hx_box
          have hx_box' : (x, φ.box) ∈ S'.con := hcon hx_box
          have hΔ : Δ ⊆ S.con := fun _ hm ↦ hcon_eq ▸ subset_insertForm x φ.box Δ hm
          obtain ⟨y', hy'_avoid⟩ := Infinite.exists_notMem_finset (S'.labels ∪ insert y S.labels)
          have hy'_S' : y' ∉ S'.labels := fun hm ↦ hy'_avoid (Finset.mem_union_left _ hm)
          have hy'_S : y' ∉ S.labels := fun hm ↦
            hy'_avoid (Finset.mem_union_right _ (Finset.mem_insert_of_mem hm))
          let σ : Lab ≃ Lab := Equiv.swap y y'
          have hσ_fix : ∀ z ∈ S.labels, σ z = z := fun z hz ↦
            Equiv.swap_apply_of_ne_of_ne (fun hzy ↦ hy (hzy ▸ hz)) (fun hzy' ↦ hy'_S (hzy' ▸ hz))
          have hσ_symm : ∀ {a : Lab}, σ.symm a ∈ S.labels → σ.symm a = a := fun {a} haS ↦ by
            have := hσ_fix (σ.symm a) haS
            rw [σ.apply_symm_apply] at this
            exact this.symm
          let T₁' := ((S'.extendLeaf x y' (S'.mem_labels_of_mem_con hx_box') hy'_S').insertAnt y'
            ((S'.mem_labels_extendLeaf_iff x y' (S'.mem_labels_of_mem_con hx_box') hy'_S').mpr
              (Or.inl rfl)) φ.box).insertCon y'
            (by
              rw [TreeSequent.labels_insertAnt]
              exact (S'.mem_labels_extendLeaf_iff x y' (S'.mem_labels_of_mem_con hx_box')
                hy'_S').mpr (Or.inl rfl)) φ
          obtain ⟨d₁', hd₁'⟩ := ih (d₁.mapLabels σ) (by simp only [height_mapLabels]; omega)
            (S' := T₁')
            (fun ⟨a, b⟩ hab ↦ by
              rw [TreeSequent.mem_rel_mapLabels_iff] at hab
              rcases mem_insertEdge_iff.mp (hr₁ ▸ hab) with hpair | habS
              · obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
                have ha_eq : a = x := by
                  have := congrArg σ ha; simpa [σ, hσ_fix x hx_S] using this
                have hb_eq : b = y' := by have := congrArg σ hb; simpa [σ] using this
                subst ha_eq hb_eq; exact mem_insertEdge_self a b S'.rel
              · have ha' := hσ_symm (S.fst_mem_labels_of_mem_rel habS)
                have hb' := hσ_symm (S.snd_mem_labels_of_mem_rel habS)
                rw [← ha', ← hb']; exact subset_insertEdge x y' S'.rel (hrel habS))
            (fun ⟨a, χ⟩ hm ↦ by
              rw [TreeSequent.mem_ant_mapLabels_iff] at hm
              rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hpair | hmA
              · obtain ⟨ha, hχ⟩ := Prod.mk.inj hpair
                have ha_eq : a = y' := by have := congrArg σ ha; simpa [σ] using this
                subst ha_eq; rw [hχ]; exact mem_insertForm_self a φ.box S'.ant
              · rw [← hσ_symm (S.mem_labels_of_mem_ant hmA)]
                exact subset_insertForm y' φ.box S'.ant (hant hmA))
            (fun ⟨a, χ⟩ hm ↦ by
              rw [TreeSequent.mem_con_mapLabels_iff] at hm
              rcases mem_insertForm_iff.mp (hc₁ ▸ hm) with hpair | hmΔ
              · obtain ⟨ha, hχ⟩ := Prod.mk.inj hpair
                have ha_eq : a = y' := by have := congrArg σ ha; simpa [σ] using this
                subst ha_eq; rw [hχ]; exact mem_insertForm_self a φ S'.con
              · have hmS : (σ.symm a, χ) ∈ S.con := hΔ hmΔ
                rw [← hσ_symm (S.mem_labels_of_mem_con hmS)]
                exact subset_insertForm y' φ S'.con (hcon hmS))
          refine ⟨boxR_cum hx_box' hy'_S' d₁', ?_⟩
          simp only [height_boxR_cum, height_boxR, height_mapLabels] at hd₁' ⊢; omega

/-- Height-preserving admissibility of tree-sequent weakening $\mathsf{w}$ under infinitely many
labels. -/
theorem wk_hp [Infinite Lab] {S S' : TreeSequent Atm Lab}
    (hrel : S.rel ⊆ S'.rel) (hant : S.ant ⊆ S'.ant) (hcon : S.con ⊆ S'.con)
    (d : CSGLProof S) : ∃ d' : CSGLProof S', d'.height ≤ d.height :=
  wk_hp_aux d.height d le_rfl hrel hant hcon

/-- Height-preserving invertibility of $\mathsf{4L}$ under infinitely many labels. -/
theorem fourL_inv_hp [Infinite Lab] {S S₁ : TreeSequent Atm Lab} (y : Lab) (φ : Formula Atm)
    (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm y φ.box S.ant) (hcon₁ : S₁.con = S.con)
    (d : CSGLProof S) : ∃ d₁ : CSGLProof S₁, d₁.height ≤ d.height :=
  d.wk_hp (hrel₁ ▸ Finset.Subset.refl _) (hant₁ ▸ subset_insertForm y φ.box S.ant)
    (hcon₁ ▸ Finset.Subset.refl _)

/-- Height-preserving invertibility of $\Box\mathsf{L}$ under infinitely many labels. -/
theorem boxL_inv_hp [Infinite Lab] {S S₁ : TreeSequent Atm Lab} (y : Lab) (φ : Formula Atm)
    (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm y φ S.ant) (hcon₁ : S₁.con = S.con)
    (d : CSGLProof S) : ∃ d₁ : CSGLProof S₁, d₁.height ≤ d.height :=
  d.wk_hp (hrel₁ ▸ Finset.Subset.refl _) (hant₁ ▸ subset_insertForm y φ S.ant)
    (hcon₁ ▸ Finset.Subset.refl _)

/-- Height-preserving invertibility of $\to\mathsf{R}$ under infinitely many labels. -/
theorem impR_inv_hp [Infinite Lab] {S S₁ : TreeSequent Atm Lab}
    (Δ : Finset (Lab × Formula Atm)) (x : Lab) (φ ψ : Formula Atm)
    (hcon : S.con = insertForm x (φ.imp ψ) Δ)
    (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm x φ S.ant)
    (hcon₁ : S₁.con = insertForm x ψ Δ) (d : CSGLProof S) :
    ∃ d₁ : CSGLProof S₁, d₁.height ≤ d.height := by
  induction d generalizing Δ S₁ with
  | @id1 S₀ z p ha hc =>
      have hcΔ : (z, .var p) ∈ Δ := (mem_insertForm_iff.mp (hcon ▸ hc)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have ha₁' : (z, .var p) ∈ S₁.ant := hant₁ ▸ subset_insertForm x φ S₀.ant ha
      have hc₁' : (z, .var p) ∈ S₁.con := hcon₁ ▸ subset_insertForm x ψ Δ hcΔ
      exact ⟨.id1 (S := S₁) z p ha₁' hc₁', le_rfl⟩
  | @id2 S₀ z χ ha hc =>
      have hcΔ : (z, χ.box) ∈ Δ := (mem_insertForm_iff.mp (hcon ▸ hc)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have ha₁' : (z, χ.box) ∈ S₁.ant := hant₁ ▸ subset_insertForm x φ S₀.ant ha
      have hc₁' : (z, χ.box) ∈ S₁.con := hcon₁ ▸ subset_insertForm x ψ Δ hcΔ
      exact ⟨.id2 (S := S₁) z χ ha₁' hc₁', le_rfl⟩
  | @botL S₀ z ha =>
      have ha₁' : (z, .bot) ∈ S₁.ant := hant₁ ▸ subset_insertForm x φ S₀.ant ha
      exact ⟨.botL (S := S₁) z ha₁', le_rfl⟩
  | @impL S T₁ T₂ Γ z α β hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d_l d_r ihl ihr =>
      let T₁' := T₁.mkImpRPremise Δ x φ ψ (hc₁.trans hcon)
      obtain ⟨d_l', hdl⟩ := ihl (S₁ := T₁') Δ (hc₁.trans hcon) rfl rfl rfl
      have hx_T₂ : (x, φ.imp ψ) ∈ T₂.con :=
        hc₂ ▸ subset_insertForm z α S.con (hcon ▸ mem_insertForm_self x (φ.imp ψ) Δ)
      let Δ₂ := eraseForm x (φ.imp ψ) T₂.con
      have hc₂_ih : T₂.con = insertForm x (φ.imp ψ) Δ₂ := (insertForm_eraseForm_of_mem hx_T₂).symm
      let T₂' := T₂.mkImpRPremise Δ₂ x φ ψ hc₂_ih
      obtain ⟨d_r', hdr⟩ := ihr (S₁ := T₂') Δ₂ hc₂_ih rfl rfl rfl
      have ha_S₁ : S₁.ant = insertForm z (α.imp β) (insertForm x φ Γ) := by
        rw [hant₁, ha, insertForm_comm]
      let U₂ := S₁.mkImpLPremiseRight (insertForm x φ Γ) z α β ha_S₁
      obtain ⟨d_r'', hdr'⟩ := d_r'.wk_hp (S' := U₂) (by simp [T₂', U₂, hr₂, hrel₁])
        (by simp [T₂', U₂, ha₂])
        (fun p hp ↦ by
          rcases mem_insertForm_iff.mp hp with rfl | hp₂
          · exact subset_insertForm z α S₁.con (hcon₁ ▸ mem_insertForm_self x ψ Δ)
          · obtain ⟨hne, hpT₂⟩ := mem_eraseForm_iff.mp hp₂
            rcases mem_insertForm_iff.mp (hc₂ ▸ hpT₂) with rfl | hpS
            · exact mem_insertForm_self z α S₁.con
            · exact (mem_insertForm_iff.mp (hcon ▸ hpS)).elim (False.elim ∘ hne)
                (fun hpΔ ↦ subset_insertForm z α S₁.con (hcon₁ ▸ subset_insertForm x ψ Δ hpΔ)))
      refine ⟨.impL (S := S₁) (S₁ := T₁') (S₂ := U₂) (insertForm x φ Γ) z α β
        (by simp [T₁', hr₁, hrel₁]) rfl ha_S₁ (by simp [T₁', ha₁, insertForm_comm])
        (by simp [T₁', hcon₁]) rfl rfl d_l' d_r'', ?_⟩
      change max d_l'.height d_r''.height + 1 ≤ max d_l.height d_r.height + 1; omega
  | @fourL S T₁ z w α hzw hbox hr₁ ha₁ hc₁ d_sub ih₁ =>
      let T₁' := T₁.mkImpRPremise Δ x φ ψ (hc₁.trans hcon)
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₁ := T₁') Δ (hc₁.trans hcon) rfl rfl rfl
      refine ⟨.fourL (S := S₁) (S₁ := T₁') z w α (hrel₁ ▸ hzw)
        (hant₁ ▸ subset_insertForm x φ S.ant hbox) (by simp [T₁', hr₁, hrel₁])
        (by simp [T₁', ha₁, hant₁, insertForm_comm]) (by simp [T₁', hcon₁]) d₁', ?_⟩
      change d₁'.height + 1 ≤ d_sub.height + 1; omega
  | @impR S T₁ Δ' z α β hcon' hr₁ ha₁ hc₁ d₁ ih₁ =>
      by_cases heq : (z, α.imp β) = (x, φ.imp ψ)
      · obtain ⟨rfl, hform⟩ := Prod.mk.inj heq; injection hform with hα hβ; subst hα hβ
        let Δ_ih := eraseForm z (α.imp β) T₁.con
        have hΔ_ih_sub : Δ_ih ⊆ S₁.con := fun p hp ↦ by
          obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp
          rcases mem_insertForm_iff.mp (hc₁ ▸ hpT₁) with rfl | hpΔ'
          · exact hcon₁ ▸ mem_insertForm_self z β Δ
          · have hmemS : p ∈ insertForm z (α.imp β) Δ :=
              hcon ▸ hcon' ▸ subset_insertForm z (α.imp β) Δ' hpΔ'
            exact (mem_insertForm_iff.mp hmemS).elim (False.elim ∘ hne)
              (fun hpΔ ↦ hcon₁ ▸ subset_insertForm z β Δ hpΔ)
        by_cases hmem : (z, α.imp β) ∈ T₁.con
        · have hc_ih : T₁.con = insertForm z (α.imp β) Δ_ih :=
            (insertForm_eraseForm_of_mem hmem).symm
          obtain ⟨d₁', hd₁'⟩ :=
            ih₁ (S₁ := T₁.mkImpRPremise Δ_ih z α β hc_ih) Δ_ih hc_ih rfl rfl rfl
          obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp (S' := S₁) (by simp [hr₁, hrel₁])
            (by simp [ha₁, hant₁, insertForm_idem])
            (fun p hp ↦ by
              rcases mem_insertForm_iff.mp hp with rfl | h
              · exact hcon₁ ▸ mem_insertForm_self z β Δ
              · exact hΔ_ih_sub h)
          exact ⟨d₁'', by simp only [height_impR]; omega⟩
        · obtain ⟨d₁'', hd₁''⟩ := d₁.wk_hp (S' := S₁) (hr₁.trans hrel₁.symm ▸ Finset.Subset.refl _)
            (by rw [ha₁, hant₁]) (eq_eraseForm_of_notMem hmem ▸ hΔ_ih_sub)
          exact ⟨d₁'', by simp only [height_impR]; omega⟩
      · have hz_S₁ : (z, α.imp β) ∈ S₁.con :=
          (mem_insertForm_iff.mp (hcon ▸ hcon' ▸ mem_insertForm_self z (α.imp β) Δ')).elim
            (False.elim ∘ heq) (fun h ↦ hcon₁ ▸ subset_insertForm x ψ Δ h)
        have hx_T₁ : (x, φ.imp ψ) ∈ T₁.con :=
          (mem_insertForm_iff.mp (hcon' ▸ hcon ▸ mem_insertForm_self x (φ.imp ψ) Δ)).elim
            (fun h ↦ False.elim (heq h.symm)) (fun h ↦ hc₁ ▸ subset_insertForm z β Δ' h)
        let Δ_ih := eraseForm x (φ.imp ψ) T₁.con
        have hc_ih : T₁.con = insertForm x (φ.imp ψ) Δ_ih :=
          (insertForm_eraseForm_of_mem hx_T₁).symm
        obtain ⟨d₁', hd₁'⟩ :=
          ih₁ (S₁ := T₁.mkImpRPremise Δ_ih x φ ψ hc_ih) Δ_ih hc_ih rfl rfl rfl
        have hz_lab : z ∈ S₁.labels := S₁.mem_labels_of_mem_con hz_S₁
        obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp
          (S' := (S₁.insertAnt z hz_lab α).insertCon z
            (by rw [S₁.labels_insertAnt]; exact hz_lab) β)
          (by simp [hr₁, hrel₁]) (by simp [ha₁, hant₁, insertForm_comm])
          (fun p hp ↦ by
            rcases mem_insertForm_iff.mp hp with rfl | hp_ih
            · exact subset_insertForm z β S₁.con (hcon₁ ▸ mem_insertForm_self x ψ Δ)
            · obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp_ih
              rcases mem_insertForm_iff.mp (hc₁ ▸ hpT₁) with rfl | hpΔ'
              · exact mem_insertForm_self z β S₁.con
              · exact (mem_insertForm_iff.mp
                    (hcon ▸ hcon' ▸ subset_insertForm z (α.imp β) Δ' hpΔ')).elim
                  (False.elim ∘ hne)
                  (fun hpΔ ↦ subset_insertForm z β S₁.con (hcon₁ ▸ subset_insertForm x ψ Δ hpΔ)))
        exact ⟨impR_cum hz_S₁ d₁'', by simp only [height_impR_cum, height_impR]; omega⟩
  | @boxL S T₁ z w α hzw hbox hr₁ ha₁ hc₁ d_sub ih₁ =>
      let T₁' := T₁.mkImpRPremise Δ x φ ψ (hc₁.trans hcon)
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₁ := T₁') Δ (hc₁.trans hcon) rfl rfl rfl
      refine ⟨.boxL (S := S₁) (S₁ := T₁') z w α (hrel₁ ▸ hzw)
        (hant₁ ▸ subset_insertForm x φ S.ant hbox) (by simp [T₁', hr₁, hrel₁])
        (by simp [T₁', ha₁, hant₁, insertForm_comm]) (by simp [T₁', hcon₁]) d₁', ?_⟩
      change d₁'.height + 1 ≤ d_sub.height + 1; omega
  | @boxR S T₁ Δ' z w χ hw hcon' hr₁ ha₁ hc₁ _ ih₁ =>
      have hne_form : (z, χ.box) ≠ (x, φ.imp ψ) := fun h ↦ by cases (Prod.mk.inj h).2
      have hz_S₁ : (z, χ.box) ∈ S₁.con :=
        (mem_insertForm_iff.mp (hcon ▸ hcon' ▸ mem_insertForm_self z χ.box Δ')).elim
          (False.elim ∘ hne_form) (fun h ↦ hcon₁ ▸ subset_insertForm x ψ Δ h)
      have hx_T₁ : (x, φ.imp ψ) ∈ T₁.con :=
        (mem_insertForm_iff.mp (hcon' ▸ hcon ▸ mem_insertForm_self x (φ.imp ψ) Δ)).elim
          (fun h ↦ False.elim (hne_form h.symm)) (fun h ↦ hc₁ ▸ subset_insertForm w χ Δ' h)
      have hw_S₁ : w ∉ S₁.labels := by
        have heq : S₁ = S.mkImpRPremise Δ x φ ψ hcon := TreeSequent.ext hrel₁ hant₁ hcon₁
        rwa [heq, S.labels_mkImpRPremise]
      let Δ_ih := eraseForm x (φ.imp ψ) T₁.con
      have hc_ih : T₁.con = insertForm x (φ.imp ψ) Δ_ih := (insertForm_eraseForm_of_mem hx_T₁).symm
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₁ := T₁.mkImpRPremise Δ_ih x φ ψ hc_ih) Δ_ih hc_ih rfl rfl rfl
      obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp
        (S' := ((S₁.extendLeaf z w (S₁.mem_labels_of_mem_con hz_S₁) hw_S₁).insertAnt w
          ((S₁.mem_labels_extendLeaf_iff z w (S₁.mem_labels_of_mem_con hz_S₁) hw_S₁).mpr
            (Or.inl rfl)) χ.box).insertCon w
          (by
            rw [TreeSequent.labels_insertAnt]
            exact (S₁.mem_labels_extendLeaf_iff z w (S₁.mem_labels_of_mem_con hz_S₁) hw_S₁).mpr
              (Or.inl rfl)) χ)
        (by simp [hr₁, hrel₁]) (by simp [ha₁, hant₁, insertForm_comm])
        (fun p hp ↦ by
          rcases mem_insertForm_iff.mp hp with rfl | hp_ih
          · exact subset_insertForm w χ S₁.con (hcon₁ ▸ mem_insertForm_self x ψ Δ)
          · obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp_ih
            rcases mem_insertForm_iff.mp (hc₁ ▸ hpT₁) with rfl | hpΔ'
            · exact mem_insertForm_self w χ S₁.con
            · exact (mem_insertForm_iff.mp
                  (hcon ▸ hcon' ▸ subset_insertForm z χ.box Δ' hpΔ')).elim
                (False.elim ∘ hne)
                (fun hpΔ ↦ subset_insertForm w χ S₁.con (hcon₁ ▸ subset_insertForm x ψ Δ hpΔ)))
      exact ⟨boxR_cum hz_S₁ hw_S₁ d₁'', by simp only [height_boxR_cum, height_boxR]; omega⟩

/-- Height-preserving left-premise invertibility of $\to\mathsf{L}$ under infinitely many
labels. -/
theorem impL_inv_left_hp [Infinite Lab] {S S₁ : TreeSequent Atm Lab}
    (Γ : Finset (Lab × Formula Atm)) (x : Lab) (φ ψ : Formula Atm)
    (hant : S.ant = insertForm x (φ.imp ψ) Γ)
    (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm x ψ Γ) (hcon₁ : S₁.con = S.con)
    (d : CSGLProof S) : ∃ d₁ : CSGLProof S₁, d₁.height ≤ d.height := by
  induction d generalizing Γ S₁ with
  | @id1 S₀ z p ha hc =>
      have haΓ : (z, .var p) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ ha)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have ha₁' : (z, .var p) ∈ S₁.ant := hant₁ ▸ subset_insertForm x ψ Γ haΓ
      exact ⟨.id1 (S := S₁) z p ha₁' (hcon₁ ▸ hc), le_rfl⟩
  | @id2 S₀ z χ ha hc =>
      have haΓ : (z, χ.box) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ ha)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have ha₁' : (z, χ.box) ∈ S₁.ant := hant₁ ▸ subset_insertForm x ψ Γ haΓ
      exact ⟨.id2 (S := S₁) z χ ha₁' (hcon₁ ▸ hc), le_rfl⟩
  | @botL S₀ z ha =>
      have haΓ : (z, .bot) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ ha)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have ha₁' : (z, .bot) ∈ S₁.ant := hant₁ ▸ subset_insertForm x ψ Γ haΓ
      exact ⟨.botL (S := S₁) z ha₁', le_rfl⟩
  | @impL S T₁ T₂ Γ' z α β hr₁ hr₂ ha' ha₁ hc₁ ha₂ hc₂ d_l _ ihl ihr =>
      by_cases heq : (z, α.imp β) = (x, φ.imp ψ)
      · obtain ⟨rfl, hform⟩ := Prod.mk.inj heq; injection hform with hα hβ; subst hα hβ
        let Γ_ih := eraseForm z (α.imp β) T₁.ant
        have hΓ_ih_sub : Γ_ih ⊆ S₁.ant := fun p hp ↦ by
          obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp
          rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpΓ'
          · exact hant₁ ▸ mem_insertForm_self z β Γ
          · exact (mem_insertForm_iff.mp (hant ▸ ha' ▸ subset_insertForm z (α.imp β) Γ' hpΓ')).elim
              (False.elim ∘ hne) (fun hpΓ ↦ hant₁ ▸ subset_insertForm z β Γ hpΓ)
        by_cases hmem : (z, α.imp β) ∈ T₁.ant
        · have ha_ih : T₁.ant = insertForm z (α.imp β) Γ_ih :=
            (insertForm_eraseForm_of_mem hmem).symm
          obtain ⟨d_l', hdl⟩ :=
            ihl (S₁ := T₁.mkImpLPremiseLeft Γ_ih z α β ha_ih) Γ_ih ha_ih rfl rfl rfl
          obtain ⟨d_l'', hdl'⟩ := d_l'.wk_hp (S' := S₁) (by simp [hr₁, hrel₁])
            (fun p hp ↦ by
              rcases mem_insertForm_iff.mp hp with rfl | h
              · exact hant₁ ▸ mem_insertForm_self z β Γ
              · exact hΓ_ih_sub h)
            (by simp [hc₁, hcon₁])
          exact ⟨d_l'', by simp only [height_impL]; omega⟩
        · obtain ⟨d_l'', hdl'⟩ := d_l.wk_hp (S' := S₁)
            (hr₁.trans hrel₁.symm ▸ Finset.Subset.refl _)
            (eq_eraseForm_of_notMem hmem ▸ hΓ_ih_sub)
            (hc₁.trans hcon₁.symm ▸ Finset.Subset.refl _)
          exact ⟨d_l'', by simp only [height_impL]; omega⟩
      · have hz_S₁ : (z, α.imp β) ∈ S₁.ant :=
          (mem_insertForm_iff.mp (hant ▸ ha' ▸ mem_insertForm_self z (α.imp β) Γ')).elim
            (False.elim ∘ heq) (fun h ↦ hant₁ ▸ subset_insertForm x ψ Γ h)
        have hx_Γ' : (x, φ.imp ψ) ∈ Γ' :=
          (mem_insertForm_iff.mp (ha' ▸ hant ▸ mem_insertForm_self x (φ.imp ψ) Γ)).elim
            (fun h ↦ False.elim (heq h.symm)) id
        let Γ₁ := eraseForm x (φ.imp ψ) T₁.ant
        have ha₁_ih : T₁.ant = insertForm x (φ.imp ψ) Γ₁ :=
          (insertForm_eraseForm_of_mem (ha₁ ▸ subset_insertForm z β Γ' hx_Γ')).symm
        obtain ⟨d_l', hdl⟩ := ihl (S₁ := T₁.mkImpLPremiseLeft Γ₁ x φ ψ ha₁_ih) Γ₁ ha₁_ih rfl rfl rfl
        let Γ₂ := eraseForm x (φ.imp ψ) T₂.ant
        have ha₂_ih : T₂.ant = insertForm x (φ.imp ψ) Γ₂ :=
          (insertForm_eraseForm_of_mem (ha₂ ▸ hx_Γ')).symm
        obtain ⟨d_r', hdr⟩ := ihr (S₁ := T₂.mkImpLPremiseLeft Γ₂ x φ ψ ha₂_ih) Γ₂ ha₂_ih rfl rfl rfl
        have hz_lab : z ∈ S₁.labels := S₁.mem_labels_of_mem_ant hz_S₁
        obtain ⟨d_l'', hdl'⟩ := d_l'.wk_hp (S' := S₁.insertAnt z hz_lab β) (by simp [hr₁, hrel₁])
          (fun p hp ↦ by
            rcases mem_insertForm_iff.mp hp with rfl | hp₁
            · exact subset_insertForm z β S₁.ant (hant₁ ▸ mem_insertForm_self x ψ Γ)
            · obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp₁
              rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpΓ'
              · exact mem_insertForm_self z β S₁.ant
              · exact (mem_insertForm_iff.mp
                    (hant ▸ ha' ▸ subset_insertForm z (α.imp β) Γ' hpΓ')).elim
                  (False.elim ∘ hne)
                  (fun hpΓ ↦ subset_insertForm z β S₁.ant (hant₁ ▸ subset_insertForm x ψ Γ hpΓ)))
          (by simp [hc₁, hcon₁])
        obtain ⟨d_r'', hdr'⟩ := d_r'.wk_hp (S' := S₁.insertCon z hz_lab α) (by simp [hr₂, hrel₁])
          (fun p hp ↦ by
            rcases mem_insertForm_iff.mp hp with rfl | hp₂
            · exact hant₁ ▸ mem_insertForm_self x ψ Γ
            · obtain ⟨hne, hpT₂⟩ := mem_eraseForm_iff.mp hp₂
              exact (mem_insertForm_iff.mp
                  (hant ▸ ha' ▸ subset_insertForm z (α.imp β) Γ' (ha₂ ▸ hpT₂))).elim
                (False.elim ∘ hne) (fun hpΓ ↦ hant₁ ▸ subset_insertForm x ψ Γ hpΓ))
          (by simp [hc₂, hcon₁])
        exact ⟨impL_cum hz_S₁ d_l'' d_r'', by simp only [height_impL_cum, height_impL]; omega⟩
  | @fourL S T₁ z w α hzw hbox hr₁ ha₁ hc₁ _ ih₁ =>
      have hbox_Γ : (z, α.box) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ hbox)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      let Γ_ih := eraseForm x (φ.imp ψ) T₁.ant
      have ha_ih : T₁.ant = insertForm x (φ.imp ψ) Γ_ih :=
        (insertForm_eraseForm_of_mem
          (ha₁ ▸ subset_insertForm w α.box S.ant (hant ▸ mem_insertForm_self x (φ.imp ψ) Γ))).symm
      obtain ⟨d₁', hd₁'⟩ :=
        ih₁ (S₁ := T₁.mkImpLPremiseLeft Γ_ih x φ ψ ha_ih) Γ_ih ha_ih rfl rfl rfl
      have hzw₁ : (z, w) ∈ S₁.rel := hrel₁ ▸ hzw
      obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp
        (S' := S₁.insertAnt w (S₁.snd_mem_labels_of_mem_rel hzw₁) α.box) (by simp [hr₁, hrel₁])
        (fun p hp ↦ by
          rcases mem_insertForm_iff.mp hp with rfl | hp_ih
          · exact subset_insertForm w α.box S₁.ant (hant₁ ▸ mem_insertForm_self x ψ Γ)
          · obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp_ih
            rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpS
            · exact mem_insertForm_self w α.box S₁.ant
            · exact (mem_insertForm_iff.mp (hant ▸ hpS)).elim (False.elim ∘ hne)
                (fun hpΓ ↦ subset_insertForm w α.box S₁.ant (hant₁ ▸ subset_insertForm x ψ Γ hpΓ)))
        (by simp [hc₁, hcon₁])
      exact ⟨fourL_cum hzw₁ (hant₁ ▸ subset_insertForm x ψ Γ hbox_Γ) d₁'',
        by simp only [height_fourL_cum, height_fourL]; omega⟩
  | @impR S T₁ Δ' z α β hcon' hr₁ ha₁ hc₁ d_sub ih₁ =>
      have ha₁_ih : T₁.ant = insertForm x (φ.imp ψ) (insertForm z α Γ) := by
        rw [ha₁, hant, insertForm_comm]
      let T₁' := T₁.mkImpLPremiseLeft (insertForm z α Γ) x φ ψ ha₁_ih
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₁ := T₁') (insertForm z α Γ) ha₁_ih rfl rfl rfl
      refine ⟨.impR (S := S₁) (S₁ := T₁') Δ' z α β (hcon₁.trans hcon') (by simp [T₁', hr₁, hrel₁])
        (by simp [T₁', hant₁, insertForm_comm]) (by simp [T₁', hc₁]) d₁', ?_⟩
      change d₁'.height + 1 ≤ d_sub.height + 1; omega
  | @boxL S T₁ z w α hzw hbox hr₁ ha₁ hc₁ _ ih₁ =>
      have hbox_Γ : (z, α.box) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ hbox)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      let Γ_ih := eraseForm x (φ.imp ψ) T₁.ant
      have ha_ih : T₁.ant = insertForm x (φ.imp ψ) Γ_ih :=
        (insertForm_eraseForm_of_mem
          (ha₁ ▸ subset_insertForm w α S.ant (hant ▸ mem_insertForm_self x (φ.imp ψ) Γ))).symm
      obtain ⟨d₁', hd₁'⟩ :=
        ih₁ (S₁ := T₁.mkImpLPremiseLeft Γ_ih x φ ψ ha_ih) Γ_ih ha_ih rfl rfl rfl
      have hzw₁ : (z, w) ∈ S₁.rel := hrel₁ ▸ hzw
      obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp
        (S' := S₁.insertAnt w (S₁.snd_mem_labels_of_mem_rel hzw₁) α) (by simp [hr₁, hrel₁])
        (fun p hp ↦ by
          rcases mem_insertForm_iff.mp hp with rfl | hp_ih
          · exact subset_insertForm w α S₁.ant (hant₁ ▸ mem_insertForm_self x ψ Γ)
          · obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp_ih
            rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpS
            · exact mem_insertForm_self w α S₁.ant
            · exact (mem_insertForm_iff.mp (hant ▸ hpS)).elim (False.elim ∘ hne)
                (fun hpΓ ↦ subset_insertForm w α S₁.ant (hant₁ ▸ subset_insertForm x ψ Γ hpΓ)))
        (by simp [hc₁, hcon₁])
      exact ⟨boxL_cum hzw₁ (hant₁ ▸ subset_insertForm x ψ Γ hbox_Γ) d₁'',
        by simp only [height_boxL_cum, height_boxL]; omega⟩
  | @boxR S T₁ Δ' z w χ hw hcon' hr₁ ha₁ hc₁ d_sub ih₁ =>
      have hw_S₁ : w ∉ S₁.labels := by
        have heq : S₁ = S.mkImpLPremiseLeft Γ x φ ψ hant := TreeSequent.ext hrel₁ hant₁ hcon₁
        rwa [heq, S.labels_mkImpLPremiseLeft]
      have ha₁_ih : T₁.ant = insertForm x (φ.imp ψ) (insertForm w χ.box Γ) := by
        rw [ha₁, hant, insertForm_comm]
      let T₁' := T₁.mkImpLPremiseLeft (insertForm w χ.box Γ) x φ ψ ha₁_ih
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₁ := T₁') (insertForm w χ.box Γ) ha₁_ih rfl rfl rfl
      refine ⟨.boxR (S := S₁) (S₁ := T₁') Δ' z w χ hw_S₁ (hcon₁.trans hcon')
        (by simp [T₁', hr₁, hrel₁]) (by simp [T₁', hant₁, insertForm_comm])
        (by simp [T₁', hc₁]) d₁', ?_⟩
      change d₁'.height + 1 ≤ d_sub.height + 1; omega

/-- Height-preserving right-premise invertibility of $\to\mathsf{L}$ under infinitely many
labels. -/
theorem impL_inv_right_hp [Infinite Lab] {S S₂ : TreeSequent Atm Lab}
    (Γ : Finset (Lab × Formula Atm)) (x : Lab) (φ ψ : Formula Atm)
    (hant : S.ant = insertForm x (φ.imp ψ) Γ)
    (hrel₂ : S₂.rel = S.rel) (hant₂ : S₂.ant = Γ) (hcon₂ : S₂.con = insertForm x φ S.con)
    (d : CSGLProof S) : ∃ d₂ : CSGLProof S₂, d₂.height ≤ d.height := by
  induction d generalizing Γ S₂ with
  | @id1 S₀ z p ha hc =>
      have haΓ : (z, .var p) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ ha)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have hc₂' : (z, .var p) ∈ S₂.con := hcon₂ ▸ subset_insertForm x φ S₀.con hc
      exact ⟨.id1 (S := S₂) z p (hant₂ ▸ haΓ) hc₂', le_rfl⟩
  | @id2 S₀ z χ ha hc =>
      have haΓ : (z, χ.box) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ ha)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      have hc₂' : (z, χ.box) ∈ S₂.con := hcon₂ ▸ subset_insertForm x φ S₀.con hc
      exact ⟨.id2 (S := S₂) z χ (hant₂ ▸ haΓ) hc₂', le_rfl⟩
  | @botL S₀ z ha =>
      have haΓ : (z, .bot) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ ha)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      exact ⟨.botL (S := S₂) z (hant₂ ▸ haΓ), le_rfl⟩
  | @impL S T₁ T₂ Γ' z α β hr₁ hr₂ ha' ha₁ hc₁ ha₂ hc₂ _ d_r ihl ihr =>
      by_cases heq : (z, α.imp β) = (x, φ.imp ψ)
      · obtain ⟨rfl, hform⟩ := Prod.mk.inj heq; injection hform with hα hβ; subst hα hβ
        let Γ_ih := eraseForm z (α.imp β) T₂.ant
        have hΓ_ih_sub : Γ_ih ⊆ S₂.ant := fun p hp ↦ by
          obtain ⟨hne, hpT₂⟩ := mem_eraseForm_iff.mp hp
          exact (mem_insertForm_iff.mp
              (hant ▸ ha' ▸ subset_insertForm z (α.imp β) Γ' (ha₂ ▸ hpT₂))).elim
            (False.elim ∘ hne) (fun hpΓ ↦ hant₂ ▸ hpΓ)
        by_cases hmem : (z, α.imp β) ∈ T₂.ant
        · have ha_ih : T₂.ant = insertForm z (α.imp β) Γ_ih :=
            (insertForm_eraseForm_of_mem hmem).symm
          obtain ⟨d_r', hdr⟩ :=
            ihr (S₂ := T₂.mkImpLPremiseRight Γ_ih z α β ha_ih) Γ_ih ha_ih rfl rfl rfl
          obtain ⟨d_r'', hdr'⟩ := d_r'.wk_hp (S' := S₂) (by simp [hr₂, hrel₂]) hΓ_ih_sub
            (by simp [hc₂, hcon₂, insertForm_idem])
          exact ⟨d_r'', by simp only [height_impL]; omega⟩
        · obtain ⟨d_r'', hdr'⟩ := d_r.wk_hp (S' := S₂)
            (hr₂.trans hrel₂.symm ▸ Finset.Subset.refl _)
            (eq_eraseForm_of_notMem hmem ▸ hΓ_ih_sub)
            (hc₂.trans hcon₂.symm ▸ Finset.Subset.refl _)
          exact ⟨d_r'', by simp only [height_impL]; omega⟩
      · have hz_S₂ : (z, α.imp β) ∈ S₂.ant :=
          (mem_insertForm_iff.mp (hant ▸ ha' ▸ mem_insertForm_self z (α.imp β) Γ')).elim
            (False.elim ∘ heq) (fun hpΓ ↦ hant₂ ▸ hpΓ)
        have hx_Γ' : (x, φ.imp ψ) ∈ Γ' :=
          (mem_insertForm_iff.mp (ha' ▸ hant ▸ mem_insertForm_self x (φ.imp ψ) Γ)).elim
            (fun h ↦ False.elim (heq h.symm)) id
        let Γ₁ := eraseForm x (φ.imp ψ) T₁.ant
        have ha₁_ih : T₁.ant = insertForm x (φ.imp ψ) Γ₁ :=
          (insertForm_eraseForm_of_mem (ha₁ ▸ subset_insertForm z β Γ' hx_Γ')).symm
        obtain ⟨d_l', hdl⟩ :=
          ihl (S₂ := T₁.mkImpLPremiseRight Γ₁ x φ ψ ha₁_ih) Γ₁ ha₁_ih rfl rfl rfl
        let Γ₂ := eraseForm x (φ.imp ψ) T₂.ant
        have ha₂_ih : T₂.ant = insertForm x (φ.imp ψ) Γ₂ :=
          (insertForm_eraseForm_of_mem (ha₂ ▸ hx_Γ')).symm
        obtain ⟨d_r', hdr⟩ :=
          ihr (S₂ := T₂.mkImpLPremiseRight Γ₂ x φ ψ ha₂_ih) Γ₂ ha₂_ih rfl rfl rfl
        have hz_lab : z ∈ S₂.labels := S₂.mem_labels_of_mem_ant hz_S₂
        obtain ⟨d_l'', hdl'⟩ := d_l'.wk_hp (S' := S₂.insertAnt z hz_lab β) (by simp [hr₁, hrel₂])
          (fun p hp ↦ by
            obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp
            rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpΓ'
            · exact mem_insertForm_self z β S₂.ant
            · exact (mem_insertForm_iff.mp
                  (hant ▸ ha' ▸ subset_insertForm z (α.imp β) Γ' hpΓ')).elim
                (False.elim ∘ hne) (fun hpΓ ↦ subset_insertForm z β S₂.ant (hant₂ ▸ hpΓ)))
          (by simp [hc₁, hcon₂])
        obtain ⟨d_r'', hdr'⟩ := d_r'.wk_hp (S' := S₂.insertCon z hz_lab α) (by simp [hr₂, hrel₂])
          (fun p hp ↦ by
            obtain ⟨hne, hpT₂⟩ := mem_eraseForm_iff.mp hp
            exact (mem_insertForm_iff.mp
                (hant ▸ ha' ▸ subset_insertForm z (α.imp β) Γ' (ha₂ ▸ hpT₂))).elim
              (False.elim ∘ hne) (fun hpΓ ↦ hant₂ ▸ hpΓ))
          (by simp [hc₂, hcon₂, insertForm_comm])
        exact ⟨impL_cum hz_S₂ d_l'' d_r'', by simp only [height_impL_cum, height_impL]; omega⟩
  | @fourL S T₁ z w α hzw hbox hr₁ ha₁ hc₁ _ ih₁ =>
      have hbox_Γ : (z, α.box) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ hbox)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      let Γ_ih := eraseForm x (φ.imp ψ) T₁.ant
      have ha_ih : T₁.ant = insertForm x (φ.imp ψ) Γ_ih :=
        (insertForm_eraseForm_of_mem
          (ha₁ ▸ subset_insertForm w α.box S.ant (hant ▸ mem_insertForm_self x (φ.imp ψ) Γ))).symm
      obtain ⟨d₁', hd₁'⟩ :=
        ih₁ (S₂ := T₁.mkImpLPremiseRight Γ_ih x φ ψ ha_ih) Γ_ih ha_ih rfl rfl rfl
      have hzw₂ : (z, w) ∈ S₂.rel := hrel₂ ▸ hzw
      obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp
        (S' := S₂.insertAnt w (S₂.snd_mem_labels_of_mem_rel hzw₂) α.box) (by simp [hr₁, hrel₂])
        (fun p hp ↦ by
          obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp
          rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpS
          · exact mem_insertForm_self w α.box S₂.ant
          · exact (mem_insertForm_iff.mp (hant ▸ hpS)).elim (False.elim ∘ hne)
              (fun hpΓ ↦ subset_insertForm w α.box S₂.ant (hant₂ ▸ hpΓ)))
        (by simp [hc₁, hcon₂])
      exact ⟨fourL_cum hzw₂ (hant₂ ▸ hbox_Γ) d₁'',
        by simp only [height_fourL_cum, height_fourL]; omega⟩
  | @impR S T₁ Δ' z α β hcon' hr₁ ha₁ hc₁ d_sub ih₁ =>
      have ha₁_ih : T₁.ant = insertForm x (φ.imp ψ) (insertForm z α Γ) := by
        rw [ha₁, hant, insertForm_comm]
      let T₁' := T₁.mkImpLPremiseRight (insertForm z α Γ) x φ ψ ha₁_ih
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₂ := T₁') (insertForm z α Γ) ha₁_ih rfl rfl rfl
      refine ⟨.impR (S := S₂) (S₁ := T₁') (insertForm x φ Δ') z α β
        (by rw [hcon₂, hcon', insertForm_comm]) (by simp [T₁', hr₁, hrel₂])
        (by simp [T₁', hant₂]) (by simp [T₁', hc₁, insertForm_comm]) d₁', ?_⟩
      change d₁'.height + 1 ≤ d_sub.height + 1; omega
  | @boxL S T₁ z w α hzw hbox hr₁ ha₁ hc₁ _ ih₁ =>
      have hbox_Γ : (z, α.box) ∈ Γ := (mem_insertForm_iff.mp (hant ▸ hbox)).elim
        (fun h ↦ False.elim (by cases (Prod.mk.inj h).2)) id
      let Γ_ih := eraseForm x (φ.imp ψ) T₁.ant
      have ha_ih : T₁.ant = insertForm x (φ.imp ψ) Γ_ih :=
        (insertForm_eraseForm_of_mem
          (ha₁ ▸ subset_insertForm w α S.ant (hant ▸ mem_insertForm_self x (φ.imp ψ) Γ))).symm
      obtain ⟨d₁', hd₁'⟩ :=
        ih₁ (S₂ := T₁.mkImpLPremiseRight Γ_ih x φ ψ ha_ih) Γ_ih ha_ih rfl rfl rfl
      have hzw₂ : (z, w) ∈ S₂.rel := hrel₂ ▸ hzw
      obtain ⟨d₁'', hd₁''⟩ := d₁'.wk_hp
        (S' := S₂.insertAnt w (S₂.snd_mem_labels_of_mem_rel hzw₂) α) (by simp [hr₁, hrel₂])
        (fun p hp ↦ by
          obtain ⟨hne, hpT₁⟩ := mem_eraseForm_iff.mp hp
          rcases mem_insertForm_iff.mp (ha₁ ▸ hpT₁) with rfl | hpS
          · exact mem_insertForm_self w α S₂.ant
          · exact (mem_insertForm_iff.mp (hant ▸ hpS)).elim (False.elim ∘ hne)
              (fun hpΓ ↦ subset_insertForm w α S₂.ant (hant₂ ▸ hpΓ)))
        (by simp [hc₁, hcon₂])
      exact ⟨boxL_cum hzw₂ (hant₂ ▸ hbox_Γ) d₁'',
        by simp only [height_boxL_cum, height_boxL]; omega⟩
  | @boxR S T₁ Δ' z w χ hw hcon' hr₁ ha₁ hc₁ d_sub ih₁ =>
      have hw_S₂ : w ∉ S₂.labels := by
        have heq : S₂ = S.mkImpLPremiseRight Γ x φ ψ hant := TreeSequent.ext hrel₂ hant₂ hcon₂
        rwa [heq, S.labels_mkImpLPremiseRight]
      have ha₁_ih : T₁.ant = insertForm x (φ.imp ψ) (insertForm w χ.box Γ) := by
        rw [ha₁, hant, insertForm_comm]
      let T₁' := T₁.mkImpLPremiseRight (insertForm w χ.box Γ) x φ ψ ha₁_ih
      obtain ⟨d₁', hd₁'⟩ := ih₁ (S₂ := T₁') (insertForm w χ.box Γ) ha₁_ih rfl rfl rfl
      refine ⟨.boxR (S := S₂) (S₁ := T₁') (insertForm x φ Δ') z w χ hw_S₂
        (by rw [hcon₂, hcon', insertForm_comm]) (by simp [T₁', hr₁, hrel₂])
        (by simp [T₁', hant₂]) (by simp [T₁', hc₁, insertForm_comm]) d₁', ?_⟩
      change d₁'.height + 1 ≤ d_sub.height + 1; omega

end CSGLProof

theorem isHPAdmissible_wkRule [Infinite Lab] :
    SequentRule.IsHPAdmissible (wkRule (Atm := Atm) (Lab := Lab)) := by
  intro Ps S' ⟨hrel, hant, hcon⟩ ds
  obtain ⟨d', hd'⟩ := (ds 0).wk_hp hrel hant hcon
  exact ⟨d', le_trans hd' (Finset.le_sup (f := fun i : Fin 1 ↦ (ds i).height) (Finset.mem_univ 0))⟩

theorem isHPInvertible_fourLRule [Infinite Lab] :
    SequentRule.IsHPInvertible (fourLRule (Atm := Atm) (Lab := Lab)) := by
  intro i P₀ S₁ ⟨Ps, ⟨_, y, φ, _, _, hr₁, ha₁, hc₁⟩, hPs⟩ ds
  fin_cases i; subst hPs
  obtain ⟨d₁, hd₁⟩ := (ds 0).fourL_inv_hp y φ hr₁ ha₁ hc₁
  exact ⟨d₁, le_trans hd₁ (Finset.le_sup (f := fun j : Fin 1 ↦ (ds j).height) (Finset.mem_univ 0))⟩

theorem isHPInvertible_boxLRule [Infinite Lab] :
    SequentRule.IsHPInvertible (boxLRule (Atm := Atm) (Lab := Lab)) := by
  intro i P₀ S₁ ⟨Ps, ⟨_, y, φ, _, _, hr₁, ha₁, hc₁⟩, hPs⟩ ds
  fin_cases i; subst hPs
  obtain ⟨d₁, hd₁⟩ := (ds 0).boxL_inv_hp y φ hr₁ ha₁ hc₁
  exact ⟨d₁, le_trans hd₁ (Finset.le_sup (f := fun j : Fin 1 ↦ (ds j).height) (Finset.mem_univ 0))⟩

theorem isHPInvertible_impRRule [Infinite Lab] :
    SequentRule.IsHPInvertible (impRRule (Atm := Atm) (Lab := Lab)) := by
  intro i P₀ S₁ ⟨Ps, ⟨Δ, x, φ, ψ, hcon, hr₁, ha₁, hc₁⟩, hPs⟩ ds
  fin_cases i; subst hPs
  obtain ⟨d₁, hd₁⟩ := (ds 0).impR_inv_hp Δ x φ ψ hcon hr₁ ha₁ hc₁
  exact ⟨d₁, le_trans hd₁ (Finset.le_sup (f := fun j : Fin 1 ↦ (ds j).height) (Finset.mem_univ 0))⟩

theorem isHPInvertible_impLRule [Infinite Lab] :
    SequentRule.IsHPInvertible (impLRule (Atm := Atm) (Lab := Lab)) := by
  intro i P₀ Sᵢ ⟨Ps, ⟨Γ, x, φ, ψ, hr₁, hr₂, hant, ha₁, hc₁, ha₂, hc₂⟩, hPs⟩ ds
  subst hPs
  have hsup : (ds 0).height ≤ Finset.univ.sup (fun j : Fin 1 ↦ (ds j).height) :=
    Finset.le_sup (f := fun j : Fin 1 ↦ (ds j).height) (Finset.mem_univ 0)
  fin_cases i
  · obtain ⟨d₁, hd₁⟩ := (ds 0).impL_inv_left_hp Γ x φ ψ hant hr₁ ha₁ hc₁
    exact ⟨d₁, le_trans hd₁ hsup⟩
  · obtain ⟨d₂, hd₂⟩ := (ds 0).impL_inv_right_hp Γ x φ ψ hant hr₂ ha₂ hc₂
    exact ⟨d₂, le_trans hd₂ hsup⟩

end StructuralPropertiesPart1

end Papers.arxiv_2606_03484
