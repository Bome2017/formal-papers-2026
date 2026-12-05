module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.SequentCalculi
public import Mathlib.Logic.Relation

/-!
# Structural Admissibility and Intuitionistic Equivalence for Labelled Calculi
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Weakening, World/Propositional Equivariance, and Cedents-as-Sets -/

private theorem multiset_wk_add {P : Cedent → Prop}
    (hwk : ∀ {v A Γ}, A.IsClosed → P Γ → P (⟨v, A⟩ ::ₘ Γ))
    {Γ Θ : Cedent} (hΘ : IsClosedCedent Θ) (h : P Γ) : P (Θ + Γ) := by
  induction Θ using Multiset.induction_on with
  | empty => simpa using h
  | cons lf Θ ih =>
    rcases lf with ⟨v, A⟩
    simp only [isClosedCedent_cons] at hΘ
    rw [Multiset.cons_add]
    exact hwk hΘ.1 (ih hΘ.2)

private theorem multiset_reduce_add {P : Cedent → Prop}
    (hcntr : ∀ {v A Γ}, P (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) → P (⟨v, A⟩ ::ₘ Γ))
    {Γ Γ' : Cedent} (hsub : ∀ x ∈ Γ, x ∈ Γ') (h : P (Γ + Γ')) : P Γ' := by
  induction Γ using Multiset.induction_on with
  | empty => simpa using h
  | cons a Γ₀ ih =>
    rcases a with ⟨v, A⟩
    rcases Multiset.exists_cons_of_mem (hsub ⟨v, A⟩ (by simp)) with ⟨Γ₁, rfl⟩
    apply ih (fun x hx => hsub x (Multiset.mem_cons_of_mem hx))
    have h1 : Γ₀ + (⟨v, A⟩ ::ₘ Γ₁) = ⟨v, A⟩ ::ₘ (Γ₀ + Γ₁) := Multiset.add_cons _ _ _
    have h2 : (⟨v, A⟩ ::ₘ Γ₀) + (⟨v, A⟩ ::ₘ Γ₁) = ⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ (Γ₀ + Γ₁) := by
      rw [Multiset.cons_add, h1]
    rw [h1]
    exact hcntr (h2 ▸ h)

private theorem freshWorld_data (R' : RelCtx) (Γ' Δ' : Cedent) (u : WorldSym) :
    ∃ w' : WorldSym, w' ∉ worldSymsRel R' ∧ w' ∉ worldSymsCedent Γ' ∧
      w' ∉ worldSymsCedent Δ' ∧ w' ≠ u := by
  let S := worldSymsRel R' ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ' ∪ {u}
  have h := Formula.freshNat_not_mem S
  simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at h
  exact ⟨Formula.freshNat S, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem renameWorldRel_ite {f : WorldSym → WorldSym} {w w' : WorldSym} {R : RelCtx}
    (hw : w ∉ worldSymsRel R) :
    renameWorldRel (fun x => if x = w then w' else f x) R = renameWorldRel f R :=
  renameWorldRel_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hw

private theorem renameWorldCedent_ite {f : WorldSym → WorldSym} {w w' : WorldSym} {Γ : Cedent}
    (hw : w ∉ worldSymsCedent Γ) :
    renameWorldCedent (fun x => if x = w then w' else f x) Γ = renameWorldCedent f Γ :=
  renameWorldCedent_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hw

private theorem freshProp_data (Γ' Δ' : Cedent) (A' : Formula) :
    ∃ Q : ℕ, Q ∉ propSymsCedent Γ' ∧ Q ∉ propSymsCedent Δ' ∧ Q ∉ A'.propSyms := by
  let S := propSymsCedent Γ' ∪ propSymsCedent Δ' ∪ A'.propSyms
  have h := Formula.freshNat_not_mem S
  simp only [S, Finset.mem_union, not_or] at h
  exact ⟨Formula.freshNat S, h.1.1, h.1.2, h.2⟩

private theorem renamePropCedent_ite {f : ℕ → ℕ} {P Q : ℕ} {Γ : Cedent}
    (hP : P ∉ propSymsCedent Γ) :
    renamePropCedent (fun n => if n = P then Q else f n) Γ = renamePropCedent f Γ :=
  renamePropCedent_congr fun _ hn => ite_eq_right_iff.mpr fun h => absurd (h ▸ hn) hP

theorem LabKt2.wkL_add {cut : Bool} {R : RelCtx} {Γ Θ Δ : Cedent}
    (hΘ : IsClosedCedent Θ) (h : LabKt2 cut R Γ Δ) : LabKt2 cut R (Θ + Γ) Δ :=
  multiset_wk_add (P := fun G => LabKt2 cut R G Δ) (fun hA => LabKt2.wkL hA) hΘ h

theorem LabKt2.wkR_add {cut : Bool} {R : RelCtx} {Γ Δ Θ : Cedent}
    (hΘ : IsClosedCedent Θ) (h : LabKt2 cut R Γ Δ) : LabKt2 cut R Γ (Θ + Δ) :=
  multiset_wk_add (P := fun D => LabKt2 cut R Γ D) (fun hA => LabKt2.wkR hA) hΘ h

theorem LabIKt2.wkL_add {cut : Bool} {R : RelCtx} {Γ Θ : Cedent} {lf : LabFormula}
    (hΘ : IsClosedCedent Θ) (h : LabIKt2 cut R Γ lf) : LabIKt2 cut R (Θ + Γ) lf :=
  multiset_wk_add (P := fun G => LabIKt2 cut R G lf) (fun hA => LabIKt2.wkL hA) hΘ h

theorem MLabIKt2.wkL_add {cut : Bool} {R : RelCtx} {Γ Θ Δ : Cedent}
    (hΘ : IsClosedCedent Θ) (h : MLabIKt2 cut R Γ Δ) : MLabIKt2 cut R (Θ + Γ) Δ :=
  multiset_wk_add (P := fun G => MLabIKt2 cut R G Δ) (fun hA => MLabIKt2.wkL hA) hΘ h

theorem MLabIKt2.wkR_add {cut : Bool} {R : RelCtx} {Γ Δ Θ : Cedent}
    (hΘ : IsClosedCedent Θ) (h : MLabIKt2 cut R Γ Δ) : MLabIKt2 cut R Γ (Θ + Δ) :=
  multiset_wk_add (P := fun D => MLabIKt2 cut R Γ D) (fun hA => MLabIKt2.wkR hA) hΘ h

theorem LabIKt2DNE.wkL_add {R : RelCtx} {Γ Θ : Cedent} {lf : LabFormula}
    (hΘ : IsClosedCedent Θ) (h : LabIKt2DNE R Γ lf) : LabIKt2DNE R (Θ + Γ) lf :=
  multiset_wk_add (P := fun G => LabIKt2DNE R G lf) (fun hA => LabIKt2DNE.wkL hA) hΘ h

private theorem renameWorldRel_insert_fresh_box {R₀ R' : RelCtx} {f : WorldSym → WorldSym}
    {v w : WorldSym} (w' : WorldSym) (hwR : w ∉ worldSymsRel R₀) (hwv : w ≠ v)
    (hR : renameWorldRel f R₀ ⊆ R') :
    renameWorldRel (fun x => if x = w then w' else f x) (insert ⟨v, w⟩ R₀) ⊆
      insert ⟨f v, w'⟩ R' := by
  rw [renameWorldRel_insert, RelAtom.renameWorld_mk, renameWorldRel_ite hwR,
    ite_eq_right hwv.symm, ite_eq_left rfl]
  exact Finset.insert_subset_insert _ hR

private theorem renameWorldRel_insert_fresh_bbox {R₀ R' : RelCtx} {f : WorldSym → WorldSym}
    {u v : WorldSym} (u' : WorldSym) (huR : u ∉ worldSymsRel R₀) (huv : u ≠ v)
    (hR : renameWorldRel f R₀ ⊆ R') :
    renameWorldRel (fun x => if x = u then u' else f x) (insert ⟨u, v⟩ R₀) ⊆
      insert ⟨u', f v⟩ R' := by
  rw [renameWorldRel_insert, RelAtom.renameWorld_mk, renameWorldRel_ite huR,
    ite_eq_left rfl, ite_eq_right huv.symm]
  exact Finset.insert_subset_insert _ hR

private theorem LabKt2.renameWorld_rel_wk_aux {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : LabKt2 cut R Γ Δ) :
    ∀ {R' : RelCtx} (f : WorldSym → WorldSym), renameWorldRel f R ⊆ R' →
      LabKt2 cut R' (renameWorldCedent f Γ) (renameWorldCedent f Δ) := by
  induction h with
  | id hA =>
    intro R' f _
    simpa [renameWorldCedent_singleton] using LabKt2.id hA
  | cut hc _ _ ih1 ih2 =>
    intro R' f hR
    simpa using LabKt2.cut hc (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | wkL hA _ ih => intro R' f hR; simpa using LabKt2.wkL hA (ih f hR)
  | wkR hA _ ih => intro R' f hR; simpa using LabKt2.wkR hA (ih f hR)
  | cntrL _ ih => intro R' f hR; simpa using LabKt2.cntrL (by simpa using ih f hR)
  | cntrR _ ih => intro R' f hR; simpa using LabKt2.cntrR (by simpa using ih f hR)
  | impL _ _ ih1 ih2 =>
    intro R' f hR
    simpa using LabKt2.impL (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | impR _ ih => intro R' f hR; simpa using LabKt2.impR (by simpa using ih f hR)
  | allL hA hC _ ih => intro R' f hR; simpa using LabKt2.allL hA hC (by simpa using ih f hR)
  | allR hA hΓ hΔ hA' _ ih =>
    intro R' f hR
    simpa using LabKt2.allR hA (by simpa using hΓ) (by simpa using hΔ) hA'
      (by simpa using ih f hR)
  | boxL hr _ ih =>
    intro R' f hR
    simpa using LabKt2.boxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @boxR R₀ Γ₀ Δ₀ v w A hwR hwΓ hwΔ hwv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) (renameWorldCedent f Δ₀) (f v) with
      ⟨w', hw'R, hw'Γ, hw'Δ, hw'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_box w' hwR hwv hR)
    rw [renameWorldCedent_ite hwΓ, renameWorldCedent_cons, LabFormula.renameWorld_mk,
      ite_eq_left rfl, renameWorldCedent_ite hwΔ] at hprem
    simpa using LabKt2.boxR hw'R hw'Γ hw'Δ hw'v hprem
  | bboxL hr _ ih =>
    intro R' f hR
    simpa using LabKt2.bboxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @bboxR R₀ Γ₀ Δ₀ u v A huR huΓ huΔ huv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) (renameWorldCedent f Δ₀) (f v) with
      ⟨u', hu'R, hu'Γ, hu'Δ, hu'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_bbox u' huR huv hR)
    rw [renameWorldCedent_ite huΓ, renameWorldCedent_cons, LabFormula.renameWorld_mk,
      ite_eq_left rfl, renameWorldCedent_ite huΔ] at hprem
    simpa using LabKt2.bboxR hu'R hu'Γ hu'Δ hu'v hprem

theorem LabKt2.rel_wk {cut : Bool} {R R' : RelCtx} {Γ Δ : Cedent}
    (hR : R ⊆ R') (h : LabKt2 cut R Γ Δ) : LabKt2 cut R' Γ Δ := by
  simpa using h.renameWorld_rel_wk_aux _root_.id (by simpa using hR)

theorem LabKt2.renameWorld {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (f : WorldSym → WorldSym) (h : LabKt2 cut R Γ Δ) :
    LabKt2 cut (renameWorldRel f R) (renameWorldCedent f Γ) (renameWorldCedent f Δ) :=
  h.renameWorld_rel_wk_aux f Finset.Subset.rfl

private theorem LabIKt2.renameWorld_rel_wk_aux {cut : Bool} {R : RelCtx} {Γ : Cedent}
    {lf : LabFormula} (h : LabIKt2 cut R Γ lf) :
    ∀ {R' : RelCtx} (f : WorldSym → WorldSym), renameWorldRel f R ⊆ R' →
      LabIKt2 cut R' (renameWorldCedent f Γ) (lf.renameWorld f) := by
  induction h with
  | id hA => intro R' f _; simpa [renameWorldCedent_singleton] using LabIKt2.id hA
  | cut hc _ _ ih1 ih2 =>
    intro R' f hR
    simpa using LabIKt2.cut hc (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | wkL hA _ ih => intro R' f hR; simpa using LabIKt2.wkL hA (ih f hR)
  | cntrL _ ih => intro R' f hR; simpa using LabIKt2.cntrL (by simpa using ih f hR)
  | impL _ _ ih1 ih2 =>
    intro R' f hR
    simpa using LabIKt2.impL (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | impR _ ih => intro R' f hR; simpa using LabIKt2.impR (by simpa using ih f hR)
  | allL hA hC _ ih => intro R' f hR; simpa using LabIKt2.allL hA hC (by simpa using ih f hR)
  | allR hA hΓ hA' _ ih =>
    intro R' f hR; simpa using LabIKt2.allR hA (by simpa using hΓ) hA' (by simpa using ih f hR)
  | boxL hr _ ih =>
    intro R' f hR
    simpa using LabIKt2.boxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @boxR R₀ Γ₀ v w A hwR hwΓ hwv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) 0 (f v) with ⟨w', hw'R, hw'Γ, _, hw'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_box w' hwR hwv hR)
    rw [renameWorldCedent_ite hwΓ, LabFormula.renameWorld_mk, ite_eq_left rfl] at hprem
    exact LabIKt2.boxR hw'R hw'Γ hw'v hprem
  | bboxL hr _ ih =>
    intro R' f hR
    simpa using LabIKt2.bboxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @bboxR R₀ Γ₀ u v A huR huΓ huv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) 0 (f v) with ⟨u', hu'R, hu'Γ, _, hu'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_bbox u' huR huv hR)
    rw [renameWorldCedent_ite huΓ, LabFormula.renameWorld_mk, ite_eq_left rfl] at hprem
    exact LabIKt2.bboxR hu'R hu'Γ hu'v hprem

theorem LabIKt2.rel_wk {cut : Bool} {R R' : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (hR : R ⊆ R') (h : LabIKt2 cut R Γ lf) : LabIKt2 cut R' Γ lf := by
  simpa using h.renameWorld_rel_wk_aux _root_.id (by simpa using hR)

theorem LabIKt2.renameWorld {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (f : WorldSym → WorldSym) (h : LabIKt2 cut R Γ lf) :
    LabIKt2 cut (renameWorldRel f R) (renameWorldCedent f Γ) (lf.renameWorld f) :=
  h.renameWorld_rel_wk_aux f Finset.Subset.rfl

private theorem MLabIKt2.renameWorld_rel_wk_aux {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : MLabIKt2 cut R Γ Δ) :
    ∀ {R' : RelCtx} (f : WorldSym → WorldSym), renameWorldRel f R ⊆ R' →
      MLabIKt2 cut R' (renameWorldCedent f Γ) (renameWorldCedent f Δ) := by
  induction h with
  | id hA => intro R' f _; simpa [renameWorldCedent_singleton] using MLabIKt2.id hA
  | cut hc _ _ ih1 ih2 =>
    intro R' f hR
    simpa using MLabIKt2.cut hc (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | wkL hA _ ih => intro R' f hR; simpa using MLabIKt2.wkL hA (ih f hR)
  | wkR hA _ ih => intro R' f hR; simpa using MLabIKt2.wkR hA (ih f hR)
  | cntrL _ ih => intro R' f hR; simpa using MLabIKt2.cntrL (by simpa using ih f hR)
  | cntrR _ ih => intro R' f hR; simpa using MLabIKt2.cntrR (by simpa using ih f hR)
  | impL _ _ ih1 ih2 =>
    intro R' f hR
    simpa using MLabIKt2.impL (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | impR _ ih =>
    intro R' f hR
    simpa [renameWorldCedent_singleton] using
      MLabIKt2.impR (by simpa [renameWorldCedent_singleton] using ih f hR)
  | allL hA hC _ ih => intro R' f hR; simpa using MLabIKt2.allL hA hC (by simpa using ih f hR)
  | allR hA hΓ hA' _ ih =>
    intro R' f hR
    simpa [renameWorldCedent_singleton] using
      MLabIKt2.allR hA (by simpa using hΓ) hA'
        (by simpa [renameWorldCedent_singleton] using ih f hR)
  | boxL hr _ ih =>
    intro R' f hR
    simpa using MLabIKt2.boxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @boxR R₀ Γ₀ v w A hwR hwΓ hwv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) 0 (f v) with ⟨w', hw'R, hw'Γ, _, hw'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_box w' hwR hwv hR)
    rw [renameWorldCedent_ite hwΓ, renameWorldCedent_singleton, LabFormula.renameWorld_mk,
      ite_eq_left rfl] at hprem
    simpa [renameWorldCedent_singleton] using MLabIKt2.boxR hw'R hw'Γ hw'v hprem
  | bboxL hr _ ih =>
    intro R' f hR
    simpa using MLabIKt2.bboxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @bboxR R₀ Γ₀ u v A huR huΓ huv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) 0 (f v) with ⟨u', hu'R, hu'Γ, _, hu'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_bbox u' huR huv hR)
    rw [renameWorldCedent_ite huΓ, renameWorldCedent_singleton, LabFormula.renameWorld_mk,
      ite_eq_left rfl] at hprem
    simpa [renameWorldCedent_singleton] using MLabIKt2.bboxR hu'R hu'Γ hu'v hprem

theorem MLabIKt2.rel_wk {cut : Bool} {R R' : RelCtx} {Γ Δ : Cedent}
    (hR : R ⊆ R') (h : MLabIKt2 cut R Γ Δ) : MLabIKt2 cut R' Γ Δ := by
  simpa using h.renameWorld_rel_wk_aux _root_.id (by simpa using hR)

theorem MLabIKt2.renameWorld {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (f : WorldSym → WorldSym) (h : MLabIKt2 cut R Γ Δ) :
    MLabIKt2 cut (renameWorldRel f R) (renameWorldCedent f Γ) (renameWorldCedent f Δ) :=
  h.renameWorld_rel_wk_aux f Finset.Subset.rfl

private theorem LabIKt2DNE.renameWorld_rel_wk_aux {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2DNE R Γ lf) :
    ∀ {R' : RelCtx} (f : WorldSym → WorldSym), renameWorldRel f R ⊆ R' →
      LabIKt2DNE R' (renameWorldCedent f Γ) (lf.renameWorld f) := by
  induction h with
  | id hA => intro R' f _; simpa [renameWorldCedent_singleton] using LabIKt2DNE.id hA
  | cut _ _ ih1 ih2 =>
    intro R' f hR
    simpa using LabIKt2DNE.cut (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | wkL hA _ ih => intro R' f hR; simpa using LabIKt2DNE.wkL hA (ih f hR)
  | cntrL _ ih => intro R' f hR; simpa using LabIKt2DNE.cntrL (by simpa using ih f hR)
  | impL _ _ ih1 ih2 =>
    intro R' f hR
    simpa using LabIKt2DNE.impL (by simpa using ih1 f hR) (by simpa using ih2 f hR)
  | impR _ ih => intro R' f hR; simpa using LabIKt2DNE.impR (by simpa using ih f hR)
  | allL hA hC _ ih => intro R' f hR; simpa using LabIKt2DNE.allL hA hC (by simpa using ih f hR)
  | allR hA hΓ hA' _ ih =>
    intro R' f hR; simpa using LabIKt2DNE.allR hA (by simpa using hΓ) hA' (by simpa using ih f hR)
  | boxL hr _ ih =>
    intro R' f hR
    simpa using LabIKt2DNE.boxL (by simpa using hR (renameWorldRel_mem hr)) (by simpa using ih f hR)
  | @boxR R₀ Γ₀ v w A hwR hwΓ hwv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) 0 (f v) with ⟨w', hw'R, hw'Γ, _, hw'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_box w' hwR hwv hR)
    rw [renameWorldCedent_ite hwΓ, LabFormula.renameWorld_mk, ite_eq_left rfl] at hprem
    exact LabIKt2DNE.boxR hw'R hw'Γ hw'v hprem
  | bboxL hr _ ih =>
    intro R' f hR
    simpa using LabIKt2DNE.bboxL (by simpa using hR (renameWorldRel_mem hr))
      (by simpa using ih f hR)
  | @bboxR R₀ Γ₀ u v A huR huΓ huv _ ih =>
    intro R' f hR
    rcases freshWorld_data R' (renameWorldCedent f Γ₀) 0 (f v) with ⟨u', hu'R, hu'Γ, _, hu'v⟩
    have hprem := ih _ (renameWorldRel_insert_fresh_bbox u' huR huv hR)
    rw [renameWorldCedent_ite huΓ, LabFormula.renameWorld_mk, ite_eq_left rfl] at hprem
    exact LabIKt2DNE.bboxR hu'R hu'Γ hu'v hprem
  | dne hA _ ih => intro R' f hR; simpa using LabIKt2DNE.dne hA (by simpa using ih f hR)

theorem LabIKt2DNE.rel_wk {R R' : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (hR : R ⊆ R') (h : LabIKt2DNE R Γ lf) : LabIKt2DNE R' Γ lf := by
  simpa using h.renameWorld_rel_wk_aux _root_.id (by simpa using hR)

theorem LabIKt2DNE.renameWorld {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (f : WorldSym → WorldSym) (h : LabIKt2DNE R Γ lf) :
    LabIKt2DNE (renameWorldRel f R) (renameWorldCedent f Γ) (lf.renameWorld f) :=
  h.renameWorld_rel_wk_aux f Finset.Subset.rfl

theorem LabKt2.renameProp {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (f : ℕ → ℕ) (h : LabKt2 cut R Γ Δ) :
    LabKt2 cut R (renamePropCedent f Γ) (renamePropCedent f Δ) := by
  induction h generalizing f with
  | id hA =>
    simpa [renamePropCedent_singleton] using LabKt2.id (Formula.closedAt_renameProp f hA)
  | cut hc _ _ ih1 ih2 =>
    simpa using LabKt2.cut hc (by simpa using ih1 f) (by simpa using ih2 f)
  | wkL hA _ ih =>
    simpa using LabKt2.wkL (Formula.closedAt_renameProp f hA) (ih f)
  | wkR hA _ ih =>
    simpa using LabKt2.wkR (Formula.closedAt_renameProp f hA) (ih f)
  | cntrL _ ih => simpa using LabKt2.cntrL (by simpa using ih f)
  | cntrR _ ih => simpa using LabKt2.cntrR (by simpa using ih f)
  | impL _ _ ih1 ih2 =>
    simpa using LabKt2.impL (by simpa using ih1 f) (by simpa using ih2 f)
  | impR _ ih => simpa using LabKt2.impR (by simpa using ih f)
  | allL hA hC _ ih =>
    have hprem := ih f
    rw [renamePropCedent_cons, LabFormula.renameProp_mk, Formula.renameProp_subst0] at hprem
    simpa using LabKt2.allL (Formula.closedAt_renameProp f hA)
      (Formula.closedAt_renameProp f hC) hprem
  | @allR R₀ Γ₀ Δ₀ v A P hA hPΓ hPΔ hPA _ ih =>
    rcases freshProp_data (renamePropCedent f Γ₀) (renamePropCedent f Δ₀) (A.renameProp f) with
      ⟨Q, hQΓ, hQΔ, hQA⟩
    let f' : ℕ → ℕ := fun n => if n = P then Q else f n
    have hf'A : A.renameProp f' = A.renameProp f :=
      Formula.renameProp_congr fun _ hn => ite_eq_right_iff.mpr fun h => absurd (h ▸ hn) hPA
    have hprem := ih f'
    rw [renamePropCedent_ite hPΓ, renamePropCedent_cons, LabFormula.renameProp_mk,
      Formula.renameProp_subst0, hf'A, Formula.renameProp_prop,
      show f' P = Q from ite_eq_left rfl, renamePropCedent_ite hPΔ] at hprem
    simpa using LabKt2.allR (Formula.closedAt_renameProp f hA) hQΓ hQΔ hQA hprem
  | boxL hr _ ih => simpa using LabKt2.boxL hr (by simpa using ih f)
  | boxR hR hΓ hΔ hv _ ih =>
    simpa using LabKt2.boxR hR (by simpa using hΓ) (by simpa using hΔ) hv (by simpa using ih f)
  | bboxL hr _ ih => simpa using LabKt2.bboxL hr (by simpa using ih f)
  | bboxR hR hΓ hΔ hv _ ih =>
    simpa using LabKt2.bboxR hR (by simpa using hΓ) (by simpa using hΔ) hv (by simpa using ih f)

theorem LabIKt2.renameProp {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (f : ℕ → ℕ) (h : LabIKt2 cut R Γ lf) :
    LabIKt2 cut R (renamePropCedent f Γ) (lf.renameProp f) := by
  induction h generalizing f with
  | id hA =>
    simpa [renamePropCedent_singleton] using LabIKt2.id (Formula.closedAt_renameProp f hA)
  | cut hc _ _ ih1 ih2 =>
    simpa using LabIKt2.cut hc (by simpa using ih1 f) (by simpa using ih2 f)
  | wkL hA _ ih =>
    simpa using LabIKt2.wkL (Formula.closedAt_renameProp f hA) (ih f)
  | cntrL _ ih => simpa using LabIKt2.cntrL (by simpa using ih f)
  | impL _ _ ih1 ih2 =>
    simpa using LabIKt2.impL (by simpa using ih1 f) (by simpa using ih2 f)
  | impR _ ih => simpa using LabIKt2.impR (by simpa using ih f)
  | allL hA hC _ ih =>
    have hprem := ih f
    rw [renamePropCedent_cons, LabFormula.renameProp_mk, Formula.renameProp_subst0] at hprem
    simpa using LabIKt2.allL (Formula.closedAt_renameProp f hA)
      (Formula.closedAt_renameProp f hC) hprem
  | @allR R₀ Γ₀ v A P hA hPΓ hPA _ ih =>
    rcases freshProp_data (renamePropCedent f Γ₀) 0 (A.renameProp f) with ⟨Q, hQΓ, _, hQA⟩
    let f' : ℕ → ℕ := fun n => if n = P then Q else f n
    have hf'A : A.renameProp f' = A.renameProp f :=
      Formula.renameProp_congr fun _ hn => ite_eq_right_iff.mpr fun h => absurd (h ▸ hn) hPA
    have hprem := ih f'
    rw [renamePropCedent_ite hPΓ, LabFormula.renameProp_mk, Formula.renameProp_subst0, hf'A,
      Formula.renameProp_prop, show f' P = Q from ite_eq_left rfl] at hprem
    simpa using LabIKt2.allR (Formula.closedAt_renameProp f hA) hQΓ hQA hprem
  | boxL hr _ ih => simpa using LabIKt2.boxL hr (by simpa using ih f)
  | boxR hR hΓ hv _ ih =>
    simpa using LabIKt2.boxR hR (by simpa using hΓ) hv (by simpa using ih f)
  | bboxL hr _ ih => simpa using LabIKt2.bboxL hr (by simpa using ih f)
  | bboxR hR hΓ hv _ ih =>
    simpa using LabIKt2.bboxR hR (by simpa using hΓ) hv (by simpa using ih f)

theorem MLabIKt2.renameProp {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (f : ℕ → ℕ) (h : MLabIKt2 cut R Γ Δ) :
    MLabIKt2 cut R (renamePropCedent f Γ) (renamePropCedent f Δ) := by
  induction h generalizing f with
  | id hA =>
    simpa [renamePropCedent_singleton] using MLabIKt2.id (Formula.closedAt_renameProp f hA)
  | cut hc _ _ ih1 ih2 =>
    simpa using MLabIKt2.cut hc (by simpa using ih1 f) (by simpa using ih2 f)
  | wkL hA _ ih =>
    simpa using MLabIKt2.wkL (Formula.closedAt_renameProp f hA) (ih f)
  | wkR hA _ ih =>
    simpa using MLabIKt2.wkR (Formula.closedAt_renameProp f hA) (ih f)
  | cntrL _ ih => simpa using MLabIKt2.cntrL (by simpa using ih f)
  | cntrR _ ih => simpa using MLabIKt2.cntrR (by simpa using ih f)
  | impL _ _ ih1 ih2 =>
    simpa using MLabIKt2.impL (by simpa using ih1 f) (by simpa using ih2 f)
  | impR _ ih =>
    simpa [renamePropCedent_singleton] using
      MLabIKt2.impR (by simpa [renamePropCedent_singleton] using ih f)
  | allL hA hC _ ih =>
    have hprem := ih f
    rw [renamePropCedent_cons, LabFormula.renameProp_mk, Formula.renameProp_subst0] at hprem
    simpa using MLabIKt2.allL (Formula.closedAt_renameProp f hA)
      (Formula.closedAt_renameProp f hC) hprem
  | @allR R₀ Γ₀ v A P hA hPΓ hPA _ ih =>
    rcases freshProp_data (renamePropCedent f Γ₀) 0 (A.renameProp f) with ⟨Q, hQΓ, _, hQA⟩
    let f' : ℕ → ℕ := fun n => if n = P then Q else f n
    have hf'A : A.renameProp f' = A.renameProp f :=
      Formula.renameProp_congr fun _ hn => ite_eq_right_iff.mpr fun h => absurd (h ▸ hn) hPA
    have hprem := ih f'
    rw [renamePropCedent_ite hPΓ, renamePropCedent_singleton, LabFormula.renameProp_mk,
      Formula.renameProp_subst0, hf'A, Formula.renameProp_prop,
      show f' P = Q from ite_eq_left rfl] at hprem
    simpa [renamePropCedent_singleton] using
      MLabIKt2.allR (Formula.closedAt_renameProp f hA) hQΓ hQA hprem
  | boxL hr _ ih => simpa using MLabIKt2.boxL hr (by simpa using ih f)
  | boxR hR hΓ hv _ ih =>
    simpa [renamePropCedent_singleton] using
      MLabIKt2.boxR hR (by simpa using hΓ) hv (by simpa [renamePropCedent_singleton] using ih f)
  | bboxL hr _ ih => simpa using MLabIKt2.bboxL hr (by simpa using ih f)
  | bboxR hR hΓ hv _ ih =>
    simpa [renamePropCedent_singleton] using
      MLabIKt2.bboxR hR (by simpa using hΓ) hv (by simpa [renamePropCedent_singleton] using ih f)

theorem LabKt2.of_subset_set {cut : Bool} {R R' : RelCtx} {Γ Γ' Δ Δ' : Cedent}
    (hR : R ⊆ R') (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ y ∈ Δ, y ∈ Δ')
    (hcΓ : IsClosedCedent Γ') (hcΔ : IsClosedCedent Δ')
    (h : LabKt2 cut R Γ Δ) : LabKt2 cut R' Γ' Δ' := by
  have h1 := (h.rel_wk hR).wkL_add hcΓ
  rw [Multiset.add_comm] at h1
  have h2 := h1.wkR_add hcΔ
  rw [Multiset.add_comm Δ' Δ] at h2
  have h3 := multiset_reduce_add (P := fun Θ => LabKt2 cut R' Θ (Δ + Δ'))
    (fun hd => LabKt2.cntrL hd) hΓ h2
  exact multiset_reduce_add (P := fun Θ => LabKt2 cut R' Γ' Θ)
    (fun hd => LabKt2.cntrR hd) hΔ h3

theorem LabKt2.wkL_subset {cut : Bool} {R : RelCtx} {Γ Γ' Δ : Cedent}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hcΓ : IsClosedCedent Γ')
    (h : LabKt2 cut R Γ Δ) : LabKt2 cut R Γ' Δ :=
  h.of_subset_set Finset.Subset.rfl hΓ (fun _ hy => hy) hcΓ h.isClosed_right

theorem LabKt2.wkR_subset {cut : Bool} {R : RelCtx} {Γ Δ Δ' : Cedent}
    (hΔ : ∀ y ∈ Δ, y ∈ Δ') (hcΔ : IsClosedCedent Δ')
    (h : LabKt2 cut R Γ Δ) : LabKt2 cut R Γ Δ' :=
  h.of_subset_set Finset.Subset.rfl (fun _ hx => hx) hΔ h.isClosed_left hcΔ

theorem MLabIKt2.of_subset_set {cut : Bool} {R R' : RelCtx} {Γ Γ' Δ Δ' : Cedent}
    (hR : R ⊆ R') (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ y ∈ Δ, y ∈ Δ')
    (hcΓ : IsClosedCedent Γ') (hcΔ : IsClosedCedent Δ')
    (h : MLabIKt2 cut R Γ Δ) : MLabIKt2 cut R' Γ' Δ' := by
  have h1 := (h.rel_wk hR).wkL_add hcΓ
  rw [Multiset.add_comm] at h1
  have h2 := h1.wkR_add hcΔ
  rw [Multiset.add_comm Δ' Δ] at h2
  have h3 := multiset_reduce_add (P := fun Θ => MLabIKt2 cut R' Θ (Δ + Δ'))
    (fun hd => MLabIKt2.cntrL hd) hΓ h2
  exact multiset_reduce_add (P := fun Θ => MLabIKt2 cut R' Γ' Θ)
    (fun hd => MLabIKt2.cntrR hd) hΔ h3

theorem MLabIKt2.wkL_subset {cut : Bool} {R : RelCtx} {Γ Γ' Δ : Cedent}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hcΓ : IsClosedCedent Γ')
    (h : MLabIKt2 cut R Γ Δ) : MLabIKt2 cut R Γ' Δ :=
  h.of_subset_set Finset.Subset.rfl hΓ (fun _ hy => hy) hcΓ h.isClosed_right

theorem MLabIKt2.wkR_subset {cut : Bool} {R : RelCtx} {Γ Δ Δ' : Cedent}
    (hΔ : ∀ y ∈ Δ, y ∈ Δ') (hcΔ : IsClosedCedent Δ')
    (h : MLabIKt2 cut R Γ Δ) : MLabIKt2 cut R Γ Δ' :=
  h.of_subset_set Finset.Subset.rfl (fun _ hx => hx) hΔ h.isClosed_left hcΔ

theorem LabIKt2.of_subset_set {cut : Bool} {R R' : RelCtx} {Γ Γ' : Cedent} {lf : LabFormula}
    (hR : R ⊆ R') (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hcΓ : IsClosedCedent Γ')
    (h : LabIKt2 cut R Γ lf) : LabIKt2 cut R' Γ' lf := by
  have h1 := (h.rel_wk hR).wkL_add hcΓ
  rw [Multiset.add_comm] at h1
  exact multiset_reduce_add (P := fun Θ => LabIKt2 cut R' Θ lf)
    (fun hd => LabIKt2.cntrL hd) hΓ h1

theorem LabIKt2.wkL_subset {cut : Bool} {R : RelCtx} {Γ Γ' : Cedent} {lf : LabFormula}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hcΓ : IsClosedCedent Γ')
    (h : LabIKt2 cut R Γ lf) : LabIKt2 cut R Γ' lf :=
  h.of_subset_set Finset.Subset.rfl hΓ hcΓ

theorem LabIKt2DNE.of_subset_set {R R' : RelCtx} {Γ Γ' : Cedent} {lf : LabFormula}
    (hR : R ⊆ R') (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hcΓ : IsClosedCedent Γ')
    (h : LabIKt2DNE R Γ lf) : LabIKt2DNE R' Γ' lf := by
  have h1 := (h.rel_wk hR).wkL_add hcΓ
  rw [Multiset.add_comm] at h1
  exact multiset_reduce_add (P := fun Θ => LabIKt2DNE R' Θ lf)
    (fun hd => LabIKt2DNE.cntrL hd) hΓ h1

theorem LabKt2.provable_at_iff {cut : Bool} {A : Formula} (v : WorldSym) :
    LabKt2 cut ∅ 0 {⟨v, A⟩} ↔ LabKt2.ProvableFormula cut A := by
  constructor <;> intro h
  · simpa [renameWorldCedent_singleton] using h.renameWorld (fun _ => 0)
  · simpa [renameWorldCedent_singleton] using h.renameWorld (fun _ => v)

theorem LabIKt2.provable_at_iff {cut : Bool} {A : Formula} (v : WorldSym) :
    LabIKt2 cut ∅ 0 ⟨v, A⟩ ↔ LabIKt2.ProvableFormula cut A := by
  constructor <;> intro h
  · simpa using h.renameWorld (fun _ => 0)
  · simpa using h.renameWorld (fun _ => v)

theorem MLabIKt2.provable_at_iff {cut : Bool} {A : Formula} (v : WorldSym) :
    MLabIKt2 cut ∅ 0 {⟨v, A⟩} ↔ MLabIKt2.ProvableFormula cut A := by
  constructor <;> intro h
  · simpa [renameWorldCedent_singleton] using h.renameWorld (fun _ => 0)
  · simpa [renameWorldCedent_singleton] using h.renameWorld (fun _ => v)

/-! ### Monotone Macro Rules (Equation (17) of Section 5.1) -/

theorem LabKt2.mon_impL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A B : Formula}
    (h1 : LabKt2 cut R (⟨v, .imp A B⟩ ::ₘ Γ) (⟨v, A⟩ ::ₘ Δ))
    (h2 : LabKt2 cut R (⟨v, B⟩ ::ₘ ⟨v, .imp A B⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R (⟨v, .imp A B⟩ ::ₘ Γ) Δ := by
  have hc := h1.isClosed
  refine (LabKt2.impL h1 h2).of_subset_set Finset.Subset.rfl ?_ ?_ hc.1
    (isClosedCedent_cons.mp hc.2).2
  · intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_add] at hx ⊢
    tauto
  · intro y hy
    simp only [Multiset.mem_add] at hy
    exact hy.elim _root_.id _root_.id

theorem LabKt2.mon_impL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A B : Formula} (hmem : ⟨v, .imp A B⟩ ∈ Γ)
    (h1 : LabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ))
    (h2 : LabKt2 cut R (⟨v, B⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact LabKt2.mon_impL h1 h2

theorem LabKt2.mon_impR {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A B : Formula}
    (h : LabKt2 cut R (⟨v, A⟩ ::ₘ Γ) (⟨v, B⟩ ::ₘ ⟨v, .imp A B⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ (⟨v, .imp A B⟩ ::ₘ Δ) :=
  .cntrR (.impR h)

theorem LabKt2.mon_impR_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A B : Formula} (hmem : ⟨v, .imp A B⟩ ∈ Δ)
    (h : LabKt2 cut R (⟨v, A⟩ ::ₘ Γ) (⟨v, B⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Δ₀, rfl⟩
  exact LabKt2.mon_impR h

theorem LabKt2.mon_allL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A C : Formula} (hA : A.ClosedAt 1) (hC : C.IsClosed)
    (h : LabKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ ⟨v, .all A⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) Δ :=
  .cntrL (.allL hA hC h)

theorem LabKt2.mon_allL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A C : Formula} (hmem : ⟨v, .all A⟩ ∈ Γ) (hA : A.ClosedAt 1) (hC : C.IsClosed)
    (h : LabKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact LabKt2.mon_allL hA hC h

theorem LabKt2.mon_allR {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A : Formula} {P : ℕ} (hA : A.ClosedAt 1)
    (hPΓ : P ∉ propSymsCedent Γ) (hPΔ : P ∉ propSymsCedent Δ) (hPA : P ∉ A.propSyms)
    (h : LabKt2 cut R Γ (⟨v, A.subst0 (.prop P)⟩ ::ₘ ⟨v, .all A⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ (⟨v, .all A⟩ ::ₘ Δ) :=
  .cntrR (.allR hA hPΓ (by simp [propSymsCedent_cons, hPΔ, hPA]) hPA h)

theorem LabKt2.mon_allR_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A : Formula} {P : ℕ} (hmem : ⟨v, .all A⟩ ∈ Δ) (hA : A.ClosedAt 1)
    (hPΓ : P ∉ propSymsCedent Γ) (hPΔ : P ∉ propSymsCedent Δ) (hPA : P ∉ A.propSyms)
    (h : LabKt2 cut R Γ (⟨v, A.subst0 (.prop P)⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Δ₀, rfl⟩
  exact LabKt2.mon_allR hA hPΓ (fun hp => hPΔ (by simp [propSymsCedent_cons, hp])) hPA h

theorem LabKt2.mon_boxL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {A : Formula} (hrel : ⟨v, w⟩ ∈ R)
    (h : LabKt2 cut R (⟨w, A⟩ ::ₘ ⟨v, .box A⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) Δ :=
  .cntrL (.boxL hrel h)

theorem LabKt2.mon_boxL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {A : Formula} (hrel : ⟨v, w⟩ ∈ R) (hmem : ⟨v, .box A⟩ ∈ Γ)
    (h : LabKt2 cut R (⟨w, A⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact LabKt2.mon_boxL hrel h

theorem LabKt2.mon_boxR {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {A : Formula} (hwR : w ∉ worldSymsRel R) (hwΓ : w ∉ worldSymsCedent Γ)
    (hwΔ : w ∉ worldSymsCedent Δ) (hwv : w ≠ v)
    (h : LabKt2 cut (insert ⟨v, w⟩ R) Γ (⟨w, A⟩ ::ₘ ⟨v, .box A⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ (⟨v, .box A⟩ ::ₘ Δ) :=
  .cntrR (.boxR hwR hwΓ (by simp [worldSymsCedent_cons, hwv, hwΔ]) hwv h)

theorem LabKt2.mon_boxR_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {A : Formula} (hmem : ⟨v, .box A⟩ ∈ Δ) (hwR : w ∉ worldSymsRel R)
    (hwΓ : w ∉ worldSymsCedent Γ) (hwΔ : w ∉ worldSymsCedent Δ) (hwv : w ≠ v)
    (h : LabKt2 cut (insert ⟨v, w⟩ R) Γ (⟨w, A⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Δ₀, rfl⟩
  exact LabKt2.mon_boxR hwR hwΓ (fun hw => hwΔ (by simp [worldSymsCedent_cons, hw])) hwv h

theorem LabKt2.mon_bboxL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym}
    {A : Formula} (hrel : ⟨u, v⟩ ∈ R)
    (h : LabKt2 cut R (⟨u, A⟩ ::ₘ ⟨v, .bbox A⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) Δ :=
  .cntrL (.bboxL hrel h)

theorem LabKt2.mon_bboxL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym}
    {A : Formula} (hrel : ⟨u, v⟩ ∈ R) (hmem : ⟨v, .bbox A⟩ ∈ Γ)
    (h : LabKt2 cut R (⟨u, A⟩ ::ₘ Γ) Δ) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact LabKt2.mon_bboxL hrel h

theorem LabKt2.mon_bboxR {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym}
    {A : Formula} (huR : u ∉ worldSymsRel R) (huΓ : u ∉ worldSymsCedent Γ)
    (huΔ : u ∉ worldSymsCedent Δ) (huv : u ≠ v)
    (h : LabKt2 cut (insert ⟨u, v⟩ R) Γ (⟨u, A⟩ ::ₘ ⟨v, .bbox A⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ (⟨v, .bbox A⟩ ::ₘ Δ) :=
  .cntrR (.bboxR huR huΓ (by simp [worldSymsCedent_cons, huv, huΔ]) huv h)

theorem LabKt2.mon_bboxR_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym}
    {A : Formula} (hmem : ⟨v, .bbox A⟩ ∈ Δ) (huR : u ∉ worldSymsRel R)
    (huΓ : u ∉ worldSymsCedent Γ) (huΔ : u ∉ worldSymsCedent Δ) (huv : u ≠ v)
    (h : LabKt2 cut (insert ⟨u, v⟩ R) Γ (⟨u, A⟩ ::ₘ Δ)) :
    LabKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Δ₀, rfl⟩
  exact LabKt2.mon_bboxR huR huΓ (fun hu => huΔ (by simp [worldSymsCedent_cons, hu])) huv h

theorem MLabIKt2.mon_impL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A B : Formula}
    (h1 : MLabIKt2 cut R (⟨v, .imp A B⟩ ::ₘ Γ) (⟨v, A⟩ ::ₘ Δ))
    (h2 : MLabIKt2 cut R (⟨v, B⟩ ::ₘ ⟨v, .imp A B⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R (⟨v, .imp A B⟩ ::ₘ Γ) Δ := by
  have hc := h1.isClosed
  refine (MLabIKt2.impL h1 h2).of_subset_set Finset.Subset.rfl ?_ ?_ hc.1
    (isClosedCedent_cons.mp hc.2).2
  · intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_add] at hx ⊢
    tauto
  · intro y hy
    simp only [Multiset.mem_add] at hy
    exact hy.elim _root_.id _root_.id

theorem MLabIKt2.mon_impL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A B : Formula} (hmem : ⟨v, .imp A B⟩ ∈ Γ)
    (h1 : MLabIKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ))
    (h2 : MLabIKt2 cut R (⟨v, B⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact MLabIKt2.mon_impL h1 h2

theorem MLabIKt2.mon_allL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A C : Formula} (hA : A.ClosedAt 1) (hC : C.IsClosed)
    (h : MLabIKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ ⟨v, .all A⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) Δ :=
  .cntrL (.allL hA hC h)

theorem MLabIKt2.mon_allL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym}
    {A C : Formula} (hmem : ⟨v, .all A⟩ ∈ Γ) (hA : A.ClosedAt 1) (hC : C.IsClosed)
    (h : MLabIKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact MLabIKt2.mon_allL hA hC h

theorem MLabIKt2.mon_boxL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {A : Formula} (hrel : ⟨v, w⟩ ∈ R)
    (h : MLabIKt2 cut R (⟨w, A⟩ ::ₘ ⟨v, .box A⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) Δ :=
  .cntrL (.boxL hrel h)

theorem MLabIKt2.mon_boxL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {A : Formula} (hrel : ⟨v, w⟩ ∈ R) (hmem : ⟨v, .box A⟩ ∈ Γ)
    (h : MLabIKt2 cut R (⟨w, A⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact MLabIKt2.mon_boxL hrel h

theorem MLabIKt2.mon_bboxL {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym}
    {A : Formula} (hrel : ⟨u, v⟩ ∈ R)
    (h : MLabIKt2 cut R (⟨u, A⟩ ::ₘ ⟨v, .bbox A⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) Δ :=
  .cntrL (.bboxL hrel h)

theorem MLabIKt2.mon_bboxL_mem {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym}
    {A : Formula} (hrel : ⟨u, v⟩ ∈ R) (hmem : ⟨v, .bbox A⟩ ∈ Γ)
    (h : MLabIKt2 cut R (⟨u, A⟩ ::ₘ Γ) Δ) :
    MLabIKt2 cut R Γ Δ := by
  rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₀, rfl⟩
  exact MLabIKt2.mon_bboxL hrel h

/-! ### Connectedness, Simulated Falsity Rule, and Intuitionistic Equivalence -/

/-- Undirected reachability in a relational context `R` (reflexive-symmetric-transitive
closure of `⟨a, b⟩ ∈ R`). -/
abbrev Connected (R : RelCtx) : WorldSym → WorldSym → Prop :=
  Relation.EqvGen fun a b => ⟨a, b⟩ ∈ R

theorem Connected.rel {R : RelCtx} {a b : WorldSym} (h : ⟨a, b⟩ ∈ R) : Connected R a b :=
  Relation.EqvGen.rel a b h

theorem Connected.refl (R : RelCtx) (a : WorldSym) : Connected R a a :=
  Relation.EqvGen.refl a

theorem Connected.symm {R : RelCtx} {a b : WorldSym} (h : Connected R a b) : Connected R b a :=
  Relation.EqvGen.symm a b h

theorem Connected.trans {R : RelCtx} {a b c : WorldSym}
    (h1 : Connected R a b) (h2 : Connected R b c) : Connected R a c :=
  Relation.EqvGen.trans a b c h1 h2

theorem Connected.mono {R R' : RelCtx} (hsub : R ⊆ R') {a b : WorldSym}
    (h : Connected R a b) : Connected R' a b :=
  Relation.EqvGen.mono (fun _ _ hab => hsub hab) a b h

theorem Connected.map {R : RelCtx} (f : WorldSym → WorldSym) {a b : WorldSym}
    (h : Connected R a b) : Connected (renameWorldRel f R) (f a) (f b) := by
  induction h with
  | rel _ _ hrel => exact .rel (renameWorldRel_mem hrel)
  | refl _ => exact Connected.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem Connected.path_induction {R : RelCtx} {w : WorldSym} {motive : WorldSym → Prop}
    (hrefl : motive w)
    (hfwd : ∀ {v v₁ : WorldSym}, ⟨v, v₁⟩ ∈ R → Connected R v₁ w → motive v₁ → motive v)
    (hbwd : ∀ {v v₁ : WorldSym}, ⟨v₁, v⟩ ∈ R → Connected R v₁ w → motive v₁ → motive v)
    {v : WorldSym} (hv : Connected R v w) : motive v := by
  have hv' : Relation.ReflTransGen (Relation.SymmGen fun a b => ⟨a, b⟩ ∈ R) v w := by
    rw [Relation.EqvGen.reflTransGen_symmGen]
    exact hv
  clear hv
  induction hv' using Relation.ReflTransGen.head_induction_on with
  | refl => exact hrefl
  | @head a b hstep hrest ih =>
    have hconn : Connected R b w := by
      dsimp [Connected]
      rwa [← Relation.EqvGen.reflTransGen_symmGen]
    rcases hstep with hab | hba
    · exact hfwd hab hconn ih
    · exact hbwd hba hconn ih

/-- Lemma `lem:simbotrule` (Section 4.2): `R | Γ, v : ⊥ ⇒ w : A` is derivable in `LabIKt2`
(even cut-free) whenever `v` and `w` are connected in `R`. -/
theorem labIKt2_simbotrule {cut : Bool} {R : RelCtx} {Γ : Cedent} {v w : WorldSym}
    {A : Formula} (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hconn : Connected R v w) :
    LabIKt2 cut R (⟨v, .bot⟩ ::ₘ Γ) ⟨w, A⟩ := by
  refine Connected.path_induction (motive := fun x => LabIKt2 cut R (⟨x, .bot⟩ ::ₘ Γ) ⟨w, A⟩)
    ?_ ?_ ?_ hconn
  · apply LabIKt2.allL (A := .bvar 0) (C := A) (Nat.zero_lt_succ 0) hA
    change LabIKt2 cut R (⟨w, A⟩ ::ₘ Γ) ⟨w, A⟩
    have d := (LabIKt2.id (cut := cut) (R := R) (v := w) hA).wkL_add hΓ
    rw [Multiset.add_comm] at d
    exact d
  · intro _ _ hrel _ ih
    apply LabIKt2.allL (A := .bvar 0) (C := .box .bot) (Nat.zero_lt_succ 0) Formula.isClosed_bot
    exact LabIKt2.boxL hrel ih
  · intro _ _ hrel _ ih
    apply LabIKt2.allL (A := .bvar 0) (C := .bbox .bot) (Nat.zero_lt_succ 0) Formula.isClosed_bot
    exact LabIKt2.bboxL hrel ih

/-- Version of `lem:simbotrule` for `LabIKt2DNE`. -/
theorem labIKt2DNE_simbotrule {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula}
    (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hconn : Connected R v w) :
    LabIKt2DNE R (⟨v, .bot⟩ ::ₘ Γ) ⟨w, A⟩ :=
  (labIKt2_simbotrule (cut := false) hΓ hA hconn).toDNE

/-- Lemma `lem:multi-to-single` (Section 4.3): any sequent provable in `MLabIKt2` has a
single-succedent witness in `LabIKt2` (preserving cut-freeness). -/
theorem mlabIKt2_to_labIKt2 {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : MLabIKt2 cut R Γ Δ) : ∃ lf ∈ Δ, LabIKt2 cut R Γ lf := by
  induction h with
  | @id R v A hA => exact ⟨⟨v, A⟩, by simp, .id hA⟩
  | @cut R Γ Γ' Δ Δ' v A hc _ h2 ih1 ih2 =>
    rcases ih1 with ⟨lf₁, hlf₁, d₁⟩
    simp only [Multiset.mem_cons] at hlf₁
    rcases hlf₁ with rfl | hlf₁Δ
    · rcases ih2 with ⟨lf₂, hlf₂, d₂⟩
      exact ⟨lf₂, Multiset.mem_add.mpr (Or.inr hlf₂), .cut hc d₁ d₂⟩
    · have hcΓ' := h2.isClosed_left
      have d := d₁.wkL_add (isClosedCedent_cons.mp hcΓ').2
      rw [Multiset.add_comm] at d
      exact ⟨lf₁, Multiset.mem_add.mpr (Or.inl hlf₁Δ), d⟩
  | wkL hA _ ih => rcases ih with ⟨lf, hlf, d⟩; exact ⟨lf, hlf, .wkL hA d⟩
  | wkR _ _ ih => rcases ih with ⟨lf, hlf, d⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, d⟩
  | cntrL _ ih => rcases ih with ⟨lf, hlf, d⟩; exact ⟨lf, hlf, .cntrL d⟩
  | cntrR _ ih =>
    rcases ih with ⟨lf, hlf, d⟩
    simp only [Multiset.mem_cons] at hlf
    rcases hlf with rfl | (rfl | hlf)
    · exact ⟨_, Multiset.mem_cons_self _ _, d⟩
    · exact ⟨_, Multiset.mem_cons_self _ _, d⟩
    · exact ⟨lf, Multiset.mem_cons_of_mem hlf, d⟩
  | @impL R Γ Γ' Δ Δ' v A B h1 h2 ih1 ih2 =>
    rcases ih1 with ⟨lf₁, hlf₁, d₁⟩
    simp only [Multiset.mem_cons] at hlf₁
    rcases hlf₁ with rfl | hlf₁Δ
    · rcases ih2 with ⟨lf₂, hlf₂, d₂⟩
      exact ⟨lf₂, Multiset.mem_add.mpr (Or.inr hlf₂), .impL d₁ d₂⟩
    · have hc1 := h1.isClosed_right
      have hc2 := h2.isClosed_left
      simp only [isClosedCedent_cons] at hc1 hc2
      have d := d₁.wkL_add hc2.2
      rw [Multiset.add_comm] at d
      exact ⟨lf₁, Multiset.mem_add.mpr (Or.inl hlf₁Δ), .wkL ⟨hc1.1, hc2.1⟩ d⟩
  | impR _ ih =>
    rcases ih with ⟨lf, hlf, d⟩
    simp only [Multiset.mem_singleton] at hlf; subst hlf
    exact ⟨_, Multiset.mem_singleton_self _, .impR d⟩
  | allL hA hC _ ih => rcases ih with ⟨lf, hlf, d⟩; exact ⟨lf, hlf, .allL hA hC d⟩
  | allR hA hΓ hA' _ ih =>
    rcases ih with ⟨lf, hlf, d⟩
    simp only [Multiset.mem_singleton] at hlf; subst hlf
    exact ⟨_, Multiset.mem_singleton_self _, .allR hA hΓ hA' d⟩
  | boxL hr _ ih => rcases ih with ⟨lf, hlf, d⟩; exact ⟨lf, hlf, .boxL hr d⟩
  | boxR hR hΓ hv _ ih =>
    rcases ih with ⟨lf, hlf, d⟩
    simp only [Multiset.mem_singleton] at hlf; subst hlf
    exact ⟨_, Multiset.mem_singleton_self _, .boxR hR hΓ hv d⟩
  | bboxL hr _ ih => rcases ih with ⟨lf, hlf, d⟩; exact ⟨lf, hlf, .bboxL hr d⟩
  | bboxR hR hΓ hv _ ih =>
    rcases ih with ⟨lf, hlf, d⟩
    simp only [Multiset.mem_singleton] at hlf; subst hlf
    exact ⟨_, Multiset.mem_singleton_self _, .bboxR hR hΓ hv d⟩

/-- Proposition `prop:multitosingle` (Section 4.3): `MLabIKt2` and `LabIKt2` prove the same
closed formulas (both with and without cut). -/
theorem mlabIKt2_to_labIKt2_formula {cut : Bool} {A : Formula}
    (h : MLabIKt2.ProvableFormula cut A) : LabIKt2.ProvableFormula cut A := by
  rcases mlabIKt2_to_labIKt2 h with ⟨lf, hlf, d⟩
  simp only [Multiset.mem_singleton] at hlf
  simpa [hlf] using d

/-! ### Section 4.4 Cut-Free Labelled Proof Examples -/

/-- Cut-free `LabIKt2` proof of `(◇A → □B) → □(A → B)` (Section 4.4). -/
theorem labIKt2_diaimpbox_example {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    LabIKt2.ProvableFormula false (.imp (.imp (.dia A) (.box B)) (.box (.imp A B))) := by
  apply LabIKt2.impR
  apply LabIKt2.boxR (w := 1) (by simp) (by simp [worldSymsCedent_singleton]) (by decide)
  apply LabIKt2.impR
  rw [show (⟨1, A⟩ ::ₘ ⟨0, Formula.imp (.dia A) (.box B)⟩ ::ₘ (0 : Cedent)) =
    ⟨0, Formula.imp (.dia A) (.box B)⟩ ::ₘ ({⟨1, A⟩} + 0) by
    rw [Multiset.add_zero]; exact Multiset.cons_swap _ _ _]
  apply LabIKt2.impL
  · let P := Formula.freshNat A.propSyms
    have hP : P ∉ A.propSyms := Formula.freshNat_not_mem A.propSyms
    have hbodyC :
        Formula.ClosedAt 1 (.imp (.box (.imp (A.shift 1 0) (.bbox (.bvar 0)))) (.bvar 0)) :=
      ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) (k := 0) hA, Nat.zero_lt_succ 0⟩,
        Nat.zero_lt_succ 0⟩
    have hPΓ : P ∉ propSymsCedent {⟨1, A⟩} := by simpa [propSymsCedent_singleton] using hP
    have hPbody :
        P ∉ (Formula.imp (.box (.imp (A.shift 1 0) (.bbox (.bvar 0)))) (.bvar 0)).propSyms := by
      simpa using hP
    apply LabIKt2.allR (P := P) hbodyC hPΓ hPbody
    have hsubst :
        Formula.subst0 (.imp (.box (.imp (A.shift 1 0) (.bbox (.bvar 0)))) (.bvar 0)) (.prop P) =
        .imp (.box (.imp A (.bbox (.prop P)))) (.prop P) := by
      simp [Formula.shift_closed hA, Formula.subst0_closed hA]
    rw [hsubst]
    apply LabIKt2.impR
    apply LabIKt2.boxL (w := 1) (by simp)
    rw [show (⟨1, .imp A (.bbox (.prop P))⟩ ::ₘ ({⟨1, A⟩} : Cedent)) =
      ⟨1, .imp A (.bbox (.prop P))⟩ ::ₘ ({⟨1, A⟩} + 0) by simp]
    apply LabIKt2.impL
    · exact .id hA
    · apply LabIKt2.bboxL (u := 0) (by simp)
      exact .id trivial
  · apply LabIKt2.boxL (w := 1) (by simp)
    exact .id hB

/-- Cut-free `LabIKt2` proof of `∀X □A → □ ∀X A` (Section 4.4). -/
theorem labIKt2_forall_box_example {A : Formula} (hA : A.ClosedAt 1) :
    LabIKt2.ProvableFormula false (.imp (.all (.box A)) (.box (.all A))) := by
  apply LabIKt2.impR
  apply LabIKt2.boxR (w := 1) (by simp) (by simp [worldSymsCedent_singleton]) (by decide)
  let P := Formula.freshNat A.propSyms
  have hP : P ∉ A.propSyms := Formula.freshNat_not_mem A.propSyms
  apply LabIKt2.allR (P := P) hA (by simpa [propSymsCedent_singleton] using hP) hP
  apply LabIKt2.allL (A := .box A) (C := .prop P) hA trivial
  rw [Formula.subst0_box]
  apply LabIKt2.boxL (w := 1) (by simp)
  exact .id (Formula.isClosed_subst0 hA trivial)

/-- Cut-free `LabIKt2` proof of `¬¬□⊥ → □⊥` (Equation (16) in Section 4.4). -/
theorem labIKt2_dne_box_bot_example :
    LabIKt2.ProvableFormula false (.imp (Formula.box .bot).neg.neg (.box .bot)) := by
  apply LabIKt2.impR
  apply LabIKt2.boxR (w := 1) (by simp) (by simp [worldSymsCedent_singleton]) (by decide)
  rw [show (⟨0, (Formula.box .bot).neg.neg⟩ ::ₘ (0 : Cedent)) =
    ⟨0, .imp (Formula.box .bot).neg .bot⟩ ::ₘ (0 + 0) by
    rw [Multiset.add_zero]; rfl]
  apply LabIKt2.impL
  · apply LabIKt2.impR
    apply LabIKt2.allR (A := .bvar 0) (P := 0) (Nat.zero_lt_succ 0)
      (by simp [propSymsCedent_singleton]) (by simp)
    apply LabIKt2.boxL (w := 1) (by simp)
    apply LabIKt2.allL (A := .bvar 0) (C := .bbox (.prop 0)) (Nat.zero_lt_succ 0) trivial
    apply LabIKt2.bboxL (u := 0) (by simp)
    exact .id trivial
  · apply LabIKt2.allL (A := .bvar 0) (C := .box .bot) (Nat.zero_lt_succ 0) Formula.isClosed_bot
    apply LabIKt2.boxL (w := 1) (by simp)
    exact .id Formula.isClosed_bot

end

end Papers.arxiv_2602_06253
