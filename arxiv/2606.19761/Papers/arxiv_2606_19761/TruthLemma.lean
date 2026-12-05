module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19761.Util
public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Tautology
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.VarSubstitutions
public import Papers.arxiv_2606_19761.FormCountable
public import Papers.arxiv_2606_19761.Truth
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.ProofRules
public import Papers.arxiv_2606_19761.Soundness
public import Papers.arxiv_2606_19761.RenameBound
public import Papers.arxiv_2606_19761.ExistenceLemma
public import Papers.arxiv_2606_19761.Lindenbaum
public import Papers.arxiv_2606_19761.CanonicalModel

/-!
# Completed-Model Truth Lemma and Witnessed Diamond-Successor Existence for $L(\forall)$

Proves the atomic, implicational, existential, modal (`□`), and universal (`∀`) cases of the
truth lemma (`TruthLemma`) for `StandardCompletedModel`, together with the witnessed diamond
successor existence pipeline (`diamond_extension_consistent`, `succ_seed_consistent`,
`diamond_succ_mcs`, `diamond_completed_succ`) via compactness over `succ_seed` and
`RegularLindenbaumLemma`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_19761.truth_bttm`, `truth_prop`, `truth_nom_help`, `truth_svar_help`,
  `truth_nom`, `truth_svar`, `truth_impl`, `has_state_symbol`, `truth_ex`: atomic, propositional,
  implicational, and existential truth-lemma cases, and state-symbol naming in
  `StandardCompletedModel`.
- `Papers.arxiv_2606_19761.mcs_in_witnessed_succ`, `completed_to_witnessed`,
  `mcs_in_completed_succ`, `completed_canonical`: successor invariants for `WitnessedModel` and
  `CompletedModel`.
- `Papers.arxiv_2606_19761.nec_mono`, `box_conj_mem`, `box_conjunction_mem`,
  `box_of_consequence`, `diamond_extension_consistent`, `succ_seed_consistent`,
  `diamond_succ_mcs`, `restrict_canonical_succ`, `diamond_completed_succ`: witnessed
  diamond-successor existence via `succ_seed` compactness and `RegularLindenbaumLemma`.
- `Papers.arxiv_2606_19761.truth_box`, `truth_all`, `TruthLemma`: modal and universal binder
  cases and full structural assembly by well-founded recursion on `Form.depth`.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Steps F–H; §1.7 §TL-fix; §3–§4
  Witnessed MCSs and structural freshness; §6 `CompletedModel`/`ExistenceLemma`).
- `lean-listings/Hybrid-CompletedModel.lean`: lines 447–955.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section AtomicAndPropositionalCases

/-- Truth lemma, falsum case: `⊥` neither belongs to an `MCS_in` world nor holds there. -/
lemma truth_bttm {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    statement ⊥ mcs wit := by
  rw [statement_iff]
  intro Δ h
  have hcons := (MCS_iff.mp (mcs_in_prop mcs wit h).1).1
  rw [consistent_iff] at hcons
  rw [Sat_bttm]
  exact ⟨fun hmem ↦ hcons (Proof.Γ_premise hmem), False.elim⟩

/-- Truth lemma, propositional case: membership of `p` in `Δ` matches `StandardCompletedModel`
satisfaction. -/
lemma truth_prop {Θ : Set (Form TotalSet)} {p : PROP} (mcs : MCS Θ) (wit : witnessed Θ) :
    statement p mcs wit := by
  rw [statement_iff]
  intro Δ h
  have ⟨D_mcs, _⟩ := mcs_in_prop mcs wit h
  rw [Sat_prop, StandardCompletedModel_Vp, Set.mem_ofPred_eq, CompletedModel_Vp,
    WitnessedModel_Vp, Set.GeneratedSubmodel_Vp, Set.mem_ofPred_eq, Canonical_Vp,
    Set.mem_ofPred_eq, coe_val]
  exact ⟨fun hl ↦ ⟨mcs_in_wit mcs wit h, D_mcs, hl⟩, fun a ↦ a.2.2⟩

/-- A nominal `i` belongs to an `MCS_in` world `Δ` iff the completed model assigns `Δ` to `i`. -/
lemma truth_nom_help {Θ : Set (Form TotalSet)} {i : NOM TotalSet} (mcs : MCS Θ)
    (wit : witnessed Θ) {Δ : Set (Form TotalSet)} (h_in : Set.MCS_in Δ mcs wit) :
    ↑i ∈ Δ ↔ ((StandardCompletedModel mcs wit).Vₙ i).1 = Δ := by
  classical
  have ⟨D_mcs, _⟩ := mcs_in_prop mcs wit h_in
  rw [StandardCompletedModel_Vn]
  constructor
  · intro h
    apply choice_intro (fun Γ : Set (Form TotalSet) ↦ Γ = Δ)
    intro Η eta_eq
    have delta_mem : Δ ∈ (Set.GeneratedSubmodel Θ witnessed).Vₙ i := by
      rw [Set.GeneratedSubmodel_Vn, Set.mem_ofPred_eq, Canonical_Vn, Set.mem_ofPred_eq]
      obtain ⟨n, hn⟩ := (Set.MCS_in_iff Δ mcs wit).mp h_in
      rw [WitnessedModel_R] at hn
      exact ⟨⟨n, submodel_canonical_path Θ witnessed wit hn⟩, D_mcs, h⟩
    by_cases h_empty : (WitnessedModel mcs wit).Vₙ i = ∅
    · exfalso
      rw [WitnessedModel_Vn] at h_empty
      rw [h_empty] at delta_mem
      exact (Set.mem_empty_iff_false Δ).mp delta_mem
    · rw [CompletedModel_Vn_of_ne_empty mcs wit h_empty, WitnessedModel_Vn] at eta_eq
      have eta_mem : Η ∈ (Set.GeneratedSubmodel Θ witnessed).Vₙ i := by
        rw [eta_eq]
        exact Set.mem_singleton Η
      exact subsingleton_valuation i mcs eta_mem delta_mem
  · intro h
    rw [← h] at h_in D_mcs ⊢
    clear h
    apply choice_intro (fun Γ : Set (Form TotalSet) ↦ ↑i ∈ Γ)
    intro Η eta_eq
    by_cases h_empty : (WitnessedModel mcs wit).Vₙ i = ∅
    · exfalso
      apply consistent_iff.mp (MCS_iff.mp D_mcs).1
      apply choice_intro (fun Γ ↦ Γ⊢⊥)
      intro Γ hΓ
      rw [CompletedModel_Vn_of_eq_empty mcs wit h_empty] at hΓ
      have hΓeq := Set.singleton_eq_singleton_iff.mp hΓ.symm
      apply Proof.Γ_premise
      rw [hΓeq]
      exact Set.mem_singleton Form.bttm
    · rw [CompletedModel_Vn_of_ne_empty mcs wit h_empty, WitnessedModel_Vn] at eta_eq
      have eta_mem : Η ∈ (Set.GeneratedSubmodel Θ witnessed).Vₙ i := by
        rw [eta_eq]
        exact Set.mem_singleton Η
      rw [Set.GeneratedSubmodel_Vn, Set.mem_ofPred_eq] at eta_mem
      rw [Canonical_Vn, Set.mem_ofPred_eq] at eta_mem
      exact eta_mem.2.2

/-- A state variable `i` belongs to an `MCS_in` world `Δ` iff `StandardCompletedI` assigns `Δ`
to `i`. -/
lemma truth_svar_help {Θ : Set (Form TotalSet)} {i : SVAR} (mcs : MCS Θ) (wit : witnessed Θ)
    {Δ : Set (Form TotalSet)} (h_in : Set.MCS_in Δ mcs wit) :
    ↑i ∈ Δ ↔ (StandardCompletedI mcs wit i).1 = Δ := by
  classical
  have ⟨D_mcs, _⟩ := mcs_in_prop mcs wit h_in
  rw [StandardCompletedI_apply]
  constructor
  · intro h
    apply choice_intro (fun Γ : Set (Form TotalSet) ↦ Γ = Δ)
    intro Η eta_eq
    have delta_mem : Δ ∈ Set.GeneratedSubI Θ witnessed i := by
      rw [Set.GeneratedSubI_apply, Set.mem_ofPred_eq, CanonicalI_apply, Set.mem_ofPred_eq]
      obtain ⟨n, hn⟩ := (Set.MCS_in_iff Δ mcs wit).mp h_in
      rw [WitnessedModel_R] at hn
      exact ⟨⟨n, submodel_canonical_path Θ witnessed wit hn⟩, D_mcs, h⟩
    by_cases h_empty : WitnessedI mcs wit i = ∅
    · exfalso
      rw [WitnessedI_apply] at h_empty
      rw [h_empty] at delta_mem
      exact (Set.mem_empty_iff_false Δ).mp delta_mem
    · rw [CompletedI_apply_of_ne_empty mcs wit h_empty, WitnessedI_apply] at eta_eq
      have eta_mem : Η ∈ Set.GeneratedSubI Θ witnessed i := by
        rw [eta_eq]
        exact Set.mem_singleton Η
      exact subsingleton_i i mcs eta_mem delta_mem
  · intro h
    rw [← h] at h_in D_mcs ⊢
    clear h
    apply choice_intro (fun Γ : Set (Form TotalSet) ↦ ↑i ∈ Γ)
    intro Η eta_eq
    by_cases h_empty : WitnessedI mcs wit i = ∅
    · exfalso
      apply consistent_iff.mp (MCS_iff.mp D_mcs).1
      apply choice_intro (fun Γ ↦ Γ⊢⊥)
      intro Γ hΓ
      rw [CompletedI_apply_of_eq_empty mcs wit h_empty] at hΓ
      have hΓeq := Set.singleton_eq_singleton_iff.mp hΓ.symm
      apply Proof.Γ_premise
      rw [hΓeq]
      exact Set.mem_singleton Form.bttm
    · rw [CompletedI_apply_of_ne_empty mcs wit h_empty, WitnessedI_apply] at eta_eq
      have eta_mem : Η ∈ Set.GeneratedSubI Θ witnessed i := by
        rw [eta_eq]
        exact Set.mem_singleton Η
      rw [Set.GeneratedSubI_apply, Set.mem_ofPred_eq] at eta_mem
      rw [CanonicalI_apply, Set.mem_ofPred_eq] at eta_mem
      exact eta_mem.2.2

/-- Truth lemma, nominal case: `i ∈ Δ` iff `coe Δ` is the denotation of `i`. -/
lemma truth_nom {Θ : Set (Form TotalSet)} {i : NOM TotalSet} (mcs : MCS Θ)
    (wit : witnessed Θ) : statement i mcs wit := by
  rw [statement_iff]
  intro Δ h_in
  rw [Sat_nom]
  constructor
  · intro h
    apply Subtype.ext
    rw [coe_val]
    exact ((truth_nom_help mcs wit h_in).mp h).symm
  · intro h
    apply (truth_nom_help mcs wit h_in).mpr
    have hval := congrArg Subtype.val h
    rw [coe_val] at hval
    exact hval.symm

/-- Truth lemma, state-variable case: `i ∈ Δ` iff `coe Δ` is the value of `i` under
`StandardCompletedI`. -/
lemma truth_svar {Θ : Set (Form TotalSet)} {i : SVAR} (mcs : MCS Θ) (wit : witnessed Θ) :
    statement i mcs wit := by
  rw [statement_iff]
  intro Δ h_in
  rw [Sat_svar]
  constructor
  · intro h
    apply Subtype.ext
    rw [coe_val]
    exact ((truth_svar_help mcs wit h_in).mp h).symm
  · intro h
    apply (truth_svar_help mcs wit h_in).mpr
    have hval := congrArg Subtype.val h
    rw [coe_val] at hval
    exact hval.symm

/-- Truth lemma, implication case: propagates `statement` across `φ ⟶ ψ`. -/
lemma truth_impl {Θ : Set (Form TotalSet)} {φ ψ : Form TotalSet} (mcs : MCS Θ)
    (wit : witnessed Θ) (ih_φ : statement φ mcs wit) (ih_ψ : statement ψ mcs wit) :
    statement (φ ⟶ ψ) mcs wit := by
  rw [statement_iff] at ih_φ ih_ψ ⊢
  intro Δ h_in
  have ⟨D_mcs, _⟩ := mcs_in_prop mcs wit h_in
  rw [Sat_impl]
  constructor
  · intro h1 h2
    exact (ih_ψ h_in).mp (Proof.MCS_mp D_mcs h1 ((ih_φ h_in).mpr h2))
  · intro sat_φ_ψ
    rw [← ih_φ h_in, ← ih_ψ h_in] at sat_φ_ψ
    exact (Proof.MCS_impl D_mcs).mp sat_φ_ψ

/-- Every state in `StandardCompletedModel` is named by some nominal or by `StandardCompletedI`
on some state variable. -/
lemma has_state_symbol {Θ : Set (Form TotalSet)} {mcs : MCS Θ} {wit : witnessed Θ}
    (s : (StandardCompletedModel mcs wit).W) :
    (∃ i, (StandardCompletedModel mcs wit).Vₙ i = s) ∨
      (∃ x, StandardCompletedI mcs wit x = s) := by
  rcases s.2 with s_in | h_dummy
  · refine Or.inl ?_
    have ⟨s_mcs, s_wit⟩ := mcs_in_prop mcs wit s_in
    have ⟨i, sat_i⟩ := Proof.MCS_rich s_mcs s_wit
    have hs := ((statement_iff _ _ _).mp (truth_nom mcs wit) s_in).mp sat_i
    rw [Sat_nom] at hs
    exact ⟨i, hs.symm.trans (Subtype.ext (coe_val s.1 mcs wit s_in))⟩
  · rw [Set.is_dummy_iff, needs_dummy_iff] at h_dummy
    rcases h_dummy with ⟨needs, s_is_dummy⟩
    rcases needs with ⟨i, h⟩ | ⟨x, h⟩
    · refine Or.inl ⟨i, ?_⟩
      rw [StandardCompletedModel_Vn]
      apply Subtype.ext
      apply choice_intro (fun Γ ↦ Γ = s.1)
      intro s' eq
      rw [h] at eq
      exact (Set.singleton_eq_singleton_iff.mp eq).symm.trans s_is_dummy.symm
    · refine Or.inr ⟨x, ?_⟩
      rw [StandardCompletedI_apply]
      apply Subtype.ext
      apply choice_intro (fun Γ ↦ Γ = s.1)
      intro s' eq
      rw [h] at eq
      exact (Set.singleton_eq_singleton_iff.mp eq).symm.trans s_is_dummy.symm

/-- Truth lemma, existential binder case: handles `ex x, ψ` via `has_state_symbol`,
α-renaming, and depth-indexed subformula induction. -/
lemma truth_ex {Θ : Set (Form TotalSet)} {x : SVAR} {ψ : Form TotalSet} (mcs : MCS Θ)
    (wit : witnessed Θ)
    (ih : ∀ {χ : Form TotalSet}, χ.depth < (ex x, ψ).depth → statement χ mcs wit) :
    statement (ex x, ψ) mcs wit := by
  rw [statement_iff]
  intro Δ Δ_in
  have ⟨Δ_mcs, Δ_wit⟩ := mcs_in_prop mcs wit Δ_in
  constructor
  · intro h
    rw [witnessed_def] at Δ_wit
    obtain ⟨i, mem⟩ := Δ_wit h
    have ih_s := (statement_iff _ _ _).mp (@ih (ψ[i // x]) subst_depth'') Δ_in
    have hsat := ih_s.mp mem
    have hax := (valid_iff.mp (WeakSoundness (Proof.ax_q2_contrap (φ := ψ) (i := i) (x := x))))
      (StandardCompletedModel mcs wit) (coe Δ mcs wit Δ_in) (StandardCompletedI mcs wit)
    rw [Sat_impl] at hax
    exact hax hsat
  · rw [ex_sat]
    intro ⟨g', g'_var, g'_ψ⟩
    rcases has_state_symbol (g' x) with ⟨i, sat_i⟩ | ⟨y, sat_y⟩
    · have ih_s := (statement_iff _ _ _).mp (@ih (ψ[i // x]) subst_depth'') Δ_in
      rw [← nom_substitution (is_variant_symm.mp g'_var) sat_i.symm, ← ih_s] at g'_ψ
      exact Proof.MCS_mp Δ_mcs
        (Proof.MCS_thm Δ_mcs (Proof.ax_q2_contrap (φ := ψ) (i := i) (x := x))) g'_ψ
    · have hren :=
        valid_iff.mp (rename_all_bound ψ y) (StandardCompletedModel mcs wit)
          (coe Δ mcs wit Δ_in) g'
      rw [iff_sat] at hren
      rw [hren] at g'_ψ
      rw [← svar_substitution (substable_after_replace ψ) (is_variant_symm.mp g'_var)
        sat_y.symm] at g'_ψ
      have r_ih :=
        (statement_iff _ _ _).mp (@ih ((ψ.replace_bound y)[y // x]) replace_bound_depth') Δ_in
      rw [← r_ih] at g'_ψ
      have hwit := Proof.MCS_with_svar_witness (substable_after_replace ψ) Δ_mcs g'_ψ
      exact Proof.MCS_mp Δ_mcs (Proof.MCS_thm Δ_mcs exists_replace) hwit

end AtomicAndPropositionalCases

section WitnessedDiamondSuccessor

/-- Extend `Set.MCS_in` along a `WitnessedModel` accessibility edge. -/
lemma mcs_in_witnessed_succ {Θ Δ Δ' : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (_hΔ : Set.MCS_in Δ mcs wit) (hR : (WitnessedModel mcs wit).R Δ Δ') :
    Set.MCS_in Δ' mcs wit := by
  rw [WitnessedModel_R, Set.GeneratedSubmodel_R] at hR
  obtain ⟨_, ⟨m, hpath⟩, _⟩ := hR
  rw [Set.MCS_in_iff, WitnessedModel_R]
  exact ⟨m, path_root Θ witnessed hpath⟩

/-- Extract the witnessed-model edge from a completed-model transition rooted at an `MCS_in`
world (excluding the dummy state). -/
lemma completed_to_witnessed {Θ Δ Δ' : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (hΔ : Set.MCS_in Δ mcs wit) (hR : (CompletedModel mcs wit).R Δ Δ') :
    (WitnessedModel mcs wit).R Δ Δ' := by
  rw [CompletedModel_R] at hR
  rcases hR with hW | h
  · exact hW
  · exfalso
    rw [h.1] at hΔ
    have hcons := (MCS_iff.mp (mcs_in_prop mcs wit hΔ).1).1
    exact consistent_iff.mp hcons (Proof.Γ_premise (Set.mem_singleton Form.bttm))

/-- Extend `Set.MCS_in` along a `CompletedModel` accessibility edge. -/
lemma mcs_in_completed_succ {Θ Δ Δ' : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (hΔ : Set.MCS_in Δ mcs wit) (hR : (CompletedModel mcs wit).R Δ Δ') :
    Set.MCS_in Δ' mcs wit :=
  mcs_in_witnessed_succ mcs wit hΔ (completed_to_witnessed mcs wit hΔ hR)

/-- Project a `CompletedModel` edge from an `MCS_in` world to the underlying canonical
relation. -/
lemma completed_canonical {Θ Δ Δ' : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (hΔ : Set.MCS_in Δ mcs wit) (hR : (CompletedModel mcs wit).R Δ Δ') : Canonical.R Δ Δ' := by
  have hW := completed_to_witnessed mcs wit hΔ hR
  rw [WitnessedModel_R, Set.GeneratedSubmodel_R] at hW
  exact hW.2.2

/-- K-distribution lifted to theorems: `□` is monotone under provable implication. -/
def nec_mono {N : Set ℕ} {a b : Form N} (h : ⊢(a ⟶ b)) : ⊢(□a ⟶ □b) :=
  Proof.mp Proof.ax_k (Proof.necess h)

/-- `□` distributes over conjunction inside any maximal consistent set. -/
lemma box_conj_mem {Δ : Set (Form TotalSet)} (mcs : MCS Δ) {a b : Form TotalSet}
    (h1 : □a ∈ Δ) (h2 : □b ∈ Δ) : □(a ⋀ b) ∈ Δ := by
  have s1 : (□a ⟶ □(b ⟶ (a ⋀ b))) ∈ Δ :=
    Proof.MCS_thm mcs (nec_mono (Proof.tautology conj_intro))
  have s2 : □(b ⟶ (a ⋀ b)) ∈ Δ := Proof.MCS_mp mcs s1 h1
  have s3 : (□(b ⟶ (a ⋀ b)) ⟶ (□b ⟶ □(a ⋀ b))) ∈ Δ := Proof.MCS_thm mcs Proof.ax_k
  have s4 : (□b ⟶ □(a ⋀ b)) ∈ Δ := Proof.MCS_mp mcs s3 s2
  exact Proof.MCS_mp mcs s4 h2

/-- The conjunction of any finite list of `{χ | □χ ∈ Δ}`-members has its necessity in `Δ`. -/
lemma box_conjunction_mem {Δ : Set (Form TotalSet)} (mcs : MCS Δ)
    (L : List ↥{χ : Form TotalSet | □χ ∈ Δ}) :
    □(conjunction {χ : Form TotalSet | □χ ∈ Δ} L) ∈ Δ := by
  induction L with
  | nil =>
      rw [conjunction_nil]
      exact Proof.MCS_thm mcs (Proof.necess (Proof.tautology imp_refl))
  | cons c _ ih =>
      rw [conjunction_cons]
      exact box_conj_mem mcs c.2 ih

/-- Syntactic consequences of the box-reduct `{χ | □χ ∈ Δ}` have their necessity in `Δ`. -/
lemma box_of_consequence {Δ : Set (Form TotalSet)} (mcs : MCS Δ) {α : Form TotalSet}
    (h : {χ : Form TotalSet | □χ ∈ Δ}⊢α) : □α ∈ Δ := by
  obtain ⟨L, pf⟩ := h
  have hconjbox := box_conjunction_mem mcs L
  have hmono : (□(conjunction {χ : Form TotalSet | □χ ∈ Δ} L) ⟶ □α) ∈ Δ :=
    Proof.MCS_thm mcs (nec_mono pf)
  exact Proof.MCS_mp mcs hmono hconjbox

/-- If `◇ ψ ∈ Δ` for an MCS `Δ`, then `{ψ} ∪ {χ | □χ ∈ Δ}` is consistent. -/
theorem diamond_extension_consistent {Δ : Set (Form TotalSet)} (mcs : MCS Δ) (ψ : Form TotalSet)
    (hdia : ◇ ψ ∈ Δ) : consistent ({ψ} ∪ {χ | □χ ∈ Δ}) := by
  rw [consistent_iff]
  intro hcon
  rw [Set.union_comm] at hcon
  have hB : {χ : Form TotalSet | □χ ∈ Δ}⊢(ψ ⟶ ⊥) := Proof.Deduction.mpr hcon
  have hbox : □(ψ ⟶ ⊥) ∈ Δ := box_of_consequence mcs hB
  rw [Form.diamond_def, Form.neg_def, Form.neg_def] at hdia
  have hcons := (MCS_iff.mp mcs).1
  exact consistent_iff.mp hcons (Proof.Γ_premise (Proof.MCS_mp mcs hdia hbox))

/-- Consistency of `succ_seed`: any finite derivation from `succ_seed` lands in a single stage
`wcond ... N` together with the box-reduct `{χ | □χ ∈ Δ}`, whose diamond consistency yields a
contradiction. -/
theorem succ_seed_consistent {Δ : Set (Form TotalSet)} (mcs : MCS Δ) (wit : witnessed Δ)
    {ψ : Form TotalSet} (hdia : ◇ ψ ∈ Δ) (enum : ℕ → Form TotalSet) :
    consistent (succ_seed enum mcs wit hdia) := by
  classical
  rw [consistent_iff]
  intro hbot
  obtain ⟨L, pf⟩ := hbot
  obtain ⟨N, hbound⟩ := seed_list_bound enum mcs wit hdia L
  set cN := conjunction' (wcond enum mcs wit hdia N).val
  have hconj : ({χ | □χ ∈ Δ} ∪ {cN})⊢conjunction (succ_seed enum mcs wit hdia) L := by
    apply Γ_conjunction_of_premises
    intro x hx
    by_cases hw : x.val ∈ (wcond enum mcs wit hdia N).val
    · have h1 : ({cN} : Set (Form TotalSet))⊢x.val :=
        Proof.Γ_mp (Proof.Γ_theorem (conj'_imp_mem hw) {cN})
          (Proof.Γ_premise (Set.mem_singleton cN))
      exact Proof.increasing_consequence h1 Set.subset_union_right
    · have hb : □x.val ∈ Δ := (hbound x hx).resolve_right hw
      exact Proof.Γ_premise (Set.mem_union_left _ hb)
  have hbox_bot : ({χ | □χ ∈ Δ} ∪ {cN})⊢(⊥ : Form TotalSet) :=
    Proof.Γ_mp (Proof.Γ_theorem pf _) hconj
  have hB : {χ : Form TotalSet | □χ ∈ Δ}⊢(cN ⟶ ⊥) := Proof.Deduction.mpr hbox_bot
  have hbox : □(cN ⟶ ⊥) ∈ Δ := box_of_consequence mcs hB
  have hdiaN : ◇ cN ∈ Δ := (wcond enum mcs wit hdia N).2.2
  rw [Form.diamond_def, Form.neg_def, Form.neg_def] at hdiaN
  have hcons := (MCS_iff.mp mcs).1
  exact consistent_iff.mp hcons (Proof.Γ_premise (Proof.MCS_mp mcs hdiaN hbox))

/-- Witnessed diamond-successor existence: given `◇ ψ ∈ Δ` for a witnessed MCS `Δ`, builds a
witnessed MCS `Γ'` satisfying `Canonical.R Δ Γ'` and `ψ ∈ Γ'`. -/
theorem diamond_succ_mcs {Δ : Set (Form TotalSet)} (mcs : MCS Δ) (wit : witnessed Δ)
    (ψ : Form TotalSet) (hdia : ◇ ψ ∈ Δ) :
    ∃ Γ' : Set (Form TotalSet),
      Canonical.R Δ Γ' ∧ ψ ∈ Γ' ∧ MCS Γ' ∧ witnessed Γ' := by
  obtain ⟨f, f_inj⟩ := exists_injective_nat (Form TotalSet)
  let enum := f.invFun
  have enum_inv : ∀ φ, enum (f φ) = φ := fun φ ↦ f.leftInverse_invFun f_inj φ
  have hcons := succ_seed_consistent mcs wit hdia enum
  obtain ⟨Γ', hsub, hmcs⟩ := RegularLindenbaumLemma (succ_seed enum mcs wit hdia) hcons
  refine ⟨Γ', ?_, ?_, hmcs, ?_⟩
  · rw [Canonical_R, restrict_by_iff]
    refine ⟨mcs, hmcs, fun {χ} hbox ↦ hsub ?_⟩
    rw [mem_succ_seed_iff]
    exact Or.inl hbox
  · apply hsub
    rw [mem_succ_seed_iff]
    refine Or.inr ⟨0, ?_⟩
    rw [wcond_zero]
    exact _root_.List.mem_cons_self
  · rw [witnessed_def]
    intro χ hχ
    split
    · next x σ =>
        have heq : ((all x, σ ⟶ ⊥) ⟶ ⊥) = ex x, σ := by
          rw [Form.bind_dual_def, Form.neg_def, Form.neg_def]
        have hχ' : (ex x, σ) ∈ Γ' := by rwa [← heq]
        obtain ⟨i, hi⟩ :=
          wcond_step_mem enum mcs wit hdia (f (ex x, σ)) x σ (enum_inv (ex x, σ))
        have hseed : ((ex x, σ) ⟶ σ[i // x]) ∈ succ_seed enum mcs wit hdia := by
          rw [mem_succ_seed_iff]
          exact Or.inr ⟨f (ex x, σ) + 1, hi⟩
        exact ⟨i, Proof.MCS_mp hmcs (hsub hseed) hχ'⟩
    · exact hχ

/-- Extend a `restrict_by witnessed Canonical.R` path along a witnessed canonical edge. -/
lemma restrict_canonical_succ {Θ Δ Δ' : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (hΔ : Set.MCS_in Δ mcs wit) (hR : Canonical.R Δ Δ') (hΔ' : witnessed Δ') :
    ∃ n, path (restrict_by witnessed Canonical.R) Θ Δ' n := by
  obtain ⟨n, hpath⟩ := mcs_in_wit mcs wit hΔ
  have hw : witnessed Δ := (mcs_in_prop mcs wit hΔ).2
  refine ⟨n + 1, ?_⟩
  rw [path_succ]
  exact ⟨Δ, (restrict_by_iff _ _ _ _).mpr ⟨hw, hΔ', hR⟩, hpath⟩

/-- From `◇ ψ ∈ Δ` at an `MCS_in` world `Δ`, build a reachable `CompletedModel` successor `Δ'`
containing `ψ`. -/
lemma diamond_completed_succ {Θ Δ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (hΔ : Set.MCS_in Δ mcs wit) (ψ : Form TotalSet) (hdia : ◇ ψ ∈ Δ) :
    ∃ Δ' : Set (Form TotalSet),
      Set.MCS_in Δ' mcs wit ∧ (CompletedModel mcs wit).R Δ Δ' ∧ ψ ∈ Δ' := by
  have ⟨Δ_mcs, hwitΔ⟩ := mcs_in_prop mcs wit hΔ
  obtain ⟨Γ', hcan, hψ, hmcs, hwitΓ'⟩ := diamond_succ_mcs Δ_mcs hwitΔ ψ hdia
  obtain ⟨m, hpath⟩ := restrict_canonical_succ mcs wit hΔ hcan hwitΓ'
  have hW : (WitnessedModel mcs wit).R Δ Γ' := by
    rw [WitnessedModel_R, Set.GeneratedSubmodel_R]
    obtain ⟨n, hΔpath⟩ := mcs_in_wit mcs wit hΔ
    exact ⟨⟨n, hΔpath⟩, ⟨m, hpath⟩, hcan⟩
  have hcomp : (CompletedModel mcs wit).R Δ Γ' := by
    rw [CompletedModel_R]
    exact Or.inl hW
  exact ⟨Γ', mcs_in_witnessed_succ mcs wit hΔ hW, hcomp, hψ⟩

end WitnessedDiamondSuccessor

section ModalUniversalAndAssembly

/-- Truth lemma, necessity case: `□ψ ∈ Δ` iff `coe Δ` satisfies `□ψ` in
`StandardCompletedModel`. -/
lemma truth_box {ψ : Form TotalSet} {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (ih : statement ψ mcs wit) : statement (□ψ) mcs wit := by
  rw [statement_iff] at ih ⊢
  intro Δ h_in
  have ⟨Δ_mcs, _⟩ := mcs_in_prop mcs wit h_in
  rw [Sat_box]
  constructor
  · intro h_box s' hR
    rw [StandardCompletedModel_R, coe_val] at hR
    rcases s'.2 with hmem | hdummy
    · have hmem_ψ := R_nec h_box (completed_canonical mcs wit h_in hR)
      have hsat := (ih hmem).mp hmem_ψ
      have hcoe : coe s'.1 mcs wit hmem = s' := Subtype.ext (coe_val s'.1 mcs wit hmem)
      rwa [hcoe] at hsat
    · exfalso
      rw [Set.is_dummy_iff] at hdummy
      have hbot_in := mcs_in_completed_succ mcs wit h_in hR
      rw [hdummy.2] at hbot_in
      have hcons := (MCS_iff.mp (mcs_in_prop mcs wit hbot_in).1).1
      exact consistent_iff.mp hcons (Proof.Γ_premise (Set.mem_singleton Form.bttm))
  · intro h_sat
    classical
    by_cases h : □ψ ∈ Δ
    · exact h
    · exfalso
      have hnec : ∼(□ψ) ∈ Δ := (Proof.MCS_max Δ_mcs).mp h
      have hdia : ◇ (∼ψ) ∈ Δ :=
        Proof.MCS_mp Δ_mcs (Proof.MCS_thm Δ_mcs Proof.not_nec_to_diamond) hnec
      obtain ⟨Δ', hΔ'in, hR', hneg⟩ := diamond_completed_succ mcs wit h_in (∼ψ) hdia
      have hR_std :
          (StandardCompletedModel mcs wit).R (coe Δ mcs wit h_in) (coe Δ' mcs wit hΔ'in) := by
        rw [StandardCompletedModel_R, coe_val, coe_val]
        exact hR'
      have hsatψ := h_sat (coe Δ' mcs wit hΔ'in) hR_std
      have hψmem : ψ ∈ Δ' := (ih hΔ'in).mpr hsatψ
      have ⟨Δ'_mcs, _⟩ := mcs_in_prop mcs wit hΔ'in
      rw [Form.neg_def] at hneg
      have hbot : Form.bttm ∈ Δ' := Proof.MCS_mp Δ'_mcs hneg hψmem
      have hcons := (MCS_iff.mp Δ'_mcs).1
      exact consistent_iff.mp hcons (Proof.Γ_premise hbot)

/-- Truth lemma, universal binder case: handles `all x, ψ` uniformly (whether `x` is free in `ψ`
or not) via `has_state_symbol`, α-renaming, and depth-indexed subformula induction. -/
lemma truth_all {ψ : Form TotalSet} {x : SVAR} {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ)
    (ih : ∀ {χ : Form TotalSet}, χ.depth < (all x, ψ).depth → statement χ mcs wit) :
    statement (all x, ψ) mcs wit := by
  rw [statement_iff]
  intro Δ h_in
  have ⟨Δ_mcs, Δ_wit⟩ := mcs_in_prop mcs wit h_in
  rw [Sat_bind]
  constructor
  · intro hall g' hvar
    rcases has_state_symbol (g' x) with ⟨i, sat_i⟩ | ⟨y, sat_y⟩
    · have hmem : ψ[i // x] ∈ Δ :=
        Proof.MCS_mp Δ_mcs (Proof.MCS_thm Δ_mcs (Proof.ax_q2_nom ψ x i)) hall
      have hih := (statement_iff _ _ _).mp (@ih (ψ[i // x]) subst_depth_bind) h_in
      exact (nom_substitution (is_variant_symm.mp hvar) sat_i.symm).mp (hih.mp hmem)
    · have hpf : ⊢((all x, ψ) ⟶ ((ψ.replace_bound y)[y // x])) :=
        Proof.hs
          (Proof.mp Proof.b363
            (Proof.general x (Proof.mp (Proof.tautology iff_elim_l) (rename_all_bound_pf ψ y))))
          (Proof.ax_q2_svar (ψ.replace_bound y) x y (substable_after_replace ψ))
      have hmem : ((ψ.replace_bound y)[y // x]) ∈ Δ :=
        Proof.MCS_mp Δ_mcs (Proof.MCS_thm Δ_mcs hpf) hall
      have hdepth : ((ψ.replace_bound y)[y // x]).depth < (all x, ψ).depth := by
        rw [subst_depth', replace_bound_depth]
        exact sub_depth_bind x ψ
      have hih := (statement_iff _ _ _).mp (@ih ((ψ.replace_bound y)[y // x]) hdepth) h_in
      have hsatsub := hih.mp hmem
      have hsatrepl :=
        (svar_substitution (substable_after_replace ψ) (is_variant_symm.mp hvar)
          sat_y.symm).mp hsatsub
      have hren :=
        valid_iff.mp (rename_all_bound ψ y) (StandardCompletedModel mcs wit)
          (coe Δ mcs wit h_in) g'
      rw [iff_sat] at hren
      exact hren.mpr hsatrepl
  · intro hsat
    classical
    by_contra hnotmem
    have hex : (ex x, ∼ψ) ∈ Δ := by
      by_contra hc
      have h2 : (∼(ex x, ∼ψ)) ∈ Δ := (Proof.MCS_max Δ_mcs).mp hc
      exact hnotmem ((Proof.MCS_rw Δ_mcs Proof.bind_dual).mpr h2)
    rw [witnessed_def] at Δ_wit
    obtain ⟨i, hwit⟩ := Δ_wit hex
    have hwit' : (∼(ψ[i // x])) ∈ Δ := by
      have heq : (∼ψ)[i // x] = ∼(ψ[i // x]) := by
        rw [Form.neg_def, Form.neg_def, subst_nom_impl, subst_nom_bttm]
      rwa [heq] at hwit
    let g : I (StandardCompletedModel mcs wit).W :=
      Function.update (StandardCompletedI mcs wit) x ((StandardCompletedModel mcs wit).Vₙ i)
    have hgvar : is_variant g (StandardCompletedI mcs wit) x := by
      rw [is_variant_iff]
      intro z hz
      exact Function.update_of_ne hz.symm _ _
    have hgx : g x = (StandardCompletedModel mcs wit).Vₙ i := Function.update_self x _ _
    have hsatg := hsat g hgvar
    have hsatsub := (nom_substitution (is_variant_symm.mp hgvar) hgx).mpr hsatg
    have hih := (statement_iff _ _ _).mp (@ih (ψ[i // x]) subst_depth_bind) h_in
    have hmem : ψ[i // x] ∈ Δ := hih.mpr hsatsub
    exact (Proof.MCS_max Δ_mcs).mpr hwit' hmem

/-- The truth lemma: membership in any reachable `Set.MCS_in` world of `StandardCompletedModel`
coincides with satisfaction in `(StandardCompletedModel mcs wit, coe Δ,
StandardCompletedI mcs wit)`, proved by well-founded recursion on `Form.depth`. -/
theorem TruthLemma (φ : Form TotalSet) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) : statement φ mcs wit := by
  cases φ with
  | bttm => exact truth_bttm mcs wit
  | prop p => exact truth_prop mcs wit
  | nom i => exact truth_nom mcs wit
  | svar x => exact truth_svar mcs wit
  | impl ψ χ =>
      exact truth_impl (φ := ψ) (ψ := χ) mcs wit (TruthLemma ψ mcs wit) (TruthLemma χ mcs wit)
  | box ψ => exact truth_box mcs wit (TruthLemma ψ mcs wit)
  | bind x ψ => exact truth_all (ψ := ψ) (x := x) mcs wit (fun {χ} _ ↦ TruthLemma χ mcs wit)
termination_by φ.depth
decreasing_by
  all_goals first
    | exact sub_depth_impl_l _ _
    | exact sub_depth_impl_r _ _
    | exact sub_depth_box _
    | assumption

end ModalUniversalAndAssembly

end Papers.arxiv_2606_19761
