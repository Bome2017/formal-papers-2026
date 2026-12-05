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
public import Papers.arxiv_2606_19761.NomSubstitutions
public import Papers.arxiv_2606_19761.OddNoms
public import Papers.arxiv_2606_19761.ProofDeduction

/-!
# Nominal Generalization, Renaming, and Odd-Nominal Invariance Rules for $L(\forall)$

Formalizes the nominal proof-transformation rules for hybrid logic $L(\forall)$, including
generalization over a nominal via a fresh state variable (`generalize_constants`,
`generalize_constants_rev`, `generalize_constants_iff`), structural nominal renaming on Hilbert
derivations and its formula/nominal inventory bounds (`rename_constants_fwd`, `formulasIn_cast`,
`proof_noms_cast`, `formulasIn_rename_constants_fwd`, `mem_proof_noms_rename_constants_fwd`,
`not_mem_proof_noms_rename_constants_fwd`, `rename_constants`), bulk nominal substitution along
fresh sequences (`proof_sketch`), and invariance of theoremhood, syntactic consequence, and
consistency under the odd-nominal embedding (`pf_odd_noms`, `pf_odd_noms_set`,
`odd_noms_set_cons`).

## Main declarations

- `Papers.arxiv_2606_19761.Proof.generalize_constants`, `Proof.generalize_constants_rev`,
  `Proof.generalize_constants_iff`: universal generalization over a nominal.
- `Papers.arxiv_2606_19761.Proof.formulasIn_cast`, `Proof.proof_noms_cast`,
  `Proof.rename_constants_fwd`, `Proof.formulasIn_rename_constants_fwd`,
  `Proof.mem_proof_noms_rename_constants_fwd`,
  `Proof.not_mem_proof_noms_rename_constants_fwd`, `Proof.rename_constants`: structural nominal
  renaming on derivations and its nominal inventory properties.
- `Papers.arxiv_2606_19761.Proof.proof_sketch`, `Proof.pf_odd_noms`, `Proof.pf_odd_noms_set`,
  `Proof.odd_noms_set_cons`: bulk-substitution and odd-nominal invariance of provability and
  consistency.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step B; §2 Background: proof
  system and nominal substitution; §4 Completeness).
- `lean-listings/Hybrid-ProofUtils.lean`: lines 268–540.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

namespace Proof

noncomputable section

section Nominals

/-- Generalizing a nominal `i` to a fresh universal state variable `x ≥ φ.new_var`:
from `⊢φ`, deduce `⊢(all x, φ[x // i])`. -/
def generalize_constants {N : Set ℕ} {φ : Form N} {x : SVAR} (i : NOM N)
    (h : x ≥ φ.new_var) : (⊢φ) → ⊢(all x, φ[x // i]) := by
  intro pf
  apply general x
  induction pf generalizing x with
  | @tautology φ ht =>
      apply tautology
      intro e
      let f' : Form N → Bool := fun ψ ↦ e.f (ψ[x // i])
      have p1 : f' ⊥ = false := by
        simp only [f', nom_subst_svar_bttm, e.p1]
      have p2 : ∀ ψ χ : Form N, f' (ψ ⟶ χ) = true ↔ (¬ f' ψ = true ∨ f' χ = true) := by
        intro ψ χ
        change e.f ((ψ ⟶ χ)[x // i]) = true ↔ _
        simp only [nom_subst_svar_impl, f']
        exact e.p2 (ψ[x // i]) (χ[x // i])
      exact ht ⟨f', p1, p2⟩
  | @general φ v _ ih =>
      rw [nom_subst_svar_bind]
      exact general v (ih (new_var_geq2 h).2)
  | @necess ψ _ ih =>
      rw [nom_subst_svar_box]
      exact necess (ih (new_var_geq3 h))
  | @mp φ ψ _ _ ih1 ih2 =>
      let y := (φ ⟶ ψ).new_var
      have ih1_cond : y ≥ (φ ⟶ ψ).new_var := svar_ge_letter.mpr (Nat.le_refl _)
      have ⟨ih2_cond, sub_cond⟩ := new_var_geq1 ih1_cond
      have ih1' := ih1 ih1_cond
      have ih2' := ih2 ih2_cond
      rw [nom_subst_svar_impl] at ih1'
      have l1 := general y (mp ih1' ih2')
      have l2 := ax_q2_svar (ψ[y // i]) y x (new_var_subst h)
      have l3 := mp l2 l1
      rw [nom_subst_trans i x y sub_cond] at l3
      exact l3
  | @ax_k φ ψ =>
      simp only [nom_subst_svar_impl, nom_subst_svar_box]
      exact ax_k
  | @ax_q1 φ ψ v h2 =>
      simp only [nom_subst_svar_impl, nom_subst_svar_bind]
      apply ax_q1
      have hge := new_var_geq2 (new_var_geq1 h).1
      have ha : x ≥ φ.new_var := (new_var_geq1 hge.2).1
      have hb : v ≠ x := diffsvar hge.1
      rw [Bool.eq_false_iff]
      intro htrue
      have hf := (scz i ha hb).mpr htrue
      rw [h2] at hf
      exact Bool.false_ne_true hf
  | @ax_q2_svar φ y v h2 =>
      have hge := new_var_geq2 (new_var_geq1 h).1
      have c2 : x ≥ φ.new_var := hge.2
      have c3 : y ≠ x := diffsvar hge.1
      have c := new_var_subst' i h2 c2 c3
      have l1 := ax_q2_svar (φ[x // i]) y v c
      rw [nom_svar_subst_symm c3] at l1
      simp only [nom_subst_svar_impl, nom_subst_svar_bind]
      exact l1
  | @ax_q2_nom φ v j =>
      simp only [nom_subst_svar_impl, nom_subst_svar_bind]
      have f3 := diffsvar (new_var_geq2 (new_var_geq1 h).1).1
      by_cases ji : j = i
      · subst ji
        have f2 := (new_var_geq2 (new_var_geq1 h).1).2
        have f1 := @new_var_subst'' N φ x v f2
        have hsub := new_var_subst' j f1 f2 f3
        have l1 := ax_q2_svar (φ[x // j]) v x hsub
        rw [subst_collect_all]
        exact l1
      · rw [← nom_nom_subst_symm ji f3]
        exact ax_q2_nom (φ[x // i]) v j
  | @ax_name v =>
      rw [Form.bind_dual_def, Form.neg_def, Form.neg_def]
      simp only [nom_subst_svar_impl, nom_subst_svar_bttm, nom_subst_svar_bind,
        nom_subst_svar_svar]
      rw [← Form.neg_def, ← Form.neg_def, ← Form.bind_dual_def]
      exact ax_name v
  | @ax_nom φ v m n =>
      simp only [nom_subst_svar_bind, nom_subst_svar_impl, nec_subst_nom, pos_subst_nom]
      exact ax_nom m n
  | @ax_brcn φ v =>
      simp only [nom_subst_svar_impl, nom_subst_svar_bind, nom_subst_svar_box]
      exact ax_brcn

/-- Instantiating a generalized nominal substitution back to `i`: from `⊢(all x, φ[x // i])`
with `x ≥ φ.new_var`, deduce `⊢φ`. -/
def generalize_constants_rev {N : Set ℕ} {φ : Form N} {x : SVAR} (i : NOM N)
    (h : x ≥ φ.new_var) : (⊢(all x, φ[x // i])) → ⊢φ := by
  intro pf
  have l1 := ax_q2_nom (φ[x // i]) x i
  have l2 := mp l1 pf
  rw [svar_svar_nom_subst h, nom_subst_self] at l2
  exact l2

/-- Equivalence between theoremhood of `φ` and `all x, φ[x // i]` for fresh `x ≥ φ.new_var`. -/
def generalize_constants_iff {N : Set ℕ} {φ : Form N} {x : SVAR} (i : NOM N)
    (h : x ≥ φ.new_var) : (⊢φ) ⇔ (⊢(all x, φ[x // i])) :=
  TypeIff.intro _ _ (generalize_constants i h) (generalize_constants_rev i h)

/-- Transporting a derivation along a formula equality preserves `Proof.formulasIn`. -/
lemma formulasIn_cast {N : Set ℕ} {α β : Form N} (h : α = β) (pf : Proof α) :
    (h ▸ pf).formulasIn = pf.formulasIn := by
  subst h
  rfl

/-- Transporting a derivation along a formula equality preserves `Proof.proof_noms`. -/
lemma proof_noms_cast {N : Set ℕ} {α β : Form N} (h : α = β) (pf : Proof α) :
    (h ▸ pf).proof_noms = pf.proof_noms := by
  subst h
  rfl

/-- Forward rename: substitute nominal `new` for `old` structurally on a derivation `Proof φ`. -/
def rename_constants_fwd {N : Set ℕ} {φ : Form N} (new old : NOM N) (pf : Proof φ) :
    Proof (φ[new // old]) :=
  match pf with
  | .general v pf' => general v (rename_constants_fwd new old pf')
  | .necess pf' => necess (rename_constants_fwd new old pf')
  | .mp pf1 pf2 => mp (rename_constants_fwd new old pf1) (rename_constants_fwd new old pf2)
  | .tautology ht => tautology (tautology_nom_subst ht new old)
  | .ax_k => ax_k
  | .ax_q1 φ' ψ h =>
      ax_q1 (φ'[new // old]) (ψ[new // old]) (by simpa [is_free_nom_subst_nom] using h)
  | .ax_q2_svar φ' v s p =>
      (by
        have eq : ((all v, φ') ⟶ φ'[s // v])[new // old] =
            (all v, φ'[new // old]) ⟶ (φ'[new // old])[s // v] := by
          simp only [nom_subst_nom_impl, nom_subst_nom_bind, nom_svar_subst_comm_nom]
        exact eq.symm ▸ ax_q2_svar (φ'[new // old]) v s
          (by simpa [is_substable_nom_subst_nom] using p))
  | .ax_q2_nom φ' v s =>
      (nom_subst_ax_q2_nom (φ := φ') (v := v) (s := s) (new := new) (old := old)).symm ▸
        ax_q2_nom (φ'[new // old]) v (if s = old then new else s)
  | .ax_name v => ax_name v
  | @ax_nom _ φ' v m n =>
      (nom_subst_ax_nom (φ := φ') (v := v) (m := m) (n := n) (new := new) (old := old)).symm ▸
        ax_nom (φ := φ'[new // old]) (v := v) m n
  | .ax_brcn => ax_brcn

/-- Structural nominal renaming maps `pf.formulasIn` elementwise by `(·[new // old])`. -/
theorem formulasIn_rename_constants_fwd {N : Set ℕ} {φ : Form N} (new old : NOM N)
    (pf : Proof φ) :
    (rename_constants_fwd new old pf).formulasIn = pf.formulasIn.map (·[new // old]) := by
  induction pf with
  | general v pf ih =>
      simp only [rename_constants_fwd, Proof.formulasIn_general, _root_.List.map_cons,
        nom_subst_nom_bind, ih]
  | necess pf ih =>
      simp only [rename_constants_fwd, Proof.formulasIn_necess, _root_.List.map_cons,
        nom_subst_nom_box, ih]
  | @mp φ' ψ' pf1 pf2 ih1 ih2 =>
      have hmp :
          (mp (rename_constants_fwd new old pf1)
              (rename_constants_fwd new old pf2)).formulasIn =
            ψ'[new // old] :: (rename_constants_fwd new old pf1).formulasIn ++
              (rename_constants_fwd new old pf2).formulasIn :=
        Proof.formulasIn_mp (φ := φ'[new // old]) (ψ := ψ'[new // old])
          (rename_constants_fwd new old pf1) (rename_constants_fwd new old pf2)
      rw [rename_constants_fwd, hmp, Proof.formulasIn_mp, _root_.List.map_append,
        _root_.List.map_cons, ih1, ih2]
  | tautology _ =>
      simp only [rename_constants_fwd, Proof.formulasIn_tautology, _root_.List.map_cons,
        _root_.List.map_nil]
  | ax_k =>
      simp only [rename_constants_fwd, Proof.formulasIn_ax_k, _root_.List.map_cons,
        _root_.List.map_nil, nom_subst_nom_impl, nom_subst_nom_box]
  | ax_q1 _ _ _ =>
      simp only [rename_constants_fwd, Proof.formulasIn_ax_q1, _root_.List.map_cons,
        _root_.List.map_nil, nom_subst_nom_impl, nom_subst_nom_bind]
  | ax_q2_svar φ' v s p =>
      have eq : ((all v, φ') ⟶ φ'[s // v])[new // old] =
          (all v, φ'[new // old]) ⟶ (φ'[new // old])[s // v] := by
        simp only [nom_subst_nom_impl, nom_subst_nom_bind, nom_svar_subst_comm_nom]
      have hfi := formulasIn_cast eq.symm
        (ax_q2_svar (φ'[new // old]) v s (by simpa [is_substable_nom_subst_nom] using p))
      simp only [rename_constants_fwd, Proof.formulasIn_ax_q2_svar, _root_.List.map_cons,
        _root_.List.map_nil, hfi, eq]
  | ax_q2_nom φ' v s =>
      have eq := nom_subst_ax_q2_nom (φ := φ') (v := v) (s := s) (new := new) (old := old)
      have hfi := formulasIn_cast eq.symm
        (ax_q2_nom (φ'[new // old]) v (if s = old then new else s))
      simp only [rename_constants_fwd, Proof.formulasIn_ax_q2_nom, _root_.List.map_cons,
        _root_.List.map_nil, hfi, eq]
  | ax_name v =>
      have heq : ((ex v, (v : Form N))[new // old]) = ex v, v := by
        rw [Form.bind_dual_def, Form.neg_def, Form.neg_def]
        simp only [nom_subst_nom_impl, nom_subst_nom_bttm, nom_subst_nom_bind,
          nom_subst_nom_svar]
      rw [rename_constants_fwd, Proof.formulasIn_ax_name, _root_.List.map_cons,
        _root_.List.map_nil]
      conv_rhs => rw [heq]
      exact Proof.formulasIn_ax_name v
  | @ax_nom φ' v m n =>
      have eq := nom_subst_ax_nom (φ := φ') (v := v) (m := m) (n := n) (new := new) (old := old)
      have hfi := formulasIn_cast eq.symm (ax_nom (φ := φ'[new // old]) (v := v) m n)
      simp only [rename_constants_fwd, Proof.formulasIn_ax_nom, _root_.List.map_cons,
        _root_.List.map_nil, hfi, eq]
  | ax_brcn =>
      simp only [rename_constants_fwd, Proof.formulasIn_ax_brcn, _root_.List.map_cons,
        _root_.List.map_nil, nom_subst_nom_impl, nom_subst_nom_bind, nom_subst_nom_box]

/-- Any nominal appearing in `rename_constants_fwd new old pf` either already appeared in `pf`
or equals `new`. -/
lemma mem_proof_noms_rename_constants_fwd {N : Set ℕ} {φ : Form N} (new old : NOM N)
    (pf : Proof φ) {k : NOM N} (hk : k ∈ (rename_constants_fwd new old pf).proof_noms) :
    k ∈ pf.proof_noms ∨ k = new := by
  rw [Proof.proof_noms_def, _root_.List.mem_dedup, _root_.List.mem_flatMap] at hk ⊢
  obtain ⟨χ, hχ, hkχ⟩ := hk
  rw [formulasIn_rename_constants_fwd] at hχ
  obtain ⟨χ', hχ', hχeq⟩ := _root_.List.mem_map.mp hχ
  subst hχeq
  rcases list_noms_subst hkχ with ⟨hk', _⟩ | hknew
  · exact Or.inl ⟨χ', hχ', hk'⟩
  · exact Or.inr hknew

/-- Replacing `old` by a distinct nominal `new` removes `old` from `proof_noms`. -/
lemma not_mem_proof_noms_rename_constants_fwd {N : Set ℕ} {φ : Form N} (new old : NOM N)
    (pf : Proof φ) (hne : new ≠ old) : old ∉ (rename_constants_fwd new old pf).proof_noms := by
  intro hk
  rw [Proof.proof_noms_def, _root_.List.mem_dedup, _root_.List.mem_flatMap] at hk
  obtain ⟨χ, hχ, hkχ⟩ := hk
  rw [formulasIn_rename_constants_fwd] at hχ
  obtain ⟨χ', _, hχeq⟩ := _root_.List.mem_map.mp hχ
  subst hχeq
  cases list_noms_subst hkχ with
  | inl h => exact h.2 rfl
  | inr h => exact hne h.symm

/-- Equivalence between theoremhood of `φ` and `φ[j // i]` when `j` does not occur in `φ`. -/
def rename_constants {N : Set ℕ} {φ : Form N} (j i : NOM N) (h : nom_occurs j φ = false) :
    (⊢φ) ⇔ (⊢(φ[j // i])) := by
  apply TypeIff.intro
  · exact rename_constants_fwd j i
  · intro pf
    let x := (φ[j // i]).new_var
    have x_geq : x ≥ (φ[j // i]).new_var := svar_ge_letter.mpr (Nat.le_refl _)
    have l1 := generalize_constants j x_geq pf
    have hdbl : φ[j // i][x // j] = φ[x // i] := dbl_subst_nom i h
    rw [hdbl] at l1
    have l2 := ax_q2_nom (φ[x // i]) x i
    have l3 := mp l2 l1
    rw [← eq_new_var] at x_geq
    have hinv : φ[x // i][i // x] = φ[i // i] := svar_svar_nom_subst x_geq
    rw [nom_subst_self] at hinv
    rw [hinv] at l3
    exact l3

/-- Bulk nominal renaming preserves theoremhood whenever `nocc_bulk_property l₁ l₂ φ` holds. -/
def proof_sketch {l₁ l₂ : List (NOM TotalSet)} {φ : Form TotalSet}
    (h : nocc_bulk_property l₁ l₂ φ) : (⊢φ) ⇔ (⊢(φ.bulk_subst l₁ l₂)) := by
  induction l₁ generalizing φ l₂ with
  | nil =>
      rw [Form.bulk_subst_nil_left]
      exact TypeIff.refl
  | cons h_new t_new ih =>
      cases l₂ with
      | nil =>
          rw [Form.bulk_subst_nil_right]
          exact TypeIff.refl
      | cons h_old t_old =>
          rw [Form.bulk_subst_cons]
          have hnocc : nom_occurs h_new φ = false := by
            refine nocc_bulk (l_new := []) (l_old := []) rfl
              ⟨?_, by simp only [_root_.List.not_mem_nil, not_false_eq_true]⟩
            rw [nocc_bulk_property_iff] at h
            let n : Fin (h_new :: t_new).length := ⟨0, Nat.succ_pos _⟩
            have hn : h_new = (h_new :: t_new)[n] := rfl
            have hn' := (h hn).1
            simp only [n, _root_.List.take_zero, _root_.List.not_mem_nil, or_false] at hn'
            exact Or.inl hn'
          exact (rename_constants h_new h_old hnocc).trans (ih (nocc_bulk_property_induction h))

/-- Theoremhood is invariant under the odd-nominal embedding `Form.odd_noms`. -/
def pf_odd_noms {φ : Form TotalSet} : (⊢φ) ⇔ (⊢φ.odd_noms) := by
  rw [Form.odd_noms_def]
  exact proof_sketch (has_nocc_bulk_property φ)

/-- Syntactic consequence is invariant under the odd-nominal embedding `Set.odd_noms`/`odd_noms`. -/
def pf_odd_noms_set {Γ : Set (Form TotalSet)} {φ : Form TotalSet} :
    (Γ⊢φ) ⇔ ((Set.odd_noms Γ)⊢φ.odd_noms) := by
  rw [syntacticConsequence_def, syntacticConsequence_def]
  apply TypeIff.intro
  · intro ⟨L, h⟩
    refine ⟨List.to_odd L, ?_⟩
    have h' := pf_odd_noms.mp h
    rw [odd_impl, odd_conj Γ L] at h'
    exact h'
  · intro ⟨L', h'⟩
    refine ⟨List.odd_to L', ?_⟩
    rw [← odd_conj_rev Γ L', ← odd_impl] at h'
    exact pf_odd_noms.mpr h'

/-- Consistency of a formula set `Γ` is equivalent to consistency of `Set.odd_noms Γ`. -/
theorem odd_noms_set_cons (Γ : Set (Form TotalSet)) :
    consistent Γ ↔ consistent (Set.odd_noms Γ) := by
  rw [consistent_iff, consistent_iff]
  constructor
  · intro h1 h2
    rw [← odd_bttm] at h2
    exact h1 (pf_odd_noms_set.mpr h2)
  · intro h1 h2
    have h2' := pf_odd_noms_set.mp h2
    rw [odd_bttm] at h2'
    exact h1 h2'

end Nominals

end

end Proof

end Papers.arxiv_2606_19761
