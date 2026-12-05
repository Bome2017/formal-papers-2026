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
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.NomSubstitutions
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.ProofRules
public import Papers.arxiv_2606_19761.NominalProofRules
public import Papers.arxiv_2606_19761.LanguageExtension

/-!
# Alien-Nominal Elimination, Proof Pullback, and Syntactic Conservativity for $L(\forall)$

Formalizes syntactic conservativity of the total-nominal language extension `Form TotalSet`
over any nonempty base nominal vocabulary `N : Set ℕ`: alien-nominal elimination on Hilbert
derivations (`Proof.eliminate_one_alien`, `Proof.eliminate_aliens`), structural pullback of
in-range derivations via `Form.inv_t` (`in_range_proof_back`), equivalence of theoremhood
(`pf_extended`), and backward syntactic conservativity (`syntactic_conservativity`). Verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_19761.form_noms_in_base_total`, `nom_subst_nom_nocc`,
  `nom_occurs_false_of_form_noms_in_base`, `base_nom_total`: base-vocabulary preservation,
  non-occurrence substitution identity, and choice of a base nominal.
- `Papers.arxiv_2606_19761.Proof.all_noms_in_base`, `Proof.all_noms_in_base_root`,
  `Proof.mem_formulasIn_of_list_noms`, `Proof.form_noms_in_base_of_all_noms`,
  `Proof.eliminate_one_alien`, `Proof.eliminate_aliens`,
  `Proof.all_noms_in_base_eliminate_aliens`, `Proof.form_noms_in_base_of_eliminate_aliens`:
  global elimination of alien nominals from Hilbert derivations.
- `Papers.arxiv_2606_19761.inv_t_impl`, `inv_t_box`, `inv_t_bind`,
  `subst_nom_notfree`, `nom_occurs_subst_nom_of_free`, `total_ax_name`, `total_ax_brcn`,
  `total_ax_nom`, `in_range_proof_back`: inverse-image lemmas and structural pullback of in-range
  derivations.
- `Papers.arxiv_2606_19761.pf_extended`, `total_conj`, `base_conjunction`,
  `syntactic_conservativity`: theoremhood equivalence and backward syntactic conservativity.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step A: conservativity blueprint;
  §2 Background; §4 Structural freshness; Appendix A).
- `lean-listings/Hybrid-LanguageExtension.lean`: lines 455–976.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section AlienElimination

/-- Every base-language formula has only base nominal letters after totalization. -/
lemma form_noms_in_base_total {NBase : Set ℕ} (φ : Form NBase) :
    form_noms_in_base (N := NBase) φ.total := by
  induction φ with
  | bttm | prop _ | svar _ =>
      rw [form_noms_in_base_iff]
      intro j hj
      simp only [Form.total_bttm, Form.total_prop, Form.total_svar, Form.list_noms_bttm,
        Form.list_noms_prop, Form.list_noms_svar, _root_.List.not_mem_nil] at hj
  | nom i =>
      rw [form_noms_in_base_iff]
      intro j hj
      simp only [Form.total_nom, Form.list_noms_nom, _root_.List.mem_singleton] at hj
      subst hj
      rw [nom_in_base_iff]
      exact i.letter.2
  | impl _ _ iha ihb => exact form_noms_in_base_impl (N := NBase) iha ihb
  | box _ ih => exact form_noms_in_base_box (N := NBase) ih
  | bind _ _ ih => exact form_noms_in_base_bind (N := NBase) ih

/-- Replacing a non-occurring nominal `old` with `new` leaves `ψ` unchanged. -/
lemma nom_subst_nom_nocc {ψ : Form TotalSet} {new old : NOM TotalSet}
    (h : nom_occurs old ψ = false) : nom_subst_nom ψ new old = ψ := by
  induction ψ with
  | bttm => rfl
  | prop _ => rfl
  | svar _ => rfl
  | nom a =>
      simp only [nom_occurs_nom, beq_eq_false_iff_ne, ne_eq] at h
      simp only [nom_subst_nom_nom, Ne.symm h, ite_false]
  | impl _ _ iha ihb =>
      simp only [nom_occurs_impl, Bool.or_eq_false_iff] at h
      simp only [nom_subst_nom_impl, iha h.1, ihb h.2]
  | box _ ih =>
      simp only [nom_occurs_box] at h
      simp only [nom_subst_nom_box, ih h]
  | bind _ _ ih =>
      simp only [nom_occurs_bind] at h
      simp only [nom_subst_nom_bind, ih h]

/-- An alien nominal `j ∉ NBase` cannot occur in a formula whose nominals all lie in `NBase`. -/
lemma nom_occurs_false_of_form_noms_in_base {NBase : Set ℕ} {ψ : Form TotalSet}
    (hψ : form_noms_in_base (N := NBase) ψ) {j : NOM TotalSet}
    (hjb : ¬nom_in_base (N := NBase) j) : nom_occurs j ψ = false := by
  rw [Bool.eq_false_iff]
  intro hocc
  exact hjb ((form_noms_in_base_iff.mp hψ) j ((occurs_list_noms (φ := ψ)).mp hocc))

/-- Choose a representative nominal in `NOM TotalSet` whose index belongs to nonempty `NBase`. -/
noncomputable def base_nom_total {NBase : Set ℕ} (hN : NBase.Nonempty) : NOM TotalSet :=
  ⟨Classical.choose hN, trivial⟩

/-- Definitional expansion of `base_nom_total`. -/
lemma base_nom_total_def {NBase : Set ℕ} (hN : NBase.Nonempty) :
    base_nom_total hN = ⟨Classical.choose hN, trivial⟩ := rfl

/-- Underlying `TotalSet` letter index of `base_nom_total hN`. -/
@[simp] theorem base_nom_total_letter {NBase : Set ℕ} (hN : NBase.Nonempty) :
    (base_nom_total hN).letter = ⟨Classical.choose hN, trivial⟩ := rfl

/-- The chosen representative `base_nom_total hN` belongs to `NBase`. -/
lemma base_nom_total_in_base {NBase : Set ℕ} (hN : NBase.Nonempty) :
    nom_in_base (N := NBase) (base_nom_total hN) := by
  rw [nom_in_base_iff, base_nom_total_letter]
  exact Classical.choose_spec hN

namespace Proof

/-- Predicate asserting that every nominal occurring anywhere in derivation `pf` lies in
`NBase`. -/
def all_noms_in_base (NBase : Set ℕ) {ψ : Form TotalSet} (pf : @Proof TotalSet ψ) : Prop :=
  ∀ j ∈ pf.proof_noms, nom_in_base (N := NBase) j

/-- Definitional expansion of `Proof.all_noms_in_base`. -/
lemma all_noms_in_base_def (NBase : Set ℕ) {ψ : Form TotalSet} (pf : @Proof TotalSet ψ) :
    all_noms_in_base NBase pf = ∀ j ∈ pf.proof_noms, nom_in_base (N := NBase) j := rfl

/-- Equivalence characterization of `Proof.all_noms_in_base`. -/
lemma all_noms_in_base_iff (NBase : Set ℕ) {ψ : Form TotalSet} (pf : @Proof TotalSet ψ) :
    all_noms_in_base NBase pf ↔ ∀ j ∈ pf.proof_noms, nom_in_base (N := NBase) j := Iff.rfl

/-- If every nominal in derivation `pf` lies in `NBase`, then the root conclusion has only
base nominals. -/
lemma all_noms_in_base_root (NBase : Set ℕ) {ψ : Form TotalSet} (pf : @Proof TotalSet ψ)
    (h : all_noms_in_base NBase pf) : form_noms_in_base (N := NBase) ψ := by
  rw [form_noms_in_base_iff]
  intro j hj
  refine (all_noms_in_base_iff NBase pf).mp h j ?_
  rw [Proof.proof_noms_def, _root_.List.mem_dedup, _root_.List.mem_flatMap]
  exact ⟨ψ, Proof.mem_formulasIn_self pf, hj⟩

/-- Any nominal occurring in a formula node of `pf.formulasIn` belongs to `pf.proof_noms`. -/
lemma mem_formulasIn_of_list_noms {ψ : Form TotalSet} (pf : @Proof TotalSet ψ)
    (χ : Form TotalSet) (hχ : χ ∈ pf.formulasIn) {j : NOM TotalSet}
    (hj : j ∈ χ.list_noms) : j ∈ pf.proof_noms := by
  rw [Proof.proof_noms_def, _root_.List.mem_dedup, _root_.List.mem_flatMap]
  exact ⟨χ, hχ, hj⟩

/-- If every nominal in `pf` lies in `NBase`, then every formula conclusion inside `pf` has
only base nominals. -/
lemma form_noms_in_base_of_all_noms (NBase : Set ℕ) {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (h : all_noms_in_base NBase pf) :
    ∀ χ ∈ pf.formulasIn, form_noms_in_base (N := NBase) χ := by
  intro χ hχ
  rw [form_noms_in_base_iff]
  intro j hj
  exact (all_noms_in_base_iff NBase pf).mp h j (mem_formulasIn_of_list_noms pf χ hχ hj)

/-- Globally rename one alien nominal `j ∉ NBase` to a fixed base nominal `base ∈ NBase`
throughout a derivation whose root formula has only base nominals. -/
noncomputable def eliminate_one_alien {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (j base : NOM TotalSet) (hjb : ¬nom_in_base (N := NBase) j)
    (_hb : nom_in_base (N := NBase) base) : @Proof TotalSet ψ :=
  nom_subst_nom_nocc (new := base) (old := j)
    (nom_occurs_false_of_form_noms_in_base hψ hjb) ▸
    rename_constants_fwd base j pf

/-- Definitional expansion of `Proof.eliminate_one_alien`. -/
lemma eliminate_one_alien_def {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (j base : NOM TotalSet) (hjb : ¬nom_in_base (N := NBase) j)
    (hb : nom_in_base (N := NBase) base) :
    eliminate_one_alien pf hψ j base hjb hb =
      (nom_subst_nom_nocc (new := base) (old := j)
        (nom_occurs_false_of_form_noms_in_base hψ hjb) ▸
        rename_constants_fwd base j pf) := rfl

/-- Iteratively rename every alien nominal in the supplied list to `base` throughout `pf`,
leaving the root formula `ψ` unchanged. -/
noncomputable def eliminate_aliens {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (base : NOM TotalSet) (hb : nom_in_base (N := NBase) base) :
    List (NOM TotalSet) → @Proof TotalSet ψ
  | [] => pf
  | j :: rest => by
      classical
      exact if hjb : nom_in_base (N := NBase) j then
        eliminate_aliens pf hψ base hb rest
      else
        eliminate_aliens (eliminate_one_alien pf hψ j base hjb hb) hψ base hb rest

/-- Empty-list clause for `Proof.eliminate_aliens`. -/
@[simp] theorem eliminate_aliens_nil {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (base : NOM TotalSet) (hb : nom_in_base (N := NBase) base) :
    eliminate_aliens pf hψ base hb [] = pf := rfl

/-- Cons clause for `Proof.eliminate_aliens` when the head nominal belongs to `NBase`. -/
lemma eliminate_aliens_cons_base {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (base : NOM TotalSet) (hb : nom_in_base (N := NBase) base)
    (j : NOM TotalSet) (rest : List (NOM TotalSet))
    (hjb : nom_in_base (N := NBase) j) :
    eliminate_aliens pf hψ base hb (j :: rest) =
      eliminate_aliens pf hψ base hb rest := by
  rw [eliminate_aliens]
  split_ifs
  rfl

/-- Cons clause for `Proof.eliminate_aliens` when the head nominal is alien to `NBase`. -/
lemma eliminate_aliens_cons_alien {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (base : NOM TotalSet) (hb : nom_in_base (N := NBase) base)
    (j : NOM TotalSet) (rest : List (NOM TotalSet))
    (hjb : ¬nom_in_base (N := NBase) j) :
    eliminate_aliens pf hψ base hb (j :: rest) =
      eliminate_aliens (eliminate_one_alien pf hψ j base hjb hb) hψ base hb rest := by
  rw [eliminate_aliens]
  split_ifs
  rfl

/-- Every nominal remaining after `Proof.eliminate_one_alien` either occurred in `pf` or equals
`base`. -/
lemma mem_proof_noms_eliminate_one_alien {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (j base : NOM TotalSet) (hAlien : ¬nom_in_base (N := NBase) j)
    (hb : nom_in_base (N := NBase) base) {k : NOM TotalSet}
    (hk : k ∈ (eliminate_one_alien pf hψ j base hAlien hb).proof_noms) :
    k ∈ pf.proof_noms ∨ k = base := by
  rw [eliminate_one_alien_def, Proof.proof_noms_cast] at hk
  exact mem_proof_noms_rename_constants_fwd base j pf hk

/-- The eliminated alien nominal `j` no longer appears in `proof_noms`. -/
lemma not_mem_proof_noms_eliminate_one_alien {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (j base : NOM TotalSet) (hAlien : ¬nom_in_base (N := NBase) j)
    (hb : nom_in_base (N := NBase) base) :
    j ∉ (eliminate_one_alien pf hψ j base hAlien hb).proof_noms := by
  intro h
  rw [eliminate_one_alien_def, Proof.proof_noms_cast] at h
  have hne : base ≠ j := fun heq ↦ hAlien (heq ▸ hb)
  exact not_mem_proof_noms_rename_constants_fwd base j pf hne h

/-- Inductive invariant for `Proof.eliminate_aliens`: once all remaining alien nominals are
covered by `L`, eliminating `L` leaves only nominals in `NBase`. -/
lemma all_noms_in_base_eliminate_go {NBase : Set ℕ} {ψ : Form TotalSet}
    (hψ : form_noms_in_base (N := NBase) ψ) (base : NOM TotalSet)
    (hb : nom_in_base (N := NBase) base) :
    ∀ (L : List (NOM TotalSet)) (pf' : @Proof TotalSet ψ),
      (∀ k, k ∈ pf'.proof_noms → k ∈ L ∨ nom_in_base (N := NBase) k) →
      all_noms_in_base NBase (eliminate_aliens pf' hψ base hb L) := by
  classical
  intro L pf' hsub
  induction L generalizing pf' with
  | nil =>
      rw [all_noms_in_base_iff, eliminate_aliens_nil]
      intro k hk
      exact (hsub k hk).resolve_left (by simp)
  | cons j rest ih =>
      by_cases hjb : nom_in_base (N := NBase) j
      · rw [eliminate_aliens_cons_base _ _ _ _ _ _ hjb]
        refine ih pf' fun k hk ↦ ?_
        rcases hsub k hk with hL | hbk
        · rw [_root_.List.mem_cons] at hL
          rcases hL with rfl | hkrest
          · exact Or.inr hjb
          · exact Or.inl hkrest
        · exact Or.inr hbk
      · rw [eliminate_aliens_cons_alien _ _ _ _ _ _ hjb]
        refine ih (eliminate_one_alien pf' hψ j base hjb hb) fun k hk ↦ ?_
        by_cases hkbase : nom_in_base (N := NBase) k
        · exact Or.inr hkbase
        · refine Or.inl ?_
          have hmem := mem_proof_noms_eliminate_one_alien pf' hψ j base hjb hb hk
          have hkpf : k ∈ pf'.proof_noms := by
            rcases hmem with hkpf | hkb
            · exact hkpf
            · exact absurd (hkb ▸ hb) hkbase
          rcases hsub k hkpf with hL | hbk
          · rw [_root_.List.mem_cons] at hL
            rcases hL with hkj | hkrest
            · rw [hkj] at hk
              exact absurd hk (not_mem_proof_noms_eliminate_one_alien pf' hψ j base hjb hb)
            · exact hkrest
          · exact absurd hbk hkbase

/-- After eliminating every nominal in `pf.proof_noms`, all remaining nominals lie in
`NBase`. -/
lemma all_noms_in_base_eliminate_aliens {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (base : NOM TotalSet) (hb : nom_in_base (N := NBase) base) :
    all_noms_in_base NBase (eliminate_aliens pf hψ base hb pf.proof_noms) :=
  all_noms_in_base_eliminate_go hψ base hb pf.proof_noms pf fun _ hk ↦ Or.inl hk

/-- Every formula node inside `eliminate_aliens pf hψ base hb pf.proof_noms` has all its
nominals in `NBase`. -/
lemma form_noms_in_base_of_eliminate_aliens (NBase : Set ℕ) {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ) (hψ : form_noms_in_base (N := NBase) ψ)
    (base : NOM TotalSet) (hb : nom_in_base (N := NBase) base) :
    ∀ χ ∈ (eliminate_aliens pf hψ base hb pf.proof_noms).formulasIn,
      form_noms_in_base (N := NBase) χ :=
  form_noms_in_base_of_all_noms NBase _ (all_noms_in_base_eliminate_aliens pf hψ base hb)

end Proof

end AlienElimination

section InRangePullback

/-- `Form.inv_t` commutes with implication on formulas whose nominals lie in `NBase`. -/
lemma inv_t_impl {NBase : Set ℕ} {a b : Form TotalSet}
    (ha : form_noms_in_base (N := NBase) a) (hb : form_noms_in_base (N := NBase) b) :
    ((@Form.inv_t NBase) (a ⟶ b)) = ((@Form.inv_t NBase) a) ⟶ ((@Form.inv_t NBase) b) := by
  apply total_inj'
  simp only [Form.total_impl, inv_t_eq_of_range' (form_noms_in_base_impl (N := NBase) ha hb),
    inv_t_eq_of_range' ha, inv_t_eq_of_range' hb]

/-- `Form.inv_t` commutes with necessity `□` on formulas whose nominals lie in `NBase`. -/
lemma inv_t_box {NBase : Set ℕ} {a : Form TotalSet} (ha : form_noms_in_base (N := NBase) a) :
    ((@Form.inv_t NBase) (□a)) = □((@Form.inv_t NBase) a) := by
  apply total_inj'
  simp only [Form.total_box, inv_t_eq_of_range' (form_noms_in_base_box (N := NBase) ha),
    inv_t_eq_of_range' ha]

/-- `Form.inv_t` commutes with universal binding `all v, _` on formulas whose nominals lie in
`NBase`. -/
lemma inv_t_bind {NBase : Set ℕ} {v : SVAR} {a : Form TotalSet}
    (ha : form_noms_in_base (N := NBase) a) :
    ((@Form.inv_t NBase) (all v, a)) = all v, ((@Form.inv_t NBase) a) := by
  apply total_inj'
  simp only [Form.total_bind, inv_t_eq_of_range' (form_noms_in_base_bind (N := NBase) ha),
    inv_t_eq_of_range' ha]

/-- Left subformula of an implication in the base vocabulary also lies in the base
vocabulary. -/
lemma form_noms_in_base_impl_left {NBase : Set ℕ} {a b : Form TotalSet}
    (h : form_noms_in_base (N := NBase) (a ⟶ b)) :
    form_noms_in_base (N := NBase) a := by
  rw [form_noms_in_base_iff] at h ⊢
  intro j hj
  refine h j ?_
  rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge]
  exact Or.inl hj

/-- Right subformula of an implication in the base vocabulary also lies in the base
vocabulary. -/
lemma form_noms_in_base_impl_right {NBase : Set ℕ} {a b : Form TotalSet}
    (h : form_noms_in_base (N := NBase) (a ⟶ b)) :
    form_noms_in_base (N := NBase) b := by
  rw [form_noms_in_base_iff] at h ⊢
  intro j hj
  refine h j ?_
  rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge]
  exact Or.inr hj

/-- Body of a box formula in the base vocabulary also lies in the base vocabulary. -/
lemma form_noms_in_base_box_inv {NBase : Set ℕ} {a : Form TotalSet}
    (h : form_noms_in_base (N := NBase) (□a)) :
    form_noms_in_base (N := NBase) a := by
  rw [form_noms_in_base_iff] at h ⊢
  intro j hj
  refine h j ?_
  rw [Form.list_noms_box]
  exact hj

/-- Body of a universally bound formula in the base vocabulary also lies in the base
vocabulary. -/
lemma form_noms_in_base_bind_inv {NBase : Set ℕ} {v : SVAR} {a : Form TotalSet}
    (h : form_noms_in_base (N := NBase) (all v, a)) :
    form_noms_in_base (N := NBase) a := by
  rw [form_noms_in_base_iff] at h ⊢
  intro j hj
  refine h j ?_
  rw [Form.list_noms_bind]
  exact hj

/-- Substituting a nominal `s` for a non-free variable `v` leaves `a` unchanged. -/
lemma subst_nom_notfree {N : Set ℕ} {a : Form N} {s : NOM N} {v : SVAR}
    (h : is_free v a = false) : a[s // v] = a := by
  induction a with
  | bttm => rfl
  | prop _ => rfl
  | svar z =>
      simp only [is_free_svar, beq_eq_false_iff_ne, ne_eq] at h
      simp only [subst_nom_svar, h, ite_false]
  | nom _ => rfl
  | impl _ _ ihp ihq =>
      simp only [is_free_impl, Bool.or_eq_false_iff] at h
      simp only [subst_nom_impl, ihp h.1, ihq h.2]
  | box _ ih =>
      simp only [is_free_box] at h
      simp only [subst_nom_box, ih h]
  | bind w _ ih =>
      simp only [subst_nom_bind]
      by_cases hvw : v = w
      · simp only [hvw, ite_true]
      · simp only [hvw, ite_false]
        have hwv : (w != v) = true := bne_iff_ne.mpr (Ne.symm hvw)
        simp only [is_free_bind, hwv, Bool.true_and] at h
        rw [ih h]

/-- If state variable `v` occurs free in `a`, then `s` occurs in `a[s // v]`. -/
lemma nom_occurs_subst_nom_of_free {N : Set ℕ} {a : Form N} {s : NOM N} {v : SVAR}
    (h : is_free v a = true) : nom_occurs s (a[s // v]) = true := by
  induction a with
  | bttm => simp only [is_free_bttm, Bool.false_eq_true] at h
  | prop _ => simp only [is_free_prop, Bool.false_eq_true] at h
  | svar z =>
      simp only [is_free_svar, beq_iff_eq] at h
      subst h
      simp only [subst_nom_svar, ite_true, nom_occurs_nom, beq_self_eq_true]
  | nom _ => simp only [is_free_nom, Bool.false_eq_true] at h
  | impl _ _ ihp ihq =>
      simp only [is_free_impl, Bool.or_eq_true] at h
      simp only [subst_nom_impl, nom_occurs_impl, Bool.or_eq_true]
      rcases h with hp | hq
      · exact Or.inl (ihp hp)
      · exact Or.inr (ihq hq)
  | box _ ih =>
      simp only [is_free_box] at h
      simp only [subst_nom_box, nom_occurs_box]
      exact ih h
  | bind w _ ih =>
      simp only [is_free_bind, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have hvw : v ≠ w := fun e ↦ h.1 e.symm
      simp only [subst_nom_bind, hvw, ite_false, nom_occurs_bind]
      exact ih h.2

/-- If `φ.total` is an implication `a ⟶ b`, then `a` and `b` lie in the range of
`Form.total`. -/
lemma total_eq_impl {N : Set ℕ} {φ : Form N} {a b : Form TotalSet} (h : φ.total = a ⟶ b) :
    ∃ a' b' : Form N, a'.total = a ∧ b'.total = b := by
  cases φ with
  | impl l r => simp only [Form.total_impl, Form.impl.injEq] at h; exact ⟨l, r, h.1, h.2⟩
  | bttm | prop _ | svar _ | nom _ | box _ | bind _ _ =>
      simp only [Form.total_bttm, Form.total_prop, Form.total_svar, Form.total_nom,
        Form.total_box, Form.total_bind] at h; exact nomatch h

/-- If `φ.total` is a necessity formula `□a`, then `a` lies in the range of `Form.total`. -/
lemma total_eq_box {N : Set ℕ} {φ : Form N} {a : Form TotalSet} (h : φ.total = □a) :
    ∃ a' : Form N, a'.total = a := by
  cases φ with
  | box r => simp only [Form.total_box, Form.box.injEq] at h; exact ⟨r, h⟩
  | bttm | prop _ | svar _ | nom _ | impl _ _ | bind _ _ =>
      simp only [Form.total_bttm, Form.total_prop, Form.total_svar, Form.total_nom,
        Form.total_impl, Form.total_bind] at h; exact nomatch h

/-- If `φ.total` is a universal binder `all v, a`, then `a` lies in the range of
`Form.total`. -/
lemma total_eq_bind {N : Set ℕ} {φ : Form N} {v : SVAR} {a : Form TotalSet}
    (h : φ.total = all v, a) : ∃ a' : Form N, a'.total = a := by
  cases φ with
  | bind _ r => simp only [Form.total_bind, Form.bind.injEq] at h; exact ⟨r, h.2⟩
  | bttm | prop _ | svar _ | nom _ | impl _ _ | box _ =>
      simp only [Form.total_bttm, Form.total_prop, Form.total_svar, Form.total_nom,
        Form.total_impl, Form.total_box] at h; exact nomatch h

/-- On the range of `Form.total`, `Form.inv_t` is a right inverse. -/
lemma total_in_range {N : Set ℕ} {ψ : Form TotalSet} (h : ∃ α : Form N, α.total = ψ) :
    ((@Form.inv_t N) ψ).total = ψ := by
  obtain ⟨α, rfl⟩ := h
  rw [total_inv_t]

/-- Reconstruct an instance of the `Name` axiom under `Form.total`. -/
theorem total_ax_name {N : Set ℕ} {φ : Form N} {v : SVAR} (h : φ.total = ex v, v) :
    φ = ex v, v := by
  apply total_inj'
  rw [h]
  simp only [Form.bind_dual_def, Form.neg_def, Form.total_impl, Form.total_bttm, Form.total_bind,
    Form.total_svar]

/-- Reconstruct an instance of the Barcan axiom under `Form.total`. -/
theorem total_ax_brcn {N : Set ℕ} {φ : Form N} {v : SVAR} {ψ : Form TotalSet}
    (h : φ.total = (all v, □ψ) ⟶ (□all v, ψ)) :
    φ = (all v, □ψ⁻) ⟶ (□all v, ψ⁻) := by
  obtain ⟨l, _, hl, _⟩ := total_eq_impl h
  obtain ⟨lb, hlb⟩ := total_eq_bind hl
  obtain ⟨lbb, hlbb⟩ := total_eq_box hlb
  apply total_inj'
  rw [h]
  simp only [Form.total_impl, Form.total_bind, Form.total_box, total_in_range ⟨lbb, hlbb⟩]

/-- Peel `Form.total` through an `iterate_nec` prefix. -/
lemma total_eq_iterate_nec {N : Set ℕ} :
    ∀ {n : ℕ} {φ : Form N} {a : Form TotalSet},
      φ.total = iterate_nec n a → ∃ a' : Form N, a'.total = a := by
  intro n
  induction n with
  | zero => intro φ a h; exact ⟨φ, h⟩
  | succ _ ih =>
      intro φ a h
      rw [iterate_nec_step] at h
      obtain ⟨b, hb⟩ := total_eq_box h
      exact ih hb

/-- Reconstruct an instance of the `Nom` axiom under `Form.total`. -/
theorem total_ax_nom {N : Set ℕ} {φ : Form N} {v : SVAR} {ψ : Form TotalSet} {m n : ℕ}
    (h : φ.total = (all v, iterate_pos m (v ⋀ ψ) ⟶ iterate_nec n (v ⟶ ψ))) :
    φ = (all v, iterate_pos m (v ⋀ ψ⁻) ⟶ iterate_nec n (v ⟶ ψ⁻)) := by
  obtain ⟨c, hcb⟩ := total_eq_bind h
  obtain ⟨_, c2, _, hc2⟩ := total_eq_impl hcb
  obtain ⟨d, hd⟩ := total_eq_iterate_nec hc2
  obtain ⟨_, e2, _, he2⟩ := total_eq_impl hd
  apply total_inj'
  rw [h]
  simp only [Form.total_bind, Form.total_impl, total_iterate_pos, total_iterate_nec,
    Form.conj_def, Form.neg_def, Form.total_bttm, Form.total_svar, total_in_range ⟨e2, he2⟩]

/-- Pull an in-range `TotalSet` derivation back to the base language via `Form.inv_t`. -/
noncomputable def in_range_proof_back {NBase : Set ℕ} {ψ : Form TotalSet}
    (pf : @Proof TotalSet ψ)
    (hall : ∀ χ ∈ pf.formulasIn, form_noms_in_base (N := NBase) χ) :
    @Proof NBase ((@Form.inv_t NBase) ψ) := by
  revert hall
  induction pf with
  | @tautology a ht =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) a :=
        hall a (Proof.mem_formulasIn_self (Proof.tautology ht))
      apply Proof.tautology
      rw [total_tautology, inv_t_eq_of_range' hbase]
      exact ht
  | @general χ v pf' ih =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) χ :=
        form_noms_in_base_bind_inv
          (hall (all v, χ) (Proof.mem_formulasIn_self (Proof.general v pf')))
      have ihp := ih fun c hc ↦ hall c (by
        rw [Proof.formulasIn_general, _root_.List.mem_cons]
        exact Or.inr hc)
      rw [inv_t_bind hbase]
      exact Proof.general v ihp
  | @necess χ pf' ih =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) χ :=
        form_noms_in_base_box_inv (hall (□χ) (Proof.mem_formulasIn_self (Proof.necess pf')))
      have ihp := ih fun c hc ↦ hall c (by
        rw [Proof.formulasIn_necess, _root_.List.mem_cons]
        exact Or.inr hc)
      rw [inv_t_box hbase]
      exact Proof.necess ihp
  | @mp a b pf1 pf2 ih1 ih2 =>
      intro hall
      have hab : form_noms_in_base (N := NBase) (a ⟶ b) :=
        hall (a ⟶ b) (by
          rw [Proof.formulasIn_mp, _root_.List.mem_append, _root_.List.mem_cons]
          exact Or.inl (Or.inr (Proof.mem_formulasIn_self pf1)))
      have ha : form_noms_in_base (N := NBase) a := form_noms_in_base_impl_left hab
      have hb : form_noms_in_base (N := NBase) b := form_noms_in_base_impl_right hab
      have ihp1 := ih1 fun c hc ↦ hall c (by
        rw [Proof.formulasIn_mp, _root_.List.mem_append, _root_.List.mem_cons]
        exact Or.inl (Or.inr hc))
      have ihp2 := ih2 fun c hc ↦ hall c (by
        rw [Proof.formulasIn_mp, _root_.List.mem_append, _root_.List.mem_cons]
        exact Or.inr hc)
      rw [inv_t_impl ha hb] at ihp1
      exact Proof.mp ihp1 ihp2
  | @ax_k a b =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) (□(a ⟶ b) ⟶ (□a ⟶ □b)) :=
        hall _ (Proof.mem_formulasIn_self Proof.ax_k)
      rw [total_ax_k (inv_t_eq_of_range' hbase)]
      exact Proof.ax_k
  | @ax_q1 a b v p =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) ((all v, a ⟶ b) ⟶ (a ⟶ all v, b)) :=
        hall _ (Proof.mem_formulasIn_self (Proof.ax_q1 a b p))
      have hab : form_noms_in_base (N := NBase) (a ⟶ b) :=
        form_noms_in_base_bind_inv (form_noms_in_base_impl_left hbase)
      have ha : form_noms_in_base (N := NBase) a := form_noms_in_base_impl_left hab
      rw [total_ax_q1 (inv_t_eq_of_range' hbase)]
      apply Proof.ax_q1
      rw [← total_is_free, inv_t_eq_of_range' ha]
      exact p
  | @ax_q2_svar a v s p =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) ((all v, a) ⟶ a[s // v]) :=
        hall _ (Proof.mem_formulasIn_self (Proof.ax_q2_svar a v s p))
      have ha : form_noms_in_base (N := NBase) a :=
        form_noms_in_base_bind_inv (form_noms_in_base_impl_left hbase)
      rw [total_ax_q2_svar (inv_t_eq_of_range' hbase)]
      apply Proof.ax_q2_svar
      rw [← total_is_substable, inv_t_eq_of_range' ha]
      exact p
  | @ax_q2_nom a v s =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) ((all v, a) ⟶ a[s // v]) :=
        hall _ (Proof.mem_formulasIn_self (Proof.ax_q2_nom a v s))
      have ha : form_noms_in_base (N := NBase) a :=
        form_noms_in_base_bind_inv (form_noms_in_base_impl_left hbase)
      have heq :
          ((@Form.inv_t NBase) ((all v, a) ⟶ a[s // v])).total = (all v, a) ⟶ a[s // v] :=
        inv_t_eq_of_range' hbase
      by_cases hfree : is_free v a = true
      · have hsocc : nom_occurs s (a[s // v]) = true := nom_occurs_subst_nom_of_free hfree
        have hslist : s ∈ (a[s // v]).list_noms := (occurs_list_noms (φ := a[s // v])).mp hsocc
        have hs : nom_in_base (N := NBase) s :=
          (form_noms_in_base_iff.mp (form_noms_in_base_impl_right hbase)) s hslist
        rw [total_ax_q2_nom ha hs heq]
        exact Proof.ax_q2_nom ((@Form.inv_t NBase) a) v (NOM.fromTotal s hs)
      · have hnf : is_free v a = false := Bool.eq_false_iff.mpr hfree
        have hav : a[s // v] = a := subst_nom_notfree hnf
        rw [hav] at heq ⊢
        rw [total_ax_q2_nom_end ha heq]
        have hnf' : is_free v ((@Form.inv_t NBase) a) = false := by
          rw [← total_is_free, inv_t_eq_of_range' ha]
          exact hnf
        exact Proof.iff_mp (Proof.all_iff_notfree hnf')
  | @ax_name v =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) (ex v, v) :=
        hall _ (Proof.mem_formulasIn_self (Proof.ax_name v))
      rw [total_ax_name (inv_t_eq_of_range' hbase)]
      exact Proof.ax_name v
  | @ax_nom a v m n =>
      intro hall
      have hbase : form_noms_in_base (N := NBase)
          (all v, iterate_pos m (v ⋀ a) ⟶ iterate_nec n (v ⟶ a)) :=
        hall _ (Proof.mem_formulasIn_self (Proof.ax_nom m n))
      rw [total_ax_nom (inv_t_eq_of_range' hbase)]
      exact Proof.ax_nom m n
  | @ax_brcn a v =>
      intro hall
      have hbase : form_noms_in_base (N := NBase) ((all v, □a) ⟶ (□all v, a)) :=
        hall _ (Proof.mem_formulasIn_self Proof.ax_brcn)
      rw [total_ax_brcn (inv_t_eq_of_range' hbase)]
      exact Proof.ax_brcn

end InRangePullback

section SyntacticConservativity

/-- Totalization distributes over conjunction. -/
lemma total_conj {N : Set ℕ} {a b : Form N} : (a ⋀ b).total = a.total ⋀ b.total := by
  simp only [Form.conj_def, Form.neg_def, Form.total_impl, Form.total_bttm]

/-- Equivalence of theoremhood between `φ : Form N` and `φ.total : Form TotalSet` for nonempty
base nominal set `N`. -/
noncomputable def pf_extended {N : Set ℕ} {φ : Form N} (hN : N.Nonempty) :
    (⊢φ) ⇔ (⊢φ.total) := by
  apply TypeIff.intro
  · intro pf
    induction pf with
    | tautology =>
        apply Proof.tautology
        rw [← total_tautology]
        assumption
    | ax_k =>
        rw [Form.total_impl, Form.total_impl, Form.total_box, Form.total_box, Form.total_box]
        exact Proof.ax_k
    | ax_q1 _ _ p =>
        rw [Form.total_impl, Form.total_impl, Form.total_bind, Form.total_bind, Form.total_impl]
        apply Proof.ax_q1
        rw [total_is_free]
        exact p
    | ax_q2_svar _ _ _ p =>
        rw [Form.total_impl, Form.total_bind, total_subst_svar']
        apply Proof.ax_q2_svar
        rw [total_is_substable]
        exact p
    | ax_q2_nom =>
        rw [Form.total_impl, Form.total_bind, total_subst_nom]
        exact Proof.ax_q2_nom _ _ _
    | ax_name v =>
        rw [Form.bind_dual_def, Form.neg_def, Form.neg_def, Form.total_impl, Form.total_bttm,
          Form.total_bind, Form.total_impl, Form.total_bttm, Form.total_svar, ← Form.neg_def,
          ← Form.neg_def, ← Form.bind_dual_def]
        exact Proof.ax_name v
    | ax_nom m n =>
        rw [Form.total_bind, Form.total_impl, total_iterate_pos, total_iterate_nec, total_conj,
          Form.total_impl, Form.total_svar]
        exact Proof.ax_nom m n
    | ax_brcn =>
        rw [Form.total_impl, Form.total_bind, Form.total_box, Form.total_box, Form.total_bind]
        exact Proof.ax_brcn
    | mp _ _ ih1 ih2 =>
        rw [Form.total_impl] at ih1
        exact Proof.mp ih1 ih2
    | general v _ ih =>
        rw [Form.total_bind]
        exact Proof.general v ih
    | necess _ ih =>
        rw [Form.total_box]
        exact Proof.necess ih
  · intro pf
    have hψ : form_noms_in_base (N := N) φ.total := form_noms_in_base_total φ
    have result :=
      in_range_proof_back
        (Proof.eliminate_aliens pf hψ (base_nom_total hN)
          (base_nom_total_in_base hN) pf.proof_noms)
        (Proof.form_noms_in_base_of_eliminate_aliens N pf hψ
          (base_nom_total hN) (base_nom_total_in_base hN))
    rwa [total_inv_t φ] at result

/-- Pull a finite conjunction of members of `Set.total Γ` back to a finite conjunction of
members of `Γ`. -/
noncomputable def base_conjunction {N : Set ℕ} {Γ : Set (Form N)}
    (L : List (Set.total Γ)) :
    { L' : List Γ // conjunction (Set.total Γ) L = (conjunction Γ L').total } := by
  induction L with
  | nil =>
      refine ⟨[], ?_⟩
      rw [conjunction_nil, conjunction_nil, Form.total_impl, Form.total_bttm]
  | cons h _ ih =>
      obtain ⟨L', hL'⟩ := ih
      have hmem : h.1 ∈ Set.total Γ := h.2
      rw [mem_set_total_iff] at hmem
      have hspec := hmem.choose_spec
      refine ⟨⟨hmem.choose, hspec.1⟩ :: L', ?_⟩
      rw [conjunction_cons, conjunction_cons, total_conj]
      exact congrArg₂ Form.conj hspec.2 hL'

/-- Backward syntactic conservativity: if `(Set.total Γ)⊢φ.total` and `N` is nonempty, then
`Γ⊢φ`. -/
noncomputable def syntactic_conservativity {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N}
    (hN : N.Nonempty) (h : (Set.total Γ)⊢φ.total) : Γ⊢φ := by
  rw [syntacticConsequence_def] at h ⊢
  obtain ⟨L, pf⟩ := h
  obtain ⟨L', hL'⟩ := base_conjunction L
  rw [hL', ← Form.total_impl] at pf
  exact ⟨L', (pf_extended hN).mpr pf⟩

end SyntacticConservativity

end Papers.arxiv_2606_19761
