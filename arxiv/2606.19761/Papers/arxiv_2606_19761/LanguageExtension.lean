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

public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Tautology
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.Truth
public import Papers.arxiv_2606_19761.VarSubstitutions
public import Papers.arxiv_2606_19761.NominalProofRules

/-!
# Language Extension Embedding, Semantics Pullback, and Nominal Vocabulary for $L(\forall)$

Formalizes the structural embedding `Form.total` from a base hybrid language `Form N` into the
universal-nominal language `Form TotalSet`, its left inverse `Form.inv_t`, the semantic pullback
`Model.ofTotal` and satisfaction invariance `sat_total`, preservation of propositional tautologies
(`total_tautology`) and syntactic substitutions/axioms, fresh-variable substitution on derivations
(`l416`), and the base-nominal vocabulary predicates `nom_in_base` and `form_noms_in_base`
supporting proof pullback. Verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_19761.Form.total`, `Form.inv_t`, `total_inj'`, `total_inj`,
  `total_inv_is_inv`, `total_inv_t`: embedding of `Form N` into `Form TotalSet` and its left
  inverse.
- `Papers.arxiv_2606_19761.Set.total`, `Model.ofTotal`, `sat_total`: set image, model
  restriction, and satisfaction invariance.
- `Papers.arxiv_2606_19761.total_impl`, `total_box`, `total_bind`, `total_subst_svar'`,
  `range_of_subst`, `inv_t_subst`, `total_subst_svar`, `total_ax_k`, `total_ax_q1`,
  `total_ax_q2_svar`: connective, substitution, and axiom inversion lemmas.
- `Papers.arxiv_2606_19761.evalN_to_T`, `evalT`, `evalT_total`, `total_tautology`: Boolean
  valuation extension and invariance of propositional tautologies.
- `Papers.arxiv_2606_19761.total_subst_nom`, `total_diamond`, `total_iterate_pos`,
  `total_iterate_nec`, `total_is_free`, `total_is_substable`, `l416`: preservation of nominal
  substitution, modal operators, freeness, substitutability, and fresh-variable instantiation on
  derivations.
- `Papers.arxiv_2606_19761.NOM.toTotal`, `NOM.fromTotal`, `nom_in_base`, `form_noms_in_base`,
  `range_of_form`, `inv_t_eq_of_range'`, `total_subst_nom_pullback`, `total_ax_q2_nom`,
  `total_ax_q2_nom_end`: nominal vocabulary membership and in-range axiom reconstruction.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step A, §2 Background, §4 Structural
  freshness and language extension).
- `lean-listings/Hybrid-LanguageExtension.lean`: lines 1–454.

## Formalization notes

- `l416` uses the repaired tree-containment definition of `Proof.contains` (and `Proof.fresh_var`)
  from `Proof.lean`, rather than the literal transcription in `Hybrid-Proof.lean` (lines 65–71)
  where recursive calls pass the root formula `φ` instead of the query `ψ`. See
  `SourceErrata` in `Proof.lean` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section TotalEmbedding

/-- Embed a base-language formula `Form N` into the universal nominal language `Form TotalSet`. -/
def Form.total {N : Set ℕ} : Form N → Form TotalSet
  | .bttm => Form.bttm
  | .prop p => Form.prop p
  | .svar v => Form.svar v
  | .nom i => Form.nom ⟨i.1.1, trivial⟩
  | .impl ψ χ => Form.impl ψ.total χ.total
  | .box ψ => Form.box ψ.total
  | .bind v ψ => Form.bind v ψ.total

/-- Totalization maps falsum to falsum. -/
@[simp] theorem Form.total_bttm {N : Set ℕ} :
    (Form.bttm : Form N).total = Form.bttm := rfl

/-- Totalization preserves propositional atoms. -/
@[simp] theorem Form.total_prop {N : Set ℕ} (p : PROP) :
    (Form.prop p : Form N).total = Form.prop p := rfl

/-- Totalization preserves state variable atoms. -/
@[simp] theorem Form.total_svar {N : Set ℕ} (v : SVAR) :
    (Form.svar v : Form N).total = Form.svar v := rfl

/-- Totalization embeds a nominal atom into `NOM TotalSet`. -/
@[simp] theorem Form.total_nom {N : Set ℕ} (i : NOM N) :
    (Form.nom i).total = Form.nom ⟨i.1.1, trivial⟩ := rfl

/-- Totalization distributes over implication. -/
@[simp] theorem Form.total_impl {N : Set ℕ} (ψ χ : Form N) :
    (ψ ⟶ χ).total = (ψ.total ⟶ χ.total) := rfl

/-- Totalization distributes over necessity. -/
@[simp] theorem Form.total_box {N : Set ℕ} (ψ : Form N) :
    (□ ψ).total = □ ψ.total := rfl

/-- Totalization distributes over the universal binder. -/
@[simp] theorem Form.total_bind {N : Set ℕ} (v : SVAR) (ψ : Form N) :
    (all v, ψ).total = (all v, ψ.total) := rfl

/-- Pointwise injectivity of `Form.total`. -/
theorem total_inj' {N : Set ℕ} {φ ψ : Form N} : φ.total = ψ.total → φ = ψ := by
  intro h
  induction φ generalizing ψ with
  | bttm => cases ψ <;> first | rfl | exact nomatch h
  | prop p =>
      cases ψ with
      | prop q => simp only [Form.total_prop, Form.prop.injEq] at h; subst h; rfl
      | _ => exact nomatch h
  | svar v =>
      cases ψ with
      | svar u => simp only [Form.total_svar, Form.svar.injEq] at h; subst h; rfl
      | _ => exact nomatch h
  | nom i =>
      cases ψ with
      | nom j =>
          simp only [Form.total_nom, Form.nom.injEq, NOM_eq] at h
          exact congrArg Form.nom (NOM_eq.mpr (Subtype.ext (congrArg (fun x : TotalSet ↦ x.1) h)))
      | _ => exact nomatch h
  | impl a b iha ihb =>
      cases ψ with
      | impl c d =>
          simp only [Form.total_impl, Form.impl.injEq] at h
          exact congrArg₂ Form.impl (iha h.1) (ihb h.2)
      | _ => exact nomatch h
  | box a ih =>
      cases ψ with
      | box b =>
          simp only [Form.total_box, Form.box.injEq] at h
          exact congrArg Form.box (ih h)
      | _ => exact nomatch h
  | bind v a ih =>
      cases ψ with
      | bind u b =>
          simp only [Form.total_bind, Form.bind.injEq] at h
          obtain ⟨hv, hb⟩ := h
          subst hv
          exact congrArg (Form.bind v) (ih hb)
      | _ => exact nomatch h

/-- `Form.total` is injective on `Form N`. -/
lemma total_inj {N : Set ℕ} : (@Form.total N).Injective :=
  fun _ _ ↦ total_inj'

/-- Left inverse of `Form.total`, pulling `Form TotalSet` formulas back to `Form N`. -/
noncomputable def Form.inv_t {N : Set ℕ} : Form TotalSet → Form N :=
  Function.invFun Form.total

/-- Definitional expansion of `Form.inv_t`. -/
lemma Form.inv_t_def {N : Set ℕ} (ψ : Form TotalSet) :
    (@Form.inv_t N) ψ = Function.invFun Form.total ψ := rfl

/-- `Form.inv_t` is a left inverse to `Form.total`. -/
lemma total_inv_is_inv {N : Set ℕ} : Function.LeftInverse (@Form.inv_t N) Form.total :=
  Function.leftInverse_invFun total_inj

/-- Simplification form of left-inverse cancellation for `Form.inv_t` and `Form.total`. -/
@[simp] theorem total_inv_t {N : Set ℕ} (φ : Form N) : (@Form.inv_t N) φ.total = φ :=
  total_inv_is_inv φ

/-- Scoped postfix notation `φ⁺` for `Form.total φ`. -/
scoped postfix:max "⁺" => Form.total

/-- Scoped postfix notation `φ⁻` for `Form.inv_t φ`. -/
scoped postfix:max "⁻" => Form.inv_t

/-- The image of a base-language formula set under `Form.total`. -/
def Set.total {N : Set ℕ} (Γ : Set (Form N)) : Set (Form TotalSet) :=
  {ψ | ∃ φ ∈ Γ, ψ = φ.total}

/-- Definitional expansion of `Set.total`. -/
lemma Set.total_def {N : Set ℕ} (Γ : Set (Form N)) :
    Set.total Γ = {ψ | ∃ φ ∈ Γ, ψ = φ.total} := rfl

/-- Membership characterization for `Set.total Γ`. -/
lemma mem_set_total_iff {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form TotalSet} :
    ψ ∈ Set.total Γ ↔ ∃ φ ∈ Γ, ψ = φ.total := Iff.rfl

/-- Restrict a `TotalSet` Kripke model to the nominal index set `N`. -/
@[reducible]
def Model.ofTotal {N : Set ℕ} (M : Model TotalSet) : Model N where
  W := M.W
  R := M.R
  Vₚ := M.Vₚ
  Vₙ := fun i ↦ M.Vₙ ⟨i.letter, trivial⟩

/-- World universe of `Model.ofTotal M`. -/
@[simp] theorem Model.ofTotal_W {N : Set ℕ} (M : Model TotalSet) :
    (Model.ofTotal (N := N) M).W = M.W := rfl

/-- Accessibility relation of `Model.ofTotal M`. -/
@[simp] theorem Model.ofTotal_R {N : Set ℕ} (M : Model TotalSet) :
    (Model.ofTotal (N := N) M).R = M.R := rfl

/-- Propositional valuation of `Model.ofTotal M`. -/
@[simp] theorem Model.ofTotal_Vp {N : Set ℕ} (M : Model TotalSet) :
    (Model.ofTotal (N := N) M).Vₚ = M.Vₚ := rfl

/-- Nominal valuation of `Model.ofTotal M`. -/
@[simp] theorem Model.ofTotal_Vn {N : Set ℕ} (M : Model TotalSet) (i : NOM N) :
    (Model.ofTotal (N := N) M).Vₙ i = M.Vₙ ⟨i.letter, trivial⟩ := rfl

/-- Satisfaction commutes with `Form.total` under `Model.ofTotal`. -/
theorem sat_total {N : Set ℕ} (M : Model TotalSet) (s : M.W) (g : I M.W) (φ : Form N) :
    (@Sat TotalSet M s g φ.total) ↔ (@Sat N (Model.ofTotal M) s g φ) := by
  induction φ generalizing s g with
  | bttm => simp only [Form.total_bttm, Sat_bttm]
  | prop p => simp only [Form.total_prop, Sat_prop]
  | svar v => simp only [Form.total_svar, Sat_svar]
  | nom i => simp only [Form.total_nom, Sat_nom]
  | impl a b iha ihb => simp only [Form.total_impl, Sat_impl, iha, ihb]
  | box a ih =>
      simp only [Form.total_box, Sat_box]
      exact ⟨fun h s' hs' ↦ (ih s' g).mp (h s' hs'), fun h s' hs' ↦ (ih s' g).mpr (h s' hs')⟩
  | bind x a ih =>
      simp only [Form.total_bind, Sat_bind]
      exact ⟨fun h g' hg' ↦ (ih s g').mp (h g' hg'), fun h g' hg' ↦ (ih s g').mpr (h g' hg')⟩

end TotalEmbedding

section InversionAndAxioms

/-- Pull back a totalized implication equation `φ⁺ = ψ ⟶ χ` to `φ = ψ⁻ ⟶ χ⁻`. -/
theorem total_impl {N : Set ℕ} {φ : Form N} {ψ χ : Form TotalSet} :
    φ⁺ = (ψ ⟶ χ) → φ = (ψ⁻ ⟶ χ⁻) := by
  intro h
  cases φ with
  | impl a b =>
      simp only [Form.total_impl, Form.impl.injEq] at h
      exact congrArg₂ Form.impl
        ((total_inv_t a).symm.trans (congrArg (@Form.inv_t N) h.1))
        ((total_inv_t b).symm.trans (congrArg (@Form.inv_t N) h.2))
  | _ => exact nomatch h

/-- Pull back a totalized necessity equation `φ⁺ = □ ψ` to `φ = □ ψ⁻`. -/
theorem total_box {N : Set ℕ} {φ : Form N} {ψ : Form TotalSet} :
    φ⁺ = □ ψ → φ = □ ψ⁻ := by
  intro h
  cases φ with
  | box a =>
      simp only [Form.total_box, Form.box.injEq] at h
      exact congrArg Form.box ((total_inv_t a).symm.trans (congrArg (@Form.inv_t N) h))
  | _ => exact nomatch h

/-- Pull back a totalized universal binder equation `φ⁺ = all x, ψ` to `φ = all x, ψ⁻`. -/
theorem total_bind {N : Set ℕ} {φ : Form N} {x : SVAR} {ψ : Form TotalSet} :
    φ⁺ = (all x, ψ) → φ = (all x, ψ⁻) := by
  intro h
  cases φ with
  | bind u a =>
      simp only [Form.total_bind, Form.bind.injEq] at h
      obtain ⟨hu, ha⟩ := h
      subst hu
      exact congrArg (Form.bind u) ((total_inv_t a).symm.trans (congrArg (@Form.inv_t N) ha))
  | _ => exact nomatch h

/-- Totalization commutes with state-variable substitution. -/
lemma total_subst_svar' {N : Set ℕ} {φ : Form N} {x y : SVAR} :
    (φ[y // x]).total = (φ.total)[y // x] := by
  induction φ with
  | bttm => simp only [subst_svar_bttm, Form.total_bttm]
  | prop p => simp only [subst_svar_prop, Form.total_prop]
  | svar z =>
      simp only [subst_svar_svar, Form.total_svar]
      split_ifs <;> simp only [Form.total_svar]
  | nom i => simp only [subst_svar_nom, Form.total_nom]
  | impl φ ψ ih1 ih2 => simp only [subst_svar_impl, Form.total_impl, ih1, ih2]
  | box φ ih => simp only [subst_svar_box, Form.total_box, ih]
  | bind v φ ih =>
      simp only [subst_svar_bind, Form.total_bind]
      split_ifs <;> simp only [Form.total_bind, ih]

/-- If `ψ[y // x]` is in the range of `Form.total`, then so is `ψ`. -/
lemma range_of_subst {N : Set ℕ} {ψ : Form TotalSet} {y x : SVAR} :
    (∃ χ : Form N, χ.total = ψ[y // x]) → ∃ χ' : Form N, χ'.total = ψ := by
  induction ψ with
  | bttm => intro _; exact ⟨Form.bttm, rfl⟩
  | prop p => intro _; exact ⟨Form.prop p, rfl⟩
  | svar z => intro _; exact ⟨Form.svar z, rfl⟩
  | nom _ => intro h; exact h
  | impl a b iha ihb =>
      intro ⟨χ, hχ⟩
      cases χ with
      | impl c d =>
          simp only [Form.total_impl, subst_svar_impl, Form.impl.injEq] at hχ
          obtain ⟨c', hc'⟩ := iha ⟨c, hχ.1⟩
          obtain ⟨d', hd'⟩ := ihb ⟨d, hχ.2⟩
          exact ⟨c' ⟶ d', by simp only [Form.total_impl, hc', hd']⟩
      | _ => exact nomatch hχ
  | box a ih =>
      intro ⟨χ, hχ⟩
      cases χ with
      | box c =>
          simp only [Form.total_box, subst_svar_box, Form.box.injEq] at hχ
          obtain ⟨c', hc'⟩ := ih ⟨c, hχ⟩
          exact ⟨□ c', by simp only [Form.total_box, hc']⟩
      | _ => exact nomatch hχ
  | bind z a ih =>
      intro ⟨χ, hχ⟩
      by_cases hxz : x = z
      · simp only [subst_svar_bind, hxz, ite_true] at hχ
        exact ⟨χ, hχ⟩
      · simp only [subst_svar_bind, hxz, ite_false] at hχ
        cases χ with
        | bind w c =>
            simp only [Form.total_bind, Form.bind.injEq] at hχ
            obtain ⟨_, hc⟩ := hχ
            obtain ⟨c', hc'⟩ := ih ⟨c, hc⟩
            exact ⟨Form.bind z c', by simp only [Form.total_bind, hc']⟩
        | _ => exact nomatch hχ

/-- `Form.inv_t` commutes with state-variable substitution on formulas in the range of `total`. -/
lemma inv_t_subst {N : Set ℕ} {ψ : Form TotalSet} {y x : SVAR}
    (h : ∃ χ : Form N, χ.total = ψ) :
    (@Form.inv_t N) (ψ[y // x]) = ((@Form.inv_t N) ψ)[y // x] := by
  obtain ⟨χ, rfl⟩ := h
  rw [← total_subst_svar', total_inv_t, total_inv_t]

/-- Pull back a totalized state-variable substitution equation `φ⁺ = ψ[y // x]`. -/
theorem total_subst_svar {N : Set ℕ} {φ : Form N} {ψ : Form TotalSet} {x y : SVAR} :
    φ⁺ = ψ[y // x] → φ = ψ⁻[y // x] := by
  intro h
  have hr : ∃ χ : Form N, χ.total = ψ := range_of_subst ⟨φ, h⟩
  rw [← total_inv_t φ, h, inv_t_subst hr]

/-- Reconstruct an instance of axiom `K` under `Form.total`. -/
theorem total_ax_k {N : Set ℕ} {φ : Form N} {ψ χ : Form TotalSet}
    (h : φ⁺ = □(ψ ⟶ χ) ⟶ (□ψ ⟶ □χ)) : φ = □(ψ⁻ ⟶ χ⁻) ⟶ (□ψ⁻ ⟶ □χ⁻) := by
  cases φ with
  | impl l r =>
      simp only [Form.total_impl, Form.impl.injEq] at h
      obtain ⟨hl, hr⟩ := h
      have hl' : l = □(ψ⁻ ⟶ χ⁻) := by
        cases l with
        | box lb =>
            simp only [Form.total_box, Form.box.injEq] at hl
            exact congrArg Form.box (total_impl hl)
        | _ => exact nomatch hl
      have hr' : r = (□ψ⁻ ⟶ □χ⁻) := by
        cases r with
        | impl rl rr =>
            simp only [Form.total_impl, Form.impl.injEq] at hr
            exact congrArg₂ Form.impl (total_box hr.1) (total_box hr.2)
        | _ => exact nomatch hr
      exact congrArg₂ Form.impl hl' hr'
  | _ => exact nomatch h

/-- Reconstruct an instance of axiom `Q1` under `Form.total`. -/
theorem total_ax_q1 {N : Set ℕ} {φ : Form N} {ψ χ : Form TotalSet} {x : SVAR}
    (h : φ⁺ = (all x, ψ ⟶ χ) ⟶ (ψ ⟶ all x, χ)) :
    φ = (all x, ψ⁻ ⟶ χ⁻) ⟶ (ψ⁻ ⟶ all x, χ⁻) := by
  cases φ with
  | impl l r =>
      simp only [Form.total_impl, Form.impl.injEq] at h
      obtain ⟨hl, hr⟩ := h
      have hl' : l = all x, ψ⁻ ⟶ χ⁻ := by
        cases l with
        | bind u lb =>
            simp only [Form.total_bind, Form.bind.injEq] at hl
            obtain ⟨hu, hlb⟩ := hl
            subst hu
            exact congrArg (Form.bind u) (total_impl hlb)
        | _ => exact nomatch hl
      have hr' : r = (ψ⁻ ⟶ all x, χ⁻) := by
        cases r with
        | impl rl rr =>
            simp only [Form.total_impl, Form.impl.injEq] at hr
            exact congrArg₂ Form.impl
              ((total_inv_t rl).symm.trans (congrArg (@Form.inv_t N) hr.1))
              (total_bind hr.2)
        | _ => exact nomatch hr
      exact congrArg₂ Form.impl hl' hr'
  | _ => exact nomatch h

/-- Reconstruct an instance of axiom `Q2` for state variables under `Form.total`. -/
theorem total_ax_q2_svar {N : Set ℕ} {φ : Form N} {ψ : Form TotalSet} {x y : SVAR}
    (h : φ⁺ = (all x, ψ) ⟶ ψ[y//x]) : φ = (all x, ψ⁻) ⟶ ψ⁻[y // x] := by
  cases φ with
  | impl l r =>
      simp only [Form.total_impl, Form.impl.injEq] at h
      exact congrArg₂ Form.impl (total_bind h.1) (total_subst_svar h.2)
  | _ => exact nomatch h

end InversionAndAxioms

section TautologyPreservation

/-- Extend a Boolean propositional valuation `e : Eval N` to `Form TotalSet`, mirroring `e`
structurally on `⊥` and `⟶` and pulling other atoms back through `Form.inv_t`. -/
noncomputable def evalN_to_T {N : Set ℕ} (e : Eval N) : Form TotalSet → Bool
  | .bttm => false
  | .prop p => e.f (Form.prop p)
  | .svar v => e.f (Form.svar v)
  | .nom i => e.f (Form.inv_t (Form.nom i))
  | .impl ψ χ => !(evalN_to_T e ψ) || (evalN_to_T e χ)
  | .box ψ => e.f (Form.inv_t (Form.box ψ))
  | .bind x ψ => e.f (Form.inv_t (Form.bind x ψ))

/-- Falsum clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_bttm {N : Set ℕ} (e : Eval N) :
    evalN_to_T e Form.bttm = false := rfl

/-- Propositional atom clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_prop {N : Set ℕ} (e : Eval N) (p : PROP) :
    evalN_to_T e (Form.prop p) = e.f (Form.prop p) := rfl

/-- State-variable atom clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_svar {N : Set ℕ} (e : Eval N) (v : SVAR) :
    evalN_to_T e (Form.svar v) = e.f (Form.svar v) := rfl

/-- Nominal atom clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_nom {N : Set ℕ} (e : Eval N) (i : NOM TotalSet) :
    evalN_to_T e (Form.nom i) = e.f (Form.inv_t (Form.nom i)) := rfl

/-- Implication clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_impl {N : Set ℕ} (e : Eval N) (ψ χ : Form TotalSet) :
    evalN_to_T e (ψ ⟶ χ) = (!(evalN_to_T e ψ) || evalN_to_T e χ) := rfl

/-- Necessity clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_box {N : Set ℕ} (e : Eval N) (ψ : Form TotalSet) :
    evalN_to_T e (□ ψ) = e.f (Form.inv_t (□ ψ)) := rfl

/-- Binder clause for `evalN_to_T`. -/
@[simp] theorem evalN_to_T_bind {N : Set ℕ} (e : Eval N) (x : SVAR) (ψ : Form TotalSet) :
    evalN_to_T e (all x, ψ) = e.f (Form.inv_t (all x, ψ)) := rfl

/-- Propositional `Eval TotalSet` obtained by extending `e : Eval N` via `evalN_to_T`. -/
noncomputable def evalT {N : Set ℕ} (e : Eval N) : Eval TotalSet where
  f := evalN_to_T e
  p1 := rfl
  p2 := by
    intro ψ χ
    change (!(evalN_to_T e ψ) || evalN_to_T e χ) = true ↔ _
    cases evalN_to_T e ψ <;> cases evalN_to_T e χ <;> simp

/-- Underlying evaluation function of `evalT e`. -/
@[simp] theorem evalT_f {N : Set ℕ} (e : Eval N) : (evalT e).f = evalN_to_T e := rfl

/-- On totalized formulas `φ.total`, `evalN_to_T e` agrees with `e.f φ`. -/
theorem evalT_total {N : Set ℕ} {e : Eval N} (φ : Form N) :
    evalN_to_T e φ.total = e.f φ := by
  induction φ with
  | bttm => simp only [Form.total_bttm, evalN_to_T_bttm, e.p1]
  | prop _ => simp only [Form.total_prop, evalN_to_T_prop]
  | svar _ => simp only [Form.total_svar, evalN_to_T_svar]
  | nom _ => simp only [Form.total_nom]; rw [evalN_to_T_nom]; rw [← Form.total_nom, total_inv_t]
  | box _ _ => simp only [Form.total_box]; rw [evalN_to_T_box, ← Form.total_box, total_inv_t]
  | bind _ _ _ =>
      simp only [Form.total_bind]
      rw [evalN_to_T_bind, ← Form.total_bind, total_inv_t]
  | impl a b iha ihb =>
      simp only [Form.total_impl, evalN_to_T_impl, iha, ihb]
      have h := e.p2 a b
      cases ha : e.f a <;> cases hb : e.f b <;> cases hab : e.f (a ⟶ b) <;> simp_all

/-- A base formula is a propositional tautology iff its totalization is a tautology. -/
lemma total_tautology {N : Set ℕ} {φ : Form N} : Tautology φ ↔ Tautology φ.total := by
  rw [tautology_def, tautology_def]
  constructor
  · intro h e'
    have gp1 : (fun ψ : Form N ↦ e'.f ψ.total) ⊥ = false := by
      simpa only [Form.total_bttm] using e'.p1
    have gp2 : ∀ ψ χ : Form N,
        ((fun ψ : Form N ↦ e'.f ψ.total) (ψ ⟶ χ) = true) ↔
          (¬((fun ψ : Form N ↦ e'.f ψ.total) ψ) = true ∨
            ((fun ψ : Form N ↦ e'.f ψ.total) χ) = true) := by
      intro ψ χ
      simpa only [Form.total_impl] using e'.p2 ψ.total χ.total
    exact h ⟨fun ψ ↦ e'.f ψ.total, gp1, gp2⟩
  · intro h e
    have he := h (evalT e)
    rw [evalT_f, evalT_total] at he
    exact he

end TautologyPreservation

section StructuralCommutations

/-- Totalization commutes with nominal substitution for a state variable. -/
lemma total_subst_nom {N : Set ℕ} {φ : Form N} {i : NOM N} {x : SVAR} :
    (φ[i // x]).total = (φ.total)[⟨i.1.1, trivial⟩ // x] := by
  induction φ with
  | bttm => simp only [subst_nom_bttm, Form.total_bttm]
  | prop p => simp only [subst_nom_prop, Form.total_prop]
  | svar z =>
      simp only [subst_nom_svar, Form.total_svar]
      split_ifs <;> simp only [Form.total_nom, Form.total_svar]
  | nom j => simp only [subst_nom_nom, Form.total_nom]
  | impl φ ψ ih1 ih2 => simp only [subst_nom_impl, Form.total_impl, ih1, ih2]
  | box φ ih => simp only [subst_nom_box, Form.total_box, ih]
  | bind v φ ih =>
      simp only [subst_nom_bind, Form.total_bind]
      split_ifs <;> simp only [Form.total_bind, ih]

/-- Totalization distributes over possibility `◇`. -/
lemma total_diamond {N : Set ℕ} {ψ : Form N} : (◇ ψ).total = ◇ (ψ.total) := by
  simp only [Form.diamond_def, Form.neg_def, Form.total_impl, Form.total_bttm, Form.total_box]

/-- Totalization distributes over iterated possibility `iterate_pos`. -/
lemma total_iterate_pos {N : Set ℕ} {n : ℕ} {φ : Form N} :
    (iterate_pos n φ).total = iterate_pos n (φ.total) := by
  induction n with
  | zero => simp only [iterate_pos_zero]
  | succ k ih => simp only [iterate_pos_step, total_diamond, ih]

/-- Totalization distributes over iterated necessity `iterate_nec`. -/
lemma total_iterate_nec {N : Set ℕ} {n : ℕ} {φ : Form N} :
    (iterate_nec n φ).total = iterate_nec n (φ.total) := by
  induction n with
  | zero => simp only [iterate_nec_zero]
  | succ k ih => simp only [iterate_nec_step, Form.total_box, ih]

/-- Totalization preserves free-variable occurrences. -/
lemma total_is_free {N : Set ℕ} {φ : Form N} {x : SVAR} :
    is_free x φ.total = is_free x φ := by
  induction φ with
  | bttm | prop _ | svar _ => rfl
  | nom _ => simp only [Form.total_nom, is_free_nom]
  | impl a b iha ihb => simp only [Form.total_impl, is_free_impl, iha, ihb]
  | box a ih => simp only [Form.total_box, is_free_box, ih]
  | bind y a ih => simp only [Form.total_bind, is_free_bind, ih]

/-- Totalization preserves capture-avoiding substitutability. -/
lemma total_is_substable {N : Set ℕ} {φ : Form N} {s v : SVAR} :
    is_substable φ.total s v = is_substable φ s v := by
  induction φ with
  | bttm | prop _ | svar _ => rfl
  | nom _ => simp only [Form.total_nom, is_substable_nom]
  | impl a b iha ihb => simp only [Form.total_impl, is_substable_impl, iha, ihb]
  | box a ih => simp only [Form.total_box, is_substable_box, ih]
  | bind y a ih => simp only [Form.total_bind, is_substable_bind, total_is_free, ih]

/-- Generalizing a nominal `i` to a state variable `x` fresh for every formula in derivation `pf`
yields a derivation of `φ[x // i]`. -/
noncomputable def l416 {N : Set ℕ} {φ : Form N} {x : SVAR} (i : NOM N) (pf : ⊢φ)
    (h : pf.fresh_var x) : ⊢(φ[x // i]) := by
  have hcon : pf.contains φ = true := Proof.contains_self pf
  rw [Proof.fresh_var_def] at h
  have hx : x ≥ φ.new_var := h φ hcon
  have gc := Proof.generalize_constants i hx pf
  have hsub : is_substable (φ[x // i]) x x := new_var_subst hx
  have key := Proof.mp (Proof.ax_q2_svar (φ[x // i]) x x hsub) gc
  rwa [subst_self_is_self] at key

end StructuralCommutations

section BaseVocabulary

/-- Embed a base-language nominal `NOM N` into `NOM TotalSet`. -/
def NOM.toTotal {N : Set ℕ} (j : NOM N) : NOM TotalSet := ⟨j.letter, trivial⟩

/-- Definitional expansion of `NOM.toTotal`. -/
lemma NOM.toTotal_def {N : Set ℕ} (j : NOM N) :
    NOM.toTotal j = ⟨j.letter, trivial⟩ := rfl

/-- Underlying `TotalSet` index of `NOM.toTotal j`. -/
@[simp] theorem NOM.toTotal_letter {N : Set ℕ} (j : NOM N) :
    (NOM.toTotal j).letter = ⟨j.letter, trivial⟩ := rfl

/-- Reconstruct a base-language nominal `NOM N` from a `NOM TotalSet` nominal whose letter lies
in `N`. -/
def NOM.fromTotal {N : Set ℕ} (j : NOM TotalSet) (hj : (j.letter : ℕ) ∈ N) : NOM N :=
  ⟨j.letter, hj⟩

/-- Definitional expansion of `NOM.fromTotal`. -/
lemma NOM.fromTotal_def {N : Set ℕ} (j : NOM TotalSet) (hj : (j.letter : ℕ) ∈ N) :
    NOM.fromTotal j hj = ⟨j.letter, hj⟩ := rfl

/-- Underlying `N` index of `NOM.fromTotal j hj`. -/
@[simp] theorem NOM.fromTotal_letter {N : Set ℕ} (j : NOM TotalSet)
    (hj : (j.letter : ℕ) ∈ N) :
    (NOM.fromTotal j hj).letter = ⟨j.letter, hj⟩ := rfl

/-- Totalizing a base nominal atom yields the atom of `NOM.toTotal j`. -/
lemma NOM.toTotal_total {N : Set ℕ} (j : NOM N) :
    (Form.nom j).total = Form.nom (NOM.toTotal j) := by
  simp only [Form.total_nom, NOM.toTotal_def]

/-- Totalizing the base reconstruction `NOM.fromTotal j hj` recovers `Form.nom j`. -/
lemma NOM.fromTotal_total {N : Set ℕ} (j : NOM TotalSet) (hj : (j.letter : ℕ) ∈ N) :
    (Form.nom (NOM.fromTotal j hj)).total = Form.nom j := by
  simp only [Form.total_nom, NOM.fromTotal_letter]

/-- Predicate asserting that a `TotalSet` nominal's letter index lies in the base set `N`. -/
def nom_in_base {N : Set ℕ} (j : NOM TotalSet) : Prop := (j.letter : ℕ) ∈ N

/-- Definitional expansion of `nom_in_base`. -/
lemma nom_in_base_def {N : Set ℕ} (j : NOM TotalSet) :
    nom_in_base (N := N) j = ((j.letter : ℕ) ∈ N) := rfl

/-- Equivalence characterization of `nom_in_base`. -/
lemma nom_in_base_iff {N : Set ℕ} {j : NOM TotalSet} :
    nom_in_base (N := N) j ↔ (j.letter : ℕ) ∈ N := Iff.rfl

/-- Embedding a reconstructed base nominal back into `NOM TotalSet` is the identity. -/
lemma NOM.toTotal_fromTotal {N : Set ℕ} {j : NOM TotalSet} (hj : nom_in_base (N := N) j) :
    NOM.toTotal (NOM.fromTotal j hj) = j := by
  have hj' : (j.letter : ℕ) ∈ N := nom_in_base_iff.mp hj
  have h : NOM.fromTotal j hj = NOM.fromTotal j hj' := rfl
  rw [h, NOM_eq, NOM.toTotal_letter, NOM.fromTotal_letter]

/-- Predicate asserting that every nominal occurring in `ψ : Form TotalSet` lies in `N`. -/
def form_noms_in_base {N : Set ℕ} (ψ : Form TotalSet) : Prop :=
  ∀ j ∈ ψ.list_noms, nom_in_base (N := N) j

/-- Definitional expansion of `form_noms_in_base`. -/
lemma form_noms_in_base_def {N : Set ℕ} (ψ : Form TotalSet) :
    form_noms_in_base (N := N) ψ = ∀ j ∈ ψ.list_noms, nom_in_base (N := N) j := rfl

/-- Equivalence characterization of `form_noms_in_base`. -/
lemma form_noms_in_base_iff {N : Set ℕ} {ψ : Form TotalSet} :
    form_noms_in_base (N := N) ψ ↔ ∀ j ∈ ψ.list_noms, nom_in_base (N := N) j := Iff.rfl

/-- A nominal atom satisfies `form_noms_in_base` when its nominal lies in `N`. -/
lemma form_noms_in_base_nom {N : Set ℕ} {i : NOM TotalSet} (hi : nom_in_base (N := N) i) :
    form_noms_in_base (N := N) (Form.nom i) := by
  rw [form_noms_in_base_iff]
  intro j hj
  simp only [Form.list_noms_nom, _root_.List.mem_singleton] at hj
  subst hj
  exact hi

/-- Implication preserves `form_noms_in_base`. -/
lemma form_noms_in_base_impl {N : Set ℕ} {a b : Form TotalSet}
    (ha : form_noms_in_base (N := N) a) (hb : form_noms_in_base (N := N) b) :
    form_noms_in_base (N := N) (a ⟶ b) := by
  rw [form_noms_in_base_iff] at ha hb ⊢
  intro j hj
  rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge] at hj
  rcases hj with h | h
  · exact ha j h
  · exact hb j h

/-- Necessity preserves `form_noms_in_base`. -/
lemma form_noms_in_base_box {N : Set ℕ} {a : Form TotalSet}
    (ha : form_noms_in_base (N := N) a) :
    form_noms_in_base (N := N) (□ a) := by
  rw [form_noms_in_base_iff] at ha ⊢
  intro j hj
  rw [Form.list_noms_box] at hj
  exact ha j hj

/-- Universal quantification preserves `form_noms_in_base`. -/
lemma form_noms_in_base_bind {N : Set ℕ} {v : SVAR} {a : Form TotalSet}
    (ha : form_noms_in_base (N := N) a) :
    form_noms_in_base (N := N) (all v, a) := by
  rw [form_noms_in_base_iff] at ha ⊢
  intro j hj
  rw [Form.list_noms_bind] at hj
  exact ha j hj

/-- Any formula whose nominals all lie in `N` is in the range of `Form.total`. -/
lemma range_of_form {N : Set ℕ} {ψ : Form TotalSet} (h : form_noms_in_base (N := N) ψ) :
    ∃ χ : Form N, χ.total = ψ := by
  induction ψ with
  | bttm => exact ⟨Form.bttm, rfl⟩
  | prop p => exact ⟨Form.prop p, rfl⟩
  | svar v => exact ⟨Form.svar v, rfl⟩
  | nom i =>
      have hi : nom_in_base (N := N) i :=
        (form_noms_in_base_iff.mp h) i
          (by simp only [Form.list_noms_nom, _root_.List.mem_singleton])
      exact ⟨Form.nom (NOM.fromTotal i hi), NOM.fromTotal_total i hi⟩
  | impl a b iha ihb =>
      rw [form_noms_in_base_iff] at h
      obtain ⟨a', ha'⟩ := iha (form_noms_in_base_iff.mpr fun j hj ↦ h j (by
        rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge]; exact Or.inl hj))
      obtain ⟨b', hb'⟩ := ihb (form_noms_in_base_iff.mpr fun j hj ↦ h j (by
        rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge]; exact Or.inr hj))
      exact ⟨a' ⟶ b', by simp only [Form.total_impl, ha', hb']⟩
  | box a ih =>
      obtain ⟨a', ha'⟩ := ih (form_noms_in_base_iff.mpr fun j hj ↦
        (form_noms_in_base_iff.mp h) j (by rw [Form.list_noms_box]; exact hj))
      exact ⟨□ a', by simp only [Form.total_box, ha']⟩
  | bind v a ih =>
      obtain ⟨a', ha'⟩ := ih (form_noms_in_base_iff.mpr fun j hj ↦
        (form_noms_in_base_iff.mp h) j (by rw [Form.list_noms_bind]; exact hj))
      exact ⟨all v, a', by simp only [Form.total_bind, ha']⟩

/-- `Form.inv_t` is a right inverse to `Form.total` on formulas whose nominals lie in `N`. -/
lemma inv_t_eq_of_range' {N : Set ℕ} {ψ : Form TotalSet}
    (h : form_noms_in_base (N := N) ψ) :
    ((@Form.inv_t N) ψ).total = ψ := by
  obtain ⟨χ, hχ⟩ := range_of_form h
  rw [← hχ, total_inv_t]

/-- Replacing `v` by `NOM.toTotal (NOM.fromTotal s hs)` agrees with replacing `v` by `s`. -/
lemma subst_nom_toTotal {N : Set ℕ} {s : NOM TotalSet} (hs : nom_in_base (N := N) s)
    (v : SVAR) (a : Form TotalSet) :
    a[NOM.toTotal (NOM.fromTotal s hs) // v] = a[s // v] :=
  congrArg (fun n : NOM TotalSet ↦ a[n // v]) (NOM.toTotal_fromTotal hs)

/-- Pull back a totalized nominal substitution equation `Form.total φ = a[s // v]` to the base
language when `a` and `s` are in `N`. -/
theorem total_subst_nom_pullback {N : Set ℕ} {a : Form TotalSet} {s : NOM TotalSet} {v : SVAR}
    (ha : form_noms_in_base (N := N) a) (hs : nom_in_base (N := N) s) {φ : Form N}
    (h : Form.total φ = a[s//v]) :
    φ = ((@Form.inv_t N) a)[NOM.fromTotal s hs // v] := by
  apply total_inj'
  rw [h, total_subst_nom, inv_t_eq_of_range' ha]
  exact subst_nom_toTotal hs v a

/-- Reconstruct an instance of axiom `Q2` for nominals under `Form.total` when the body and
substituted nominal lie in `N`. -/
theorem total_ax_q2_nom {N : Set ℕ} {φ : Form N} {v : SVAR} {a : Form TotalSet}
    {s : NOM TotalSet} (ha : form_noms_in_base (N := N) a) (hs : nom_in_base (N := N) s)
    (h : φ⁺ = (all v, a) ⟶ a[s//v]) :
    φ = (all v, (@Form.inv_t N) a) ⟶ ((@Form.inv_t N) a)[NOM.fromTotal s hs // v] := by
  cases φ with
  | impl l r =>
      simp only [Form.total_impl, Form.impl.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [total_bind (φ := l) h1, total_subst_nom_pullback ha hs h2]
  | _ => exact nomatch h

/-- Reconstruct a vacuous instance of axiom `Q2` (`φ⁺ = (all v, a) ⟶ a`) when `a` lies in `N`. -/
theorem total_ax_q2_nom_end {N : Set ℕ} {φ : Form N} {v : SVAR} {a : Form TotalSet}
    (ha : form_noms_in_base (N := N) a) (h : φ⁺ = (all v, a) ⟶ a) :
    φ = (all v, (@Form.inv_t N) a) ⟶ ((@Form.inv_t N) a) := by
  cases φ with
  | impl l r =>
      simp only [Form.total_impl, Form.impl.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [total_bind (φ := l) h1]
      apply congrArg (Form.impl _)
      apply total_inj'
      rw [h2, inv_t_eq_of_range' ha]
  | _ => exact nomatch h

end BaseVocabulary

end Papers.arxiv_2606_19761
