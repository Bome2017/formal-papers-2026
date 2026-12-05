module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13980.PrivatePoints

/-!
# Term Support and Stability under Bounded-Variable Identities of `S7`

Formalization of the second half of Section 3 and Lemma 3.2 of Lili Wang, Qingrui Yin, and Aifa
Wang,
*The strong nonfinite basis property of $S_7$* (`arXiv:2610.13980`), defining `IsSupportedBy`
for families of variable sets, proving stability under single `S7`-identities in arbitrary word
contexts, deducing stability under equational derivations from `aiAxioms` together with
bounded-variable `S7`-identities (both ambient-arity `finEquationsLe` and distinct-variable-count
`finEquationsVarCardLe`), and checking concrete non-vacuity and negative witnesses on `Fin 4`.

## Main declarations

- `IsSupportedBy`, `isSupportedBy_def`, `isSupportedBy_iff`: linear-word variable support by `F`.
- `finEquationsVarCardLe`, `finEquationsVarCardLe_def`, `mem_finEquationsVarCardLe_iff`,
  `finEquationsLe_subset_finEquationsVarCardLe`: exact `n`-variable restriction `Id_n(T)` counting
  distinct variables appearing across both sides.
- `isSupportedBy_wrapList_of_satisfiesEquation`, `isSupportedBy_of_wordAbsorbCl`: single-step and
  absorptive-closure invariance under `n`-variable `S7`-identities.
- `S7.isSupportedBy_of_derives_idLe`, `S7.isSupportedBy_of_derives_varCardLe`: stability of
  supported terms under equational derivations from `aiAxioms ∪ Id_n(S7)`.
- `fin4PairFamily`, `witness_fin4_isSupportedBy_derives`, `exists_not_isSupportedBy_fin4`:
  concrete non-vacuity and separation witnesses on `Fin 4`.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- Section 2 (`Id_n(A)`, lines 222–223): `finEquationsVarCardLe`.
- Section 3 (`\label{lem:stability}`, lines 300–416):
  `IsSupportedBy`, `isSupportedBy_wrapList_of_satisfiesEquation`,
  `isSupportedBy_of_wordAbsorbCl`, `S7.isSupportedBy_of_derives_idLe`,
  `S7.isSupportedBy_of_derives_varCardLe`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Supported Terms and Single-Replacement Context Stability -/

section Stability

/-- A term `p` is *supported by `F`* if every word in `p.wordSupport` is linear (`Nodup`) and
has its variable support in `F`. -/
def IsSupportedBy {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (p : addIdempSemiring.Term α) : Prop :=
  ∀ u ∈ p.wordSupport, u.toList.Nodup ∧ u.vars ∈ F

/-- Definitional unfolding of `IsSupportedBy`. -/
theorem isSupportedBy_def {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (p : addIdempSemiring.Term α) :
    IsSupportedBy F p = ∀ u ∈ p.wordSupport, u.toList.Nodup ∧ u.vars ∈ F := rfl

@[simp, grind =] theorem isSupportedBy_iff {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {p : addIdempSemiring.Term α} :
    IsSupportedBy F p ↔ ∀ u ∈ p.wordSupport, u.toList.Nodup ∧ u.vars ∈ F := Iff.rfl

/-- The set of finitary equations in `E` whose two sides together involve at most `n` distinct
variables (`(e.2.1.varFinset ∪ e.2.2.varFinset).card ≤ n`). -/
def finEquationsVarCardLe (n : ℕ) (E : Set addIdempSemiring.FinEquation) :
    Set addIdempSemiring.FinEquation :=
  {e ∈ E | (e.2.1.varFinset ∪ e.2.2.varFinset).card ≤ n}

/-- Definitional unfolding of `finEquationsVarCardLe`. -/
theorem finEquationsVarCardLe_def (n : ℕ) (E : Set addIdempSemiring.FinEquation) :
    finEquationsVarCardLe n E = {e ∈ E | (e.2.1.varFinset ∪ e.2.2.varFinset).card ≤ n} := rfl

@[simp, grind =] theorem mem_finEquationsVarCardLe_iff {n : ℕ}
    {E : Set addIdempSemiring.FinEquation} {e : addIdempSemiring.FinEquation} :
    e ∈ finEquationsVarCardLe n E ↔ e ∈ E ∧ (e.2.1.varFinset ∪ e.2.2.varFinset).card ≤ n :=
  Iff.rfl

/-- Ambient-arity truncation `finEquationsLe n E` is contained in `finEquationsVarCardLe n E`. -/
theorem finEquationsLe_subset_finEquationsVarCardLe (n : ℕ)
    (E : Set addIdempSemiring.FinEquation) :
    finEquationsLe n E ⊆ finEquationsVarCardLe n E := by
  intro e ⟨heE, he1⟩
  refine ⟨heE, le_trans (Finset.card_le_univ _) ?_⟩
  simpa [Fintype.card_fin] using he1

private lemma lift_mem_realize_lang {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : addIdempSemiring.Term β) (σ : β → NonemptyFinLang α)
    (choice : β → FreeSemigroup α) (hchoice : ∀ j, choice j ∈ (σ j).1)
    {u₀ : FreeSemigroup β} (hu₀ : u₀ ∈ t.wordSupport) :
    FreeSemigroup.lift choice u₀ ∈ (t.realize σ).1 := by
  induction t using term_ind generalizing u₀ with
  | var j =>
    rw [Term.wordSupport_var, Finset.mem_singleton] at hu₀
    subst hu₀
    simpa only [Term.realize_var, FreeSemigroup.lift_of] using hchoice j
  | add t₁ t₂ ih₁ ih₂ =>
    rw [Term.wordSupport_addTerm, Finset.mem_union] at hu₀
    rw [realize_addTerm, NonemptyFinLang.coe_add, Finset.mem_union]
    exact hu₀.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [Term.wordSupport_mulTerm, mem_mulFinset] at hu₀
    rcases hu₀ with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [realize_mulTerm, NonemptyFinLang.coe_mul, mem_mulFinset, map_mul]
    exact ⟨FreeSemigroup.lift choice u₁, ih₁ hu₁, FreeSemigroup.lift choice u₂, ih₂ hu₂, rfl⟩

private lemma count_le_count_lift_of_mem {α β : Type*} [DecidableEq α]
    (choice : β → FreeSemigroup α) {u : FreeSemigroup β} {i : β} (hi : i ∈ u.toList)
    (a : α) :
    (choice i).toList.count a ≤ (FreeSemigroup.lift choice u).toList.count a := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 j =>
    simp only [FreeSemigroup.toList_of, List.mem_singleton] at hi
    subst hi
    simp
  | ih2 u₁ u₂ ih₁ ih₂ =>
    rw [FreeSemigroup.toList_mul, List.mem_append] at hi
    rw [map_mul, FreeSemigroup.toList_mul, List.count_append]
    rcases hi with h₁ | h₂
    · exact Nat.le_add_right_of_le (ih₁ h₁)
    · exact Nat.le_add_left_of_le (ih₂ h₂)

private lemma lift_lift_eq {α β γ : Type*} [Semigroup γ]
    (v : α → γ) (choice : β → FreeSemigroup α) (u : FreeSemigroup β) :
    FreeSemigroup.lift v (FreeSemigroup.lift choice u) =
      FreeSemigroup.lift (fun j ↦ FreeSemigroup.lift v (choice j)) u := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 u₁ u₂ _ ih₂ => simp [map_mul, ih₂]

private lemma lift_congr_vars {α β : Type*} [DecidableEq β]
    {c₁ c₂ : β → FreeSemigroup α} (u : FreeSemigroup β)
    (h : ∀ j ∈ u.vars, c₁ j = c₂ j) :
    FreeSemigroup.lift c₁ u = FreeSemigroup.lift c₂ u := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 j => simpa using h j (by simp)
  | ih2 x y ihx ihy =>
    rw [map_mul, map_mul,
      FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h x (by simp [FreeSemigroup.vars_mul]),
      ihy (fun j hj ↦ h j (by simp [FreeSemigroup.vars_mul, hj]))]

private lemma vars_lift_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (choice : β → FreeSemigroup α) (u : FreeSemigroup β) :
    (FreeSemigroup.lift choice u).vars = u.vars.biUnion (fun j ↦ (choice j).vars) := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 j => simp
  | ih2 x y _ ihy =>
    rw [map_mul, FreeSemigroup.vars_mul, FreeSemigroup.vars_mul, Finset.union_biUnion,
      FreeSemigroup.lift_of, FreeSemigroup.vars_of, Finset.singleton_biUnion, ihy]

private lemma vars_wrapList_eq {α : Type*} [DecidableEq α]
    (l : List α) (w : FreeSemigroup α) (r : List α) :
    (FreeSemigroup.wrapList l w r).vars = l.toFinset ∪ w.vars ∪ r.toFinset := by
  ext x
  simp [FreeSemigroup.mem_vars, FreeSemigroup.toList_wrapList]

private lemma multiset_ofList_lift {α β : Type*}
    (choice : β → FreeSemigroup α) (u : FreeSemigroup β) :
    Multiset.ofList (FreeSemigroup.lift choice u).toList =
      (u.toList.map (fun j ↦ Multiset.ofList (choice j).toList)).sum := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 j => simp
  | ih2 x y _ ihy =>
    rw [map_mul, FreeSemigroup.toList_mul, ← Multiset.coe_add, FreeSemigroup.lift_of, ihy,
      FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append, List.map_cons,
      List.sum_cons]

private lemma evalMonomial_listSum {α β : Type*}
    (g : β → Multiset α) (L : List β) (v : α → S7) :
    S7.evalMonomial (L.map g).sum v = (L.map (fun j ↦ S7.evalMonomial (g j) v)).prod := by
  induction L with
  | nil => simp
  | cons j t ih => simp [S7.evalMonomial_add, ih]

private lemma evalMonomial_list_sum_lift {α β : Type*}
    (g : β → Multiset α) (u : FreeSemigroup β) (v : α → S7) :
    S7.evalMonomial (u.toList.map g).sum v =
      FreeSemigroup.lift (fun j ↦ S7.evalMonomial (g j) v) u := by
  rw [evalMonomial_listSum, S7.lift_eq_multiset_prod, Multiset.prod_coe]

private lemma mem_realize_lang_of_nodup {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : addIdempSemiring.Term β) (σ : β → NonemptyFinLang α)
    (ht : ∀ v₀ ∈ t.wordSupport, v₀.toList.Nodup)
    {w : FreeSemigroup α} (hw : w ∈ (t.realize σ).1) :
    ∃ v₀ ∈ t.wordSupport, ∃ choice : β → FreeSemigroup α,
      (∀ j, choice j ∈ (σ j).1) ∧ w = FreeSemigroup.lift choice v₀ := by
  induction t using term_ind generalizing w with
  | var j =>
    rw [Term.realize_var] at hw
    let d : β → FreeSemigroup α := fun k ↦ if k = j then w else (σ k).2.choose
    refine ⟨FreeSemigroup.of j, by simp, d, fun k ↦ ?_, by simp [d]⟩
    dsimp only [d]
    split_ifs with hkj
    · subst hkj; exact hw
    · exact (σ k).2.choose_spec
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm, NonemptyFinLang.coe_add, Finset.mem_union] at hw
    have ht₁ : ∀ v₀ ∈ t₁.wordSupport, v₀.toList.Nodup := fun v₀ hv₀ ↦
      ht v₀ (Term.wordSupport_addTerm t₁ t₂ ▸ Finset.mem_union_left _ hv₀)
    have ht₂ : ∀ v₀ ∈ t₂.wordSupport, v₀.toList.Nodup := fun v₀ hv₀ ↦
      ht v₀ (Term.wordSupport_addTerm t₁ t₂ ▸ Finset.mem_union_right _ hv₀)
    rcases hw with hw₁ | hw₂
    · obtain ⟨v₁, hv₁, choice, hc, rfl⟩ := ih₁ ht₁ hw₁
      exact ⟨v₁, Term.wordSupport_addTerm t₁ t₂ ▸ Finset.mem_union_left _ hv₁, choice, hc, rfl⟩
    · obtain ⟨v₂, hv₂, choice, hc, rfl⟩ := ih₂ ht₂ hw₂
      exact ⟨v₂, Term.wordSupport_addTerm t₁ t₂ ▸ Finset.mem_union_right _ hv₂, choice, hc, rfl⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [realize_mulTerm, NonemptyFinLang.coe_mul, mem_mulFinset] at hw
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    have ht₁ : ∀ v₁ ∈ t₁.wordSupport, v₁.toList.Nodup := fun v₁ hv₁ ↦ by
      obtain ⟨v₂, hv₂⟩ := t₂.wordSupport_nonempty
      have hnd := ht (v₁ * v₂)
        (Term.wordSupport_mulTerm t₁ t₂ ▸ mem_mulFinset.mpr ⟨v₁, hv₁, v₂, hv₂, rfl⟩)
      rw [FreeSemigroup.toList_mul, List.nodup_append] at hnd
      exact hnd.1
    have ht₂ : ∀ v₂ ∈ t₂.wordSupport, v₂.toList.Nodup := fun v₂ hv₂ ↦ by
      obtain ⟨v₁, hv₁⟩ := t₁.wordSupport_nonempty
      have hnd := ht (v₁ * v₂)
        (Term.wordSupport_mulTerm t₁ t₂ ▸ mem_mulFinset.mpr ⟨v₁, hv₁, v₂, hv₂, rfl⟩)
      rw [FreeSemigroup.toList_mul, List.nodup_append] at hnd
      exact hnd.2.1
    obtain ⟨v₁, hv₁, c₁, hc₁, rfl⟩ := ih₁ ht₁ hw₁
    obtain ⟨v₂, hv₂, c₂, hc₂, rfl⟩ := ih₂ ht₂ hw₂
    have hnd12 := ht (v₁ * v₂)
      (Term.wordSupport_mulTerm t₁ t₂ ▸ mem_mulFinset.mpr ⟨v₁, hv₁, v₂, hv₂, rfl⟩)
    rw [FreeSemigroup.toList_mul, List.nodup_append] at hnd12
    let choice : β → FreeSemigroup α := fun j ↦ if j ∈ v₁.vars then c₁ j else c₂ j
    have hc : ∀ j, choice j ∈ (σ j).1 := fun j ↦ by
      dsimp only [choice]; split_ifs <;> [exact hc₁ j; exact hc₂ j]
    have hlift1 : FreeSemigroup.lift choice v₁ = FreeSemigroup.lift c₁ v₁ :=
      lift_congr_vars v₁ fun j hj ↦ by simp [choice, FreeSemigroup.mem_vars.mp hj]
    have hlift2 : FreeSemigroup.lift choice v₂ = FreeSemigroup.lift c₂ v₂ :=
      lift_congr_vars v₂ fun j hj ↦ by
        have hnj : j ∉ v₁.toList := fun hj1 ↦
          hnd12.2.2 j hj1 j (FreeSemigroup.mem_vars.mp hj) rfl
        simp [choice, hnj]
    refine ⟨v₁ * v₂, Term.wordSupport_mulTerm t₁ t₂ ▸ mem_mulFinset.mpr ⟨v₁, hv₁, v₂, hv₂, rfl⟩,
      choice, hc, by rw [map_mul, hlift1, hlift2]⟩

private lemma vars_wrapList_lift_mem_of_choice {α : Type*} [DecidableEq α] {m : ℕ}
    {F : Finset (Finset α)} {f : addIdempSemiring.Term (Fin m)}
    {σ : Fin m → NonemptyFinLang α} {l r : List α}
    (hsupp : ∀ u ∈ (f.realize σ).1,
      (FreeSemigroup.wrapList l u r).toList.Nodup ∧ (FreeSemigroup.wrapList l u r).vars ∈ F)
    (choice : Fin m → FreeSemigroup α) (hc : ∀ j, choice j ∈ (σ j).1) :
    let ℰ := f.wordSupport.image fun u₀ ↦
      (FreeSemigroup.wrapList l (FreeSemigroup.lift choice u₀) r).vars
    ℰ.Nonempty ∧ ℰ ⊆ F ∧ ℰ.card ≤ 2 ^ f.varFinset.card - 1 := by
  intro ℰ
  refine ⟨f.wordSupport_nonempty.image _, fun E hE ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hE with ⟨u₀, hu₀, rfl⟩
    exact (hsupp _ (lift_mem_realize_lang f σ choice hc hu₀)).2
  · have himg_sub : ℰ ⊆ (f.wordSupport.image FreeSemigroup.vars).image
        (fun S ↦ l.toFinset ∪ S.biUnion (fun j ↦ (choice j).vars) ∪ r.toFinset) := by
      intro E hE
      rcases Finset.mem_image.mp hE with ⟨u₀, hu₀, rfl⟩
      refine Finset.mem_image.mpr ⟨u₀.vars, Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩, ?_⟩
      rw [vars_wrapList_eq, vars_lift_eq]
    have hvar_sub : f.wordSupport.image FreeSemigroup.vars ⊆ f.varFinset.powerset.erase ∅ := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨u₀, hu₀, rfl⟩
      refine Finset.mem_erase.mpr ⟨(FreeSemigroup.vars_nonempty u₀).ne_empty, ?_⟩
      rw [Finset.mem_powerset, Term.varFinset_eq_biUnion_vars]
      exact Finset.subset_biUnion_of_mem FreeSemigroup.vars hu₀
    refine (Finset.card_le_card himg_sub).trans (Finset.card_image_le.trans ?_)
    refine (Finset.card_le_card hvar_sub).trans ?_
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]

private lemma privatePoints_nonempty_of_gap {α : Type*} [DecidableEq α]
    {n k ℓ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {F ℰ : Finset (Finset α)} (hsub : ℰ ⊆ F)
    (hcard : ∀ E ∈ F, k ≤ E.card)
    (hinter : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ)
    (hgap : (2 ^ n - 2) * ℓ < k) (hℰcard : ℰ.card ≤ 2 ^ n - 1) :
    ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty := by
  intro E hE
  have hEF : E ∈ F := hsub hE
  have hEpos : 1 ≤ E.card := hk.trans (hcard E hEF)
  have h1 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using this
  have hℰm1 : ℰ.card - 1 ≤ 2 ^ n - 2 := by omega
  have hbad_card : (E ∩ (ℰ.erase E).biUnion id).card < E.card := by
    have hstep1 : E ∩ (ℰ.erase E).biUnion id = (ℰ.erase E).biUnion (fun E' ↦ E ∩ E') := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨hxE, E', hE', hxE'⟩ ↦ ⟨E', hE', hxE, hxE'⟩,
        fun ⟨E', hE', hxE, hxE'⟩ ↦ ⟨hxE, E', hE', hxE'⟩⟩
    rw [hstep1]
    calc ((ℰ.erase E).biUnion (fun E' ↦ E ∩ E')).card
        ≤ ∑ E' ∈ ℰ.erase E, (E ∩ E').card := Finset.card_biUnion_le
      _ ≤ ∑ _E' ∈ ℰ.erase E, ℓ := by
          refine Finset.sum_le_sum fun E' hE' ↦ hinter E hEF E' (hsub (Finset.mem_of_mem_erase hE'))
            (Finset.ne_of_mem_erase hE').symm
      _ = (ℰ.erase E).card * ℓ := by simp
      _ = (ℰ.card - 1) * ℓ := by rw [Finset.card_erase_of_mem hE]
      _ ≤ (2 ^ n - 2) * ℓ := Nat.mul_le_mul_right ℓ hℰm1
      _ < k := hgap
      _ ≤ E.card := hcard E hEF
  have hdiff := Finset.card_sdiff_add_card_inter E ((ℰ.erase E).biUnion id)
  rw [← privatePoints_def] at hdiff
  exact Finset.card_pos.mp (by omega)

private lemma g_wordSupport_nodup {α : Type*} [DecidableEq α] {n k ℓ m : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : m ≤ n) {F : Finset (Finset α)}
    (hcard : ∀ E ∈ F, k ≤ E.card)
    (hinter : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ)
    (hgap : (2 ^ n - 2) * ℓ < k)
    {f g : addIdempSemiring.Term (Fin m)} (hfg : SatisfiesEquation S7 f g)
    (σ : Fin m → NonemptyFinLang α) (l r : List α)
    (hsupp : ∀ u ∈ (f.realize σ).1,
      (FreeSemigroup.wrapList l u r).toList.Nodup ∧ (FreeSemigroup.wrapList l u r).vars ∈ F) :
    ∀ v₀ ∈ g.wordSupport, v₀.toList.Nodup := by
  have hvars_eq : f.varFinset = g.varFinset := S7.varFinset_eq_of_satisfiesEquation hfg
  have hvar_card : f.varFinset.card ≤ n :=
    (Finset.card_le_univ f.varFinset).trans (by simpa [Fintype.card_fin] using hm)
  have hpow_le : 2 ^ f.varFinset.card - 1 ≤ 2 ^ n - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hvar_card) 1
  let choice : Fin m → FreeSemigroup α := fun j ↦ (σ j).2.choose
  have hc : ∀ j, choice j ∈ (σ j).1 := fun j ↦ (σ j).2.choose_spec
  obtain ⟨_, hℰsub, hℰcard⟩ := vars_wrapList_lift_mem_of_choice hsupp choice hc
  let ℰ := f.wordSupport.image fun u₀ ↦
    (FreeSemigroup.wrapList l (FreeSemigroup.lift choice u₀) r).vars
  have hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty :=
    privatePoints_nonempty_of_gap hn hk hℰsub hcard hinter hgap (hℰcard.trans hpow_le)
  have hcount_le : ∀ i ∈ g.varFinset, ∀ v₀ ∈ g.wordSupport, v₀.toList.count i ≤ 1 := by
    intro i hi
    rcases Finset.mem_biUnion.mp (Term.varFinset_eq_biUnion_vars f ▸ hvars_eq ▸ hi) with
      ⟨uᵢ, huᵢ, hiu⟩
    let wᵢ := FreeSemigroup.wrapList l (FreeSemigroup.lift choice uᵢ) r
    have hwᵢ_nd : wᵢ.toList.Nodup := (hsupp _ (lift_mem_realize_lang f σ choice hc huᵢ)).1
    have hE₀ : wᵢ.vars ∈ ℰ := Finset.mem_image.mpr ⟨uᵢ, huᵢ, rfl⟩
    let z : α := (choice i).head
    have hz_ci : z ∈ (choice i).toList := by simp [z, FreeSemigroup.toList_def]
    have hz_lift : z ∈ (FreeSemigroup.lift choice uᵢ).toList :=
      List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hz_ci)
        (count_le_count_lift_of_mem choice (FreeSemigroup.mem_vars.mp hiu) z))
    have hzE₀ : z ∈ wᵢ.vars := by
      rw [FreeSemigroup.mem_vars, FreeSemigroup.toList_wrapList]; simp [hz_lift]
    let C : Finset α := l.toFinset ∪ r.toFinset
    have hCE₀ : C ⊆ wᵢ.vars := fun a ha ↦ by
      rw [vars_wrapList_eq]; simp only [C, Finset.mem_union] at ha ⊢; tauto
    have hzC : z ∉ C := fun hzC' ↦ by
      have hwcnt := List.nodup_iff_count_le_one.mp hwᵢ_nd z
      rw [FreeSemigroup.toList_wrapList, List.count_append, List.count_append] at hwcnt
      have hpos_lift : 1 ≤ (FreeSemigroup.lift choice uᵢ).toList.count z :=
        List.count_pos_iff.mpr hz_lift
      rcases Finset.mem_union.mp hzC' with hzl | hzr
      · have := List.count_pos_iff.mpr (List.mem_toFinset.mp hzl); omega
      · have := List.count_pos_iff.mpr (List.mem_toFinset.mp hzr); omega
    obtain ⟨Z, hZ, hzZ, hZC⟩ := exists_isExactTransversal_mem_disjoint hpriv hE₀ hzE₀ hzC hCE₀
    let v : α → S7 := fun x ↦ if x ∈ Z then S7.a else S7.one
    let ψ : Fin m → S7 := fun j ↦ FreeSemigroup.lift v (choice j)
    have hl_one : S7.evalMonomial (Multiset.ofList l) v = S7.one := by
      rw [S7.evalMonomial_def, S7.multiset_prod_eq_one_iff_forall]
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hxZ : x ∉ Z := Finset.disjoint_right.mp hZC
        (Finset.mem_union_left _ (List.mem_toFinset.mpr (Multiset.mem_coe.mp hx)))
      simp [v, hxZ]
    have hrr_one : S7.evalMonomial (Multiset.ofList r) v = S7.one := by
      rw [S7.evalMonomial_def, S7.multiset_prod_eq_one_iff_forall]
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hxZ : x ∉ Z := Finset.disjoint_right.mp hZC
        (Finset.mem_union_right _ (List.mem_toFinset.mpr (Multiset.mem_coe.mp hx)))
      simp [v, hxZ]
    have hfψ : f.realize ψ = S7.a := S7.realize_eq_a_of_all_a fun u₀ hu₀ ↦ by
      have hnd := (hsupp _ (lift_mem_realize_lang f σ choice hc hu₀)).1
      let w₀ := FreeSemigroup.wrapList l (FreeSemigroup.lift choice u₀) r
      have hprod_a : FreeSemigroup.lift v w₀ = S7.a := by
        rw [S7.lift_eq_finset_prod_of_nodup hnd]
        exact (S7.prod_ite_mem_eq_a_iff w₀.vars Z).mpr
          (hZ.2 w₀.vars (Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩))
      have hw₀_eq : FreeSemigroup.lift v w₀ = FreeSemigroup.lift ψ u₀ := by
        rw [← S7.evalMonomial_ofList, FreeSemigroup.toList_wrapList, ← Multiset.coe_add,
          ← Multiset.coe_add, S7.evalMonomial_add, S7.evalMonomial_add, hl_one, hrr_one,
          S7.one_mul, S7.mul_one, S7.evalMonomial_ofList, lift_lift_eq]
      exact hw₀_eq.symm.trans hprod_a
    have hgψ : g.realize ψ = S7.a := (hfg ψ).symm.trans hfψ
    have hψi : ψ i = S7.a := by
      have hli : FreeSemigroup.lift ψ uᵢ = S7.a := (S7.realize_eq_a_iff f ψ).mp hfψ uᵢ huᵢ
      have hne_inf : ψ i ≠ S7.infty :=
        ((S7.lift_eq_a_iff uᵢ ψ).mp hli).1 i (FreeSemigroup.mem_vars.mp hiu)
      have hne_one : ψ i ≠ S7.one := fun h1 ↦ by
        have hzi : v z = S7.one := (S7.lift_eq_one_iff (choice i) v).mp h1 z hz_ci
        simp [v, hzZ] at hzi
      cases hval : ψ i with
      | one => exact (hne_one hval).elim
      | a => rfl
      | infty => exact (hne_inf hval).elim
    intro v₀ hv₀
    by_contra h2
    have hginf := S7.realize_eq_infty_of_exists_two_var ⟨v₀, hv₀, i, by omega, hψi⟩
    rw [hgψ] at hginf
    exact S7.noConfusion hginf
  intro v₀ hv₀
  rw [List.nodup_iff_count_le_one]
  intro i
  by_cases hi : i ∈ g.varFinset
  · exact hcount_le i hi v₀ hv₀
  · have hni : i ∉ v₀.toList := fun h ↦ hi <| Term.varFinset_eq_biUnion_vars g ▸
      Finset.mem_biUnion.mpr ⟨v₀, hv₀, FreeSemigroup.mem_vars.mpr h⟩
    simp [List.count_eq_zero.mpr hni]

/-- **Single-replacement context lemma**: applying a single `S7`-identity `f ≈ g` in at most `n`
variables inside a word context `(l, r)` preserves support by `F` under the intersection condition
`(2^n - 2) * ℓ < k`. -/
theorem isSupportedBy_wrapList_of_satisfiesEquation {α : Type u} [DecidableEq α]
    {n k ℓ m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : m ≤ n)
    {F : Finset (Finset α)} (hcard : ∀ E ∈ F, k ≤ E.card)
    (hinter : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ)
    (hgap : (2 ^ n - 2) * ℓ < k)
    {f g : addIdempSemiring.Term (Fin m)} (hfg : SatisfiesEquation S7 f g)
    (σ : Fin m → NonemptyFinLang α) (l r : List α)
    (hsupp : ∀ u ∈ (f.realize σ).1,
      (FreeSemigroup.wrapList l u r).toList.Nodup ∧ (FreeSemigroup.wrapList l u r).vars ∈ F) :
    ∀ w ∈ (g.realize σ).1,
      (FreeSemigroup.wrapList l w r).toList.Nodup ∧ (FreeSemigroup.wrapList l w r).vars ∈ F := by
  have hvar_card : f.varFinset.card ≤ n :=
    (Finset.card_le_univ f.varFinset).trans (by simpa [Fintype.card_fin] using hm)
  have hpow_le : 2 ^ f.varFinset.card - 1 ≤ 2 ^ n - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hvar_card) 1
  have hg_nodup := g_wordSupport_nodup hn hk hm hcard hinter hgap hfg σ l r hsupp
  intro w hw
  obtain ⟨v₀, hv₀, choice, hc, rfl⟩ := mem_realize_lang_of_nodup g σ hg_nodup hw
  obtain ⟨hℰne, hℰsub, hℰcard⟩ := vars_wrapList_lift_mem_of_choice hsupp choice hc
  let ℰ := f.wordSupport.image fun u₀ ↦
    (FreeSemigroup.wrapList l (FreeSemigroup.lift choice u₀) r).vars
  have hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty :=
    privatePoints_nonempty_of_gap hn hk hℰsub hcard hinter hgap (hℰcard.trans hpow_le)
  have hw_in_ℰ : (FreeSemigroup.wrapList l (FreeSemigroup.lift choice v₀) r).toList.Nodup ∧
      (FreeSemigroup.wrapList l (FreeSemigroup.lift choice v₀) r).vars ∈ ℰ := by
    rw [← S7.lift_natLE_evalFamilyPoly_iff hℰne hpriv]
    intro v
    let gM : Fin m → Multiset α := fun j ↦ Multiset.ofList (choice j).toList
    let ψ : Fin m → S7 := fun j ↦ S7.evalMonomial (gM j) v
    let c : Multiset α := Multiset.ofList l + Multiset.ofList r
    have hm_wrap : ∀ u : FreeSemigroup (Fin m),
        FreeSemigroup.lift v (FreeSemigroup.wrapList l (FreeSemigroup.lift choice u) r) =
          S7.evalMonomial c v * FreeSemigroup.lift ψ u := fun u ↦ by
      rw [← S7.evalMonomial_ofList, FreeSemigroup.toList_wrapList, ← Multiset.coe_add,
        ← Multiset.coe_add, multiset_ofList_lift, add_assoc, add_comm (u.toList.map gM).sum,
        ← add_assoc, S7.evalMonomial_add, evalMonomial_list_sum_lift]
    rw [hm_wrap v₀]
    have hle_vg : natLE (FreeSemigroup.lift ψ v₀) (g.realize ψ) := by
      rw [realize_eq_finsetSum_wordSupport]
      exact natLE_finsetSum g.wordSupport_nonempty (FreeSemigroup.lift ψ) hv₀
    have hle_vf : natLE (FreeSemigroup.lift ψ v₀) (f.realize ψ) := (hfg ψ) ▸ hle_vg
    have hle_wrap : natLE (S7.evalMonomial c v * FreeSemigroup.lift ψ v₀)
        (S7.evalMonomial c v * f.realize ψ) := mul_natLE_mul_left _ hle_vf
    refine natLE_trans hle_wrap ?_
    rw [realize_eq_finsetSum_wordSupport, mul_finsetSum, finsetSum_natLE_iff]
    intro u₀ hu₀
    rw [← hm_wrap u₀]
    have hnd := (hsupp _ (lift_mem_realize_lang f σ choice hc hu₀)).1
    rw [S7.lift_eq_finset_prod_of_nodup hnd]
    exact S7.natLE_evalFamilyPoly_of_mem hℰne (Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩) v
  exact ⟨hw_in_ℰ.1, hℰsub hw_in_ℰ.2⟩

/-- `WordAbsorbCl` invariance under `finEquationsLe n (finEqTheory addIdempSemiring S7)`. -/
theorem isSupportedBy_of_wordAbsorbCl {α : Type u} [DecidableEq α] {n k ℓ : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) {F : Finset (Finset α)}
    (hcard : ∀ E ∈ F, k ≤ E.card)
    (hinter : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ)
    (hgap : (2 ^ n - 2) * ℓ < k)
    {E : Set addIdempSemiring.FinEquation}
    (hE : ∀ e ∈ E, SatisfiesEquation S7 e.2.1 e.2.2 ∧ e.1 ≤ n)
    {A : Set (FreeSemigroup α)} (hA : ∀ u ∈ A, u.toList.Nodup ∧ u.vars ∈ F)
    {w : FreeSemigroup α} (hw : w ∈ wordAbsorbCl E A) :
    w.toList.Nodup ∧ w.vars ∈ F := by
  induction hw with
  | base h => exact hA _ h
  | step_left he σ l r _ hw' ih =>
    have he' := hE _ he
    exact isSupportedBy_wrapList_of_satisfiesEquation hn hk he'.2 hcard hinter hgap
      he'.1.symm σ l r ih _ hw'
  | step_right he σ l r _ hw' ih =>
    have he' := hE _ he
    exact isSupportedBy_wrapList_of_satisfiesEquation hn hk he'.2 hcard hinter hgap
      he'.1 σ l r ih _ hw'

end Stability

/-! ### Stability under Equational Derivations from `Id_n(S7)` -/

namespace S7

/-- **Stability under bounded-variable `S7`-identities (`finEquationsLe`)**: if `p` is supported
by a finite family `F` satisfying `k ≤ |E|`, `|E ∩ E'| ≤ ℓ` (`E ≠ E'`), and
`(2^n - 2) * ℓ < k`, and `p ≈ q` is derivable from
`aiAxioms ∪ finEquationsLe n (finEqTheory addIdempSemiring S7)`, then `q` is also supported by `F`.
-/
theorem isSupportedBy_of_derives_idLe {α : Type u} [DecidableEq α] {n k ℓ : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) {F : Finset (Finset α)}
    (hcard : ∀ E ∈ F, k ≤ E.card)
    (hinter : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ)
    (hgap : (2 ^ n - 2) * ℓ < k) {p q : addIdempSemiring.Term α}
    (hp : IsSupportedBy F p)
    (hd : FirstOrder.Language.Derives
      ((aiAxioms : Set addIdempSemiring.FinEquation) ∪
        FirstOrder.Language.finEquationsLe n
          (FirstOrder.Language.finEqTheory addIdempSemiring S7)) p q) :
    IsSupportedBy F q := by
  let E : Set addIdempSemiring.FinEquation :=
    FirstOrder.Language.finEquationsLe n (FirstOrder.Language.finEqTheory addIdempSemiring S7)
  let c := wordAbsorbCongr (α := α) E
  let instAI : AddIdempSemiring c.Quotient := addIdempSemiringOfCongruence c
  have hcomp : @CompatibleAddIdempSemiring c.Quotient instAI.toAdd instAI.toMul _ :=
    compatible_addIdempSemiringOfCongruence c
  have hmod_ai : ∀ e ∈ (aiAxioms : Set addIdempSemiring.FinEquation),
      @SatisfiesEquation _ c.Quotient c.instStructureQuotient _ e.2.1 e.2.2 :=
    fun e he ↦ @satisfies_aiAxioms c.Quotient instAI c.instStructureQuotient hcomp e
      (Finset.mem_coe.mp he)
  have hmod_E : ∀ e ∈ E,
      @SatisfiesEquation _ c.Quotient c.instStructureQuotient _ e.2.1 e.2.2 := fun e he v ↦ by
    choose σ hσ using fun i ↦ c.quotMk_surjective (v i)
    have hv : c.quotMk ∘ σ = v := funext hσ
    rw [← hv, c.realize_term_quotMk, c.realize_term_quotMk, c.quotMk_eq_iff, wordAbsorbCongr_rel]
    refine Set.Subset.antisymm ?_ ?_
    · rw [← wordAbsorbCl_idem E ((e.2.2.realize σ).1 : Set (FreeSemigroup α))]
      exact wordAbsorbCl_mono fun u hu ↦ FreeSemigroup.wrapList_nil u ▸
        WordAbsorbCl.step_left he σ [] []
          (fun x hx ↦ by rw [FreeSemigroup.wrapList_nil]; exact WordAbsorbCl.base hx) hu
    · rw [← wordAbsorbCl_idem E ((e.2.1.realize σ).1 : Set (FreeSemigroup α))]
      exact wordAbsorbCl_mono fun u hu ↦ FreeSemigroup.wrapList_nil u ▸
        WordAbsorbCl.step_right he σ [] []
          (fun x hx ↦ by rw [FreeSemigroup.wrapList_nil]; exact WordAbsorbCl.base hx) hu
  have hsat := Derives.sound (M := c.Quotient)
    (fun e (he : e ∈ (aiAxioms : Set addIdempSemiring.FinEquation) ∪ E) ↦
      he.elim (hmod_ai e) (hmod_E e)) hd
  have hev := hsat (c.quotMk ∘ NonemptyFinLang.single)
  rw [c.realize_term_quotMk, c.realize_term_quotMk, c.quotMk_eq_iff, wordAbsorbCongr_rel,
    Term.realize_nonemptyFinLang_single, Term.realize_nonemptyFinLang_single] at hev
  intro w hw
  have hwcl : w ∈ wordAbsorbCl E (p.wordSupport : Set (FreeSemigroup α)) :=
    hev ▸ subset_wordAbsorbCl E _ hw
  exact isSupportedBy_of_wordAbsorbCl hn hk hcard hinter hgap
    (fun e he ↦ ⟨mem_finEqTheory_iff.mp (mem_finEquationsLe_iff.mp he).1,
      (mem_finEquationsLe_iff.mp he).2⟩) hp hwcl

private lemma term_subst_var {α : Type*} (t : addIdempSemiring.Term α) :
    t.subst Term.var = t := by
  induction t using term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma term_subst_relabel {α β γ : Type*} (t : addIdempSemiring.Term α)
    (f : α → β) (σ : β → addIdempSemiring.Term γ) :
    (t.relabel f).subst σ = t.subst (σ ∘ f) := by
  induction t using term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma term_subst_congr_varFinset {α β : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) {σ₁ σ₂ : α → addIdempSemiring.Term β}
    (h : ∀ x ∈ t.varFinset, σ₁ x = σ₂ x) :
    t.subst σ₁ = t.subst σ₂ := by
  induction t using term_ind with
  | var a => exact h a (by simp)
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [subst_addTerm]
    exact congrArg₂ addTerm (ih₁ fun x hx ↦ h x (by simp [hx]))
      (ih₂ fun x hx ↦ h x (by simp [hx]))
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [subst_mulTerm]
    exact congrArg₂ mulTerm (ih₁ fun x hx ↦ h x (by simp [hx]))
      (ih₂ fun x hx ↦ h x (by simp [hx]))

/-- **Stability under bounded-variable `S7`-identities (`finEquationsVarCardLe`)**: if `p` is
supported by `F` satisfying `(2^n - 2) * ℓ < k` and `p ≈ q` is derivable from `aiAxioms` together
with all `S7`-identities whose two sides together involve at most `n` distinct variables, then `q`
is also supported by `F`. -/
theorem isSupportedBy_of_derives_varCardLe {α : Type u} [DecidableEq α] {n k ℓ : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) {F : Finset (Finset α)}
    (hcard : ∀ E ∈ F, k ≤ E.card)
    (hinter : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ)
    (hgap : (2 ^ n - 2) * ℓ < k) {p q : addIdempSemiring.Term α}
    (hp : IsSupportedBy F p)
    (hd : FirstOrder.Language.Derives
      ((aiAxioms : Set addIdempSemiring.FinEquation) ∪
        finEquationsVarCardLe n
          (FirstOrder.Language.finEqTheory addIdempSemiring S7)) p q) :
    IsSupportedBy F q := by
  let E₁ : Set addIdempSemiring.FinEquation :=
    (aiAxioms : Set addIdempSemiring.FinEquation) ∪
      FirstOrder.Language.finEquationsLe n
        (FirstOrder.Language.finEqTheory addIdempSemiring S7)
  have hd₁ : FirstOrder.Language.Derives E₁ p q := by
    refine hd.cut fun e he ↦ ?_
    rcases he with hai | ⟨heS7, hcard_le⟩
    · exact Derives.of_mem_self (Or.inl hai)
    · let S : Finset (Fin e.1) := e.2.1.varFinset ∪ e.2.2.varFinset
      have hSne : S.Nonempty := (varFinset_nonempty e.2.1).mono Finset.subset_union_left
      let i₀ : Fin S.card := ⟨0, Finset.card_pos.mpr hSne⟩
      let eqv := S.equivFin
      let φ : Fin e.1 → Fin S.card := fun i ↦ if hi : i ∈ S then eqv ⟨i, hi⟩ else i₀
      let ψ : Fin S.card → Fin e.1 := fun j ↦ (eqv.symm j).1
      have hψφ : ∀ i ∈ S, ψ (φ i) = i := fun i hi ↦ by
        simp only [φ, ψ, dite_eq_left hi, Equiv.symm_apply_apply]
      let e' : addIdempSemiring.FinEquation := ⟨S.card, e.2.1.relabel φ, e.2.2.relabel φ⟩
      have he'_mem : e' ∈ E₁ := Or.inr
        ⟨mem_finEqTheory_iff.mpr ((mem_finEqTheory_iff.mp heS7).relabel φ), hcard_le⟩
      have hder' := Derives.of_mem he'_mem (Term.var ∘ ψ)
      have hlhs : (e.2.1.relabel φ).subst (Term.var ∘ ψ) = e.2.1 := by
        rw [term_subst_relabel, term_subst_congr_varFinset e.2.1 (σ₂ := Term.var) fun i hi ↦ ?_,
          term_subst_var]
        exact congrArg Term.var (hψφ i (Finset.mem_union_left _ hi))
      have hrhs : (e.2.2.relabel φ).subst (Term.var ∘ ψ) = e.2.2 := by
        rw [term_subst_relabel, term_subst_congr_varFinset e.2.2 (σ₂ := Term.var) fun i hi ↦ ?_,
          term_subst_var]
        exact congrArg Term.var (hψφ i (Finset.mem_union_right _ hi))
      rwa [hlhs, hrhs] at hder'
  exact isSupportedBy_of_derives_idLe hn hk hcard hinter hgap hp hd₁

end S7

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete two-member disjoint family `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def fin4PairFamily : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}

/-- Definitional unfolding of `fin4PairFamily`. -/
theorem fin4PairFamily_def :
    fin4PairFamily = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := rfl

@[simp, grind =] theorem mem_fin4PairFamily_iff {E : Finset (Fin 4)} :
    E ∈ fin4PairFamily ↔ E = {0, 1} ∨ E = {2, 3} := by simp [fin4PairFamily_def]

private lemma fin4Pair_disjoint : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h

/-- Concrete non-vacuity witness on `Fin 4`: `fin4PairFamily = {{0, 1}, {2, 3}}` satisfies all
hypotheses of `S7.isSupportedBy_of_derives_idLe` with `n = 2, k = 2, ℓ = 0`, and deriving
`x₁ * x₀ + x₂ * x₃` from `x₀ * x₁ + x₂ * x₃` via the 2-variable `S7`-identity `x * y ≈ y * x`
preserves `IsSupportedBy`. -/
theorem witness_fin4_isSupportedBy_derives :
    let p : addIdempSemiring.Term (Fin 4) :=
      addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 2) (.var 3))
    let q : addIdempSemiring.Term (Fin 4) :=
      addTerm (mulTerm (.var 1) (.var 0)) (mulTerm (.var 2) (.var 3))
    1 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ fin4PairFamily.Nonempty ∧
      (∀ E ∈ fin4PairFamily, 2 ≤ E.card) ∧
      (∀ E ∈ fin4PairFamily, ∀ E' ∈ fin4PairFamily, E ≠ E' → (E ∩ E').card ≤ 0) ∧
      (2 ^ 2 - 2) * 0 < 2 ∧
      IsSupportedBy fin4PairFamily p ∧
      FirstOrder.Language.Derives
        ((aiAxioms : Set addIdempSemiring.FinEquation) ∪
          FirstOrder.Language.finEquationsLe 2
            (FirstOrder.Language.finEqTheory addIdempSemiring S7)) p q ∧
      IsSupportedBy fin4PairFamily q := by
  intro p q
  have hn : 1 ≤ (2 : ℕ) := by omega
  have hk : 1 ≤ (2 : ℕ) := by omega
  have hF : fin4PairFamily.Nonempty := ⟨{0, 1}, by simp [fin4PairFamily_def]⟩
  have hcard : ∀ E ∈ fin4PairFamily, 2 ≤ E.card := by
    intro E hE
    rcases mem_fin4PairFamily_iff.mp hE with rfl | rfl <;> simp
  have hinter : ∀ E ∈ fin4PairFamily, ∀ E' ∈ fin4PairFamily, E ≠ E' → (E ∩ E').card ≤ 0 := by
    intro E hE E' hE' hne
    rcases mem_fin4PairFamily_iff.mp hE with rfl | rfl <;>
      rcases mem_fin4PairFamily_iff.mp hE' with rfl | rfl
    · exact (hne rfl).elim
    · rw [Finset.disjoint_iff_inter_eq_empty.mp fin4Pair_disjoint]; simp
    · rw [Finset.disjoint_iff_inter_eq_empty.mp fin4Pair_disjoint.symm]; simp
    · exact (hne rfl).elim
  have hgap : (2 ^ 2 - 2) * 0 < 2 := by omega
  have hp : IsSupportedBy fin4PairFamily p := fun u hu ↦ by
    simp only [p, Term.wordSupport_addTerm, Term.wordSupport_mulTerm, Term.wordSupport_var,
      Finset.mem_union, mem_mulFinset, Finset.mem_singleton] at hu
    rcases hu with ⟨a, rfl, b, rfl, rfl⟩ | ⟨a, rfl, b, rfl, rfl⟩ <;>
      exact ⟨by simp [FreeSemigroup.toList_mul],
        by simp [FreeSemigroup.vars_mul, fin4PairFamily_def]⟩
  have he_comm : (⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩ :
      addIdempSemiring.FinEquation) ∈
      FirstOrder.Language.finEquationsLe 2
        (FirstOrder.Language.finEqTheory addIdempSemiring S7) :=
    ⟨mem_finEqTheory_iff.mpr fun _ ↦ mul_comm _ _, le_refl 2⟩
  have hd : FirstOrder.Language.Derives
      ((aiAxioms : Set addIdempSemiring.FinEquation) ∪
        FirstOrder.Language.finEquationsLe 2
          (FirstOrder.Language.finEqTheory addIdempSemiring S7)) p q := by
    refine derives_addTerm ?_ (Derives.refl _)
    let σ : Fin 2 → addIdempSemiring.Term (Fin 4) := fun i ↦ if i = 0 then .var 0 else .var 1
    simpa [σ] using Derives.of_mem (E := (aiAxioms : Set addIdempSemiring.FinEquation) ∪
      FirstOrder.Language.finEquationsLe 2 (FirstOrder.Language.finEqTheory addIdempSemiring S7))
      (Or.inr he_comm) σ
  exact ⟨hn, hk, hF, hcard, hinter, hgap, hp, hd,
    S7.isSupportedBy_of_derives_idLe hn hk hcard hinter hgap hp hd⟩

/-- Negative witness for `IsSupportedBy`: `x₀ * x₀ + x₂ * x₃` is not supported by
`fin4PairFamily` because `x₀ * x₀` is nonlinear. -/
theorem exists_not_isSupportedBy_fin4 :
    ∃ (p : addIdempSemiring.Term (Fin 4)), ¬ IsSupportedBy fin4PairFamily p := by
  refine ⟨addTerm (mulTerm (.var 0) (.var 0)) (mulTerm (.var 2) (.var 3)), fun h ↦ ?_⟩
  have hnd := (h (FreeSemigroup.of 0 * FreeSemigroup.of 0) (by simp [mem_mulFinset])).1
  simp [FreeSemigroup.toList_mul] at hnd

end Witnesses

end Papers.arxiv_2610_13980
