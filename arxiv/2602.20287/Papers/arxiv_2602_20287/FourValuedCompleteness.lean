module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Roque Freire, Manuel António
   Martins, "Regular non-normal modal classicalities", arXiv:2602.20287,
   https://arxiv.org/abs/2602.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20287.FourValuedDefs
public import Mathlib.Order.Zorn

/-!
# Soundness and Completeness of the $4^\circ$-Valued Boolean Logic

This module establishes the algebraic soundness and completeness of the Hilbert-style proof
calculus $\mathcal{B}_4^\circ$ with respect to ultrafilter semantics over four-element
$B^\circ$-algebras under standard Lean axioms.

We first prove algebraic soundness: every theorem of $\mathcal{B}_4^\circ$ evaluates to $\top$
under every variable assignment into any four-element Boolean algebra, so syntactic consequence
`B4Proves` entails local semantic consequence `SemEntails` for every ultrafilter $U$. For
completeness, we prove syntactic closure properties of maximally consistent
$\mathcal{B}_4^\circ$-extensions, establish the Lindenbaum extension lemma via Zorn's lemma,
construct the canonical four-valued valuation associated with a maximally consistent set and an
intermediate Boolean element $a$, and prove the conservation-of-values lemma characterizing all
four truth values $\{\top, \bot, a, aᶜ\}$ syntactically by membership of $\varphi$ and
$\circ \varphi$. Combining soundness and canonical-valuation refutation yields the strong
soundness and completeness equivalence `SemEntails U Γ φ ↔ B4Proves Γ φ`, together with concrete
intended-domain witnesses on `Bool × Bool`.

## Main declarations

- `Papers.arxiv_2602_20287.IsB4Theorem.eval_eq_top`,
  `Papers.arxiv_2602_20287.IsB4Theorem.validInBallAlgebra`,
  `Papers.arxiv_2602_20287.B4Proves.semEntails`: algebraic soundness of $\mathcal{B}_4^\circ$.
- `Papers.arxiv_2602_20287.isB4Consistent_insert_neg_of_not_b4Proves`,
  `Papers.arxiv_2602_20287.IsMaxB4Extension.mem_or_neg_mem`,
  `Papers.arxiv_2602_20287.exists_isMaxB4Extension`: consistency of refutation extensions,
  completeness of maximally consistent sets, and the Lindenbaum extension lemma.
- `Papers.arxiv_2602_20287.canonicalB4Valuation`,
  `Papers.arxiv_2602_20287.eval_eq_of_isMaxB4Extension`: canonical valuation into
  $\{\top, \bot, a, aᶜ\}$ and syntactic conservation of all four truth values.
- `Papers.arxiv_2602_20287.b4Proves_iff_semEntails`,
  `Papers.arxiv_2602_20287.semEntails_iff_b4Proves`,
  `Papers.arxiv_2602_20287.validInBallAlgebra_iff_isB4Theorem`: soundness and completeness of
  $\mathcal{B}_4^\circ$ over any four-element Boolean algebra and ultrafilter.
- `Papers.arxiv_2602_20287.boolPairUltrafilter`,
  `Papers.arxiv_2602_20287.instIsUltrafilterBoolPair`,
  `Papers.arxiv_2602_20287.semEntails_boolPair_iff_b4Proves`,
  `Papers.arxiv_2602_20287.not_b4Proves_var_ball`,
  `Papers.arxiv_2602_20287.isB4Theorem_ball_em`: concrete four-valued Boolean specialization on
  `Bool × Bool` and non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Subsection 2.1
  `\label{4-boolean}`, lines 182–259):
  - Theorem 2.1 (`\label{sound-complete-10-classic}`, lines 182–185, proof lines 253–258):
    `IsB4Theorem.eval_eq_top`, `IsB4Theorem.validInBallAlgebra`, `B4Proves.semEntails`,
    `b4Proves_iff_semEntails`, `semEntails_iff_b4Proves`, `validInBallAlgebra_iff_isB4Theorem`.
  - Lemma 2.1 (lines 203–209) and Lindenbaum extension:
    `isB4Consistent_insert_neg_of_not_b4Proves`, `IsMaxB4Extension.mem_or_neg_mem`,
    `IsMaxB4Extension.notMem_iff_neg_mem`, `exists_isMaxB4Extension`.
  - Definition 2.5 (lines 211–219): `canonicalB4Valuation`.
  - Lemma 2.2 (`\label{conservation-values-10-classical}`, lines 221–251):
    `eval_eq_of_isMaxB4Extension`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_20287

universe u v

/-! ### Algebraic soundness of $\mathcal{B}_4^\circ$ -/

section Soundness

variable {Var : Type u} {B : Type v} [BooleanAlgebra B] [Fintype B]

private lemma exists_four_elem_decomp (hcard : Fintype.card B = 4) :
    ∃ a : B, a ≠ ⊤ ∧ a ≠ ⊥ ∧ ∀ x : B, x = ⊤ ∨ x = ⊥ ∨ x = a ∨ x = aᶜ := by
  classical
  have hsub : ({⊤, ⊥} : Finset B).card ≤ 2 := Finset.card_le_two
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({⊤, ⊥} : Finset B)) (t := Finset.univ)
    (by rw [Finset.card_univ, hcard]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have hUy : (Order.PFilter.principal y).IsUltrafilter :=
    isUltrafilter_principal_of_card_eq_four hcard hy.1 hy.2
  obtain ⟨a, -, ha_top, ha_bot, hexh, -⟩ :=
    exists_ultrafilter_atom_of_card_eq_four hcard (Order.PFilter.principal y)
  exact ⟨a, ha_top, ha_bot, hexh⟩

private lemma eval_eq_top_of_forall_ultrafilter (hcard : Fintype.card B = 4)
    {a : B} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) {v₀ : Var → B} {θ : BallFormula Var}
    (hU : ∀ (U : Order.PFilter B), U.IsUltrafilter → SatisfiesVal U v₀ θ) :
    θ.eval v₀ = ⊤ := by
  have hU₁ : (Order.PFilter.principal a).IsUltrafilter :=
    isUltrafilter_principal_of_card_eq_four hcard ha_top ha_bot
  have hU₂ : (Order.PFilter.principal aᶜ).IsUltrafilter :=
    isUltrafilter_principal_of_card_eq_four hcard
      (compl_eq_top.not.mpr ha_bot) (compl_eq_bot.not.mpr ha_top)
  have hle₁ : a ≤ θ.eval v₀ :=
    Order.PFilter.mem_principal.mp (satisfiesVal_iff.mp (hU _ hU₁))
  have hle₂ : aᶜ ≤ θ.eval v₀ :=
    Order.PFilter.mem_principal.mp (satisfiesVal_iff.mp (hU _ hU₂))
  exact eq_top_iff.mpr (sup_compl_eq_top (x := a) ▸ sup_le hle₁ hle₂)

/-- Every theorem of $\mathcal{B}_4^\circ$ evaluates to $\top$ under every variable assignment
into any four-element Boolean algebra $B$. -/
theorem IsB4Theorem.eval_eq_top (hcard : Fintype.card B = 4) {φ : BallFormula Var}
    (h : IsB4Theorem φ) (v₀ : Var → B) :
    φ.eval v₀ = ⊤ := by
  obtain ⟨a, ha_top, ha_bot, hexh⟩ := exists_four_elem_decomp hcard
  have hb_ball : ballOp a = ⊥ := ballOp_of_ne ha_top ha_bot
  have hbc_ball : ballOp aᶜ = ⊥ :=
    ballOp_of_ne (compl_eq_top.not.mpr ha_bot) (compl_eq_bot.not.mpr ha_top)
  have hcl : ∀ {θ : BallFormula Var} {v : Var → B},
      (∀ (U : Order.PFilter B) [U.IsUltrafilter], SatisfiesVal U v θ) → θ.eval v = ⊤ :=
    fun hsat ↦ eval_eq_top_of_forall_ultrafilter hcard ha_top ha_bot fun U hU ↦ @hsat U hU
  induction h with
  | axK _ _ | axS _ _ _ => exact hcl fun U _ ↦ by simp only [satisfiesVal_imp]; tauto
  | andElimLeft _ _ | andElimRight _ _ | andIntro _ _ =>
    exact hcl fun U _ ↦ by simp only [satisfiesVal_imp, satisfiesVal_and]; tauto
  | orIntroLeft _ _ | orIntroRight _ _ | orElim _ _ _ =>
    exact hcl fun U _ ↦ by simp only [satisfiesVal_imp, satisfiesVal_or]; tauto
  | dne _ | reductio _ _ | exFalso _ _ =>
    exact hcl fun U _ ↦ by simp only [satisfiesVal_imp, satisfiesVal_neg]; tauto
  | em _ => exact hcl fun U _ ↦ by simp only [satisfiesVal_or, satisfiesVal_neg]; tauto
  | doubleBall _ => simp
  | ballNeg α | negBall α =>
    rcases hexh (α.eval v₀) with h1 | h1 | h1 | h1 <;> simp [h1, hb_ball, hbc_ball]
  | ballFactorAnd α β | ballFactorOr α β | affirmBall α β | negateBall α β | notBall α β
  | twoNotBall1 α β | twoNotBall2 α β | ballConj α β | oppositeValue α β =>
    rcases hexh (α.eval v₀) with h1 | h1 | h1 | h1 <;>
      rcases hexh (β.eval v₀) with h2 | h2 | h2 | h2 <;> simp [h1, h2, hb_ball, hbc_ball]
  | mp _ _ ih₁ ih₂ => simpa [ih₂] using ih₁
  | introBall _ ih => simp [ih]

/-- Every theorem of $\mathcal{B}_4^\circ$ is valid in $(B, U)$ for any four-element Boolean
algebra $B$ and order filter $U$ on $B$. -/
theorem IsB4Theorem.validInBallAlgebra (hcard : Fintype.card B = 4) (U : Order.PFilter B)
    {φ : BallFormula Var} (h : IsB4Theorem φ) :
    ValidInBallAlgebra U φ := by
  rw [validInBallAlgebra_iff]
  intro v₀
  rw [h.eval_eq_top hcard v₀]
  exact U.top_mem

/-- Soundness of $\mathcal{B}_4^\circ$-derivations: if
$\Gamma \vdash_{\mathcal{B}_4^\circ} \varphi$, then $\Gamma \vDash_B^U \varphi$ for every
four-element Boolean algebra $B$ and ultrafilter $U$ on $B$. -/
theorem B4Proves.semEntails (hcard : Fintype.card B = 4) (U : Order.PFilter B) [U.IsUltrafilter]
    {Γ : Set (BallFormula Var)} {φ : BallFormula Var} (h : B4Proves Γ φ) :
    SemEntails U Γ φ := by
  rw [semEntails_iff]
  intro v₀ hv
  induction h with
  | hyp hm => exact hv _ hm
  | thm ht =>
    rw [ht.eval_eq_top hcard v₀]
    exact U.top_mem
  | mp _ _ ih₁ ih₂ =>
    have h₁ := satisfiesVal_iff.mpr ih₁
    exact satisfiesVal_iff.mp ((satisfiesVal_imp U).mp h₁ (satisfiesVal_iff.mpr ih₂))

end Soundness

/-! ### Consistent sets, maximally consistent extensions, and Lindenbaum's lemma -/

section MaximalConsistency

variable {Var : Type u}

/-- If $\varphi$ is not derivable from $S$ in $\mathcal{B}_4^\circ$, then
$S \cup \{\neg \varphi\}$ is $\mathcal{B}_4^\circ$-consistent. -/
theorem isB4Consistent_insert_neg_of_not_b4Proves {S : Set (BallFormula Var)}
    {φ : BallFormula Var} (hnot : ¬ B4Proves S φ) :
    IsB4Consistent (insert φ.neg S) :=
  isB4Consistent_iff.mpr ⟨φ, fun h ↦ hnot (.by_contra h (.hyp (Set.mem_insert _ _)))⟩

/-- Every maximally consistent $\mathcal{B}_4^\circ$-extension $\Gamma$ is negation-complete: for
every formula $\varphi$, either $\varphi \in \Gamma$ or $\neg \varphi \in \Gamma$. -/
theorem IsMaxB4Extension.mem_or_neg_mem {S Γ : Set (BallFormula Var)}
    (hΓ : IsMaxB4Extension S Γ) (φ : BallFormula Var) :
    φ ∈ Γ ∨ φ.neg ∈ Γ := by
  by_cases hφ : φ ∈ Γ
  · exact Or.inl hφ
  · right
    have hnot : ¬ B4Proves Γ φ := fun hp ↦ hφ (hΓ.closed hp)
    have hcons : IsB4Consistent (insert φ.neg Γ) :=
      isB4Consistent_insert_neg_of_not_b4Proves hnot
    have heq : Γ = insert φ.neg Γ := hΓ.maximal (Set.subset_insert φ.neg Γ) hcons
    exact heq ▸ Set.mem_insert φ.neg Γ

/-- In a maximally consistent $\mathcal{B}_4^\circ$-extension $\Gamma$, non-membership of
$\varphi$ is equivalent to membership of $\neg \varphi$. -/
theorem IsMaxB4Extension.notMem_iff_neg_mem {S Γ : Set (BallFormula Var)}
    (hΓ : IsMaxB4Extension S Γ) {φ : BallFormula Var} :
    φ ∉ Γ ↔ φ.neg ∈ Γ := by
  refine ⟨fun hnot ↦ (hΓ.mem_or_neg_mem φ).resolve_left hnot, fun hneg hpos ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := isB4Consistent_iff.mp hΓ.consistent
  exact hψ (.ex_falso (.hyp hpos) (.hyp hneg) ψ)

/-- Every theorem of $\mathcal{B}_4^\circ$ belongs to every maximally consistent
$\mathcal{B}_4^\circ$-extension. -/
theorem IsMaxB4Extension.thm_mem {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {φ : BallFormula Var} (hφ : IsB4Theorem φ) :
    φ ∈ Γ :=
  hΓ.closed (.thm hφ)

/-- Conjunction membership in a maximally consistent $\mathcal{B}_4^\circ$-extension. -/
theorem IsMaxB4Extension.and_mem_iff {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {φ ψ : BallFormula Var} :
    φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun h ↦ ⟨hΓ.closed (.and_left (.hyp h)), hΓ.closed (.and_right (.hyp h))⟩,
   fun ⟨h₁, h₂⟩ ↦ hΓ.closed (.and_intro (.hyp h₁) (.hyp h₂))⟩

/-- Disjunction membership in a maximally consistent $\mathcal{B}_4^\circ$-extension. -/
theorem IsMaxB4Extension.or_mem_iff {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {φ ψ : BallFormula Var} :
    φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  refine ⟨fun hor ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have hneg₁ : φ.neg ∈ Γ := hΓ.notMem_iff_neg_mem.mp hnot.1
    have hneg₂ : ψ.neg ∈ Γ := hΓ.notMem_iff_neg_mem.mp hnot.2
    obtain ⟨χ, hχ⟩ := isB4Consistent_iff.mp hΓ.consistent
    refine hχ (B4Proves.or_elim (.hyp hor) ?_ ?_)
    · exact .ex_falso (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ hneg₁)) χ
    · exact .ex_falso (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ hneg₂)) χ
  · rintro (h | h)
    · exact hΓ.closed (.or_inl (.hyp h))
    · exact hΓ.closed (.or_inr (.hyp h))

/-- Implication membership in a maximally consistent $\mathcal{B}_4^\circ$-extension. -/
theorem IsMaxB4Extension.imp_mem_iff {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {φ ψ : BallFormula Var} :
    φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  classical
  rw [BallFormula.imp_def, hΓ.or_mem_iff, ← hΓ.notMem_iff_neg_mem, imp_iff_not_or]

/-- Biconditional membership in a maximally consistent $\mathcal{B}_4^\circ$-extension. -/
theorem IsMaxB4Extension.iff_mem_iff {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {φ ψ : BallFormula Var} :
    φ.iff ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [BallFormula.iff_def, hΓ.and_mem_iff, hΓ.imp_mem_iff, hΓ.imp_mem_iff]
  tauto

private lemma exists_mem_chain_of_finset_subset_sUnion
    {c : Set (Set (BallFormula Var))} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (Δ : Finset (BallFormula Var)) (hΔ : (Δ : Set (BallFormula Var)) ⊆ ⋃₀ c) :
    ∃ Λ ∈ c, (Δ : Set (BallFormula Var)) ⊆ Λ := by
  classical
  induction Δ using Finset.induction_on with
  | empty =>
    obtain ⟨Λ₀, hΛ₀⟩ := hne
    exact ⟨Λ₀, hΛ₀, by simp⟩
  | @insert ψ Δ _ ih =>
    have hψ : ψ ∈ ⋃₀ c := hΔ (by simp)
    obtain ⟨Λ₁, hΛ₁, hψ₁⟩ := Set.mem_sUnion.mp hψ
    have hΔ' : (Δ : Set (BallFormula Var)) ⊆ ⋃₀ c :=
      Set.Subset.trans (by simp) hΔ
    obtain ⟨Λ₂, hΛ₂, hsub₂⟩ := ih hΔ'
    rcases hc.total hΛ₁ hΛ₂ with h12 | h21
    · refine ⟨Λ₂, hΛ₂, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨h12 hψ₁, hsub₂⟩
    · refine ⟨Λ₁, hΛ₁, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hψ₁, Set.Subset.trans hsub₂ h21⟩

/-- Lindenbaum's lemma for $\mathcal{B}_4^\circ$: every $\mathcal{B}_4^\circ$-consistent set $S$
can be extended to a maximally consistent $\mathcal{B}_4^\circ$-extension $\Gamma$. -/
theorem exists_isMaxB4Extension {S : Set (BallFormula Var)} (hS : IsB4Consistent S) :
    ∃ Γ : Set (BallFormula Var), IsMaxB4Extension S Γ := by
  obtain ⟨φ₀, -⟩ := isB4Consistent_iff.mp hS
  let 𝒞 : Set (Set (BallFormula Var)) := {Λ | S ⊆ Λ ∧ IsB4Consistent Λ}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒞, ∀ Λ ∈ c, Λ ⊆ ub := by
    intro c hc_sub hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Λ hΛ ↦ Set.subset_sUnion_of_mem hΛ⟩
    · obtain ⟨Λ₀, hΛ₀⟩ := hne
      exact Set.Subset.trans (hc_sub hΛ₀).1 (Set.subset_sUnion_of_mem hΛ₀)
    · rw [isB4Consistent_iff]
      by_contra hall
      push Not at hall
      obtain ⟨Δ, hΔ_sub, hΔ_prov⟩ := b4Proves_iff_exists_finset.mp (hall (φ₀.and φ₀.neg))
      obtain ⟨Λ, hΛ, hΔΛ⟩ := exists_mem_chain_of_finset_subset_sUnion hc hne Δ hΔ_sub
      have hboth : B4Proves Λ (φ₀.and φ₀.neg) := hΔ_prov.mono hΔΛ
      obtain ⟨χ, hχ⟩ := isB4Consistent_iff.mp (hc_sub hΛ).2
      exact hχ (.ex_falso (.and_left hboth) (.and_right hboth) χ)
  obtain ⟨Γ, hSΓ, hmax⟩ := zorn_subset_nonempty 𝒞 hchain S ⟨Set.Subset.rfl, hS⟩
  have hΓ_cons : IsB4Consistent Γ := hmax.prop.2
  have hmaximal : ∀ {Λ : Set (BallFormula Var)}, Γ ⊆ Λ → IsB4Consistent Λ → Γ = Λ := by
    intro Λ hΓΛ hΛ_cons
    exact Set.Subset.antisymm hΓΛ (hmax.le_of_ge ⟨Set.Subset.trans hSΓ hΓΛ, hΛ_cons⟩ hΓΛ)
  refine ⟨Γ, hSΓ, hΓ_cons, fun {φ} hprov ↦ ?_, hmaximal⟩
  obtain ⟨χ, hχ⟩ := isB4Consistent_iff.mp hΓ_cons
  have hcons_ins : IsB4Consistent (insert φ Γ) :=
    isB4Consistent_iff.mpr ⟨χ, fun h ↦ hχ (hprov.cut h)⟩
  have heq : Γ = insert φ Γ := hmaximal (Set.subset_insert φ Γ) hcons_ins
  exact heq ▸ Set.mem_insert φ Γ

end MaximalConsistency

/-! ### Canonical valuation and syntactic conservation of truth values -/

section CanonicalValuation

variable {Var : Type u} {B : Type v} [BooleanAlgebra B]

/-- Canonical variable assignment associated with an element $a : B$ and a formula set $\Gamma$,
mapping a propositional variable $p$ to $\top$, $\bot$, $a$, or $aᶜ$ according to membership of
$p$ and $\circ p$ in $\Gamma$. -/
noncomputable def canonicalB4Valuation (a : B) (Γ : Set (BallFormula Var)) (p : Var) : B := by
  classical exact
    if BallFormula.var p ∈ Γ then (if (BallFormula.var p).ball ∈ Γ then ⊤ else a)
    else (if (BallFormula.var p).ball ∈ Γ then ⊥ else aᶜ)

/-- Value of `canonicalB4Valuation` when both $p \in \Gamma$ and $\circ p \in \Gamma$. -/
theorem canonicalB4Valuation_eq_top {a : B} {Γ : Set (BallFormula Var)} {p : Var}
    (hp : BallFormula.var p ∈ Γ) (hb : (BallFormula.var p).ball ∈ Γ) :
    canonicalB4Valuation a Γ p = ⊤ := by
  classical simp [canonicalB4Valuation, hp, hb]

/-- Value of `canonicalB4Valuation` when $p \notin \Gamma$ and $\circ p \in \Gamma$. -/
theorem canonicalB4Valuation_eq_bot {a : B} {Γ : Set (BallFormula Var)} {p : Var}
    (hp : BallFormula.var p ∉ Γ) (hb : (BallFormula.var p).ball ∈ Γ) :
    canonicalB4Valuation a Γ p = ⊥ := by
  classical simp [canonicalB4Valuation, hp, hb]

/-- Value of `canonicalB4Valuation` when $p \in \Gamma$ and $\circ p \notin \Gamma$. -/
theorem canonicalB4Valuation_eq_atom {a : B} {Γ : Set (BallFormula Var)} {p : Var}
    (hp : BallFormula.var p ∈ Γ) (hb : (BallFormula.var p).ball ∉ Γ) :
    canonicalB4Valuation a Γ p = a := by
  classical simp [canonicalB4Valuation, hp, hb]

/-- Value of `canonicalB4Valuation` when $p \notin \Gamma$ and $\circ p \notin \Gamma$. -/
theorem canonicalB4Valuation_eq_compl {a : B} {Γ : Set (BallFormula Var)} {p : Var}
    (hp : BallFormula.var p ∉ Γ) (hb : (BallFormula.var p).ball ∉ Γ) :
    canonicalB4Valuation a Γ p = aᶜ := by
  classical simp [canonicalB4Valuation, hp, hb]

private lemma isB4Theorem_and_comm (α β : BallFormula Var) :
    IsB4Theorem ((α.and β).iff (β.and α)) := by
  rw [← b4Proves_empty_iff]
  exact .iff_intro
    (.and_intro (.and_right (.hyp (Set.mem_insert _ _))) (.and_left (.hyp (Set.mem_insert _ _))))
    (.and_intro (.and_right (.hyp (Set.mem_insert _ _))) (.and_left (.hyp (Set.mem_insert _ _))))

private lemma isB4Theorem_or_comm (α β : BallFormula Var) :
    IsB4Theorem ((α.or β).iff (β.or α)) := by
  rw [← b4Proves_empty_iff]
  exact .iff_intro
    (.or_elim (.hyp (Set.mem_insert _ _))
      (.or_inr (.hyp (Set.mem_insert _ _))) (.or_inl (.hyp (Set.mem_insert _ _))))
    (.or_elim (.hyp (Set.mem_insert _ _))
      (.or_inr (.hyp (Set.mem_insert _ _))) (.or_inl (.hyp (Set.mem_insert _ _))))

private lemma isB4Theorem_or_iff_neg_and_neg (α β : BallFormula Var) :
    IsB4Theorem ((α.or β).iff (α.neg.and β.neg).neg) := by
  rw [← b4Proves_empty_iff]
  refine .iff_intro ?_ ?_
  · refine B4Proves.or_elim (.hyp (Set.mem_insert _ _)) ?_ ?_
    · refine B4Proves.by_contra (ψ := α)
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
      exact .and_left (.dne (.hyp (Set.mem_insert _ _)))
    · refine B4Proves.by_contra (ψ := β)
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
      exact .and_right (.dne (.hyp (Set.mem_insert _ _)))
  · refine B4Proves.by_cases α (.or_inl (.hyp (Set.mem_insert _ _))) ?_
    refine B4Proves.by_cases β (.or_inr (.hyp (Set.mem_insert _ _))) ?_
    exact .ex_falso
      (.and_intro
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) (α.or β)

private def CanonicalState (a : B) (Γ : Set (BallFormula Var)) (φ : BallFormula Var) : Prop :=
  let v := canonicalB4Valuation a Γ
  (φ ∈ Γ ∧ φ.ball ∈ Γ ∧ φ.eval v = ⊤) ∨
  (φ ∉ Γ ∧ φ.ball ∈ Γ ∧ φ.eval v = ⊥) ∨
  (φ ∈ Γ ∧ φ.ball ∉ Γ ∧ φ.eval v = a) ∨
  (φ ∉ Γ ∧ φ.ball ∉ Γ ∧ φ.eval v = aᶜ)

private lemma neg_ball_mem_iff {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {α : BallFormula Var} :
    α.neg.ball ∈ Γ ↔ α.ball ∈ Γ :=
  ⟨hΓ.imp_mem_iff.mp (hΓ.thm_mem (.negBall α)),
   hΓ.imp_mem_iff.mp (hΓ.thm_mem (.ballNeg α))⟩

private lemma and_ball_mem_comm {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    (α β : BallFormula Var) :
    (α.and β).ball ∈ Γ ↔ (β.and α).ball ∈ Γ :=
  hΓ.iff_mem_iff.mp (hΓ.thm_mem (.ball_iff_of_iff (isB4Theorem_and_comm α β)))

private lemma canonicalState_neg {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {a : B} {α : BallFormula Var} (h : CanonicalState a Γ α) :
    CanonicalState a Γ α.neg := by
  have hnb : α.neg.ball ∈ Γ ↔ α.ball ∈ Γ := neg_ball_mem_iff hΓ
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl
      ⟨mt hΓ.notMem_iff_neg_mem.mpr (not_not.mpr h1), hnb.mpr h2, by simp [h3]⟩)
  · exact Or.inl ⟨hΓ.notMem_iff_neg_mem.mp h1, hnb.mpr h2, by simp [h3]⟩
  · exact Or.inr (Or.inr (Or.inr
      ⟨mt hΓ.notMem_iff_neg_mem.mpr (not_not.mpr h1), mt hnb.mp h2, by simp [h3]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hΓ.notMem_iff_neg_mem.mp h1, mt hnb.mp h2, by simp [h3]⟩))

private lemma and_ball_mem_of_notMem_of_ball_mem {S Γ : Set (BallFormula Var)}
    (hΓ : IsMaxB4Extension S Γ) {α β : BallFormula Var}
    (hα : α ∉ Γ) (hbα : α.ball ∈ Γ) :
    (α.and β).ball ∈ Γ :=
  hΓ.imp_mem_iff.mp
    (hΓ.imp_mem_iff.mp (hΓ.thm_mem (.negateBall α β)) (hΓ.notMem_iff_neg_mem.mp hα)) hbα

private lemma and_ball_mem_of_opposite {S Γ : Set (BallFormula Var)}
    (hΓ : IsMaxB4Extension S Γ) {α β : BallFormula Var}
    (hα : α ∈ Γ) (hbα : α.ball ∉ Γ) (hβ : β ∉ Γ) (hbβ : β.ball ∉ Γ) :
    (α.and β).ball ∈ Γ := by
  have hiff₁ : (α.ball.iff β.ball) ∈ Γ := hΓ.iff_mem_iff.mpr (by tauto)
  have hnegβ : β.neg ∈ Γ := hΓ.notMem_iff_neg_mem.mp hβ
  have hiff₂ : (α.iff β.neg) ∈ Γ := hΓ.iff_mem_iff.mpr (by tauto)
  exact hΓ.imp_mem_iff.mp (hΓ.imp_mem_iff.mp (hΓ.thm_mem (.oppositeValue α β)) hiff₁) hiff₂

private lemma and_ball_notMem_of_and_mem {S Γ : Set (BallFormula Var)}
    (hΓ : IsMaxB4Extension S Γ) {α β : BallFormula Var}
    (hα : α ∈ Γ) (hβ : β ∈ Γ) (hnb : ¬ (α.ball ∈ Γ ∧ β.ball ∈ Γ)) :
    (α.and β).ball ∉ Γ := by
  intro hb
  have hand : α.and β ∈ Γ := hΓ.and_mem_iff.mpr ⟨hα, hβ⟩
  have hboth : α.ball.and β.ball ∈ Γ :=
    hΓ.imp_mem_iff.mp (hΓ.imp_mem_iff.mp (hΓ.thm_mem (.ballConj α β)) hb) hand
  exact hnb (hΓ.and_mem_iff.mp hboth)

private lemma and_ball_notMem_of_compl_top {S Γ : Set (BallFormula Var)}
    (hΓ : IsMaxB4Extension S Γ) {α β : BallFormula Var}
    (hbα : α.ball ∉ Γ) (hβ : β ∈ Γ) (hbβ : β.ball ∈ Γ) :
    (α.and β).ball ∉ Γ := by
  have hor_ba : (β.or α).ball ∈ Γ :=
    hΓ.imp_mem_iff.mp (hΓ.imp_mem_iff.mp (hΓ.thm_mem (.affirmBall β α)) hβ) hbβ
  have hor_ab : (α.or β).ball ∈ Γ :=
    (hΓ.iff_mem_iff.mp (hΓ.thm_mem (.ball_iff_of_iff (isB4Theorem_or_comm β α)))).mp hor_ba
  have hdisj : ((α.and β).ball.neg).or ((α.or β).ball.neg) ∈ Γ :=
    hΓ.imp_mem_iff.mp
      (hΓ.imp_mem_iff.mp (hΓ.thm_mem (.notBall α β)) (hΓ.notMem_iff_neg_mem.mp hbα)) hbβ
  rcases hΓ.or_mem_iff.mp hdisj with h1 | h2
  · exact hΓ.notMem_iff_neg_mem.mpr h1
  · exact absurd hor_ab (hΓ.notMem_iff_neg_mem.mpr h2)

private lemma canonicalState_and {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ)
    {a : B} {α β : BallFormula Var} (hα : CanonicalState a Γ α) (hβ : CanonicalState a Γ β) :
    CanonicalState a Γ (α.and β) := by
  rcases hα with ⟨hα1, hα2, hα3⟩ | ⟨hα1, hα2, hα3⟩ | ⟨hα1, hα2, hα3⟩ | ⟨hα1, hα2, hα3⟩
  · rcases hβ with ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩
    · refine Or.inl ⟨hΓ.and_mem_iff.mpr ⟨hα1, hβ1⟩, ?_, by simp [hα3, hβ3]⟩
      exact hΓ.imp_mem_iff.mp (hΓ.imp_mem_iff.mp (hΓ.thm_mem (.ballFactorAnd α β)) hα2) hβ2
    · refine Or.inr (Or.inl ⟨fun h ↦ hβ1 (hΓ.and_mem_iff.mp h).2, ?_, by simp [hβ3]⟩)
      exact (and_ball_mem_comm hΓ α β).mpr (and_ball_mem_of_notMem_of_ball_mem hΓ hβ1 hβ2)
    · refine Or.inr (Or.inr (Or.inl ⟨hΓ.and_mem_iff.mpr ⟨hα1, hβ1⟩, ?_, by simp [hα3, hβ3]⟩))
      exact and_ball_notMem_of_and_mem hΓ hα1 hβ1 (fun h ↦ hβ2 h.2)
    · refine Or.inr (Or.inr (Or.inr
        ⟨fun h ↦ hβ1 (hΓ.and_mem_iff.mp h).2, ?_, by simp [hα3, hβ3]⟩))
      exact mt (and_ball_mem_comm hΓ α β).mp (and_ball_notMem_of_compl_top hΓ hβ2 hα1 hα2)
  · exact Or.inr (Or.inl ⟨fun h ↦ hα1 (hΓ.and_mem_iff.mp h).1,
      and_ball_mem_of_notMem_of_ball_mem hΓ hα1 hα2, by simp [hα3]⟩)
  · rcases hβ with ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hΓ.and_mem_iff.mpr ⟨hα1, hβ1⟩, ?_, by simp [hα3, hβ3]⟩))
      exact and_ball_notMem_of_and_mem hΓ hα1 hβ1 (fun h ↦ hα2 h.1)
    · refine Or.inr (Or.inl ⟨fun h ↦ hβ1 (hΓ.and_mem_iff.mp h).2, ?_, by simp [hβ3]⟩)
      exact (and_ball_mem_comm hΓ α β).mpr (and_ball_mem_of_notMem_of_ball_mem hΓ hβ1 hβ2)
    · refine Or.inr (Or.inr (Or.inl ⟨hΓ.and_mem_iff.mpr ⟨hα1, hβ1⟩, ?_, by simp [hα3, hβ3]⟩))
      exact and_ball_notMem_of_and_mem hΓ hα1 hβ1 (fun h ↦ hα2 h.1)
    · exact Or.inr (Or.inl ⟨fun h ↦ hβ1 (hΓ.and_mem_iff.mp h).2,
        and_ball_mem_of_opposite hΓ hα1 hα2 hβ1 hβ2, by simp [hα3, hβ3]⟩)
  · rcases hβ with ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩ | ⟨hβ1, hβ2, hβ3⟩
    · exact Or.inr (Or.inr (Or.inr ⟨fun h ↦ hα1 (hΓ.and_mem_iff.mp h).1,
        and_ball_notMem_of_compl_top hΓ hα2 hβ1 hβ2, by simp [hα3, hβ3]⟩))
    · refine Or.inr (Or.inl ⟨fun h ↦ hβ1 (hΓ.and_mem_iff.mp h).2, ?_, by simp [hβ3]⟩)
      exact (and_ball_mem_comm hΓ α β).mpr (and_ball_mem_of_notMem_of_ball_mem hΓ hβ1 hβ2)
    · refine Or.inr (Or.inl ⟨fun h ↦ hα1 (hΓ.and_mem_iff.mp h).1, ?_, by simp [hα3, hβ3]⟩)
      exact (and_ball_mem_comm hΓ α β).mpr (and_ball_mem_of_opposite hΓ hβ1 hβ2 hα1 hα2)
    · refine Or.inr (Or.inr (Or.inr
        ⟨fun h ↦ hα1 (hΓ.and_mem_iff.mp h).1, ?_, by simp [hα3, hβ3]⟩))
      have hnor : (α.or β).neg ∈ Γ :=
        hΓ.notMem_iff_neg_mem.mp (mt hΓ.or_mem_iff.mp (by tauto))
      have hnball : (α.and β).ball.neg ∈ Γ :=
        hΓ.imp_mem_iff.mp (hΓ.imp_mem_iff.mp (hΓ.imp_mem_iff.mp
          (hΓ.thm_mem (.twoNotBall2 α β)) (hΓ.notMem_iff_neg_mem.mp hα2))
            (hΓ.notMem_iff_neg_mem.mp hβ2)) hnor
      exact hΓ.notMem_iff_neg_mem.mpr hnball

private lemma canonicalState_all {a : B} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ) (φ : BallFormula Var) :
    CanonicalState a Γ φ := by
  induction φ with
  | var p =>
    by_cases hp : BallFormula.var p ∈ Γ <;> by_cases hb : (BallFormula.var p).ball ∈ Γ
    · exact Or.inl ⟨hp, hb, by simp [canonicalB4Valuation_eq_top hp hb]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hb, by simp [canonicalB4Valuation_eq_atom hp hb]⟩))
    · exact Or.inr (Or.inl ⟨hp, hb, by simp [canonicalB4Valuation_eq_bot hp hb]⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hb, by simp [canonicalB4Valuation_eq_compl hp hb]⟩))
  | neg α ih =>
    exact canonicalState_neg hΓ ih
  | ball α ih =>
    have hdb : α.ball.ball ∈ Γ := hΓ.thm_mem (.doubleBall α)
    have hb_a : ballOp a = ⊥ := ballOp_of_ne ha_top ha_bot
    have hb_ac : ballOp aᶜ = ⊥ :=
      ballOp_of_ne (compl_eq_top.not.mpr ha_bot) (compl_eq_bot.not.mpr ha_top)
    rcases ih with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
    · exact Or.inl ⟨h2, hdb, by simp [h3]⟩
    · exact Or.inl ⟨h2, hdb, by simp [h3]⟩
    · exact Or.inr (Or.inl ⟨h2, hdb, by simp [h3, hb_a]⟩)
    · exact Or.inr (Or.inl ⟨h2, hdb, by simp [h3, hb_ac]⟩)
  | and α β ih₁ ih₂ =>
    exact canonicalState_and hΓ ih₁ ih₂
  | or α β ih₁ ih₂ =>
    have hdm := canonicalState_neg hΓ
      (canonicalState_and hΓ (canonicalState_neg hΓ ih₁) (canonicalState_neg hΓ ih₂))
    have hmem : α.or β ∈ Γ ↔ (α.neg.and β.neg).neg ∈ Γ :=
      hΓ.iff_mem_iff.mp (hΓ.thm_mem (isB4Theorem_or_iff_neg_and_neg α β))
    have hbmem : (α.or β).ball ∈ Γ ↔ (α.neg.and β.neg).neg.ball ∈ Γ :=
      hΓ.iff_mem_iff.mp (hΓ.thm_mem (.ball_iff_of_iff (isB4Theorem_or_iff_neg_and_neg α β)))
    have heval : (α.or β).eval (canonicalB4Valuation a Γ) =
        (α.neg.and β.neg).neg.eval (canonicalB4Valuation a Γ) := by
      simp [compl_inf]
    rcases hdm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hmem.mpr h1, hbmem.mpr h2, heval.trans h3⟩
    · exact Or.inr (Or.inl ⟨mt hmem.mp h1, hbmem.mpr h2, heval.trans h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hmem.mpr h1, mt hbmem.mp h2, heval.trans h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨mt hmem.mp h1, mt hbmem.mp h2, heval.trans h3⟩))

/-- Syntactic conservation of truth values under `canonicalB4Valuation`: for any Boolean algebra
$B$, any element $a : B$ with $a \neq \top$ and $a \neq \bot$, any maximally consistent
$\mathcal{B}_4^\circ$-extension $\Gamma$, and any formula $\varphi$, evaluation in
$\{\top, \bot, a, aᶜ\}$ corresponds bijectively to the four membership patterns of $\varphi$ and
$\circ \varphi$ in $\Gamma$. -/
theorem eval_eq_of_isMaxB4Extension {a : B} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ) (φ : BallFormula Var) :
    (φ.eval (canonicalB4Valuation a Γ) = ⊤ ↔ φ ∈ Γ ∧ φ.ball ∈ Γ) ∧
    (φ.eval (canonicalB4Valuation a Γ) = ⊥ ↔ φ ∉ Γ ∧ φ.ball ∈ Γ) ∧
    (φ.eval (canonicalB4Valuation a Γ) = a ↔ φ ∈ Γ ∧ φ.ball ∉ Γ) ∧
    (φ.eval (canonicalB4Valuation a Γ) = aᶜ ↔ φ ∉ Γ ∧ φ.ball ∉ Γ) := by
  have : Nontrivial B := ⟨⟨a, ⊥, ha_bot⟩⟩
  have hac_top : aᶜ ≠ ⊤ := compl_eq_top.not.mpr ha_bot
  have hac_bot : aᶜ ≠ ⊥ := compl_eq_bot.not.mpr ha_top
  have ha_compl : a ≠ aᶜ := fun h ↦ ha_bot (by simpa [← h] using (inf_compl_eq_bot : a ⊓ aᶜ = ⊥))
  rcases canonicalState_all ha_top ha_bot hΓ φ with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨by simp [h1, h2, h3], by simp [h1, h3, top_ne_bot],
      by simp [h2, h3, ha_top.symm], by simp [h1, h3, hac_top.symm]⟩
  · exact ⟨by simp [h1, h3, bot_ne_top], by simp [h1, h2, h3],
      by simp [h1, h3, ha_bot.symm], by simp [h2, h3, hac_bot.symm]⟩
  · exact ⟨by simp [h2, h3, ha_top], by simp [h1, h3, ha_bot],
      by simp [h1, h2, h3], by simp [h1, h3, ha_compl]⟩
  · exact ⟨by simp [h1, h3, hac_top], by simp [h2, h3, hac_bot],
      by simp [h1, h3, ha_compl.symm], by simp [h1, h2, h3]⟩

/-- Under `canonicalB4Valuation`, evaluation of $\varphi$ lands in $\{\top, a\}$ if and only if
$\varphi \in \Gamma$. -/
theorem eval_canonicalB4Valuation_eq_top_or_atom_iff {a : B} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    {S Γ : Set (BallFormula Var)} (hΓ : IsMaxB4Extension S Γ) (φ : BallFormula Var) :
    φ.eval (canonicalB4Valuation a Γ) = ⊤ ∨ φ.eval (canonicalB4Valuation a Γ) = a ↔ φ ∈ Γ := by
  obtain ⟨h₁, -, h₃, -⟩ := eval_eq_of_isMaxB4Extension ha_top ha_bot hΓ φ
  rw [h₁, h₃]
  by_cases hb : φ.ball ∈ Γ <;> tauto

end CanonicalValuation

/-! ### Soundness and completeness of $\mathcal{B}_4^\circ$ -/

section Completeness

variable {Var : Type u} {B : Type v} [BooleanAlgebra B] [Fintype B]

/-- Completeness of $\mathcal{B}_4^\circ$: if $\Gamma \vDash_B^U \varphi$ in a four-element
Boolean algebra $B$ with ultrafilter $U$, then $\Gamma \vdash_{\mathcal{B}_4^\circ} \varphi$. -/
theorem SemEntails.b4Proves (hcard : Fintype.card B = 4) (U : Order.PFilter B) [U.IsUltrafilter]
    {Γ : Set (BallFormula Var)} {φ : BallFormula Var} (hsem : SemEntails U Γ φ) :
    B4Proves Γ φ := by
  by_contra hnot
  have hcons : IsB4Consistent (insert φ.neg Γ) := isB4Consistent_insert_neg_of_not_b4Proves hnot
  obtain ⟨Λ, hΛ⟩ := exists_isMaxB4Extension hcons
  obtain ⟨a, -, ha_top, ha_bot, -, hmemU⟩ := exists_ultrafilter_atom_of_card_eq_four hcard U
  let v₀ : Var → B := canonicalB4Valuation a Λ
  have hsat : ∀ ψ : BallFormula Var, ψ.eval v₀ ∈ U ↔ ψ ∈ Λ := fun ψ ↦
    (hmemU (ψ.eval v₀)).trans (eval_canonicalB4Valuation_eq_top_or_atom_iff ha_top ha_bot hΛ ψ)
  have hΓ_sat : ∀ γ ∈ Γ, γ.eval v₀ ∈ U := fun γ hγ ↦
    (hsat γ).mpr (hΛ.subset (Set.mem_insert_of_mem _ hγ))
  have hφ_mem : φ ∈ Λ := (hsat φ).mp (semEntails_iff.mp hsem v₀ hΓ_sat)
  have hφ_neg_mem : φ.neg ∈ Λ := hΛ.subset (Set.mem_insert φ.neg Γ)
  exact hΛ.notMem_iff_neg_mem.mpr hφ_neg_mem hφ_mem

/-- Soundness and completeness of $\mathcal{B}_4^\circ$: for every four-element Boolean algebra
$B$, ultrafilter $U$ on $B$, premise set $\Gamma$, and formula $\varphi$, semantic consequence
$\Gamma \vDash_B^U \varphi$ is equivalent to syntactic derivability
$\Gamma \vdash_{\mathcal{B}_4^\circ} \varphi$. -/
theorem semEntails_iff_b4Proves (hcard : Fintype.card B = 4) (U : Order.PFilter B)
    [U.IsUltrafilter] {Γ : Set (BallFormula Var)} {φ : BallFormula Var} :
    SemEntails U Γ φ ↔ B4Proves Γ φ :=
  ⟨SemEntails.b4Proves hcard U, B4Proves.semEntails hcard U⟩

/-- Syntactic derivability $\Gamma \vdash_{\mathcal{B}_4^\circ} \varphi$ is equivalent to semantic
consequence $\Gamma \vDash_B^U \varphi$ over any four-element Boolean algebra $B$ and ultrafilter
$U$ on $B$. -/
theorem b4Proves_iff_semEntails (hcard : Fintype.card B = 4) (U : Order.PFilter B)
    [U.IsUltrafilter] {Γ : Set (BallFormula Var)} {φ : BallFormula Var} :
    B4Proves Γ φ ↔ SemEntails U Γ φ :=
  (semEntails_iff_b4Proves hcard U).symm

/-- Empty-premise soundness and completeness of $\mathcal{B}_4^\circ$: validity
$\vDash_B^U \varphi$ in a four-element Boolean algebra $B$ with ultrafilter $U$ is equivalent to
theoremhood $\vdash_{\mathcal{B}_4^\circ} \varphi$. -/
theorem validInBallAlgebra_iff_isB4Theorem (hcard : Fintype.card B = 4) (U : Order.PFilter B)
    [U.IsUltrafilter] {φ : BallFormula Var} :
    ValidInBallAlgebra U φ ↔ IsB4Theorem φ := by
  have hsem : ValidInBallAlgebra U φ ↔ SemEntails U (∅ : Set (BallFormula Var)) φ := by
    simp [validInBallAlgebra_iff, semEntails_iff]
  exact hsem.trans ((semEntails_iff_b4Proves hcard U).trans b4Proves_empty_iff)

end Completeness

/-! ### Concrete four-element Boolean specialization and non-vacuity witnesses on `Bool × Bool` -/

section BoolPairSpecialization

/-- The principal ultrafilter on the four-element Boolean algebra `Bool × Bool` generated by the
atom `(true, false)`, consisting of `(true, true)` and `(true, false)`. -/
def boolPairUltrafilter : Order.PFilter (Bool × Bool) :=
  Order.PFilter.principal (true, false)

@[simp, grind =]
theorem mem_boolPairUltrafilter {x : Bool × Bool} :
    x ∈ boolPairUltrafilter ↔ (true, false) ≤ x := by
  rfl

/-- `boolPairUltrafilter` is a Boolean ultrafilter on `Bool × Bool`. -/
instance instIsUltrafilterBoolPair : boolPairUltrafilter.IsUltrafilter :=
  isUltrafilter_principal_of_card_eq_four (by decide) (by decide) (by decide)

/-- Soundness and completeness of $\mathcal{B}_4^\circ$ specialized to the concrete four-element
Boolean algebra `Bool × Bool` with ultrafilter `boolPairUltrafilter`. -/
theorem semEntails_boolPair_iff_b4Proves {Var : Type u}
    {Γ : Set (BallFormula Var)} {φ : BallFormula Var} :
    SemEntails boolPairUltrafilter Γ φ ↔ B4Proves Γ φ :=
  semEntails_iff_b4Proves (by decide) boolPairUltrafilter

/-- Failure of the ball-introduction rule under non-empty premises: the atomic premise $p_0$ does
not entail $\circ p_0$ in $\mathcal{B}_4^\circ$. -/
theorem not_b4Proves_var_ball :
    ¬ B4Proves ({BallFormula.var (0 : ℕ)} : Set (BallFormula ℕ)) (.ball (.var 0)) := by
  rw [← semEntails_boolPair_iff_b4Proves, semEntails_iff]
  intro h
  have hsat : ∀ γ ∈ ({BallFormula.var (0 : ℕ)} : Set (BallFormula ℕ)),
      γ.eval (fun _ ↦ (true, false)) ∈ boolPairUltrafilter := by
    intro γ hγ
    rcases Set.mem_singleton_iff.mp hγ with rfl
    simp
  have hball : ((BallFormula.var (0 : ℕ)).ball).eval (fun _ ↦ (true, false)) ∈
      boolPairUltrafilter := h (fun _ ↦ (true, false)) hsat
  have heval : ((BallFormula.var (0 : ℕ)).ball).eval (fun _ ↦ (true, false)) = ⊥ := by
    simp [ballOp_of_ne (x := (true, false)) (by decide) (by decide)]
  rw [heval] at hball
  exact (Order.PFilter.isProper_iff_bot_notMem.mp instIsUltrafilterBoolPair.isProper) hball

/-- Concrete theoremhood witness $\vdash_{\mathcal{B}_4^\circ} \circ (p_0 \lor \neg p_0)$ obtained
by applying ball introduction to the classical excluded-middle theorem $p_0 \lor \neg p_0$. -/
theorem isB4Theorem_ball_em :
    IsB4Theorem ((BallFormula.var (0 : ℕ)).or (.neg (.var 0))).ball :=
  .introBall (.em (.var 0))

end BoolPairSpecialization

end Papers.arxiv_2602_20287
