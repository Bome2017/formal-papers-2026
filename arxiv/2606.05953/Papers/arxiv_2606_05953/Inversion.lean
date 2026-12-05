module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joseph Vidal-Rosset,
"A Proof in Coq that Core Logic is not Paraconsistent", arXiv:2606.05953 (2026-07-17),
https://arxiv.org/abs/2606.05953. Original paper copyright (c) 2026 Joseph Vidal-Rosset,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_05953.Defs

/-!
# Syntactic Inversion, Cut Admissibility, and Block C Underivabilities

Syntactic invertibility of $R\to$ in the minimal reading $\mathcal{F}_{\mathbf{M}}$
(`CoreDeriv.invImpR`, `CoreDerivable.invImpR`, `CoreDerivable.impR_iff`), subsequential $R\to$
inversion in Tennant's strict calculus (`StrictCoreDeriv.invImpR_subseq`) together with the
exact-context counterexample on vacuous $R\to$ (`exists_strictCoreDerivable_imp_not_inv`),
syntactic Cut admissibility in $\mathcal{F}_{\mathbf{M}}$ (`CoreDeriv.negElim`, `CoreDeriv.cut`,
`CoreDerivable.cut`), general `DNS.1` invertibility (`CoreDeriv.invDns1`,
`CoreDerivable.invDns1`, `CoreDerivable.dns1_iff`), and the cut-free structural inversion lemma
(`dns1_inversion_lemma_gen`) yielding the Block C underivability results and their strict-calculus
*a fortiori* counterparts for both the atomic and negated Lewis antisequents, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05953.CoreDeriv.invImpR`,
  `Papers.arxiv_2606_05953.CoreDerivable.invImpR`,
  `Papers.arxiv_2606_05953.CoreDerivable.impR_iff`,
  `Papers.arxiv_2606_05953.StrictCoreDeriv.invImpR_subseq`,
  `Papers.arxiv_2606_05953.exists_strictCoreDerivable_imp_not_inv`: syntactic $R\to$ inversion
  in $\mathcal{F}_{\mathbf{M}}$ and strict subsequential inversion with sharpness witness.
* `Papers.arxiv_2606_05953.CoreDeriv.negElim`, `Papers.arxiv_2606_05953.CoreDeriv.cut`,
  `Papers.arxiv_2606_05953.CoreDerivable.cut`: syntactic negation elimination and Cut
  admissibility in $\mathcal{F}_{\mathbf{M}}$.
* `Papers.arxiv_2606_05953.CoreDeriv.invDns1`,
  `Papers.arxiv_2606_05953.CoreDerivable.invDns1`,
  `Papers.arxiv_2606_05953.CoreDerivable.dns1_iff`: general `DNS.1` invertibility in
  $\mathcal{F}_{\mathbf{M}}$.
* `Papers.arxiv_2606_05953.dns1_inversion_lemma_gen`,
  `Papers.arxiv_2606_05953.dns1_inversion_lemma`,
  `Papers.arxiv_2606_05953.dns1_invertible_at_decisive_instance_minimal`,
  `Papers.arxiv_2606_05953.claim1_holds_minimal`,
  `Papers.arxiv_2606_05953.dns1_conclusion_underivable_minimal`,
  `Papers.arxiv_2606_05953.strict_claim1_holds_minimal`,
  `Papers.arxiv_2606_05953.strict_dns1_conclusion_underivable_minimal`,
  `Papers.arxiv_2606_05953.claim2_holds_minimal`,
  `Papers.arxiv_2606_05953.dns1_claim2_conclusion_underivable_minimal`,
  `Papers.arxiv_2606_05953.dns1_claim2_invertible_at_decisive_instance_minimal`,
  `Papers.arxiv_2606_05953.strict_claim2_holds_minimal`,
  `Papers.arxiv_2606_05953.strict_dns1_claim2_conclusion_underivable_minimal`:
  cut-free structural inversion lemma and minimal/strict underivability corollaries.

## Source correspondence

* `core_logic_is_not_paraconsistent.tex`
  (`\label{sec:invertible}`, Block C): `CoreDeriv.invImpR`,
  `CoreDerivable.invImpR`, `CoreDerivable.impR_iff`, `StrictCoreDeriv.invImpR_subseq`,
  `CoreDeriv.invDns1`, `CoreDerivable.dns1_iff`, `dns1_inversion_lemma`,
  `dns1_invertible_at_decisive_instance_minimal`, `claim1_holds_minimal`,
  `dns1_conclusion_underivable_minimal`.
* `core_logic_is_not_paraconsistent.tex`: `CoreDeriv.negElim`, `CoreDeriv.cut`, `CoreDerivable.cut`.
* `core_logic_is_not_paraconsistent.tex`: `claim2_holds_minimal`,
  `dns1_claim2_conclusion_underivable_minimal`,
  `dns1_claim2_invertible_at_decisive_instance_minimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05953

universe u

variable {α : Type u}

/-! ### Syntactic $R\to$ Inversion in $\mathcal{F}_{\mathbf{M}}$ -/

private def invImpRAux {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreDeriv r Γ C) :
    r = .minimal → ∀ {φ ψ : CoreFormula α}, C = some (φ.impl ψ) →
      CoreDeriv .minimal (φ :: Γ) (some ψ) :=
  match d with
  | .ax _ h => fun hr _ _ hc ↦ by
    cases hr
    cases hc
    exact .impL _ _ (List.mem_cons_of_mem _ h)
      (.ax .minimal List.mem_cons_self) (.ax .minimal List.mem_cons_self)
  | .negL _ _ _ => fun _ _ _ hc ↦ nomatch hc
  | .impR _ _ d₀ => fun hr _ _ hc ↦ by
    cases hr
    cases hc
    exact d₀
  | .impL χ₁ χ₂ h d₁ d₂ => fun hr φ ψ hc ↦
    have d₂' : CoreDeriv .minimal (φ :: χ₂ :: Γ) (some ψ) := invImpRAux d₂ hr hc
    by
      cases hr
      have d₁' : CoreDeriv .minimal (φ :: Γ) (some χ₁) :=
        d₁.mono fun _ hx ↦ List.mem_cons_of_mem φ hx
      have d₂'' : CoreDeriv .minimal (χ₂ :: φ :: Γ) (some ψ) :=
        d₂'.mono fun χ hχ ↦ by
          rcases List.mem_cons.mp hχ with rfl | hχ'
          · exact List.mem_cons_of_mem χ₂ List.mem_cons_self
          · rcases List.mem_cons.mp hχ' with rfl | hχ''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem χ₂ (List.mem_cons_of_mem φ hχ'')
      exact .impL χ₁ χ₂ (List.mem_cons_of_mem φ h) d₁' d₂''
  | .impRCore _ _ _ => fun hr _ _ _ ↦ nomatch hr

/-- Syntactic inversion of $R\to$ on derivation trees in the minimal reading
$\mathcal{F}_{\mathbf{M}}$: any derivation of `Γ ⊢ φ → ψ` transforms constructively into a
derivation of `φ :: Γ ⊢ ψ`. -/
def CoreDeriv.invImpR {φ ψ : CoreFormula α} {Γ : List (CoreFormula α)}
    (d : CoreDeriv .minimal Γ (some (φ.impl ψ))) :
    CoreDeriv .minimal (φ :: Γ) (some ψ) :=
  invImpRAux d rfl rfl

/-- Syntactic inversion of $R\to$ on sequent derivability in $\mathcal{F}_{\mathbf{M}}$. -/
theorem CoreDerivable.invImpR {φ ψ : CoreFormula α} {Γ : List (CoreFormula α)}
    (hd : CoreDerivable .minimal Γ (some (φ.impl ψ))) :
    CoreDerivable .minimal (φ :: Γ) (some ψ) :=
  let ⟨d⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd
  d.invImpR.toCoreDerivable

/-- Characterization of derivable implications in $\mathcal{F}_{\mathbf{M}}$: `Γ ⊢ φ → ψ` holds
if and only if `φ :: Γ ⊢ ψ` holds. -/
theorem CoreDerivable.impR_iff {φ ψ : CoreFormula α} {Γ : List (CoreFormula α)} :
    CoreDerivable .minimal Γ (some (φ.impl ψ)) ↔
      CoreDerivable .minimal (φ :: Γ) (some ψ) :=
  ⟨CoreDerivable.invImpR, CoreDerivable.impR φ ψ⟩

private theorem strictInvImpRAux {r : CoreReading} {Δ : Set (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : StrictCoreDeriv r Δ C) :
    r = .minimal → ∀ {φ ψ : CoreFormula α}, C = some (φ.impl ψ) →
      ∃ Δ' : Set (CoreFormula α), Δ ⊆ Δ' ∧ Δ' ⊆ insert φ Δ ∧
        StrictCoreDerivable .minimal Δ' (some ψ) := by
  intro hr φ ψ hc
  induction d generalizing φ ψ with
  | ax _ _ => exact nomatch hc
  | negL _ => exact nomatch hc
  | impR φ₀ d₀ =>
    cases hr
    rcases CoreFormula.impl.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    refine ⟨_, Set.sdiff_subset, ?_, strictCoreDerivable_iff.mpr ⟨d₀⟩⟩
    intro χ hχ
    rcases Classical.em (χ = φ₀) with rfl | h
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem φ₀ ⟨hχ, h⟩
  | impL hχ₂ d₁ d₂ _ ih₂ =>
    cases hr
    rcases ih₂ rfl hc with ⟨Γ', hsub₁, hsub₂, hd₂'⟩
    obtain ⟨d₂'⟩ := strictCoreDerivable_iff.mp hd₂'
    refine ⟨_, ?_, ?_, strictCoreDerivable_iff.mpr ⟨StrictCoreDeriv.impL (hsub₁ hχ₂) d₁ d₂'⟩⟩
    · intro χ hχ
      rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
      · exact Set.mem_insert _ _
      · rcases hχ' with hχ' | ⟨hχ', hne⟩
        · exact Set.mem_insert_of_mem _ (Or.inl hχ')
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨hsub₁ hχ', hne⟩)
    · intro χ hχ
      rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rcases hχ' with hχ' | ⟨hχ', hne⟩
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hχ'))
        · rcases Set.mem_insert_iff.mp (hsub₂ hχ') with rfl | hχ''
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨hχ'', hne⟩))
  | impRCore _ _ _ => exact nomatch hr

/-- Subsequential inversion of $R\to$ in Tennant's strict calculus for
$\mathcal{F}_{\mathbf{M}}$: any strict derivation of `Δ ⊢ φ → ψ` yields a strict derivation of
`Δ' ⊢ ψ` for some subsequent `Δ' ⊆ insert φ Δ`. -/
theorem StrictCoreDeriv.invImpR_subseq {φ ψ : CoreFormula α} {Δ : Set (CoreFormula α)}
    (d : StrictCoreDeriv .minimal Δ (some (φ.impl ψ))) :
    ∃ Δ' : Set (CoreFormula α), Δ' ⊆ insert φ Δ ∧
      StrictCoreDerivable .minimal Δ' (some ψ) :=
  let ⟨Δ', _, hsub, hd⟩ := strictInvImpRAux d rfl rfl
  ⟨Δ', hsub, hd⟩

/-- Sharpness witness for strict $R\to$ inversion: for distinct atoms `a ≠ b`, the vacuous
implication `{var b} ⊢ var a → var b` is strictly derivable in $\mathcal{F}_{\mathbf{M}}$, while
exact-context inversion `{var a, var b} ⊢ var b` fails without passing to a subsequent. -/
theorem exists_strictCoreDerivable_imp_not_inv {a b : α} (hab : a ≠ b) :
    StrictCoreDerivable .minimal {CoreFormula.var b}
        (some ((CoreFormula.var a).impl (.var b))) ∧
      ¬ StrictCoreDerivable .minimal {CoreFormula.var a, .var b} (some (.var b)) := by
  constructor
  · have hctx : ({CoreFormula.var b} : Set (CoreFormula α)) \ {CoreFormula.var a} =
        {CoreFormula.var b} := by
      ext χ
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact fun hχ heq ↦ hab (CoreFormula.var.inj (heq.symm.trans hχ))
    exact hctx ▸ strictCoreDerivable_iff.mpr ⟨.impR (.var a) (.ax .minimal b)⟩
  · intro hd
    obtain ⟨d⟩ := strictCoreDerivable_iff.mp hd
    have aux : ∀ {r : CoreReading} {Δ : Set (CoreFormula α)} {C : Option (CoreFormula α)},
        StrictCoreDeriv r Δ C → r = .minimal → Δ = {CoreFormula.var a, .var b} →
        C = some (.var b) → False := fun d hr hΔ hC ↦
      match d with
      | .ax _ c => by
        rcases CoreFormula.var.inj (Option.some.inj hC) with rfl
        have hmem : CoreFormula.var a ∈ ({CoreFormula.var c} : Set (CoreFormula α)) := by
          rw [hΔ]; exact Set.mem_insert _ _
        exact hab (CoreFormula.var.inj (Set.mem_singleton_iff.mp hmem))
      | .negL _ => nomatch hC
      | .impR _ _ => nomatch hC
      | .impL (φ := φ) (ψ := ψ) _ _ _ => by
        have hmem : φ.impl ψ ∈
            ({CoreFormula.var a, CoreFormula.var b} : Set (CoreFormula α)) := by
          rw [← hΔ]; exact Set.mem_insert _ _
        rcases Set.mem_insert_iff.mp hmem with h | h
        · exact nomatch h
        · exact nomatch Set.mem_singleton_iff.mp h
      | .impRCore _ _ _ => nomatch hr
    exact aux d rfl rfl rfl

/-! ### Syntactic Cut Admissibility in $\mathcal{F}_{\mathbf{M}}$ -/

private def negElimAux {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d₁ : CoreDeriv r Γ C) :
    r = .minimal → ∀ {ψ : CoreFormula α}, C = some ψ.neg →
      CoreDeriv .minimal Γ (some ψ) → CoreDeriv .minimal Γ none :=
  match d₁ with
  | .ax _ h => fun hr _ hc d₂ ↦ by
    cases hr; cases hc
    exact .negL _ h d₂
  | .negL _ _ _ => fun _ _ hc _ ↦ nomatch hc
  | .impR _ _ _ => fun _ _ hc _ ↦ nomatch hc
  | .impL χ₁ χ₂ h d₁₁ d₁₂ => fun hr ψ hc d₂ ↦
    have ih := negElimAux d₁₂ hr hc
    by
      cases hr
      exact .impL χ₁ χ₂ h d₁₁ (ih (d₂.mono fun _ hx ↦ List.mem_cons_of_mem χ₂ hx))
  | .impRCore _ _ _ => fun hr _ _ _ ↦ nomatch hr

/-- Negation elimination in $\mathcal{F}_{\mathbf{M}}$: derivations of `Γ ⊢ ¬ψ` and `Γ ⊢ ψ`
combine constructively into a derivation of the empty-succedent sequent `Γ ⊢`. -/
def CoreDeriv.negElim {Γ : List (CoreFormula α)} {ψ : CoreFormula α}
    (d₁ : CoreDeriv .minimal Γ (some ψ.neg))
    (d₂ : CoreDeriv .minimal Γ (some ψ)) :
    CoreDeriv .minimal Γ none :=
  negElimAux d₁ rfl rfl d₂

private noncomputable def cutAux {r : CoreReading} {Γ' : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (φ : CoreFormula α)
    (ihDeg : ∀ {ψ : CoreFormula α}, ψ.degree < φ.degree →
      ∀ {Δ : List (CoreFormula α)} {D : Option (CoreFormula α)},
      CoreDeriv .minimal Δ (some ψ) → CoreDeriv .minimal (ψ :: Δ) D →
      CoreDeriv .minimal Δ D)
    (d₂ : CoreDeriv r Γ' C) :
    r = .minimal → ∀ {Γ : List (CoreFormula α)},
      CoreDeriv .minimal Γ (some φ) → (∀ χ ∈ Γ', χ = φ ∨ χ ∈ Γ) →
      CoreDeriv .minimal Γ C :=
  match d₂ with
  | .ax _ (φ := φ₀) h => fun hr _ d₁ hsub ↦ by
    cases hr
    classical
    by_cases heq : φ₀ = φ
    · cases heq; exact d₁
    · exact .ax .minimal ((hsub _ h).resolve_left heq)
  | .negL ψ h d₂₀ => fun hr _ d₁ hsub ↦
    have d₂₀' := cutAux φ ihDeg d₂₀ hr d₁ hsub
    by
      cases hr
      classical
      by_cases heq : ψ.neg = φ
      · exact CoreDeriv.negElim (by cases heq; exact d₁) d₂₀'
      · exact .negL ψ ((hsub _ h).resolve_left heq) d₂₀'
  | .impR χ₁ χ₂ d₂₀ => fun hr Γ d₁ hsub ↦
    have d₂₀' := cutAux φ ihDeg d₂₀ hr
      (d₁.mono fun _ hx ↦ List.mem_cons_of_mem χ₁ hx)
      (fun χ hχ ↦ by
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact Or.inr List.mem_cons_self
        · exact (hsub χ hχ').imp_right (List.mem_cons_of_mem χ₁))
    by
      cases hr
      exact .impR χ₁ χ₂ d₂₀'
  | .impL χ₁ χ₂ h d₂₁ d₂₂ => fun hr Γ d₁ hsub ↦
    have d₂₁' := cutAux φ ihDeg d₂₁ hr d₁ hsub
    have d₂₂' := cutAux φ ihDeg d₂₂ hr
      (d₁.mono fun _ hx ↦ List.mem_cons_of_mem χ₂ hx)
      (fun χ hχ ↦ by
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact Or.inr List.mem_cons_self
        · exact (hsub χ hχ').imp_right (List.mem_cons_of_mem χ₂))
    by
      cases hr
      classical
      by_cases heq : χ₁.impl χ₂ = φ
      · have d₁_eq : CoreDeriv .minimal Γ (some (χ₁.impl χ₂)) := by cases heq; exact d₁
        have hdeg₁ : χ₁.degree < φ.degree := by
          rw [← heq]; simp only [CoreFormula.degree_impl]; omega
        have hdeg₂ : χ₂.degree < φ.degree := by
          rw [← heq]; simp only [CoreFormula.degree_impl]; omega
        exact ihDeg hdeg₂ (ihDeg hdeg₁ d₂₁' d₁_eq.invImpR) d₂₂'
      · exact .impL χ₁ χ₂ ((hsub _ h).resolve_left heq) d₂₁' d₂₂'
  | .impRCore _ _ _ => fun hr _ _ _ ↦ nomatch hr

private noncomputable def cutByDeg : (n : ℕ) → ∀ (φ : CoreFormula α), φ.degree ≤ n →
    ∀ {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)},
    CoreDeriv .minimal Γ (some φ) → CoreDeriv .minimal (φ :: Γ) C →
    CoreDeriv .minimal Γ C
  | 0, φ, hdeg, _, _, d₁, d₂ =>
    cutAux φ (fun hlt _ _ ↦ by omega) d₂ rfl d₁ (fun _ hx ↦ List.mem_cons.mp hx)
  | n + 1, φ, hdeg, _, _, d₁, d₂ =>
    cutAux φ (fun {ψ} hlt ↦ cutByDeg n ψ (by omega)) d₂ rfl d₁
      (fun _ hx ↦ List.mem_cons.mp hx)

/-- Syntactic Cut admissibility on derivation trees in $\mathcal{F}_{\mathbf{M}}$: given
derivations of `Γ ⊢ φ` and `φ :: Γ ⊢ C`, produces a cut-free derivation of `Γ ⊢ C`. -/
noncomputable def CoreDeriv.cut (φ : CoreFormula α) {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d₁ : CoreDeriv .minimal Γ (some φ))
    (d₂ : CoreDeriv .minimal (φ :: Γ) C) : CoreDeriv .minimal Γ C :=
  cutByDeg φ.degree φ (Nat.le_refl _) d₁ d₂

/-- Syntactic Cut admissibility for sequent derivability in $\mathcal{F}_{\mathbf{M}}$. -/
theorem CoreDerivable.cut (φ : CoreFormula α) {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd₁ : CoreDerivable .minimal Γ (some φ))
    (hd₂ : CoreDerivable .minimal (φ :: Γ) C) : CoreDerivable .minimal Γ C :=
  let ⟨d₁⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd₁
  let ⟨d₂⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd₂
  (CoreDeriv.cut φ d₁ d₂).toCoreDerivable

/-! ### General `DNS.1` Invertibility in $\mathcal{F}_{\mathbf{M}}$ -/

/-- General invertibility of `DNS.1` on derivation trees in $\mathcal{F}_{\mathbf{M}}$:
any derivation of `((φ → ψ) → ψ) :: Δ ⊢ ψ` yields a derivation of `φ :: Δ ⊢ ψ`. -/
noncomputable def CoreDeriv.invDns1 {φ ψ : CoreFormula α} {Δ : List (CoreFormula α)}
    (d : CoreDeriv .minimal (((φ.impl ψ).impl ψ) :: Δ) (some ψ)) :
    CoreDeriv .minimal (φ :: Δ) (some ψ) :=
  have d_peirce : CoreDeriv .minimal (φ :: Δ) (some ((φ.impl ψ).impl ψ)) :=
    .impR (φ.impl ψ) ψ
      (.impL φ ψ List.mem_cons_self
        (.ax .minimal (List.mem_cons_of_mem _ List.mem_cons_self))
        (.ax .minimal List.mem_cons_self))
  have d_weak : CoreDeriv .minimal (((φ.impl ψ).impl ψ) :: φ :: Δ) (some ψ) :=
    d.mono fun χ hχ ↦ by
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem φ hχ')
  CoreDeriv.cut ((φ.impl ψ).impl ψ) d_peirce d_weak

/-- General invertibility of `DNS.1` for sequent derivability in
$\mathcal{F}_{\mathbf{M}}$. -/
theorem CoreDerivable.invDns1 {φ ψ : CoreFormula α} {Δ : List (CoreFormula α)}
    (hd : CoreDerivable .minimal (((φ.impl ψ).impl ψ) :: Δ) (some ψ)) :
    CoreDerivable .minimal (φ :: Δ) (some ψ) :=
  let ⟨d⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd
  d.invDns1.toCoreDerivable

/-- Equivalence characterizing `DNS.1` in $\mathcal{F}_{\mathbf{M}}$:
`((φ → ψ) → ψ) :: Δ ⊢ ψ` holds if and only if `φ :: Δ ⊢ ψ` holds. -/
theorem CoreDerivable.dns1_iff {φ ψ : CoreFormula α} {Δ : List (CoreFormula α)} :
    CoreDerivable .minimal (((φ.impl ψ).impl ψ) :: Δ) (some ψ) ↔
      CoreDerivable .minimal (φ :: Δ) (some ψ) := by
  refine ⟨CoreDerivable.invDns1, fun hd ↦ ?_⟩
  exact .impL (φ.impl ψ) ψ List.mem_cons_self
    ((CoreDerivable.impR φ ψ hd).mono fun _ hχ ↦ List.mem_cons_of_mem _ hχ)
    (.ax .minimal List.mem_cons_self)

/-! ### Cut-Free Structural Inversion Lemma and Underivabilities -/

/-- Cut-free generalized structural inversion lemma for `DNS.1` in $\mathcal{F}_{\mathbf{M}}$:
whenever `ψ` is a non-implication formula distinct from `var a` and `¬(var a)`, no derivation in
$\mathcal{F}_{\mathbf{M}}$ from a context included in `{var a, ¬(var a), (var a → ψ) → ψ}` can
conclude `ψ` or `var a → ψ`. -/
theorem dns1_inversion_lemma_gen (a : α) (ψ : CoreFormula α)
    (h₁ : ψ ≠ CoreFormula.var a) (h₂ : ψ ≠ (CoreFormula.var a).neg)
    (h₃ : ∀ φ₁ φ₂ : CoreFormula α, ψ ≠ φ₁.impl φ₂)
    {r : CoreReading} {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (hd : CoreDerivable r Γ C) (hr : r = .minimal)
    (hΓ : ∀ χ ∈ Γ, χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
      χ = ((CoreFormula.var a).impl ψ).impl ψ) :
    C ≠ some ψ ∧ C ≠ some ((CoreFormula.var a).impl ψ) := by
  have hne_self : ψ ≠ ((CoreFormula.var a).impl ψ).impl ψ := fun h ↦ by
    have hdeg := congrArg CoreFormula.degree h
    simp only [CoreFormula.degree_impl] at hdeg
    omega
  have hne_imp : (CoreFormula.var a).impl ψ ≠ ((CoreFormula.var a).impl ψ).impl ψ := fun h ↦ by
    have hdeg := congrArg CoreFormula.degree h
    simp only [CoreFormula.degree_impl] at hdeg
    omega
  revert hr hΓ
  induction hd with
  | ax _ h =>
    intro _ hΓ
    rcases hΓ _ h with hχ | hχ | hχ <;> subst hχ
    · exact ⟨fun hc ↦ h₁ (Option.some.inj hc).symm, fun hc ↦ nomatch hc⟩
    · exact ⟨fun hc ↦ h₂ (Option.some.inj hc).symm, fun hc ↦ nomatch hc⟩
    · exact ⟨fun hc ↦ hne_self (Option.some.inj hc).symm,
        fun hc ↦ hne_imp (Option.some.inj hc).symm⟩
  | negL _ _ _ _ =>
    intro _ _
    exact ⟨nofun, nofun⟩
  | impR φ₀ ψ₀ _ ih =>
    intro hr hΓ
    refine ⟨fun hc ↦ h₃ φ₀ ψ₀ (Option.some.inj hc).symm, fun hc ↦ ?_⟩
    rcases CoreFormula.impl.inj (Option.some.inj hc) with ⟨rfl, hψ₀⟩
    have hΓ' : ∀ χ ∈ (CoreFormula.var a :: _),
        χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
          χ = ((CoreFormula.var a).impl ψ).impl ψ := fun χ hχ ↦ by
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact Or.inl rfl
      · exact hΓ χ hχ'
    exact (ih hr hΓ').1 (congrArg some hψ₀)
  | impL φ₀ ψ₀ h _ _ ih₁ _ =>
    intro hr hΓ
    rcases hΓ _ h with hχ | hχ | hχ
    · exact nomatch hχ
    · exact nomatch hχ
    · cases hχ
      exact absurd rfl (ih₁ hr hΓ).2
  | impRCore _ _ _ _ =>
    intro hr _
    exact nomatch hr

/-- Structural inversion lemma (`DNS1_inversion_lemma`, Appendix Block C) for distinct atoms
`a ≠ b`: no derivation in $\mathcal{F}_{\mathbf{M}}$ from a context included in
`{var a, ¬(var a), (var a → var b) → var b}` concludes `var b` or `var a → var b`. -/
theorem dns1_inversion_lemma {a b : α} (hab : a ≠ b) {r : CoreReading}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} (hd : CoreDerivable r Γ C)
    (hr : r = .minimal)
    (hΓ : ∀ χ ∈ Γ, χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
      χ = ((CoreFormula.var a).impl (.var b)).impl (.var b)) :
    C ≠ some (.var b) ∧ C ≠ some ((CoreFormula.var a).impl (.var b)) :=
  dns1_inversion_lemma_gen a (.var b)
    (fun h ↦ hab (CoreFormula.var.inj h).symm) nofun (fun _ _ ↦ nofun) hd hr hΓ

/-- Invertibility of `DNS.1` at the decisive atomic instance in $\mathcal{F}_{\mathbf{M}}$
(`DNS1_invertible_at_decisive_instance_in_ℱ_M`, Appendix Block C). -/
theorem dns1_invertible_at_decisive_instance_minimal {a b : α} (hab : a ≠ b)
    (hd : CoreDerivable .minimal
      [(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg]
      (some (.var b))) :
    CoreDerivable .minimal [CoreFormula.var a, (CoreFormula.var a).neg] (some (.var b)) := by
  have hΓ : ∀ χ ∈ ([(((CoreFormula.var a).impl (.var b)).impl (.var b)),
      (CoreFormula.var a).neg] : List (CoreFormula α)),
      χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
        χ = ((CoreFormula.var a).impl (.var b)).impl (.var b) := fun χ hχ ↦ by
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Or.inr (Or.inr rfl)
    · rcases List.mem_singleton.mp hχ' with rfl
      exact Or.inr (Or.inl rfl)
  exact False.elim ((dns1_inversion_lemma hab hd rfl hΓ).1 rfl)

/-- Underivability in $\mathcal{F}_{\mathbf{M}}$ of the atomic Lewis sequent
`[var a, ¬(var a)] ⊢ var b` for distinct atoms `a ≠ b` (`claim1_holds_in_ℱ_M`,
Appendix Block C). -/
theorem claim1_holds_minimal {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .minimal [CoreFormula.var a, (CoreFormula.var a).neg] (some (.var b)) := by
  intro hd
  have hΓ : ∀ χ ∈ ([CoreFormula.var a, (CoreFormula.var a).neg] : List (CoreFormula α)),
      χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
        χ = ((CoreFormula.var a).impl (.var b)).impl (.var b) := fun χ hχ ↦ by
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Or.inl rfl
    · rcases List.mem_singleton.mp hχ' with rfl
      exact Or.inr (Or.inl rfl)
  exact (dns1_inversion_lemma hab hd rfl hΓ).1 rfl

/-- Underivability in $\mathcal{F}_{\mathbf{M}}$ of the `DNS.1` conclusion at the decisive
atomic instance (`DNS1_conclusion_underivable_in_ℱ_M`, Appendix Block C). -/
theorem dns1_conclusion_underivable_minimal {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .minimal
      [(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg]
      (some (.var b)) := by
  intro hd
  have hΓ : ∀ χ ∈ ([(((CoreFormula.var a).impl (.var b)).impl (.var b)),
      (CoreFormula.var a).neg] : List (CoreFormula α)),
      χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
        χ = ((CoreFormula.var a).impl (.var b)).impl (.var b) := fun χ hχ ↦ by
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Or.inr (Or.inr rfl)
    · rcases List.mem_singleton.mp hχ' with rfl
      exact Or.inr (Or.inl rfl)
  exact (dns1_inversion_lemma hab hd rfl hΓ).1 rfl

/-- Strict *a fortiori* underivability of `{¬(var a), var a} ⊢ var b` in Tennant's strict
calculus for $\mathcal{F}_{\mathbf{M}}$ whenever `a ≠ b`. -/
theorem strict_claim1_holds_minimal {a b : α} (hab : a ≠ b) :
    ¬ StrictCoreDerivable .minimal {(CoreFormula.var a).neg, .var a} (some (.var b)) := by
  intro hd
  apply claim1_holds_minimal hab
  refine hd.toCoreDerivable [CoreFormula.var a, (CoreFormula.var a).neg] fun χ hχ ↦ ?_
  rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [Set.mem_singleton_iff.mp hχ']
    exact List.mem_cons_self

/-- Strict *a fortiori* underivability of `{(var a → var b) → var b, ¬(var a)} ⊢ var b` in
Tennant's strict calculus for $\mathcal{F}_{\mathbf{M}}$ whenever `a ≠ b`. -/
theorem strict_dns1_conclusion_underivable_minimal {a b : α} (hab : a ≠ b) :
    ¬ StrictCoreDerivable .minimal
      {(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg}
      (some (.var b)) := by
  intro hd
  apply dns1_conclusion_underivable_minimal hab
  refine hd.toCoreDerivable
    [(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg]
    fun χ hχ ↦ ?_
  rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
  · exact List.mem_cons_self
  · rw [Set.mem_singleton_iff.mp hχ']
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Underivability in $\mathcal{F}_{\mathbf{M}}$ of the negated-conclusion Lewis sequent
`[var a, ¬(var a)] ⊢ ¬(var b)` for distinct atoms `a ≠ b`. -/
theorem claim2_holds_minimal {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .minimal [CoreFormula.var a, (CoreFormula.var a).neg]
      (some (CoreFormula.var b).neg) := by
  intro hd
  have hΓ : ∀ χ ∈ ([CoreFormula.var a, (CoreFormula.var a).neg] : List (CoreFormula α)),
      χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
        χ = ((CoreFormula.var a).impl (CoreFormula.var b).neg).impl
          (CoreFormula.var b).neg := fun χ hχ ↦ by
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Or.inl rfl
    · rcases List.mem_singleton.mp hχ' with rfl
      exact Or.inr (Or.inl rfl)
  exact (dns1_inversion_lemma_gen a (CoreFormula.var b).neg nofun
    (fun h ↦ hab (CoreFormula.var.inj (CoreFormula.neg.inj h)).symm)
    (fun _ _ ↦ nofun) hd rfl hΓ).1 rfl

/-- Underivability in $\mathcal{F}_{\mathbf{M}}$ of the `DNS.1` conclusion for the
negated-conclusion Lewis sequent when `a ≠ b`. -/
theorem dns1_claim2_conclusion_underivable_minimal {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .minimal
      [(((CoreFormula.var a).impl (CoreFormula.var b).neg).impl (CoreFormula.var b).neg),
        (CoreFormula.var a).neg]
      (some (CoreFormula.var b).neg) := by
  intro hd
  have hΓ : ∀ χ ∈ ([(((CoreFormula.var a).impl (CoreFormula.var b).neg).impl
        (CoreFormula.var b).neg), (CoreFormula.var a).neg] : List (CoreFormula α)),
      χ = CoreFormula.var a ∨ χ = (CoreFormula.var a).neg ∨
        χ = ((CoreFormula.var a).impl (CoreFormula.var b).neg).impl
          (CoreFormula.var b).neg := fun χ hχ ↦ by
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Or.inr (Or.inr rfl)
    · rcases List.mem_singleton.mp hχ' with rfl
      exact Or.inr (Or.inl rfl)
  exact (dns1_inversion_lemma_gen a (CoreFormula.var b).neg nofun
    (fun h ↦ hab (CoreFormula.var.inj (CoreFormula.neg.inj h)).symm)
    (fun _ _ ↦ nofun) hd rfl hΓ).1 rfl

/-- Invertibility of `DNS.1` at the decisive negated-conclusion instance in
$\mathcal{F}_{\mathbf{M}}$ when `a ≠ b`. -/
theorem dns1_claim2_invertible_at_decisive_instance_minimal {a b : α} (hab : a ≠ b)
    (hd : CoreDerivable .minimal
      [(((CoreFormula.var a).impl (CoreFormula.var b).neg).impl (CoreFormula.var b).neg),
        (CoreFormula.var a).neg]
      (some (CoreFormula.var b).neg)) :
    CoreDerivable .minimal [CoreFormula.var a, (CoreFormula.var a).neg]
      (some (CoreFormula.var b).neg) :=
  False.elim (dns1_claim2_conclusion_underivable_minimal hab hd)

/-- Strict *a fortiori* underivability of `{¬(var a), var a} ⊢ ¬(var b)` in Tennant's strict
calculus for $\mathcal{F}_{\mathbf{M}}$ whenever `a ≠ b`. -/
theorem strict_claim2_holds_minimal {a b : α} (hab : a ≠ b) :
    ¬ StrictCoreDerivable .minimal {(CoreFormula.var a).neg, .var a}
      (some (CoreFormula.var b).neg) := by
  intro hd
  apply claim2_holds_minimal hab
  refine hd.toCoreDerivable [CoreFormula.var a, (CoreFormula.var a).neg] fun χ hχ ↦ ?_
  rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [Set.mem_singleton_iff.mp hχ']
    exact List.mem_cons_self

/-- Strict *a fortiori* underivability of
`{(var a → ¬(var b)) → ¬(var b), ¬(var a)} ⊢ ¬(var b)` in Tennant's strict calculus for
$\mathcal{F}_{\mathbf{M}}$ whenever `a ≠ b`. -/
theorem strict_dns1_claim2_conclusion_underivable_minimal {a b : α} (hab : a ≠ b) :
    ¬ StrictCoreDerivable .minimal
      {(((CoreFormula.var a).impl (CoreFormula.var b).neg).impl (CoreFormula.var b).neg),
        (CoreFormula.var a).neg}
      (some (CoreFormula.var b).neg) := by
  intro hd
  apply dns1_claim2_conclusion_underivable_minimal hab
  refine hd.toCoreDerivable
    [(((CoreFormula.var a).impl (CoreFormula.var b).neg).impl (CoreFormula.var b).neg),
      (CoreFormula.var a).neg] fun χ hχ ↦ ?_
  rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
  · exact List.mem_cons_self
  · rw [Set.mem_singleton_iff.mp hχ']
    exact List.mem_cons_of_mem _ List.mem_cons_self

end Papers.arxiv_2606_05953
