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

public import Papers.arxiv_2602_20287.FourEightCalculus
public import Mathlib.Order.Zorn

/-!
# Local Consistency, Lindenbaum Extensions, and Canonical $(8\text{-}4)$-Models

This module develops local and $S$-relativized local consistency for $\mathcal{L}^{\Box,\circ}$
under standard Lean axioms, proves proof by contradiction, world bivalence, propositional
$\mathcal{B}_4^\circ$-preimage maximality, and Lindenbaum's lemma, and constructs both the
three-subalgebra canonical $(8\text{-}4)$-model $\mathcal{M}_S$ over $\{B_0, B_1, B_2\}$ and its
two-subalgebra restriction $\mathcal{M}_S'$ over $\{B_0, B_1\}$.

## Main declarations

- `Papers.arxiv_2602_20287.IsLocallyInconsistent`,
  `Papers.arxiv_2602_20287.IsLocallyConsistent`,
  `Papers.arxiv_2602_20287.IsSigmaLocallyInconsistent`,
  `Papers.arxiv_2602_20287.IsSigmaLocallyConsistent`: pure and $S$-relativized local
  inconsistency and consistency.
- `Papers.arxiv_2602_20287.modalBallProves_of_insert_neg_inconsistent`,
  `Papers.arxiv_2602_20287.modalBallProves_of_isLocallyInconsistent_insert_neg`: proof by
  contradiction from local inconsistency of $S \cup \{\neg \varphi\}$.
- `Papers.arxiv_2602_20287.IsMaxLocalExtension`,
  `Papers.arxiv_2602_20287.IsMaxSigmaExtension`,
  `Papers.arxiv_2602_20287.IsMaxSigmaExtension.mem_or_neg_mem`,
  `Papers.arxiv_2602_20287.exists_isMaxSigmaExtension`,
  `Papers.arxiv_2602_20287.exists_isMaxLocalExtension`: maximal locally consistent extensions,
  world bivalence, and Lindenbaum's lemma.
- `Papers.arxiv_2602_20287.canonicalFrame`,
  `Papers.arxiv_2602_20287.canonicalModel`,
  `Papers.arxiv_2602_20287.twoLatCanonicalFrame`,
  `Papers.arxiv_2602_20287.twoLatCanonicalModel`: three-subalgebra and two-subalgebra canonical
  $(8\text{-}4)$-frames and structures.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 4
  `\label{sec:four-eight-logics}`):
  - Definition 4.1 & Lemma 4.1 (`\label{proofByContradiction}`, lines 466–476):
    `IsLocallyInconsistent`, `IsLocallyConsistent`, `IsSigmaLocallyInconsistent`,
    `IsSigmaLocallyConsistent`, `modalBallProves_of_insert_neg_inconsistent`,
    `modalBallProves_of_isLocallyInconsistent_insert_neg`.
  - Definition 4.2 & Lemmas 4.2–4.3 (`\label{worldbivalence}`, lines 478–497):
    `IsMaxLocalExtension`, `IsMaxSigmaExtension`, `IsMaxSigmaExtension.mem_or_neg_mem`,
    `IsMaxLocalExtension.mem_or_neg_mem`, `exists_isMaxSigmaExtension`,
    `exists_isMaxLocalExtension`.
  - Definition 4.3 & Remark / Corollary 4.1 setup (lines 499–516 & 565–582): `canonicalFrame`,
    `canonicalModel`, `twoLatCanonicalFrame`, `twoLatCanonicalModel`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_20287

universe u

/-! ### Local consistency, relativized local consistency, and Lindenbaum extensions -/

section LocalConsistency

variable {Var : Type u}

/-- Local inconsistency of a set of $\mathcal{L}^{\Box,\circ}$-formulas: some finite nonempty
conjunction of elements of $\Delta$ has a provable negation in `IsModalBallTheorem`. -/
def IsLocallyInconsistent (Δ : Set (ModalBallFormula Var)) : Prop :=
  ∃ (α : ModalBallFormula Var) (l : List (ModalBallFormula Var)),
    α ∈ Δ ∧ (∀ β ∈ l, β ∈ Δ) ∧
      IsModalBallTheorem (ModalBallFormula.conjNonempty α l).neg

lemma isLocallyInconsistent_def (Δ : Set (ModalBallFormula Var)) :
    IsLocallyInconsistent Δ =
      ∃ (α : ModalBallFormula Var) (l : List (ModalBallFormula Var)),
        α ∈ Δ ∧ (∀ β ∈ l, β ∈ Δ) ∧
          IsModalBallTheorem (ModalBallFormula.conjNonempty α l).neg := by rfl

/-- Local consistency of a set of $\mathcal{L}^{\Box,\circ}$-formulas. -/
def IsLocallyConsistent (Δ : Set (ModalBallFormula Var)) : Prop :=
  ¬ IsLocallyInconsistent Δ

lemma isLocallyConsistent_def (Δ : Set (ModalBallFormula Var)) :
    IsLocallyConsistent Δ = ¬ IsLocallyInconsistent Δ := by rfl

/-- Relativized local inconsistency with respect to global premises $S$: either $S$ is globally
inconsistent or some finite nonempty conjunction from $\Delta$ is refuted under
`ModalBallProves S`. -/
def IsSigmaLocallyInconsistent (S Δ : Set (ModalBallFormula Var)) : Prop :=
  (∃ φ : ModalBallFormula Var, ModalBallProves S φ ∧ ModalBallProves S φ.neg) ∨
    ∃ (α : ModalBallFormula Var) (l : List (ModalBallFormula Var)),
      α ∈ Δ ∧ (∀ β ∈ l, β ∈ Δ) ∧
        ModalBallProves S (ModalBallFormula.conjNonempty α l).neg

lemma isSigmaLocallyInconsistent_def (S Δ : Set (ModalBallFormula Var)) :
    IsSigmaLocallyInconsistent S Δ =
      ((∃ φ : ModalBallFormula Var, ModalBallProves S φ ∧ ModalBallProves S φ.neg) ∨
        ∃ (α : ModalBallFormula Var) (l : List (ModalBallFormula Var)),
          α ∈ Δ ∧ (∀ β ∈ l, β ∈ Δ) ∧
            ModalBallProves S (ModalBallFormula.conjNonempty α l).neg) := by rfl

/-- Relativized local consistency with respect to global premises $S$. -/
def IsSigmaLocallyConsistent (S Δ : Set (ModalBallFormula Var)) : Prop :=
  ¬ IsSigmaLocallyInconsistent S Δ

lemma isSigmaLocallyConsistent_def (S Δ : Set (ModalBallFormula Var)) :
    IsSigmaLocallyConsistent S Δ = ¬ IsSigmaLocallyInconsistent S Δ := by rfl

@[simp]
theorem isSigmaLocallyInconsistent_empty_iff {Δ : Set (ModalBallFormula Var)} :
    IsSigmaLocallyInconsistent ∅ Δ ↔ IsLocallyInconsistent Δ := by
  rw [isSigmaLocallyInconsistent_def, isLocallyInconsistent_def]
  simp only [modalBallProves_empty_iff]
  refine ⟨?_, Or.inr⟩
  rintro (⟨φ, h₁, h₂⟩ | h)
  · exact absurd ⟨h₁, h₂⟩ (not_isModalBallTheorem_and_neg φ)
  · exact h

@[simp]
theorem isSigmaLocallyConsistent_empty_iff {Δ : Set (ModalBallFormula Var)} :
    IsSigmaLocallyConsistent ∅ Δ ↔ IsLocallyConsistent Δ := by
  rw [isSigmaLocallyConsistent_def, isLocallyConsistent_def,
    isSigmaLocallyInconsistent_empty_iff]

/-- Characterization of `IsSigmaLocallyInconsistent S Δ` via a finite list `l ⊆ Δ` deriving both a
witness formula `φ₀` and its negation under `conjImp`. -/
theorem isSigmaLocallyInconsistent_iff_exists_list {S Δ : Set (ModalBallFormula Var)}
    (φ₀ : ModalBallFormula Var) :
    IsSigmaLocallyInconsistent S Δ ↔
      ∃ l : List (ModalBallFormula Var), (∀ α ∈ l, α ∈ Δ) ∧
        ModalBallProves S (.conjImp l φ₀) ∧ ModalBallProves S (.conjImp l φ₀.neg) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨φ, h₁, h₂⟩ | ⟨α, l, hα, hl, hneg⟩)
    · refine ⟨[], by simp, ?_, ?_⟩
      · simpa [ModalBallFormula.conjImp_nil] using ModalBallProves.ex_falso h₁ h₂ φ₀
      · simpa [ModalBallFormula.conjImp_nil] using ModalBallProves.ex_falso h₁ h₂ φ₀.neg
    · have hall := (modalBallProves_neg_conjNonempty_iff α l).mp hneg
      refine ⟨α :: l, ?_, hall φ₀, hall φ₀.neg⟩
      intro β hβ
      rcases List.mem_cons.mp hβ with rfl | hm
      · exact hα
      · exact hl β hm
  · rintro ⟨l, hl, h₁, h₂⟩
    cases l with
    | nil =>
      rw [ModalBallFormula.conjImp_nil] at h₁ h₂
      exact Or.inl ⟨φ₀, h₁, h₂⟩
    | cons α rest =>
      refine Or.inr ⟨α, rest, hl α List.mem_cons_self,
        fun β hβ ↦ hl β (List.mem_cons_of_mem α hβ), ?_⟩
      rw [modalBallProves_neg_conjNonempty_iff]
      intro ψ
      have hex : IsModalBallTheorem (φ₀.neg.imp (φ₀.imp ψ)) := by
        simpa using IsModalBallTheorem.b4Subst _ (.exFalso (.var φ₀) (.var ψ))
      exact .conjImp_ap (.conjImp_ap (.conjImp_of_proves (α :: rest) (.thm hex)) h₂) h₁

/-- Finite-list deduction from refutation inconsistency: if `insert φ.neg Δ` is
$S$-locally inconsistent, then some finite list `l ⊆ Δ` proves `.conjImp l φ` under $S$. -/
theorem exists_conjImp_of_insert_neg_inconsistent {S Δ : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var}
    (hinc : IsSigmaLocallyInconsistent S (insert φ.neg Δ)) :
    ∃ l : List (ModalBallFormula Var), (∀ α ∈ l, α ∈ Δ) ∧
      ModalBallProves S (.conjImp l φ) := by
  classical
  obtain ⟨l, hl, hφ, -⟩ := (isSigmaLocallyInconsistent_iff_exists_list φ).mp hinc
  let l' := l.filter (· ≠ φ.neg)
  have hsub : ∀ α ∈ l, α ∈ φ.neg :: l' := by
    intro α hα
    by_cases heq : α = φ.neg
    · exact heq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hα, decide_eq_true heq⟩)
  have hmem : ∀ α ∈ l', α ∈ Δ := by
    intro α hα
    obtain ⟨hαl, hne⟩ := List.mem_filter.mp hα
    rcases hl α hαl with heq | hΔ
    · exact absurd heq (of_decide_eq_true hne)
    · exact hΔ
  have h1 : ModalBallProves S (φ.neg.imp (.conjImp l' φ)) := by
    simpa [ModalBallFormula.conjImp_cons] using ModalBallProves.conjImp_subset hsub hφ
  have h2 : ModalBallProves S (.conjImp l' (φ.neg.imp φ)) :=
    .mp (.thm (isModalBallTheorem_imp_conjImp_swap φ.neg l' φ)) h1
  have hclavius : IsModalBallTheorem ((φ.neg.imp φ).imp φ) := by
    let F : BallFormula (ModalBallFormula Var) := (BallFormula.var φ).neg.imp (.var φ)
    have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var))) (F.imp (.var φ)) := by
      rw [← b4Proves_insert_iff]
      refine B4Proves.by_cases (.var φ) (.hyp (Set.mem_insert _ _)) ?_
      exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _))
    simpa [F] using IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  exact ⟨l', hmem, .conjImp_ap (.conjImp_of_proves l' (.thm hclavius)) h2⟩

/-- Symmetric deduction from positive insertion inconsistency: if `insert φ Δ` is
$S$-locally inconsistent, then some finite list `l ⊆ Δ` proves `.conjImp l φ.neg` under $S$. -/
theorem exists_conjImp_neg_of_insert_inconsistent {S Δ : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var}
    (hinc : IsSigmaLocallyInconsistent S (insert φ Δ)) :
    ∃ l : List (ModalBallFormula Var), (∀ α ∈ l, α ∈ Δ) ∧
      ModalBallProves S (.conjImp l φ.neg) := by
  classical
  obtain ⟨l, hl, -, hneg⟩ := (isSigmaLocallyInconsistent_iff_exists_list φ).mp hinc
  let l' := l.filter (· ≠ φ)
  have hsub : ∀ α ∈ l, α ∈ φ :: l' := by
    intro α hα
    by_cases heq : α = φ
    · exact heq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hα, decide_eq_true heq⟩)
  have hmem : ∀ α ∈ l', α ∈ Δ := by
    intro α hα
    obtain ⟨hαl, hne⟩ := List.mem_filter.mp hα
    rcases hl α hαl with heq | hΔ
    · exact absurd heq (of_decide_eq_true hne)
    · exact hΔ
  have h1 : ModalBallProves S (φ.imp (.conjImp l' φ.neg)) := by
    simpa [ModalBallFormula.conjImp_cons] using ModalBallProves.conjImp_subset hsub hneg
  have h2 : ModalBallProves S (.conjImp l' (φ.imp φ.neg)) :=
    .mp (.thm (isModalBallTheorem_imp_conjImp_swap φ l' φ.neg)) h1
  have hred : IsModalBallTheorem ((φ.imp φ.neg).imp φ.neg) := by
    let F : BallFormula (ModalBallFormula Var) := (BallFormula.var φ).imp (BallFormula.var φ).neg
    let Γ₀ : Set (BallFormula (ModalBallFormula Var)) := insert F ∅
    have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
        (F.imp (BallFormula.var φ).neg) := by
      rw [← b4Proves_insert_iff]
      change B4Proves Γ₀ (BallFormula.var φ).neg
      refine B4Proves.by_contra (Γ := Γ₀) (ψ := .var φ)
        (.dne (.hyp (Set.mem_insert _ _))) ?_
      exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.dne (.hyp (Set.mem_insert _ _)))
    simpa [F] using IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  exact ⟨l', hmem, .conjImp_ap (.conjImp_of_proves l' (.thm hred)) h2⟩

/-- Proof by contradiction for local inconsistency: if `insert φ.neg S` is
$S$-locally inconsistent, then `ModalBallProves S φ`. -/
theorem modalBallProves_of_insert_neg_inconsistent {S : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var}
    (hinc : IsSigmaLocallyInconsistent S (insert φ.neg S)) :
    ModalBallProves S φ := by
  obtain ⟨l, hl, himp⟩ := exists_conjImp_of_insert_neg_inconsistent hinc
  exact .conjImp_mp himp (fun α hα ↦ .hyp (hl α hα))

/-- Specialization of proof by contradiction to pure local inconsistency
(`IsLocallyInconsistent`). -/
theorem modalBallProves_of_isLocallyInconsistent_insert_neg {S : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var}
    (hinc : IsLocallyInconsistent (insert φ.neg S)) :
    ModalBallProves S φ := by
  refine modalBallProves_of_insert_neg_inconsistent ?_
  exact ((isSigmaLocallyInconsistent_empty_iff.mpr hinc).elim
    (fun ⟨ψ, h₁, h₂⟩ ↦ Or.inl ⟨ψ, h₁.mono (Set.empty_subset S), h₂.mono (Set.empty_subset S)⟩)
    (fun ⟨α, l, hα, hl, hneg⟩ ↦ Or.inr ⟨α, l, hα, hl, hneg.mono (Set.empty_subset S)⟩))

/-- Contrapositive consistency lemma: if `¬ ModalBallProves S φ`, then `insert φ.neg S` is
$S$-locally consistent. -/
theorem isSigmaLocallyConsistent_insert_neg_of_not_proves {S : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var} (hn : ¬ ModalBallProves S φ) :
    IsSigmaLocallyConsistent S (insert φ.neg S) :=
  fun hinc ↦ hn (modalBallProves_of_insert_neg_inconsistent hinc)

/-- Maximal locally consistent extension of $\Delta$ (under pure `IsLocallyConsistent`). -/
def IsMaxLocalExtension (Δ Λ : Set (ModalBallFormula Var)) : Prop :=
  Δ ⊆ Λ ∧ IsLocallyConsistent Λ ∧ ∀ U : Set (ModalBallFormula Var), Λ ⊂ U →
    IsLocallyInconsistent U

lemma isMaxLocalExtension_def (Δ Λ : Set (ModalBallFormula Var)) :
    IsMaxLocalExtension Δ Λ =
      (Δ ⊆ Λ ∧ IsLocallyConsistent Λ ∧ ∀ U : Set (ModalBallFormula Var), Λ ⊂ U →
        IsLocallyInconsistent U) := by rfl

/-- Maximal $S$-locally consistent extension of $\Delta$. -/
def IsMaxSigmaExtension (S Δ Λ : Set (ModalBallFormula Var)) : Prop :=
  Δ ⊆ Λ ∧ IsSigmaLocallyConsistent S Λ ∧
    ∀ U : Set (ModalBallFormula Var), Λ ⊂ U → IsSigmaLocallyInconsistent S U

lemma isMaxSigmaExtension_def (S Δ Λ : Set (ModalBallFormula Var)) :
    IsMaxSigmaExtension S Δ Λ =
      (Δ ⊆ Λ ∧ IsSigmaLocallyConsistent S Λ ∧
        ∀ U : Set (ModalBallFormula Var), Λ ⊂ U → IsSigmaLocallyInconsistent S U) := by rfl

@[simp]
theorem isMaxSigmaExtension_empty_iff {Δ Λ : Set (ModalBallFormula Var)} :
    IsMaxSigmaExtension ∅ Δ Λ ↔ IsMaxLocalExtension Δ Λ := by
  simp [isMaxSigmaExtension_def, isMaxLocalExtension_def]

/-- World bivalence for maximal $S$-locally consistent extensions: for every formula $\varphi$,
either $\varphi \in \Lambda$ or $\neg \varphi \in \Lambda$. -/
theorem IsMaxSigmaExtension.mem_or_neg_mem {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) (φ : ModalBallFormula Var) :
    φ ∈ Λ ∨ φ.neg ∈ Λ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨hn₁, hn₂⟩ := h
  have hinc₁ : IsSigmaLocallyInconsistent S (insert φ Λ) :=
    hΛ.2.2 (insert φ Λ) ⟨Set.subset_insert φ Λ, fun hs ↦ hn₁ (hs (Set.mem_insert φ Λ))⟩
  have hinc₂ : IsSigmaLocallyInconsistent S (insert φ.neg Λ) :=
    hΛ.2.2 (insert φ.neg Λ)
      ⟨Set.subset_insert φ.neg Λ, fun hs ↦ hn₂ (hs (Set.mem_insert φ.neg Λ))⟩
  obtain ⟨l₁, hl₁, hp₁⟩ := exists_conjImp_neg_of_insert_inconsistent hinc₁
  obtain ⟨l₂, hl₂, hp₂⟩ := exists_conjImp_of_insert_neg_inconsistent hinc₂
  have hboth : IsSigmaLocallyInconsistent S Λ := by
    rw [isSigmaLocallyInconsistent_iff_exists_list φ]
    refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
    · intro α hα
      rcases List.mem_append.mp hα with hm | hm
      · exact hl₁ α hm
      · exact hl₂ α hm
    · exact .conjImp_subset (fun _ hm ↦ List.mem_append_right l₁ hm) hp₂
    · exact .conjImp_subset (fun _ hm ↦ List.mem_append_left l₂ hm) hp₁
  exact hΛ.2.1 hboth

/-- World bivalence for maximal locally consistent extensions (`IsMaxLocalExtension`). -/
theorem IsMaxLocalExtension.mem_or_neg_mem {Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxLocalExtension Δ Λ) (φ : ModalBallFormula Var) :
    φ ∈ Λ ∨ φ.neg ∈ Λ :=
  (isMaxSigmaExtension_empty_iff.mpr hΛ).mem_or_neg_mem φ

theorem IsMaxSigmaExtension.conjImp_mem {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {l : List (ModalBallFormula Var)}
    (hl : ∀ α ∈ l, α ∈ Λ) {φ : ModalBallFormula Var}
    (hp : ModalBallProves S (.conjImp l φ)) : φ ∈ Λ := by
  rcases hΛ.mem_or_neg_mem φ with h | hneg
  · exact h
  · exfalso
    refine hΛ.2.1 ((isSigmaLocallyInconsistent_iff_exists_list φ).mpr ⟨φ.neg :: l, ?_, ?_, ?_⟩)
    · intro α hα
      rcases List.mem_cons.mp hα with rfl | hm
      · exact hneg
      · exact hl α hm
    · exact .conjImp_subset (fun α hα ↦ List.mem_cons_of_mem _ hα) hp
    · exact .thm (isModalBallTheorem_conjImp_mem List.mem_cons_self)

theorem IsMaxSigmaExtension.proves_mem {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ : ModalBallFormula Var}
    (hp : ModalBallProves S φ) : φ ∈ Λ :=
  hΛ.conjImp_mem (l := []) (by simp) (by simpa [ModalBallFormula.conjImp_nil] using hp)

theorem IsMaxSigmaExtension.thm_mem {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ : ModalBallFormula Var}
    (ht : IsModalBallTheorem φ) : φ ∈ Λ :=
  hΛ.proves_mem (.thm ht)

theorem IsMaxSigmaExtension.subset_global {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) : S ⊆ Λ :=
  fun _ hγ ↦ hΛ.proves_mem (.hyp hγ)

theorem IsMaxSigmaExtension.notMem_iff_neg_mem {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ : ModalBallFormula Var} :
    φ ∉ Λ ↔ φ.neg ∈ Λ := by
  refine ⟨fun hn ↦ (hΛ.mem_or_neg_mem φ).resolve_left hn, fun hneg hpos ↦ hΛ.2.1 ?_⟩
  rw [isSigmaLocallyInconsistent_iff_exists_list φ]
  refine ⟨[φ, φ.neg], ?_, ?_, ?_⟩
  · intro α hα
    rcases List.mem_cons.mp hα with rfl | hm
    · exact hpos
    · rcases List.mem_singleton.mp hm with rfl
      exact hneg
  · exact .thm (isModalBallTheorem_conjImp_mem List.mem_cons_self)
  · exact .thm (isModalBallTheorem_conjImp_mem (List.mem_cons_of_mem _ List.mem_cons_self))

theorem IsMaxSigmaExtension.and_mem_iff {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ ψ : ModalBallFormula Var} :
    φ.and ψ ∈ Λ ↔ φ ∈ Λ ∧ ψ ∈ Λ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have ht : IsModalBallTheorem (.conjImp [φ.and ψ] φ) := by
      simpa using IsModalBallTheorem.b4Subst _ (.andElimLeft (.var φ) (.var ψ))
    exact hΛ.conjImp_mem (by simp [h]) (.thm ht)
  · have ht : IsModalBallTheorem (.conjImp [φ.and ψ] ψ) := by
      simpa using IsModalBallTheorem.b4Subst _ (.andElimRight (.var φ) (.var ψ))
    exact hΛ.conjImp_mem (by simp [h]) (.thm ht)
  · have ht : IsModalBallTheorem (.conjImp [φ, ψ] (φ.and ψ)) := by
      simpa using IsModalBallTheorem.b4Subst _ (.andIntro (.var φ) (.var ψ))
    exact hΛ.conjImp_mem
      (by intro α hα; simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
          rcases hα with rfl | rfl <;> assumption)
      (.thm ht)

theorem IsMaxSigmaExtension.or_mem_iff {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ ψ : ModalBallFormula Var} :
    φ.or ψ ∈ Λ ↔ φ ∈ Λ ∨ ψ ∈ Λ := by
  refine ⟨fun hor ↦ ?_, ?_⟩
  · by_contra h
    rw [not_or] at h
    have hn₁ := hΛ.notMem_iff_neg_mem.mp h.1
    have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
        (((BallFormula.var φ).or (.var ψ)).imp ((BallFormula.var φ).neg.imp (.var ψ))) := by
      rw [← b4Proves_insert_iff, ← b4Proves_insert_iff]
      refine B4Proves.or_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_ ?_
      · exact .ex_falso (.hyp (Set.mem_insert _ _))
          (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.var ψ)
      · exact .hyp (Set.mem_insert _ _)
    have ht : IsModalBallTheorem (.conjImp [φ.or ψ, φ.neg] ψ) := by
      simpa using IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
    have hψ : ψ ∈ Λ := hΛ.conjImp_mem
      (by intro α hα; simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
          rcases hα with rfl | rfl <;> assumption)
      (.thm ht)
    exact h.2 hψ
  · rintro (h₁ | h₂)
    · have ht : IsModalBallTheorem (.conjImp [φ] (φ.or ψ)) := by
        simpa using IsModalBallTheorem.b4Subst _ (.orIntroLeft (.var φ) (.var ψ))
      exact hΛ.conjImp_mem (by simp [h₁]) (.thm ht)
    · have ht : IsModalBallTheorem (.conjImp [ψ] (φ.or ψ)) := by
        simpa using IsModalBallTheorem.b4Subst _ (.orIntroRight (.var φ) (.var ψ))
      exact hΛ.conjImp_mem (by simp [h₂]) (.thm ht)

theorem IsMaxSigmaExtension.imp_mem_iff {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ ψ : ModalBallFormula Var} :
    φ.imp ψ ∈ Λ ↔ (φ ∈ Λ → ψ ∈ Λ) := by
  rw [ModalBallFormula.imp_def, hΛ.or_mem_iff, ← hΛ.notMem_iff_neg_mem]
  tauto

/-- Preimage of any maximal $S$-locally consistent set $\Lambda$ under `BallFormula.substModal`
is a maximally consistent propositional $\mathcal{B}_4^\circ$-extension. -/
theorem IsMaxSigmaExtension.isMaxB4Extension_preimage_substModal
    [Nonempty (ModalBallFormula Var)]
    {S Δ Λ : Set (ModalBallFormula Var)} (hΛ : IsMaxSigmaExtension S Δ Λ) :
    IsMaxB4Extension (BallFormula.substModal ⁻¹' Λ) (BallFormula.substModal ⁻¹' Λ) := by
  have : Nonempty (BallFormula (ModalBallFormula Var)) :=
    ⟨.var (Classical.arbitrary (ModalBallFormula Var))⟩
  have hclosed : ∀ {Φ : BallFormula (ModalBallFormula Var)},
      B4Proves (BallFormula.substModal ⁻¹' Λ) Φ → Φ.substModal ∈ Λ := by
    intro Φ hp
    obtain ⟨F, hsub, hpF⟩ := b4Proves_iff_exists_finset.mp hp
    classical
    have hb : B4Proves {Ψ | Ψ ∈ F.toList} Φ :=
      hpF.mono fun Ψ hΨ ↦ Finset.mem_toList.mpr hΨ
    have ht := isModalBallTheorem_conjImp_of_b4Proves hb
    refine hΛ.conjImp_mem (l := F.toList.map BallFormula.substModal) ?_ (.thm ht)
    intro α hα
    obtain ⟨Ψ, hΨ, rfl⟩ := List.mem_map.mp hα
    exact hsub (Finset.mem_toList.mp hΨ)
  refine ⟨Set.Subset.rfl, ?_, fun hp ↦ hclosed hp, ?_⟩
  · rw [isB4Consistent_iff_forall_not_and_neg]
    intro Φ ⟨h₁, h₂⟩
    have h₂' : Φ.substModal.neg ∈ Λ := by
      simpa [BallFormula.substModal_neg] using hclosed h₂
    exact hΛ.notMem_iff_neg_mem.mpr h₂' (hclosed h₁)
  · intro U hsub hU
    refine Set.Subset.antisymm hsub fun Φ hΦU ↦ ?_
    by_contra hΦnot
    have hneg : Φ.neg ∈ BallFormula.substModal ⁻¹' Λ := by
      simpa [Set.mem_preimage, BallFormula.substModal_neg] using
        hΛ.notMem_iff_neg_mem.mp hΦnot
    exact (isB4Consistent_iff_forall_not_and_neg.mp hU) Φ ⟨.hyp hΦU, .hyp (hsub hneg)⟩

private lemma exists_superset_mem_chain_of_list {T : Type*} {c : Set (Set T)}
    (hne : c.Nonempty) (hdir : DirectedOn (· ⊆ ·) c) {l : List T}
    (hl : ∀ x ∈ l, x ∈ ⋃₀ c) :
    ∃ u ∈ c, ∀ x ∈ l, x ∈ u := by
  induction l with
  | nil =>
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, by simp⟩
  | cons a rest ih =>
    obtain ⟨u₁, hu₁, ha⟩ := Set.mem_sUnion.mp (hl a List.mem_cons_self)
    obtain ⟨u₂, hu₂, hrest⟩ := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    obtain ⟨u, hu, hsub₁, hsub₂⟩ := hdir u₁ hu₁ u₂ hu₂
    refine ⟨u, hu, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hsub₁ ha
    · exact hsub₂ (hrest x hm)

/-- Lindenbaum's lemma for $S$-local consistency: every $S$-locally consistent set $\Delta$
extends to a maximal $S$-locally consistent set $\Lambda$. -/
theorem exists_isMaxSigmaExtension {S Δ : Set (ModalBallFormula Var)}
    (hcons : IsSigmaLocallyConsistent S Δ) :
    ∃ Λ : Set (ModalBallFormula Var), IsMaxSigmaExtension S Δ Λ := by
  let P : Set (Set (ModalBallFormula Var)) := {U | Δ ⊆ U ∧ IsSigmaLocallyConsistent S U}
  have hΔ : Δ ∈ P := ⟨Set.Subset.rfl, hcons⟩
  obtain ⟨Λ, hΔΛ, hmax⟩ := zorn_subset_nonempty P
    (fun c hcP hchain hne ↦ by
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun u hu ↦ Set.subset_sUnion_of_mem hu⟩
      · obtain ⟨u₀, hu₀⟩ := hne
        exact (hcP hu₀).1.trans (Set.subset_sUnion_of_mem hu₀)
      · rintro (hglob | ⟨α, l, hα, hl, hneg⟩)
        · obtain ⟨u₀, hu₀⟩ := hne
          exact (hcP hu₀).2 (Or.inl hglob)
        · have hall : ∀ x ∈ α :: l, x ∈ ⋃₀ c := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hm
            · exact hα
            · exact hl x hm
          obtain ⟨u, hu, hmem⟩ := exists_superset_mem_chain_of_list hne hchain.directedOn hall
          exact (hcP hu).2 (Or.inr ⟨α, l, hmem α List.mem_cons_self,
            fun β hβ ↦ hmem β (List.mem_cons_of_mem α hβ), hneg⟩))
    Δ hΔ
  refine ⟨Λ, hΔΛ, hmax.prop.2, fun U hss ↦ ?_⟩
  by_contra hconsU
  have hUP : U ∈ P := ⟨hΔΛ.trans hss.1, hconsU⟩
  exact hss.2 (hmax.le_of_ge hUP hss.1)

/-- Lindenbaum's lemma for pure local consistency (`IsLocallyConsistent`). -/
theorem exists_isMaxLocalExtension {Δ : Set (ModalBallFormula Var)}
    (hcons : IsLocallyConsistent Δ) :
    ∃ Λ : Set (ModalBallFormula Var), IsMaxLocalExtension Δ Λ := by
  obtain ⟨Λ, hΛ⟩ := exists_isMaxSigmaExtension (S := ∅)
    (isSigmaLocallyConsistent_empty_iff.mpr hcons)
  exact ⟨Λ, isMaxSigmaExtension_empty_iff.mp hΛ⟩

end LocalConsistency

/-! ### Canonical $(8\text{-}4)$-model and two-subalgebra canonical model -/

section CanonicalModels

variable {Var : Type u}

/-- Type of maximal $S$-locally consistent extensions of $S$. -/
abbrev CanonicalExt (S : Set (ModalBallFormula Var)) : Type u :=
  {Λ : Set (ModalBallFormula Var) // IsMaxSigmaExtension S S Λ}

/-- World type `Fin 3 × CanonicalExt S` of the canonical $(8\text{-}4)$-model
with respect to $S$. -/
abbrev CanonicalWorld (S : Set (ModalBallFormula Var)) : Type u :=
  Fin 3 × CanonicalExt S

/-- Canonical accessibility relation on `CanonicalWorld S`: same-subalgebra transitions preserve
all $\Box$-formulas, while distinct-subalgebra transitions preserve classicalized $\varphi \land
\circ \varphi$ witnesses. -/
def canonicalRel (S : Set (ModalBallFormula Var)) :
    SetRel (CanonicalWorld S) (CanonicalWorld S) :=
  {p | if p.1.1 = p.2.1 then
      ∀ φ : ModalBallFormula Var, φ.box ∈ p.1.2.1 → φ ∈ p.2.2.1
    else
      ∀ φ : ModalBallFormula Var, φ.box ∈ p.1.2.1 → φ.and φ.ball ∈ p.2.2.1}

@[simp]
theorem mem_canonicalRel_same {S : Set (ModalBallFormula Var)} {i : Fin 3}
    {Λ₁ Λ₂ : CanonicalExt S} :
    ((i, Λ₁), (i, Λ₂)) ∈ canonicalRel S ↔
      ∀ φ : ModalBallFormula Var, φ.box ∈ Λ₁.1 → φ ∈ Λ₂.1 := by
  simp [canonicalRel]

theorem mem_canonicalRel_diff {S : Set (ModalBallFormula Var)} {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂)
    {Λ₁ Λ₂ : CanonicalExt S} :
    ((i₁, Λ₁), (i₂, Λ₂)) ∈ canonicalRel S ↔
      ∀ φ : ModalBallFormula Var, φ.box ∈ Λ₁.1 → φ.and φ.ball ∈ Λ₂.1 := by
  simp [canonicalRel, hne]

/-- Canonical `FourEightFrame` with respect to an $S$-locally consistent set $S$. -/
noncomputable def canonicalFrame {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) : FourEightFrame (CanonicalWorld S) where
  nonempty_worlds :=
    let ⟨Λ, hΛ⟩ := exists_isMaxSigmaExtension hS
    ⟨(0, ⟨Λ, hΛ⟩)⟩
  rel := canonicalRel S
  lat w := eightFourSubalg w.1
  lat_mem w := mem_eightFourLAT_iff.mpr ⟨w.1, rfl⟩

@[simp]
theorem canonicalFrame_rel {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    (canonicalFrame hS).rel = canonicalRel S := by rfl

@[simp]
theorem canonicalFrame_lat {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : CanonicalWorld S) :
    (canonicalFrame hS).lat w = eightFourSubalg w.1 := by rfl

@[simp]
theorem canonicalFrame_latIdx {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : CanonicalWorld S) :
    (canonicalFrame hS).latIdx w = w.1 :=
  ((canonicalFrame hS).latIdx_eq_iff w w.1).mpr rfl

/-- Canonical variable assignment at world `w = (i, Λ)` into `eightFourSubalg i`. -/
noncomputable def canonicalValuation (S : Set (ModalBallFormula Var))
    (w : CanonicalWorld S) (p : Var) : EightFourVal := by
  classical exact
    if ModalBallFormula.var p ∈ w.2.1 then
      if (ModalBallFormula.var p).ball ∈ w.2.1 then .top else .mid w.1 true
    else
      if (ModalBallFormula.var p).ball ∈ w.2.1 then .bot else .mid w.1 false

theorem canonicalValuation_mem {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : CanonicalWorld S) (p : Var) :
    canonicalValuation S w p ∈ (canonicalFrame hS).lat w := by
  classical
  simp only [canonicalFrame_lat, canonicalValuation]
  by_cases hp : ModalBallFormula.var p ∈ w.2.1 <;>
    by_cases hb : (ModalBallFormula.var p).ball ∈ w.2.1 <;>
    simp [hp, hb]

/-- Canonical $(8\text{-}4)$-model $\mathcal{M}_S$ over the three subalgebras
$\{B_0, B_1, B_2\}$. -/
noncomputable def canonicalModel {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    FourEightModel (CanonicalWorld S) Var where
  toMLFrame := canonicalFrame hS
  val := canonicalValuation S
  val_mem := canonicalValuation_mem hS

theorem canonicalModel_val_eq_top {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) {w : CanonicalWorld S}
    {p : Var} (hp : ModalBallFormula.var p ∈ w.2.1)
    (hb : (ModalBallFormula.var p).ball ∈ w.2.1) :
    (canonicalModel hS).val w p = .top := by
  classical simp [canonicalModel, canonicalValuation, hp, hb]

theorem canonicalModel_val_eq_bot {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) {w : CanonicalWorld S}
    {p : Var} (hp : ModalBallFormula.var p ∉ w.2.1)
    (hb : (ModalBallFormula.var p).ball ∈ w.2.1) :
    (canonicalModel hS).val w p = .bot := by
  classical simp [canonicalModel, canonicalValuation, hp, hb]

theorem canonicalModel_val_eq_mid_true {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) {w : CanonicalWorld S}
    {p : Var} (hp : ModalBallFormula.var p ∈ w.2.1)
    (hb : (ModalBallFormula.var p).ball ∉ w.2.1) :
    (canonicalModel hS).val w p = .mid w.1 true := by
  classical simp [canonicalModel, canonicalValuation, hp, hb]

theorem canonicalModel_val_eq_mid_false {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) {w : CanonicalWorld S}
    {p : Var} (hp : ModalBallFormula.var p ∉ w.2.1)
    (hb : (ModalBallFormula.var p).ball ∉ w.2.1) :
    (canonicalModel hS).val w p = .mid w.1 false := by
  classical simp [canonicalModel, canonicalValuation, hp, hb]

/-- World type `Fin 2 × CanonicalExt S` of the two-subalgebra restriction $\mathcal{M}_S'$ using
only `eightFourSubalg 0` and `eightFourSubalg 1`. -/
abbrev TwoLatCanonicalWorld (S : Set (ModalBallFormula Var)) : Type u :=
  Fin 2 × CanonicalExt S

/-- Embedding of `TwoLatCanonicalWorld S` into `CanonicalWorld S` via `Fin.castSucc`. -/
def TwoLatCanonicalWorld.toCanonical {S : Set (ModalBallFormula Var)}
    (w : TwoLatCanonicalWorld S) : CanonicalWorld S :=
  (w.1.castSucc, w.2)

@[simp]
theorem TwoLatCanonicalWorld.toCanonical_def {S : Set (ModalBallFormula Var)}
    (w : TwoLatCanonicalWorld S) :
    w.toCanonical = (w.1.castSucc, w.2) := by rfl

/-- Two-subalgebra canonical frame restricting `canonicalFrame hS` to `{B₀, B₁}`. -/
noncomputable def twoLatCanonicalFrame {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    FourEightFrame (TwoLatCanonicalWorld S) where
  nonempty_worlds :=
    let ⟨Λ, hΛ⟩ := exists_isMaxSigmaExtension hS
    ⟨(0, ⟨Λ, hΛ⟩)⟩
  rel := {p | (p.1.toCanonical, p.2.toCanonical) ∈ canonicalRel S}
  lat w := eightFourSubalg w.1.castSucc
  lat_mem w := mem_eightFourLAT_iff.mpr ⟨w.1.castSucc, rfl⟩

@[simp]
theorem twoLatCanonicalFrame_rel {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    (twoLatCanonicalFrame hS).rel =
      {p | (p.1.toCanonical, p.2.toCanonical) ∈ canonicalRel S} := by rfl

@[simp]
theorem twoLatCanonicalFrame_lat {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : TwoLatCanonicalWorld S) :
    (twoLatCanonicalFrame hS).lat w = eightFourSubalg w.1.castSucc := by rfl

@[simp]
theorem twoLatCanonicalFrame_latIdx {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : TwoLatCanonicalWorld S) :
    (twoLatCanonicalFrame hS).latIdx w = w.1.castSucc :=
  ((twoLatCanonicalFrame hS).latIdx_eq_iff w w.1.castSucc).mpr rfl

/-- Two-subalgebra canonical $(8\text{-}4)$-model $\mathcal{M}_S'$ restricting `canonicalModel hS`
to worlds with Boolean subalgebras `B₀` and `B₁`. -/
noncomputable def twoLatCanonicalModel {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    FourEightModel (TwoLatCanonicalWorld S) Var where
  toMLFrame := twoLatCanonicalFrame hS
  val w p := canonicalValuation S w.toCanonical p
  val_mem w p := canonicalValuation_mem hS w.toCanonical p

@[simp]
theorem canonicalModel_toMLFrame {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    (canonicalModel hS).toMLFrame = canonicalFrame hS := by rfl

@[simp]
theorem canonicalModel_val {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : CanonicalWorld S) (p : Var) :
    (canonicalModel hS).val w p = canonicalValuation S w p := by rfl

@[simp]
theorem twoLatCanonicalModel_toMLFrame {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    (twoLatCanonicalModel hS).toMLFrame = twoLatCanonicalFrame hS := by rfl

@[simp]
theorem twoLatCanonicalModel_val {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : TwoLatCanonicalWorld S) (p : Var) :
    (twoLatCanonicalModel hS).val w p = canonicalValuation S w.toCanonical p := by rfl

end CanonicalModels

end Papers.arxiv_2602_20287
