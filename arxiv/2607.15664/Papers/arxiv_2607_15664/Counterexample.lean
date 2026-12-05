module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Gorbunov, Mikhail Rybakov, "Semantics
   for the minimal well-determined logic", arXiv:2607.15664, https://arxiv.org/abs/2607.15664v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_15664/README.md.
-/

public import Papers.arxiv_2607_15664.Consequence

/-!
# Minimal Well-Determined Logic: Counterexample to `(WD) => (B2)` without `(C2)`

This module formalizes the counterexample showing that condition `(WD)` alone does not imply `(B2)`
or `(C2)` for a standard, consistent consequence operation on `WFormula ℕ`:

- `{p_0, p_1}*_∧` contains `p_1 ∧ p_0`, whereas `{p_0 ∧ p_1}*_∧` does not
  (`buildsConj_pair_ne_singleton_and`).
- `wdCounterexOp` is a standard (`wdCounterexOp_isStandard`), consistent
  (`wdCounterexOp_isConsistent`) closure operator satisfying `(WD)` for every nonempty finite `Γ`
  (`wdCounterexOp_satisfiesWD`) while violating `(B2)` (`wdCounterexOp_not_b2`) and `(C2)`
  (`wdCounterexOp_empty_not_c2`).

## Main declarations

- `Papers.arxiv_2607_15664.conjSubtrees`,
  `Papers.arxiv_2607_15664.buildsConj_pair_ne_singleton_and`: conjunctive subtrees and
  inequality of `{p_0, p_1}*_∧` and `{p_0 ∧ p_1}*_∧`.
- `Papers.arxiv_2607_15664.counterexL`, `Papers.arxiv_2607_15664.counterexLSet`,
  `Papers.arxiv_2607_15664.wdCounterexOp`,
  `Papers.arxiv_2607_15664.wdCounterexOp_isStandard`,
  `Papers.arxiv_2607_15664.wdCounterexOp_isConsistent`,
  `Papers.arxiv_2607_15664.wdCounterexOp_satisfiesWD`,
  `Papers.arxiv_2607_15664.wdCounterexOp_not_b2`,
  `Papers.arxiv_2607_15664.wdCounterexOp_empty_not_c2`: standard consistent closure operator
  satisfying `(WD)` while violating `(B2)` and `(C2)`.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:3` (lines 543–558, discussion of
  `eq:WD` vs `(B1)`–`(B2)`).

## Formalization Notes

In `sec:3` (lines 543–558), the source asserts $\{\alpha, \beta\}^\ast_\wedge =
\{\alpha \wedge \beta\}^\ast_\wedge$ to deduce `(B2)` from `(WD)` for an arbitrary consequence
operation. Because $\Gamma^\ast_\wedge$ consists of conjunctions built from formulas in $\Gamma$,
$\{p_0, p_1\}^\ast_\wedge$ contains $p_1 \wedge p_0$ whereas $\{p_0 \wedge p_1\}^\ast_\wedge$ does
not (`buildsConj_pair_ne_singleton_and`). Moreover, `wdCounterexOp` is a standard, consistent
consequence operator satisfying `(WD)` (`wdCounterexOp_satisfiesWD`) for which
$C(\{p_0 \wedge p_1\}) \neq C(\{p_0, p_1\})$ (`wdCounterexOp_not_b2`) and
$p_0 \to p_0 \wedge p_0 \notin C(\varnothing)$ (`wdCounterexOp_empty_not_c2`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

section ConjSubtrees

variable {α : Type u} [DecidableEq α]

/-- Finite set $S(\varphi)$ of conjunctive subtrees of $\varphi$, containing $\varphi$ itself and,
whenever $\varphi = \varphi_1 \wedge \varphi_2$, recursively all conjunctive subtrees of
$\varphi_1$ and $\varphi_2$. -/
def conjSubtrees : WFormula α → Finset (WFormula α)
  | WFormula.var a => {WFormula.var a}
  | WFormula.imp φ ψ => {WFormula.imp φ ψ}
  | WFormula.and φ ψ => insert (WFormula.and φ ψ) (conjSubtrees φ ∪ conjSubtrees ψ)

lemma conjSubtrees_def (φ : WFormula α) :
    conjSubtrees φ = match φ with
      | WFormula.var a => {WFormula.var a}
      | WFormula.imp ψ χ => {WFormula.imp ψ χ}
      | WFormula.and ψ χ => insert (WFormula.and ψ χ) (conjSubtrees ψ ∪ conjSubtrees χ) := by
  cases φ <;> rfl

@[simp, grind =]
lemma conjSubtrees_var (a : α) : conjSubtrees (WFormula.var a) = {WFormula.var a} := rfl

@[simp, grind =]
lemma conjSubtrees_imp (φ ψ : WFormula α) :
    conjSubtrees (WFormula.imp φ ψ) = {WFormula.imp φ ψ} := rfl

@[simp, grind =]
lemma conjSubtrees_and (φ ψ : WFormula α) :
    conjSubtrees (WFormula.and φ ψ) =
      insert (WFormula.and φ ψ) (conjSubtrees φ ∪ conjSubtrees ψ) := rfl

/-- Every formula belongs to its own set of conjunctive subtrees. -/
@[simp]
theorem self_mem_conjSubtrees (φ : WFormula α) : φ ∈ conjSubtrees φ := by
  cases φ <;> simp

/-- Conjunctive subtrees are transitive: if `ψ ∈ conjSubtrees φ`, then
`conjSubtrees ψ ⊆ conjSubtrees φ`. -/
theorem conjSubtrees_subset_of_mem {φ ψ : WFormula α} (h : ψ ∈ conjSubtrees φ) :
    conjSubtrees ψ ⊆ conjSubtrees φ := by
  induction φ with
  | var _ =>
    simp only [conjSubtrees_var, Finset.mem_singleton] at h; rw [h]
  | imp _ _ =>
    simp only [conjSubtrees_imp, Finset.mem_singleton] at h; rw [h]
  | and _ _ ih₁ ih₂ =>
    simp only [conjSubtrees_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Substitutions map conjunctive subtrees into conjunctive subtrees of the substituted formula. -/
theorem subst_mem_conjSubtrees (ε : WSubst α) {φ ψ : WFormula α} (h : ψ ∈ conjSubtrees φ) :
    ψ.subst ε ∈ conjSubtrees (φ.subst ε) := by
  induction φ with
  | var _ =>
    simp only [conjSubtrees_var, Finset.mem_singleton] at h
    rw [h]; exact self_mem_conjSubtrees _
  | imp _ _ =>
    simp only [conjSubtrees_imp, Finset.mem_singleton] at h
    rw [h]; exact self_mem_conjSubtrees _
  | and _ _ ih₁ ih₂ =>
    simp only [conjSubtrees_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact self_mem_conjSubtrees _
    · simp only [WFormula.subst_and, conjSubtrees_and, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (ih₁ h))
    · simp only [WFormula.subst_and, conjSubtrees_and, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ih₂ h))

/-- Every member of `Γ` is a conjunctive subtree of any formula `φ` with `BuildsConj Γ φ`. -/
theorem subset_conjSubtrees_of_buildsConj {Γ : Finset (WFormula α)} {φ : WFormula α}
    (h : BuildsConj Γ φ) : Γ ⊆ conjSubtrees φ := by
  induction h with
  | single ψ =>
    intro χ hχ
    simp only [Finset.mem_singleton] at hχ
    rw [hχ]; exact self_mem_conjSubtrees ψ
  | and _ _ ih₁ ih₂ =>
    intro χ hχ
    simp only [Finset.mem_union] at hχ
    simp only [conjSubtrees_and, Finset.mem_insert, Finset.mem_union]
    exact hχ.elim (fun h₁ ↦ Or.inr (Or.inl (ih₁ h₁))) (fun h₂ ↦ Or.inr (Or.inr (ih₂ h₂)))

private lemma size_ge_of_buildsConj {Γ : Finset (WFormula α)} {φ ψ : WFormula α}
    (h : BuildsConj Γ φ) (hψ : ψ ∈ Γ) : ψ.size ≤ φ.size := by
  induction h with
  | single _ =>
    simp only [Finset.mem_singleton] at hψ; rw [hψ]
  | and _ _ ih₁ ih₂ =>
    simp only [Finset.mem_union] at hψ
    simp only [WFormula.size_and]
    rcases hψ with hψ | hψ
    · have hle := ih₁ hψ; omega
    · have hle := ih₂ hψ; omega

end ConjSubtrees

/-- `{p_0, p_1}*_∧` contains `p_1 ∧ p_0`, whereas `{p_0 ∧ p_1}*_∧` does not contain `p_1 ∧ p_0`. -/
theorem buildsConj_pair_ne_singleton_and :
    BuildsConj {WFormula.var 0, WFormula.var 1} ((WFormula.var 1).and (WFormula.var 0)) ∧
    ¬ BuildsConj {(WFormula.var 0).and (WFormula.var 1)}
        ((WFormula.var 1).and (WFormula.var 0)) := by
  constructor
  · have hEq : ({WFormula.var 1} ∪ {WFormula.var 0} : Finset (WFormula ℕ)) =
        {WFormula.var 0, WFormula.var 1} := by ext χ; simp [or_comm]
    rw [← hEq]
    exact BuildsConj.and (BuildsConj.single (WFormula.var 1)) (BuildsConj.single (WFormula.var 0))
  · intro h
    generalize hΓ : ({(WFormula.var 0).and (WFormula.var 1)} : Finset (WFormula ℕ)) = Γ at h
    generalize hφ : (WFormula.var 1).and (WFormula.var 0) = φ at h
    cases h with
    | single =>
      rw [Finset.singleton_inj] at hΓ
      rw [← hΓ] at hφ
      nomatch hφ
    | @and Γ₁ Γ₂ φ₁ φ₂ h₁ _ =>
      injection hφ with hφ₁ _
      subst hφ₁
      rcases buildsConj_nonempty h₁ with ⟨ψ, hψ⟩
      have hψMem : ψ ∈ ({(WFormula.var 0).and (WFormula.var 1)} : Finset (WFormula ℕ)) := by
        rw [hΓ]
        exact Finset.mem_union_left Γ₂ hψ
      simp only [Finset.mem_singleton] at hψMem
      subst hψMem
      have hle := size_ge_of_buildsConj h₁ hψ
      simp at hle

/-- Boolean membership test for the counterexample tautology set `counterexLSet`: an implication
`φ → γ` belongs to `counterexLSet` iff `γ ∈ conjSubtrees φ` or `γ` itself belongs to
`counterexLSet`, while variables and conjunctions evaluate to `false`. -/
def counterexL : WFormula ℕ → Bool
  | WFormula.var _ => false
  | WFormula.and _ _ => false
  | WFormula.imp φ γ => decide (γ ∈ conjSubtrees φ) || counterexL γ

lemma counterexL_def (φ : WFormula ℕ) :
    counterexL φ = match φ with
      | WFormula.var _ => false
      | WFormula.and _ _ => false
      | WFormula.imp ψ γ => decide (γ ∈ conjSubtrees ψ) || counterexL γ := by
  cases φ <;> rfl

@[simp, grind =] lemma counterexL_var (n : ℕ) : counterexL (WFormula.var n) = false := rfl
@[simp, grind =]
lemma counterexL_and (φ ψ : WFormula ℕ) : counterexL (WFormula.and φ ψ) = false := rfl

@[simp, grind =]
lemma counterexL_imp (φ γ : WFormula ℕ) :
    counterexL (WFormula.imp φ γ) = (decide (γ ∈ conjSubtrees φ) || counterexL γ) := rfl

/-- Tautology set of the `(WD)`-without-`(B2)` counterexample consequence operator. -/
def counterexLSet : Set (WFormula ℕ) :=
  {φ | counterexL φ = true}

lemma counterexLSet_def : counterexLSet = {φ | counterexL φ = true} := rfl

@[simp, grind =]
lemma mem_counterexLSet_iff {φ : WFormula ℕ} :
    φ ∈ counterexLSet ↔ counterexL φ = true := Iff.rfl

/-- Atomic variables do not belong to `counterexLSet`. -/
theorem var_notMem_counterexLSet (n : ℕ) : WFormula.var n ∉ counterexLSet := by simp

/-- Binary conjunctions do not belong to `counterexLSet`. -/
theorem and_notMem_counterexLSet (φ ψ : WFormula ℕ) : WFormula.and φ ψ ∉ counterexLSet := by simp

@[grind =]
lemma imp_mem_counterexLSet_iff {φ γ : WFormula ℕ} :
    WFormula.imp φ γ ∈ counterexLSet ↔ γ ∈ conjSubtrees φ ∨ γ ∈ counterexLSet := by simp

/-- `counterexLSet` is closed under all propositional substitutions. -/
theorem counterexLSet_isInvariant : IsInvariant counterexLSet := by
  rw [isInvariant_iff]
  intro ε φ hφ
  induction φ with
  | var _ => simp at hφ
  | and _ _ _ _ => simp at hφ
  | imp _ _ _ ihγ =>
    rw [imp_mem_counterexLSet_iff] at hφ
    rw [WFormula.subst_imp, imp_mem_counterexLSet_iff]
    exact hφ.elim (fun hSub ↦ Or.inl (subst_mem_conjSubtrees ε hSub)) (fun hγ ↦ Or.inr (ihγ hγ))

/-- If `γ ∈ counterexLSet`, then `conjSubtrees γ ⊆ counterexLSet`. -/
theorem conjSubtrees_subset_counterexLSet {γ : WFormula ℕ} (hγ : γ ∈ counterexLSet) :
    (conjSubtrees γ : Set (WFormula ℕ)) ⊆ counterexLSet := by
  cases γ with
  | var _ => simp at hγ
  | and _ _ => simp at hγ
  | imp _ _ =>
    intro χ hχ
    simp only [Finset.mem_coe, conjSubtrees_imp, Finset.mem_singleton] at hχ
    rwa [hχ]

/-- Standard consistent consequence operator on `Set (WFormula ℕ)` satisfying `(WD)` while
failing `(B2)` and `(C2)`: `C(X) = counterexLSet ∪ ⋃_{φ ∈ X} conjSubtrees φ`. -/
def wdCounterexOp : ClosureOperator (Set (WFormula ℕ)) :=
  ClosureOperator.mk₂
    (fun X ↦ counterexLSet ∪ ⋃ φ ∈ X, (conjSubtrees φ : Set (WFormula ℕ)))
    (fun _ φ hφ ↦ Or.inr (Set.mem_biUnion hφ (self_mem_conjSubtrees φ)))
    (by
      intro X Y hXY ψ hψ
      rcases hψ with hL | hU
      · exact Or.inl hL
      · rw [Set.mem_iUnion₂] at hU
        rcases hU with ⟨φ, hφX, hψSub⟩
        rcases hXY hφX with hφL | hφU
        · exact Or.inl (conjSubtrees_subset_counterexLSet hφL hψSub)
        · rw [Set.mem_iUnion₂] at hφU
          rcases hφU with ⟨θ, hθY, hφSub⟩
          exact Or.inr (Set.mem_biUnion hθY (conjSubtrees_subset_of_mem hφSub hψSub)))

lemma wdCounterexOp_def (X : Set (WFormula ℕ)) :
    wdCounterexOp X = counterexLSet ∪ ⋃ φ ∈ X, (conjSubtrees φ : Set (WFormula ℕ)) := rfl

@[simp, grind =]
lemma mem_wdCounterexOp_iff {X : Set (WFormula ℕ)} {ψ : WFormula ℕ} :
    ψ ∈ wdCounterexOp X ↔ ψ ∈ counterexLSet ∨ ∃ φ ∈ X, ψ ∈ conjSubtrees φ := by
  simp [wdCounterexOp_def]

@[simp, grind =]
lemma wdCounterexOp_empty : wdCounterexOp ∅ = counterexLSet := by ext; simp

/-- `wdCounterexOp` is a standard consequence operation (`(A4)` structurality and `(A5)`
finitariness). -/
theorem wdCounterexOp_isStandard : IsStandardConsequence wdCounterexOp := by
  rw [isStandardConsequence_iff]
  constructor
  · rintro ε X _ ⟨ψ, hψ, rfl⟩
    rw [mem_wdCounterexOp_iff] at hψ ⊢
    exact hψ.elim
      (fun hL ↦ Or.inl (isInvariant_iff.mp counterexLSet_isInvariant ε hL))
      (fun ⟨φ, hφX, hSub⟩ ↦ Or.inr ⟨φ.subst ε, ⟨φ, hφX, rfl⟩, subst_mem_conjSubtrees ε hSub⟩)
  · intro X ψ hψ
    rw [mem_wdCounterexOp_iff] at hψ
    rcases hψ with hL | ⟨φ, hφX, hSub⟩
    · refine ⟨∅, by simp, ?_⟩
      simp [hL]
    · refine ⟨{φ}, by simpa using hφX, ?_⟩
      rw [mem_wdCounterexOp_iff]
      exact Or.inr ⟨φ, by simp, hSub⟩

/-- `wdCounterexOp` is consistent (`wdCounterexOp ∅ ≠ Set.univ`). -/
theorem wdCounterexOp_isConsistent : IsConsistentLogic wdCounterexOp := by
  rw [isConsistentLogic_iff, wdCounterexOp_empty]
  intro hUniv
  have hMem : WFormula.var 0 ∈ counterexLSet := by rw [hUniv]; trivial
  exact var_notMem_counterexLSet 0 hMem

private def leftSpineConj (base : WFormula ℕ) : List (WFormula ℕ) → WFormula ℕ
  | [] => base
  | x :: xs => (leftSpineConj base xs).and x

private lemma buildsConj_leftSpineConj {Δ : Finset (WFormula ℕ)} {base : WFormula ℕ}
    (hBase : BuildsConj Δ base) :
    ∀ l : List (WFormula ℕ), BuildsConj (Δ ∪ l.toFinset) (leftSpineConj base l)
  | [] => by simpa [leftSpineConj] using hBase
  | x :: xs => by
    have ih := buildsConj_leftSpineConj hBase xs
    have hEq : (Δ ∪ (x :: xs).toFinset : Finset (WFormula ℕ)) = (Δ ∪ xs.toFinset) ∪ {x} := by
      ext χ
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hEq]
    exact BuildsConj.and ih (BuildsConj.single x)

private lemma size_lt_leftSpineConj_of_size_lt {base : WFormula ℕ} {m : ℕ}
    (hBase : m < base.size) :
    ∀ l : List (WFormula ℕ), m < (leftSpineConj base l).size
  | [] => hBase
  | x :: xs => by
    have ih := size_lt_leftSpineConj_of_size_lt hBase xs
    have hx := x.size_pos
    simp only [leftSpineConj, WFormula.size_and]
    omega

private lemma notMem_conjSubtrees_leftSpineConj {base α₀ : WFormula ℕ}
    (hSize : α₀.size < base.size) (hNotBase : α₀ ∉ conjSubtrees base) :
    ∀ {l : List (WFormula ℕ)}, (∀ x ∈ l, α₀ ∉ conjSubtrees x) →
      α₀ ∉ conjSubtrees (leftSpineConj base l)
  | [], _ => hNotBase
  | x :: xs, hl => by
    simp only [leftSpineConj, conjSubtrees_and, Finset.mem_insert, Finset.mem_union]
    rintro (hEq | hSub | hx)
    · have hLt := size_lt_leftSpineConj_of_size_lt hSize (x :: xs)
      simp only [leftSpineConj] at hLt
      rw [← hEq] at hLt
      exact Nat.lt_irrefl _ hLt
    · exact notMem_conjSubtrees_leftSpineConj hSize hNotBase
        (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) hSub
    · exact hl x List.mem_cons_self hx

private def repeatPairLeft (ψ₁ ψ₂ : WFormula ℕ) : ℕ → WFormula ℕ
  | 0 => ψ₁.and ψ₂
  | k + 1 => (repeatPairLeft ψ₁ ψ₂ k).and ψ₂

private lemma buildsConj_repeatPairLeft (ψ₁ ψ₂ : WFormula ℕ) :
    ∀ k : ℕ, BuildsConj {ψ₁, ψ₂} (repeatPairLeft ψ₁ ψ₂ k)
  | 0 => by
    have hEq : ({ψ₁} ∪ {ψ₂} : Finset (WFormula ℕ)) = {ψ₁, ψ₂} := by ext; simp
    rw [← hEq]
    exact BuildsConj.and (BuildsConj.single ψ₁) (BuildsConj.single ψ₂)
  | k + 1 => by
    have ih := buildsConj_repeatPairLeft ψ₁ ψ₂ k
    have hEq : ({ψ₁, ψ₂} ∪ {ψ₂} : Finset (WFormula ℕ)) = {ψ₁, ψ₂} := by
      ext χ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← hEq]
    exact BuildsConj.and ih (BuildsConj.single ψ₂)

private lemma size_lt_repeatPairLeft (ψ₁ ψ₂ : WFormula ℕ) :
    ∀ k : ℕ, k < (repeatPairLeft ψ₁ ψ₂ k).size
  | 0 => by
    have h₁ := ψ₁.size_pos; have h₂ := ψ₂.size_pos
    simp only [repeatPairLeft, WFormula.size_and]; omega
  | k + 1 => by
    have ih := size_lt_repeatPairLeft ψ₁ ψ₂ k; have h₂ := ψ₂.size_pos
    simp only [repeatPairLeft, WFormula.size_and]; omega

private lemma eq_repeatPairLeft_of_mem_conjSubtrees {ψ₁ ψ₂ α₀ : WFormula ℕ}
    (hNot₁ : α₀ ∉ conjSubtrees ψ₁) (hNot₂ : α₀ ∉ conjSubtrees ψ₂) :
    ∀ {k : ℕ}, α₀ ∈ conjSubtrees (repeatPairLeft ψ₁ ψ₂ k) →
      ∃ m : ℕ, α₀ = repeatPairLeft ψ₁ ψ₂ m
  | 0, hMem => by
    simp only [repeatPairLeft, conjSubtrees_and, Finset.mem_insert, Finset.mem_union] at hMem
    exact hMem.elim (fun hEq ↦ ⟨0, hEq⟩)
      (fun h ↦ h.elim (fun h₁ ↦ False.elim (hNot₁ h₁)) (fun h₂ ↦ False.elim (hNot₂ h₂)))
  | k + 1, hMem => by
    simp only [repeatPairLeft, conjSubtrees_and, Finset.mem_insert, Finset.mem_union] at hMem
    exact hMem.elim (fun hEq ↦ ⟨k + 1, hEq⟩)
      (fun h ↦ h.elim (eq_repeatPairLeft_of_mem_conjSubtrees hNot₁ hNot₂)
        (fun h₂ ↦ False.elim (hNot₂ h₂)))

private lemma repeatPairLeft_right_eq (ψ₁ ψ₂ : WFormula ℕ) (m : ℕ) :
    ∃ ξ : WFormula ℕ, repeatPairLeft ψ₁ ψ₂ m = ξ.and ψ₂ := by
  cases m with
  | zero => exact ⟨ψ₁, rfl⟩
  | succ n => exact ⟨repeatPairLeft ψ₁ ψ₂ n, rfl⟩

private lemma exists_pair_notMem_conjSubtrees {ψ₁ ψ₂ α₀ : WFormula ℕ} (hNe : ψ₁ ≠ ψ₂)
    (hNot₁ : α₀ ∉ conjSubtrees ψ₁) (hNot₂ : α₀ ∉ conjSubtrees ψ₂) :
    ∃ base : WFormula ℕ,
      BuildsConj {ψ₁, ψ₂} base ∧ α₀.size < base.size ∧ α₀ ∉ conjSubtrees base := by
  let k := α₀.size
  by_cases hMem : α₀ ∈ conjSubtrees (repeatPairLeft ψ₁ ψ₂ k)
  · refine ⟨repeatPairLeft ψ₂ ψ₁ k, ?_, size_lt_repeatPairLeft ψ₂ ψ₁ k, ?_⟩
    · have hB := buildsConj_repeatPairLeft ψ₂ ψ₁ k
      have hSwap : ({ψ₂, ψ₁} : Finset (WFormula ℕ)) = {ψ₁, ψ₂} := by ext; simp [or_comm]
      rwa [hSwap] at hB
    · intro hMemSwap
      rcases eq_repeatPairLeft_of_mem_conjSubtrees hNot₁ hNot₂ hMem with ⟨m₁, hm₁⟩
      rcases eq_repeatPairLeft_of_mem_conjSubtrees hNot₂ hNot₁ hMemSwap with ⟨m₂, hm₂⟩
      rcases repeatPairLeft_right_eq ψ₁ ψ₂ m₁ with ⟨ξ₁, hξ₁⟩
      rcases repeatPairLeft_right_eq ψ₂ ψ₁ m₂ with ⟨ξ₂, hξ₂⟩
      rw [hm₁, hξ₁, hξ₂] at hm₂
      injection hm₂ with _ hEq
      exact hNe hEq.symm
  · exact ⟨repeatPairLeft ψ₁ ψ₂ k, buildsConj_repeatPairLeft ψ₁ ψ₂ k,
      size_lt_repeatPairLeft ψ₁ ψ₂ k, hMem⟩

private lemma exists_buildsConj_notMem_conjSubtrees {Γ : Finset (WFormula ℕ)} (hΓ : Γ.Nonempty)
    {α₀ : WFormula ℕ} (hNot : ∀ ψ ∈ Γ, α₀ ∉ conjSubtrees ψ) :
    ∃ φ : WFormula ℕ, BuildsConj Γ φ ∧ α₀ ∉ conjSubtrees φ := by
  rcases hΓ with ⟨ψ₁, hψ₁⟩
  by_cases hAllEq : ∀ χ ∈ Γ, χ = ψ₁
  · have hSing : Γ = {ψ₁} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hψ₁, hAllEq⟩
    rw [hSing]
    exact ⟨ψ₁, BuildsConj.single ψ₁, hNot ψ₁ hψ₁⟩
  · push Not at hAllEq
    rcases hAllEq with ⟨ψ₂, hψ₂, hNe₂₁⟩
    rcases exists_pair_notMem_conjSubtrees hNe₂₁.symm (hNot ψ₁ hψ₁) (hNot ψ₂ hψ₂) with
      ⟨base, hBaseBuild, hBaseSize, hBaseNot⟩
    let l := Γ.toList
    have hlNot : ∀ x ∈ l, α₀ ∉ conjSubtrees x := fun x hx ↦ hNot x (Finset.mem_toList.mp hx)
    have hBuildAll : BuildsConj ({ψ₁, ψ₂} ∪ l.toFinset) (leftSpineConj base l) :=
      buildsConj_leftSpineConj hBaseBuild l
    have hUnionEq : ({ψ₁, ψ₂} ∪ l.toFinset : Finset (WFormula ℕ)) = Γ := by
      rw [Finset.toList_toFinset]
      ext χ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim (· ▸ hψ₁) (· ▸ hψ₂)) id, Or.inr⟩
    rw [hUnionEq] at hBuildAll
    exact ⟨leftSpineConj base l, hBuildAll,
      notMem_conjSubtrees_leftSpineConj hBaseSize hBaseNot hlNot⟩

/-- `wdCounterexOp` satisfies condition `(WD)` for every nonempty finite set `Γ`. -/
theorem wdCounterexOp_satisfiesWD : SatisfiesWD wdCounterexOp := by
  rw [satisfiesWD_iff]
  intro Γ hΓ α₀
  rw [wdCounterexOp_empty, mem_wdCounterexOp_iff]
  constructor
  · intro hSub
    by_cases hL : α₀ ∈ counterexLSet
    · exact Or.inl hL
    · right
      by_contra hNoMem
      push Not at hNoMem
      rcases exists_buildsConj_notMem_conjSubtrees hΓ hNoMem with ⟨φ, hBuild, hNotSub⟩
      have hImpMem : φ.imp α₀ ∈ counterexLSet := hSub (imp_mem_impConjSet hBuild α₀)
      rw [imp_mem_counterexLSet_iff] at hImpMem
      exact hImpMem.elim hNotSub hL
  · rintro (hL | ⟨ψ, hψΓ, hSubψ⟩) _ ⟨φ, hBuild, rfl⟩
    · rw [imp_mem_counterexLSet_iff]
      exact Or.inr hL
    · rw [imp_mem_counterexLSet_iff]
      exact Or.inl (conjSubtrees_subset_of_mem
        (subset_conjSubtrees_of_buildsConj hBuild (Finset.mem_coe.mp hψΓ)) hSubψ)

/-- `wdCounterexOp` violates condition `(B2)`:
`wdCounterexOp {p_0 ∧ p_1} ≠ wdCounterexOp {p_0, p_1}` because `p_0 ∧ p_1` belongs to the LHS
but not the RHS. -/
theorem wdCounterexOp_not_b2 :
    wdCounterexOp {(WFormula.var 0).and (WFormula.var 1)} ≠
      wdCounterexOp {WFormula.var 0, WFormula.var 1} := by
  intro hEq
  let ω := (WFormula.var 0).and (WFormula.var 1)
  have hLHS : ω ∈ wdCounterexOp {ω} := wdCounterexOp.le_closure {ω} (Set.mem_singleton ω)
  rw [hEq, mem_wdCounterexOp_iff] at hLHS
  rcases hLHS with hL | ⟨φ, hφPair, hSub⟩
  · exact and_notMem_counterexLSet _ _ hL
  · rcases hφPair with rfl | hφ1
    · simp [ω] at hSub
    · rw [Set.mem_singleton_iff] at hφ1
      rw [hφ1] at hSub
      simp [ω] at hSub

/-- `wdCounterexOp` violates condition `(C2)`: the `Ax1` instance `p_0 → p_0 ∧ p_0` does not
belong to `wdCounterexOp ∅`. -/
theorem wdCounterexOp_empty_not_c2 :
    (WFormula.var 0).imp ((WFormula.var 0).and (WFormula.var 0)) ∉ wdCounterexOp ∅ := by
  simp

end Papers.arxiv_2607_15664
