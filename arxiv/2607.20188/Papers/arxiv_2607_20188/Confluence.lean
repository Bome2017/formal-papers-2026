module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "A Machine-checked
   Proof of Consistency for Impredicative Pure Type Systems", arXiv:2607.20188,
   https://arxiv.org/abs/2607.20188v1, DOI: https://doi.org/10.4204/EPTCS.449.15 (EPTCS 449,
   2026, pp. 239-257). Original paper copyright (c) 2026 Sebastián Urciuoli (© S. Urciuoli),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20188.Substitution

/-!
# Alpha-Commutative Relations, Parallel Reduction, and Confluence up to Alpha-Conversion

This module formalizes under standard Lean axioms the confluence theory of untyped Pure Type
System (PTS) $\lambda$-terms with Stoughton's capture-avoiding substitutions. Because simultaneous
substitution deterministically chooses fresh bound variable names via `chi`, standard parallel
$\beta$-reduction without built-in $\alpha$-conversion fails to satisfy the strict syntactic
diamond property. Following Urciuoli's development and Takahashi's complete development method, we
establish an abstract confluence theory for $\alpha$-commutative relations satisfying the pentagon
(diamond up to $\alpha$-conversion) property, instantiate it on parallel $\beta$-reduction, and
derive the Church–Rosser theorems for many-step $\beta$-reduction and $\beta$-conversion together
with syntactic consistency (absurd-equation) corollaries.

## Main declarations

* `Papers.arxiv_2607_20188.Diam`, `Papers.arxiv_2607_20188.CommAlpha`,
  `Papers.arxiv_2607_20188.Pent`, `Papers.arxiv_2607_20188.Strip`: Abstract diamond,
  $\alpha$-commutativity, pentagon (diamond up to $\alpha$-conversion), and strip properties of
  binary relations.
* `Papers.arxiv_2607_20188.commAlpha_star`, `Papers.arxiv_2607_20188.strip_of_pent`,
  `Papers.arxiv_2607_20188.pent_star_of_pent`: Preservation of $\alpha$-commutativity, the strip
  lemma, and preservation of the pentagon property under reflexive-transitive closure `Star`.
* `Papers.arxiv_2607_20188.ParallelRed`, `Papers.arxiv_2607_20188.not_diam_parallelRed`,
  `Papers.arxiv_2607_20188.manyStepBeta_iff_star_parallelRed`: Inductive parallel
  $\beta$-reduction, the concrete `ℕ`-indexed counterexample refuting `Diam ParallelRed`, and the
  equivalence between `ManyStepBeta` and `Star ParallelRed`.
* `Papers.arxiv_2607_20188.exists_parallelRed_sub`,
  `Papers.arxiv_2607_20188.exists_parallelRed_unarySub`,
  `Papers.arxiv_2607_20188.commAlpha_parallelRed`,
  `Papers.arxiv_2607_20188.manyStepBeta_commAlpha`: Simultaneous and unary substitution
  compatibility and $\alpha$-commutativity for parallel and many-step $\beta$-reduction.
* `Papers.arxiv_2607_20188.takahashiStar`,
  `Papers.arxiv_2607_20188.exists_parallelRed_takahashiStar`,
  `Papers.arxiv_2607_20188.pent_parallelRed`: Takahashi's complete development operator and the
  pentagon property for parallel $\beta$-reduction.
* `Papers.arxiv_2607_20188.church_rosser_manyStep`,
  `Papers.arxiv_2607_20188.church_rosser_conv`: The Church–Rosser theorems for `ManyStepBeta`
  and `BetaConv`.
* `Papers.arxiv_2607_20188.not_betaConv_pi_const`,
  `Papers.arxiv_2607_20188.not_betaConv_var_const`,
  `Papers.arxiv_2607_20188.not_betaConv_var_pi`,
  `Papers.arxiv_2607_20188.not_betaConv_lam_const`,
  `Papers.arxiv_2607_20188.betaConv_const_iff`: Syntactic non-convertibility (absurd equations)
  and sort injectivity under $\beta$-conversion.

## Source correspondence

* `main.tex`, Section 2.4: `CommAlpha`.
* `\label{lemma:manyStepCommAlpha}` (Lemma 4(i)): `manyStepBeta_commAlpha`.
* `\label{sec:confluence}`, `\label{subfig:strip}` (Section 3, Figure 1): `Diam`, `Pent`, `Strip`,
  `ParallelRed`, and the counterexample diagram (`not_diam_parallelRed`).
* `\label{sec:firstPartConfl}`, `\label{lemma:commutativity}` (Lemma 5): `commAlpha_star`.
* `\label{fig:proofClosureDiamondStar}`, `\label{lemma:strip}` (Lemma 6): `strip_of_pent`.
* `\label{lemma:starPreservesPent}` (Lemma 7): `pent_star_of_pent`.
* `\label{sec:secondPartConfl}`, `\label{lemma:eqBetaParStar}`
  (Lemma 8(i)): `manyStepBeta_iff_star_parallelRed`.
* `\label{lemma:compatParSubUnary}` (Lemma 8(ii)): `exists_parallelRed_sub`,
  `exists_parallelRed_unarySub`.
* `\label{lemma:pentComm}` (Lemma 8(iii)): `commAlpha_parallelRed`.
* `\label{lemma:takahashi}` (Lemma 9): `takahashiStar`, `exists_parallelRed_takahashiStar`.
* `\label{lemma:pentPar}` (Lemma 10): `pent_parallelRed`.
* `\label{theorem:CR}` (Theorem 1(i)–(ii)): `church_rosser_manyStep`, `church_rosser_conv`.
* `\label{lemma:absurdEquationProdSorts}` (Lemma 11(i)): `not_betaConv_pi_const`.
* `\label{lemma:absurdEquationVarSort}` (Lemma 11(ii)): `not_betaConv_var_const`.
* `\label{lemma:absurdEquationVarProd}` (Lemma 11(iii)): `not_betaConv_var_pi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20188

/-! ### Abstract Relational Properties and Preservation under `Star` -/

section Diam

variable {α : Type*}

/-- Strict syntactic diamond property for a binary relation `S`: any two one-step `S`-reducts of a
common source converge to an identical common target in one `S`-step each. -/
def Diam (S : α → α → Prop) : Prop :=
  ∀ {M N P}, S M N → S M P → ∃ Q, S N Q ∧ S P Q

/-- Definitional unfolding of `Diam`. -/
lemma diam_def (S : α → α → Prop) :
    Diam S ↔ ∀ {M N P}, S M N → S M P → ∃ Q, S N Q ∧ S P Q := Iff.rfl

@[simp, grind =]
lemma diam_iff {S : α → α → Prop} :
    Diam S ↔ ∀ {M N P}, S M N → S M P → ∃ Q, S N Q ∧ S P Q := Iff.rfl

end Diam

section RelationalProperties

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- $\alpha$-commutativity of a binary relation `S` on $\lambda$-terms: whenever $M \sim_\alpha N$
and $N$ relates to $P$ under `S`, there exists $Q$ such that $M$ relates to $Q$ under `S` and
$Q \sim_\alpha P$. -/
def CommAlpha (S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) : Prop :=
  ∀ {M N P}, AlphaConv M N → S N P → ∃ Q, S M Q ∧ AlphaConv Q P

/-- Definitional unfolding of `CommAlpha`. -/
lemma commAlpha_def (S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) :
    CommAlpha S ↔ ∀ {M N P}, AlphaConv M N → S N P → ∃ Q, S M Q ∧ AlphaConv Q P := Iff.rfl

@[simp, grind =]
lemma commAlpha_iff {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop} :
    CommAlpha S ↔ ∀ {M N P}, AlphaConv M N → S N P → ∃ Q, S M Q ∧ AlphaConv Q P := Iff.rfl

/-- Pentagon property (diamond property up to $\alpha$-conversion) for a binary relation `S` on
$\lambda$-terms: any two `S`-steps from a common source `M` converge to $\alpha$-convertible
targets in one `S`-step each. -/
def Pent (S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) : Prop :=
  ∀ {M N P}, S M N → S M P → ∃ Q₁ Q₂, S N Q₁ ∧ S P Q₂ ∧ AlphaConv Q₁ Q₂

/-- Definitional unfolding of `Pent`. -/
lemma pent_def (S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) :
    Pent S ↔ ∀ {M N P}, S M N → S M P → ∃ Q₁ Q₂, S N Q₁ ∧ S P Q₂ ∧ AlphaConv Q₁ Q₂ := Iff.rfl

@[simp, grind =]
lemma pent_iff {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop} :
    Pent S ↔ ∀ {M N P}, S M N → S M P → ∃ Q₁ Q₂, S N Q₁ ∧ S P Q₂ ∧ AlphaConv Q₁ Q₂ := Iff.rfl

/-- Strip property up to $\alpha$-conversion for a binary relation `S` on $\lambda$-terms: a
many-step sequence `Star S M N` and a single step `S M R` converge to $\alpha$-convertible targets
via a single step from `N` and a many-step sequence from `R`. -/
def Strip (S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) : Prop :=
  ∀ {M N R}, Star S M N → S M R → ∃ T₁ T₂, S N T₁ ∧ Star S R T₂ ∧ AlphaConv T₁ T₂

/-- Definitional unfolding of `Strip`. -/
lemma strip_def (S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) :
    Strip S ↔ ∀ {M N R}, Star S M N → S M R → ∃ T₁ T₂, S N T₁ ∧ Star S R T₂ ∧ AlphaConv T₁ T₂ :=
  Iff.rfl

@[simp, grind =]
lemma strip_iff {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop} :
    Strip S ↔ ∀ {M N R}, Star S M N → S M R → ∃ T₁ T₂, S N T₁ ∧ Star S R T₂ ∧ AlphaConv T₁ T₂ :=
  Iff.rfl

/-- Every relation satisfying the strict syntactic diamond property satisfies the pentagon property
up to $\alpha$-conversion. -/
theorem pent_of_diam {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop} (h : Diam S) : Pent S := by
  intro _ _ _ hMN hMP
  obtain ⟨Q, hNQ, hPQ⟩ := h hMN hMP
  exact ⟨Q, Q, hNQ, hPQ, .refl Q⟩

/-- $\alpha$-conversion itself is $\alpha$-commutative. -/
theorem commAlpha_alphaConv : CommAlpha (AlphaConv (𝒞 := 𝒞) (𝒱 := 𝒱)) := by
  intro M _ P hMN hNP
  exact ⟨P, hMN.trans hNP, .refl P⟩

/-- Preservation of $\alpha$-commutativity under reflexive-transitive closure `Star`: if `S` is
$\alpha$-commutative, then `Star S` is also $\alpha$-commutative. -/
theorem commAlpha_star {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop} (hComm : CommAlpha S) :
    CommAlpha (Star S) := by
  intro M N P hα hNP
  induction hNP generalizing M with
  | refl N => exact ⟨M, .refl M, hα⟩
  | step hNP' _ ih =>
    obtain ⟨Q', hMQ', hα'⟩ := hComm hα hNP'
    obtain ⟨Q'', hQ'Q'', hα''⟩ := ih hα'
    exact ⟨Q'', .step hMQ' hQ'Q'', hα''⟩

/-- Strip lemma up to $\alpha$-conversion: every $\alpha$-commutative binary relation satisfying
the pentagon property also satisfies the strip property. -/
theorem strip_of_pent {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop}
    (hComm : CommAlpha S) (hPent : Pent S) : Strip S := by
  intro M N R hMN hMR
  induction hMN generalizing R with
  | refl M => exact ⟨R, R, hMR, .refl R, .refl R⟩
  | step hMN' _ ih =>
    obtain ⟨Q', R', hN'Q', hRR', hα₁⟩ := hPent hMN' hMR
    obtain ⟨T₁, Q'', hNT₁, hQ'Q'', hα₂⟩ := ih hN'Q'
    obtain ⟨T₂, hR'T₂, hα₃⟩ := commAlpha_star hComm hα₁.symm hQ'Q''
    exact ⟨T₁, T₂, hNT₁, .step hRR' hR'T₂, hα₂.trans hα₃.symm⟩

/-- Preservation of the pentagon property under reflexive-transitive closure `Star`: if `S` is
$\alpha$-commutative and satisfies `Pent S`, then `Star S` satisfies `Pent (Star S)`. -/
theorem pent_star_of_pent {S : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop}
    (hComm : CommAlpha S) (hPent : Pent S) : Pent (Star S) := by
  intro M N P hMN hMP
  induction hMP generalizing N with
  | refl M => exact ⟨N, N, .refl N, hMN, .refl N⟩
  | step hMR _ ih =>
    obtain ⟨T₁, T₂, hNT₁, hRT₂, hαT⟩ := strip_of_pent hComm hPent hMN hMR
    obtain ⟨Q₁', Q₂, hT₂Q₁', hPQ₂, hαQ'⟩ := ih hRT₂
    obtain ⟨Q₁, hT₁Q₁, hαQ₁⟩ := commAlpha_star hComm hαT hT₂Q₁'
    exact ⟨Q₁, Q₂, .step hNT₁ hT₁Q₁, hPQ₂, hαQ₁.trans hαQ'⟩

end RelationalProperties

/-! ### Parallel Beta-Reduction and Equivalence with Many-Step Beta-Reduction -/

section ParallelReduction

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Parallel $\beta$-reduction $M \rightrightarrows N$ on PTS $\lambda$-terms, contracting an
arbitrary set of $\beta$-redexes simultaneously without built-in $\alpha$-conversion. -/
inductive ParallelRed : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop
  /-- Reflexive parallel reduction on a constant. -/
  | const (k : 𝒞) : ParallelRed (.const k) (.const k)
  /-- Reflexive parallel reduction on a variable. -/
  | var (x : 𝒱) : ParallelRed (.var x) (.var x)
  /-- Congruence of parallel reduction under $\lambda$-abstraction. -/
  | lam {x : 𝒱} {A A' M M' : Term 𝒞 𝒱} :
      ParallelRed A A' → ParallelRed M M' → ParallelRed (.lam x A M) (.lam x A' M')
  /-- Congruence of parallel reduction under $\Pi$-type formation. -/
  | pi {x : 𝒱} {A A' B B' : Term 𝒞 𝒱} :
      ParallelRed A A' → ParallelRed B B' → ParallelRed (.pi x A B) (.pi x A' B')
  /-- Congruence of parallel reduction under application. -/
  | app {M M' N N' : Term 𝒞 𝒱} :
      ParallelRed M M' → ParallelRed N N' → ParallelRed (.app M N) (.app M' N')
  /-- Simultaneous contraction of an outer $\beta$-redex whose body and argument reduce in
  parallel. -/
  | beta (x : 𝒱) (A : Term 𝒞 𝒱) {M M' N N' : Term 𝒞 𝒱} :
      ParallelRed M M' → ParallelRed N N' →
      ParallelRed (.app (.lam x A M) N) (unarySub M' x N')

/-- Parallel $\beta$-reduction is reflexive on all $\lambda$-terms. -/
theorem ParallelRed.refl (M : Term 𝒞 𝒱) : ParallelRed M M := by
  induction M with
  | const k => exact .const k
  | var x => exact .var x
  | lam _ _ _ ihA ihM => exact .lam ihA ihM
  | pi _ _ _ ihA ihB => exact .pi ihA ihB
  | app _ _ ihM ihN => exact .app ihM ihN

/-- Inversion of parallel reduction from a constant. -/
@[simp, grind =]
theorem parallelRed_const_iff {k : 𝒞} {N : Term 𝒞 𝒱} :
    ParallelRed (.const k) N ↔ N = .const k :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .const k⟩

/-- Inversion of parallel reduction from a variable. -/
@[simp, grind =]
theorem parallelRed_var_iff {x : 𝒱} {N : Term 𝒞 𝒱} :
    ParallelRed (.var x) N ↔ N = .var x :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .var x⟩

/-- Inversion of parallel reduction from a $\lambda$-abstraction. -/
theorem parallelRed_lam_iff {x : 𝒱} {A M P : Term 𝒞 𝒱} :
    ParallelRed (.lam x A M) P ↔
      ∃ A' M', P = .lam x A' M' ∧ ParallelRed A A' ∧ ParallelRed M M' :=
  ⟨fun h ↦ by cases h with | lam hA hM => exact ⟨_, _, rfl, hA, hM⟩,
    fun ⟨_, _, hP, hA, hM⟩ ↦ hP ▸ .lam hA hM⟩

/-- Inversion of parallel reduction from a $\Pi$-type. -/
theorem parallelRed_pi_iff {x : 𝒱} {A B P : Term 𝒞 𝒱} :
    ParallelRed (.pi x A B) P ↔
      ∃ A' B', P = .pi x A' B' ∧ ParallelRed A A' ∧ ParallelRed B B' :=
  ⟨fun h ↦ by cases h with | pi hA hB => exact ⟨_, _, rfl, hA, hB⟩,
    fun ⟨_, _, hP, hA, hB⟩ ↦ hP ▸ .pi hA hB⟩

/-- Inversion of parallel reduction from an application. -/
theorem parallelRed_app_iff {M N P : Term 𝒞 𝒱} :
    ParallelRed (.app M N) P ↔
      (∃ M' N', P = .app M' N' ∧ ParallelRed M M' ∧ ParallelRed N N') ∨
        (∃ x A D D' N', M = .lam x A D ∧ P = unarySub D' x N' ∧
          ParallelRed D D' ∧ ParallelRed N N') := by
  constructor
  · intro h
    cases h with
    | app hM hN => exact Or.inl ⟨_, _, rfl, hM, hN⟩
    | beta x A hD hN => exact Or.inr ⟨x, A, _, _, _, rfl, rfl, hD, hN⟩
  · rintro (⟨_, _, rfl, hM, hN⟩ | ⟨x, A, _, _, _, rfl, rfl, hD, hN⟩)
    · exact .app hM hN
    · exact .beta x A hD hN

/-- Parallel $\beta$-reduction never introduces new free variables. -/
theorem fv_subset_of_parallelRed {M N : Term 𝒞 𝒱} (h : ParallelRed M N) {z : 𝒱}
    (hz : z ∈ fv N) : z ∈ fv M := by
  induction h generalizing z with
  | const _ | var _ => exact hz
  | lam _ _ ihA ihB | pi _ _ ihA ihB =>
    rcases List.mem_append.mp hz with hA | hB
    · exact List.mem_append_left _ (ihA hA)
    · obtain ⟨hzB', hzx⟩ := mem_removeVar_iff.mp hB
      exact List.mem_append_right _ (mem_removeVar_iff.mpr ⟨ihB hzB', hzx⟩)
  | app _ _ ihM ihN =>
    exact (List.mem_append.mp hz).elim (fun hL ↦ List.mem_append_left _ (ihM hL))
      (fun hR ↦ List.mem_append_right _ (ihN hR))
  | beta x _ _ _ ihM ihN =>
    rw [unarySub_def, mem_fv_sub_iff] at hz
    rcases hz with ⟨u, huM', hzu⟩
    by_cases hux : u = x
    · subst hux
      simp only [updateSub_self] at hzu
      exact List.mem_append_right _ (ihN hzu)
    · simp only [updateSub_of_ne _ _ hux, idSub_apply, fv_var, List.mem_singleton] at hzu
      subst hzu
      exact List.mem_append_left _
        (List.mem_append_right _ (mem_removeVar_iff.mpr ⟨ihM huM', hux⟩))

/-- Every one-step $\beta$-reduction is a single parallel $\beta$-reduction step. -/
theorem parallelRed_of_betaStep {M N : Term 𝒞 𝒱} (h : BetaStep M N) : ParallelRed M N := by
  rw [betaStep_def] at h
  induction h with
  | base hr => cases hr with | beta x A M N => exact .beta x A (.refl M) (.refl N)
  | app_left _ ih => exact .app ih (.refl _)
  | app_right _ ih => exact .app (.refl _) ih
  | lam_dom _ ih => exact .lam ih (.refl _)
  | lam_body _ ih => exact .lam (.refl _) ih
  | pi_dom _ ih => exact .pi ih (.refl _)
  | pi_body _ ih => exact .pi (.refl _) ih

/-- Every parallel $\beta$-reduction step decomposes into a many-step $\beta$-reduction sequence. -/
theorem manyStepBeta_of_parallelRed {M N : Term 𝒞 𝒱} (h : ParallelRed M N) :
    ManyStepBeta M N := by
  induction h with
  | const k => exact .refl (.const k)
  | var x => exact .refl (.var x)
  | lam _ _ ihA ihM => exact .lam ihA ihM
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | app _ _ ihM ihN => exact .app ihM ihN
  | beta x A _ _ ihM ihN =>
    exact (ManyStepBeta.app (ManyStepBeta.lam (.refl A) ihM) ihN).trans (.single (.beta x A _ _))

/-- Equivalence of many-step $\beta$-reduction with the reflexive-transitive closure of parallel
$\beta$-reduction. -/
theorem manyStepBeta_iff_star_parallelRed {M N : Term 𝒞 𝒱} :
    ManyStepBeta M N ↔ Star ParallelRed M N := by
  constructor
  · intro h
    rw [manyStepBeta_def] at h
    exact h.map parallelRed_of_betaStep
  · intro h
    induction h with
    | refl M => exact .refl M
    | step hMN _ ih => exact (manyStepBeta_of_parallelRed hMN).trans ih

end ParallelReduction

/-! ### Concrete `ℕ`-Indexed Counterexample Refuting `Diam ParallelRed` -/

section Counterexample

variable {𝒞 : Type*}

/-- Top term $(\lambda[x_0 : D]\lambda[x_1 : D] x_0) \cdot ((\lambda[x_2 : D] x_0) \cdot x_1)$ of
the counterexample showing that `ParallelRed` fails the strict syntactic diamond property. -/
private def counterexampleTop (c₀ : 𝒞) : Term 𝒞 ℕ :=
  let D : Term 𝒞 ℕ := .const c₀
  .app (.lam 0 D (.lam 1 D (.var 0))) (.app (.lam 2 D (.var 0)) (.var 1))

/-- Left intermediate reduct $\lambda[x_2 : D]((\lambda[x_2 : D] x_0) \cdot x_1)$ obtained by
contracting the outer redex of `counterexampleTop` first. -/
private def counterexampleLeft (c₀ : 𝒞) : Term 𝒞 ℕ :=
  let D : Term 𝒞 ℕ := .const c₀
  .lam 2 D (.app (.lam 2 D (.var 0)) (.var 1))

/-- Right intermediate reduct $(\lambda[x_0 : D]\lambda[x_1 : D] x_0) \cdot x_0$ obtained by
contracting the inner argument redex of `counterexampleTop` first. -/
private def counterexampleRight (c₀ : 𝒞) : Term 𝒞 ℕ :=
  let D : Term 𝒞 ℕ := .const c₀
  .app (.lam 0 D (.lam 1 D (.var 0))) (.var 0)

private lemma parallelRed_counterexample_left (c₀ : 𝒞) :
    ParallelRed (counterexampleTop c₀) (counterexampleLeft c₀) :=
  .beta 0 (.const c₀) (.refl (.lam 1 (.const c₀) (.var 0)))
    (.refl (.app (.lam 2 (.const c₀) (.var 0)) (.var 1)))

private lemma parallelRed_counterexample_right (c₀ : 𝒞) :
    ParallelRed (counterexampleTop c₀) (counterexampleRight c₀) :=
  .app (.refl _) (.beta 2 (.const c₀) (.refl (.var 0)) (.refl (.var 1)))

private lemma parallelRed_counterexample_bottom_left (c₀ : 𝒞) :
    ParallelRed (counterexampleLeft c₀) (.lam 2 (.const c₀) (.var 0)) :=
  .lam (.refl _) (.beta 2 (.const c₀) (.refl (.var 0)) (.refl (.var 1)))

private lemma parallelRed_counterexample_bottom_right (c₀ : 𝒞) :
    ParallelRed (counterexampleRight c₀) (.lam 1 (.const c₀) (.var 0)) :=
  .beta 0 (.const c₀) (.refl (.lam 1 (.const c₀) (.var 0))) (.refl (.var 0))

private lemma alphaConv_counterexample_bottoms (c₀ : 𝒞) :
    AlphaConv (.lam 2 (.const c₀) (.var 0) : Term 𝒞 ℕ) (.lam 1 (.const c₀) (.var 0)) :=
  .lam 3 (.refl _) (by simp) (by simp) rfl

/-- Although the counterexample refutes `Diam ParallelRed`, its two diverging one-step parallel
reducts converge in one parallel step each to $\alpha$-convertible abstractions
$\lambda[x_2 : D] x_0 \sim_\alpha \lambda[x_1 : D] x_0$, illustrating the pentagon property. -/
theorem exists_counterexample_pentagon (c₀ : 𝒞) :
    ∃ M N P Q₁ Q₂ : Term 𝒞 ℕ,
      ParallelRed M N ∧ ParallelRed M P ∧
        (¬ ∃ Q, ParallelRed N Q ∧ ParallelRed P Q) ∧
        ParallelRed N Q₁ ∧ ParallelRed P Q₂ ∧ AlphaConv Q₁ Q₂ := by
  refine ⟨counterexampleTop c₀, counterexampleLeft c₀, counterexampleRight c₀,
    .lam 2 (.const c₀) (.var 0), .lam 1 (.const c₀) (.var 0),
    parallelRed_counterexample_left c₀, parallelRed_counterexample_right c₀, ?_,
    parallelRed_counterexample_bottom_left c₀, parallelRed_counterexample_bottom_right c₀,
    alphaConv_counterexample_bottoms c₀⟩
  rintro ⟨Q, hLQ, hRQ⟩
  obtain ⟨_, _, hQlam, _, _⟩ := parallelRed_lam_iff.mp hLQ
  rcases parallelRed_app_iff.mp hRQ with ⟨_, _, hQapp, _, _⟩ |
      ⟨_, _, _, _, _, hEq, hQsub, hD₀, hN'⟩
  · rw [hQlam] at hQapp; cases hQapp
  · injection hEq with hx hAD hBody; subst hx hAD hBody
    obtain ⟨_, _, rfl, hA', hV'⟩ := parallelRed_lam_iff.mp hD₀
    rw [parallelRed_const_iff] at hA'; rw [parallelRed_var_iff] at hV' hN'
    subst hA' hV' hN'
    have heval : unarySub (.lam 1 (.const c₀) (.var 0) : Term 𝒞 ℕ) 0 (.var 0) =
        .lam 1 (.const c₀) (.var 0) := rfl
    rw [heval, hQlam] at hQsub; injection hQsub with h21; omega

/-- Parallel $\beta$-reduction without built-in $\alpha$-conversion does not satisfy the strict
syntactic diamond property `Diam` over `ℕ`-indexed variables whenever `𝒞` is nonempty: contracting
the outer versus inner redex of $(\lambda[x_0 : D]\lambda[x_1 : D] x_0) \cdot
((\lambda[x_2 : D] x_0) \cdot x_1)$ produces terms whose one-step parallel reducts carry distinct
bound variable names `2` and `1`. -/
theorem not_diam_parallelRed [Nonempty 𝒞] : ¬ Diam (ParallelRed (𝒞 := 𝒞) (𝒱 := ℕ)) := by
  obtain ⟨c₀⟩ := ‹Nonempty 𝒞›
  intro hDiam
  obtain ⟨_, _, _, _, _, hMN, hMP, hNoQ, _⟩ := exists_counterexample_pentagon c₀
  exact hNoQ (hDiam hMN hMP)

end Counterexample

/-! ### Substitution Compatibility and Alpha-Commutativity of Parallel Reduction -/

section ParallelProperties

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

private lemma mem_removeVar_fv_sub_of_freshRes {x w v : 𝒱} {D : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hw : FreshRes w (σ, removeVar x (fv D))) :
    v ∈ removeVar w (fv (sub D (updateSub σ x (.var w)))) ↔
      ∃ u ∈ removeVar x (fv D), v ∈ fv (σ u) := by
  rw [mem_removeVar_iff, mem_fv_sub_iff]
  constructor
  · rintro ⟨⟨u, huD, hvu⟩, hvw⟩
    by_cases hux : u = x
    · subst hux
      simp only [updateSub_self, fv_var, List.mem_singleton] at hvu
      exact absurd hvu hvw
    · exact ⟨u, mem_removeVar_iff.mpr ⟨huD, hux⟩, by simpa [hux] using hvu⟩
  · rintro ⟨u, hu, hvu⟩
    obtain ⟨huD, hux⟩ := mem_removeVar_iff.mp hu
    refine ⟨⟨u, huD, by simpa [hux] using hvu⟩, ?_⟩
    rintro rfl
    exact (freshRes_iff.mp hw) u hu hvu

private lemma alphaConv_lam_sub_of_freshRes {x w : 𝒱} {A D : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hw : FreshRes w (σ, removeVar x (fv D))) :
    AlphaConv (.lam w (sub A σ) (sub D (updateSub σ x (.var w)))) (sub (.lam x A D) σ) := by
  rw [alphaConv_iff_sub_idSub_eq, sub_lam, sub_lam, sub_lam]
  dsimp only
  have hw₂ := chi_freshRes σ (removeVar x (fv D))
  have hchi :
      chi (idSub (𝒞 := 𝒞), removeVar w (fv (sub D (updateSub σ x (.var w))))) =
        chi (idSub (𝒞 := 𝒞),
          removeVar (chi (σ, removeVar x (fv D)))
            (fv (sub D (updateSub σ x (.var (chi (σ, removeVar x (fv D)))))))) :=
    chi_congr fun z ↦ by
      simp [mem_removeVar_fv_sub_of_freshRes hw, mem_removeVar_fv_sub_of_freshRes hw₂]
  rw [hchi]
  congr 1
  rw [sub_sub, sub_sub]
  apply sub_congr_fv
  intro u huD
  by_cases hux : u = x
  · subst hux; simp
  · simp only [updateSub_of_ne _ _ hux]
    have h₁ : ∀ v ∈ fv (σ u), v ≠ w := fun v hv hEq ↦
      (freshRes_iff.mp hw) u (mem_removeVar_iff.mpr ⟨huD, hux⟩) (hEq ▸ hv)
    have h₂ : ∀ v ∈ fv (σ u), v ≠ chi (σ, removeVar x (fv D)) := fun v hv hEq ↦
      chi_not_mem_fv (mem_removeVar_iff.mpr ⟨huD, hux⟩) (hEq ▸ hv)
    exact sub_congr_fv fun v hv ↦ by simp [h₁ v hv, h₂ v hv]

private lemma alphaConv_pi_sub_of_freshRes {x w : 𝒱} {A B : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hw : FreshRes w (σ, removeVar x (fv B))) :
    AlphaConv (.pi w (sub A σ) (sub B (updateSub σ x (.var w)))) (sub (.pi x A B) σ) := by
  have hlam := alphaConv_lam_sub_of_freshRes (A := A) hw
  rcases alphaConv_lam_iff.mp hlam with ⟨x', A', B', y, hEq, hA, hy₁, hy₂, hbody⟩
  rw [sub_lam] at hEq
  injection hEq with hx' hA' hB'
  subst hx' hA' hB'
  rw [sub_pi]
  exact .pi y hA hy₁ hy₂ hbody

private lemma parallelRed_updateSub_var {σ σ' : Sub 𝒞 𝒱} (x w : 𝒱)
    (hσ : ∀ u, ParallelRed (σ u) (σ' u)) (u : 𝒱) :
    ParallelRed (updateSub σ x (.var w) u) (updateSub σ' x (.var w) u) := by
  by_cases hux : u = x
  · subst hux; simp [ParallelRed.refl]
  · simp [hux, hσ u]

private lemma freshRes_chi_of_parallelRed {D D' : Term 𝒞 𝒱} {σ σ' : Sub 𝒞 𝒱} {x : 𝒱}
    (hD : ParallelRed D D') (hσ : ∀ u, ParallelRed (σ u) (σ' u)) :
    FreshRes (chi (σ, removeVar x (fv D))) (σ', removeVar x (fv D')) :=
  freshRes_iff.mpr fun u hu hmem ↦ by
    obtain ⟨huD', hux⟩ := mem_removeVar_iff.mp hu
    exact chi_not_mem_fv (mem_removeVar_iff.mpr ⟨fv_subset_of_parallelRed hD huD', hux⟩)
      (fv_subset_of_parallelRed (hσ u) hmem)

/-- Compatibility of parallel $\beta$-reduction with Stoughton simultaneous substitution up to
$\alpha$-conversion: if $M \rightrightarrows M'$ and $\sigma x \rightrightarrows \sigma' x$ for all
variables `x`, then $M \bullet \sigma$ reduces in one parallel step to a term $\alpha$-convertible
to $M' \bullet \sigma'$. -/
theorem exists_parallelRed_sub {M M' : Term 𝒞 𝒱} {σ σ' : Sub 𝒞 𝒱}
    (hM : ParallelRed M M') (hσ : ∀ x, ParallelRed (σ x) (σ' x)) :
    ∃ P, ParallelRed (sub M σ) P ∧ AlphaConv P (sub M' σ') := by
  induction hM generalizing σ σ' with
  | const k => exact ⟨.const k, .const k, .refl _⟩
  | var x => exact ⟨σ' x, hσ x, .refl _⟩
  | app _ _ ihM ihN =>
    obtain ⟨PM, hPM, hαM⟩ := ihM hσ
    obtain ⟨PN, hPN, hαN⟩ := ihN hσ
    exact ⟨.app PM PN, .app hPM hPN, .app hαM hαN⟩
  | @lam x A _ D _ _ hD ihA ihD =>
    rw [sub_lam]
    let w := chi (σ, removeVar x (fv D))
    obtain ⟨PA, hPA, hαA⟩ := ihA hσ
    obtain ⟨PD, hPD, hαD⟩ := ihD (parallelRed_updateSub_var x w hσ)
    exact ⟨.lam w PA PD, .lam hPA hPD,
      (AlphaConv.lam_congr hαA hαD).trans
        (alphaConv_lam_sub_of_freshRes (freshRes_chi_of_parallelRed hD hσ))⟩
  | @pi x A _ B _ _ hB ihA ihB =>
    rw [sub_pi]
    let w := chi (σ, removeVar x (fv B))
    obtain ⟨PA, hPA, hαA⟩ := ihA hσ
    obtain ⟨PB, hPB, hαB⟩ := ihB (parallelRed_updateSub_var x w hσ)
    exact ⟨.pi w PA PB, .pi hPA hPB,
      (AlphaConv.pi_congr hαA hαB).trans
        (alphaConv_pi_sub_of_freshRes (freshRes_chi_of_parallelRed hB hσ))⟩
  | @beta x A D D' N N' hD _ ihD ihN =>
    rw [sub_app, sub_lam]
    let w := chi (σ, removeVar x (fv D))
    obtain ⟨PD, hPD, hαD⟩ := ihD (parallelRed_updateSub_var x w hσ)
    obtain ⟨PN, hPN, hαN⟩ := ihN hσ
    refine ⟨unarySub PD w PN, .beta w (sub A σ) hPD hPN, (alphaConv_unarySub hαD hαN).trans ?_⟩
    rw [alphaConv_iff_sub_idSub_eq, unarySub_def, sub_unarySub, sub_sub, sub_sub, sub_sub]
    apply sub_congr_fv
    intro u huD'
    by_cases hux : u = x
    · subst hux; simp
    · simp only [updateSub_of_ne _ _ hux]
      have hwnot : w ∉ fv (σ' u) := fun hmem ↦
        chi_not_mem_fv (mem_removeVar_iff.mpr ⟨fv_subset_of_parallelRed hD huD', hux⟩)
          (fv_subset_of_parallelRed (hσ u) hmem)
      exact sub_congr_fv fun v hv ↦ by
        have hvw : v ≠ w := fun hEq ↦ hwnot (hEq ▸ hv)
        simp [hvw]

/-- Compatibility of parallel $\beta$-reduction with unary substitution up to $\alpha$-conversion:
if $M \rightrightarrows M'$ and $N \rightrightarrows N'$, then $M[x := N]$ reduces in one parallel
step to a term $\alpha$-convertible to $M'[x := N']$. -/
theorem exists_parallelRed_unarySub {M M' N N' : Term 𝒞 𝒱} {x : 𝒱}
    (hM : ParallelRed M M') (hN : ParallelRed N N') :
    ∃ P, ParallelRed (unarySub M x N) P ∧ AlphaConv P (unarySub M' x N') := by
  rw [unarySub_def, unarySub_def]
  refine exists_parallelRed_sub hM fun u ↦ ?_
  by_cases hux : u = x
  · subst hux; simpa using hN
  · simp [hux, ParallelRed.refl]

private lemma commAlpha_parallelRed_binder_aux {x x₀ y : 𝒱} {M M' M₀ : Term 𝒞 𝒱}
    (hy : y ∉ removeVar x (fv M)) (hy₀ : y ∉ removeVar x₀ (fv M₀))
    (heq : unarySub M x (.var y) = unarySub M₀ x₀ (.var y))
    (hM : ParallelRed M M')
    (ih : ∀ {U' V : Term 𝒞 𝒱},
      AlphaConv U' (unarySub M x (.var x₀)) → ParallelRed (unarySub M x (.var x₀)) V →
        ∃ W', ParallelRed U' W' ∧ AlphaConv W' V) :
    ∃ M₀', ParallelRed M₀ M₀' ∧ x₀ ∉ removeVar x (fv M') ∧
      AlphaConv M₀' (unarySub M' x (.var x₀)) ∧
      ∃ z, z ∉ removeVar x₀ (fv M₀') ∧ z ∉ removeVar x (fv M') ∧
        unarySub M₀' x₀ (.var z) = unarySub M' x (.var z) := by
  obtain ⟨hx₀, hαM₀⟩ := alphaConv_body_of_eq_unarySub hy₀ hy heq.symm
  obtain ⟨P, hP, hαP⟩ := exists_parallelRed_unarySub (x := x) hM (.refl (.var x₀))
  obtain ⟨M₀', hM₀', hαM₀'⟩ := ih hαM₀ hP
  have hx₀' : x₀ ∉ removeVar x (fv M') := fun hmem ↦ by
    obtain ⟨hmemM', hne⟩ := mem_removeVar_iff.mp hmem
    exact hx₀ (mem_removeVar_iff.mpr ⟨fv_subset_of_parallelRed hM hmemM', hne⟩)
  have hα := hαM₀'.trans hαP
  let z := chiPrime (removeVar x₀ (fv M₀') ++ removeVar x (fv M'))
  have hnot := chiPrime_not_mem (removeVar x₀ (fv M₀') ++ removeVar x (fv M'))
  have hsub : unarySub M₀' x₀ (.var z) = unarySub M' x (.var z) := by
    rw [unarySub_def, sub_eq_of_alphaConv hα, ← expand_upd hx₀', ← unarySub_def]
  exact ⟨M₀', hM₀', hx₀', hα, z, fun h ↦ hnot (List.mem_append_left _ h),
    fun h ↦ hnot (List.mem_append_right _ h), hsub⟩

private lemma commAlpha_parallelRed_aux (n : ℕ) :
    ∀ {U U' V : Term 𝒞 𝒱},
      termSize U ≤ n → AlphaConv U' U → ParallelRed U V →
        ∃ W', ParallelRed U' W' ∧ AlphaConv W' V := by
  induction n with
  | zero =>
    intro U _ _ hle _ _
    exact absurd hle (Nat.not_le_of_gt (termSize_pos U))
  | succ n ih =>
    intro U U' V hle hα hUV
    cases hUV with
    | const k =>
      obtain rfl := alphaConv_const_iff.mp hα.symm
      exact ⟨.const k, .const k, .refl _⟩
    | var x =>
      obtain rfl := alphaConv_var_iff.mp hα.symm
      exact ⟨.var x, .var x, .refl _⟩
    | @app M M' N N' hM hN =>
      obtain ⟨M₀, N₀, rfl, hαM, hαN⟩ := alphaConv_app_iff.mp hα.symm
      simp only [termSize_app] at hle
      obtain ⟨M₀', hM₀', hαM'⟩ := ih (by omega) hαM.symm hM
      obtain ⟨N₀', hN₀', hαN'⟩ := ih (by omega) hαN.symm hN
      exact ⟨.app M₀' N₀', .app hM₀' hN₀', .app hαM' hαN'⟩
    | @lam x A A' M M' hA hM =>
      obtain ⟨x₀, A₀, M₀, y, rfl, hαA, hy, hy₀, heq⟩ := alphaConv_lam_iff.mp hα.symm
      simp only [termSize_lam] at hle
      have hsizeM : termSize (unarySub M x (.var x₀)) ≤ n := by
        rw [unarySub_def, termSize_sub_of_isRenaming isRenaming_updateSub_idSub]; omega
      obtain ⟨A₀', hA₀', hαA'⟩ := ih (by omega) hαA.symm hA
      obtain ⟨M₀', hM₀', _, _, z, hz₀, hzx, hsub⟩ :=
        commAlpha_parallelRed_binder_aux hy hy₀ heq hM (ih hsizeM)
      exact ⟨.lam x₀ A₀' M₀', .lam hA₀' hM₀', .lam z hαA' hz₀ hzx hsub⟩
    | @pi x A A' B B' hA hB =>
      obtain ⟨x₀, A₀, B₀, y, rfl, hαA, hy, hy₀, heq⟩ := alphaConv_pi_iff.mp hα.symm
      simp only [termSize_pi] at hle
      have hsizeB : termSize (unarySub B x (.var x₀)) ≤ n := by
        rw [unarySub_def, termSize_sub_of_isRenaming isRenaming_updateSub_idSub]; omega
      obtain ⟨A₀', hA₀', hαA'⟩ := ih (by omega) hαA.symm hA
      obtain ⟨B₀', hB₀', _, _, z, hz₀, hzx, hsub⟩ :=
        commAlpha_parallelRed_binder_aux hy hy₀ heq hB (ih hsizeB)
      exact ⟨.pi x₀ A₀' B₀', .pi hA₀' hB₀', .pi z hαA' hz₀ hzx hsub⟩
    | @beta x A M M' N N' hM hN =>
      obtain ⟨L₀, N₀, rfl, hαL, hαN⟩ := alphaConv_app_iff.mp hα.symm
      obtain ⟨x₀, A₀, M₀, y, rfl, _, hy, hy₀, heq⟩ := alphaConv_lam_iff.mp hαL
      simp only [termSize_app, termSize_lam] at hle
      have hsizeM : termSize (unarySub M x (.var x₀)) ≤ n := by
        rw [unarySub_def, termSize_sub_of_isRenaming isRenaming_updateSub_idSub]; omega
      obtain ⟨M₀', hM₀', hx₀', hαM₀', _⟩ :=
        commAlpha_parallelRed_binder_aux hy hy₀ heq hM (ih hsizeM)
      obtain ⟨N₀', hN₀', hαN'⟩ := ih (by omega) hαN.symm hN
      refine ⟨unarySub M₀' x₀ N₀', .beta x₀ A₀ hM₀' hN₀', ?_⟩
      have hexp : unarySub M' x N' = unarySub (unarySub M' x (.var x₀)) x₀ N' := by
        simpa [unarySub_def] using (expand_upd (M := M') (N := N') (σ := idSub) hx₀')
      exact hexp ▸ alphaConv_unarySub (x := x₀) hαM₀' hαN'

/-- Parallel $\beta$-reduction is $\alpha$-commutative: if $M \sim_\alpha N$ and
$N \rightrightarrows P$, then there exists $Q$ such that $M \rightrightarrows Q$ and
$Q \sim_\alpha P$. -/
theorem commAlpha_parallelRed : CommAlpha (ParallelRed (𝒞 := 𝒞) (𝒱 := 𝒱)) :=
  fun hα hNP ↦ commAlpha_parallelRed_aux (termSize _) le_rfl hα hNP

/-- Many-step $\beta$-reduction is $\alpha$-commutative: if $M \sim_\alpha N$ and
$N \rightarrow_{\beta^*_0} P$, then there exists $Q$ such that $M \rightarrow_{\beta^*_0} Q$ and
$Q \sim_\alpha P$. -/
theorem manyStepBeta_commAlpha : CommAlpha (ManyStepBeta (𝒞 := 𝒞) (𝒱 := 𝒱)) := by
  intro M N P hα hNP
  rw [manyStepBeta_iff_star_parallelRed] at hNP
  obtain ⟨Q, hMQ, hαQP⟩ := commAlpha_star commAlpha_parallelRed hα hNP
  exact ⟨Q, manyStepBeta_iff_star_parallelRed.mpr hMQ, hαQP⟩

/-! ### Takahashi's Complete Development Operator and Pentagon Property for `ParallelRed` -/

/-- Takahashi's complete development operator $M^*$, contracting all $\beta$-redexes present in a
$\lambda$-term simultaneously. -/
def takahashiStar : Term 𝒞 𝒱 → Term 𝒞 𝒱
  | .const k => .const k
  | .var x => .var x
  | .lam x A M => .lam x (takahashiStar A) (takahashiStar M)
  | .pi x A B => .pi x (takahashiStar A) (takahashiStar B)
  | .app (.lam x _ M') N => unarySub (takahashiStar M') x (takahashiStar N)
  | .app M N => .app (takahashiStar M) (takahashiStar N)

@[simp, grind =]
lemma takahashiStar_const (k : 𝒞) : takahashiStar (.const k : Term 𝒞 𝒱) = .const k := rfl

@[simp, grind =]
lemma takahashiStar_var (x : 𝒱) : takahashiStar (.var x : Term 𝒞 𝒱) = .var x := rfl

@[simp, grind =]
lemma takahashiStar_lam (x : 𝒱) (A M : Term 𝒞 𝒱) :
    takahashiStar (.lam x A M) = .lam x (takahashiStar A) (takahashiStar M) := rfl

@[simp, grind =]
lemma takahashiStar_pi (x : 𝒱) (A B : Term 𝒞 𝒱) :
    takahashiStar (.pi x A B) = .pi x (takahashiStar A) (takahashiStar B) := rfl

@[simp, grind =]
lemma takahashiStar_app_lam (x : 𝒱) (A M' N : Term 𝒞 𝒱) :
    takahashiStar (.app (.lam x A M') N) = unarySub (takahashiStar M') x (takahashiStar N) := rfl

@[simp, grind =]
lemma takahashiStar_app_const (k : 𝒞) (N : Term 𝒞 𝒱) :
    takahashiStar (.app (.const k) N) = .app (.const k) (takahashiStar N) := rfl

@[simp, grind =]
lemma takahashiStar_app_var (x : 𝒱) (N : Term 𝒞 𝒱) :
    takahashiStar (.app (.var x) N) = .app (.var x) (takahashiStar N) := rfl

@[simp, grind =]
lemma takahashiStar_app_pi (x : 𝒱) (A B N : Term 𝒞 𝒱) :
    takahashiStar (.app (.pi x A B) N) =
      .app (.pi x (takahashiStar A) (takahashiStar B)) (takahashiStar N) := rfl

@[simp, grind =]
lemma takahashiStar_app_app (M₁ M₂ N : Term 𝒞 𝒱) :
    takahashiStar (.app (.app M₁ M₂) N) =
      .app (takahashiStar (.app M₁ M₂)) (takahashiStar N) := rfl

/-- On an application whose function subterm is not a $\lambda$-abstraction, `takahashiStar` acts
homomorphically on both subterms. -/
theorem takahashiStar_app_of_not_lam {M N : Term 𝒞 𝒱} (h : ∀ x A M', M ≠ .lam x A M') :
    takahashiStar (.app M N) = .app (takahashiStar M) (takahashiStar N) := by
  cases M with
  | lam x A M' => exact absurd rfl (h x A M')
  | _ => rfl

/-- Every $\lambda$-term reduces in one parallel $\beta$-reduction step to its complete development
`takahashiStar M`. -/
theorem parallelRed_takahashiStar (M : Term 𝒞 𝒱) : ParallelRed M (takahashiStar M) := by
  induction M with
  | const k => exact .const k
  | var x => exact .var x
  | lam _ _ _ ihA ihM => exact .lam ihA ihM
  | pi _ _ _ ihA ihB => exact .pi ihA ihB
  | app M N ihM ihN =>
    cases M with
    | lam x A M' =>
      obtain ⟨_, _, hEq, _, hM'⟩ := parallelRed_lam_iff.mp ihM
      injection hEq with _ _ hbody; subst hbody; exact .beta x A hM' ihN
    | _ => exact .app ihM ihN

private lemma takahashi_aux (n : ℕ) :
    ∀ {M N : Term 𝒞 𝒱},
      termSize M ≤ n → ParallelRed M N →
        ∃ P, ParallelRed N P ∧ AlphaConv P (takahashiStar M) := by
  induction n with
  | zero => intro M _ hle _; exact absurd hle (Nat.not_le_of_gt (termSize_pos M))
  | succ n ih =>
    intro M N hle h
    cases M with
    | const k => obtain rfl := parallelRed_const_iff.mp h; exact ⟨.const k, .const k, .refl _⟩
    | var x => obtain rfl := parallelRed_var_iff.mp h; exact ⟨.var x, .var x, .refl _⟩
    | lam x A M₀ =>
      obtain ⟨A', M₀', rfl, hA, hM₀⟩ := parallelRed_lam_iff.mp h
      rw [termSize_lam] at hle
      obtain ⟨PA, hPA, hαA⟩ := ih (by omega) hA
      obtain ⟨PM, hPM, hαM⟩ := ih (by omega) hM₀
      exact ⟨.lam x PA PM, .lam hPA hPM, .lam_congr hαA hαM⟩
    | pi x A B =>
      obtain ⟨A', B', rfl, hA, hB⟩ := parallelRed_pi_iff.mp h
      rw [termSize_pi] at hle
      obtain ⟨PA, hPA, hαA⟩ := ih (by omega) hA
      obtain ⟨PB, hPB, hαB⟩ := ih (by omega) hB
      exact ⟨.pi x PA PB, .pi hPA hPB, .pi_congr hαA hαB⟩
    | app M₀ M₁ =>
      by_cases hlam : ∃ x A D, M₀ = .lam x A D
      · obtain ⟨x, A, D, rfl⟩ := hlam
        rw [termSize_app, termSize_lam] at hle
        rw [takahashiStar_app_lam]
        rcases parallelRed_app_iff.mp h with ⟨L', N₁, rfl, hL, h₁⟩ |
            ⟨x', A', D₀, N₀, N₁, hEq, rfl, h₀, h₁⟩
        · obtain ⟨B, N₀, rfl, _, h₀⟩ := parallelRed_lam_iff.mp hL
          obtain ⟨P₀, hP₀, hα₀⟩ := ih (by omega) h₀
          obtain ⟨P₁, hP₁, hα₁⟩ := ih (by omega) h₁
          exact ⟨unarySub P₀ x P₁, .beta x B hP₀ hP₁, alphaConv_unarySub hα₀ hα₁⟩
        · injection hEq with hx hA hD
          subst hx hA hD
          obtain ⟨P₀, hP₀, hα₀⟩ := ih (by omega) h₀
          obtain ⟨P₁, hP₁, hα₁⟩ := ih (by omega) h₁
          obtain ⟨Q, hQ, hαQ⟩ := exists_parallelRed_unarySub (x := x) hP₀ hP₁
          exact ⟨Q, hQ, hαQ.trans (alphaConv_unarySub hα₀ hα₁)⟩
      · have hnot : ∀ x A D, M₀ ≠ .lam x A D := fun x A D hEq ↦ hlam ⟨x, A, D, hEq⟩
        rw [termSize_app] at hle
        rw [takahashiStar_app_of_not_lam hnot]
        rcases parallelRed_app_iff.mp h with ⟨M₀', N₁, rfl, h₀, h₁⟩ |
            ⟨x, A, D, _, _, hEq, _⟩
        · have hpos := termSize_pos M₀
          have hpos₁ := termSize_pos M₁
          obtain ⟨P₀, hP₀, hα₀⟩ := ih (by omega) h₀
          obtain ⟨P₁, hP₁, hα₁⟩ := ih (by omega) h₁
          exact ⟨.app P₀ P₁, .app hP₀ hP₁, .app hα₀ hα₁⟩
        · exact absurd hEq (hnot x A D)

/-- Takahashi's triangle lemma up to $\alpha$-conversion: every one-step parallel reduct `N` of `M`
reduces in one parallel step to a term $\alpha$-convertible to `takahashiStar M`. -/
theorem exists_parallelRed_takahashiStar {M N : Term 𝒞 𝒱} (h : ParallelRed M N) :
    ∃ P, ParallelRed N P ∧ AlphaConv P (takahashiStar M) :=
  takahashi_aux (termSize M) le_rfl h

/-- Parallel $\beta$-reduction satisfies the pentagon property (diamond property up to
$\alpha$-conversion). -/
theorem pent_parallelRed : Pent (ParallelRed (𝒞 := 𝒞) (𝒱 := 𝒱)) := by
  intro _ _ _ hMN hMP
  obtain ⟨Q₁, hNQ₁, hα₁⟩ := exists_parallelRed_takahashiStar hMN
  obtain ⟨Q₂, hPQ₂, hα₂⟩ := exists_parallelRed_takahashiStar hMP
  exact ⟨Q₁, Q₂, hNQ₁, hPQ₂, hα₁.trans hα₂.symm⟩

/-! ### Church–Rosser Theorems and Syntactic Consistency Corollaries -/

/-- First Church–Rosser theorem: many-step $\beta$-reduction satisfies the pentagon property
(confluence up to $\alpha$-conversion). -/
theorem church_rosser_manyStep : Pent (ManyStepBeta (𝒞 := 𝒞) (𝒱 := 𝒱)) := by
  intro _ _ _ hMN hMP
  rw [manyStepBeta_iff_star_parallelRed] at hMN hMP
  obtain ⟨Q₁, Q₂, hNQ₁, hPQ₂, hα⟩ :=
    pent_star_of_pent commAlpha_parallelRed pent_parallelRed hMN hMP
  exact ⟨Q₁, Q₂, manyStepBeta_iff_star_parallelRed.mpr hNQ₁,
    manyStepBeta_iff_star_parallelRed.mpr hPQ₂, hα⟩

/-- Second Church–Rosser theorem: any two $\beta$-convertible $\lambda$-terms `M` and `N` reduce in
finitely many $\beta$-steps to $\alpha$-convertible common reducts. -/
theorem church_rosser_conv {M N : Term 𝒞 𝒱} (h : BetaConv M N) :
    ∃ P₁ P₂, ManyStepBeta M P₁ ∧ ManyStepBeta N P₂ ∧ AlphaConv P₁ P₂ := by
  rw [betaConv_def, eqClosure_def] at h
  induction h with
  | refl M => exact ⟨M, M, .refl M, .refl M, .refl M⟩
  | step hMK _ ih =>
    obtain ⟨Q₁, Q₂, hKQ₁, hNQ₂, hαQ⟩ := ih
    rcases symClosure_iff.mp hMK with (hαMK | hβMK) | (hαKM | hβKM)
    · obtain ⟨P₁, hMP₁, hαP₁⟩ := manyStepBeta_commAlpha hαMK hKQ₁
      exact ⟨P₁, Q₂, hMP₁, hNQ₂, hαP₁.trans hαQ⟩
    · exact ⟨Q₁, Q₂, (ManyStepBeta.single hβMK).trans hKQ₁, hNQ₂, hαQ⟩
    · obtain ⟨P₁, hMP₁, hαP₁⟩ := manyStepBeta_commAlpha hαKM.symm hKQ₁
      exact ⟨P₁, Q₂, hMP₁, hNQ₂, hαP₁.trans hαQ⟩
    · obtain ⟨P₁, R₁, hMP₁, hQ₁R₁, hαP₁R₁⟩ :=
        church_rosser_manyStep (.single hβKM) hKQ₁
      obtain ⟨P₂, hQ₂P₂, hαP₂R₁⟩ := manyStepBeta_commAlpha hαQ.symm hQ₁R₁
      exact ⟨P₁, P₂, hMP₁, hNQ₂.trans hQ₂P₂, hαP₁R₁.trans hαP₂R₁.symm⟩

/-- Characterization of $\beta$-conversion in terms of convergent many-step $\beta$-reductions up
to $\alpha$-conversion. -/
theorem betaConv_iff_exists_manyStepBeta {M N : Term 𝒞 𝒱} :
    BetaConv M N ↔ ∃ P₁ P₂, ManyStepBeta M P₁ ∧ ManyStepBeta N P₂ ∧ AlphaConv P₁ P₂ :=
  ⟨church_rosser_conv, fun ⟨_, _, hM, hN, hα⟩ ↦
    (BetaConv.of_manyStepBeta hM).trans ((BetaConv.of_alphaConv hα).trans
      (BetaConv.of_manyStepBeta hN).symm)⟩

/-- A $\Pi$-type is never $\beta$-convertible to a constant (sort). -/
theorem not_betaConv_pi_const {x : 𝒱} {s : 𝒞} {A B : Term 𝒞 𝒱} :
    ¬ BetaConv (.pi x A B) (.const s) := fun h ↦ by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain ⟨_, _, rfl, _, _⟩ := manyStepBeta_pi_inversion h₁
  obtain rfl := manyStepBeta_const_iff.mp h₂
  rcases alphaConv_pi_iff.mp hα with ⟨_, _, _, _, hEq, _⟩; cases hEq

/-- A variable is never $\beta$-convertible to a constant (sort). -/
theorem not_betaConv_var_const {x : 𝒱} {s : 𝒞} :
    ¬ BetaConv (.var x : Term 𝒞 𝒱) (.const s) := fun h ↦ by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain rfl := manyStepBeta_var_iff.mp h₁
  obtain rfl := manyStepBeta_const_iff.mp h₂
  cases alphaConv_var_iff.mp hα

/-- A variable is never $\beta$-convertible to a $\Pi$-type. -/
theorem not_betaConv_var_pi {y x : 𝒱} {A B : Term 𝒞 𝒱} :
    ¬ BetaConv (.var y) (.pi x A B) := fun h ↦ by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain rfl := manyStepBeta_var_iff.mp h₁
  obtain ⟨_, _, rfl, _, _⟩ := manyStepBeta_pi_inversion h₂
  cases alphaConv_var_iff.mp hα

/-- A $\lambda$-abstraction is never $\beta$-convertible to a constant (sort). -/
theorem not_betaConv_lam_const {x : 𝒱} {s : 𝒞} {A M : Term 𝒞 𝒱} :
    ¬ BetaConv (.lam x A M) (.const s) := fun h ↦ by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain ⟨_, _, rfl, _, _⟩ := manyStepBeta_lam_inversion h₁
  obtain rfl := manyStepBeta_const_iff.mp h₂
  rcases alphaConv_lam_iff.mp hα with ⟨_, _, _, _, hEq, _⟩; cases hEq

/-- A $\lambda$-abstraction is never $\beta$-convertible to a $\Pi$-type. -/
theorem not_betaConv_lam_pi {x y : 𝒱} {A M B C : Term 𝒞 𝒱} :
    ¬ BetaConv (.lam x A M) (.pi y B C) := fun h ↦ by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain ⟨_, _, rfl, _, _⟩ := manyStepBeta_lam_inversion h₁
  obtain ⟨_, _, rfl, _, _⟩ := manyStepBeta_pi_inversion h₂
  rcases alphaConv_lam_iff.mp hα with ⟨_, _, _, _, hEq, _⟩; cases hEq

/-- A variable is never $\beta$-convertible to a $\lambda$-abstraction. -/
theorem not_betaConv_var_lam {y x : 𝒱} {A M : Term 𝒞 𝒱} :
    ¬ BetaConv (.var y) (.lam x A M) := fun h ↦ by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain rfl := manyStepBeta_var_iff.mp h₁
  obtain ⟨_, _, rfl, _, _⟩ := manyStepBeta_lam_inversion h₂
  cases alphaConv_var_iff.mp hα

/-- Two constants (sorts) are $\beta$-convertible if and only if they are equal. -/
@[simp, grind =]
theorem betaConv_const_iff {s₁ s₂ : 𝒞} :
    BetaConv (.const s₁ : Term 𝒞 𝒱) (.const s₂) ↔ s₁ = s₂ :=
  ⟨fun h ↦ by
    obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
    obtain rfl := manyStepBeta_const_iff.mp h₁
    obtain rfl := manyStepBeta_const_iff.mp h₂
    injection alphaConv_const_iff.mp hα with hs; exact hs.symm,
    fun h ↦ h ▸ .refl _⟩

/-- Two variables are $\beta$-convertible if and only if they are equal. -/
@[simp, grind =]
theorem betaConv_var_iff {x₁ x₂ : 𝒱} :
    BetaConv (.var x₁ : Term 𝒞 𝒱) (.var x₂) ↔ x₁ = x₂ :=
  ⟨fun h ↦ by
    obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv h
    obtain rfl := manyStepBeta_var_iff.mp h₁
    obtain rfl := manyStepBeta_var_iff.mp h₂
    injection alphaConv_var_iff.mp hα with hx; exact hx.symm,
    fun h ↦ h ▸ .refl _⟩

end ParallelProperties

end Papers.arxiv_2607_20188
