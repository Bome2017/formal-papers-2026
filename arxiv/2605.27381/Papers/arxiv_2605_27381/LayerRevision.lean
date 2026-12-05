module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien-Ping Lu, "A Relative-Computability
   Theory of Self-Improving Agents", arXiv:2605.27381, https://arxiv.org/abs/2605.27381.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27381.Defs
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Approximation.Limit
import TauCeti.Computability.Jump.Iterate
import TauCeti.Computability.RecursiveIn

/-!
# Local Closure, Degree-Bounded Revision, Jump Stabilization, and Nested Revision

This module formalizes the core computability and revision-hierarchy results of Sections 2, 4, 5,
6, and 7 of Chien-Ping Lu (`arXiv:2605.27381`) under standard Lean axioms:

* **Theorem 1 (`classical_jump_theorem`, `main.tex:149-152`)**:
  $A <_T A'$ for every set $A \subseteq \mathbb{N}$.
* **Theorem 2 (`relativized_limit_lemma`, `main.tex:165-168`)**:
  $B \leq_T A'$ if and only if $B$ is limit-computable relative to $A$.
* **Theorem 3 (`local_closure_and_escape`, `main.tex:213-220`)**:
  $\mathcal{C}(A)$ is locally closed under oracle computation, whereas $A' \notin \mathcal{C}(A)$.
* **Theorem 4 (`internal_self_modification_degree_bounded`,
  `main.tex:234-245`)**: for every finite internal revision process $e_{s+1} = F(e_s)$ over $A$ and
  every finite stage $s$, any set decided by $e_s$ lies in $\mathcal{C}(A)$, and no finite stage
  decides $A'$.
* **Proposition 1 (`finite_internal_iteration_no_ascent`,
  `main.tex:247-254`)**: no finite stage of a finite internal revision process over $A$ decides a
  set $C$ with $A <_T C$.
* **Theorem 5 (`stabilized_revision_iff_jump`, `main.tex:264-273`)**:
  a set $B$ is the stabilized outcome of a one-level stable revision process over $A$ if and only
  if $B \leq_T A'$.
* **Proposition 2 (`stabilization_computableIn_jump`,
  `main.tex:275-286`)**: the pointwise limit function $x \mapsto \lim_{s \to \infty} g(x, s)$ of
  any one-level stable revision process over $A$ is computable in $A'$.
* **Theorem 6 (`two_level_stable_revision_iff_second_jump`,
  `main.tex:296-346`)**: a set $B$ is the stabilized outcome of a two-level nested stable revision
  process over $A$ if and only if $B \leq_T A''$.
* **Conjecture 1 (`nested_stable_revision_iff_iterate_jump` &
  `nested_stable_revision_correspondence_of_three_le`, `main.tex:352-354`)**: proved
  unconditionally for all $n \in \mathbb{N}$ (and strictly exceeding $A''$ for every $n \ge 3$) via
  the iterated relativized Limit Lemma.
-/

public section

open Denumerable Encodable Filter PaperLib TauCeti.Approximation TauCeti.Oracle.Single

namespace Papers.arxiv_2605_27381

/-! ### Section 2: Classical Jump Theorem and Relativized Limit Lemma (`main.tex:149-168`) -/

/-- **Theorem 1 (`\label{thm:jump}`, `main.tex:149-152`, Classical jump theorem).**
For every set $A \subseteq \mathbb{N}$, one has $A <_T A'$. -/
public theorem classical_jump_theorem (A : Set ℕ) :
    StrictSetTuringReducible A (turingJump A) :=
  strictSetTuringReducible_iff.mpr
    ⟨setTuringReducible_iff_turingReducible.mpr (Set.turingReducible_jump A),
      fun h ↦ Set.not_jump_turingReducible A (setTuringReducible_iff_turingReducible.mp h)⟩

/-- **Theorem 2 (`\label{thm:limitlemma}`, `main.tex:165-168`, Relativized limit lemma).**
For every oracle $A \subseteq \mathbb{N}$ and every set $B \subseteq \mathbb{N}$, one has
$B \leq_T A'$ if and only if $B$ is limit-computable relative to $A$. -/
public theorem relativized_limit_lemma (A B : Set ℕ) :
    SetTuringReducible B (turingJump A) ↔ IsLimitComputableIn B A := by
  rw [setTuringReducible_iff_turingReducible,
    TauCeti.Approximation.turingReducible_jump_iff_exists_converges,
    isLimitComputableIn_iff_exists_converges]

/-! ### Section 4: Local Closure and Escape (`main.tex:209-229`) -/

/-- **Theorem 3 (`\label{thm:closureescape}`, `main.tex:213-220`, Local closure versus escape).**
For every oracle $A \subseteq \mathbb{N}$, the computational layer $\mathcal{C}(A)$ is locally
closed under oracle computation ($B \in \mathcal{C}(A)$ and $C \leq_T B$ imply
$C \in \mathcal{C}(A)$), whereas the Turing jump $A'$ does not belong to $\mathcal{C}(A)$. -/
public theorem local_closure_and_escape (A : Set ℕ) :
    (∀ ⦃B C : Set ℕ⦄, B ∈ computationalLayer A → SetTuringReducible C B →
      C ∈ computationalLayer A) ∧
    turingJump A ∉ computationalLayer A := by
  refine ⟨fun B C hBA hCB ↦ ?_, fun hJ ↦ ?_⟩
  · rw [mem_computationalLayer_iff] at hBA ⊢
    exact hCB.trans hBA
  · rw [mem_computationalLayer_iff, setTuringReducible_iff_turingReducible] at hJ
    exact Set.not_jump_turingReducible A hJ

/-- The computational layer $\mathcal{C}(A)$ is closed under parity joins $B_1 \oplus B_2$. -/
public theorem turingJoin_mem_computationalLayer {A B₁ B₂ : Set ℕ}
    (h₁ : B₁ ∈ computationalLayer A) (h₂ : B₂ ∈ computationalLayer A) :
    B₁.turingJoin B₂ ∈ computationalLayer A := by
  rw [mem_computationalLayer_iff, setTuringReducible_iff_turingReducible] at h₁ h₂ ⊢
  exact Set.oracle_turingJoin_turingReducible_iff.mpr ⟨h₁, h₂⟩

/-! ### Section 5: Finite Internal Revision Is Degree-Bounded (`main.tex:230-258`) -/

/-- The generated index sequence $s \mapsto e_s$ of a finite internal revision process over $A$ is
itself $A$-computable. -/
public theorem FiniteInternalRevisionProcess.computableIn_stageIndex {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) :
    ComputableIn {A.oracle} P.stageIndex := by
  have hstep : ComputableIn₂ {A.oracle} (fun (_ : ℕ) (q : ℕ × ℕ) ↦ P.step q.2) :=
    P.computableIn_step.comp (ComputableIn.snd.comp ComputableIn.snd)
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const P.initIndex) hstep) fun s ↦ ?_
  congr 1
  induction s with
  | zero =>
    rw [FiniteInternalRevisionProcess.stageIndex_zero]
    rfl
  | succ s ih =>
    rw [FiniteInternalRevisionProcess.stageIndex_succ, ← ih]
    rfl

/-- **Theorem 4 (`\label{thm:degreebounded}`, `main.tex:234-245`, Internal self-modification is
degree-bounded).** For every oracle $A$, every finite internal revision process $e_{s+1} = F(e_s)$
over $A$, and every finite stage $s \in \mathbb{N}$, any set $B$ decided by the $A$-oracle machine
with index $e_s$ belongs to $\mathcal{C}(A)$; in particular, no finite stage decides $A'$. -/
public theorem internal_self_modification_degree_bounded {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) (s : ℕ) :
    (∀ B : Set ℕ, DecidesSet A (P.stageIndex s) B → B ∈ computationalLayer A) ∧
    ¬DecidesSet A (P.stageIndex s) (turingJump A) := by
  have hmem : ∀ B : Set ℕ, DecidesSet A (P.stageIndex s) B → B ∈ computationalLayer A := by
    intro B hB
    rw [mem_computationalLayer_iff, setTuringReducible_iff_exists_oracleEval]
    exact ⟨P.stageIndex s, decidesSet_iff.mp hB⟩
  exact ⟨hmem, fun hJ ↦ (local_closure_and_escape A).2 (hmem (turingJump A) hJ)⟩

/-- **Proposition 1 (`\label{prop:noascent}`, `main.tex:247-254`, Finite internal iteration does
not realize ascent).** Under the hypotheses of Theorem 4, no finite stage $s$ of the internally
self-modifying process over $A$ decides a set $C \subseteq \mathbb{N}$ with $A <_T C$. -/
public theorem finite_internal_iteration_no_ascent {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) (s : ℕ) {C : Set ℕ}
    (hC : DecidesSet A (P.stageIndex s) C) :
    ¬StrictSetTuringReducible A C := by
  intro hstrict
  have hCA : C ∈ computationalLayer A :=
    (internal_self_modification_degree_bounded P s).1 C hC
  exact (strictSetTuringReducible_iff.mp hstrict).2 (mem_computationalLayer_iff.mp hCA)

/-! ### Section 6: Stabilized Revision Corresponds to the Jump (`main.tex:260-291`) -/

/-- **Proposition 2 (`\label{prop:stabilization}`, `main.tex:275-286`, Stabilization can raise the
degree / stabilized output is jump-computable).** For every oracle $A$ and every one-level stable
revision process `P` over $A$, the stabilized output $x \mapsto \lim_{s \to \infty} g(x, s)$ is
computable relative to $A'$. -/
public theorem stabilization_computableIn_jump {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) :
    ComputableIn {(turingJump A).oracle} P.limitFun := by
  have hswap : ComputableIn₂ {A.oracle} (Function.swap P.approx) :=
    P.computableIn_approx.comp (Primrec.snd.pair Primrec.fst).computableIn
  exact P.converges_swap_limitFun.computableIn_jump hswap

/-- Set-outcome specialization of Proposition 2 (`main.tex:277-281`): if a one-level stable
revision process over $A$ stabilizes to $\chi_B$, then $B \leq_T A'$. -/
public theorem stabilization_set_turingReducible_jump {A B : Set ℕ}
    (P : OneLevelStableRevisionProcess A) (hB : P.HasSetOutcome B) :
    SetTuringReducible B (turingJump A) := by
  rw [setTuringReducible_iff_computableIn_charFun, ← P.hasSetOutcome_eq_iff.mp hB]
  exact stabilization_computableIn_jump P

/-- **Theorem 5 (`\label{thm:jumpbridge}`, `main.tex:264-273`, Stabilized revision corresponds to
the jump).** For every oracle $A \subseteq \mathbb{N}$ and every set $B \subseteq \mathbb{N}$, $B$
is the stabilized outcome of a one-level stable revision process over $A$ if and only if
$B \leq_T A'$. -/
public theorem stabilized_revision_iff_jump (A B : Set ℕ) :
    (∃ P : OneLevelStableRevisionProcess A, P.HasSetOutcome B) ↔
      SetTuringReducible B (turingJump A) := by
  rw [relativized_limit_lemma, isLimitComputableIn_iff]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.approx, P.computableIn_approx, P.hasSetOutcome_iff.mp hP⟩
  · rintro ⟨g, hg, hlim⟩
    let P : OneLevelStableRevisionProcess A :=
      { approx := g
        computableIn_approx := hg
        exists_limit := fun x ↦ ⟨charFun B x, hlim x⟩ }
    exact ⟨P, P.hasSetOutcome_iff.mpr hlim⟩

/-! ### Section 7: Two-Level Nested Revision and Iterated Jumps (`main.tex:292-355`) -/

/-- **Theorem 6 (`\label{thm:secondjump}`, `main.tex:296-346`, Two-level nested stable revision
corresponds to the second jump).** For every oracle $A \subseteq \mathbb{N}$ and every set
$B \subseteq \mathbb{N}$, $B$ is the stabilized outcome of a two-level nested stable revision
process over $A$ if and only if $B \leq_T A''$. -/
public theorem two_level_stable_revision_iff_second_jump (A B : Set ℕ) :
    (∃ P : TwoLevelStableRevisionProcess A, P.HasSetOutcome B) ↔
      SetTuringReducible B (turingJump (turingJump A)) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨g, hgIn, hgOut⟩ := P.hasSetOutcome_iff.mp hP
    have hgEq : P.innerLimit = g := P.innerLimit_eq_of_eventually hgIn
    let fIn : ℕ → ℕ × ℕ → ℕ := fun t p ↦ P.approx p.1 p.2 t
    have hfIn : ComputableIn₂ {A.oracle} fIn := by
      have hperm : Primrec (fun q : ℕ × (ℕ × ℕ) ↦ (q.2.1, q.2.2, q.1)) :=
        (Primrec.fst.comp Primrec.snd).pair
          ((Primrec.snd.comp Primrec.snd).pair Primrec.fst)
      exact P.computableIn_approx.comp hperm.computableIn
    have hconvIn : Converges fIn (Function.uncurry P.innerLimit) :=
      converges_iff_eventually.mpr fun p ↦ P.eventually_eq_innerLimit p.1 p.2
    have hgComp : ComputableIn₂ {(turingJump A).oracle} P.innerLimit :=
      PaperLib.Approximation.computableIn_jump_of_converges hconvIn hfIn
    have hlimOut : IsLimitComputableIn B (turingJump A) :=
      isLimitComputableIn_iff.mpr ⟨P.innerLimit, hgComp, fun x ↦ hgEq.symm ▸ hgOut x⟩
    exact (relativized_limit_lemma (turingJump A) B).mpr hlimOut
  · intro hB
    obtain ⟨g, hgComp, hgLim⟩ :=
      isLimitComputableIn_iff.mp ((relativized_limit_lemma (turingJump A) B).mp hB)
    have hgUncurry : ComputableIn {(turingJump A).oracle} (Function.uncurry g) := hgComp
    obtain ⟨h₀, hh₀Comp, hh₀Conv⟩ :=
      PaperLib.Approximation.exists_computableIn_converges_of_computableIn_jump
        (Z := A) hgUncurry
    let h : ℕ → ℕ → ℕ → ℕ := fun x s t ↦ h₀ t (x, s)
    have hhComp : ComputableIn {A.oracle} (fun p : ℕ × ℕ × ℕ ↦ h p.1 p.2.1 p.2.2) := by
      have hperm : Primrec (fun p : ℕ × ℕ × ℕ ↦ (p.2.2, (p.1, p.2.1))) :=
        (Primrec.snd.comp Primrec.snd).pair
          (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
      exact hh₀Comp.comp hperm.computableIn
    have hh₀Lim : ∀ x s, ∀ᶠ t in atTop, h x s t = g x s :=
      fun x s ↦ converges_iff_eventually.mp hh₀Conv (x, s)
    let P : TwoLevelStableRevisionProcess A :=
      { approx := h
        computableIn_approx := hhComp
        exists_nested_limit :=
          ⟨g, hh₀Lim, fun x ↦ ⟨charFun B x, hgLim x⟩⟩ }
    exact ⟨P, P.hasSetOutcome_iff.mpr ⟨g, hh₀Lim, hgLim⟩⟩

/-- **Iterated jump correspondence for $n$-level nested stable revision (`main.tex:352-354`).**
For every $n \in \mathbb{N}$, oracle $A \subseteq \mathbb{N}$, and set $B \subseteq \mathbb{N}$,
$B$ is the stabilized outcome of an $n$-level nested stable revision process over $A$ if and only
if $B \leq_T A^{(n)}$ (`Set.jump^[n] A`). This resolves Conjecture 1 (`main.tex:352-354`) in the
affirmative under standard Lean axioms. -/
public theorem nested_stable_revision_iff_iterate_jump (n : ℕ) (A B : Set ℕ) :
    (∃ P : NLevelStableRevisionProcess A n, P.HasSetOutcome B) ↔
      SetTuringReducible B (Set.jump^[n] A) := by
  rw [setTuringReducible_iff_turingReducible,
    PaperLib.Approximation.turingReducible_iterate_jump_iff_exists_iteratedConverges]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.approx, P.computableIn_approx, P.hasSetOutcome_iff.mp hP⟩
  · rintro ⟨f, hf, hconv⟩
    let P : NLevelStableRevisionProcess A n :=
      { approx := f
        computableIn_approx := hf
        exists_limit := ⟨charFun B, hconv⟩ }
    exact ⟨P, P.hasSetOutcome_iff.mpr hconv⟩

/-- Class-equality form of Conjecture 1 (`main.tex:352-354`): the class of stabilized set outcomes
of $n$-level nested stable revision over $A$ equals $\mathcal{C}(A^{(n)})$, and for every
$n \ge 3$ its canonical complete representative $A^{(n)}$ lies strictly above $A''$. -/
public theorem nested_stable_revision_correspondence_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (A : Set ℕ) :
    {B : Set ℕ | ∃ P : NLevelStableRevisionProcess A n, P.HasSetOutcome B} =
        computationalLayer (Set.jump^[n] A) ∧
      StrictSetTuringReducible (turingJump (turingJump A)) (Set.jump^[n] A) := by
  refine ⟨Set.ext fun B ↦ ?_, strictSetTuringReducible_iff.mpr ?_⟩
  · change (∃ P : NLevelStableRevisionProcess A n, P.HasSetOutcome B) ↔
        B ∈ computationalLayer (Set.jump^[n] A)
    rw [mem_computationalLayer_iff]
    exact nested_stable_revision_iff_iterate_jump n A B
  · have h₂ : turingJump (turingJump A) = Set.jump^[2] A := rfl
    rw [h₂, setTuringReducible_iff_turingReducible, setTuringReducible_iff_turingReducible]
    exact ⟨Set.turingReducible_iterate_jump_of_le A (by omega),
      Set.not_iterate_jump_turingReducible_of_lt A (by omega)⟩

/-! ### Non-vacuity witnesses for Sections 5–7 -/

/-- Non-vacuity witness for Theorem 4, Theorem 5, and Theorem 6 over $A = \emptyset$:
1. A non-trivial finite internal revision process switching at step `0` from the constant-`0`
   decider (`∅`) to the universal oracle decider (`A`) decides non-trivial sets in $\mathcal{C}(A)$
   at every stage while never reaching $A'$.
2. A concrete one-level stable revision process over $\emptyset$ stabilizes to $\emptyset'$, which
   escapes $\mathcal{C}(\emptyset)$ ($0 <_T 0'$).
3. A concrete two-level nested stable revision process over $\emptyset$ stabilizes to $\emptyset''$,
   which escapes $\mathcal{C}(\emptyset')$ ($0' <_T 0''$). -/
public theorem nonvacuity_revision_hierarchy_separation :
    (∃ P₀ : FiniteInternalRevisionProcess {0},
      P₀.stageIndex 0 ≠ P₀.stageIndex 1 ∧
      DecidesSet {0} (P₀.stageIndex 0) ∅ ∧
      DecidesSet {0} (P₀.stageIndex 1) {0} ∧
      ¬DecidesSet {0} (P₀.stageIndex 1) (turingJump {0})) ∧
    (∃ P₁ : OneLevelStableRevisionProcess ∅,
      P₁.HasSetOutcome (turingJump ∅) ∧
      turingJump ∅ ∉ computationalLayer ∅) ∧
    (∃ P₂ : TwoLevelStableRevisionProcess ∅,
      P₂.HasSetOutcome (turingJump (turingJump ∅)) ∧
      turingJump (turingJump ∅) ∉ computationalLayer (turingJump ∅)) := by
  refine ⟨?_, ?_, ?_⟩
  · let e₀ : ℕ := encode Code.zero
    let e₁ : ℕ := encode Code.oracle
    let P₀ : FiniteInternalRevisionProcess {0} :=
      { step := fun _ ↦ e₁
        computableIn_step := ComputableIn.const e₁
        initIndex := e₀ }
    refine ⟨P₀, ?_, ?_, ?_, (internal_self_modification_degree_bounded P₀ 1).2⟩
    · rw [FiniteInternalRevisionProcess.stageIndex_zero,
        FiniteInternalRevisionProcess.stageIndex_succ]
      simp only [P₀, e₀, e₁, ne_eq, encode_inj]
      rintro ⟨⟩
    · rw [FiniteInternalRevisionProcess.stageIndex_zero]
      exact decidesSet_encode_zero {0}
    · rw [FiniteInternalRevisionProcess.stageIndex_succ]
      exact decidesSet_encode_oracle {0}
  · obtain ⟨P₁, hP₁⟩ :=
      (stabilized_revision_iff_jump ∅ (turingJump ∅)).mpr (SetTuringReducible.refl _)
    exact ⟨P₁, hP₁, (local_closure_and_escape ∅).2⟩
  · obtain ⟨P₂, hP₂⟩ :=
      (two_level_stable_revision_iff_second_jump ∅ (turingJump (turingJump ∅))).mpr
        (SetTuringReducible.refl _)
    exact ⟨P₂, hP₂, (local_closure_and_escape (turingJump ∅)).2⟩

end Papers.arxiv_2605_27381
