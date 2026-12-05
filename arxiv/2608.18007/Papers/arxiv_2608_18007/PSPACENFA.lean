module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.ComplexityNPHard
public import Mathlib.Computability.RegularExpressions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Canonical Regular-Expression Encoding and Thompson ε-NFA (Appendix A, `lemma:inPSPACE`)

This module provides the canonical RPN bitstring encoding `encRegularExpression` of Mathlib's
`RegularExpression Bool`, the decision sets `pureRegInterNonempty` and `pureRegInterEmpty` for
Theorem `lemma:inPSPACE` (`main.tex:830-832`), Thompson's linear-size ε-NFA construction
`thompsonNFA` (`main.tex:982`), and polynomial-time ε-closure and 1-letter reachability queries
`epsReach` and `charReach`.

## Main definitions

* `Papers.arxiv_2608_18007.regexToRPN`, `Papers.arxiv_2608_18007.encRegularExpression`,
  `Papers.arxiv_2608_18007.encPureRegInstance`: canonical RPN encoding of regular expressions and
  intersection-emptiness instances `(s, α)`.
* `Papers.arxiv_2608_18007.pureRegInterNonempty`,
  `Papers.arxiv_2608_18007.pureRegInterEmpty`: decision sets for `s.lang ∩ α.matches'`.
* `Papers.arxiv_2608_18007.thompsonNFA`, `Papers.arxiv_2608_18007.NFAAccepts`: Thompson's ε-NFA
  and its acceptance relation.
* `Papers.arxiv_2608_18007.epsReach`, `Papers.arxiv_2608_18007.charReach`: polynomial-time
  ε-reachability and single-letter reachability queries.

## Main results

* `Papers.arxiv_2608_18007.thompsonNFA_accepts_iff`: `NFAAccepts` of `thompsonNFA (regexToRPN α)`
  agrees with `α.matches'`.
* `Papers.arxiv_2608_18007.epsReach_eq_true_iff`,
  `Papers.arxiv_2608_18007.charReach_eq_true_iff`: exactness of `epsReach` and `charReach`.
* `Papers.arxiv_2608_18007.computableInPolyTime_thompsonNFA`,
  `Papers.arxiv_2608_18007.computableInPolyTime_epsReach`,
  `Papers.arxiv_2608_18007.computableInPolyTime_charReach`: polynomial-time computability.

## References

* Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended version)*,
  arXiv:2608.18007, Section 6 & Appendix A (Theorem `lemma:inPSPACE`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Canonical RPN Encoding of Regular Expressions -/

section RegexEncoding

/-- AST size of a `RegularExpression`. -/
@[expose] def regexSize {α : Type*} : RegularExpression α → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 1
  | .comp r t => regexSize r + regexSize t + 1
  | .plus r t => regexSize r + regexSize t + 1
  | .star r => regexSize r + 1

/-- Every regular expression has positive AST size. -/
theorem regexSize_pos {α : Type*} (r : RegularExpression α) : 0 < regexSize r := by
  cases r <;> simp [regexSize]

/-- Reverse Polish notation token list for a `RegularExpression Bool`. -/
@[expose] def regexToRPN : RegularExpression Bool → List ℕ
  | .zero => [0]
  | .epsilon => [1]
  | .char false => [2]
  | .char true => [3]
  | .comp r t => regexToRPN r ++ regexToRPN t ++ [4]
  | .plus r t => regexToRPN r ++ regexToRPN t ++ [5]
  | .star r => regexToRPN r ++ [6]

/-- The RPN token list of `r` has length `regexSize r`. -/
theorem length_regexToRPN (r : RegularExpression Bool) : (regexToRPN r).length = regexSize r := by
  induction r with
  | zero | epsilon => rfl
  | char a => cases a <;> rfl
  | comp r t ihr iht => simp [regexToRPN, regexSize, ihr, iht]; omega
  | plus r t ihr iht => simp [regexToRPN, regexSize, ihr, iht]; omega
  | star r ihr => simp [regexToRPN, regexSize, ihr]

private def regexRPNStep :
    Option (List (RegularExpression Bool)) → ℕ → Option (List (RegularExpression Bool))
  | none, _ => none
  | some stk, 0 => some (.zero :: stk)
  | some stk, 1 => some (.epsilon :: stk)
  | some stk, 2 => some (.char false :: stk)
  | some stk, 3 => some (.char true :: stk)
  | some (t :: r :: stk), 4 => some (.comp r t :: stk)
  | some (t :: r :: stk), 5 => some (.plus r t :: stk)
  | some (r :: stk), 6 => some (.star r :: stk)
  | some _, _ => none

private theorem foldl_regexRPNStep (r : RegularExpression Bool) :
    ∀ stk, (regexToRPN r).foldl regexRPNStep (some stk) = some (r :: stk) := by
  induction r with
  | zero | epsilon => intro stk; rfl
  | char a => intro stk; cases a <;> rfl
  | comp r t ihr iht =>
    intro stk; simp [regexToRPN, List.foldl_append, ihr, iht, regexRPNStep]
  | plus r t ihr iht =>
    intro stk; simp [regexToRPN, List.foldl_append, ihr, iht, regexRPNStep]
  | star r ihr =>
    intro stk; simp [regexToRPN, List.foldl_append, ihr, regexRPNStep]

/-- `regexToRPN` is injective. -/
theorem regexToRPN_injective : Function.Injective regexToRPN := by
  intro r₁ r₂ h
  have h1 := foldl_regexRPNStep r₁ []
  have h2 := foldl_regexRPNStep r₂ []
  rw [h] at h1
  have hcons := Option.some.inj (h1.symm.trans h2)
  exact List.cons.inj hcons |>.1

/-- Canonical bitstring encoding of a `RegularExpression Bool` via `regexToRPN`. -/
@[expose] def encRegularExpression : RegularExpression Bool ↪ List Bool :=
  ⟨fun r => encList encNat (regexToRPN r), (encList encNat).injective.comp regexToRPN_injective⟩

/-- Canonical bitstring encoding of a `(PureSRegex Bool ℕ, RegularExpression Bool)` instance. -/
@[expose] def encPureRegInstance : PureSRegex Bool ℕ × RegularExpression Bool ↪ List Bool :=
  encPair encPureSRegex encRegularExpression

/-- `encPureRegInstance` equals `encPair encPureSRegex encRegularExpression`. -/
theorem encPureRegInstance_eq_pair :
    encPureRegInstance = encPair encPureSRegex encRegularExpression := rfl

/-- Intersection-non-emptiness problem `{(s, α) | ∃ w, w ∈ s.lang ∧ w ∈ α.matches'}`. -/
@[expose] def pureRegInterNonempty : Set (PureSRegex Bool ℕ × RegularExpression Bool) :=
  { p | ∃ w, w ∈ p.1.lang ∧ w ∈ p.2.matches' }

/-- Intersection-emptiness problem `{(s, α) | ∀ w, ¬(w ∈ s.lang ∧ w ∈ α.matches')}`. -/
@[expose] def pureRegInterEmpty : Set (PureSRegex Bool ℕ × RegularExpression Bool) :=
  { p | ∀ w, ¬(w ∈ p.1.lang ∧ w ∈ p.2.matches') }

/-- `pureRegInterEmpty` is the complement of `pureRegInterNonempty`. -/
theorem pureRegInterEmpty_eq_compl : pureRegInterEmpty = pureRegInterNonemptyᶜ := by
  ext p
  simp [pureRegInterEmpty, pureRegInterNonempty]

/-- Extracting `regexToRPN` from `encRegularExpression` is polynomial-time (identity on bits). -/
theorem computableInPolyTime_regexToRPN :
    ComputableInPolyTime regexToRPN encRegularExpression (encList encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

end RegexEncoding

/-! ### Thompson ε-NFA Construction and Soundness/Completeness -/

section ThompsonNFA

/-- Concrete ε-NFA table `(numStates, (start, accept), epsEdges, falseEdges, trueEdges)`. -/
abbrev NFAData :=
  ℕ × (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- Unary-state bitstring encoding of an edge `(u, v)`. -/
abbrev encNFAEdge : (ℕ × ℕ) ↪ List Bool :=
  encPair encUnary encUnary

/-- Unary-state bitstring encoding of `NFAData`. -/
abbrev encNFAData : NFAData ↪ List Bool :=
  encPair encUnary
    (encPair encNFAEdge
      (encPair (encList encNFAEdge) (encPair (encList encNFAEdge) (encList encNFAEdge))))

/-- Stack state during Thompson's RPN construction. -/
abbrev ThompsonAcc :=
  ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- Bitstring encoding of `ThompsonAcc`. -/
abbrev encThompsonAcc : ThompsonAcc ↪ List Bool :=
  encPair encUnary
    (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encPair (encList encNFAEdge) (encList encNFAEdge))))

/-- Single RPN step of Thompson's ε-NFA construction. -/
@[expose] def thompsonStep : ThompsonAcc → ℕ → ThompsonAcc
  | (n, stk, eps, fe, te), tok =>
    if tok == 0 then
      (n + 2, (n, n + 1) :: stk, eps, fe, te)
    else if tok == 1 then
      (n + 2, (n, n + 1) :: stk, (n, n + 1) :: eps, fe, te)
    else if tok == 2 then
      (n + 2, (n, n + 1) :: stk, eps, (n, n + 1) :: fe, te)
    else if tok == 3 then
      (n + 2, (n, n + 1) :: stk, eps, fe, (n, n + 1) :: te)
    else if tok == 4 then
      let p₂ := stk.headD (0, 0)
      let p₁ := stk.tail.headD (0, 0)
      (n, (p₁.1, p₂.2) :: stk.tail.tail, (p₁.2, p₂.1) :: eps, fe, te)
    else if tok == 5 then
      let p₂ := stk.headD (0, 0)
      let p₁ := stk.tail.headD (0, 0)
      (n + 2, (n, n + 1) :: stk.tail.tail,
        (n, p₁.1) :: (n, p₂.1) :: (p₁.2, n + 1) :: (p₂.2, n + 1) :: eps, fe, te)
    else
      let p₁ := stk.headD (0, 0)
      (n + 2, (n, n + 1) :: stk.tail,
        (n, p₁.1) :: (n, n + 1) :: (p₁.2, p₁.1) :: (p₁.2, n + 1) :: eps, fe, te)

/-- Construct Thompson's ε-NFA from an RPN token list `ts`. -/
@[expose] def thompsonNFA (ts : List ℕ) : NFAData :=
  let r := ts.foldl thompsonStep (0, [], [], [], [])
  (r.1, r.2.1.headD (0, 0), r.2.2.1, r.2.2.2.1, r.2.2.2.2)

/-- Acceptance relation of an ε-NFA from state `q₁` to state `q₂` on word `w`. -/
inductive NFAAccepts (eps fe te : List (ℕ × ℕ)) : ℕ → ℕ → List Bool → Prop
  | refl (q : ℕ) : NFAAccepts eps fe te q q []
  | eps {q₁ q₂ q₃ : ℕ} {w : List Bool} :
      (q₁, q₂) ∈ eps → NFAAccepts eps fe te q₂ q₃ w → NFAAccepts eps fe te q₁ q₃ w
  | step_false {q₁ q₂ q₃ : ℕ} {w : List Bool} :
      (q₁, q₂) ∈ fe → NFAAccepts eps fe te q₂ q₃ w → NFAAccepts eps fe te q₁ q₃ (false :: w)
  | step_true {q₁ q₂ q₃ : ℕ} {w : List Bool} :
      (q₁, q₂) ∈ te → NFAAccepts eps fe te q₂ q₃ w → NFAAccepts eps fe te q₁ q₃ (true :: w)

/-- Concatenation of two ε-NFA runs. -/
theorem NFAAccepts.trans {eps fe te : List (ℕ × ℕ)} {q₁ q₂ q₃ : ℕ} {u v : List Bool}
    (h₁ : NFAAccepts eps fe te q₁ q₂ u) (h₂ : NFAAccepts eps fe te q₂ q₃ v) :
    NFAAccepts eps fe te q₁ q₃ (u ++ v) := by
  induction h₁ with
  | refl => simpa using h₂
  | eps he _ ih => exact .eps he (ih h₂)
  | step_false he _ ih => exact .step_false he (ih h₂)
  | step_true he _ ih => exact .step_true he (ih h₂)

/-- Monotonicity of `NFAAccepts` under adding edges. -/
theorem NFAAccepts.mono {eps₁ fe₁ te₁ eps₂ fe₂ te₂ : List (ℕ × ℕ)}
    (heps : ∀ e ∈ eps₁, e ∈ eps₂) (hfe : ∀ e ∈ fe₁, e ∈ fe₂) (hte : ∀ e ∈ te₁, e ∈ te₂)
    {q₁ q₂ : ℕ} {w : List Bool} (h : NFAAccepts eps₁ fe₁ te₁ q₁ q₂ w) :
    NFAAccepts eps₂ fe₂ te₂ q₁ q₂ w := by
  induction h with
  | refl q => exact .refl q
  | eps he _ ih => exact .eps (heps _ he) ih
  | step_false he _ ih => exact .step_false (hfe _ he) ih
  | step_true he _ ih => exact .step_true (hte _ he) ih

/-- Splitting an ε-NFA run along a word concatenation `u ++ v`. -/
theorem NFAAccepts.split_append {eps fe te : List (ℕ × ℕ)} {q₁ q₃ : ℕ} {u v : List Bool}
    (h : NFAAccepts eps fe te q₁ q₃ (u ++ v)) :
    ∃ q₂, NFAAccepts eps fe te q₁ q₂ u ∧ NFAAccepts eps fe te q₂ q₃ v := by
  generalize hw : u ++ v = w at h
  induction h generalizing u with
  | refl q =>
    have hu : u = [] := (List.append_eq_nil_iff.mp hw).1
    have hv : v = [] := (List.append_eq_nil_iff.mp hw).2
    subst hu; subst hv; exact ⟨q, .refl q, .refl q⟩
  | eps he _ ih =>
    obtain ⟨q₂, h₁, h₂⟩ := ih hw
    exact ⟨q₂, .eps he h₁, h₂⟩
  | step_false he hrest ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at hw
      exact ⟨_, .refl _, hw ▸ .step_false he hrest⟩
    | cons a u' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, hw'⟩
      obtain ⟨q₂, h₁, h₂⟩ := ih hw'
      exact ⟨q₂, .step_false he h₁, h₂⟩
  | step_true he hrest ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at hw
      exact ⟨_, .refl _, hw ▸ .step_true he hrest⟩
    | cons a u' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, hw'⟩
      obtain ⟨q₂, h₁, h₂⟩ := ih hw'
      exact ⟨q₂, .step_true he h₁, h₂⟩

private theorem nfaAccepts_of_no_outgoing {eps fe te : List (ℕ × ℕ)} {f q : ℕ} {w : List Bool}
    (hno : ∀ v, (f, v) ∉ eps ∧ (f, v) ∉ fe ∧ (f, v) ∉ te)
    (h : NFAAccepts eps fe te f q w) : q = f ∧ w = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | eps he _ => exact ((hno _).1 he).elim
  | step_false he _ => exact ((hno _).2.1 he).elim
  | step_true he _ => exact ((hno _).2.2 he).elim

private theorem nfaAccepts_stay_in_interval {eps fe te : List (ℕ × ℕ)} {lo hi q₁ q₂ : ℕ}
    {w : List Bool}
    (hclosed : ∀ u v, lo ≤ u → u < hi → ((u, v) ∈ eps ∨ (u, v) ∈ fe ∨ (u, v) ∈ te) →
      lo ≤ v ∧ v < hi)
    (hlo : lo ≤ q₁) (hhi : q₁ < hi) (h : NFAAccepts eps fe te q₁ q₂ w) :
    lo ≤ q₂ ∧ q₂ < hi := by
  induction h with
  | refl => exact ⟨hlo, hhi⟩
  | eps he _ ih =>
    have ⟨h1, h2⟩ := hclosed _ _ hlo hhi (Or.inl he)
    exact ih h1 h2
  | step_false he _ ih =>
    have ⟨h1, h2⟩ := hclosed _ _ hlo hhi (Or.inr (Or.inl he))
    exact ih h1 h2
  | step_true he _ ih =>
    have ⟨h1, h2⟩ := hclosed _ _ hlo hhi (Or.inr (Or.inr he))
    exact ih h1 h2

private theorem nfaAccepts_restrict_interval {eps₁ fe₁ te₁ eps₂ fe₂ te₂ : List (ℕ × ℕ)}
    {lo hi q₁ q₂ : ℕ} {w : List Bool}
    (hstep : ∀ u v, lo ≤ u → u < hi →
      ((u, v) ∈ eps₁ → (u, v) ∈ eps₂ ∧ lo ≤ v ∧ v < hi) ∧
      ((u, v) ∈ fe₁ → (u, v) ∈ fe₂ ∧ lo ≤ v ∧ v < hi) ∧
      ((u, v) ∈ te₁ → (u, v) ∈ te₂ ∧ lo ≤ v ∧ v < hi))
    (hlo : lo ≤ q₁) (hhi : q₁ < hi) (h : NFAAccepts eps₁ fe₁ te₁ q₁ q₂ w) :
    NFAAccepts eps₂ fe₂ te₂ q₁ q₂ w := by
  induction h with
  | refl q => exact .refl q
  | eps he _ ih =>
    have ⟨he', h1, h2⟩ := (hstep _ _ hlo hhi).1 he
    exact .eps he' (ih h1 h2)
  | step_false he _ ih =>
    have ⟨he', h1, h2⟩ := (hstep _ _ hlo hhi).2.1 he
    exact .step_false he' (ih h1 h2)
  | step_true he _ ih =>
    have ⟨he', h1, h2⟩ := (hstep _ _ hlo hhi).2.2 he
    exact .step_true he' (ih h1 h2)

/-- Structural specification of Thompson's RPN fold on any regular expression `r`. -/
private theorem foldl_thompsonStep_spec (r : RegularExpression Bool) :
    ∀ (n : ℕ) (stk eps fe te : List (ℕ × ℕ)),
      ∃ (n' o f : ℕ) (epsA feA teA : List (ℕ × ℕ)),
        (regexToRPN r).foldl thompsonStep (n, stk, eps, fe, te) =
          (n', (o, f) :: stk, epsA ++ eps, feA ++ fe, teA ++ te) ∧
        n ≤ o ∧ o < n' ∧ n ≤ f ∧ f < n' ∧ o ≠ f ∧
        n' ≤ n + 2 * regexSize r ∧
        (∀ e ∈ epsA, n ≤ e.1 ∧ e.1 < n' ∧ n ≤ e.2 ∧ e.2 < n' ∧ e.1 ≠ f ∧ e.2 ≠ o) ∧
        (∀ e ∈ feA, n ≤ e.1 ∧ e.1 < n' ∧ n ≤ e.2 ∧ e.2 < n' ∧ e.1 ≠ f ∧ e.2 ≠ o) ∧
        (∀ e ∈ teA, n ≤ e.1 ∧ e.1 < n' ∧ n ≤ e.2 ∧ e.2 < n' ∧ e.1 ≠ f ∧ e.2 ≠ o) ∧
        (∀ w, NFAAccepts epsA feA teA o f w ↔ w ∈ r.matches') := by
  induction r with
  | zero =>
    intro n stk eps fe te
    refine ⟨n + 2, n, n + 1, [], [], [], by simp [regexToRPN, thompsonStep],
      by omega, by omega, by omega, by omega, by omega, by simp [regexSize],
      by simp, by simp, by simp, fun w => ?_⟩
    simp only [RegularExpression.matches']
    constructor
    · intro h; cases h with
      | eps he => cases he
      | step_false he => cases he
      | step_true he => cases he
    · intro h; exact False.elim h
  | epsilon =>
    intro n stk eps fe te
    refine ⟨n + 2, n, n + 1, [(n, n + 1)], [], [], by simp [regexToRPN, thompsonStep],
      by omega, by omega, by omega, by omega, by omega, by simp [regexSize],
      by intro e he; rw [List.mem_singleton] at he; rcases he with rfl; omega,
      by simp, by simp, fun w => ?_⟩
    simp only [RegularExpression.matches', Language.mem_one]
    constructor
    · intro h; cases h with
      | eps he hrest =>
        simp only [List.mem_singleton, Prod.mk.injEq] at he
        rcases he with ⟨_, rfl⟩
        exact (nfaAccepts_of_no_outgoing (fun v => by simp) hrest).2
      | step_false he => cases he
      | step_true he => cases he
    · rintro rfl; exact .eps List.mem_cons_self (.refl _)
  | char a =>
    intro n stk eps fe te
    cases a
    · refine ⟨n + 2, n, n + 1, [], [(n, n + 1)], [], by simp [regexToRPN, thompsonStep],
        by omega, by omega, by omega, by omega, by omega, by simp [regexSize],
        by simp, by intro e he; rw [List.mem_singleton] at he; rcases he with rfl; omega,
        by simp, fun w => ?_⟩
      simp only [RegularExpression.matches']
      change NFAAccepts _ _ _ _ _ w ↔ w = [false]
      constructor
      · intro h; cases h with
        | eps he => cases he
        | step_false he hrest =>
          simp only [List.mem_singleton, Prod.mk.injEq] at he
          rcases he with ⟨_, rfl⟩
          have hw := (nfaAccepts_of_no_outgoing (fun v => by simp) hrest).2
          rw [hw]
        | step_true he => cases he
      · rintro rfl; exact .step_false List.mem_cons_self (.refl _)
    · refine ⟨n + 2, n, n + 1, [], [], [(n, n + 1)], by simp [regexToRPN, thompsonStep],
        by omega, by omega, by omega, by omega, by omega, by simp [regexSize],
        by simp, by simp,
        by intro e he; rw [List.mem_singleton] at he; rcases he with rfl; omega, fun w => ?_⟩
      simp only [RegularExpression.matches']
      change NFAAccepts _ _ _ _ _ w ↔ w = [true]
      constructor
      · intro h; cases h with
        | eps he => cases he
        | step_false he => cases he
        | step_true he hrest =>
          simp only [List.mem_singleton, Prod.mk.injEq] at he
          rcases he with ⟨_, rfl⟩
          have hw := (nfaAccepts_of_no_outgoing (fun v => by simp) hrest).2
          rw [hw]
      · rintro rfl; exact .step_true List.mem_cons_self (.refl _)
  | comp r t ihr iht =>
    intro n stk eps fe te
    obtain ⟨n₁, o₁, f₁, eps₁, fe₁, te₁, hfold₁, ho₁_lo, ho₁_hi, hf₁_lo, hf₁_hi, hne₁, hn₁,
      heps₁, hfe₁, hte₁, hacc₁⟩ := ihr n stk eps fe te
    obtain ⟨n₂, o₂, f₂, eps₂, fe₂, te₂, hfold₂, ho₂_lo, ho₂_hi, hf₂_lo, hf₂_hi, hne₂, hn₂,
      heps₂, hfe₂, hte₂, hacc₂⟩ :=
      iht n₁ ((o₁, f₁) :: stk) (eps₁ ++ eps) (fe₁ ++ fe) (te₁ ++ te)
    let epsC := (f₁, o₂) :: (eps₂ ++ eps₁)
    let feC := fe₂ ++ fe₁
    let teC := te₂ ++ te₁
    refine ⟨n₂, o₁, f₂, epsC, feC, teC, ?_,
      ho₁_lo, by omega, by omega, hf₂_hi, by omega, by simp [regexSize]; omega,
      ?_, ?_, ?_, ?_⟩
    · simp only [regexToRPN, List.foldl_append, hfold₁, hfold₂, List.foldl_cons, List.foldl_nil,
        thompsonStep, show (4 == 0) = false by decide, show (4 == 1) = false by decide,
        show (4 == 2) = false by decide, show (4 == 3) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, epsC, feC, teC,
        List.cons_append, List.append_assoc]
    · intro e he
      rcases List.mem_cons.mp he with rfl | h12
      · refine ⟨hf₁_lo, by omega, by omega, ho₂_hi, by omega, by omega⟩
      · rcases List.mem_append.mp h12 with h2 | h1
        · have := heps₂ e h2; omega
        · have := heps₁ e h1; omega
    · intro e he
      rcases List.mem_append.mp he with h2 | h1
      · have := hfe₂ e h2; omega
      · have := hfe₁ e h1; omega
    · intro e he
      rcases List.mem_append.mp he with h2 | h1
      · have := hte₂ e h2; omega
      · have := hte₁ e h1; omega
    · intro w
      simp only [RegularExpression.matches', Language.mem_mul]
      constructor
      · intro h
        -- Every run from `o₁ ∈ [n, n₁)` to `f₂ ∈ [n₁, n₂)` must cross `(f₁, o₂)`.
        suffices ∀ q, n ≤ q → q < n₁ → ∀ w', NFAAccepts epsC feC teC q f₂ w' →
            ∃ u v, w' = u ++ v ∧ NFAAccepts eps₁ fe₁ te₁ q f₁ u ∧
              NFAAccepts eps₂ fe₂ te₂ o₂ f₂ v by
          obtain ⟨u, v, hw, hu, hv⟩ := this o₁ ho₁_lo ho₁_hi w h
          exact ⟨u, (hacc₁ u).mp hu, v, (hacc₂ v).mp hv, hw.symm⟩
        intro q hqlo hqhi w' hrun
        generalize hf2_eq : f₂ = target at hrun
        induction hrun with
        | refl => omega
        | eps he hrest ih =>
          rcases List.mem_cons.mp he with hbr | h12
          · simp only [Prod.mk.injEq] at hbr
            rcases hbr with ⟨rfl, rfl⟩
            refine ⟨[], _, rfl, .refl _, ?_⟩
            subst hf2_eq
            refine nfaAccepts_restrict_interval (lo := n₁) (hi := n₂) ?_ ho₂_lo ho₂_hi hrest
            intro u v hu1 hu2
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rcases List.mem_cons.mp h with h0 | h'
              · simp only [Prod.mk.injEq] at h0; omega
              · rcases List.mem_append.mp h' with h2 | h1
                · have := heps₂ _ h2; exact ⟨h2, by omega, by omega⟩
                · have := heps₁ _ h1; omega
            · rcases List.mem_append.mp h with h2 | h1
              · have := hfe₂ _ h2; exact ⟨h2, by omega, by omega⟩
              · have := hfe₁ _ h1; omega
            · rcases List.mem_append.mp h with h2 | h1
              · have := hte₂ _ h2; exact ⟨h2, by omega, by omega⟩
              · have := hte₁ _ h1; omega
          · rcases List.mem_append.mp h12 with h2 | h1
            · have := heps₂ _ h2; omega
            · have hb := heps₁ _ h1
              obtain ⟨u, v, hw, hu, hv⟩ := ih hb.2.2.1 hb.2.2.2.1 hf2_eq
              exact ⟨u, v, hw, .eps h1 hu, hv⟩
        | step_false he _ ih =>
          rcases List.mem_append.mp he with h2 | h1
          · have := hfe₂ _ h2; omega
          · have hb := hfe₁ _ h1
            obtain ⟨u, v, hw, hu, hv⟩ := ih hb.2.2.1 hb.2.2.2.1 hf2_eq
            exact ⟨false :: u, v, by simp [hw], .step_false h1 hu, hv⟩
        | step_true he _ ih =>
          rcases List.mem_append.mp he with h2 | h1
          · have := hte₂ _ h2; omega
          · have hb := hte₁ _ h1
            obtain ⟨u, v, hw, hu, hv⟩ := ih hb.2.2.1 hb.2.2.2.1 hf2_eq
            exact ⟨true :: u, v, by simp [hw], .step_true h1 hu, hv⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        have h1 := ((hacc₁ u).mpr hu).mono (eps₂ := epsC) (fe₂ := feC) (te₂ := teC)
          (fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ he))
          (fun e he => List.mem_append_right _ he)
          (fun e he => List.mem_append_right _ he)
        have h2 := ((hacc₂ v).mpr hv).mono (eps₂ := epsC) (fe₂ := feC) (te₂ := teC)
          (fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ he))
          (fun e he => List.mem_append_left _ he)
          (fun e he => List.mem_append_left _ he)
        exact h1.trans (.eps List.mem_cons_self h2)
  | plus r t ihr iht =>
    intro n stk eps fe te
    obtain ⟨n₁, o₁, f₁, eps₁, fe₁, te₁, hfold₁, ho₁_lo, ho₁_hi, hf₁_lo, hf₁_hi, hne₁, hn₁,
      heps₁, hfe₁, hte₁, hacc₁⟩ := ihr n stk eps fe te
    obtain ⟨n₂, o₂, f₂, eps₂, fe₂, te₂, hfold₂, ho₂_lo, ho₂_hi, hf₂_lo, hf₂_hi, hne₂, hn₂,
      heps₂, hfe₂, hte₂, hacc₂⟩ :=
      iht n₁ ((o₁, f₁) :: stk) (eps₁ ++ eps) (fe₁ ++ fe) (te₁ ++ te)
    let epsP := (n₂, o₁) :: (n₂, o₂) :: (f₁, n₂ + 1) :: (f₂, n₂ + 1) :: (eps₂ ++ eps₁)
    let feP := fe₂ ++ fe₁
    let teP := te₂ ++ te₁
    refine ⟨n₂ + 2, n₂, n₂ + 1, epsP, feP, teP, ?_,
      by omega, by omega, by omega, by omega, by omega, by simp [regexSize]; omega,
      ?_, ?_, ?_, ?_⟩
    · simp only [regexToRPN, List.foldl_append, hfold₁, hfold₂, List.foldl_cons, List.foldl_nil,
        thompsonStep, show (5 == 0) = false by decide, show (5 == 1) = false by decide,
        show (5 == 2) = false by decide, show (5 == 3) = false by decide,
        show (5 == 4) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, epsP, feP, teP, List.cons_append, List.append_assoc]
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · omega
          · rcases List.mem_cons.mp h3 with rfl | h4
            · omega
            · rcases List.mem_append.mp h4 with ha | hb
              · have := heps₂ e ha; omega
              · have := heps₁ e hb; omega
    · intro e he
      rcases List.mem_append.mp he with h2 | h1
      · have := hfe₂ e h2; omega
      · have := hfe₁ e h1; omega
    · intro e he
      rcases List.mem_append.mp he with h2 | h1
      · have := hte₂ e h2; omega
      · have := hte₁ e h1; omega
    · intro w
      simp only [RegularExpression.matches', Language.mem_add]
      constructor
      · intro h
        have h1_reach : ∀ q, n ≤ q → q < n₁ → ∀ w', NFAAccepts epsP feP teP q (n₂ + 1) w' →
            NFAAccepts eps₁ fe₁ te₁ q f₁ w' := by
          intro q hq1 hq2 w' hrun
          generalize ht_eq : n₂ + 1 = target at hrun
          induction hrun with
          | refl => omega
          | eps he hrest ih =>
            rcases List.mem_cons.mp he with h0 | h1
            · simp only [Prod.mk.injEq] at h0; omega
            · rcases List.mem_cons.mp h1 with h0 | h2
              · simp only [Prod.mk.injEq] at h0; omega
              · rcases List.mem_cons.mp h2 with h0 | h3
                · simp only [Prod.mk.injEq] at h0
                  rcases h0 with ⟨rfl, rfl⟩
                  subst ht_eq
                  have hno : ∀ v, (n₂ + 1, v) ∉ epsP ∧ (n₂ + 1, v) ∉ feP ∧
                      (n₂ + 1, v) ∉ teP := by
                    intro v
                    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
                    · simp only [epsP, List.mem_cons, List.mem_append, Prod.mk.injEq] at hm
                      rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ha | hb
                      · omega
                      · omega
                      · omega
                      · omega
                      · have := heps₂ _ ha; omega
                      · have := heps₁ _ hb; omega
                    · rcases List.mem_append.mp hm with ha | hb
                      · have := hfe₂ _ ha; omega
                      · have := hfe₁ _ hb; omega
                    · rcases List.mem_append.mp hm with ha | hb
                      · have := hte₂ _ ha; omega
                      · have := hte₁ _ hb; omega
                  have ⟨_, hw0⟩ := nfaAccepts_of_no_outgoing hno hrest
                  rw [hw0]; exact .refl _
                · rcases List.mem_cons.mp h3 with h0 | h4
                  · simp only [Prod.mk.injEq] at h0; omega
                  · rcases List.mem_append.mp h4 with ha | hb
                    · have := heps₂ _ ha; omega
                    · have hbd := heps₁ _ hb
                      exact .eps hb (ih hbd.2.2.1 hbd.2.2.2.1 ht_eq)
          | step_false he _ ih =>
            rcases List.mem_append.mp he with ha | hb
            · have := hfe₂ _ ha; omega
            · have hbd := hfe₁ _ hb
              exact .step_false hb (ih hbd.2.2.1 hbd.2.2.2.1 ht_eq)
          | step_true he _ ih =>
            rcases List.mem_append.mp he with ha | hb
            · have := hte₂ _ ha; omega
            · have hbd := hte₁ _ hb
              exact .step_true hb (ih hbd.2.2.1 hbd.2.2.2.1 ht_eq)
        have h2_reach : ∀ q, n₁ ≤ q → q < n₂ → ∀ w', NFAAccepts epsP feP teP q (n₂ + 1) w' →
            NFAAccepts eps₂ fe₂ te₂ q f₂ w' := by
          intro q hq1 hq2 w' hrun
          generalize ht_eq : n₂ + 1 = target at hrun
          induction hrun with
          | refl => omega
          | eps he hrest ih =>
            rcases List.mem_cons.mp he with h0 | h1
            · simp only [Prod.mk.injEq] at h0; omega
            · rcases List.mem_cons.mp h1 with h0 | h2
              · simp only [Prod.mk.injEq] at h0; omega
              · rcases List.mem_cons.mp h2 with h0 | h3
                · simp only [Prod.mk.injEq] at h0; omega
                · rcases List.mem_cons.mp h3 with h0 | h4
                  · simp only [Prod.mk.injEq] at h0
                    rcases h0 with ⟨rfl, rfl⟩
                    subst ht_eq
                    have hno : ∀ v, (n₂ + 1, v) ∉ epsP ∧ (n₂ + 1, v) ∉ feP ∧
                        (n₂ + 1, v) ∉ teP := by
                      intro v
                      refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
                      · simp only [epsP, List.mem_cons, List.mem_append, Prod.mk.injEq] at hm
                        rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ha | hb
                        · omega
                        · omega
                        · omega
                        · omega
                        · have := heps₂ _ ha; omega
                        · have := heps₁ _ hb; omega
                      · rcases List.mem_append.mp hm with ha | hb
                        · have := hfe₂ _ ha; omega
                        · have := hfe₁ _ hb; omega
                      · rcases List.mem_append.mp hm with ha | hb
                        · have := hte₂ _ ha; omega
                        · have := hte₁ _ hb; omega
                    have ⟨_, hw0⟩ := nfaAccepts_of_no_outgoing hno hrest
                    rw [hw0]; exact .refl _
                  · rcases List.mem_append.mp h4 with ha | hb
                    · have hbd := heps₂ _ ha
                      exact .eps ha (ih hbd.2.2.1 hbd.2.2.2.1 ht_eq)
                    · have := heps₁ _ hb; omega
          | step_false he _ ih =>
            rcases List.mem_append.mp he with ha | hb
            · have hbd := hfe₂ _ ha
              exact .step_false ha (ih hbd.2.2.1 hbd.2.2.2.1 ht_eq)
            · have := hfe₁ _ hb; omega
          | step_true he _ ih =>
            rcases List.mem_append.mp he with ha | hb
            · have hbd := hte₂ _ ha
              exact .step_true ha (ih hbd.2.2.1 hbd.2.2.2.1 ht_eq)
            · have := hte₁ _ hb; omega
        cases h with
        | eps he hrest =>
          simp only [epsP, List.mem_cons, List.mem_append, Prod.mk.injEq] at he
          rcases he with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ha | hb
          · rw [hq] at hrest; exact Or.inl ((hacc₁ w).mp (h1_reach o₁ ho₁_lo ho₁_hi w hrest))
          · rw [hq] at hrest; exact Or.inr ((hacc₂ w).mp (h2_reach o₂ ho₂_lo ho₂_hi w hrest))
          · omega
          · omega
          · have := heps₂ _ ha; omega
          · have := heps₁ _ hb; omega
        | step_false he =>
          rcases List.mem_append.mp he with ha | hb
          · have := hfe₂ _ ha; omega
          · have := hfe₁ _ hb; omega
        | step_true he =>
          rcases List.mem_append.mp he with ha | hb
          · have := hte₂ _ ha; omega
          · have := hte₁ _ hb; omega
      · rintro (h1 | h2)
        · have hr := ((hacc₁ w).mpr h1).mono (eps₂ := epsP) (fe₂ := feP) (te₂ := teP)
            (fun e he => by simp [epsP, he]) (fun e he => List.mem_append_right _ he)
            (fun e he => List.mem_append_right _ he)
          have hm1 : (n₂, o₁) ∈ epsP := List.mem_cons_self
          have hm2 : (f₁, n₂ + 1) ∈ epsP := by simp [epsP]
          exact .eps hm1 (by simpa using hr.trans (.eps hm2 (.refl (n₂ + 1))))
        · have ht := ((hacc₂ w).mpr h2).mono (eps₂ := epsP) (fe₂ := feP) (te₂ := teP)
            (fun e he => by simp [epsP, he]) (fun e he => List.mem_append_left _ he)
            (fun e he => List.mem_append_left _ he)
          have hm1 : (n₂, o₂) ∈ epsP := by simp [epsP]
          have hm2 : (f₂, n₂ + 1) ∈ epsP := by simp [epsP]
          exact .eps hm1 (by simpa using ht.trans (.eps hm2 (.refl (n₂ + 1))))
  | star r ihr =>
    intro n stk eps fe te
    obtain ⟨n₁, o₁, f₁, eps₁, fe₁, te₁, hfold₁, ho₁_lo, ho₁_hi, hf₁_lo, hf₁_hi, hne₁, hn₁,
      heps₁, hfe₁, hte₁, hacc₁⟩ := ihr n stk eps fe te
    let epsS := (n₁, o₁) :: (n₁, n₁ + 1) :: (f₁, o₁) :: (f₁, n₁ + 1) :: eps₁
    refine ⟨n₁ + 2, n₁, n₁ + 1, epsS, fe₁, te₁, ?_,
      by omega, by omega, by omega, by omega, by omega, by simp [regexSize]; omega,
      ?_, ?_, ?_, ?_⟩
    · simp only [regexToRPN, List.foldl_append, hfold₁, List.foldl_cons, List.foldl_nil,
        thompsonStep, show (6 == 0) = false by decide, show (6 == 1) = false by decide,
        show (6 == 2) = false by decide, show (6 == 3) = false by decide,
        show (6 == 4) = false by decide, show (6 == 5) = false by decide,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, epsS, List.cons_append]
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · omega
          · rcases List.mem_cons.mp h3 with rfl | h4
            · omega
            · have := heps₁ e h4; omega
    · intro e he; have := hfe₁ e he; omega
    · intro e he; have := hte₁ e he; omega
    · intro w
      rw [RegularExpression.matches'_star, Language.mem_kstar]
      have hno : ∀ v, (n₁ + 1, v) ∉ epsS ∧ (n₁ + 1, v) ∉ fe₁ ∧ (n₁ + 1, v) ∉ te₁ := by
        intro v
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · simp only [epsS, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ha
          · omega
          · omega
          · omega
          · omega
          · have := heps₁ _ ha; omega
        · have := hfe₁ _ hm; omega
        · have := hte₁ _ hm; omega
      constructor
      · intro h
        have hinner : ∀ q w', n ≤ q → q < n₁ → NFAAccepts epsS fe₁ te₁ q (n₁ + 1) w' →
            ∃ (u : List Bool) (L : List (List Bool)),
              w' = u ++ L.flatten ∧ NFAAccepts eps₁ fe₁ te₁ q f₁ u ∧
                ∀ y ∈ L, y ∈ r.matches' := by
          intro q w' hq1 hq2 hrun
          generalize ht_eq : n₁ + 1 = target at hrun
          induction hrun with
          | refl => omega
          | eps he hrest ih =>
            rcases List.mem_cons.mp he with h0 | h1
            · simp only [Prod.mk.injEq] at h0; omega
            · rcases List.mem_cons.mp h1 with h0 | h2
              · simp only [Prod.mk.injEq] at h0; omega
              · rcases List.mem_cons.mp h2 with h0 | h3
                · simp only [Prod.mk.injEq] at h0
                  rcases h0 with ⟨rfl, rfl⟩
                  obtain ⟨u, L, hw, hu, hL⟩ := ih ho₁_lo ho₁_hi ht_eq
                  exact ⟨[], u :: L, by simp [hw], .refl _, fun y hy => by
                    rcases List.mem_cons.mp hy with hy_eq | hy'
                    · rw [hy_eq]; exact (hacc₁ u).mp hu
                    · exact hL y hy'⟩
                · rcases List.mem_cons.mp h3 with h0 | h4
                  · simp only [Prod.mk.injEq] at h0
                    rcases h0 with ⟨rfl, rfl⟩
                    subst ht_eq
                    have ⟨_, hw0⟩ := nfaAccepts_of_no_outgoing hno hrest
                    exact ⟨[], [], by simp [hw0], .refl _, fun _ h => by cases h⟩
                  · have hbd := heps₁ _ h4
                    obtain ⟨u, L, hw, hu, hL⟩ := ih hbd.2.2.1 hbd.2.2.2.1 ht_eq
                    exact ⟨u, L, hw, .eps h4 hu, hL⟩
          | step_false he _ ih =>
            have hbd := hfe₁ _ he
            obtain ⟨u, L, hw, hu, hL⟩ := ih hbd.2.2.1 hbd.2.2.2.1 ht_eq
            exact ⟨false :: u, L, by simp [hw], .step_false he hu, hL⟩
          | step_true he _ ih =>
            have hbd := hte₁ _ he
            obtain ⟨u, L, hw, hu, hL⟩ := ih hbd.2.2.1 hbd.2.2.2.1 ht_eq
            exact ⟨true :: u, L, by simp [hw], .step_true he hu, hL⟩
        cases h with
        | eps he hrest =>
          simp only [epsS, List.mem_cons, Prod.mk.injEq] at he
          rcases he with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ha
          · rw [hq] at hrest
            obtain ⟨u, L, hw, hu, hL⟩ := hinner o₁ w ho₁_lo ho₁_hi hrest
            refine ⟨u :: L, by simp [hw], fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with hy_eq | hy'
            · rw [hy_eq]; exact (hacc₁ u).mp hu
            · exact hL y hy'
          · rw [hq] at hrest
            have ⟨_, hw0⟩ := nfaAccepts_of_no_outgoing hno hrest
            exact ⟨[], by simp [hw0], fun _ h => by cases h⟩
          · omega
          · omega
          · have := heps₁ _ ha; omega
        | step_false he => have := hfe₁ _ he; omega
        | step_true he => have := hte₁ _ he; omega
      · rintro ⟨L, rfl, hL⟩
        cases L with
        | nil => exact .eps (by simp [epsS]) (.refl _)
        | cons u L' =>
          have hu := ((hacc₁ u).mpr (hL u List.mem_cons_self)).mono
            (eps₂ := epsS) (fe₂ := fe₁) (te₂ := te₁)
            (fun e he => by simp [epsS, he]) (fun _ h => h) (fun _ h => h)
          cases L' with
          | nil =>
            exact .eps List.mem_cons_self
              (by simpa using hu.trans (.eps (by simp [epsS]) (.refl (n₁ + 1))))
          | cons y ys =>
            have htail : NFAAccepts epsS fe₁ te₁ o₁ (n₁ + 1) (y :: ys).flatten := by
              suffices ∀ (a : List Bool) (bs : List (List Bool)),
                  (∀ z ∈ a :: bs, z ∈ r.matches') →
                  NFAAccepts epsS fe₁ te₁ o₁ (n₁ + 1) (a :: bs).flatten from
                this y ys fun z hz => hL z (List.mem_cons_of_mem _ hz)
              intro a bs
              induction bs generalizing a with
              | nil =>
                intro hab
                have ha := ((hacc₁ a).mpr (hab a List.mem_cons_self)).mono
                  (eps₂ := epsS) (fe₂ := fe₁) (te₂ := te₁)
                  (fun e he => by simp [epsS, he]) (fun _ h => h) (fun _ h => h)
                simpa using ha.trans (.eps (by simp [epsS]) (.refl (n₁ + 1)))
              | cons b bs' ihb =>
                intro hab
                have ha := ((hacc₁ a).mpr (hab a List.mem_cons_self)).mono
                  (eps₂ := epsS) (fe₂ := fe₁) (te₂ := te₁)
                  (fun e he => by simp [epsS, he]) (fun _ h => h) (fun _ h => h)
                have hrest := ihb b fun z hz => hab z (List.mem_cons_of_mem _ hz)
                simpa [List.flatten_cons] using ha.trans (.eps (by simp [epsS]) hrest)
            simpa [List.flatten_cons] using
              NFAAccepts.eps List.mem_cons_self (hu.trans (.eps (by simp [epsS]) htail))

/-- Complete specification of `thompsonNFA (regexToRPN α)`: bounded states/edges and exact language
equivalence with `α.matches'`. -/
theorem thompsonNFA_spec (α : RegularExpression Bool) :
    let A := thompsonNFA (regexToRPN α)
    A.1 ≤ 2 * regexSize α ∧
    A.2.1.1 < A.1 ∧ A.2.1.2 < A.1 ∧
    (∀ e ∈ A.2.2.1, e.1 < A.1 ∧ e.2 < A.1) ∧
    (∀ e ∈ A.2.2.2.1, e.1 < A.1 ∧ e.2 < A.1) ∧
    (∀ e ∈ A.2.2.2.2, e.1 < A.1 ∧ e.2 < A.1) ∧
    (∀ w, NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 A.2.1.1 A.2.1.2 w ↔ w ∈ α.matches') := by
  obtain ⟨n', o, f, epsA, feA, teA, hfold, _, ho, _, hf, _, hn', heps, hfe, hte, hacc⟩ :=
    foldl_thompsonStep_spec α 0 [] [] [] []
  simp only [thompsonNFA, hfold, List.append_nil, List.headD_cons]
  exact ⟨by omega, ho, hf, fun e he => ⟨(heps e he).2.1, (heps e he).2.2.2.1⟩,
    fun e he => ⟨(hfe e he).2.1, (hfe e he).2.2.2.1⟩,
    fun e he => ⟨(hte e he).2.1, (hte e he).2.2.2.1⟩, hacc⟩

end ThompsonNFA

/-! ### Polynomial-Time ε-Closure and 1-Letter Reachability -/

section NFAReach

/-- One breadth-first ε-closure step on a state bitvector of length `n`. -/
@[expose] def epsStep (n : ℕ) (eps : List (ℕ × ℕ)) (vec : List Bool) : List Bool :=
  (List.range n).map fun y =>
    vec.getD y false || eps.any fun e => e.2 == y && vec.getD e.1 false

/-- Test whether state `v` is ε-reachable from state `u` in an `n`-state ε-NFA. -/
@[expose] def epsReach (n : ℕ) (eps : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  ((epsStep n eps)^[n] ((List.range n).map fun y => y == u)).getD v false

/-- Test whether state `v` is reachable from `u` on single letter `a` (modulo ε-moves). -/
@[expose] def charReach (n : ℕ) (eps fe te : List (ℕ × ℕ)) (a : Bool) (u v : ℕ) : Bool :=
  (if a then te else fe).any fun e => epsReach n eps u e.1 && epsReach n eps e.2 v

private theorem length_epsStep (n : ℕ) (eps : List (ℕ × ℕ)) (vec : List Bool) :
    (epsStep n eps vec).length = n := by
  simp [epsStep]

private theorem epsStep_getD {n : ℕ} {eps : List (ℕ × ℕ)} {vec : List Bool} {y : ℕ} (hy : y < n) :
    (epsStep n eps vec).getD y false =
      (vec.getD y false || eps.any fun e => e.2 == y && vec.getD e.1 false) := by
  simp [epsStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hy]

/-- Inductive `≤ k`-step ε-reachability relation from fixed source `u`. -/
private inductive EpsPathK (eps : List (ℕ × ℕ)) (u : ℕ) : ℕ → ℕ → Prop
  | refl {k} : EpsPathK eps u k u
  | step {k v w} : EpsPathK eps u k v → (v, w) ∈ eps → EpsPathK eps u (k + 1) w

private theorem epsPathK_mono {eps : List (ℕ × ℕ)} {k₁ k₂ u v : ℕ} (hle : k₁ ≤ k₂)
    (h : EpsPathK eps u k₁ v) : EpsPathK eps u k₂ v := by
  induction h generalizing k₂ with
  | refl => exact .refl
  | step _ he ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact .step (ih (by omega)) he

private theorem epsPathK_trans {eps : List (ℕ × ℕ)} {k₁ k₂ u v w : ℕ}
    (h₁ : EpsPathK eps u k₁ v) (h₂ : EpsPathK eps v k₂ w) :
    EpsPathK eps u (k₁ + k₂) w := by
  induction h₂ with
  | refl => exact epsPathK_mono (by omega) h₁
  | step _ he ih => exact .step ih he

private theorem epsIter_getD_iff {n : ℕ} {eps : List (ℕ × ℕ)} {u : ℕ}
    (heps : ∀ e ∈ eps, e.1 < n ∧ e.2 < n) (hu : u < n) :
    ∀ k v, v < n →
      (((epsStep n eps)^[k] ((List.range n).map fun y => y == u)).getD v false = true ↔
        EpsPathK eps u k v) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hv, Option.map_some, Option.getD_some, beq_iff_eq]
    constructor
    · rintro rfl; exact .refl
    · intro h; cases h; rfl
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply', epsStep_getD hv, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (hprev | ⟨e, he, hchk⟩)
      · exact epsPathK_mono (Nat.le_succ k) ((ih v hv).mp hprev)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        have h1 := (heps e he).1
        rw [← hchk.1]
        exact .step ((ih e.1 h1).mp hchk.2) he
    · intro h
      cases h with
      | refl => exact Or.inl ((ih u hu).mpr .refl)
      | @step _ w _ hpre he =>
        have hw := (heps (w, v) he).1
        refine Or.inr ⟨(w, v), he, ?_⟩
        simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
        exact (ih w hw).mpr hpre

private theorem epsPathK_shorten {n : ℕ} {eps : List (ℕ × ℕ)}
    (heps : ∀ e ∈ eps, e.1 < n ∧ e.2 < n) {k u v : ℕ} (hu : u < n)
    (h : EpsPathK eps u k v) : EpsPathK eps u n v := by
  have hex : ∃ xs : List ℕ, xs ≠ [] ∧ xs.head? = some u ∧ xs.getLast? = some v ∧
      (∀ x ∈ xs, x < n) ∧
      (∀ idx (hidx : idx + 1 < xs.length), (xs[idx]'(by omega), xs[idx + 1]'hidx) ∈ eps) := by
    induction h with
    | refl =>
      exact ⟨[u], List.cons_ne_nil _ _, rfl, rfl,
        fun x hx => by rw [List.mem_singleton.mp hx]; exact hu,
        fun idx hidx => by simp at hidx⟩
    | @step _ w z _ he ih =>
      obtain ⟨xs, hne, hhd, hlt, hbd, hedg⟩ := ih
      refine ⟨xs ++ [z], by simp, ?_, by simp, fun x hx => ?_, fun idx hidx => ?_⟩
      · cases xs with
        | nil => exact (hne rfl).elim
        | cons a as => simpa using hhd
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hbd x h1
        · rw [List.mem_singleton] at h2; subst h2; exact (heps _ he).2
      · by_cases hlt' : idx + 1 < xs.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']
          exact hedg idx hlt'
        · have heq : idx + 1 = xs.length := by simp at hidx; omega
          have hidx_lt : idx < xs.length := by omega
          rw [List.getElem_append_left hidx_lt,
            List.getElem_append_right (by omega : xs.length ≤ idx + 1)]
          have hsub : idx + 1 - xs.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          have hlast : xs[idx]'hidx_lt = w := by
            have h1 := List.getLast?_eq_getElem? (l := xs)
            rw [hlt, List.getElem?_eq_getElem (by omega : xs.length - 1 < xs.length)] at h1
            have hidx_eq : idx = xs.length - 1 := by omega
            subst hidx_eq; exact Option.some.inj h1.symm
          rw [hlast]; exact he
  obtain ⟨xs, hne, hhd, hlt, hbd, hedg⟩ := hex
  suffices ∀ (len : ℕ) (xs : List ℕ), xs.length = len →
      xs ≠ [] → xs.head? = some u → xs.getLast? = some v →
      (∀ x ∈ xs, x < n) →
      (∀ idx (hidx : idx + 1 < xs.length), (xs[idx]'(by omega), xs[idx + 1]'hidx) ∈ eps) →
      EpsPathK eps u n v from
    this xs.length xs rfl hne hhd hlt hbd hedg
  -- Strong induction on `len`: if `xs.length > n + 1`, by pigeonhole two positions agree.
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro xs hn hne hhd hlt hbd hedg
    by_cases hle : xs.length ≤ n + 1
    · -- Convert path of length `≤ n + 1` directly to `EpsPathK eps u n v`.
      have hbuild : ∀ m (hm : m < xs.length), EpsPathK eps u m (xs[m]'hm) := by
        intro m
        induction m with
        | zero =>
          intro h0
          have hu0 : xs[0]'h0 = u := by
            cases xs with
            | nil => exact (hne rfl).elim
            | cons a as => simpa using Option.some.inj hhd
          rw [hu0]; exact .refl
        | succ m ihm =>
          intro hm
          exact .step (ihm (by omega)) (hedg m hm)
      have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
      have hlast_eq : xs[xs.length - 1]'(by omega) = v := by
        have h1 := List.getLast?_eq_getElem? (l := xs)
        rw [hlt, List.getElem?_eq_getElem (by omega : xs.length - 1 < xs.length)] at h1
        exact Option.some.inj h1.symm
      rw [← hlast_eq]
      exact epsPathK_mono (by omega) (hbuild (xs.length - 1) (by omega))
    · -- `xs.length ≥ n + 2 > n`, so `Fin xs.length → Fin n` is not injective.
      let f : Fin xs.length → Fin n := fun i => ⟨xs[i.val], hbd _ (List.getElem_mem _)⟩
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have hcard := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_fin] at hcard; omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hfij, hne_ij⟩ := hnotinj
      have hval : xs[i.val] = xs[j.val] := congrArg Fin.val hfij
      wlog hij : i.val < j.val generalizing i j
      · exact this j i hfij.symm hne_ij.symm hval.symm
          (by have : i.val ≠ j.val := fun h => hne_ij (Fin.ext h); omega)
      -- Excise `i+1 .. j`: `xs' = xs.take (i + 1) ++ xs.drop (j + 1)`.
      let xs' := xs.take (i.val + 1) ++ xs.drop (j.val + 1)
      have hlen' : xs'.length < len := by
        simp only [xs', List.length_append, List.length_take, List.length_drop]
        omega
      refine ih xs'.length hlen' xs' rfl ?_ ?_ ?_ ?_ ?_
      · intro h0; have := congrArg List.length h0; simp [xs'] at this
      · cases xs with
        | nil => exact (hne rfl).elim
        | cons a as => simpa [xs'] using hhd
      · by_cases hjlast : j.val + 1 < xs.length
        · have hdrop_ne : xs.drop (j.val + 1) ≠ [] := by
            intro he; have := congrArg List.length he; simp at this; omega
          simp only [xs', List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop]
          simpa [show ¬ (xs.length ≤ j.val + 1) by omega] using hlt
        · have hjeq : j.val = xs.length - 1 := by omega
          have hdrop_nil : xs.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [xs', hdrop_nil, List.append_nil, List.getLast?_eq_getElem?,
            List.length_take, Nat.min_eq_left (by omega : i.val + 1 ≤ xs.length),
            Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega : i.val < i.val + 1),
            List.getElem?_eq_getElem i.isLt, hval]
          have h1 := List.getLast?_eq_getElem? (l := xs)
          rw [hlt, List.getElem?_eq_getElem (by omega : xs.length - 1 < xs.length)] at h1
          simpa [hjeq] using h1.symm
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hbd x (List.mem_of_mem_take h1)
        · exact hbd x (List.mem_of_mem_drop h2)
      · intro idx hidx
        have hlen_take : (xs.take (i.val + 1)).length = i.val + 1 := by simp
        by_cases h1 : idx + 1 < i.val + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hedg idx (by omega)
        · by_cases h2 : idx < i.val + 1
          · have hidx_eq : idx = i.val := by omega
            subst hidx_eq
            rw [List.getElem_append_left (by omega),
              List.getElem_append_right (by omega : (xs.take (i.val + 1)).length ≤ i.val + 1),
              List.getElem_take, List.getElem_drop]
            have h0 : i.val + 1 - (xs.take (i.val + 1)).length = 0 := by omega
            simp only [h0, Nat.add_zero, hval]
            exact hedg j.val (by simp [xs', hlen_take] at hidx; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hstep_eq : j.val + 1 + (idx + 1 - (xs.take (i.val + 1)).length) =
                (j.val + 1 + (idx - (xs.take (i.val + 1)).length)) + 1 := by omega
            simp only [hstep_eq]
            exact hedg (j.val + 1 + (idx - (xs.take (i.val + 1)).length))
              (by simp [xs', hlen_take] at hidx; omega)

/-- Exact characterization of `epsReach`: matches empty-word ε-NFA acceptance. -/
theorem epsReach_eq_true_iff {n : ℕ} {eps fe te : List (ℕ × ℕ)} {u v : ℕ}
    (heps : ∀ e ∈ eps, e.1 < n ∧ e.2 < n) (hu : u < n) (hv : v < n) :
    epsReach n eps u v = true ↔ NFAAccepts eps fe te u v [] := by
  unfold epsReach
  rw [epsIter_getD_iff heps hu n v hv]
  constructor
  · intro h
    clear heps hu hv
    induction h with
    | refl => exact .refl _
    | step _ he ih => exact ih.trans (.eps he (.refl _))
  · intro h
    suffices ∃ k, EpsPathK eps u k v by
      obtain ⟨k, hk⟩ := this
      exact epsPathK_shorten heps hu hk
    clear hu hv
    generalize hw : ([] : List Bool) = w at h
    induction h with
    | refl => exact ⟨0, .refl⟩
    | eps he _ ih =>
      obtain ⟨k, hk⟩ := ih hw
      exact ⟨1 + k, epsPathK_trans (.step .refl he) hk⟩
    | step_false => cases hw
    | step_true => cases hw

/-- Exact characterization of `charReach`: matches single-letter ε-NFA acceptance. -/
theorem charReach_eq_true_iff {n : ℕ} {eps fe te : List (ℕ × ℕ)} {a : Bool} {u v : ℕ}
    (heps : ∀ e ∈ eps, e.1 < n ∧ e.2 < n)
    (hfe : ∀ e ∈ fe, e.1 < n ∧ e.2 < n)
    (hte : ∀ e ∈ te, e.1 < n ∧ e.2 < n)
    (hu : u < n) (hv : v < n) :
    charReach n eps fe te a u v = true ↔ NFAAccepts eps fe te u v [a] := by
  unfold charReach
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte] at he
      have ⟨he1, he2⟩ := hfe e he
      have hr1 := (epsReach_eq_true_iff (fe := fe) (te := te) heps hu he1).mp h1
      have hr2 := (epsReach_eq_true_iff (fe := fe) (te := te) heps he2 hv).mp h2
      simpa using hr1.trans (.step_false he hr2)
    · simp only [↓reduceIte] at he
      have ⟨he1, he2⟩ := hte e he
      have hr1 := (epsReach_eq_true_iff (fe := fe) (te := te) heps hu he1).mp h1
      have hr2 := (epsReach_eq_true_iff (fe := fe) (te := te) heps he2 hv).mp h2
      simpa using hr1.trans (.step_true he hr2)
  · intro h
    revert hu hv
    generalize hw : [a] = w at h
    induction h with
    | refl => cases hw
    | eps he _ ih =>
      intro hu hv
      have hu' := (heps _ he).2
      obtain ⟨e, he', h1, h2⟩ := ih hw hu' hv
      refine ⟨e, he', ?_, h2⟩
      have he1 : e.1 < n := by
        cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at he'
        · exact (hfe e he').1
        · exact (hte e he').1
      exact (epsReach_eq_true_iff (fe := fe) (te := te) heps hu he1).mpr
        (.eps he ((epsReach_eq_true_iff (fe := fe) (te := te) heps hu' he1).mp h1))
    | step_false he hrest =>
      intro hu hv
      rcases List.cons.inj hw with ⟨rfl, rfl⟩
      have ⟨he1, he2⟩ := hfe _ he
      exact ⟨_, he,
        (epsReach_eq_true_iff (fe := fe) (te := te) heps hu he1).mpr (.refl _),
        (epsReach_eq_true_iff (fe := fe) (te := te) heps he2 hv).mpr hrest⟩
    | step_true he hrest =>
      intro hu hv
      rcases List.cons.inj hw with ⟨rfl, rfl⟩
      have ⟨he1, he2⟩ := hte _ he
      exact ⟨_, he,
        (epsReach_eq_true_iff (fe := fe) (te := te) heps hu he1).mpr (.refl _),
        (epsReach_eq_true_iff (fe := fe) (te := te) heps he2 hv).mpr hrest⟩

end NFAReach

/-! ### Polynomial-Time Computability of Thompson's NFA and Reachability -/

section NFAPolyTime

private theorem computableInPolyTime_thompsonStep :
    ComputableInPolyTime (fun p : ThompsonAcc × ℕ => thompsonStep p.1 p.2)
      (encPair encThompsonAcc encNat) encThompsonAcc := by
  have hacc := ComputableInPolyTime.fst encThompsonAcc encNat
  have htok := ComputableInPolyTime.snd encThompsonAcc encNat
  have hn := (ComputableInPolyTime.fst encUnary _).comp' hacc
  have hr1 := (ComputableInPolyTime.snd encUnary _).comp' hacc
  have hstk := (ComputableInPolyTime.fst (encList encNFAEdge) _).comp' hr1
  have hr2 := (ComputableInPolyTime.snd (encList encNFAEdge) _).comp' hr1
  have heps := (ComputableInPolyTime.fst (encList encNFAEdge) _).comp' hr2
  have hr3 := (ComputableInPolyTime.snd (encList encNFAEdge) _).comp' hr2
  have hfe := (ComputableInPolyTime.fst (encList encNFAEdge) (encList encNFAEdge)).comp' hr3
  have hte := (ComputableInPolyTime.snd (encList encNFAEdge) (encList encNFAEdge)).comp' hr3
  have hn1 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hn2 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have hpair := hn.prod hn1
  have htl := (ComputableInPolyTime.listTail encNFAEdge).comp' hstk
  have htl2 := (ComputableInPolyTime.listTail encNFAEdge).comp' htl
  have hp2 := (ComputableInPolyTime.headD (encA := encNFAEdge)
    (encL := encList encNFAEdge) (0, 0)).comp' hstk
  have hp1 := (ComputableInPolyTime.headD (encA := encNFAEdge)
    (encL := encList encNFAEdge) (0, 0)).comp' htl
  have hp11 := (ComputableInPolyTime.fst encUnary encUnary).comp' hp1
  have hp12 := (ComputableInPolyTime.snd encUnary encUnary).comp' hp1
  have hp21 := (ComputableInPolyTime.fst encUnary encUnary).comp' hp2
  have hp22 := (ComputableInPolyTime.snd encUnary encUnary).comp' hp2
  have hb0 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ => (p.1.1 + 2, (p.1.1, p.1.1 + 1) :: p.1.2.1,
        p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn2.prod ((ComputableInPolyTime.cons' hpair hstk).prod (heps.prod (hfe.prod hte)))
  have hb1 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ => (p.1.1 + 2, (p.1.1, p.1.1 + 1) :: p.1.2.1,
        (p.1.1, p.1.1 + 1) :: p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn2.prod ((ComputableInPolyTime.cons' hpair hstk).prod
      ((ComputableInPolyTime.cons' hpair heps).prod (hfe.prod hte)))
  have hb2 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ => (p.1.1 + 2, (p.1.1, p.1.1 + 1) :: p.1.2.1,
        p.1.2.2.1, (p.1.1, p.1.1 + 1) :: p.1.2.2.2.1, p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn2.prod ((ComputableInPolyTime.cons' hpair hstk).prod
      (heps.prod ((ComputableInPolyTime.cons' hpair hfe).prod hte)))
  have hb3 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ => (p.1.1 + 2, (p.1.1, p.1.1 + 1) :: p.1.2.1,
        p.1.2.2.1, p.1.2.2.2.1, (p.1.1, p.1.1 + 1) :: p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn2.prod ((ComputableInPolyTime.cons' hpair hstk).prod
      (heps.prod (hfe.prod (ComputableInPolyTime.cons' hpair hte))))
  have hb4 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ =>
        (p.1.1, ((p.1.2.1.tail.headD (0, 0)).1, (p.1.2.1.headD (0, 0)).2) :: p.1.2.1.tail.tail,
          ((p.1.2.1.tail.headD (0, 0)).2, (p.1.2.1.headD (0, 0)).1) :: p.1.2.2.1,
          p.1.2.2.2.1, p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn.prod ((ComputableInPolyTime.cons' (hp11.prod hp22) htl2).prod
      ((ComputableInPolyTime.cons' (hp12.prod hp21) heps).prod (hfe.prod hte)))
  have hb5 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ =>
        (p.1.1 + 2, (p.1.1, p.1.1 + 1) :: p.1.2.1.tail.tail,
          (p.1.1, (p.1.2.1.tail.headD (0, 0)).1) :: (p.1.1, (p.1.2.1.headD (0, 0)).1) ::
            ((p.1.2.1.tail.headD (0, 0)).2, p.1.1 + 1) ::
            ((p.1.2.1.headD (0, 0)).2, p.1.1 + 1) :: p.1.2.2.1,
          p.1.2.2.2.1, p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn2.prod ((ComputableInPolyTime.cons' hpair htl2).prod
      ((ComputableInPolyTime.cons' (hn.prod hp11)
        (ComputableInPolyTime.cons' (hn.prod hp21)
          (ComputableInPolyTime.cons' (hp12.prod hn1)
            (ComputableInPolyTime.cons' (hp22.prod hn1) heps)))).prod (hfe.prod hte)))
  have hb6 : ComputableInPolyTime
      (fun p : ThompsonAcc × ℕ =>
        (p.1.1 + 2, (p.1.1, p.1.1 + 1) :: p.1.2.1.tail,
          (p.1.1, (p.1.2.1.headD (0, 0)).1) :: (p.1.1, p.1.1 + 1) ::
            ((p.1.2.1.headD (0, 0)).2, (p.1.2.1.headD (0, 0)).1) ::
            ((p.1.2.1.headD (0, 0)).2, p.1.1 + 1) :: p.1.2.2.1,
          p.1.2.2.2.1, p.1.2.2.2.2))
      (encPair encThompsonAcc encNat) encThompsonAcc :=
    hn2.prod ((ComputableInPolyTime.cons' hpair htl).prod
      ((ComputableInPolyTime.cons' (hn.prod hp21)
        (ComputableInPolyTime.cons' hpair
          (ComputableInPolyTime.cons' (hp22.prod hp21)
            (ComputableInPolyTime.cons' (hp22.prod hn1) heps)))).prod (hfe.prod hte)))
  have hall :=
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 0)) hb0 <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 1)) hb1 <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 2)) hb2 <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 3)) hb3 <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 4)) hb4 <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 5)) hb5 hb6
  convert hall using 1; funext ⟨⟨n, stk, eps, fe, te⟩, tok⟩; rfl

/-- `thompsonNFA` is computable in polynomial time. -/
theorem computableInPolyTime_thompsonNFA :
    ComputableInPolyTime thompsonNFA (encList encNat) encNFAData := by
  let inv : List ℕ → List ℕ → ThompsonAcc → Prop := fun _ consumed acc =>
    acc.1 ≤ 2 * consumed.length ∧
    acc.2.1.length ≤ consumed.length ∧
    acc.2.2.1.length ≤ 4 * consumed.length ∧
    acc.2.2.2.1.length ≤ consumed.length ∧
    acc.2.2.2.2.length ≤ consumed.length ∧
    (∀ e ∈ acc.2.1, e.1 ≤ acc.1 ∧ e.2 ≤ acc.1) ∧
    (∀ e ∈ acc.2.2.1, e.1 ≤ acc.1 ∧ e.2 ≤ acc.1) ∧
    (∀ e ∈ acc.2.2.2.1, e.1 ≤ acc.1 ∧ e.2 ≤ acc.1) ∧
    (∀ e ∈ acc.2.2.2.2, e.1 ≤ acc.1 ∧ e.2 ≤ acc.1)
  have hsz : PolyBounded (fun ts : List ℕ => (encList encNat ts).length)
      (fun ts => 200 * (encList encNat ts).length ^ 2 + 200 * (encList encNat ts).length + 50) :=
    (((PolyBounded.const 200).mul (PolyBounded.self.pow 2)).add
      ((PolyBounded.const 200).mul PolyBounded.self)).add (.const 50)
  have hfold := (ComputableInPolyTime.foldl_spec
    (encIn := encList encNat) (encA := encNat) (encB := encThompsonAcc) (encL := encList encNat)
    (step := thompsonStep)
    ComputableInPolyTime.id' (ComputableInPolyTime.const (0, [], [], [], []))
    computableInPolyTime_thompsonStep
    inv (fun _ => ⟨by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩)
    (fun ts consumed acc tok _ hinv => by
      rcases acc with ⟨n, stk, eps, fe, te⟩
      dsimp only [inv] at hinv
      rcases hinv with ⟨hn, hstk, heps, hfe, hte, hsb, heb, hfb, htb⟩
      have hp2 : (stk.headD (0, 0)).1 ≤ n ∧ (stk.headD (0, 0)).2 ≤ n := by
        cases stk with
        | nil => simp
        | cons a _ => exact hsb a List.mem_cons_self
      have hp1 : (stk.tail.headD (0, 0)).1 ≤ n ∧ (stk.tail.headD (0, 0)).2 ≤ n := by
        cases stk with
        | nil => simp
        | cons _ l =>
          cases l with
          | nil => simp
          | cons b _ => exact hsb b (List.mem_cons_of_mem _ List.mem_cons_self)
      have htl_len : stk.tail.length ≤ stk.length := by simp
      have htl2_len : stk.tail.tail.length ≤ stk.length := by simp; omega
      have htl_b : ∀ e ∈ stk.tail, e.1 ≤ n ∧ e.2 ≤ n := fun e he =>
        hsb e (List.mem_of_mem_tail he)
      have htl2_b : ∀ e ∈ stk.tail.tail, e.1 ≤ n ∧ e.2 ≤ n := fun e he =>
        htl_b e (List.mem_of_mem_tail he)
      have hlift : ∀ {xs : List (ℕ × ℕ)} {m : ℕ}, n ≤ m →
          (∀ e ∈ xs, e.1 ≤ n ∧ e.2 ≤ n) → ∀ e ∈ xs, e.1 ≤ m ∧ e.2 ≤ m :=
        fun hm hxs e he => ⟨(hxs e he).1.trans hm, (hxs e he).2.trans hm⟩
      have hcons : ∀ {a : ℕ × ℕ} {xs : List (ℕ × ℕ)} {m : ℕ}, a.1 ≤ m → a.2 ≤ m →
          (∀ e ∈ xs, e.1 ≤ m ∧ e.2 ≤ m) → ∀ e ∈ a :: xs, e.1 ≤ m ∧ e.2 ≤ m := by
        intro a xs m h1 h2 hxs e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨h1, h2⟩
        · exact hxs e he'
      simp only [inv, thompsonStep, List.length_append, List.length_singleton]
      split_ifs <;> dsimp only
      · refine ⟨by omega, by simp; omega, by omega, by omega, by omega,
          hcons (by omega) (by omega) (hlift (by omega) hsb),
          hlift (by omega) heb, hlift (by omega) hfb, hlift (by omega) htb⟩
      · refine ⟨by omega, by simp; omega, by simp; omega, by omega, by omega,
          hcons (by omega) (by omega) (hlift (by omega) hsb),
          hcons (by omega) (by omega) (hlift (by omega) heb),
          hlift (by omega) hfb, hlift (by omega) htb⟩
      · refine ⟨by omega, by simp; omega, by omega, by simp; omega, by omega,
          hcons (by omega) (by omega) (hlift (by omega) hsb),
          hlift (by omega) heb,
          hcons (by omega) (by omega) (hlift (by omega) hfb),
          hlift (by omega) htb⟩
      · refine ⟨by omega, by simp; omega, by omega, by omega, by simp; omega,
          hcons (by omega) (by omega) (hlift (by omega) hsb),
          hlift (by omega) heb, hlift (by omega) hfb,
          hcons (by omega) (by omega) (hlift (by omega) htb)⟩
      · refine ⟨by omega, by simp only [List.length_cons]; omega, by simp; omega,
          by omega, by omega,
          hcons hp1.1 hp2.2 htl2_b,
          hcons hp1.2 hp2.1 heb, hfb, htb⟩
      · refine ⟨by omega, by simp only [List.length_cons]; omega, by simp; omega,
          by omega, by omega,
          hcons (by omega) (by omega) (hlift (by omega) htl2_b),
          hcons (by omega) (by omega) (hcons (by omega) (by omega)
            (hcons (by omega) (by omega) (hcons (by omega) (by omega) (hlift (by omega) heb)))),
          hlift (by omega) hfb, hlift (by omega) htb⟩
      · refine ⟨by omega, by simp only [List.length_cons]; omega, by simp; omega,
          by omega, by omega,
          hcons (by omega) (by omega) (hlift (by omega) htl_b),
          hcons (by omega) (by omega) (hcons (by omega) (by omega)
            (hcons (by omega) (by omega) (hcons (by omega) (by omega) (hlift (by omega) heb)))),
          hlift (by omega) hfb, hlift (by omega) htb⟩)
    hsz fun ts consumed acc hpref hinv => by
      rcases acc with ⟨n, stk, eps, fe, te⟩
      dsimp only [inv] at hinv
      rcases hinv with ⟨hn, hstk, heps, hfe, hte, hsb, heb, hfb, htb⟩
      set L := (encList encNat ts).length
      have hts_le : ts.length ≤ L :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) ts
      have hc_le : consumed.length ≤ L := hpref.length_le.trans hts_le
      have hbound_list : ∀ (xs : List (ℕ × ℕ)) (c : ℕ), xs.length ≤ c * L →
          (∀ e ∈ xs, e.1 ≤ n ∧ e.2 ≤ n) →
          (encList encNFAEdge xs).length ≤ c * L * (2 * (6 * L + 1) + 1) := by
        intro xs c hxl hxb
        have h1 := length_encList_le encNFAEdge xs (b := 6 * L + 1) fun e he => by
          have ⟨h1, h2⟩ := hxb e he
          simp only [encNFAEdge, length_encPair, encUnary_apply, List.length_replicate]
          omega
        exact h1.trans (Nat.mul_le_mul_right _ hxl)
      have hb_stk := hbound_list stk 1 (by omega) hsb
      have hb_eps := hbound_list eps 4 (by omega) heb
      have hb_fe := hbound_list fe 1 (by omega) hfb
      have hb_te := hbound_list te 1 (by omega) htb
      simp only [encThompsonAcc, length_encPair, encUnary_apply, List.length_replicate]
      nlinarith).1
  have hn := (ComputableInPolyTime.fst encUnary _).comp' hfold
  have hr1 := (ComputableInPolyTime.snd encUnary _).comp' hfold
  have hstk := (ComputableInPolyTime.fst (encList encNFAEdge) _).comp' hr1
  have hr2 := (ComputableInPolyTime.snd (encList encNFAEdge) _).comp' hr1
  have hhd := (ComputableInPolyTime.headD (encA := encNFAEdge)
    (encL := encList encNFAEdge) (0, 0)).comp' hstk
  exact hn.prod (hhd.prod hr2)

/-- Encoding for the ε-closure parameter pair `(numStates, epsEdges)`. -/
abbrev encEpsPar : (ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encList encNFAEdge)

private abbrev encEpsStepIn : ((ℕ × List (ℕ × ℕ)) × List Bool) ↪ List Bool :=
  encPair encEpsPar encBits

private theorem computableInPolyTime_epsStep :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List Bool => epsStep p.1.1 p.1.2 p.2)
      encEpsStepIn encBits := by
  have hpar := ComputableInPolyTime.fst encEpsPar encBits
  have hvec := ComputableInPolyTime.snd encEpsPar encBits
  have hn := (ComputableInPolyTime.fst encUnary (encList encNFAEdge)).comp' hpar
  have heps := (ComputableInPolyTime.snd encUnary (encList encNFAEdge)).comp' hpar
  have hrng := ComputableInPolyTime.range.comp' hn
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List Bool =>
        (List.range p.1.1).map fun y =>
          p.2.getD y false || p.1.2.any fun e => e.2 == y && p.2.getD e.1 false)
      encEpsStepIn (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hp := ComputableInPolyTime.fst encEpsStepIn encUnary
    have hy := ComputableInPolyTime.snd encEpsStepIn encUnary
    have hbit := ComputableInPolyTime.bitsGetDWithInput (hvec.comp' hp) hy false
    have hany : ComputableInPolyTime
        (fun q : (((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ) =>
          q.1.1.2.any fun e => e.2 == q.2 && q.1.2.getD e.1 false)
        (encPair encEpsStepIn encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (heps.comp' hp) ?_
      have hq := ComputableInPolyTime.fst (encPair encEpsStepIn encUnary) encNFAEdge
      have he := ComputableInPolyTime.snd (encPair encEpsStepIn encUnary) encNFAEdge
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq ((ComputableInPolyTime.snd encUnary encUnary).comp' he)
          (hy.comp' hq))
        (ComputableInPolyTime.bitsGetDWithInput (hvec.comp' (hp.comp' hq))
          ((ComputableInPolyTime.fst encUnary encUnary).comp' he) false)
    exact ComputableInPolyTime.bool_or' hbit hany
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp' hmap

/-- `epsReach` is computable in polynomial time. -/
theorem computableInPolyTime_epsReach :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => epsReach p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encEpsPar (encPair encUnary encUnary)) encBool := by
  have hpar := ComputableInPolyTime.fst encEpsPar (encPair encUnary encUnary)
  have huv := ComputableInPolyTime.snd encEpsPar (encPair encUnary encUnary)
  have hn := (ComputableInPolyTime.fst encUnary (encList encNFAEdge)).comp' hpar
  have hu := (ComputableInPolyTime.fst encUnary encUnary).comp' huv
  have hv := (ComputableInPolyTime.snd encUnary encUnary).comp' huv
  have hinitL : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (List.range p.1.1).map fun y => y == p.2.1)
      (encPair encEpsPar (encPair encUnary encUnary)) (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    exact ComputableInPolyTime.beq
      (ComputableInPolyTime.snd (encPair encEpsPar (encPair encUnary encUnary)) encUnary)
      (hu.comp' (ComputableInPolyTime.fst (encPair encEpsPar (encPair encUnary encUnary)) encUnary))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (List.range p.1.1).map fun y => y == p.2.1)
      (encPair encEpsPar (encPair encUnary encUnary)) encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp' hinitL
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encPair encEpsPar (encPair encUnary encUnary)) (encPar := encEpsPar)
    (encState := encBits)
    (step := fun (par : ℕ × List (ℕ × ℕ)) (vec : List Bool) => epsStep par.1 par.2 vec)
    hpar hn hinit computableInPolyTime_epsStep
    (fun p _ vec => vec.length = p.1.1)
    (fun p => by simp)
    (fun _ _ _ _ _ => length_epsStep _ _ _)
    (size := fun p => (encPair encEpsPar (encPair encUnary encUnary) p).length) PolyBounded.self
    fun p _ vec _ hlen => by
      have h1 := length_le_encPair_left encUnary (encList encNFAEdge) p.1
      have h2 := length_le_encPair_left encEpsPar (encPair encUnary encUnary) p
      dsimp only [encEpsPar] at h2 ⊢
      simp only [encBits_apply, hlen]
      simp only [encUnary_apply, List.length_replicate] at h1
      omega).1
  exact ComputableInPolyTime.bitsGetDWithInput hiter hv false

private theorem computableInPolyTime_charReach_of
    (er : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → Bool)
    (her : ComputableInPolyTime er (encPair encEpsPar (encPair encUnary encUnary)) encBool) :
    ComputableInPolyTime
      (fun p : NFAData × Bool × (ℕ × ℕ) =>
        (if p.2.1 then p.1.2.2.2.2 else p.1.2.2.2.1).any fun e =>
          er ((p.1.1, p.1.2.2.1), (p.2.2.1, e.1)) && er ((p.1.1, p.1.2.2.1), (e.2, p.2.2.2)))
      (encPair encNFAData (encPair encBool (encPair encUnary encUnary))) encBool := by
  have hA := ComputableInPolyTime.fst encNFAData (encPair encBool (encPair encUnary encUnary))
  have hrest := ComputableInPolyTime.snd encNFAData (encPair encBool (encPair encUnary encUnary))
  have ha := (ComputableInPolyTime.fst encBool (encPair encUnary encUnary)).comp' hrest
  have huv := (ComputableInPolyTime.snd encBool (encPair encUnary encUnary)).comp' hrest
  have hu := (ComputableInPolyTime.fst encUnary encUnary).comp' huv
  have hv := (ComputableInPolyTime.snd encUnary encUnary).comp' huv
  have hn := (ComputableInPolyTime.fst encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have hA1 := (ComputableInPolyTime.snd encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have hA2 := (ComputableInPolyTime.snd encNFAEdge
    (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge)))).comp' hA1
  have heps := (ComputableInPolyTime.fst (encList encNFAEdge)
    (encPair (encList encNFAEdge) (encList encNFAEdge))).comp' hA2
  have hA3 := (ComputableInPolyTime.snd (encList encNFAEdge)
    (encPair (encList encNFAEdge) (encList encNFAEdge))).comp' hA2
  have hfe := (ComputableInPolyTime.fst (encList encNFAEdge) (encList encNFAEdge)).comp' hA3
  have hte := (ComputableInPolyTime.snd (encList encNFAEdge) (encList encNFAEdge)).comp' hA3
  have hedges := ComputableInPolyTime.ite ha hte hfe
  refine ComputableInPolyTime.anyWithInput hedges ?_
  have hp := ComputableInPolyTime.fst
    (encPair encNFAData (encPair encBool (encPair encUnary encUnary))) encNFAEdge
  have he := ComputableInPolyTime.snd
    (encPair encNFAData (encPair encBool (encPair encUnary encUnary))) encNFAEdge
  have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' he
  have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' he
  have hpar := (hn.comp' hp).prod (heps.comp' hp)
  exact ComputableInPolyTime.bool_and'
    (her.comp' (hpar.prod ((hu.comp' hp).prod he1)))
    (her.comp' (hpar.prod (he2.prod (hv.comp' hp))))

/-- `charReach` is computable in polynomial time. -/
theorem computableInPolyTime_charReach :
    ComputableInPolyTime
      (fun p : NFAData × Bool × (ℕ × ℕ) =>
        charReach p.1.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encNFAData (encPair encBool (encPair encUnary encUnary))) encBool :=
  computableInPolyTime_charReach_of _ computableInPolyTime_epsReach

end NFAPolyTime

end Papers.arxiv_2608_18007

end
