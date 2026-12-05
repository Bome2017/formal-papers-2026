module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Logic.Relation
public import Papers.arxiv_2607_08181.Words

import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# NFA$_{\mathrm{reg}}$ and State-Elimination Conversion (`main.tex:195-211, 409-561`)

Formalizes Nondeterministic Finite Automata with Regular Expressions (`NFAreg`), the parallel-edge
joining (`def:ajoin`) and state-removal (`def:remove`) conversion steps, the counterexample
refuting literal `def:remove` (`main.tex:434`) on states without self-loops, Lemma
`lem:conversion:folklore` (`main.tex:443-451`), and the preservation lemmas `lem:keep-minimal`,
`lem:keep-goodness`, and `lem:keep-simple` (`main.tex:481-561`).

## Main definitions

* `NFAreg`: finite automaton with `RegularExpression` transition labels.
* `JoinStep`, `RemoveStepLiteral`, `RemoveStep`, `ConvStep`: conversion steps.
* `NFAreg.IsMinimal`, `NFAreg.IsGood`, `NFAreg.IsSimple`: structural invariants.

## Main results

* `isPrefixFree_kstar_mul`, `kstar_mul_inter_factors`: prefix-free star-concatenation helpers.
* `removeStepLiteral_not_preserve_lang`: counterexample to literal `def:remove` (`main.tex:434`).
* `convStep_langFrom_eq`, `convStep_lang_eq`, `exists_conv_to_init_final`:
  Lemma `lem:conversion:folklore`.
* `lemma_keep_minimal`, `lemma_keep_goodness`, `lemma_keep_simple`: invariant preservation.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence InformationTheory
open scoped Computability

universe u v

variable {Q : Type u} {α : Type v}

/-! ### Prefix-Free Language Helpers -/

/-- If `L₁ + L₂` is prefix-free and `L₁` and `L₂` are disjoint, then `L₁∗ * L₂` is prefix-free. -/
theorem isPrefixFree_kstar_mul {L₁ L₂ : Language α}
    (hpf : IsPrefixFree (L₁ + L₂)) (hdisj : ∀ x, x ∈ L₁ → x ∈ L₂ → False) :
    IsPrefixFree (L₁∗ * L₂) := by
  intro x hx y hy hxy
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Language.mem_mul.mp hx
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Language.mem_mul.mp hy
  obtain ⟨S₁, rfl, hS₁⟩ := Language.mem_kstar_iff_exists_nonempty.mp ha₁
  obtain ⟨S₂, rfl, hS₂⟩ := Language.mem_kstar_iff_exists_nonempty.mp ha₂
  have haux : ∀ (T₁ T₂ : List (List α)),
      (∀ u ∈ T₁, u ∈ L₁) → (∀ u ∈ T₂, u ∈ L₁) →
      T₁.flatten ++ b₁ <+: T₂.flatten ++ b₂ →
      T₁.flatten ++ b₁ = T₂.flatten ++ b₂ := by
    intro T₁
    induction T₁ with
    | nil =>
      intro T₂ _ hT₂ hpref
      cases T₂ with
      | nil =>
        simp only [List.flatten_nil, List.nil_append] at hpref ⊢
        exact hpf b₁ (Or.inr hb₁) b₂ (Or.inr hb₂) hpref
      | cons u₂ ts₂ =>
        simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at hpref
        have hu₂ : u₂ ∈ L₁ := hT₂ u₂ List.mem_cons_self
        have heq : b₁ = u₂ := by
          obtain ⟨t, ht⟩ := hpref
          rcases List.append_eq_append_iff.mp ht.symm with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
          · exact (hpf u₂ (Or.inl hu₂) b₁ (Or.inr hb₁) ⟨s, hs.symm⟩).symm
          · exact hpf b₁ (Or.inr hb₁) u₂ (Or.inl hu₂) ⟨s, hs.symm⟩
        exact False.elim (hdisj u₂ hu₂ (heq ▸ hb₁))
    | cons u₁ ts₁ ih =>
      intro T₂ hT₁ hT₂ hpref
      cases T₂ with
      | nil =>
        simp only [List.flatten_cons, List.append_assoc, List.flatten_nil, List.nil_append] at hpref
        have hu₁ : u₁ ∈ L₁ := hT₁ u₁ List.mem_cons_self
        have heq : u₁ = b₂ := by
          obtain ⟨t, ht⟩ := hpref
          have hpref' : u₁ <+: b₂ :=
            ⟨ts₁.flatten ++ b₁ ++ t, by simpa [List.append_assoc] using ht⟩
          exact hpf u₁ (Or.inl hu₁) b₂ (Or.inr hb₂) hpref'
        exact False.elim (hdisj u₁ hu₁ (heq ▸ hb₂))
      | cons u₂ ts₂ =>
        simp only [List.flatten_cons, List.append_assoc] at hpref ⊢
        have hu₁ : u₁ ∈ L₁ := hT₁ u₁ List.mem_cons_self
        have hu₂ : u₂ ∈ L₁ := hT₂ u₂ List.mem_cons_self
        have hu_eq : u₁ = u₂ := by
          obtain ⟨t, ht⟩ := hpref
          have ht' : u₁ ++ (ts₁.flatten ++ b₁ ++ t) = u₂ ++ (ts₂.flatten ++ b₂) := by
            simpa [List.append_assoc] using ht
          rcases List.append_eq_append_iff.mp ht' with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
          · exact hpf u₁ (Or.inl hu₁) u₂ (Or.inl hu₂) ⟨s, hs.symm⟩
          · exact (hpf u₂ (Or.inl hu₂) u₁ (Or.inl hu₁) ⟨s, hs.symm⟩).symm
        subst hu_eq
        have hpref' : ts₁.flatten ++ b₁ <+: ts₂.flatten ++ b₂ := by
          obtain ⟨t, ht⟩ := hpref
          have ht' : u₁ ++ (ts₁.flatten ++ b₁ ++ t) = u₁ ++ (ts₂.flatten ++ b₂) := by
            simpa [List.append_assoc] using ht
          exact ⟨t, List.append_cancel_left ht'⟩
        rw [ih ts₂ (fun u hu ↦ hT₁ u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hT₂ u (List.mem_cons_of_mem _ hu)) hpref']
  exact haux S₁ S₂ (fun u hu ↦ (hS₁ u hu).1) (fun u hu ↦ (hS₂ u hu).1) hxy

/-- If `L₁ + L₂ + L₃` is prefix-free and `L₁, L₂, L₃` are pairwise disjoint, then no word in
`L₁∗ * L₂` is a prefix of any word in `L₁∗ * L₃`. -/
theorem kstar_mul_incomparable_of_disjoint {L₁ L₂ L₃ : Language α}
    (hpf : IsPrefixFree (L₁ + L₂ + L₃))
    (hd12 : ∀ x, x ∈ L₁ → x ∈ L₂ → False)
    (hd13 : ∀ x, x ∈ L₁ → x ∈ L₃ → False)
    (hd23 : ∀ x, x ∈ L₂ → x ∈ L₃ → False)
    {x y : List α} (hx : x ∈ L₁∗ * L₂) (hy : y ∈ L₁∗ * L₃) :
    ¬ (x <+: y) := by
  have hpf' : IsPrefixFree (L₁ + (L₂ + L₃)) := by
    have : L₁ + (L₂ + L₃) = L₁ + L₂ + L₃ := (add_assoc L₁ L₂ L₃).symm
    rw [this]
    exact hpf
  have hdisj : ∀ z, z ∈ L₁ → z ∈ L₂ + L₃ → False := by
    rintro z hz1 (hz2 | hz3)
    · exact hd12 z hz1 hz2
    · exact hd13 z hz1 hz3
  have hpf_all : IsPrefixFree (L₁∗ * (L₂ + L₃)) := isPrefixFree_kstar_mul hpf' hdisj
  intro hxy
  have hx' : x ∈ L₁∗ * (L₂ + L₃) := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hx
    exact Language.mem_mul.mpr ⟨a, ha, b, Or.inl hb, rfl⟩
  have hy' : y ∈ L₁∗ * (L₂ + L₃) := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hy
    exact Language.mem_mul.mpr ⟨a, ha, b, Or.inr hb, rfl⟩
  have heq : x = y := hpf_all x hx' y hy' hxy
  subst heq
  obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Language.mem_mul.mp hx
  obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Language.mem_mul.mp hy
  obtain ⟨S₁, rfl, hS₁⟩ := Language.mem_kstar_iff_exists_nonempty.mp ha₁
  obtain ⟨S₂, rfl, hS₂⟩ := Language.mem_kstar_iff_exists_nonempty.mp ha₂
  have h12 : S₁.flatten ++ b₁ = S₂.flatten ++ b₂ := h1.trans h2.symm
  have hcontra : ∀ (T₁ T₂ : List (List α)),
      (∀ u ∈ T₁, u ∈ L₁) → (∀ u ∈ T₂, u ∈ L₁) →
      T₁.flatten ++ b₁ = T₂.flatten ++ b₂ → False := by
    intro T₁
    induction T₁ with
    | nil =>
      intro T₂ _ hT₂ heq
      cases T₂ with
      | nil =>
        simp only [List.flatten_nil, List.nil_append] at heq
        exact hd23 b₁ hb₁ (heq ▸ hb₂)
      | cons u₂ ts₂ =>
        simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at heq
        have hu₂ : u₂ ∈ L₁ := hT₂ u₂ List.mem_cons_self
        have heq' : u₂ = b₁ :=
          hpf u₂ (Or.inl (Or.inl hu₂)) b₁ (Or.inl (Or.inr hb₁)) ⟨ts₂.flatten ++ b₂, heq.symm⟩
        exact hd12 u₂ hu₂ (heq' ▸ hb₁)
    | cons u₁ ts₁ ih =>
      intro T₂ hT₁ hT₂ heq
      cases T₂ with
      | nil =>
        simp only [List.flatten_cons, List.append_assoc, List.flatten_nil, List.nil_append] at heq
        have hu₁ : u₁ ∈ L₁ := hT₁ u₁ List.mem_cons_self
        have heq' : u₁ = b₂ :=
          hpf u₁ (Or.inl (Or.inl hu₁)) b₂ (Or.inr hb₂) ⟨ts₁.flatten ++ b₁, heq⟩
        exact hd13 u₁ hu₁ (heq' ▸ hb₂)
      | cons u₂ ts₂ =>
        simp only [List.flatten_cons, List.append_assoc] at heq
        have hu₁ : u₁ ∈ L₁ := hT₁ u₁ List.mem_cons_self
        have hu₂ : u₂ ∈ L₁ := hT₂ u₂ List.mem_cons_self
        have hu_eq : u₁ = u₂ := by
          rcases List.append_eq_append_iff.mp heq with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
          · exact hpf u₁ (Or.inl (Or.inl hu₁)) u₂ (Or.inl (Or.inl hu₂)) ⟨s, hs.symm⟩
          · exact (hpf u₂ (Or.inl (Or.inl hu₂)) u₁ (Or.inl (Or.inl hu₁)) ⟨s, hs.symm⟩).symm
        subst hu_eq
        exact ih ts₂ (fun u hu ↦ hT₁ u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hT₂ u (List.mem_cons_of_mem _ hu)) (List.append_cancel_left heq)
  exact hcontra S₁ S₂ (fun u hu ↦ (hS₁ u hu).1) (fun u hu ↦ (hS₂ u hu).1) h12

/-- Intersection of `L₁∗ * L₂` with `factors w` agrees with intersecting `L₁` and `L₂` with
`factors w` first, because `factors w` is closed under taking infixes. -/
theorem kstar_mul_inter_factors (L₁ L₂ : Language α) (w : ωSequence α) :
    (L₁ ⊓ factors w)∗ * (L₂ ⊓ factors w) ⊓ factors w = L₁∗ * L₂ ⊓ factors w := by
  ext x
  constructor
  · rintro ⟨hmul, hfac⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hmul
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp ha
    exact ⟨Language.mem_mul.mpr ⟨S.flatten,
      Language.mem_kstar.mpr ⟨S, rfl, fun y hy ↦ (hS y hy).1⟩, b, hb.1, rfl⟩, hfac⟩
  · rintro ⟨hmul, hfac⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hmul
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp ha
    have hb_fac : b ∈ factors w := factors_of_infix hfac ⟨S.flatten, [], by simp⟩
    have hS_fac : ∀ y ∈ S, y ∈ L₁ ∧ y ∈ factors w := by
      intro y hy
      refine ⟨hS y hy, ?_⟩
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hy
      have hinf : y <:+: S.flatten ++ b := by
        refine ⟨l₁.flatten, l₂.flatten ++ b, ?_⟩
        rw [hl, List.flatten_append, List.flatten_cons]
        simp [List.append_assoc]
      exact factors_of_infix hfac hinf
    exact ⟨Language.mem_mul.mpr ⟨S.flatten, Language.mem_kstar.mpr ⟨S, rfl, hS_fac⟩,
      b, ⟨hb, hb_fac⟩, rfl⟩, hfac⟩

/-! ### NFA with Regular Expressions (`NFAreg`, `main.tex:195-204`) -/

/-- A Nondeterministic Finite Automaton with Regular Expressions (`NFA_reg`, `main.tex:195-204`)
over a carrier state type `Q` and alphabet `α`. -/
@[ext]
structure NFAreg (Q : Type u) (α : Type v) where
  /-- Finite set of active states. -/
  states : Set Q
  /-- Finiteness of the state set. -/
  states_finite : states.Finite
  /-- Set of initial states. -/
  init : Set Q
  /-- Set of final states. -/
  final : Set Q
  /-- Initial states belong to `states`. -/
  init_subset : init ⊆ states
  /-- Final states belong to `states`. -/
  final_subset : final ⊆ states
  /-- Finite transition relation `δ ⊆ Q × REG(α) × Q`. -/
  trans : Set (Q × RegularExpression α × Q)
  /-- Finiteness of the transition relation. -/
  trans_finite : trans.Finite
  /-- Source states of transitions belong to `states`. -/
  trans_src_mem : ∀ {p r q}, (p, r, q) ∈ trans → p ∈ states
  /-- Target states of transitions belong to `states`. -/
  trans_dst_mem : ∀ {p r q}, (p, r, q) ∈ trans → q ∈ states

namespace NFAreg

/-- Inductive path relation for `NFAreg`: `A.Path p w q` means there is a run from `p` to `q`
reading `w` along transitions in `A.trans`. -/
inductive Path (A : NFAreg Q α) : Q → List α → Q → Prop
  | refl {q : Q} (hq : q ∈ A.states) : Path A q [] q
  | step {p q s : Q} {r : RegularExpression α} {u v : List α}
      (ht : (p, r, q) ∈ A.trans) (hu : u ∈ r.matches') (hpath : Path A q v s) :
      Path A p (u ++ v) s

theorem Path.src_mem {A : NFAreg Q α} {p q : Q} {w : List α} (h : A.Path p w q) :
    p ∈ A.states := by
  cases h with
  | refl hq => exact hq
  | step ht _ _ => exact A.trans_src_mem ht

theorem Path.dst_mem {A : NFAreg Q α} {p q : Q} {w : List α} (h : A.Path p w q) :
    q ∈ A.states := by
  induction h with
  | refl hq => exact hq
  | step _ _ _ ih => exact ih

theorem Path.trans {A : NFAreg Q α} {p q s : Q} {u v : List α}
    (h1 : A.Path p u q) (h2 : A.Path q v s) : A.Path p (u ++ v) s := by
  induction h1 with
  | refl _ => simpa using h2
  | step ht hu _ ih =>
    rw [List.append_assoc]
    exact Path.step ht hu (ih h2)

theorem Path.single {A : NFAreg Q α} {p q : Q} {r : RegularExpression α} {u : List α}
    (ht : (p, r, q) ∈ A.trans) (hu : u ∈ r.matches') : A.Path p u q := by
  simpa using Path.step ht hu (Path.refl (A.trans_dst_mem ht))

theorem Path.loop_kstar {A : NFAreg Q α} {q : Q} {r : RegularExpression α} {u : List α}
    (ht : (q, r, q) ∈ A.trans) (hu : u ∈ r.matches'∗) : A.Path q u q := by
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hu
  clear hu
  induction S with
  | nil => exact Path.refl (A.trans_src_mem ht)
  | cons a ss ih =>
    exact Path.step ht (hS a List.mem_cons_self)
      (ih (fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)))

/-- Language `L(A_q)` accepted starting from state `q` (`main.tex:202-203`). -/
def langFrom (A : NFAreg Q α) (q : Q) : Language α :=
  {w : List α | ∃ f ∈ A.final, A.Path q w f}

/-- Language `L(A)` accepted by `A` (`main.tex:200-201`). -/
def lang (A : NFAreg Q α) : Language α :=
  {w : List α | ∃ q ∈ A.init, ∃ f ∈ A.final, A.Path q w f}

theorem mem_langFrom_iff {A : NFAreg Q α} {q : Q} {w : List α} :
    w ∈ A.langFrom q ↔ ∃ f ∈ A.final, A.Path q w f :=
  Iff.rfl

theorem mem_lang_iff {A : NFAreg Q α} {w : List α} :
    w ∈ A.lang ↔ ∃ q ∈ A.init, ∃ f ∈ A.final, A.Path q w f :=
  Iff.rfl

/-- Outgoing regular expressions `out(q)` (`main.tex:456`). -/
def outExprs (A : NFAreg Q α) (q : Q) : Set (RegularExpression α) :=
  {r | ∃ q', (q, r, q') ∈ A.trans}

/-- Outgoing language `L_out(q) = ⋃_{r ∈ out(q)} L(r)` (`main.tex:457`). -/
def outLang (A : NFAreg Q α) (q : Q) : Language α :=
  {w : List α | ∃ r ∈ A.outExprs q, w ∈ r.matches'}

theorem mem_outLang_iff {A : NFAreg Q α} {q : Q} {w : List α} :
    w ∈ A.outLang q ↔ ∃ r q', (q, r, q') ∈ A.trans ∧ w ∈ r.matches' := by
  constructor
  · rintro ⟨r, ⟨q', ht⟩, hw⟩; exact ⟨r, q', ht, hw⟩
  · rintro ⟨r, q', ht, hw⟩; exact ⟨r, ⟨q', ht⟩, hw⟩

/-- `A` has no parallel transitions between any pair of states (`main.tex:431`). -/
def NoParallel (A : NFAreg Q α) : Prop :=
  ∀ p q r₁ r₂, (p, r₁, q) ∈ A.trans → (p, r₂, q) ∈ A.trans → r₁ = r₂

theorem noParallel_iff {A : NFAreg Q α} :
    A.NoParallel ↔ ∀ p q r₁ r₂, (p, r₁, q) ∈ A.trans → (p, r₂, q) ∈ A.trans → r₁ = r₂ :=
  Iff.rfl

/-- Minimal `NFAreg` (`main.tex:460-467`). -/
def IsMinimal (A : NFAreg Q α) : Prop :=
  (∃ qI ∈ A.states, A.init = {qI}) ∧
  (∃ qF ∈ A.states, A.final = {qF} ∧ ∀ r q, (qF, r, q) ∉ A.trans) ∧
  (∀ p ∈ A.states, ∀ q ∈ A.states, p ≠ q → A.langFrom p ≠ A.langFrom q)

theorem isMinimal_iff {A : NFAreg Q α} :
    A.IsMinimal ↔
      (∃ qI ∈ A.states, A.init = {qI}) ∧
      (∃ qF ∈ A.states, A.final = {qF} ∧ ∀ r q, (qF, r, q) ∉ A.trans) ∧
      (∀ p ∈ A.states, ∀ q ∈ A.states, p ≠ q → A.langFrom p ≠ A.langFrom q) :=
  Iff.rfl

/-- Good `NFAreg` (`main.tex:468-473`). -/
def IsGood (A : NFAreg Q α) : Prop :=
  A.IsMinimal ∧
  (∀ q ∈ A.states, IsPrefixFree (A.outLang q)) ∧
  (∀ q ∈ A.states, [] ∉ A.outLang q) ∧
  (∀ q r₁ q₁ r₂ q₂, (q, r₁, q₁) ∈ A.trans → (q, r₂, q₂) ∈ A.trans →
    (r₁, q₁) ≠ (r₂, q₂) → ∀ w, w ∈ r₁.matches' → w ∈ r₂.matches' → False)

theorem isGood_iff {A : NFAreg Q α} :
    A.IsGood ↔
      A.IsMinimal ∧
      (∀ q ∈ A.states, IsPrefixFree (A.outLang q)) ∧
      (∀ q ∈ A.states, [] ∉ A.outLang q) ∧
      (∀ q r₁ q₁ r₂ q₂, (q, r₁, q₁) ∈ A.trans → (q, r₂, q₂) ∈ A.trans →
        (r₁, q₁) ≠ (r₂, q₂) → ∀ w, w ∈ r₁.matches' → w ∈ r₂.matches' → False) :=
  Iff.rfl

/-- Simple `NFAreg` with respect to an infinite word `w` (`main.tex:474-475`). -/
def IsSimple (A : NFAreg Q α) (w : ωSequence α) : Prop :=
  ∀ p r q, (p, r, q) ∈ A.trans → Set.Finite (r.matches' ⊓ factors w)

theorem isSimple_iff {A : NFAreg Q α} {w : ωSequence α} :
    A.IsSimple w ↔ ∀ p r q, (p, r, q) ∈ A.trans → Set.Finite (r.matches' ⊓ factors w) :=
  Iff.rfl

end NFAreg

/-! ### Conversion Steps (`def:ajoin`, `def:remove`) and Counterexample -/

/-- Parallel edge joining step `A --join(p,q,r₁,r₂)--> A'` (`def:ajoin`, `main.tex:411-421`). -/
def JoinStep (A A' : NFAreg Q α) (p q : Q) (r₁ r₂ : RegularExpression α) : Prop :=
  A'.states = A.states ∧
  A'.init = A.init ∧
  A'.final = A.final ∧
  p ∈ A.states ∧
  q ∈ A.states ∧
  (p, r₁, q) ∈ A.trans ∧
  (p, r₂, q) ∈ A.trans ∧
  A'.trans = (A.trans \ {(p, r₁, q), (p, r₂, q)}) ∪ {(p, r₁ + r₂, q)}

/-- Literal state removal step (`def:remove`, `main.tex:425-436`), which only adds bypass edges
when a self-loop `(q, r₂, q) ∈ A.trans` exists. -/
def RemoveStepLiteral (A A' : NFAreg Q α) (q : Q) : Prop :=
  A.NoParallel ∧
  q ∈ A.states ∧ q ∉ A.init ∧ q ∉ A.final ∧
  A'.states = A.states \ {q} ∧
  A'.init = A.init ∧
  A'.final = A.final ∧
  A'.trans =
    {e ∈ A.trans | e.1 ≠ q ∧ e.2.2 ≠ q} ∪
    {e | ∃ p p' r₁ r₂ r₃, e = (p, r₁ * r₂.star * r₃, p') ∧
      (p, r₁, q) ∈ A.trans ∧ (q, r₂, q) ∈ A.trans ∧ (q, r₃, p') ∈ A.trans}

/-- Counterexample showing that literal `def:remove` (`main.tex:434`) does not preserve the
language `L(A)` when the removed state `q` has no self-loop: on a 3-state minimal, good, simple
chain `0 --false--> 1 --true--> 2` accepting `{[false, true]}`, removing `1` yields `δ' = ∅`
and `L(A') = ∅ ≠ {[false, true]} = L(A)`. -/
theorem removeStepLiteral_not_preserve_lang :
    ∃ (A A' : NFAreg (Fin 3) Bool) (q : Fin 3),
      A.IsGood ∧ A.IsSimple (ωSequence.const false) ∧
      RemoveStepLiteral A A' q ∧ A'.lang ≠ A.lang := by
  let t1 : Fin 3 × RegularExpression Bool × Fin 3 := (0, RegularExpression.char false, 1)
  let t2 : Fin 3 × RegularExpression Bool × Fin 3 := (1, RegularExpression.char true, 2)
  let A : NFAreg (Fin 3) Bool :=
    { states := Set.univ
      states_finite := Set.finite_univ
      init := {0}
      final := {2}
      init_subset := Set.subset_univ _
      final_subset := Set.subset_univ _
      trans := {t1, t2}
      trans_finite := (Set.finite_singleton t2).insert t1
      trans_src_mem := fun _ ↦ Set.mem_univ _
      trans_dst_mem := fun _ ↦ Set.mem_univ _ }
  let A' : NFAreg (Fin 3) Bool :=
    { states := Set.univ \ {1}
      states_finite := Set.finite_univ.subset (Set.subset_univ _)
      init := {0}
      final := {2}
      init_subset := by intro x hx; simp [Set.mem_singleton_iff.mp hx]
      final_subset := by intro x hx; simp [Set.mem_singleton_iff.mp hx]
      trans := ∅
      trans_finite := Set.finite_empty
      trans_src_mem := fun h ↦ False.elim h
      trans_dst_mem := fun h ↦ False.elim h }
  have hpath02 : A.Path 0 [false, true] 2 := by
    have h1 : A.Path 0 [false] 1 :=
      NFAreg.Path.single (Set.mem_insert t1 _) (Set.mem_singleton _)
    have h2 : A.Path 1 [true] 2 :=
      NFAreg.Path.single (Set.mem_insert_of_mem t1 (Set.mem_singleton _)) (Set.mem_singleton _)
    exact h1.trans h2
  have hlang0 : [false, true] ∈ A.lang := ⟨0, Set.mem_singleton _, 2, Set.mem_singleton _, hpath02⟩
  have hlang0' : [false, true] ∉ A'.lang := by
    rintro ⟨p, hp, f, hf, hpath⟩
    obtain rfl : p = 0 := hp
    obtain rfl : f = 2 := hf
    generalize hw : [false, true] = w at hpath
    cases hpath with
    | step ht _ _ => exact ht
  have hpath_2 : ∀ w, A.Path 2 w 2 ↔ w = [] := by
    intro w
    constructor
    · intro hpath
      generalize hsrc : (2 : Fin 3) = s at hpath
      cases hpath with
      | refl _ => rfl
      | step ht _ _ =>
        subst hsrc
        rcases ht with ht | ht <;> simp [t1, t2] at ht
    · rintro rfl; exact NFAreg.Path.refl (Set.mem_univ _)
  have hpath_1 : ∀ w, A.Path 1 w 2 ↔ w = [true] := by
    intro w
    constructor
    · intro hpath
      generalize hsrc : (1 : Fin 3) = s at hpath
      cases hpath with
      | refl _ => exact False.elim (by omega)
      | step ht hu hrest =>
        subst hsrc
        rcases ht with ht | ht
        · simp [t1] at ht
        · simp only [t2] at ht
          obtain ⟨_, rfl, rfl⟩ := ht
          have hu' : _ = [true] := hu
          rw [hu', (hpath_2 _).mp hrest]
          rfl
    · rintro rfl
      exact NFAreg.Path.single (Set.mem_insert_of_mem t1 (Set.mem_singleton _))
        (Set.mem_singleton _)
  have hpath_0 : ∀ w, A.Path 0 w 2 ↔ w = [false, true] := by
    intro w
    constructor
    · intro hpath
      generalize hsrc : (0 : Fin 3) = s at hpath
      cases hpath with
      | refl _ => exact False.elim (by omega)
      | step ht hu hrest =>
        subst hsrc
        rcases ht with ht | ht
        · simp only [t1, Prod.mk.injEq] at ht
          obtain ⟨_, rfl, rfl⟩ := ht
          have hu' : _ = [false] := hu
          rw [hu', (hpath_1 _).mp hrest]
          rfl
        · simp [t2] at ht
    · rintro rfl; exact hpath02
  have hL0 : A.langFrom 0 = {[false, true]} := by
    ext w
    simp only [NFAreg.mem_langFrom_iff, A, Set.mem_singleton_iff, exists_eq_left, hpath_0]
    rfl
  have hL1 : A.langFrom 1 = {[true]} := by
    ext w
    simp only [NFAreg.mem_langFrom_iff, A, Set.mem_singleton_iff, exists_eq_left, hpath_1]
    rfl
  have hL2 : A.langFrom 2 = {[]} := by
    ext w
    simp only [NFAreg.mem_langFrom_iff, A, Set.mem_singleton_iff, exists_eq_left, hpath_2]
    rfl
  have hmin : A.IsMinimal := by
    refine ⟨⟨0, Set.mem_univ _, rfl⟩, ⟨2, Set.mem_univ _, rfl, ?_⟩, ?_⟩
    · rintro r q (h | h) <;> simp [t1, t2] at h
    · intro p _ q _ hpq heq
      have h01 : A.langFrom 0 ≠ A.langFrom 1 := fun h ↦ by
        have hmem := congrArg (fun L : Language Bool ↦ [false, true] ∈ L) h
        rw [hL0, hL1] at hmem
        have : [false, true] = [true] := hmem.mp rfl
        simp at this
      have h02 : A.langFrom 0 ≠ A.langFrom 2 := fun h ↦ by
        have hmem := congrArg (fun L : Language Bool ↦ [false, true] ∈ L) h
        rw [hL0, hL2] at hmem
        have : [false, true] = [] := hmem.mp rfl
        simp at this
      have h12 : A.langFrom 1 ≠ A.langFrom 2 := fun h ↦ by
        have hmem := congrArg (fun L : Language Bool ↦ [true] ∈ L) h
        rw [hL1, hL2] at hmem
        have : [true] = [] := hmem.mp rfl
        simp at this
      fin_cases p <;> fin_cases q
      · exact False.elim (hpq rfl)
      · exact False.elim (h01 heq)
      · exact False.elim (h02 heq)
      · exact False.elim (h01 heq.symm)
      · exact False.elim (hpq rfl)
      · exact False.elim (h12 heq)
      · exact False.elim (h02 heq.symm)
      · exact False.elim (h12 heq.symm)
      · exact False.elim (hpq rfl)
  refine ⟨A, A', 1, ⟨hmin, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q _ x hx y hy _
    obtain ⟨r₁, q₁, ht₁, hx⟩ := NFAreg.mem_outLang_iff.mp hx
    obtain ⟨r₂, q₂, ht₂, hy⟩ := NFAreg.mem_outLang_iff.mp hy
    rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂ <;>
      simp only [t1, t2, Set.mem_singleton_iff, Prod.mk.injEq] at ht₁ ht₂
    · obtain ⟨_, rfl, _⟩ := ht₁; obtain ⟨_, rfl, _⟩ := ht₂
      exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    · obtain ⟨h1, _, _⟩ := ht₁; obtain ⟨h2, _, _⟩ := ht₂; omega
    · obtain ⟨h1, _, _⟩ := ht₁; obtain ⟨h2, _, _⟩ := ht₂; omega
    · obtain ⟨_, rfl, _⟩ := ht₁; obtain ⟨_, rfl, _⟩ := ht₂
      exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  · intro q _ hnil
    obtain ⟨r, q', ht, hnil⟩ := NFAreg.mem_outLang_iff.mp hnil
    rcases ht with ht | ht <;> simp only [t1, t2, Set.mem_singleton_iff, Prod.mk.injEq] at ht
    · obtain ⟨_, rfl, _⟩ := ht; exact List.cons_ne_nil _ _ (Set.mem_singleton_iff.mp hnil).symm
    · obtain ⟨_, rfl, _⟩ := ht; exact List.cons_ne_nil _ _ (Set.mem_singleton_iff.mp hnil).symm
  · intro q r₁ q₁ r₂ q₂ ht₁ ht₂ hne _ _ _
    rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂ <;>
      simp only [t1, t2, Set.mem_singleton_iff, Prod.mk.injEq] at ht₁ ht₂
    · obtain ⟨_, rfl, rfl⟩ := ht₁; obtain ⟨_, rfl, rfl⟩ := ht₂; exact hne rfl
    · obtain ⟨h1, _, _⟩ := ht₁; obtain ⟨h2, _, _⟩ := ht₂; omega
    · obtain ⟨h1, _, _⟩ := ht₁; obtain ⟨h2, _, _⟩ := ht₂; omega
    · obtain ⟨_, rfl, rfl⟩ := ht₁; obtain ⟨_, rfl, rfl⟩ := ht₂; exact hne rfl
  · intro p r q ht
    rcases ht with ht | ht <;> simp only [t1, t2, Set.mem_singleton_iff, Prod.mk.injEq] at ht
    · obtain ⟨_, rfl, _⟩ := ht
      exact (Set.finite_singleton [false]).subset Set.inter_subset_left
    · obtain ⟨_, rfl, _⟩ := ht
      exact (Set.finite_singleton [true]).subset Set.inter_subset_left
  · refine ⟨?_, Set.mem_univ _, by simp [A], by simp [A], rfl, rfl, rfl, ?_⟩
    · intro p q r₁ r₂ ht₁ ht₂
      rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂ <;>
        simp [t1, t2] at ht₁ ht₂ <;> simp_all
    · ext e
      simp only [A', A, Set.mem_empty_iff_false, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, false_iff, not_or, not_and, not_exists]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl) <;> simp [t1, t2]
      · rintro p p' r₁ r₂ r₃ rfl _ hloop
        rcases hloop with hloop | hloop <;> simp [t1, t2] at hloop
  · intro heq
    exact hlang0' (heq ▸ hlang0)

/-- Repaired state removal step `A --remove(q)--> A'` (`def:remove`, `main.tex:425-436`),
handling both the self-loop case `(p, r₁ * r₂.star * r₃, p')` and the no-self-loop case
`(p, r₁ * r₃, p')` for `p, p' ≠ q`. -/
def RemoveStep (A A' : NFAreg Q α) (q : Q) : Prop :=
  A.NoParallel ∧
  q ∈ A.states ∧ q ∉ A.init ∧ q ∉ A.final ∧
  A'.states = A.states \ {q} ∧
  A'.init = A.init ∧
  A'.final = A.final ∧
  A'.trans =
    {e ∈ A.trans | e.1 ≠ q ∧ e.2.2 ≠ q} ∪
    {e | ∃ p p' r₁ r₂ r₃, e = (p, r₁ * r₂.star * r₃, p') ∧
      p ≠ q ∧ p' ≠ q ∧ (p, r₁, q) ∈ A.trans ∧ (q, r₂, q) ∈ A.trans ∧ (q, r₃, p') ∈ A.trans} ∪
    {e | ∃ p p' r₁ r₃, e = (p, r₁ * r₃, p') ∧
      p ≠ q ∧ p' ≠ q ∧ (p, r₁, q) ∈ A.trans ∧ (∀ r₂, (q, r₂, q) ∉ A.trans) ∧
      (q, r₃, p') ∈ A.trans}

/-- Single conversion step `A --> A'` (`main.tex:440-441`). -/
def ConvStep (A A' : NFAreg Q α) : Prop :=
  (∃ p q r₁ r₂, JoinStep A A' p q r₁ r₂) ∨ (∃ q, RemoveStep A A' q)

theorem convStep_init_eq {A A' : NFAreg Q α} (h : ConvStep A A') : A'.init = A.init := by
  rcases h with ⟨_, _, _, _, hj⟩ | ⟨_, hr⟩
  · exact hj.2.1
  · exact hr.2.2.2.2.2.1

theorem convStep_final_eq {A A' : NFAreg Q α} (h : ConvStep A A') : A'.final = A.final := by
  rcases h with ⟨_, _, _, _, hj⟩ | ⟨_, hr⟩
  · exact hj.2.2.1
  · exact hr.2.2.2.2.2.2.1

/-! ### Lemma `lem:conversion:folklore` (`main.tex:443-451`) -/

private lemma joinStep_path_iff {A A' : NFAreg Q α} {p₀ q₀ : Q} {r₁ r₂ : RegularExpression α}
    (hstep : JoinStep A A' p₀ q₀ r₁ r₂) {p s : Q} {w : List α} :
    A'.Path p w s ↔ A.Path p w s := by
  obtain ⟨hst, _, _, _, _, ht1, ht2, htr⟩ := hstep
  constructor
  · intro h
    induction h with
    | refl hq => exact NFAreg.Path.refl (hst ▸ hq)
    | step ht hu _ ih =>
      rw [htr] at ht
      rcases ht with ⟨htA, _⟩ | hnew
      · exact NFAreg.Path.step htA hu ih
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hnew
        obtain ⟨hp, hr, hq⟩ := hnew
        subst hp hr hq
        rcases hu with hu1 | hu2
        · exact NFAreg.Path.step ht1 hu1 ih
        · exact NFAreg.Path.step ht2 hu2 ih
  · intro h
    induction h with
    | refl hq => exact NFAreg.Path.refl (hst.symm ▸ hq)
    | @step pa qa sa ra ua va ht hu _ ih =>
      by_cases h1 : (pa, ra, qa) = (p₀, r₁, q₀) ∨ (pa, ra, qa) = (p₀, r₂, q₀)
      · have hnew : (p₀, r₁ + r₂, q₀) ∈ A'.trans := by
          rw [htr]; exact Or.inr (Set.mem_singleton _)
        rcases h1 with h1 | h1
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, rfl⟩ := h1
          exact NFAreg.Path.step hnew (Language.mem_add _ _ _ |>.mpr (Or.inl hu)) ih
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, rfl⟩ := h1
          exact NFAreg.Path.step hnew (Language.mem_add _ _ _ |>.mpr (Or.inr hu)) ih
      · have ht' : (pa, ra, qa) ∈ A'.trans := by
          rw [htr]; exact Or.inl ⟨ht, by simpa using h1⟩
        exact NFAreg.Path.step ht' hu ih

/-- Step-indexed path in `NFAreg`, used for strong induction in `lem:conversion:folklore`. -/
private inductive PathN (A : NFAreg Q α) : ℕ → Q → List α → Q → Prop
  | refl {q : Q} (hq : q ∈ A.states) : PathN A 0 q [] q
  | step {n : ℕ} {p q s : Q} {r : RegularExpression α} {u v : List α}
      (ht : (p, r, q) ∈ A.trans) (hu : u ∈ r.matches') (hpath : PathN A n q v s) :
      PathN A (n + 1) p (u ++ v) s

private lemma path_iff_exists_pathN {A : NFAreg Q α} {p s : Q} {w : List α} :
    A.Path p w s ↔ ∃ n, PathN A n p w s := by
  constructor
  · intro h
    induction h with
    | refl hq => exact ⟨0, PathN.refl hq⟩
    | step ht hu _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, PathN.step ht hu hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl hq => exact NFAreg.Path.refl hq
    | step ht hu _ ih => exact NFAreg.Path.step ht hu ih

private lemma removeStep_path_of_path {A A' : NFAreg Q α} {q₀ : Q}
    (hstep : RemoveStep A A' q₀) {p s : Q} (hp : p ≠ q₀) (hs : s ≠ q₀) {w : List α}
    (h : A.Path p w s) : A'.Path p w s := by
  obtain ⟨hnop, _, _, _, hst, _, _, htr⟩ := hstep
  obtain ⟨n, hn⟩ := path_iff_exists_pathN.mp h
  have hsplit : ∀ {m : ℕ} {x y : Q} {u : List α} (hxy : PathN A m x u y),
      x = q₀ → y ≠ q₀ →
      ∃ (u₁ u₂ : List α) (r₃ : RegularExpression α) (z : Q) (v : List α) (m' : ℕ),
        m' < m ∧ z ≠ q₀ ∧ u = u₁ ++ u₂ ++ v ∧ (q₀, r₃, z) ∈ A.trans ∧ u₂ ∈ r₃.matches' ∧
        PathN A m' z v y ∧
        ((∃ r₂, (q₀, r₂, q₀) ∈ A.trans ∧ u₁ ∈ r₂.matches'∗) ∨
          ((∀ r₂, (q₀, r₂, q₀) ∉ A.trans) ∧ u₁ = [])) := by
    intro m x y u hxy
    induction hxy with
    | refl _ => intro hx hy; exact False.elim (hy hx)
    | step ht hu hrest ih =>
      rename_i m₀ x₀ q' y₀ r' u' v'
      intro hx hy
      subst hx
      by_cases hq' : q' = x₀
      · subst hq'
        obtain ⟨u₁, u₂, r₃, z, v, m', hm', hz, hveq, ht3, hu2, hzv, hloop⟩ := ih rfl hy
        refine ⟨u' ++ u₁, u₂, r₃, z, v, m', by omega, hz,
          by rw [hveq]; simp [List.append_assoc], ht3, hu2, hzv, Or.inl ?_⟩
        rcases hloop with ⟨r₂, ht2, hu1⟩ | ⟨hno, rfl⟩
        · obtain rfl : r' = r₂ := hnop q' q' r' r₂ ht ht2
          obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hu1
          exact ⟨r', ht, Language.mem_kstar.mpr ⟨u' :: S, rfl, fun y hy ↦ by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hu
            · exact hS y hy⟩⟩
        · exact False.elim (hno r' ht)
      · refine ⟨[], u', r', q', v', m₀, Nat.lt_succ_self m₀, hq', by simp, ht, hu, hrest, ?_⟩
        by_cases hloop : ∃ r₂, (x₀, r₂, x₀) ∈ A.trans
        · obtain ⟨r₂, ht2⟩ := hloop
          exact Or.inl ⟨r₂, ht2, Language.nil_mem_kstar _⟩
        · push Not at hloop
          exact Or.inr ⟨hloop, rfl⟩
  have hstrong : ∀ (n : ℕ) (x : Q) (u : List α), PathN A n x u s → x ≠ q₀ → A'.Path x u s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x u hpath hx
      cases hpath with
      | refl hxs => exact NFAreg.Path.refl (hst.symm ▸ ⟨hxs, hx⟩)
      | step ht hu hrest =>
        rename_i m q' r' u' v'
        by_cases hq' : q' = q₀
        · subst hq'
          obtain ⟨u₁, u₂, r₃, z, v, m', hm', hz, hveq, ht3, hu2, hzv, hloop⟩ := hsplit hrest rfl hs
          have htail : A'.Path z v s := ih m' (by omega) z v hzv hz
          rw [hveq]
          rcases hloop with ⟨r₂, ht2, hu1⟩ | ⟨hno, rfl⟩
          · have ht' : (x, r' * r₂.star * r₃, z) ∈ A'.trans := by
              rw [htr]
              exact Or.inl (Or.inr ⟨x, z, r', r₂, r₃, rfl, hx, hz, ht, ht2, ht3⟩)
            have hmem : u' ++ u₁ ++ u₂ ∈ (r' * r₂.star * r₃).matches' :=
              Language.mem_mul.mpr ⟨u' ++ u₁, Language.mem_mul.mpr ⟨u', hu, u₁, hu1, rfl⟩,
                u₂, hu2, rfl⟩
            have heq_w : u' ++ (u₁ ++ u₂ ++ v) = (u' ++ u₁ ++ u₂) ++ v := by
              simp [List.append_assoc]
            rw [heq_w]
            exact NFAreg.Path.step ht' hmem htail
          · have ht' : (x, r' * r₃, z) ∈ A'.trans := by
              rw [htr]
              exact Or.inr ⟨x, z, r', r₃, rfl, hx, hz, ht, hno, ht3⟩
            have hmem : u' ++ u₂ ∈ (r' * r₃).matches' :=
              Language.mem_mul.mpr ⟨u', hu, u₂, hu2, rfl⟩
            have heq_w : u' ++ ([] ++ u₂ ++ v) = (u' ++ u₂) ++ v := by
              simp [List.append_assoc]
            rw [heq_w]
            exact NFAreg.Path.step ht' hmem htail
        · have ht' : (x, r', q') ∈ A'.trans := by
            rw [htr]
            exact Or.inl (Or.inl ⟨ht, hx, hq'⟩)
          exact NFAreg.Path.step ht' hu (ih m (Nat.lt_succ_self m) q' v' hrest hq')
  exact hstrong n p w hn hp

/-- **Lemma `lem:conversion:folklore` (part 1)** (`main.tex:443-446`): every conversion step
preserves `L(A_p)` for all surviving states `p ∈ A'.states`. -/
theorem convStep_langFrom_eq {A A' : NFAreg Q α} (hstep : ConvStep A A')
    {p : Q} (hp : p ∈ A'.states) : A'.langFrom p = A.langFrom p := by
  rcases hstep with ⟨p₀, q₀, r₁, r₂, hj⟩ | ⟨q₀, hr⟩
  · ext w
    simp only [NFAreg.mem_langFrom_iff, hj.2.2.1]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ joinStep_path_iff hj
  · have hp_ne : p ≠ q₀ := (hr.2.2.2.2.1 ▸ hp).2
    ext w
    simp only [NFAreg.mem_langFrom_iff, hr.2.2.2.2.2.2.1]
    refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
    have hf_ne : f ≠ q₀ := fun h ↦ hr.2.2.2.1 (h ▸ hf)
    constructor
    · intro hpath
      obtain ⟨_, _, _, _, hst, _, _, htr⟩ := hr
      clear hp hp_ne hf hf_ne
      induction hpath with
      | refl hq => exact NFAreg.Path.refl ((hst ▸ hq).1)
      | step ht hu _ ih =>
        rw [htr] at ht
        rcases ht with (⟨htA, _, _⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heq, _, _, ht1, ht2, ht3⟩) |
          ⟨p₁, p₂, r₁, r₃, heq, _, _, ht1, _, ht3⟩
        · exact NFAreg.Path.step htA hu ih
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          obtain ⟨u12, hu12, u3, hu3, rfl⟩ := Language.mem_mul.mp hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Language.mem_mul.mp hu12
          rw [List.append_assoc, List.append_assoc]
          exact NFAreg.Path.step ht1 hu1 ((NFAreg.Path.loop_kstar ht2 hu2).trans
            (NFAreg.Path.step ht3 hu3 ih))
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          obtain ⟨u1, hu1, u3, hu3, rfl⟩ := Language.mem_mul.mp hu
          rw [List.append_assoc]
          exact NFAreg.Path.step ht1 hu1 (NFAreg.Path.step ht3 hu3 ih)
    · exact removeStep_path_of_path hr hp_ne hf_ne

/-- **Lemma `lem:conversion:folklore` (part 2)** (`main.tex:445`): every conversion step
preserves the accepted language `L(A)`. -/
theorem convStep_lang_eq {A A' : NFAreg Q α} (hstep : ConvStep A A') :
    A'.lang = A.lang := by
  have hinit : A'.init = A.init := by
    rcases hstep with ⟨_, _, _, _, hj⟩ | ⟨_, hr⟩
    · exact hj.2.1
    · exact hr.2.2.2.2.2.1
  ext w
  constructor
  · rintro ⟨q, hq, f, hf, hpath⟩
    have hlang : w ∈ A'.langFrom q := ⟨f, hf, hpath⟩
    rw [convStep_langFrom_eq hstep (A'.init_subset hq)] at hlang
    obtain ⟨f', hf', hpath'⟩ := hlang
    exact ⟨q, hinit ▸ hq, f', hf', hpath'⟩
  · rintro ⟨q, hq, f, hf, hpath⟩
    have hq' : q ∈ A'.init := hinit.symm ▸ hq
    have hlang : w ∈ A.langFrom q := ⟨f, hf, hpath⟩
    rw [← convStep_langFrom_eq hstep (A'.init_subset hq')] at hlang
    obtain ⟨f', hf', hpath'⟩ := hlang
    exact ⟨q, hq', f', hf', hpath'⟩

/-- Construct an explicit `JoinStep` merging two distinct parallel edges. -/
private lemma exists_joinStep_of_parallel {A : NFAreg Q α} {p q : Q} {r₁ r₂ : RegularExpression α}
    (ht1 : (p, r₁, q) ∈ A.trans) (ht2 : (p, r₂, q) ∈ A.trans) (hne : r₁ ≠ r₂) :
    ∃ A' : NFAreg Q α, JoinStep A A' p q r₁ r₂ ∧ A'.trans.ncard < A.trans.ncard := by
  classical
  let tr' : Set (Q × RegularExpression α × Q) :=
    (A.trans \ {(p, r₁, q), (p, r₂, q)}) ∪ {(p, r₁ + r₂, q)}
  have htr'_fin : tr'.Finite := A.trans_finite.sdiff.union (Set.finite_singleton _)
  let A' : NFAreg Q α :=
    { states := A.states
      states_finite := A.states_finite
      init := A.init
      final := A.final
      init_subset := A.init_subset
      final_subset := A.final_subset
      trans := tr'
      trans_finite := htr'_fin
      trans_src_mem := by
        rintro a r b (⟨ht, _⟩ | h)
        · exact A.trans_src_mem ht
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
          exact h.1 ▸ A.trans_src_mem ht1
      trans_dst_mem := by
        rintro a r b (⟨ht, _⟩ | h)
        · exact A.trans_dst_mem ht
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
          exact h.2.2 ▸ A.trans_dst_mem ht1 }
  refine ⟨A', ⟨rfl, rfl, rfl, A.trans_src_mem ht1, A.trans_dst_mem ht1, ht1, ht2, rfl⟩, ?_⟩
  let e1 := (p, r₁, q)
  let e2 := (p, r₂, q)
  have he12 : e1 ≠ e2 := fun h ↦ hne (Prod.mk.inj (Prod.mk.inj h).2).1
  have hsub : {e1, e2} ⊆ A.trans := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ht1
    · exact ht2
  have hpair_card : ({e1, e2} : Set _).ncard = 2 := Set.ncard_pair he12
  have hdiff : (A.trans \ {e1, e2}).ncard + ({e1, e2} : Set _).ncard = A.trans.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub A.trans_finite
  have hunion : tr'.ncard ≤ (A.trans \ {e1, e2}).ncard + ({(p, r₁ + r₂, q)} : Set _).ncard :=
    Set.ncard_union_le _ _
  have hsing : ({(p, r₁ + r₂, q)} : Set _).ncard = 1 := Set.ncard_singleton _
  change tr'.ncard < A.trans.ncard
  omega

/-- Repeatedly join parallel edges until `NoParallel` holds. -/
theorem exists_conv_to_noParallel (A : NFAreg Q α) :
    ∃ A' : NFAreg Q α, Relation.ReflTransGen ConvStep A A' ∧
      A'.states = A.states ∧ A'.init = A.init ∧ A'.final = A.final ∧ A'.NoParallel := by
  classical
  have hrec : ∀ (n : ℕ) (B : NFAreg Q α), B.trans.ncard = n →
      ∃ B' : NFAreg Q α, Relation.ReflTransGen ConvStep B B' ∧
        B'.states = B.states ∧ B'.init = B.init ∧ B'.final = B.final ∧ B'.NoParallel := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hcard
      by_cases hnp : B.NoParallel
      · exact ⟨B, Relation.ReflTransGen.refl, rfl, rfl, rfl, hnp⟩
      · simp only [NFAreg.NoParallel, not_forall] at hnp
        obtain ⟨p, q, r₁, r₂, ht1, ht2, hne⟩ := hnp
        obtain ⟨B₁, hjoin, hlt⟩ := exists_joinStep_of_parallel ht1 ht2 hne
        obtain ⟨B', hsteps, hst, hinit, hfin, hnp'⟩ := ih B₁.trans.ncard (hcard ▸ hlt) B₁ rfl
        exact ⟨B', Relation.ReflTransGen.head (Or.inl ⟨p, q, r₁, r₂, hjoin⟩) hsteps,
          hst.trans hjoin.1, hinit.trans hjoin.2.1, hfin.trans hjoin.2.2.1, hnp'⟩
  exact hrec A.trans.ncard A rfl

/-- Construct an explicit `RemoveStep` eliminating a non-initial, non-final state `q` when
`A.NoParallel` holds. -/
private lemma exists_removeStep_of_noParallel {A : NFAreg Q α} (hnp : A.NoParallel)
    {q : Q} (hq : q ∈ A.states) (hni : q ∉ A.init) (hnf : q ∉ A.final) :
    ∃ A' : NFAreg Q α, RemoveStep A A' q := by
  classical
  let tr_keep := {e ∈ A.trans | e.1 ≠ q ∧ e.2.2 ≠ q}
  let tr_loop := {e | ∃ p p' r₁ r₂ r₃, e = (p, r₁ * r₂.star * r₃, p') ∧
      p ≠ q ∧ p' ≠ q ∧ (p, r₁, q) ∈ A.trans ∧ (q, r₂, q) ∈ A.trans ∧ (q, r₃, p') ∈ A.trans}
  let tr_noloop := {e | ∃ p p' r₁ r₃, e = (p, r₁ * r₃, p') ∧
      p ≠ q ∧ p' ≠ q ∧ (p, r₁, q) ∈ A.trans ∧ (∀ r₂, (q, r₂, q) ∉ A.trans) ∧
      (q, r₃, p') ∈ A.trans}
  have hkeep_fin : tr_keep.Finite := A.trans_finite.subset (fun _ h ↦ h.1)
  have hloop_fin : tr_loop.Finite := by
    have hsub : tr_loop ⊆
        (fun x : (Q × RegularExpression α × Q) ×
            ((Q × RegularExpression α × Q) × (Q × RegularExpression α × Q)) ↦
          (x.1.1, x.1.2.1 * x.2.1.2.1.star * x.2.2.2.1, x.2.2.2.2)) ''
        (A.trans ×ˢ (A.trans ×ˢ A.trans)) := by
      rintro e ⟨p, p', r₁, r₂, r₃, rfl, _, _, ht1, ht2, ht3⟩
      exact ⟨((p, r₁, q), ((q, r₂, q), (q, r₃, p'))), ⟨ht1, ht2, ht3⟩, rfl⟩
    exact ((A.trans_finite.prod (A.trans_finite.prod A.trans_finite)).image _).subset hsub
  have hnoloop_fin : tr_noloop.Finite := by
    have hsub : tr_noloop ⊆
        (fun x : (Q × RegularExpression α × Q) × (Q × RegularExpression α × Q) ↦
          (x.1.1, x.1.2.1 * x.2.2.1, x.2.2.2)) '' (A.trans ×ˢ A.trans) := by
      rintro e ⟨p, p', r₁, r₃, rfl, _, _, ht1, _, ht3⟩
      exact ⟨((p, r₁, q), (q, r₃, p')), ⟨ht1, ht3⟩, rfl⟩
    exact ((A.trans_finite.prod A.trans_finite).image _).subset hsub
  let A' : NFAreg Q α :=
    { states := A.states \ {q}
      states_finite := A.states_finite.sdiff
      init := A.init
      final := A.final
      init_subset := fun x hx ↦ ⟨A.init_subset hx, fun h ↦ hni (h ▸ hx)⟩
      final_subset := fun x hx ↦ ⟨A.final_subset hx, fun h ↦ hnf (h ▸ hx)⟩
      trans := tr_keep ∪ tr_loop ∪ tr_noloop
      trans_finite := (hkeep_fin.union hloop_fin).union hnoloop_fin
      trans_src_mem := by
        rintro p r p' ((⟨ht, hp, _⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heq, hp, _, ht1, _, _⟩) |
          ⟨p₁, p₂, r₁, r₃, heq, hp, _, ht1, _, _⟩)
        · exact ⟨A.trans_src_mem ht, hp⟩
        · simp only [Prod.mk.injEq] at heq
          exact ⟨heq.1 ▸ A.trans_src_mem ht1, heq.1 ▸ hp⟩
        · simp only [Prod.mk.injEq] at heq
          exact ⟨heq.1 ▸ A.trans_src_mem ht1, heq.1 ▸ hp⟩
      trans_dst_mem := by
        rintro p r p' ((⟨ht, _, hp'⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heq, _, hp', _, _, ht3⟩) |
          ⟨p₁, p₂, r₁, r₃, heq, _, hp', _, _, ht3⟩)
        · exact ⟨A.trans_dst_mem ht, hp'⟩
        · simp only [Prod.mk.injEq] at heq
          exact ⟨heq.2.2 ▸ A.trans_dst_mem ht3, heq.2.2 ▸ hp'⟩
        · simp only [Prod.mk.injEq] at heq
          exact ⟨heq.2.2 ▸ A.trans_dst_mem ht3, heq.2.2 ▸ hp'⟩ }
  exact ⟨A', hnp, hq, hni, hnf, rfl, rfl, rfl, rfl⟩

/-- **Lemma `lem:conversion:folklore` (part 3)** (`main.tex:448-450`): every `NFAreg` can be
converted via a finite sequence of `ConvStep`s into an equivalent `NFAreg` having only initial and
final states (and no parallel edges). -/
theorem exists_conv_to_init_final (A : NFAreg Q α) :
    ∃ A' : NFAreg Q α, Relation.ReflTransGen ConvStep A A' ∧
      A'.states ⊆ A'.init ∪ A'.final ∧ A'.NoParallel := by
  classical
  have hrec : ∀ (n : ℕ) (B : NFAreg Q α), B.states.ncard = n →
      ∃ B' : NFAreg Q α, Relation.ReflTransGen ConvStep B B' ∧
        B'.states ⊆ B'.init ∪ B'.final ∧ B'.NoParallel := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hcard
      obtain ⟨B₁, hsteps₁, hst₁, _, _, hnp₁⟩ := exists_conv_to_noParallel B
      by_cases hsub : B₁.states ⊆ B₁.init ∪ B₁.final
      · exact ⟨B₁, hsteps₁, hsub, hnp₁⟩
      · simp only [Set.subset_def, Set.mem_union, not_forall, not_or] at hsub
        obtain ⟨q, hq, hni, hnf⟩ := hsub
        obtain ⟨B₂, hrem⟩ := exists_removeStep_of_noParallel hnp₁ hq hni hnf
        have hlt : B₂.states.ncard < n := by
          rw [hrem.2.2.2.2.1, ← hcard, ← hst₁]
          have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hq)
            B₁.states_finite
          rw [Set.ncard_singleton] at hadd
          omega
        obtain ⟨B', hsteps₂, hsub', hnp'⟩ := ih B₂.states.ncard hlt B₂ rfl
        exact ⟨B', hsteps₁.trans (Relation.ReflTransGen.head (Or.inr ⟨q, hrem⟩) hsteps₂),
          hsub', hnp'⟩
  exact hrec A.states.ncard A rfl

/-! ### Preservation of Minimality, Goodness, and Simplicity (`main.tex:481-561`) -/

/-- **Lemma `lem:keep-minimal`** (`main.tex:481-497`): conversion steps preserve minimality. -/
theorem lemma_keep_minimal {A A' : NFAreg Q α} (hstep : ConvStep A A') (hmin : A.IsMinimal) :
    A'.IsMinimal := by
  obtain ⟨⟨qI, _, hinit⟩, ⟨qF, _, hfin, hqF_out⟩, hdist⟩ := hmin
  have hst_sub : A'.states ⊆ A.states := by
    rcases hstep with ⟨_, _, _, _, hj⟩ | ⟨_, hr⟩
    · rw [hj.1]
    · rw [hr.2.2.2.2.1]; exact Set.sdiff_subset
  have hinit' : A'.init = {qI} := by
    rcases hstep with ⟨_, _, _, _, hj⟩ | ⟨_, hr⟩
    · rw [hj.2.1, hinit]
    · rw [hr.2.2.2.2.2.1, hinit]
  have hfin' : A'.final = {qF} := by
    rcases hstep with ⟨_, _, _, _, hj⟩ | ⟨_, hr⟩
    · rw [hj.2.2.1, hfin]
    · rw [hr.2.2.2.2.2.2.1, hfin]
  have hqI_st' : qI ∈ A'.states := A'.init_subset (hinit'.symm ▸ Set.mem_singleton _)
  have hqF_st' : qF ∈ A'.states := A'.final_subset (hfin'.symm ▸ Set.mem_singleton _)
  refine ⟨⟨qI, hqI_st', hinit'⟩, ⟨qF, hqF_st', hfin', ?_⟩, ?_⟩
  · intro r q ht
    rcases hstep with ⟨p₀, q₀, r₁, r₂, hj⟩ | ⟨q₀, hr⟩
    · rw [hj.2.2.2.2.2.2.2] at ht
      rcases ht with ⟨htA, _⟩ | hnew
      · exact hqF_out r q htA
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hnew
        exact hqF_out r₁ q₀ (hnew.1 ▸ hj.2.2.2.2.2.1)
    · rw [hr.2.2.2.2.2.2.2] at ht
      rcases ht with (⟨htA, _, _⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heq, _, _, ht1, _, _⟩) |
        ⟨p₁, p₂, r₁, r₃, heq, _, _, ht1, _, _⟩
      · exact hqF_out r q htA
      · simp only [Prod.mk.injEq] at heq
        exact hqF_out r₁ q₀ (heq.1 ▸ ht1)
      · simp only [Prod.mk.injEq] at heq
        exact hqF_out r₁ q₀ (heq.1 ▸ ht1)
  · intro p hp q hq hpq
    rw [convStep_langFrom_eq hstep hp, convStep_langFrom_eq hstep hq]
    exact hdist p (hst_sub hp) q (hst_sub hq) hpq

private lemma kstar_zero_eq_one : ((0 : Language α)∗) = 1 := by
  ext x
  rw [Language.mem_kstar_iff_exists_nonempty, Language.mem_one]
  constructor
  · rintro ⟨S, rfl, hS⟩
    cases S with
    | nil => rfl
    | cons a ss => exact False.elim (hS a List.mem_cons_self).1
  · rintro rfl
    exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩

/-- **Lemma `lem:keep-goodness`** (`main.tex:499-541`): conversion steps preserve goodness. -/
theorem lemma_keep_goodness {A A' : NFAreg Q α} (hstep : ConvStep A A') (hgood : A.IsGood) :
    A'.IsGood := by
  have hmin' : A'.IsMinimal := lemma_keep_minimal hstep hgood.1
  obtain ⟨_, hpf, hnoeps, hdisj⟩ := hgood
  rcases hstep with ⟨p₀, q₀, r₁, r₂, hj⟩ | ⟨q₀, hr⟩
  · -- Case 1: `JoinStep`
    obtain ⟨hst, _, _, _, _, ht1, ht2, htr⟩ := hj
    have hout_eq : ∀ q ∈ A'.states, A'.outLang q = A.outLang q := by
      intro q _
      ext w
      constructor
      · intro hw
        obtain ⟨r, q', ht, hw⟩ := NFAreg.mem_outLang_iff.mp hw
        rw [htr] at ht
        rcases ht with ⟨htA, _⟩ | hnew
        · exact NFAreg.mem_outLang_iff.mpr ⟨r, q', htA, hw⟩
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hnew
          obtain ⟨hqeq, rfl, hq'eq⟩ := hnew
          rcases hw with hw1 | hw2
          · exact NFAreg.mem_outLang_iff.mpr ⟨r₁, q₀, hqeq ▸ ht1, hw1⟩
          · exact NFAreg.mem_outLang_iff.mpr ⟨r₂, q₀, hqeq ▸ ht2, hw2⟩
      · intro hw
        obtain ⟨r, q', ht, hw⟩ := NFAreg.mem_outLang_iff.mp hw
        by_cases h12 : (q, r, q') = (p₀, r₁, q₀) ∨ (q, r, q') = (p₀, r₂, q₀)
        · have hnew : (p₀, r₁ + r₂, q₀) ∈ A'.trans := by
            rw [htr]; exact Or.inr (Set.mem_singleton _)
          rcases h12 with h12 | h12
          · simp only [Prod.mk.injEq] at h12
            obtain ⟨hqeq, hreq, hq'eq⟩ := h12
            exact NFAreg.mem_outLang_iff.mpr ⟨r₁ + r₂, q₀, hqeq.symm ▸ hnew,
              Or.inl (hreq ▸ hw)⟩
          · simp only [Prod.mk.injEq] at h12
            obtain ⟨hqeq, hreq, hq'eq⟩ := h12
            exact NFAreg.mem_outLang_iff.mpr ⟨r₁ + r₂, q₀, hqeq.symm ▸ hnew,
              Or.inr (hreq ▸ hw)⟩
        · exact NFAreg.mem_outLang_iff.mpr ⟨r, q', htr.symm ▸ Or.inl ⟨ht, by simpa using h12⟩, hw⟩
    refine ⟨hmin', fun q hq ↦ hout_eq q hq ▸ hpf q (hst ▸ hq),
      fun q hq ↦ hout_eq q hq ▸ hnoeps q (hst ▸ hq), ?_⟩
    intro q ra qa rb qb hta htb hne w hwa hwb
    rw [htr] at hta htb
    rcases hta with ⟨htaA, hta_not⟩ | hta_new
    · rcases htb with ⟨htbA, _⟩ | htb_new
      · exact hdisj q ra qa rb qb htaA htbA hne w hwa hwb
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htb_new
        obtain ⟨hqeq, hreq, hqbeq⟩ := htb_new
        have hne1 : (ra, qa) ≠ (r₁, q₀) := fun h ↦ by
          have : (q, ra, qa) = (p₀, r₁, q₀) := by simp [hqeq, Prod.mk.inj h]
          exact hta_not (Or.inl this)
        have hne2 : (ra, qa) ≠ (r₂, q₀) := fun h ↦ by
          have : (q, ra, qa) = (p₀, r₂, q₀) := by simp [hqeq, Prod.mk.inj h]
          exact hta_not (Or.inr this)
        rw [hreq] at hwb
        rcases hwb with hwb1 | hwb2
        · exact hdisj q ra qa r₁ q₀ htaA (hqeq.symm ▸ ht1) hne1 w hwa hwb1
        · exact hdisj q ra qa r₂ q₀ htaA (hqeq.symm ▸ ht2) hne2 w hwa hwb2
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hta_new
      obtain ⟨hqeq, hreq, hqaeq⟩ := hta_new
      rcases htb with ⟨htbA, htb_not⟩ | htb_new
      · have hne1 : (r₁, q₀) ≠ (rb, qb) := fun h ↦ by
          have : (q, rb, qb) = (p₀, r₁, q₀) := by simp [hqeq, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
          exact htb_not (Or.inl this)
        have hne2 : (r₂, q₀) ≠ (rb, qb) := fun h ↦ by
          have : (q, rb, qb) = (p₀, r₂, q₀) := by simp [hqeq, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
          exact htb_not (Or.inr this)
        rw [hreq] at hwa
        rcases hwa with hwa1 | hwa2
        · exact hdisj q r₁ q₀ rb qb (hqeq.symm ▸ ht1) htbA hne1 w hwa1 hwb
        · exact hdisj q r₂ q₀ rb qb (hqeq.symm ▸ ht2) htbA hne2 w hwa2 hwb
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htb_new
        obtain ⟨_, hrbeq, hqbeq⟩ := htb_new
        exact hne (Prod.ext (hreq.trans hrbeq.symm) (hqaeq.trans hqbeq.symm))
  · -- Case 2: `RemoveStep`
    obtain ⟨hnop, hq₀_st, _, _, hst, _, _, htr⟩ := hr
    have hnoeps' : ∀ p ∈ A'.states, [] ∉ A'.outLang p := by
      intro p hp hnil
      obtain ⟨r, p', ht, hnil⟩ := NFAreg.mem_outLang_iff.mp hnil
      have hpA : p ∈ A.states := (hst ▸ hp).1
      rw [htr] at ht
      rcases ht with (⟨htA, _, _⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heq, _, _, _, _, ht3⟩) |
        ⟨p₁, p₂, r₁, r₃, heq, _, _, _, _, ht3⟩
      · exact hnoeps p hpA (NFAreg.mem_outLang_iff.mpr ⟨r, p', htA, hnil⟩)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨_, hreq, _⟩ := heq
        rw [hreq] at hnil
        obtain ⟨u12, _, u3, hu3, hcat⟩ := Language.mem_mul.mp hnil
        have hu3_nil : u3 = [] := (List.append_eq_nil_iff.mp hcat).2
        exact hnoeps q₀ hq₀_st (NFAreg.mem_outLang_iff.mpr ⟨r₃, p₂, ht3, hu3_nil ▸ hu3⟩)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨_, hreq, _⟩ := heq
        rw [hreq] at hnil
        obtain ⟨u1, _, u3, hu3, hcat⟩ := Language.mem_mul.mp hnil
        have hu3_nil : u3 = [] := (List.append_eq_nil_iff.mp hcat).2
        exact hnoeps q₀ hq₀_st (NFAreg.mem_outLang_iff.mpr ⟨r₃, p₂, ht3, hu3_nil ▸ hu3⟩)
    have hkey : ∀ {p ra pa rb pb} {u v : List α},
        (p, ra, pa) ∈ A'.trans → (p, rb, pb) ∈ A'.trans →
        u ∈ ra.matches' → v ∈ rb.matches' → u <+: v →
        (ra, pa) = (rb, pb) ∧ u = v := by
      intro p ra pa rb pb u v hta htb hu hv huv
      have hpA : p ∈ A.states := (hst ▸ A'.trans_src_mem hta).1
      rw [htr] at hta htb
      have h_old_vs_new : ∀ {p₀ : Q} {r₀e r₁e : RegularExpression α} {L_tail : Language α}
          {w_old w_new : List α},
          (p, r₀e, p₀) ∈ A.trans → p₀ ≠ q₀ → (p, r₁e, q₀) ∈ A.trans →
          w_old ∈ r₀e.matches' → w_new ∈ r₁e.matches' * L_tail →
          ¬ (w_old <+: w_new) ∧ ¬ (w_new <+: w_old) := by
        intro p₀ r₀e r₁e L_tail w_old w_new ht0 hp0 ht1 hw0 hwnew
        obtain ⟨a, ha, b, _, rfl⟩ := Language.mem_mul.mp hwnew
        have hne : (r₀e, p₀) ≠ (r₁e, q₀) := fun h ↦ hp0 (Prod.mk.inj h).2
        have hd := hdisj p r₀e p₀ r₁e q₀ ht0 ht1 hne
        have hmem0 : w_old ∈ A.outLang p := NFAreg.mem_outLang_iff.mpr ⟨r₀e, p₀, ht0, hw0⟩
        have hmema : a ∈ A.outLang p := NFAreg.mem_outLang_iff.mpr ⟨r₁e, q₀, ht1, ha⟩
        constructor
        · intro hpref
          obtain ⟨t, ht⟩ := hpref
          rcases List.append_eq_append_iff.mp ht with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
          · have heq := hpf p hpA w_old hmem0 a hmema ⟨s, hs.symm⟩
            exact hd w_old hw0 (heq ▸ ha)
          · have heq := hpf p hpA a hmema w_old hmem0 ⟨s, hs.symm⟩
            exact hd w_old hw0 (heq.symm ▸ ha)
        · intro hpref
          have hpref' : a <+: w_old := (List.prefix_append a b).trans hpref
          have heq := hpf p hpA a hmema w_old hmem0 hpref'
          exact hd w_old hw0 (heq.symm ▸ ha)
      have h_new_vs_new : ∀ {r₁ r₃ r₃' : RegularExpression α} {p₁ p₂ : Q} {L₂ : Language α}
          {u v : List α},
          (p, r₁, q₀) ∈ A.trans → (q₀, r₃, p₁) ∈ A.trans → (q₀, r₃', p₂) ∈ A.trans →
          p₁ ≠ q₀ → p₂ ≠ q₀ →
          (L₂ = 0 ∨ ∃ r₂, (q₀, r₂, q₀) ∈ A.trans ∧ L₂ = r₂.matches') →
          u ∈ r₁.matches' * (L₂∗ * r₃.matches') →
          v ∈ r₁.matches' * (L₂∗ * r₃'.matches') →
          u <+: v → p₁ = p₂ ∧ r₃ = r₃' ∧ u = v := by
        intro r₁ r₃ r₃' p₁ p₂ L₂ u v ht1 ht3 ht3' hp1 hp2 hL2 hu hv huv
        obtain ⟨u₁, hu₁, u₂₃, hu₂₃, rfl⟩ := Language.mem_mul.mp hu
        obtain ⟨v₁, hv₁, v₂₃, hv₂₃, rfl⟩ := Language.mem_mul.mp hv
        have hu1_eq : u₁ = v₁ := by
          obtain ⟨t, ht⟩ := huv
          have ht' : u₁ ++ (u₂₃ ++ t) = v₁ ++ v₂₃ := by simpa [List.append_assoc] using ht
          have hm1 : u₁ ∈ A.outLang p := NFAreg.mem_outLang_iff.mpr ⟨r₁, q₀, ht1, hu₁⟩
          have hm2 : v₁ ∈ A.outLang p := NFAreg.mem_outLang_iff.mpr ⟨r₁, q₀, ht1, hv₁⟩
          rcases List.append_eq_append_iff.mp ht' with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
          · exact hpf p hpA u₁ hm1 v₁ hm2 ⟨s, hs.symm⟩
          · exact (hpf p hpA v₁ hm2 u₁ hm1 ⟨s, hs.symm⟩).symm
        subst hu1_eq
        have huv' : u₂₃ <+: v₂₃ := by
          obtain ⟨t, ht⟩ := huv
          exact ⟨t, by simpa [List.append_assoc] using ht⟩
        have hpf_sum : IsPrefixFree (L₂ + r₃.matches' + r₃'.matches') := by
          refine (hpf q₀ hq₀_st).anti ?_
          intro x hx
          rcases hx with (hx | hx) | hx
          · rcases hL2 with rfl | ⟨r₂, ht2, rfl⟩
            · exact False.elim hx
            · exact NFAreg.mem_outLang_iff.mpr ⟨r₂, q₀, ht2, hx⟩
          · exact NFAreg.mem_outLang_iff.mpr ⟨r₃, p₁, ht3, hx⟩
          · exact NFAreg.mem_outLang_iff.mpr ⟨r₃', p₂, ht3', hx⟩
        have hd_loop3 : ∀ x, x ∈ L₂ → x ∈ r₃.matches' → False := by
          intro x hx1 hx2
          rcases hL2 with rfl | ⟨r₂, ht2, rfl⟩
          · exact hx1
          · exact hdisj q₀ r₂ q₀ r₃ p₁ ht2 ht3 (fun h ↦ hp1 (Prod.mk.inj h).2.symm) x hx1 hx2
        have hd_loop3' : ∀ x, x ∈ L₂ → x ∈ r₃'.matches' → False := by
          intro x hx1 hx2
          rcases hL2 with rfl | ⟨r₂, ht2, rfl⟩
          · exact hx1
          · exact hdisj q₀ r₂ q₀ r₃' p₂ ht2 ht3' (fun h ↦ hp2 (Prod.mk.inj h).2.symm) x hx1 hx2
        by_cases hp12 : p₁ = p₂
        · subst hp12
          obtain rfl : r₃ = r₃' := hnop q₀ p₁ r₃ r₃' ht3 ht3'
          have hpf_k := isPrefixFree_kstar_mul
            ((hpf q₀ hq₀_st).anti (by
              intro x hx
              rcases hx with hx | hx
              · rcases hL2 with rfl | ⟨r₂, ht2, rfl⟩
                · exact False.elim hx
                · exact NFAreg.mem_outLang_iff.mpr ⟨r₂, q₀, ht2, hx⟩
              · exact NFAreg.mem_outLang_iff.mpr ⟨r₃, p₁, ht3, hx⟩)) hd_loop3
          exact ⟨rfl, rfl, by rw [hpf_k u₂₃ hu₂₃ v₂₃ hv₂₃ huv']⟩
        · have hd33' : ∀ x, x ∈ r₃.matches' → x ∈ r₃'.matches' → False :=
            hdisj q₀ r₃ p₁ r₃' p₂ ht3 ht3' (fun h ↦ hp12 (Prod.mk.inj h).2)
          exact False.elim
            (kstar_mul_incomparable_of_disjoint hpf_sum hd_loop3 hd_loop3' hd33' hu₂₃ hv₂₃ huv')
      rcases hta with (⟨htaA, _, hpa_ne⟩ |
          ⟨p₁, p₂, r₁, r₂, r₃, heqa, _, hpa_ne, ht1a, ht2a, ht3a⟩) |
        ⟨p₁, p₂, r₁, r₃, heqa, _, hpa_ne, ht1a, hnoa, ht3a⟩
      · rcases htb with (⟨htbA, _, _⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heqb, _, _, ht1b, _, _⟩) |
          ⟨p₁, p₂, r₁, r₃, heqb, _, _, ht1b, _, _⟩
        · have hmemu : u ∈ A.outLang p := NFAreg.mem_outLang_iff.mpr ⟨ra, pa, htaA, hu⟩
          have hmemv : v ∈ A.outLang p := NFAreg.mem_outLang_iff.mpr ⟨rb, pb, htbA, hv⟩
          have huv_eq : u = v := hpf p hpA u hmemu v hmemv huv
          by_cases hne : (ra, pa) = (rb, pb)
          · exact ⟨hne, huv_eq⟩
          · exact False.elim (hdisj p ra pa rb pb htaA htbA hne u hu (huv_eq ▸ hv))
        · simp only [Prod.mk.injEq] at heqb
          obtain ⟨hpeq, hrbeq, _⟩ := heqb
          have hv' : v ∈ r₁.matches' * (r₂.matches'∗ * r₃.matches') := by
            rw [hrbeq] at hv
            simpa [RegularExpression.matches'_mul, mul_assoc] using hv
          exact False.elim ((h_old_vs_new htaA hpa_ne (hpeq.symm ▸ ht1b) hu hv').1 huv)
        · simp only [Prod.mk.injEq] at heqb
          obtain ⟨hpeq, hrbeq, _⟩ := heqb
          rw [hrbeq] at hv
          exact False.elim ((h_old_vs_new htaA hpa_ne (hpeq.symm ▸ ht1b) hu hv).1 huv)
      · simp only [Prod.mk.injEq] at heqa
        obtain ⟨hpeqa, hraeq, hpaeq⟩ := heqa
        have hu' : u ∈ r₁.matches' * (r₂.matches'∗ * r₃.matches') := by
          rw [hraeq] at hu
          simpa [RegularExpression.matches'_mul, mul_assoc] using hu
        rcases htb with (⟨htbA, _, hpb_ne⟩ |
            ⟨p₁', p₂', r₁', r₂', r₃', heqb, _, hpb_ne, ht1b, ht2b, ht3b⟩) |
          ⟨_, _, _, _, _, _, _, _, hnob, _⟩
        · exact False.elim ((h_old_vs_new htbA hpb_ne (hpeqa.symm ▸ ht1a) hv hu').2 huv)
        · simp only [Prod.mk.injEq] at heqb
          obtain ⟨hpeqb, hrbeq, hpbeq⟩ := heqb
          have hr1_eq : r₁' = r₁ := hnop p q₀ r₁' r₁ (hpeqb.symm ▸ ht1b) (hpeqa.symm ▸ ht1a)
          have hr2_eq : r₂' = r₂ := hnop q₀ q₀ r₂' r₂ ht2b ht2a
          have hv' : v ∈ r₁.matches' * (r₂.matches'∗ * r₃'.matches') := by
            rw [hrbeq, hr1_eq, hr2_eq] at hv
            simpa [RegularExpression.matches'_mul, mul_assoc] using hv
          obtain ⟨hp2_eq, hr3_eq, heq⟩ :=
            h_new_vs_new (hpeqa.symm ▸ ht1a) ht3a ht3b hpa_ne hpb_ne
              (Or.inr ⟨r₂, ht2a, rfl⟩) hu' hv' huv
          exact ⟨Prod.ext (by rw [hraeq, hrbeq, hr1_eq, hr2_eq, hr3_eq])
            (by rw [hpaeq, hpbeq, hp2_eq]), heq⟩
        · exact False.elim (hnob r₂ ht2a)
      · simp only [Prod.mk.injEq] at heqa
        obtain ⟨hpeqa, hraeq, hpaeq⟩ := heqa
        have hu' : u ∈ r₁.matches' * ((0 : Language α)∗ * r₃.matches') := by
          rw [hraeq] at hu
          simpa [kstar_zero_eq_one, one_mul] using hu
        rcases htb with (⟨htbA, _, hpb_ne⟩ | ⟨_, _, _, r₂', _, _, _, _, _, ht2b, _⟩) |
          ⟨p₁', p₂', r₁', r₃', heqb, _, hpb_ne, ht1b, _, ht3b⟩
        · rw [hraeq] at hu
          exact False.elim ((h_old_vs_new htbA hpb_ne (hpeqa.symm ▸ ht1a) hv hu).2 huv)
        · exact False.elim (hnoa r₂' ht2b)
        · simp only [Prod.mk.injEq] at heqb
          obtain ⟨hpeqb, hrbeq, hpbeq⟩ := heqb
          have hr1_eq : r₁' = r₁ := hnop p q₀ r₁' r₁ (hpeqb.symm ▸ ht1b) (hpeqa.symm ▸ ht1a)
          have hv' : v ∈ r₁.matches' * ((0 : Language α)∗ * r₃'.matches') := by
            rw [hrbeq, hr1_eq] at hv
            simpa [kstar_zero_eq_one, one_mul] using hv
          obtain ⟨hp2_eq, hr3_eq, heq⟩ :=
            h_new_vs_new (hpeqa.symm ▸ ht1a) ht3a ht3b hpa_ne hpb_ne (Or.inl rfl) hu' hv' huv
          exact ⟨Prod.ext (by rw [hraeq, hrbeq, hr1_eq, hr3_eq])
            (by rw [hpaeq, hpbeq, hp2_eq]), heq⟩
    refine ⟨hmin', ?_, hnoeps', ?_⟩
    · intro p _ x hx y hy hxy
      obtain ⟨ra, pa, hta, hx⟩ := NFAreg.mem_outLang_iff.mp hx
      obtain ⟨rb, pb, htb, hy⟩ := NFAreg.mem_outLang_iff.mp hy
      exact (hkey hta htb hx hy hxy).2
    · intro p ra pa rb pb hta htb hne u hu hv
      exact hne (hkey hta htb hu hv (List.prefix_refl u)).1

/-- **Lemma `lem:keep-simple`** (`main.tex:543-561`): if `w` is almost periodic and `A` is good
and simple w.r.t. `w`, then after any conversion step `A'`, `A'` is good and simple w.r.t. `w`. -/
theorem lemma_keep_simple {A A' : NFAreg Q α} {w : ωSequence α}
    (hw : IsAlmostPeriodic w) (hstep : ConvStep A A') (hgood : A.IsGood) (hsimp : A.IsSimple w) :
    A'.IsGood ∧ A'.IsSimple w := by
  refine ⟨lemma_keep_goodness hstep hgood, ?_⟩
  rcases hstep with ⟨p₀, q₀, r₁, r₂, hj⟩ | ⟨q₀, hr⟩
  · intro p r q ht
    rw [hj.2.2.2.2.2.2.2] at ht
    rcases ht with ⟨htA, _⟩ | hnew
    · exact hsimp p r q htA
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hnew
      obtain ⟨hpeq, hreq, hqeq⟩ := hnew
      subst hreq
      have h1 := hsimp p₀ r₁ q₀ hj.2.2.2.2.2.1
      have h2 := hsimp p₀ r₂ q₀ hj.2.2.2.2.2.2.1
      have hsub : ((r₁ + r₂).matches' ⊓ factors w : Set (List α)) ⊆
          (r₁.matches' ⊓ factors w : Set (List α)) ∪ (r₂.matches' ⊓ factors w : Set (List α)) := by
        rintro x ⟨hx1 | hx2, hfac⟩
        · exact Or.inl ⟨hx1, hfac⟩
        · exact Or.inr ⟨hx2, hfac⟩
      exact (h1.union h2).subset hsub
  · obtain ⟨_, hq₀_st, _, _, _, _, _, htr⟩ := hr
    obtain ⟨_, hpf, _, hdisj⟩ := hgood
    intro p r q ht
    rw [htr] at ht
    rcases ht with (⟨htA, _, _⟩ | ⟨p₁, p₂, r₁, r₂, r₃, heq, _, hp2_ne, ht1, ht2, ht3⟩) |
      ⟨p₁, p₂, r₁, r₃, heq, _, _, ht1, _, ht3⟩
    · exact hsimp p r q htA
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨hpeq, hreq, hqeq⟩ := heq
      subst hreq
      have h1_fin : Set.Finite (r₁.matches' ⊓ factors w) := hsimp p₁ r₁ q₀ ht1
      have h2_fin : Set.Finite (r₂.matches' ⊓ factors w) := hsimp q₀ r₂ q₀ ht2
      have h3_fin : Set.Finite (r₃.matches' ⊓ factors w) := hsimp q₀ r₃ p₂ ht3
      have hpf23 : IsPrefixFree (r₂.matches' + r₃.matches') := by
        refine (hpf q₀ hq₀_st).anti ?_
        rintro x (hx | hx)
        · exact NFAreg.mem_outLang_iff.mpr ⟨r₂, q₀, ht2, hx⟩
        · exact NFAreg.mem_outLang_iff.mpr ⟨r₃, p₂, ht3, hx⟩
      have hd23 : ∀ x, x ∈ r₂.matches' → x ∈ r₃.matches' → False :=
        hdisj q₀ r₂ q₀ r₃ p₂ ht2 ht3 (fun h ↦ hp2_ne (Prod.mk.inj h).2.symm)
      have hpf_k : IsPrefixFree ((r₂.matches' ⊓ factors w)∗ * (r₃.matches' ⊓ factors w)) := by
        refine (isPrefixFree_kstar_mul hpf23 hd23).anti ?_
        intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hx
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp ha
        exact Language.mem_mul.mpr ⟨S.flatten,
          Language.mem_kstar.mpr ⟨S, rfl, fun y hy ↦ (hS y hy).1⟩, b, hb.1, rfl⟩
      have h23_fin : Set.Finite (r₂.matches'∗ * r₃.matches' ⊓ factors w) := by
        have hEq := kstar_mul_inter_factors r₂.matches' r₃.matches' w
        change Set.Finite ((r₂.matches'∗ * r₃.matches' ⊓ factors w : Language α) : Set (List α))
        rw [← hEq]
        exact lemma_fac_finite hw h2_fin h3_fin hpf_k
      have hsub : ((r₁ * r₂.star * r₃).matches' ⊓ factors w : Set (List α)) ⊆
          (fun xy : List α × List α ↦ xy.1 ++ xy.2) ''
            ((r₁.matches' ⊓ factors w : Set (List α)) ×ˢ
              (r₂.matches'∗ * r₃.matches' ⊓ factors w : Set (List α))) := by
        rintro x ⟨hx, hfac⟩
        have hx' : x ∈ r₁.matches' * (r₂.matches'∗ * r₃.matches') := by
          change x ∈ (r₁.matches' * r₂.matches'∗) * r₃.matches' at hx
          rwa [mul_assoc] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hx'
        exact ⟨(u, v), ⟨⟨hu, factors_of_infix hfac ⟨[], v, by simp⟩⟩,
          ⟨hv, factors_of_infix hfac ⟨u, [], by simp⟩⟩⟩, rfl⟩
      exact ((h1_fin.prod h23_fin).image _).subset hsub
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨_, hreq, _⟩ := heq
      subst hreq
      have h1_fin : Set.Finite (r₁.matches' ⊓ factors w) := hsimp p₁ r₁ q₀ ht1
      have h3_fin : Set.Finite (r₃.matches' ⊓ factors w) := hsimp q₀ r₃ p₂ ht3
      have hsub : ((r₁ * r₃).matches' ⊓ factors w : Set (List α)) ⊆
          (fun xy : List α × List α ↦ xy.1 ++ xy.2) ''
            ((r₁.matches' ⊓ factors w : Set (List α)) ×ˢ
              (r₃.matches' ⊓ factors w : Set (List α))) := by
        rintro x ⟨hx, hfac⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hx
        exact ⟨(u, v), ⟨⟨hu, factors_of_infix hfac ⟨[], v, by simp⟩⟩,
          ⟨hv, factors_of_infix hfac ⟨u, [], by simp⟩⟩⟩, rfl⟩
      exact ((h1_fin.prod h3_fin).image _).subset hsub

end Papers.arxiv_2607_08181
