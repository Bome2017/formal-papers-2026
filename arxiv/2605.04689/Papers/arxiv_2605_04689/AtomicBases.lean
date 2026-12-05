module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.TFAE

import Mathlib.Data.Finset.Card

/-!
# Atomic Rules, Bases, and Derivability in Base-Extension Semantics

This module formalizes atomic deductive rules `AtomicRule`, bases `Base`, atomic derivability
`Base.Derives` (and its finite-context equivalent `Base.DerivesFin`), the consequence-relation laws,
monotonicity under base extension, and the atomic deduction theorem from Section 2 of
`main.tex` (`arXiv:2605.04689`), inside
`Papers.«arxiv-2605.04689».BaseExtension`.

## Main declarations

- `BaseExtension.AtomicRule`, `BaseExtension.AtomicRule.ax`, `BaseExtension.AtomicRule.ofPair`,
  `BaseExtension.AtomicRule.disjElim`: atomic rules $((P_1 \Rightarrow a_1), \dots,
  (P_n \Rightarrow a_n) \Rightarrow b)$ over an arbitrary atom carrier `At : Type u`.
- `BaseExtension.Base`, `BaseExtension.Base.axiomRules`: bases of atomic rules and pure-axiom
  extensions $\{(\Rightarrow p) \mid p \in P\}$.
- `BaseExtension.Base.Derives`, `BaseExtension.Base.DerivesFin`,
  `BaseExtension.Base.derives_iff_exists_finset_subset`: inductive atomic consequence relation
  $\vdash_{\base{B}}$ and its equivalence with finite-context derivability.
- `BaseExtension.Base.derives_self`, `BaseExtension.Base.derives_cut`,
  `BaseExtension.Base.derives_mono_set`, `BaseExtension.Base.derives_mono_base`: consequence laws
  and base monotonicity.
- `BaseExtension.Base.derives_union_iff_forall_extension`,
  `BaseExtension.Base.derives_union_iff_union_axiomRules`,
  `BaseExtension.Base.derives_deduction_tfae`: atomic deduction theorem.

## Source correspondence

- `main.tex` (`\label{sec:PtSbasics}`):
  - Atomic rule schema & `(Ref)`/`(App)` rules: `BaseExtension.AtomicRule`,
    `BaseExtension.Base`, `BaseExtension.Base.Derives`, `BaseExtension.Base.DerivesFin`,
    `BaseExtension.Base.derives_iff_exists_finset_subset`.
  - `\label{lem:derives-is-consequence}`: `BaseExtension.Base.derives_self`,
    `BaseExtension.Base.derives_cut`, `BaseExtension.Base.derives_mono_set`.
  - Illustrative rule examples: `BaseExtension.Base.derives_of_ax_mem`,
    `BaseExtension.Base.derives_of_ofPair_mem`, `BaseExtension.Base.derives_of_disjElim_mem`,
    `BaseExtension.Base.derives_of_rule_mem`.
  - `\label{lemm:derives-monotonic-in-base}`: `BaseExtension.Base.derives_mono_base`.
  - `\label{lem:derives-deduction}`:
    `BaseExtension.Base.derives_union_iff_forall_extension`,
    `BaseExtension.Base.derives_union_iff_union_axiomRules`,
    `BaseExtension.Base.derives_deduction_tfae`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_04689

namespace BaseExtension

section AtomicRuleSection

variable {At : Type u}

/-- An atomic rule $((P_1 \Rightarrow a_1), \dots, (P_n \Rightarrow a_n) \Rightarrow b)$
over an atom type `At`, where each premise consists of a finite discharge set `P_i` and an
atom `a_i`, and `conclusion` is `b`. -/
@[ext]
structure AtomicRule (At : Type u) : Type u where
  /-- The list of conditional atomic premises `(P_i, a_i)`. -/
  premises : List (Finset At × At)
  /-- The conclusion atom `b`. -/
  conclusion : At

/-- Unconditional atomic rule $(\Rightarrow b)$ asserting `b`. -/
def AtomicRule.ax (b : At) : AtomicRule At := ⟨[], b⟩

/-- Definitional unfolding of `AtomicRule.ax`. -/
lemma AtomicRule.ax_def (b : At) : AtomicRule.ax b = ⟨[], b⟩ := rfl

@[simp, grind =] lemma AtomicRule.premises_ax (b : At) :
    (AtomicRule.ax b).premises = [] := rfl

@[simp, grind =] lemma AtomicRule.conclusion_ax (b : At) :
    (AtomicRule.ax b).conclusion = b := rfl

/-- Two-premise unconditional rule $((\Rightarrow a_1), (\Rightarrow a_2) \Rightarrow b)$. -/
def AtomicRule.ofPair (a₁ a₂ b : At) : AtomicRule At := ⟨[(∅, a₁), (∅, a₂)], b⟩

/-- Definitional unfolding of `AtomicRule.ofPair`. -/
lemma AtomicRule.ofPair_def (a₁ a₂ b : At) :
    AtomicRule.ofPair a₁ a₂ b = ⟨[(∅, a₁), (∅, a₂)], b⟩ := rfl

@[simp, grind =] lemma AtomicRule.premises_ofPair (a₁ a₂ b : At) :
    (AtomicRule.ofPair a₁ a₂ b).premises = [(∅, a₁), (∅, a₂)] := rfl

@[simp, grind =] lemma AtomicRule.conclusion_ofPair (a₁ a₂ b : At) :
    (AtomicRule.ofPair a₁ a₂ b).conclusion = b := rfl

/-- Atomic disjunction-elimination rule
$((\Rightarrow a), (b_1 \Rightarrow c), (b_2 \Rightarrow c) \Rightarrow c)$. -/
def AtomicRule.disjElim (a b₁ b₂ c : At) : AtomicRule At :=
  ⟨[(∅, a), ({b₁}, c), ({b₂}, c)], c⟩

/-- Definitional unfolding of `AtomicRule.disjElim`. -/
lemma AtomicRule.disjElim_def (a b₁ b₂ c : At) :
    AtomicRule.disjElim a b₁ b₂ c = ⟨[(∅, a), ({b₁}, c), ({b₂}, c)], c⟩ := rfl

@[simp, grind =] lemma AtomicRule.premises_disjElim (a b₁ b₂ c : At) :
    (AtomicRule.disjElim a b₁ b₂ c).premises = [(∅, a), ({b₁}, c), ({b₂}, c)] := rfl

@[simp, grind =] lemma AtomicRule.conclusion_disjElim (a b₁ b₂ c : At) :
    (AtomicRule.disjElim a b₁ b₂ c).conclusion = c := rfl

end AtomicRuleSection

/-- A base over `At` is a set of atomic rules. -/
abbrev Base (At : Type u) : Type u := Set (AtomicRule At)

namespace Base

section Derivability

variable {At : Type u}

/-- The pure-axiom base $\{(\Rightarrow p) \mid p \in P\}$ generated by a set of atoms `P`. -/
def axiomRules (P : Set At) : Base At := { r | ∃ p ∈ P, r = AtomicRule.ax p }

/-- Definitional unfolding of `Base.axiomRules`. -/
lemma axiomRules_def (P : Set At) :
    axiomRules P = { r | ∃ p ∈ P, r = AtomicRule.ax p } := rfl

/-- Characterization of membership in `Base.axiomRules P`. -/
@[simp, grind =] lemma mem_axiomRules_iff {P : Set At} {r : AtomicRule At} :
    r ∈ axiomRules P ↔ ∃ p ∈ P, r = AtomicRule.ax p := Iff.rfl

/-- `AtomicRule.ax p` belongs to `Base.axiomRules P` iff `p ∈ P`. -/
lemma ax_mem_axiomRules_iff {P : Set At} {p : At} :
    AtomicRule.ax p ∈ axiomRules P ↔ p ∈ P := by
  refine ⟨?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
  rintro ⟨q, hq, hEq⟩
  have hc : p = q := congrArg AtomicRule.conclusion hEq
  exact hc ▸ hq

/-- Atomic derivability $Q \vdash_{\base{B}} a$ defined inductively by `(Ref)` and `(App)`. -/
inductive Derives (B : Base At) : Set At → At → Prop where
  /-- Reflexivity rule `(Ref)`: every atom in `Q` is derivable from `Q`. -/
  | ref {Q : Set At} {a : At} : a ∈ Q → Derives B Q a
  /-- Application rule `(App)`: applying a rule `r ∈ B` to `Q`. -/
  | app {Q : Set At} {r : AtomicRule At} :
      r ∈ B → (∀ p ∈ r.premises, Derives B (Q ∪ (p.1 : Set At)) p.2) → Derives B Q r.conclusion

/-- Finite-context atomic derivability $Q \vdash_{\base{B}} a$ for `Q : Finset At`. -/
inductive DerivesFin [DecidableEq At] (B : Base At) : Finset At → At → Prop where
  /-- Reflexivity rule `(Ref)` on finite sets. -/
  | ref {Q : Finset At} {a : At} : a ∈ Q → DerivesFin B Q a
  /-- Application rule `(App)` on finite sets. -/
  | app {Q : Finset At} {r : AtomicRule At} :
      r ∈ B → (∀ p ∈ r.premises, DerivesFin B (Q ∪ p.1) p.2) → DerivesFin B Q r.conclusion

/-- Reflexivity on singleton sets: $a \vdash_{\base{B}} a$. -/
theorem derives_self (B : Base At) (a : At) : B.Derives {a} a :=
  Derives.ref (Set.mem_singleton a)

/-- Set monotonicity (weakening): if $P \subseteq Q$ and $P \vdash_{\base{B}} a$, then
$Q \vdash_{\base{B}} a$. -/
theorem derives_mono_set {B : Base At} {P Q : Set At} {a : At}
    (hPQ : P ⊆ Q) (h : B.Derives P a) : B.Derives Q a := by
  induction h generalizing Q with
  | ref ha => exact Derives.ref (hPQ ha)
  | app hr _ ih =>
    exact Derives.app hr fun p hp ↦ ih p hp (Set.union_subset_union_left _ hPQ)

/-- Atomic cut: if $P \vdash_{\base{B}} a$ and $a, Q \vdash_{\base{B}} b$, then
$P, Q \vdash_{\base{B}} b$. -/
theorem derives_cut {B : Base At} {P Q : Set At} {a b : At}
    (ha : B.Derives P a) (hb : B.Derives (insert a Q) b) : B.Derives (P ∪ Q) b := by
  suffices key : ∀ {R : Set At} {c : At}, B.Derives R c →
      ∀ {Q' : Set At}, R ⊆ insert a Q' → B.Derives (P ∪ Q') c from
    key hb Set.Subset.rfl
  intro R c hR
  induction hR with
  | @ref R' c hc =>
    intro Q' hsub
    rcases Set.mem_insert_iff.mp (hsub hc) with rfl | hcQ
    · exact derives_mono_set Set.subset_union_left ha
    · exact Derives.ref (Set.mem_union_right P hcQ)
  | @app R' r hr _ ih =>
    intro Q' hsub
    refine Derives.app hr fun p hp ↦ ?_
    have hsub' : R' ∪ (p.1 : Set At) ⊆ insert a (Q' ∪ (p.1 : Set At)) := by
      intro x hx
      rcases hx with hxR | hxp
      · rcases Set.mem_insert_iff.mp (hsub hxR) with hxa | hxQ
        · exact hxa ▸ Set.mem_insert x _
        · exact Set.mem_insert_of_mem a (Set.mem_union_left _ hxQ)
      · exact Set.mem_insert_of_mem a (Set.mem_union_right _ hxp)
    have hstep := ih p hp hsub'
    have heq : P ∪ (Q' ∪ (p.1 : Set At)) = (P ∪ Q') ∪ (p.1 : Set At) :=
      (Set.union_assoc P Q' (p.1 : Set At)).symm
    exact heq ▸ hstep

/-- Base monotonicity: if $\base{A} \subseteq \base{B}$ and $P \vdash_{\base{A}} a$, then
$P \vdash_{\base{B}} a$. -/
theorem derives_mono_base {A B : Base At} {P : Set At} {a : At}
    (hAB : A ⊆ B) (h : A.Derives P a) : B.Derives P a := by
  induction h with
  | ref ha => exact Derives.ref ha
  | app hr _ ih => exact Derives.app (hAB hr) ih

/-- An unconditional rule $(\Rightarrow b) \in \base{B}$ derives $b$ from any premise set $Q$. -/
theorem derives_of_ax_mem {B : Base At} {Q : Set At} {b : At}
    (h : AtomicRule.ax b ∈ B) : B.Derives Q b :=
  AtomicRule.conclusion_ax b ▸ Derives.app h (fun _ hp ↦ (List.not_mem_nil hp).elim)

/-- A binary unconditional rule $((\Rightarrow a_1), (\Rightarrow a_2) \Rightarrow b) \in \base{B}$
derives $b$ from derivations of $a_1$ and $a_2$. -/
theorem derives_of_ofPair_mem {B : Base At} {Q : Set At} {a₁ a₂ b : At}
    (h : AtomicRule.ofPair a₁ a₂ b ∈ B) (h₁ : B.Derives Q a₁) (h₂ : B.Derives Q a₂) :
    B.Derives Q b := by
  refine AtomicRule.conclusion_ofPair a₁ a₂ b ▸ Derives.app h fun p hp ↦ ?_
  rw [AtomicRule.premises_ofPair] at hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · simpa using h₁
  · rcases List.mem_singleton.mp hp' with rfl
    simpa using h₂

/-- An atomic $\vee$-elimination rule
$((\Rightarrow a), (b_1 \Rightarrow c), (b_2 \Rightarrow c) \Rightarrow c) \in \base{B}$
eliminates $a$ into $c$ given derivations from $Q, b_1$ and $Q, b_2$. -/
theorem derives_of_disjElim_mem {B : Base At} {Q : Set At} {a b₁ b₂ c : At}
    (h : AtomicRule.disjElim a b₁ b₂ c ∈ B) (ha : B.Derives Q a)
    (hc₁ : B.Derives (insert b₁ Q) c) (hc₂ : B.Derives (insert b₂ Q) c) :
    B.Derives Q c := by
  refine AtomicRule.conclusion_disjElim a b₁ b₂ c ▸ Derives.app h fun p hp ↦ ?_
  rw [AtomicRule.premises_disjElim] at hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · simpa using ha
  · rcases List.mem_cons.mp hp' with rfl | hp''
    · have hset : Q ∪ (({b₁} : Finset At) : Set At) = insert b₁ Q := by
        ext x; simp
      exact hset ▸ hc₁
    · rcases List.mem_singleton.mp hp'' with rfl
      have hset : Q ∪ (({b₂} : Finset At) : Set At) = insert b₂ Q := by
        ext x; simp
      exact hset ▸ hc₂

/-- General rule-application lemma for an arbitrary rule $r \in \base{B}$. -/
theorem derives_of_rule_mem {B : Base At} {Q : Set At} {r : AtomicRule At}
    (h : r ∈ B) (hpre : ∀ p ∈ r.premises, B.Derives (Q ∪ (p.1 : Set At)) p.2) :
    B.Derives Q r.conclusion :=
  Derives.app h hpre

/-- Weakening for finite-context derivability `Base.DerivesFin`. -/
theorem derivesFin_mono_set [DecidableEq At] {B : Base At} {P Q : Finset At} {a : At}
    (hPQ : P ⊆ Q) (h : B.DerivesFin P a) : B.DerivesFin Q a := by
  induction h generalizing Q with
  | ref ha => exact DerivesFin.ref (hPQ ha)
  | app hr _ ih => exact DerivesFin.app hr fun p hp ↦ ih p hp (Finset.union_subset_union_left hPQ)

/-- Embedding finite-context derivability `Base.DerivesFin` into `Base.Derives`. -/
theorem derivesFin_to_derives [DecidableEq At] {B : Base At} {Q : Finset At} {a : At}
    (h : B.DerivesFin Q a) : B.Derives (Q : Set At) a := by
  induction h with
  | ref ha => exact Derives.ref (Finset.mem_coe.mpr ha)
  | @app Q' r hr _ ih =>
    refine Derives.app hr fun p hp ↦ ?_
    have hstep := ih p hp
    rwa [Finset.coe_union] at hstep

/-- Every derivation $S \vdash_{\base{B}} a$ uses only a finite subset $Q_0 \subseteq S$. -/
theorem derives_iff_exists_finset_subset [DecidableEq At] {B : Base At} {S : Set At} {a : At} :
    B.Derives S a ↔ ∃ Q₀ : Finset At, (Q₀ : Set At) ⊆ S ∧ B.DerivesFin Q₀ a := by
  refine ⟨fun h ↦ ?_, fun ⟨Q₀, hsub, hfin⟩ ↦ derives_mono_set hsub (derivesFin_to_derives hfin)⟩
  induction h with
  | @ref S' x ha =>
    exact ⟨{x}, by simpa using ha, DerivesFin.ref (Finset.mem_singleton_self x)⟩
  | @app S' r hr _ ih =>
    choose Qp hQp_sub hQp_fin using ih
    let Q₀ : Finset At :=
      r.premises.attach.foldr (fun p acc ↦ (Qp p.1 p.2 \ p.1.1) ∪ acc) ∅
    have hfold_sub : ∀ (l : List { p : Finset At × At // p ∈ r.premises }),
        ((l.foldr (fun p acc ↦ (Qp p.1 p.2 \ p.1.1) ∪ acc) ∅ : Finset At) : Set At) ⊆ S' := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih_l =>
        simp only [List.foldr_cons, Finset.coe_union, Set.union_subset_iff]
        refine ⟨?_, ih_l⟩
        intro x hx
        rw [Finset.mem_coe, Finset.mem_sdiff] at hx
        have hx' := hQp_sub p.1 p.2 (Finset.mem_coe.mpr hx.1)
        rcases hx' with hxS | hxp
        · exact hxS
        · exact (hx.2 (Finset.mem_coe.mp hxp)).elim
    have hfold_mem : ∀ (l : List { p : Finset At × At // p ∈ r.premises })
        (p : { x : Finset At × At // x ∈ r.premises }), p ∈ l →
        Qp p.1 p.2 \ p.1.1 ⊆ l.foldr (fun q acc ↦ (Qp q.1 q.2 \ q.1.1) ∪ acc) ∅ := by
      intro l p hp
      induction l with
      | nil => exact (List.not_mem_nil hp).elim
      | cons q qs ih_l =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hp with rfl | hps
        · exact Finset.subset_union_left
        · exact (ih_l hps).trans Finset.subset_union_right
    refine ⟨Q₀, hfold_sub r.premises.attach, DerivesFin.app hr fun p hp ↦ ?_⟩
    have hsub_p : Qp p hp ⊆ Q₀ ∪ p.1 := by
      intro x hx
      by_cases hxp : x ∈ p.1
      · exact Finset.mem_union_right _ hxp
      · refine Finset.mem_union_left _ ?_
        have hm := hfold_mem r.premises.attach ⟨p, hp⟩ (List.mem_attach _ ⟨p, hp⟩)
        exact hm (Finset.mem_sdiff.mpr ⟨hx, hxp⟩)
    exact derivesFin_mono_set hsub_p (hQp_fin p hp)

/-- Equivalence between finite-context derivability `DerivesFin B Q a` and `Derives B ↑Q a`. -/
@[simp] theorem derivesFin_iff_derives [DecidableEq At] {B : Base At} {Q : Finset At} {a : At} :
    B.DerivesFin Q a ↔ B.Derives (Q : Set At) a := by
  refine ⟨derivesFin_to_derives, fun h ↦ ?_⟩
  rcases derives_iff_exists_finset_subset.mp h with ⟨Q₀, hsub, hfin⟩
  exact derivesFin_mono_set (Finset.coe_subset.mp hsub) hfin

/-- Atomic deduction theorem (extension equivalence): $P, Q \vdash_{\base{B}} a$ iff for every
$\base{C} \supseteq \base{B}$ deriving every $p \in P$ from $Q$, we have $Q \vdash_{\base{C}} a$. -/
theorem derives_union_iff_forall_extension {B : Base At} {P Q : Set At} {a : At} :
    B.Derives (P ∪ Q) a ↔
      ∀ C : Base At, B ⊆ C → (∀ p ∈ P, C.Derives Q p) → C.Derives Q a := by
  refine ⟨fun h C hBC hP ↦ ?_, fun h ↦ ?_⟩
  · have hC : C.Derives (P ∪ Q) a := derives_mono_base hBC h
    suffices key : ∀ {R : Set At} {b : At}, C.Derives R b →
        ∀ {Q' : Set At}, R ⊆ P ∪ Q' → (∀ p ∈ P, C.Derives Q' p) → C.Derives Q' b from
      key hC Set.Subset.rfl hP
    intro R b hb
    induction hb with
    | @ref R' b hb =>
      intro Q' hsub hP'
      rcases hsub hb with hbP | hbQ
      · exact hP' b hbP
      · exact Derives.ref hbQ
    | @app R' r hr _ ih =>
      intro Q' hsub hP'
      refine Derives.app hr fun q hq ↦ ?_
      have hsub' : R' ∪ (q.1 : Set At) ⊆ P ∪ (Q' ∪ (q.1 : Set At)) := by
        intro x hx
        rcases hx with hxR | hxq
        · rcases hsub hxR with hxP | hxQ
          · exact Set.mem_union_left _ hxP
          · exact Set.mem_union_right _ (Set.mem_union_left _ hxQ)
        · exact Set.mem_union_right _ (Set.mem_union_right _ hxq)
      exact ih q hq hsub' fun p hp ↦ derives_mono_set Set.subset_union_left (hP' p hp)
  · suffices hax : (B ∪ axiomRules P).Derives Q a from by
      clear h
      induction hax with
      | ref ha => exact Derives.ref (Set.mem_union_right P ha)
      | @app Q' r hr _ ih =>
        rcases hr with hrB | ⟨p, hpP, rfl⟩
        · refine Derives.app hrB fun q hq ↦ ?_
          have hstep := ih q hq
          rwa [Set.union_assoc]
        · exact Derives.ref (Set.mem_union_left _ hpP)
    exact h (B ∪ axiomRules P) Set.subset_union_left fun p hp ↦
      derives_of_ax_mem (Set.mem_union_right B (ax_mem_axiomRules_iff.mpr hp))

/-- Atomic deduction theorem (axiom-rule form): $P, Q \vdash_{\base{B}} a$ iff
$Q \vdash_{\base{B} \cup \{(\Rightarrow p) \mid p \in P\}} a$. -/
theorem derives_union_iff_union_axiomRules {B : Base At} {P Q : Set At} {a : At} :
    B.Derives (P ∪ Q) a ↔ (B ∪ axiomRules P).Derives Q a := by
  refine ⟨fun h ↦ derives_union_iff_forall_extension.mp h (B ∪ axiomRules P)
    Set.subset_union_left fun p hp ↦
      derives_of_ax_mem (Set.mem_union_right B (ax_mem_axiomRules_iff.mpr hp)), fun h ↦ ?_⟩
  induction h with
  | ref ha => exact Derives.ref (Set.mem_union_right P ha)
  | @app Q' r hr _ ih =>
    rcases hr with hrB | ⟨p, hpP, rfl⟩
    · refine Derives.app hrB fun q hq ↦ ?_
      have hstep := ih q hq
      rwa [Set.union_assoc]
    · exact Derives.ref (Set.mem_union_left _ hpP)

/-- Three-way `List.TFAE` characterization of the atomic deduction theorem
(`lem:derives-deduction`). -/
theorem derives_deduction_tfae (B : Base At) (P Q : Set At) (a : At) :
    [B.Derives (P ∪ Q) a,
      ∀ C : Base At, B ⊆ C → (∀ p ∈ P, C.Derives Q p) → C.Derives Q a,
      (B ∪ axiomRules P).Derives Q a].TFAE := by
  tfae_have 1 ↔ 2 := derives_union_iff_forall_extension
  tfae_have 1 ↔ 3 := derives_union_iff_union_axiomRules
  tfae_finish

end Derivability

section Witnesses

/-- Non-vacuity witness on `Base ℕ`: the single-rule base `{(⇒ 0) ⇒ 1}` derives `1` from `{0}`. -/
theorem derives_single_rule_nat :
    ({⟨[(∅, (0 : ℕ))], 1⟩} : Base ℕ).Derives {0} 1 :=
  Derives.app (Set.mem_singleton _) fun p hp ↦ by
    rcases List.mem_singleton.mp hp with rfl
    simpa using Derives.ref (Set.mem_singleton (0 : ℕ))

/-- Non-tautology witness on `Base ℕ`: the single-rule base `{(⇒ 0) ⇒ 1}` does not derive `2`
from `{0}`. -/
theorem not_derives_single_rule_nat :
    ¬ ({⟨[(∅, (0 : ℕ))], 1⟩} : Base ℕ).Derives {0} 2 := by
  intro h
  suffices key : ∀ {Q : Set ℕ} {a : ℕ},
      ({⟨[(∅, (0 : ℕ))], 1⟩} : Base ℕ).Derives Q a → Q = {0} → a = 0 ∨ a = 1 by
    rcases key h rfl with h0 | h1
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
  intro Q a ha hQ
  induction ha with
  | ref hmem => subst hQ; exact Or.inl (Set.mem_singleton_iff.mp hmem)
  | app hr _ _ =>
    rcases Set.mem_singleton_iff.mp hr with rfl
    exact Or.inr rfl

end Witnesses

end Base

end BaseExtension

end Papers.arxiv_2605_04689
