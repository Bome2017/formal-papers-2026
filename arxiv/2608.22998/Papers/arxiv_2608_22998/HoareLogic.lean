module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22998.Defs
public import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

/-!
# Hoare Logic, Standard Interpretation, and Abstract Hoare Logic

Extensional Hoare logic (Section 3, `sec:Hoare:Logic`, `main.tex:61-87`), its standard
interpretation as a Galois abstraction of trace semantics (Section 4,
`sec:Hoare:Logic:Standard:Interpretation`, `main.tex:89-101`), Remark 1 on infinite-trace
reachability invariants (`rem:Hoare-on-oo-traces`, `main.tex:86-87`), and Abstract Hoare logics
(Section 14, `main.tex:366-369`) from Patrick Cousot, *Nonstandard Axiomatic Semantics*
(`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.HoareTriple`, `HoareStmtTriple`: pre/postcondition Hoare triples.
- `Papers.arxiv_2608_22998.HoareDerivable`: extensional Hoare proof system (`main.tex:68-82`).
- `Papers.arxiv_2608_22998.alphaStd`, `gammaStd`: standard abstraction `α_S` and concretization
  `γ_S` (`main.tex:92-95`).
- `Papers.arxiv_2608_22998.standardHoareTheory`: standard Hoare logic theory `ℋ(ℒ)`
  (`def:standard:Hoare:logic:theory`, `main.tex:96-99`).
- `Papers.arxiv_2608_22998.AbstractHoareValid`: abstract Hoare triples over an abstract domain
  with concretization `γ` (`main.tex:366-369`).

## Main results

- `Papers.arxiv_2608_22998.HoareDerivable.iUnion`, `HoareDerivable.iInter`: derived arbitrary
  union and intersection rules (`main.tex:84`).
- `Papers.arxiv_2608_22998.galoisConnection_alphaStd_gammaStd`: `α_S` is the lower adjoint of
  a Galois connection (`main.tex:95`).
- `Papers.arxiv_2608_22998.hoareDerivable_iff_mem_alphaStd`: soundness and completeness of
  extensional Hoare logic with respect to standard trace semantics (`main.tex:100`).
- `Papers.arxiv_2608_22998.semInf_loop_invariant_at_loopHead` and `remark1_loop_invariant`:
  general and concrete reachability invariants on infinite traces (`rem:Hoare-on-oo-traces`,
  `main.tex:86-87`).
- `Papers.arxiv_2608_22998.abstractHoare_inf_of_galoisConnection`,
  `abstractHoare_inf_counterexample`, and `abstractHoare_join_counterexample`: abstract Hoare
  meet soundness and non-meet/non-join preservation counterexamples (`main.tex:367-368`).
-/

public section

namespace Papers.arxiv_2608_22998

universe u v w

/-! ### Hoare triples and extensional Hoare proof rules (`main.tex:61-85`) -/

/-- A Hoare specification `{pre} _ {post}` on environments (`main.tex:62-66`). -/
@[ext]
structure HoareTriple (Var : Type v) (Val : Type w) : Type (max v w) where
  /-- Precondition set of environments. -/
  pre : Set (Env Var Val)
  /-- Postcondition set of environments. -/
  post : Set (Env Var Val)

/-- A statement-indexed Hoare triple `{pre} stmt {post}` in the theory of `ℒ` (`main.tex:97`). -/
@[ext]
structure HoareStmtTriple (L : Type u) (Var : Type v) (Val : Type w) : Type (max u v w) where
  /-- Precondition set of environments. -/
  pre : Set (Env Var Val)
  /-- Statement being specified. -/
  stmt : Stmt L Var Val
  /-- Postcondition set of environments. -/
  post : Set (Env Var Val)

section HoareRules

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Extensional Hoare proof system for `ℒ` (`main.tex:68-82`): assignment, left and right
consequence, sequential composition, iteration, and `skip`. -/
inductive HoareDerivable [DecidableEq Var] :
    Set (Env Var Val) → Stmt L Var Val → Set (Env Var Val) → Prop where
  /-- Axiom for `skip`: `{P} skip {P}`. -/
  | skip (P : Set (Env Var Val)) (l l' : L) :
      HoareDerivable P (.skip l l') P
  /-- Axiom of Assignment (`main.tex:69`):
  `{P} x := f { ρ[x ← ⟦f⟧(ρ)] | ρ ∈ P }`. -/
  | assign (P : Set (Env Var Val)) (l l' : L) (x : Var) (rhs : Env Var Val → Val) :
      HoareDerivable P (.assign l l' x rhs)
        { ρ' | ∃ ρ ∈ P, ρ' = Function.update ρ x (rhs ρ) }
  /-- Right Rule of Consequence (`main.tex:72`): `{P} S {R}` and `R ⊆ Q` imply `{P} S {Q}`. -/
  | conseq_right {P R Q : Set (Env Var Val)} {s : Stmt L Var Val} :
      HoareDerivable P s R → R ⊆ Q → HoareDerivable P s Q
  /-- Left Rule of Consequence (`main.tex:73`): `{P} S {R}` and `P' ⊆ P` imply `{P'} S {R}`. -/
  | conseq_left {P' P R : Set (Env Var Val)} {s : Stmt L Var Val} :
      HoareDerivable P s R → P' ⊆ P → HoareDerivable P' s R
  /-- Rule of Composition (`main.tex:77`):
  `{P} S₁ {R₁}` and `{R₁} S₂ {Q}` imply `{P} S₁; S₂ {Q}`. -/
  | seq {P R₁ Q : Set (Env Var Val)} {s₁ s₂ : Stmt L Var Val} :
      HoareDerivable P s₁ R₁ → HoareDerivable R₁ s₂ Q → HoareDerivable P (.seq s₁ s₂) Q
  /-- Rule of Iteration (`main.tex:80`):
  `{P ∩ B} S {P}` implies `{P} while B do S {¬B ∩ P}`. -/
  | loop {P : Set (Env Var Val)} {l l' l'' : L} {cond : Set (Env Var Val)}
      {body : Stmt L Var Val} :
      HoareDerivable (P ∩ cond) body P →
      HoareDerivable P (.loop l l' l'' cond body) (condᶜ ∩ P)

/-- Every statement satisfies `{Set.univ} S {Set.univ}`. -/
theorem HoareDerivable.univ [DecidableEq Var] (s : Stmt L Var Val) :
    HoareDerivable Set.univ s Set.univ := by
  induction s with
  | skip l l' => exact HoareDerivable.skip Set.univ l l'
  | assign l l' x rhs =>
    exact HoareDerivable.conseq_right
      (HoareDerivable.assign Set.univ l l' x rhs) (Set.subset_univ _)
  | seq s₁ s₂ ih₁ ih₂ => exact HoareDerivable.seq ih₁ ih₂
  | loop l l' l'' cond body ihb =>
    have hbody : HoareDerivable (Set.univ ∩ cond) body Set.univ :=
      HoareDerivable.conseq_left ihb (Set.subset_univ _)
    exact HoareDerivable.conseq_right (HoareDerivable.loop hbody) (Set.subset_univ _)

/-- Every statement satisfies `{∅} S {Q}` for any postcondition `Q`. -/
theorem HoareDerivable.empty [DecidableEq Var] (s : Stmt L Var Val) (Q : Set (Env Var Val)) :
    HoareDerivable ∅ s Q := by
  induction s generalizing Q with
  | skip l l' =>
    exact HoareDerivable.conseq_right (HoareDerivable.skip ∅ l l') (Set.empty_subset _)
  | assign l l' x rhs =>
    refine HoareDerivable.conseq_right (HoareDerivable.assign ∅ l l' x rhs) ?_
    rintro _ ⟨_, hmem, _⟩
    exact False.elim hmem
  | seq s₁ s₂ ih₁ ih₂ =>
    exact HoareDerivable.seq (ih₁ ∅) (ih₂ Q)
  | loop l l' l'' cond body ihb =>
    have hbody : HoareDerivable (∅ ∩ cond) body ∅ := by
      simpa only [Set.empty_inter] using ihb ∅
    exact HoareDerivable.conseq_right (HoareDerivable.loop hbody) (by simp)

/-! ### Standard abstraction `α_S` and Galois connection (`main.tex:89-101`) -/

/-- Standard abstraction `α_S(T)` mapping a trace semantics `T` to the set of all Hoare triples
valid on its terminating finite traces (`main.tex:92-93`). -/
def alphaStd (s : Stmt L Var Val) (T : Set (StdTrace (State L Var Val))) :
    Set (HoareTriple Var Val) :=
  { tr | ∀ t ∈ StdTrace.finSet T,
      t.head.1 = s.atLabel → t.last.1 = s.afterLabel →
      t.head.2 ∈ tr.pre → t.last.2 ∈ tr.post }

/-- Concretization `γ_S(H)` mapping a set of Hoare triples to the largest standard trace set
satisfying them (`main.tex:95`). -/
def gammaStd (s : Stmt L Var Val) (H : Set (HoareTriple Var Val)) :
    Set (StdTrace (State L Var Val)) :=
  { x | ∀ tr ∈ H, ∀ t : FinTrace (State L Var Val),
      x = Sum.inl t → t.head.1 = s.atLabel → t.last.1 = s.afterLabel →
      t.head.2 ∈ tr.pre → t.last.2 ∈ tr.post }

/-- Membership characterization of `alphaStd`. -/
theorem mem_alphaStd_iff {s : Stmt L Var Val} {T : Set (StdTrace (State L Var Val))}
    {tr : HoareTriple Var Val} :
    tr ∈ alphaStd s T ↔
      ∀ t ∈ StdTrace.finSet T,
        t.head.1 = s.atLabel → t.last.1 = s.afterLabel →
        t.head.2 ∈ tr.pre → t.last.2 ∈ tr.post := by
  rfl

/-- `α_S` is the lower adjoint of a Galois connection between `⟨wp(Σ^{*∞}), ⊆⟩` and
`⟨wp(HoareTriple), ⊇⟩` (`main.tex:95`). -/
theorem galoisConnection_alphaStd_gammaStd (s : Stmt L Var Val) :
    GaloisConnection
      (fun T : Set (StdTrace (State L Var Val)) => OrderDual.toDual (alphaStd s T))
      (fun H : (Set (HoareTriple Var Val))ᵒᵈ => gammaStd s (OrderDual.ofDual H)) := by
  intro T H
  change OrderDual.ofDual H ⊆ alphaStd s T ↔ T ⊆ gammaStd s (OrderDual.ofDual H)
  constructor
  · intro hSub x hx tr htr t hxt hat hafter hpre
    subst hxt
    exact hSub htr t (StdTrace.mem_finSet.mpr hx) hat hafter hpre
  · intro hSub tr htr t ht hat hafter hpre
    exact hSub (StdTrace.mem_finSet.mp ht) tr htr t rfl hat hafter hpre

/-- `α_S` is antitone with respect to `⊆` on trace sets. -/
theorem alphaStd_anti (s : Stmt L Var Val) : Antitone (alphaStd s) :=
  (galoisConnection_alphaStd_gammaStd s).monotone_l

/-- Standard Hoare logic theory `ℋ(ℒ) ≜ ⋃ { α_S(⟦S⟧^{*∞}) | S ∈ ℒ }`
(`def:standard:Hoare:logic:theory`, `main.tex:96-99`). -/
def standardHoareTheory [DecidableEq Var] : Set (HoareStmtTriple L Var Val) :=
  { t | ⟨t.pre, t.post⟩ ∈ alphaStd t.stmt (semStd t.stmt) }

/-- Membership characterization of `standardHoareTheory`. -/
theorem mem_standardHoareTheory_iff [DecidableEq Var] {t : HoareStmtTriple L Var Val} :
    t ∈ standardHoareTheory ↔ ⟨t.pre, t.post⟩ ∈ alphaStd t.stmt (semStd t.stmt) := by
  rfl

/-! ### Soundness and completeness of extensional Hoare logic (`main.tex:84, 100`) -/

/-- Strongest postcondition of `P` under the finite trace semantics of `s`. -/
def strongestPost [DecidableEq Var] (s : Stmt L Var Val) (P : Set (Env Var Val)) :
    Set (Env Var Val) :=
  { ρ' | ∃ t ∈ semFin s, t.head.1 = s.atLabel ∧ t.last.1 = s.afterLabel ∧
      t.head.2 ∈ P ∧ t.last.2 = ρ' }

/-- Soundness of extensional Hoare logic with respect to standard trace semantics
(`main.tex:100`). -/
theorem hoareDerivable_sound [DecidableEq Var] {P Q : Set (Env Var Val)} {s : Stmt L Var Val}
    (hs : s.WellLabeled) (hder : HoareDerivable P s Q) :
    ⟨P, Q⟩ ∈ alphaStd s (semStd s) := by
  induction hder with
  | skip P l l' =>
    intro t ht _ _ hpre
    rw [finSet_semStd, mem_semFin_skip_iff] at ht
    rcases ht with ⟨ρ, rfl⟩
    simpa only [FinTrace.pair_head, FinTrace.pair_last] using hpre
  | assign P l l' x rhs =>
    intro t ht _ _ hpre
    rw [finSet_semStd, mem_semFin_assign_iff] at ht
    rcases ht with ⟨ρ, rfl⟩
    exact ⟨ρ, hpre, by simp [FinTrace.pair_last]⟩
  | conseq_right _ hsub ih =>
    intro t ht hat hafter hpre
    exact hsub (ih hs t ht hat hafter hpre)
  | conseq_left _ hsub ih =>
    intro t ht hat hafter hpre
    exact ih hs t ht hat hafter (hsub hpre)
  | @seq P R₁ Q s₁ s₂ _ _ ih₁ ih₂ =>
    rcases Stmt.wellLabeled_seq_iff.mp hs with ⟨hs₁, hs₂, _, _⟩
    intro t ht _ _ hpre
    rw [finSet_semStd, mem_semFin_seq_iff] at ht
    rcases ht with ⟨t₁, ht₁, t₂, ht₂, hjoin, rfl⟩
    rcases semFin_wellLabeled_labels hs₁ t₁ ht₁ with ⟨h1h, h1l, _⟩
    rcases semFin_wellLabeled_labels hs₂ t₂ ht₂ with ⟨h2h, h2l, _⟩
    have hmid : t₁.last.2 ∈ R₁ := ih₁ hs₁ t₁ (by rwa [finSet_semStd]) h1h h1l hpre
    have hmid2 : t₂.head.2 ∈ R₁ := by rwa [← hjoin]
    rw [FinTrace.coalesce_last hjoin]
    exact ih₂ hs₂ t₂ (by rwa [finSet_semStd]) h2h h2l hmid2
  | @loop P l l' l'' cond body _ ih =>
    rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, hbat, hbafter, _, _, _, _, _⟩
    set X : Set (FinTrace (State L Var Val)) :=
      { t | t.head.1 = l → t.last.1 = l'' → t.head.2 ∈ P → t.last.2 ∈ condᶜ ∩ P }
    have hX : whileFinStep l l' l'' cond (semFin body) X ⊆ X := by
      intro t ht hat hafter hpre
      rcases mem_whileFinStep_iff.mp ht with
        ⟨ρ, hnot, rfl⟩ | ⟨ρ, hcond, tb, htb, tr, htr, hbh, hbl, htrh, rfl⟩
      · rw [FinTrace.pair_last]
        exact ⟨hnot, hpre⟩
      · have hpre_b : tb.head.2 ∈ P ∩ cond := by
          have : tb.head.2 = ρ := congrArg Prod.snd hbh
          rw [this]
          exact ⟨hpre, hcond⟩
        have hbh1 : tb.head.1 = body.atLabel := by rw [hbh, hbat]
        have hbl1 : tb.last.1 = body.afterLabel := by rw [hbl, hbafter]
        have hpost_b : tb.last.2 ∈ P := ih hsb tb (by rwa [finSet_semStd]) hbh1 hbl1 hpre_b
        have htr_head1 : tr.head.1 = l := by rw [htrh, hbl]
        have htr_last1 : tr.last.1 = l'' := by
          simpa only [FinTrace.cons_last, FinTrace.coalesce_last htrh.symm] using hafter
        have htr_pre : tr.head.2 ∈ P := by rw [htrh]; exact hpost_b
        have hres := htr htr_head1 htr_last1 htr_pre
        simpa only [FinTrace.cons_last, FinTrace.coalesce_last htrh.symm] using hres
    intro t ht
    rw [finSet_semStd, semFin_loop_eq_lfp] at ht
    exact OrderHom.lfp_le _ hX ht

/-- Helper: every well-labeled statement derives its own strongest postcondition. -/
private theorem hoareDerivable_strongestPost [DecidableEq Var] {s : Stmt L Var Val}
    (hs : s.WellLabeled) : ∀ P : Set (Env Var Val), HoareDerivable P s (strongestPost s P) := by
  induction s with
  | skip l l' =>
    intro P
    refine HoareDerivable.conseq_right (HoareDerivable.skip P l l') ?_
    intro ρ hρ
    refine ⟨FinTrace.pair (l, ρ) (l', ρ), mem_semFin_skip_iff.mpr ⟨ρ, rfl⟩,
      rfl, by rw [FinTrace.pair_last]; rfl, hρ, by rw [FinTrace.pair_last]⟩
  | assign l l' x rhs =>
    intro P
    refine HoareDerivable.conseq_right (HoareDerivable.assign P l l' x rhs) ?_
    rintro ρ' ⟨ρ, hρ, rfl⟩
    refine ⟨FinTrace.pair (l, ρ) (l', Function.update ρ x (rhs ρ)),
      mem_semFin_assign_iff.mpr ⟨ρ, rfl⟩, rfl,
      by rw [FinTrace.pair_last]; rfl, hρ, by rw [FinTrace.pair_last]⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases Stmt.wellLabeled_seq_iff.mp hs with ⟨hs₁, hs₂, hmatch, _⟩
    intro P
    refine HoareDerivable.conseq_right (HoareDerivable.seq (ih₁ hs₁ P)
      (ih₂ hs₂ (strongestPost s₁ P))) ?_
    rintro ρ₂ ⟨t₂, ht₂, h2h, h2l, ⟨t₁, ht₁, h1h, h1l, hpre, hmid⟩, rfl⟩
    have hjoin : t₁.last = t₂.head := Prod.ext (by rw [h1l, h2h, hmatch]) hmid
    refine ⟨t₁.coalesce t₂, mem_semFin_seq_iff.mpr ⟨t₁, ht₁, t₂, ht₂, hjoin, rfl⟩,
      h1h, ?_, hpre, ?_⟩
    · rw [FinTrace.coalesce_last hjoin]; exact h2l
    · rw [FinTrace.coalesce_last hjoin]
  | loop l l' l'' cond body ihb =>
    rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, hbat, hbafter, _, _, _, _, _⟩
    intro P
    set stepRel : Env Var Val → Env Var Val → Prop :=
      fun ρ₁ ρ₂ => ρ₁ ∈ cond ∧ ∃ tb ∈ semFin body, tb.head = (l', ρ₁) ∧ tb.last = (l, ρ₂)
    set I : Set (Env Var Val) :=
      { ρ' | ∃ ρ ∈ P, Relation.ReflTransGen stepRel ρ ρ' }
    have hP_sub_I : P ⊆ I := fun ρ hρ => ⟨ρ, hρ, Relation.ReflTransGen.refl⟩
    have hsp_sub_I : strongestPost body (I ∩ cond) ⊆ I := by
      rintro ρ₂ ⟨tb, htb, hbh, hbl, ⟨⟨ρ₀, hρ₀, hrt⟩, hcond⟩, rfl⟩
      refine ⟨ρ₀, hρ₀, hrt.tail ⟨hcond, tb, htb, ?_, ?_⟩⟩
      · exact Prod.ext (by rw [hbh, hbat]) rfl
      · exact Prod.ext (by rw [hbl, hbafter]) rfl
    have hloop_inv : HoareDerivable (I ∩ cond) body I :=
      HoareDerivable.conseq_right (ihb hsb (I ∩ cond)) hsp_sub_I
    have hder : HoareDerivable P (.loop l l' l'' cond body) (condᶜ ∩ I) :=
      HoareDerivable.conseq_left (HoareDerivable.loop hloop_inv) hP_sub_I
    refine HoareDerivable.conseq_right hder ?_
    rintro ρf ⟨hnot, ρ₀, hρ₀, hrt⟩
    suffices htrace : ∀ a b, Relation.ReflTransGen stepRel a b → b ∉ cond →
        ∃ t ∈ semFin (.loop l l' l'' cond body), t.head = (l, a) ∧ t.last = (l'', b) by
      rcases htrace ρ₀ ρf hrt hnot with ⟨t, ht, hth, htl⟩
      exact ⟨t, ht, congrArg Prod.fst hth, congrArg Prod.fst htl,
        by rw [hth]; exact hρ₀, congrArg Prod.snd htl⟩
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hnb
      refine ⟨FinTrace.pair (l, b) (l'', b), ?_, rfl, by simp [FinTrace.pair_last]⟩
      rw [← semFin_loop_unfold, mem_whileFinStep_iff]
      exact Or.inl ⟨b, hnb, rfl⟩
    | head hstep _ ih =>
      intro hnb
      rcases hstep with ⟨ha_cond, tb, htb, hbh, hbl⟩
      rcases ih hnb with ⟨tr, htr, htrh, htrl⟩
      refine ⟨FinTrace.cons (l, _) (tb.coalesce tr), ?_, rfl, ?_⟩
      · rw [← semFin_loop_unfold, mem_whileFinStep_iff]
        exact Or.inr ⟨_, ha_cond, tb, htb, tr, htr, hbh, by rw [hbl], by rw [htrh, hbl], rfl⟩
      · rw [FinTrace.cons_last, FinTrace.coalesce_last (by rw [hbl, htrh]), htrl]

/-- Completeness of extensional Hoare logic with respect to standard trace semantics
(`main.tex:65, 100`). -/
theorem hoareDerivable_complete [DecidableEq Var] {P Q : Set (Env Var Val)} {s : Stmt L Var Val}
    (hs : s.WellLabeled) (hvalid : ⟨P, Q⟩ ∈ alphaStd s (semStd s)) :
    HoareDerivable P s Q := by
  refine HoareDerivable.conseq_right (hoareDerivable_strongestPost hs P) ?_
  rintro ρ' ⟨t, ht, hth, htl, hpre, rfl⟩
  exact hvalid t (by rwa [finSet_semStd]) hth htl hpre

/-- Soundness and completeness equivalence for well-labeled statements (`main.tex:100`). -/
theorem hoareDerivable_iff_mem_alphaStd [DecidableEq Var] {P Q : Set (Env Var Val)}
    {s : Stmt L Var Val} (hs : s.WellLabeled) :
    HoareDerivable P s Q ↔ ⟨P, Q⟩ ∈ alphaStd s (semStd s) :=
  ⟨hoareDerivable_sound hs, hoareDerivable_complete hs⟩

private theorem hoareDerivable_skip_inv [DecidableEq Var] {P Q : Set (Env Var Val)} {l l' : L}
    (h : HoareDerivable P (.skip l l') Q) : P ⊆ Q := by
  generalize hs : Stmt.skip l l' = s at h
  induction h with
  | skip => exact Set.Subset.rfl
  | assign => cases hs
  | conseq_right _ hsq ih => exact (ih hs).trans hsq
  | conseq_left _ hsp ih => exact hsp.trans (ih hs)
  | seq => cases hs
  | loop => cases hs

private theorem hoareDerivable_assign_inv [DecidableEq Var] {P Q : Set (Env Var Val)} {l l' : L}
    {x : Var} {rhs : Env Var Val → Val} (h : HoareDerivable P (.assign l l' x rhs) Q) :
    { ρ' | ∃ ρ ∈ P, ρ' = Function.update ρ x (rhs ρ) } ⊆ Q := by
  generalize hs : Stmt.assign l l' x rhs = s at h
  induction h with
  | skip => cases hs
  | assign =>
    cases hs
    exact Set.Subset.rfl
  | conseq_right _ hsq ih => exact (ih hs).trans hsq
  | conseq_left _ hsp ih =>
    rintro ρ' ⟨ρ, hρ, rfl⟩
    exact ih hs ⟨ρ, hsp hρ, rfl⟩
  | seq => cases hs
  | loop => cases hs

private theorem hoareDerivable_seq_inv [DecidableEq Var] {P Q : Set (Env Var Val)}
    {s₁ s₂ : Stmt L Var Val} (h : HoareDerivable P (.seq s₁ s₂) Q) :
    ∃ R, HoareDerivable P s₁ R ∧ HoareDerivable R s₂ Q := by
  generalize hs : Stmt.seq s₁ s₂ = s at h
  induction h with
  | skip => cases hs
  | assign => cases hs
  | conseq_right _ hsq ih =>
    rcases ih hs with ⟨R, h1, h2⟩
    exact ⟨R, h1, HoareDerivable.conseq_right h2 hsq⟩
  | conseq_left _ hsp ih =>
    rcases ih hs with ⟨R, h1, h2⟩
    exact ⟨R, HoareDerivable.conseq_left h1 hsp, h2⟩
  | seq h1 h2 =>
    cases hs
    exact ⟨_, h1, h2⟩
  | loop => cases hs

private theorem hoareDerivable_loop_inv [DecidableEq Var] {P Q : Set (Env Var Val)} {l l' l'' : L}
    {cond : Set (Env Var Val)} {body : Stmt L Var Val}
    (h : HoareDerivable P (.loop l l' l'' cond body) Q) :
    ∃ I, P ⊆ I ∧ HoareDerivable (I ∩ cond) body I ∧ condᶜ ∩ I ⊆ Q := by
  generalize hs : Stmt.loop l l' l'' cond body = s at h
  induction h with
  | skip => cases hs
  | assign => cases hs
  | conseq_right _ hsq ih =>
    rcases ih hs with ⟨I, h1, h2, h3⟩
    exact ⟨I, h1, h2, h3.trans hsq⟩
  | conseq_left _ hsp ih =>
    rcases ih hs with ⟨I, h1, h2, h3⟩
    exact ⟨I, hsp.trans h1, h2, h3⟩
  | seq => cases hs
  | loop hbody =>
    cases hs
    exact ⟨_, Set.Subset.rfl, hbody, Set.Subset.rfl⟩

/-- Derived arbitrary union rule of Hoare logic (`main.tex:84`):
from `∀ i, {P i} S {Q i}` infer `{⋃ i, P i} S {⋃ i, Q i}`. -/
theorem HoareDerivable.iUnion [DecidableEq Var] {ι : Sort*} {P Q : ι → Set (Env Var Val)}
    {s : Stmt L Var Val} (h : ∀ i, HoareDerivable (P i) s (Q i)) :
    HoareDerivable (⋃ i, P i) s (⋃ i, Q i) := by
  induction s generalizing P Q with
  | skip l l' =>
    exact HoareDerivable.conseq_right (HoareDerivable.skip _ l l')
      (Set.iUnion_mono fun i => hoareDerivable_skip_inv (h i))
  | assign l l' x rhs =>
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ l l' x rhs) ?_
    rintro ρ' ⟨ρ, hρ, rfl⟩
    rcases Set.mem_iUnion.mp hρ with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hoareDerivable_assign_inv (h i) ⟨ρ, hi, rfl⟩⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    choose R hR₁ hR₂ using fun i => hoareDerivable_seq_inv (h i)
    exact HoareDerivable.seq (ih₁ hR₁) (ih₂ hR₂)
  | loop l l' l'' cond body ihb =>
    choose I hPI hIb hIQ using fun i => hoareDerivable_loop_inv (h i)
    have hbody : HoareDerivable ((⋃ i, I i) ∩ cond) body (⋃ i, I i) := by
      rw [Set.iUnion_inter]
      exact ihb hIb
    refine HoareDerivable.conseq_right
      (HoareDerivable.conseq_left (HoareDerivable.loop hbody) (Set.iUnion_mono hPI)) ?_
    rw [Set.inter_iUnion]
    exact Set.iUnion_mono hIQ

/-- Derived arbitrary intersection rule of Hoare logic (`main.tex:84`):
from `∀ i, {P i} S {Q i}` infer `{⋂ i, P i} S {⋂ i, Q i}`. -/
theorem HoareDerivable.iInter [DecidableEq Var] {ι : Sort*} {P Q : ι → Set (Env Var Val)}
    {s : Stmt L Var Val} (h : ∀ i, HoareDerivable (P i) s (Q i)) :
    HoareDerivable (⋂ i, P i) s (⋂ i, Q i) := by
  induction s generalizing P Q with
  | skip l l' =>
    exact HoareDerivable.conseq_right (HoareDerivable.skip _ l l')
      (Set.iInter_mono fun i => hoareDerivable_skip_inv (h i))
  | assign l l' x rhs =>
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ l l' x rhs) ?_
    rintro ρ' ⟨ρ, hρ, rfl⟩
    exact Set.mem_iInter.mpr fun i =>
      hoareDerivable_assign_inv (h i) ⟨ρ, Set.mem_iInter.mp hρ i, rfl⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    choose R hR₁ hR₂ using fun i => hoareDerivable_seq_inv (h i)
    exact HoareDerivable.seq (ih₁ hR₁) (ih₂ hR₂)
  | loop l l' l'' cond body ihb =>
    choose I hPI hIb hIQ using fun i => hoareDerivable_loop_inv (h i)
    have hbody : HoareDerivable ((⋂ i, I i) ∩ cond) body (⋂ i, I i) := by
      refine HoareDerivable.conseq_left (ihb hIb) ?_
      intro ρ ⟨hI, hc⟩
      exact Set.mem_iInter.mpr fun i => ⟨Set.mem_iInter.mp hI i, hc⟩
    refine HoareDerivable.conseq_right
      (HoareDerivable.conseq_left (HoareDerivable.loop hbody) (Set.iInter_mono hPI)) ?_
    intro ρ ⟨hnc, hI⟩
    exact Set.mem_iInter.mpr fun i => hIQ i ⟨hnc, Set.mem_iInter.mp hI i⟩

/-! ### Remark 1: loop invariants on infinite traces (`rem:Hoare-on-oo-traces`, `main.tex:86-87`) -/

/-- Every state of an infinite trace of a well-labeled statement has label in `s.nonExitLabels`. -/
theorem semInf_wellLabeled_nonExitLabels [DecidableEq Var] {s : Stmt L Var Val}
    (hs : s.WellLabeled) :
    ∀ t ∈ semInf s, ∀ k : ℕ, (t k).1 ∈ s.nonExitLabels := by
  induction s with
  | skip l l' =>
    intro t ht
    rw [semInf_skip] at ht
    exact False.elim ht
  | assign l l' x rhs =>
    intro t ht
    rw [semInf_assign] at ht
    exact False.elim ht
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases Stmt.wellLabeled_seq_iff.mp hs with ⟨hs₁, hs₂, _, _⟩
    intro t ht k
    rw [Stmt.nonExitLabels_seq]
    rw [mem_semInf_seq_iff] at ht
    rcases ht with ht₁ | ⟨t₁, ht₁, t₂, ht₂, hjoin, rfl⟩
    · exact Or.inl (ih₁ hs₁ t ht₁ k)
    · by_cases hlt : k < t₁.tail.length
      · have hg := FinTrace.coalesceInf_get t₁ t₂ ⟨k, Nat.lt_succ_of_lt hlt⟩
        rw [hg]
        exact Or.inl ((semFin_wellLabeled_labels hs₁ t₁ ht₁).2.2 k hlt)
      · have hle : t₁.tail.length ≤ k := Nat.le_of_not_lt hlt
        set j := k - t₁.tail.length
        have hkj : j + t₁.tail.length = k := by omega
        have hd := congrFun (FinTrace.drop_coalesceInf hjoin) j
        simp only [InfTrace.drop_apply, hkj] at hd
        rw [hd]
        exact Or.inr (ih₂ hs₂ t₂ ht₂ j)
  | loop l l' l'' cond body ihb =>
    rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, _, _, _, _, _, _, _⟩
    intro t ht k
    rw [Stmt.nonExitLabels_loop]
    induction k using Nat.strong_induction_on generalizing t with
    | ind k ih =>
      have ht_step : t ∈ whileInfStep l l' cond (semFin body) (semInf body)
          (semInf (.loop l l' l'' cond body)) := by
        rwa [semInf_loop_unfold]
      rcases mem_whileInfStep_iff.mp ht_step with
        ⟨ρ, _, tb, htb, tr, htr, _, _, hjoin, rfl⟩ | ⟨ρ, _, tb, htb, _, rfl⟩
      · cases k with
        | zero =>
          rw [InfTrace.cons_zero]
          exact Or.inl rfl
        | succ m =>
          simp only [InfTrace.cons_succ]
          by_cases hlt : m < tb.tail.length
          · have hg := FinTrace.coalesceInf_get tb tr ⟨m, Nat.lt_succ_of_lt hlt⟩
            rw [hg]
            exact Or.inr ((semFin_wellLabeled_labels hsb tb htb).2.2 m hlt)
          · have hle : tb.tail.length ≤ m := Nat.le_of_not_lt hlt
            set j := m - tb.tail.length
            have hmj : j + tb.tail.length = m := by omega
            have hd := congrFun (FinTrace.drop_coalesceInf hjoin.symm) j
            simp only [InfTrace.drop_apply, hmj] at hd
            rw [hd]
            exact ih j (by omega) tr htr
      · cases k with
        | zero =>
          rw [InfTrace.cons_zero]
          exact Or.inl rfl
        | succ m =>
          rw [InfTrace.cons_succ]
          exact Or.inr (ihb hsb tb htb m)

/-- General reachability invariant on infinite loop traces (`rem:Hoare-on-oo-traces`,
`main.tex:86-87`): if `I` is a Hoare loop invariant (`{I ∩ B} Sb {I}`), then along every infinite
trace `t ∈ ⟦while^ℓ B do^{ℓ'} Sb ^{ℓ''}⟧^∞` starting in `I`, every visited loop-head state at
label `ℓ` satisfies `I`. -/
theorem semInf_loop_invariant_at_loopHead [DecidableEq Var] {l l' l'' : L}
    {cond I : Set (Env Var Val)} {body : Stmt L Var Val}
    (hs : (Stmt.loop l l' l'' cond body).WellLabeled)
    (hinv : HoareDerivable (I ∩ cond) body I) :
    ∀ t ∈ semInf (.loop l l' l'' cond body),
      (t 0).2 ∈ I → ∀ k : ℕ, (t k).1 = l → (t k).2 ∈ I := by
  rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, hbat, hbafter, _, _, _, hlnot, _⟩
  have hsound := hoareDerivable_sound hsb hinv
  intro t ht hinit k
  induction k using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    intro hlab
    cases k with
    | zero => exact hinit
    | succ m =>
      have ht_step : t ∈ whileInfStep l l' cond (semFin body) (semInf body)
          (semInf (.loop l l' l'' cond body)) := by
        rwa [semInf_loop_unfold]
      rcases mem_whileInfStep_iff.mp ht_step with
        ⟨ρ, hcond, tb, htb, tr, htr, hbh, hbl, hjoin, rfl⟩ | ⟨ρ, _, tb, htb, _, rfl⟩
      · simp only [InfTrace.cons_zero] at hinit
        simp only [InfTrace.cons_succ] at hlab ⊢
        by_cases hlt : m < tb.tail.length
        · exfalso
          have hg := FinTrace.coalesceInf_get tb tr ⟨m, Nat.lt_succ_of_lt hlt⟩
          rw [hg] at hlab
          have hmid := (semFin_wellLabeled_labels hsb tb htb).2.2 m hlt
          rw [hlab] at hmid
          exact hlnot hmid
        · have hle : tb.tail.length ≤ m := Nat.le_of_not_lt hlt
          set j := m - tb.tail.length
          have hmj : j + tb.tail.length = m := by omega
          have hd := congrFun (FinTrace.drop_coalesceInf hjoin.symm) j
          simp only [InfTrace.drop_apply, hmj] at hd
          rw [hd] at hlab ⊢
          have htr_init : (tr 0).2 ∈ I := by
            rw [hjoin]
            exact hsound tb (by rwa [finSet_semStd]) (by rw [hbh, hbat]) (by rw [hbl, hbafter])
              ⟨by rw [hbh]; exact hinit, by rw [hbh]; exact hcond⟩
          exact ih j (by omega) tr htr htr_init hlab
      · exfalso
        simp only [InfTrace.cons_succ] at hlab
        have hmid := semInf_wellLabeled_nonExitLabels hsb tb htb m
        rw [hlab] at hmid
        exact hlnot hmid

end HoareRules

/-! ### Concrete Remark 1 example: `while x > 0 do x := x + 1;` (`main.tex:86-87`) -/

/-- The loop `while^0 (x > 0) do^1 (x := x + 1) ^2` from Remark 1 (`rem:Hoare-on-oo-traces`,
`main.tex:86-87`). -/
def remark1Loop : Stmt ℕ Unit ℤ :=
  .loop 0 1 2 { ρ | 0 < ρ () } (.assign 1 0 () (fun ρ => ρ () + 1))

/-- `remark1Loop` is well-labeled. -/
theorem remark1Loop_wellLabeled : remark1Loop.WellLabeled := by
  rw [remark1Loop, Stmt.wellLabeled_loop_iff]
  refine ⟨Stmt.wellLabeled_assign_iff.mpr (by decide), rfl, rfl,
    by decide, by decide, by decide, ?_, ?_⟩
  · simp [Stmt.nonExitLabels_assign]
  · simp [Stmt.mem_allLabels_iff, Stmt.nonExitLabels_assign, Stmt.afterLabel_assign]

/-- Derivation `{x > 0} while x > 0 do x := x + 1 {false}` from Remark 1 (`main.tex:86-87`). -/
theorem remark1_hoareDerivable :
    HoareDerivable { ρ : Env Unit ℤ | 0 < ρ () } remark1Loop ∅ := by
  have hbody : HoareDerivable ({ ρ : Env Unit ℤ | 0 < ρ () } ∩ { ρ | 0 < ρ () })
      (.assign 1 0 () (fun ρ => ρ () + 1)) { ρ : Env Unit ℤ | 0 < ρ () } := by
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ 1 0 () _) ?_
    rintro ρ' ⟨ρ, ⟨hpos, _⟩, rfl⟩
    change 0 < Function.update ρ () (ρ () + 1) ()
    simp only [Function.update_self]
    change 0 < ρ () at hpos
    omega
  refine HoareDerivable.conseq_right (HoareDerivable.loop hbody) ?_
  rintro ρ ⟨hnot, hpos⟩
  exact hnot hpos

/-- Concrete infinite trace of `remark1Loop` starting at `x = n` (for `0 < n`), visiting
`(0, n), (1, n), (0, n+1), (1, n+1), ...`. -/
def remark1Trace (n : ℤ) : InfTrace (State ℕ Unit ℤ) :=
  fun k => (k % 2, fun _ => n + (k / 2 : ℕ))

/-- For `0 < n`, `remark1Trace n` belongs to `⟦remark1Loop⟧^∞`. -/
theorem remark1Trace_mem_semInf {n : ℤ} (hn : 0 < n) :
    remark1Trace n ∈ semInf remark1Loop := by
  set S : Set (InfTrace (State ℕ Unit ℤ)) := { t | ∃ m : ℤ, 0 < m ∧ t = remark1Trace m }
  have hS : S ⊆ whileInfStep 0 1 { ρ | 0 < ρ () }
      (semFin (.assign 1 0 () (fun ρ => ρ () + 1)))
      (semInf (.assign 1 0 () (fun ρ => ρ () + 1))) S := by
    rintro t ⟨m, hm, rfl⟩
    rw [mem_whileInfStep_iff]
    refine Or.inl ⟨fun _ => m, hm, FinTrace.pair (1, fun _ => m) (0, fun _ => m + 1), ?_,
      remark1Trace (m + 1), ⟨m + 1, by omega, rfl⟩, rfl, by simp [FinTrace.pair_last], ?_, ?_⟩
    · rw [mem_semFin_assign_iff]
      refine ⟨fun _ => m, ?_⟩
      apply FinTrace.ext rfl
      simp only [FinTrace.pair_tail]
    · rw [FinTrace.pair_last]
      apply Prod.ext
      · rfl
      · funext u; simp [remark1Trace]
    · funext k
      cases k with
      | zero =>
        rw [InfTrace.cons_zero]
        apply Prod.ext
        · rfl
        · funext u; simp [remark1Trace]
      | succ k' =>
        rw [InfTrace.cons_succ]
        cases k' with
        | zero =>
          rw [FinTrace.coalesceInf_zero]
          apply Prod.ext
          · rfl
          · funext u; simp [remark1Trace]
        | succ k'' =>
          rw [FinTrace.coalesceInf_pair_succ]
          cases k'' with
          | zero =>
            rw [InfTrace.cons_zero]
            apply Prod.ext
            · rfl
            · funext u; simp [remark1Trace]
          | succ k''' =>
            rw [InfTrace.cons_succ, InfTrace.tail_apply]
            apply Prod.ext
            · simp only [remark1Trace]; omega
            · funext u
              simp only [remark1Trace]
              have hdiv : (k''' + 3) / 2 = (k''' + 1) / 2 + 1 := by omega
              rw [hdiv]
              push_cast
              omega
  rw [remark1Loop, semInf_loop_eq_gfp]
  exact OrderHom.le_gfp _ hS ⟨n, hn, rfl⟩

/-- Along every infinite trace of `remark1Loop` starting with `x > 0`, every loop-header state
satisfies `x > 0` (`rem:Hoare-on-oo-traces`, `main.tex:86-87`). -/
theorem remark1_loop_invariant :
    ∀ t ∈ semInf remark1Loop, (t 0).2 () > 0 → ∀ k : ℕ, (t k).1 = 0 → (t k).2 () > 0 := by
  have hbody : HoareDerivable ({ ρ : Env Unit ℤ | 0 < ρ () } ∩ { ρ | 0 < ρ () })
      (.assign 1 0 () (fun ρ => ρ () + 1)) { ρ : Env Unit ℤ | 0 < ρ () } := by
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ 1 0 () _) ?_
    rintro ρ' ⟨ρ, ⟨hpos, _⟩, rfl⟩
    change 0 < Function.update ρ () (ρ () + 1) ()
    simp only [Function.update_self]
    change 0 < ρ () at hpos
    omega
  exact semInf_loop_invariant_at_loopHead remark1Loop_wellLabeled hbody

/-! ### Abstract Hoare logic (`main.tex:366-369`) -/

section AbstractHoare

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Semantic validity of an abstract Hoare triple `{P#} S {Q#}` relative to a concretization
function `γ : A → Set (Env Var Val)` (`main.tex:366-369`). -/
def AbstractHoareValid [DecidableEq Var] {A : Type*} (γ : A → Set (Env Var Val))
    (P : A) (s : Stmt L Var Val) (Q : A) : Prop :=
  ⟨γ P, γ Q⟩ ∈ alphaStd s (semStd s)

/-- Under a Galois connection `⟨wp(𝔼), ⊆⟩ ⇄ ⟨A, ≤⟩`, `γ` preserves arbitrary meets, so the
abstract intersection rule is sound (`main.tex:367-368`). -/
theorem abstractHoare_inf_of_galoisConnection [DecidableEq Var] {A : Type*} [SemilatticeInf A]
    {α : Set (Env Var Val) → A} {γ : A → Set (Env Var Val)} (gc : GaloisConnection α γ)
    {P₁ P₂ Q₁ Q₂ : A} {s : Stmt L Var Val}
    (h₁ : AbstractHoareValid γ P₁ s Q₁) (h₂ : AbstractHoareValid γ P₂ s Q₂) :
    AbstractHoareValid γ (P₁ ⊓ P₂) s (Q₁ ⊓ Q₂) := by
  intro t ht hat hafter hpre
  change t.head.2 ∈ γ (P₁ ⊓ P₂) at hpre
  change t.last.2 ∈ γ (Q₁ ⊓ Q₂)
  rw [gc.u_inf] at hpre ⊢
  exact ⟨h₁ t ht hat hafter hpre.1, h₂ t ht hat hafter hpre.2⟩

/-- Counterexample showing that if `γ` is monotone but does not preserve meets, the abstract
intersection rule can fail even though `skip` satisfies each individual triple (`main.tex:368`). -/
theorem abstractHoare_inf_counterexample :
    ∃ (A : Type) (_ : SemilatticeInf A) (γ : A → Set (Env Unit Bool)) (P₁ P₂ Q₁ Q₂ : A),
      Monotone γ ∧
      AbstractHoareValid γ P₁ (Stmt.skip (0 : ℕ) 1) Q₁ ∧
      AbstractHoareValid γ P₂ (Stmt.skip (0 : ℕ) 1) Q₂ ∧
      ¬ AbstractHoareValid γ (P₁ ⊓ P₂) (Stmt.skip (0 : ℕ) 1) (Q₁ ⊓ Q₂) := by
  refine ⟨Bool × Bool, inferInstance,
    fun p => match p with
      | (false, false) => ∅
      | (true, false) => Set.univ
      | (false, true) => Set.univ
      | (true, true) => Set.univ,
    (true, true), (true, true), (true, false), (false, true), ?_, ?_, ?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      first | exact Set.empty_subset _ | exact Set.Subset.rfl |
        exact absurd ha (by decide) | exact absurd hb (by decide)
  · intro t _ _ _ _; trivial
  · intro t _ _ _ _; trivial
  · intro h
    have hmem := h (FinTrace.pair (0, fun _ => true) (1, fun _ => true))
      (by rw [finSet_semStd, mem_semFin_skip_iff]; exact ⟨fun _ => true, rfl⟩)
      rfl (by rw [FinTrace.pair_last]; rfl) trivial
    exact hmem

/-- Counterexample showing that for a Galois connection whose concretization `γ` is not
join-preserving, the abstract join rule can fail (`main.tex:368`). -/
theorem abstractHoare_join_counterexample :
    ∃ (A : Type) (_ : CompleteLattice A) (α : Set (Env Unit ℤ) → A)
      (γ : A → Set (Env Unit ℤ)) (s : Stmt ℕ Unit ℤ) (P₁ P₂ Q₁ Q₂ : A),
      GaloisConnection α γ ∧
      AbstractHoareValid γ P₁ s Q₁ ∧
      AbstractHoareValid γ P₂ s Q₂ ∧
      ¬ AbstractHoareValid γ (P₁ ⊔ P₂) s (Q₁ ⊔ Q₂) := by
  set γ : Set Bool → Set (Env Unit ℤ) := fun B =>
    { ρ | (ρ () = 0 → false ∈ B) ∧ (ρ () = 2 → true ∈ B) ∧
          (ρ () ≠ 0 → ρ () ≠ 2 → false ∈ B ∧ true ∈ B) }
  set α : Set (Env Unit ℤ) → Set Bool := fun X =>
    { b | (b = false ∧ ∃ ρ ∈ X, ρ () ≠ 2) ∨ (b = true ∧ ∃ ρ ∈ X, ρ () ≠ 0) }
  set s : Stmt ℕ Unit ℤ := .assign 0 1 () (fun ρ => if ρ () = 1 then 1 else 0)
  refine ⟨Set Bool, inferInstance, α, γ, s, {false}, {true}, {false}, {false}, ?_, ?_, ?_, ?_⟩
  · intro X B
    constructor
    · intro hsub ρ hρ
      refine ⟨fun h0 => hsub (Or.inl ⟨rfl, ρ, hρ, by omega⟩),
              fun h2 => hsub (Or.inr ⟨rfl, ρ, hρ, by omega⟩),
              fun h0 h2 => ⟨hsub (Or.inl ⟨rfl, ρ, hρ, h2⟩), hsub (Or.inr ⟨rfl, ρ, hρ, h0⟩)⟩⟩
    · rintro hsub b (⟨rfl, ρ, hρ, hne2⟩ | ⟨rfl, ρ, hρ, hne0⟩)
      · rcases hsub hρ with ⟨h0, _, hother⟩
        by_cases h : ρ () = 0
        · exact h0 h
        · exact (hother h hne2).1
      · rcases hsub hρ with ⟨_, h2, hother⟩
        by_cases h : ρ () = 2
        · exact h2 h
        · exact (hother hne0 h).2
  · intro t ht _ _ hpre
    rw [finSet_semStd, mem_semFin_assign_iff] at ht
    rcases ht with ⟨ρ, rfl⟩
    change ρ ∈ γ {false} at hpre
    have h0 : ρ () = 0 := by
      by_contra hne0
      by_cases h2 : ρ () = 2
      · have : true ∈ ({false} : Set Bool) := hpre.2.1 h2
        simp at this
      · have : true ∈ ({false} : Set Bool) := (hpre.2.2 hne0 h2).2
        simp at this
    rw [FinTrace.pair_last]
    dsimp only
    have hupd : Function.update ρ () (if ρ () = 1 then 1 else 0) () = 0 := by
      simp [Function.update_self, h0]
    exact ⟨fun _ => rfl, fun h2 => by rw [hupd] at h2; omega, fun hne0 _ => absurd hupd hne0⟩
  · intro t ht _ _ hpre
    rw [finSet_semStd, mem_semFin_assign_iff] at ht
    rcases ht with ⟨ρ, rfl⟩
    change ρ ∈ γ {true} at hpre
    have h2 : ρ () = 2 := by
      by_contra hne2
      by_cases h0 : ρ () = 0
      · have : false ∈ ({true} : Set Bool) := hpre.1 h0
        simp at this
      · have : false ∈ ({true} : Set Bool) := (hpre.2.2 h0 hne2).1
        simp at this
    rw [FinTrace.pair_last]
    dsimp only
    have hupd : Function.update ρ () (if ρ () = 1 then 1 else 0) () = 0 := by
      simp [Function.update_self, h2]
    exact ⟨fun _ => rfl, fun h2' => by rw [hupd] at h2'; omega, fun hne0 _ => absurd hupd hne0⟩
  · intro h
    set ρ₁ : Env Unit ℤ := fun _ => 1
    have hpre : ρ₁ ∈ γ ({false} ⊔ {true}) :=
      ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl, fun _ _ => ⟨Or.inl rfl, Or.inr rfl⟩⟩
    have hpost := h (FinTrace.pair (0, ρ₁) (1, Function.update ρ₁ () (if ρ₁ () = 1 then 1 else 0)))
      (by rw [finSet_semStd, mem_semFin_assign_iff]; exact ⟨ρ₁, rfl⟩)
      rfl (by rw [FinTrace.pair_last]; rfl) hpre
    rw [FinTrace.pair_last] at hpost
    dsimp only at hpost
    have hval : Function.update ρ₁ () (if ρ₁ () = 1 then 1 else 0) () = 1 := by
      simp [Function.update_self, ρ₁]
    have hmem : true ∈ ({false} ⊔ {false} : Set Bool) :=
      (hpost.2.2 (by rw [hval]; omega) (by rw [hval]; omega)).2
    simp at hmem

end AbstractHoare

end Papers.arxiv_2608_22998
