module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22998.NonstandardDomains
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Nonstandard Trace Semantics of an Imperative Language

Section 7 (`sec:nonstandard:Trace:Semantics`, `main.tex:163-235`) of Patrick Cousot,
*Nonstandard Axiomatic Semantics* (`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.seedMinus`, `seedPlus`, `BMinusLit`, `FPlusLit`: literal 1-step
  operators from eqs. `eq:def:B-delta` and `eq:def:F+delta` (`main.tex:167-217`).
- `Papers.arxiv_2608_22998.whileBackLoop`, `whileBiInfStep`, `semBack`, `semFwd`, `semBidir`,
  `semNonstd`: repaired coinductive nonstandard trace semantics matching the prose of
  `main.tex:190-195, 218-235`.

## Main results

- `Papers.arxiv_2608_22998.BMinusLit_gfp_eq_one_step`, `BMinusLit_refutes_suffix_property`,
  `FPlusLit_gfp_eq_one_step`, `FPlusLit_zero_ne_semInf`, `semBidirLit_empty_of_terminating`:
  counterexamples documenting why the literal formulas of eqs. (3), (4), and `main.tex:224-227`
  require coinductive shift-closed repair (see `README.md` `## Formalization Notes`).
- `Papers.arxiv_2608_22998.semFwd_zero_iff_semInf`: `⟦S⟧^{+0}` agrees with `⟦S⟧^∞`
  (`main.tex:219, 232`).
- `Papers.arxiv_2608_22998.semBack_wellLabeled_suffix`: every standard-part suffix starting at
  `S.atLabel` in a backward trace `τ ∈ ⟦S⟧^{-δ}` of a well-labeled statement belongs to `⟦S⟧*`.
- `Papers.arxiv_2608_22998.whileTrueSkip_semNonstd_eq` and `whileTrueSkip_fwd_bidir_nonempty`:
  `⟦while true do skip⟧^{\tilde{∞}} = ⟦while true do skip⟧^{+δ} ∪ ⟦while true do skip⟧^{-δ+δ}`
  (`main.tex:234`).
-/

public section

namespace Papers.arxiv_2608_22998

universe u v w

/-! ### Literal nonstandard loop operators from `main.tex:167-227` and counterexamples -/

section LiteralOperators

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Seed filter `Seed^{-δ}⟦S⟧ X` (`main.tex:167-168`): backward traces in `X` having at least one
loop-entry state `(l, ρ)` with `ρ ∈ cond` in the standard part and in every nonstandard part. -/
def seedMinus (δ : ℕ) (l : L) (cond : Set (Env Var Val))
    (X : Set (NatMinus δ → State L Var Val)) : Set (NatMinus δ → State L Var Val) :=
  { τ ∈ X | (∃ n : ℕ, ∃ ρ ∈ cond, τ (.std n) = (l, ρ)) ∧
      ∀ i : Fin δ, ∃ z : ℤ, ∃ ρ ∈ cond, τ (.nonstd i z) = (l, ρ) }

/-- Seed filter `Seed^{+δ}⟦S⟧ X` (`main.tex:209`): forward traces in `X` having at least one
loop-entry state `(l, ρ)` with `ρ ∈ cond` in the standard part and in every nonstandard part. -/
def seedPlus (δ : ℕ) (l : L) (cond : Set (Env Var Val))
    (X : Set (NatPlus δ → State L Var Val)) : Set (NatPlus δ → State L Var Val) :=
  { τ ∈ X | (∃ n : ℕ, ∃ ρ ∈ cond, τ (.std n) = (l, ρ)) ∧
      ∀ i : Fin δ, ∃ z : ℤ, ∃ ρ ∈ cond, τ (.nonstd i z) = (l, ρ) }

/-- Literal backward loop operator `B^{-δ}⟦S⟧` from eq. `eq:def:B-delta` (`main.tex:177-188`).
Because `X` occurs only in the ambient guard `τ ∈ seedMinus δ l cond X`, this operator is a
1-step intersection filter. -/
def BMinusLit (δ : ℕ) (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    Set (NatMinus δ → State L Var Val) →o Set (NatMinus δ → State L Var Val) where
  toFun X :=
    { τ ∈ seedMinus δ l cond X |
      (∃ ρ ∈ cond, ∃ tb ∈ bodyFin, ∃ ρ' ∉ cond,
        tb.head = (l', ρ) ∧ tb.last = (l, ρ') ∧
        BackSeq.matchesFinSuffix (fun n => τ (.std n))
          (FinTrace.cons (l, ρ) (tb.coalesce (FinTrace.pair (l, ρ') (l'', ρ'))))) ∨
      (∃ k : ℕ, ∃ ρ' ∈ cond, ∃ ρ ∈ cond, ∃ ρ'' ∈ cond,
        ∃ tb₁ ∈ bodyFin, ∃ tb₂ ∈ bodyFin,
        tb₁.head = (l', ρ') ∧ tb₁.last = (l, ρ) ∧
        tb₂.head = (l', ρ) ∧ tb₂.last = (l, ρ'') ∧
        BackSeq.matchesFinSuffix (BackSeq.dropBack k (fun n => τ (.std n)))
          ((FinTrace.cons (l, ρ') tb₁).coalesce (FinTrace.cons (l, ρ) tb₂))) }
  monotone' _ _ hXY _ hτ := ⟨⟨hXY hτ.1.1, hτ.1.2⟩, hτ.2⟩

/-- `BMinusLit` acts as intersection with a fixed set (`main.tex:177-188`). -/
theorem BMinusLit_eq_inter (δ : ℕ) (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) (X : Set (NatMinus δ → State L Var Val)) :
    BMinusLit δ l l' l'' cond bodyFin X = X ∩ BMinusLit δ l l' l'' cond bodyFin Set.univ := by
  ext τ
  constructor
  · rintro ⟨⟨hX, hseed⟩, hcond⟩
    exact ⟨hX, ⟨trivial, hseed⟩, hcond⟩
  · rintro ⟨hX, ⟨_, hseed⟩, hcond⟩
    exact ⟨⟨hX, hseed⟩, hcond⟩

/-- Because `BMinusLit` is a 1-step filter, its greatest fixpoint stabilizes in a single step. -/
theorem BMinusLit_gfp_eq_one_step (δ : ℕ) (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    (BMinusLit δ l l' l'' cond bodyFin).gfp = BMinusLit δ l l' l'' cond bodyFin Set.univ := by
  apply Set.Subset.antisymm
  · rw [← OrderHom.map_gfp]
    exact (BMinusLit δ l l' l'' cond bodyFin).monotone (Set.subset_univ _)
  · apply OrderHom.le_gfp
    have h := BMinusLit_eq_inter δ l l' l'' cond bodyFin
      (BMinusLit δ l l' l'' cond bodyFin Set.univ)
    rw [h]
    exact Set.subset_inter Set.Subset.rfl Set.Subset.rfl

/-- Concrete counterexample to the suffix property claimed in `main.tex:190-195, 260-262` under
the literal definition `BMinusLit` (`main.tex:177-188`): for `while x < 0 do x := x + 1` with
`δ = 0`, there is a trace `τ ∈ gfp BMinusLit` whose standard-part suffix starting at
`(0, fun _ => 42)` ends at `(2, fun _ => 0)` and does NOT belong to `⟦S⟧*`. -/
theorem BMinusLit_refutes_suffix_property :
    let body : Stmt ℕ Unit ℤ := .assign 1 0 () (fun ρ => ρ () + 1)
    let loop : Stmt ℕ Unit ℤ := .loop 0 1 2 { ρ | ρ () < 0 } body
    ∃ τ ∈ (BMinusLit 0 0 1 2 { ρ | ρ () < 0 } (semFin body)).gfp,
      τ (.std 4) = (0, fun _ => 42) ∧
      τ (.std 0) = (2, fun _ => 0) ∧
      BackSeq.sliceFin (fun n => τ (.std n)) 4 ∉ semFin loop := by
  intro body loop
  let τ : NatMinus 0 → State ℕ Unit ℤ := fun
    | .nonstd i _ => i.elim0
    | .std 0 => (2, fun _ => 0)
    | .std 1 => (0, fun _ => 0)
    | .std 2 => (1, fun _ => -1)
    | .std 3 => (0, fun _ => -1)
    | .std (_ + 4) => (0, fun _ => 42)
  refine ⟨τ, ?_, rfl, rfl, ?_⟩
  · rw [BMinusLit_gfp_eq_one_step]
    have hneg1 : (fun _ : Unit => (-1 : ℤ)) ∈ { ρ : Env Unit ℤ | ρ () < 0 } := by
      change (-1 : ℤ) < 0; omega
    have hnot0 : (fun _ : Unit => (0 : ℤ)) ∉ { ρ : Env Unit ℤ | ρ () < 0 } := by
      change ¬ ((0 : ℤ) < 0); omega
    refine ⟨⟨trivial, ⟨3, fun _ => -1, hneg1, rfl⟩, fun i => i.elim0⟩, Or.inl ?_⟩
    let tb : FinTrace (State ℕ Unit ℤ) := FinTrace.pair (1, fun _ => -1) (0, fun _ => 0)
    refine ⟨fun _ => -1, hneg1, tb, ?_, fun _ => 0, hnot0, rfl, by simp [tb], ?_⟩
    · rw [mem_semFin_assign_iff]
      refine ⟨fun _ => -1, ?_⟩
      apply FinTrace.ext rfl
      simp only [tb, FinTrace.pair_tail]
    · intro i
      rcases i with ⟨k, hk⟩
      have hk4 : k < 4 := by
        simpa [tb, FinTrace.cons_length, FinTrace.coalesce_length, FinTrace.pair_length] using hk
      interval_cases k
      · rw [FinTrace.get_zero]; rfl
      · rw [FinTrace.get_succ _ 0 (by simp [tb])]; rfl
      · rw [FinTrace.get_succ _ 1 (by simp [tb])]; rfl
      · rw [FinTrace.get_succ _ 2 (by simp [tb])]; rfl
  · intro hmem
    rw [← semFin_loop_unfold, mem_whileFinStep_iff] at hmem
    rcases hmem with ⟨ρ, hnot, heq⟩ | ⟨ρ, hcond, _, _, _, _, _, _, _, heq⟩
    · have hlen := congrArg FinTrace.length heq
      simp only [BackSeq.sliceFin_length, FinTrace.pair_length] at hlen
      omega
    · have hhead := congrArg FinTrace.head heq
      simp only [BackSeq.sliceFin_head, FinTrace.cons_head] at hhead
      have hρ : ρ () = 42 := by
        have := congrFun (congrArg Prod.snd hhead) ()
        simpa [τ] using this.symm
      change ρ () < 0 at hcond
      omega

/-- Literal forward loop operator `F^{+δ}⟦S⟧` from eq. `eq:def:F+delta` (`main.tex:208-217`).
Because `X` occurs only in `seedPlus δ l cond X`, this operator also stabilizes in 1 step. -/
def FPlusLit (δ : ℕ) (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) :
    Set (NatPlus δ → State L Var Val) →o Set (NatPlus δ → State L Var Val) where
  toFun X :=
    { τ ∈ seedPlus δ l cond X |
      ∃ k : ℕ, ∃ ρ ∈ cond, τ (.std k) = (l, ρ) ∧
        (k = 0 ∨ ∃ ρ' ∈ cond, ∃ tb₁ ∈ bodyFin,
          tb₁.head = (l', ρ') ∧ tb₁.last = (l, ρ) ∧
          tb₁.tail.length + 1 ≤ k ∧
          ∀ i : Fin (FinTrace.cons (l, ρ') tb₁).length,
            τ (.std (k - (tb₁.tail.length + 1) + i.val)) = (FinTrace.cons (l, ρ') tb₁).get i) ∧
        ((∃ tb₂ ∈ bodyFin, ∃ ρ'' ∈ cond,
            tb₂.head = (l', ρ) ∧ tb₂.last = (l, ρ'') ∧
            ∀ i : Fin tb₂.length, τ (.std (k + 1 + i.val)) = tb₂.get i) ∨
         (∃ tb ∈ bodyInf, tb 0 = (l', ρ) ∧ ∀ n : ℕ, τ (.std (k + 1 + n)) = tb n)) }
  monotone' _ _ hXY _ hτ := ⟨⟨hXY hτ.1.1, hτ.1.2⟩, hτ.2⟩

/-- `FPlusLit` acts as intersection with a fixed set (`main.tex:208-217`). -/
theorem FPlusLit_eq_inter (δ : ℕ) (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) (X : Set (NatPlus δ → State L Var Val)) :
    FPlusLit δ l l' cond bodyFin bodyInf X =
      X ∩ FPlusLit δ l l' cond bodyFin bodyInf Set.univ := by
  ext τ
  constructor
  · rintro ⟨⟨hX, hseed⟩, hcond⟩
    exact ⟨hX, ⟨trivial, hseed⟩, hcond⟩
  · rintro ⟨hX, ⟨_, hseed⟩, hcond⟩
    exact ⟨⟨hX, hseed⟩, hcond⟩

/-- Because `FPlusLit` is a 1-step filter, its greatest fixpoint stabilizes in a single step. -/
theorem FPlusLit_gfp_eq_one_step (δ : ℕ) (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) :
    (FPlusLit δ l l' cond bodyFin bodyInf).gfp =
      FPlusLit δ l l' cond bodyFin bodyInf Set.univ := by
  apply Set.Subset.antisymm
  · rw [← OrderHom.map_gfp]
    exact (FPlusLit δ l l' cond bodyFin bodyInf).monotone (Set.subset_univ _)
  · apply OrderHom.le_gfp
    have h := FPlusLit_eq_inter δ l l' cond bodyFin bodyInf
      (FPlusLit δ l l' cond bodyFin bodyInf Set.univ)
    rw [h]
    exact Set.subset_inter Set.Subset.rfl Set.Subset.rfl

/-- Concrete counterexample to the literal equality `gfp F^{+0}⟦S⟧ = gfp F^∞⟦S⟧` claimed at
`main.tex:219, 232`: for `while true do skip`, `FPlusLit 0` admits a trace whose first iteration
is valid followed by garbage states `(2, ())`, which does not belong to `⟦while true do skip⟧^∞`. -/
theorem FPlusLit_zero_ne_semInf :
    let body : Stmt ℕ Unit Unit := .skip 1 0
    let loop : Stmt ℕ Unit Unit := .loop 0 1 2 Set.univ body
    ∃ τ ∈ (FPlusLit 0 0 1 Set.univ (semFin body) (semInf body)).gfp,
      (fun n : ℕ => τ (.std n)) ∉ semInf loop := by
  intro body loop
  let u : Env Unit Unit := fun _ => ()
  let τ : NatPlus 0 → State ℕ Unit Unit := fun
    | .nonstd i _ => i.elim0
    | .std 0 => (0, u)
    | .std 1 => (1, u)
    | .std 2 => (0, u)
    | .std (_ + 3) => (2, u)
  refine ⟨τ, ?_, ?_⟩
  · rw [FPlusLit_gfp_eq_one_step]
    refine ⟨⟨trivial, ⟨0, u, trivial, rfl⟩, fun i => i.elim0⟩,
      0, u, trivial, rfl, Or.inl rfl, Or.inl ?_⟩
    refine ⟨FinTrace.pair (1, u) (0, u), mem_semFin_skip_iff.mpr ⟨u, rfl⟩,
      u, trivial, rfl, by simp [FinTrace.pair_last], ?_⟩
    intro i
    rcases i with ⟨k, hk⟩
    have hk2 : k < 2 := by simpa [FinTrace.pair_length] using hk
    interval_cases k
    · rw [FinTrace.get_zero]; rfl
    · rw [FinTrace.get_succ _ 0 (by simp)]; rfl
  · intro hmem
    have hstep : (fun n : ℕ => τ (.std n)) ∈
        whileInfStep 0 1 Set.univ (semFin body) (semInf body) (semInf loop) := by
      rwa [semInf_loop_unfold]
    rcases mem_whileInfStep_iff.mp hstep with
      ⟨ρ, _, tb, htb, tr, htr, hbh, _, hjoin, heq⟩ | ⟨_, _, tb, htb, _, _⟩
    · rw [mem_semFin_skip_iff] at htb
      rcases htb with ⟨ρb, rfl⟩
      have htr1 : tr 1 = (2, u) := by
        have h3 := congrFun heq 3
        simp only [InfTrace.cons_succ, FinTrace.coalesceInf_pair_succ, InfTrace.tail_apply] at h3
        exact h3.symm
      have htr_step : tr ∈ whileInfStep 0 1 Set.univ (semFin body) (semInf body) (semInf loop) := by
        rwa [semInf_loop_unfold]
      rcases mem_whileInfStep_iff.mp htr_step with
        ⟨_, _, tb', htb', _, _, hbh', _, _, heq'⟩ | ⟨_, _, tb', htb', _, _⟩
      · have h1 := congrFun heq' 1
        simp only [InfTrace.cons_succ, FinTrace.coalesceInf_zero] at h1
        rw [htr1, hbh'] at h1
        have hfst : (2 : ℕ) = 1 := congrArg Prod.fst h1
        omega
      · rw [semInf_skip] at htb'; exact htb'
    · rw [semInf_skip] at htb; exact htb

/-- Counterexample for the literal gluing definition of `⟦S⟧^{-δ+δ'}` (`main.tex:224-227`):
if every trace in `T_back` terminates at exit label `l'' ≠ l` at index `std 0`, then no trace in
`T_back` can share a loop-entry state `(l, ρ)` at `std 0` with `T_fwd`. -/
theorem semBidirLit_empty_of_terminating {δ δ' : ℕ} {l l'' : L} (hne : l'' ≠ l)
    (T_back : Set (NatMinus δ → State L Var Val))
    (T_fwd : Set (NatPlus δ' → State L Var Val))
    (hterm : ∀ τ ∈ T_back, (τ (.std 0)).1 = l'') :
    { τ : NatBidir δ δ' → State L Var Val |
      ∃ τ₁ ∈ T_back, ∃ τ₂ ∈ T_fwd, ∃ ρ : Env Var Val,
        τ₁ (.std 0) = (l, ρ) ∧ τ₂ (.std 0) = (l, ρ) ∧ τ = NatBidir.glue τ₁ τ₂ } = ∅ := by
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro τ₁ hτ₁ _ _ ρ h1 _ _
  exact hne ((hterm τ₁ hτ₁).symm.trans (congrArg Prod.fst h1))

end LiteralOperators

/-! ### Repaired coinductive nonstandard trace semantics (`main.tex:190-195, 218-235`) -/

section RepairedNonstandardSemantics

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Coinductive backward loop-prefix operator `B^{back}⟦S⟧` on `BackSeq State` (`ℕ^{-0} → Σ`):
a backward sequence ends with a valid body execution `⟨ℓ, ρ⟩ ⟨ℓ', ρ⟩ σ_b ⟨ℓ, ρ'⟩` (`ρ ∈ cond`)
and its backward-shifted prefix belongs to `X`. -/
def whileBackLoopStep (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    Set (BackSeq (State L Var Val)) →o Set (BackSeq (State L Var Val)) where
  toFun X :=
    { τ | ∃ ρ ∈ cond, ∃ tb ∈ bodyFin,
        tb.head = (l', ρ) ∧ tb.last.1 = l ∧
        BackSeq.matchesFinSuffix τ (FinTrace.cons (l, ρ) tb) ∧
        BackSeq.dropBack (tb.tail.length + 1) τ ∈ X }
  monotone' _ _ hXY _ hτ := by
    rcases hτ with ⟨ρ, hρ, tb, htb, h1, h2, h3, h4⟩
    exact ⟨ρ, hρ, tb, htb, h1, h2, h3, hXY h4⟩

/-- Greatest fixpoint of `whileBackLoopStep`: backward-infinite sequences of valid loop
iterations ending at a loop-entry state `(l, ρ')`. -/
def whileBackLoop (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) : Set (BackSeq (State L Var Val)) :=
  (whileBackLoopStep l l' cond bodyFin).gfp

/-- Coinductive bi-infinite loop operator `G_ℤ⟦S⟧` on `BiSeq State` (`ℤ → Σ`), pointed at `0 : ℤ`:
position `0` is a loop-entry state `(l, ρ)` with `ρ ∈ cond`, preceded and followed by valid body
executions whose shifted traces remain in `X` (`main.tex:180-185, 193-195`). -/
def whileBiInfStep (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    Set (BiSeq (State L Var Val)) →o Set (BiSeq (State L Var Val)) where
  toFun X :=
    { τ | ∃ ρ' ∈ cond, ∃ ρ ∈ cond, ∃ ρ'' ∈ cond,
        ∃ tb₁ ∈ bodyFin, ∃ tb₂ ∈ bodyFin,
        tb₁.head = (l', ρ') ∧ tb₁.last = (l, ρ) ∧
        tb₂.head = (l', ρ) ∧ tb₂.last = (l, ρ'') ∧
        BiSeq.matchesFinAt τ (-(tb₁.tail.length + 1 : ℤ)) (FinTrace.cons (l, ρ') tb₁) ∧
        BiSeq.matchesFinAt τ 0 (FinTrace.cons (l, ρ) tb₂) ∧
        BiSeq.shift (-(tb₁.tail.length + 1 : ℤ)) τ ∈ X ∧
        BiSeq.shift (tb₂.tail.length + 1 : ℤ) τ ∈ X }
  monotone' _ _ hXY _ hτ := by
    rcases hτ with ⟨ρ', hρ', ρ, hρ, ρ'', hρ'', tb₁, htb₁, tb₂, htb₂,
      h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨ρ', hρ', ρ, hρ, ρ'', hρ'', tb₁, htb₁, tb₂, htb₂,
      h1, h2, h3, h4, h5, h6, hXY h7, hXY h8⟩

/-- Valid bi-infinite loop traces on a nonstandard copy `ℤ → Σ`: some shift belongs to
`gfp whileBiInfStep`. -/
def whileNonstdPartLoop (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) : Set (BiSeq (State L Var Val)) :=
  { σ | ∃ k : ℤ, BiSeq.shift k σ ∈ (whileBiInfStep l l' cond bodyFin).gfp }

/-- Valid forward nonstandard `ℤ`-part traces: either a bi-infinite loop trace (4.b) or a
backward-infinite loop prefix followed by a nonterminating body execution (4.c)
(`main.tex:212-215`). -/
def whileNonstdPartFwd (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) : Set (BiSeq (State L Var Val)) :=
  whileNonstdPartLoop l l' cond bodyFin ∪
    { σ | ∃ k : ℤ, ∃ ρ ∈ cond, ∃ tb ∈ bodyInf,
        tb 0 = (l', ρ) ∧ σ k = (l, ρ) ∧
        (fun n : ℕ => σ (k - n)) ∈ whileBackLoop l l' cond bodyFin ∧
        ∀ n : ℕ, σ (k + (n + 1 : ℕ)) = tb n }

/-- Repaired backward terminating trace semantics `⟦S⟧^{-δ} ⊆ (ℕ^{-δ} → Σ)`
(`main.tex:177-195`). -/
def semBack [DecidableEq Var] (δ : ℕ) :
    Stmt L Var Val → Set (NatMinus δ → State L Var Val)
  | .skip _ _ => ∅
  | .assign _ _ _ _ => ∅
  | .seq s₁ s₂ =>
      semBack δ s₂ ∪
        { τ | ∃ τ₁ ∈ semBack δ s₁, ∃ t₂ ∈ semFin s₂,
            τ₁ (.std 0) = t₂.head ∧
            (∀ i z, τ (.nonstd i z) = τ₁ (.nonstd i z)) ∧
            BackSeq.matchesFinSuffix (fun n => τ (.std n)) t₂ ∧
            BackSeq.dropBack t₂.tail.length (fun n => τ (.std n)) = fun n => τ₁ (.std n) }
  | .loop l l' l'' cond body =>
      { τ | ∃ ρ' ∉ cond,
          BackSeq.matchesFinSuffix (fun n => τ (.std n)) (FinTrace.pair (l, ρ') (l'', ρ')) ∧
          BackSeq.dropBack 1 (fun n => τ (.std n)) ∈ whileBackLoop l l' cond (semFin body) ∧
          ∀ i : Fin δ, (fun z => τ (.nonstd i z)) ∈ whileNonstdPartLoop l l' cond (semFin body) } ∪
      { τ | ∃ τb ∈ semBack δ body, ∃ tr ∈ semFin (.loop l l' l'' cond body),
          τb (.std 0) = tr.head ∧
          (∀ i z, τ (.nonstd i z) = τb (.nonstd i z)) ∧
          BackSeq.matchesFinSuffix (fun n => τ (.std n)) tr ∧
          BackSeq.dropBack tr.tail.length (fun n => τ (.std n)) = fun n => τb (.std n) }

/-- Repaired nonstandard forward trace semantics `⟦S⟧^{+δ'} ⊆ (ℕ^{+δ'} → Σ)`
(`main.tex:197-220`). -/
def semFwd [DecidableEq Var] (δ' : ℕ) :
    Stmt L Var Val → Set (NatPlus δ' → State L Var Val)
  | .skip _ _ => ∅
  | .assign _ _ _ _ => ∅
  | .seq s₁ s₂ =>
      semFwd δ' s₁ ∪
        { τ | ∃ t₁ ∈ semFin s₁, ∃ τ₂ ∈ semFwd δ' s₂,
            t₁.last = τ₂ (.std 0) ∧
            (fun n => τ (.std n)) = t₁.coalesceInf (fun n => τ₂ (.std n)) ∧
            ∀ i z, τ (.nonstd i z) = τ₂ (.nonstd i z) }
  | .loop l l' l'' cond body =>
      { τ | (fun n => τ (.std n)) ∈ semInf (.loop l l' l'' cond body) ∧
          ∀ i : Fin δ', (fun z => τ (.nonstd i z)) ∈
            whileNonstdPartFwd l l' cond (semFin body) (semInf body) }

/-- Non-terminating backward loop prefixes on `ℕ^{-δ}` ending at `(l, ρ)` (used to glue
backward/forward traces `⟦S⟧^{-δ+δ'}` without requiring termination at `l''`). -/
def semBackLoop [DecidableEq Var] (δ : ℕ) (l l' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) : Set (NatMinus δ → State L Var Val) :=
  { τ | (fun n => τ (.std n)) ∈ whileBackLoop l l' cond (semFin body) ∧
      ∀ i : Fin δ, (fun z => τ (.nonstd i z)) ∈ whileNonstdPartLoop l l' cond (semFin body) }

/-- Repaired backward/forward nonstandard trace semantics `⟦S⟧^{-δ+δ'} ⊆ (ℕ^{-δ+δ'} → Σ)`
(`main.tex:222-228`), gluing a non-terminating backward loop prefix with a forward trace at a
shared loop-entry state `(l, ρ)`. -/
def semBidir [DecidableEq Var] (δ δ' : ℕ) :
    Stmt L Var Val → Set (NatBidir δ δ' → State L Var Val)
  | .skip _ _ => ∅
  | .assign _ _ _ _ => ∅
  | .seq s₁ s₂ => semBidir δ δ' s₁ ∪ semBidir δ δ' s₂
  | .loop l l' l'' cond body =>
      semBidir δ δ' body ∪
        { τ | ∃ τ₁ ∈ semBackLoop δ l l' cond body,
            ∃ τ₂ ∈ semFwd δ' (.loop l l' l'' cond body),
            ∃ ρ : Env Var Val,
              τ₁ (.std 0) = (l, ρ) ∧ τ₂ (.std 0) = (l, ρ) ∧ τ = NatBidir.glue τ₁ τ₂ }

/-- Combined nonstandard trace semantics
`⟦S⟧^{\tilde{∞}} ≜ ⟦S⟧* ∪ ⟦S⟧^{-δ} ∪ ⟦S⟧^{+δ'} ∪ ⟦S⟧^{-δ+δ'}` (`main.tex:234`). -/
def semNonstd [DecidableEq Var] (δ δ' : ℕ) (s : Stmt L Var Val) :
    Set (NonstdTrace δ δ' (State L Var Val)) :=
  (NonstdTrace.fin '' semFin s) ∪
  (NonstdTrace.back '' semBack δ s) ∪
  (NonstdTrace.fwd '' semFwd δ' s) ∪
  (NonstdTrace.bidir '' semBidir δ δ' s)

@[simp]
theorem fin_mem_semNonstd [DecidableEq Var] {δ δ' : ℕ} {s : Stmt L Var Val}
    {t : FinTrace (State L Var Val)} :
    NonstdTrace.fin t ∈ semNonstd δ δ' s ↔ t ∈ semFin s := by
  simp [semNonstd]

@[simp]
theorem back_mem_semNonstd [DecidableEq Var] {δ δ' : ℕ} {s : Stmt L Var Val}
    {t : NatMinus δ → State L Var Val} :
    NonstdTrace.back t ∈ semNonstd δ δ' s ↔ t ∈ semBack δ s := by
  simp [semNonstd]

@[simp]
theorem fwd_mem_semNonstd [DecidableEq Var] {δ δ' : ℕ} {s : Stmt L Var Val}
    {t : NatPlus δ' → State L Var Val} :
    NonstdTrace.fwd t ∈ semNonstd δ δ' s ↔ t ∈ semFwd δ' s := by
  simp [semNonstd]

@[simp]
theorem bidir_mem_semNonstd [DecidableEq Var] {δ δ' : ℕ} {s : Stmt L Var Val}
    {t : NatBidir δ δ' → State L Var Val} :
    NonstdTrace.bidir t ∈ semNonstd δ δ' s ↔ t ∈ semBidir δ δ' s := by
  simp [semNonstd]

@[simp]
theorem semBack_skip [DecidableEq Var] (δ : ℕ) (l l' : L) :
    semBack (Var := Var) (Val := Val) δ (.skip l l') = ∅ := by rfl

@[simp]
theorem semBack_assign [DecidableEq Var] (δ : ℕ) (l l' : L) (x : Var) (rhs : Env Var Val → Val) :
    semBack δ (.assign l l' x rhs) = ∅ := by rfl

/-- Membership characterization of `whileBackLoopStep`. -/
theorem mem_whileBackLoopStep_iff {l l' : L} {cond : Set (Env Var Val)}
    {bodyFin : Set (FinTrace (State L Var Val))}
    {X : Set (BackSeq (State L Var Val))} {τ : BackSeq (State L Var Val)} :
    τ ∈ whileBackLoopStep l l' cond bodyFin X ↔
      ∃ ρ ∈ cond, ∃ tb ∈ bodyFin,
        tb.head = (l', ρ) ∧ tb.last.1 = l ∧
        BackSeq.matchesFinSuffix τ (FinTrace.cons (l, ρ) tb) ∧
        BackSeq.dropBack (tb.tail.length + 1) τ ∈ X := by
  rfl

/-- Coinduction principle for `whileBackLoop`. -/
theorem le_whileBackLoop {l l' : L} {cond : Set (Env Var Val)}
    {bodyFin : Set (FinTrace (State L Var Val))} {X : Set (BackSeq (State L Var Val))}
    (hX : X ⊆ whileBackLoopStep l l' cond bodyFin X) :
    X ⊆ whileBackLoop l l' cond bodyFin :=
  OrderHom.le_gfp _ hX

/-- Unfolding characterization of `whileBackLoop`. -/
theorem mem_whileBackLoop_unfold {l l' : L} {cond : Set (Env Var Val)}
    {bodyFin : Set (FinTrace (State L Var Val))} {τ : BackSeq (State L Var Val)} :
    τ ∈ whileBackLoop l l' cond bodyFin ↔
      τ ∈ whileBackLoopStep l l' cond bodyFin (whileBackLoop l l' cond bodyFin) :=
  Set.ext_iff.mp (OrderHom.map_gfp (whileBackLoopStep l l' cond bodyFin)).symm τ

/-- Membership characterization of `whileBiInfStep`. -/
theorem mem_whileBiInfStep_iff {l l' : L} {cond : Set (Env Var Val)}
    {bodyFin : Set (FinTrace (State L Var Val))}
    {X : Set (BiSeq (State L Var Val))} {τ : BiSeq (State L Var Val)} :
    τ ∈ whileBiInfStep l l' cond bodyFin X ↔
      ∃ ρ' ∈ cond, ∃ ρ ∈ cond, ∃ ρ'' ∈ cond,
        ∃ tb₁ ∈ bodyFin, ∃ tb₂ ∈ bodyFin,
        tb₁.head = (l', ρ') ∧ tb₁.last = (l, ρ) ∧
        tb₂.head = (l', ρ) ∧ tb₂.last = (l, ρ'') ∧
        BiSeq.matchesFinAt τ (-(tb₁.tail.length + 1 : ℤ)) (FinTrace.cons (l, ρ') tb₁) ∧
        BiSeq.matchesFinAt τ 0 (FinTrace.cons (l, ρ) tb₂) ∧
        BiSeq.shift (-(tb₁.tail.length + 1 : ℤ)) τ ∈ X ∧
        BiSeq.shift (tb₂.tail.length + 1 : ℤ) τ ∈ X := by
  rfl

/-- Any element of `(whileBiInfStep l l' cond bodyFin).gfp` belongs to `whileNonstdPartFwd`. -/
theorem mem_whileNonstdPartFwd_of_gfp {l l' : L} {cond : Set (Env Var Val)}
    {bodyFin : Set (FinTrace (State L Var Val))}
    {bodyInf : Set (InfTrace (State L Var Val))} {σ : BiSeq (State L Var Val)}
    (h : σ ∈ (whileBiInfStep l l' cond bodyFin).gfp) :
    σ ∈ whileNonstdPartFwd l l' cond bodyFin bodyInf :=
  Or.inl ⟨0, by simpa using h⟩

/-- Membership characterization of `semBack` for a `while` loop. -/
theorem mem_semBack_loop_iff [DecidableEq Var] {δ : ℕ} {l l' l'' : L} {cond : Set (Env Var Val)}
    {body : Stmt L Var Val} {τ : NatMinus δ → State L Var Val} :
    τ ∈ semBack δ (.loop l l' l'' cond body) ↔
      (∃ ρ' ∉ cond,
          BackSeq.matchesFinSuffix (fun n => τ (.std n)) (FinTrace.pair (l, ρ') (l'', ρ')) ∧
          BackSeq.dropBack 1 (fun n => τ (.std n)) ∈ whileBackLoop l l' cond (semFin body) ∧
          ∀ i : Fin δ, (fun z => τ (.nonstd i z)) ∈ whileNonstdPartLoop l l' cond (semFin body)) ∨
      (∃ τb ∈ semBack δ body, ∃ tr ∈ semFin (.loop l l' l'' cond body),
          τb (.std 0) = tr.head ∧
          (∀ i z, τ (.nonstd i z) = τb (.nonstd i z)) ∧
          BackSeq.matchesFinSuffix (fun n => τ (.std n)) tr ∧
          BackSeq.dropBack tr.tail.length (fun n => τ (.std n)) = fun n => τb (.std n)) := by
  rfl

/-- Membership characterization of `semFwd` for a `while` loop. -/
theorem mem_semFwd_loop_iff [DecidableEq Var] {δ' : ℕ} {l l' l'' : L} {cond : Set (Env Var Val)}
    {body : Stmt L Var Val} {τ : NatPlus δ' → State L Var Val} :
    τ ∈ semFwd δ' (.loop l l' l'' cond body) ↔
      (fun n => τ (.std n)) ∈ semInf (.loop l l' l'' cond body) ∧
      ∀ i : Fin δ', (fun z => τ (.nonstd i z)) ∈
        whileNonstdPartFwd l l' cond (semFin body) (semInf body) := by
  rfl

/-- Membership characterization of `semBidir` for a `while` loop. -/
theorem mem_semBidir_loop_iff [DecidableEq Var] {δ δ' : ℕ} {l l' l'' : L}
    {cond : Set (Env Var Val)} {body : Stmt L Var Val} {τ : NatBidir δ δ' → State L Var Val} :
    τ ∈ semBidir δ δ' (.loop l l' l'' cond body) ↔
      τ ∈ semBidir δ δ' body ∨
        ∃ τ₁ ∈ semBackLoop δ l l' cond body,
          ∃ τ₂ ∈ semFwd δ' (.loop l l' l'' cond body),
          ∃ ρ : Env Var Val,
            τ₁ (.std 0) = (l, ρ) ∧ τ₂ (.std 0) = (l, ρ) ∧ τ = NatBidir.glue τ₁ τ₂ := by
  rfl

/-- Membership characterization of `semBackLoop`. -/
theorem mem_semBackLoop_iff [DecidableEq Var] {δ : ℕ} {l l' : L} {cond : Set (Env Var Val)}
    {body : Stmt L Var Val} {τ : NatMinus δ → State L Var Val} :
    τ ∈ semBackLoop δ l l' cond body ↔
      (fun n => τ (.std n)) ∈ whileBackLoop l l' cond (semFin body) ∧
      ∀ i : Fin δ, (fun z => τ (.nonstd i z)) ∈ whileNonstdPartLoop l l' cond (semFin body) := by
  rfl

/-- Standard-case coincidence `⟦S⟧^{+0} = ⟦S⟧^∞` (`main.tex:219, 232`): under the order
isomorphism `NatPlus 0 ≃o ℕ`, repaired `semFwd 0 s` coincides with `semInf s` for every statement
`s`. -/
theorem semFwd_zero_iff_semInf [DecidableEq Var] (s : Stmt L Var Val)
    (τ : NatPlus 0 → State L Var Val) :
    τ ∈ semFwd 0 s ↔ (fun n : ℕ => τ (.std n)) ∈ semInf s := by
  induction s generalizing τ with
  | skip l l' =>
    simp [semFwd, semInf_skip]
  | assign l l' x rhs =>
    simp [semFwd, semInf_assign]
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [semFwd, Set.mem_union, Set.mem_ofPred_eq, mem_semInf_seq_iff]
    constructor
    · rintro (h1 | ⟨t₁, ht₁, τ₂, hτ₂, hjoin, hcoal, _⟩)
      · exact Or.inl ((ih₁ τ).mp h1)
      · exact Or.inr ⟨t₁, ht₁, fun n => τ₂ (.std n), (ih₂ τ₂).mp hτ₂, hjoin, hcoal⟩
    · rintro (h1 | ⟨t₁, ht₁, t₂, ht₂, hjoin, hcoal⟩)
      · exact Or.inl ((ih₁ τ).mpr h1)
      · let τ₂ : NatPlus 0 → State L Var Val := fun
          | .std n => t₂ n
          | .nonstd i _ => i.elim0
        refine Or.inr ⟨t₁, ht₁, τ₂, (ih₂ τ₂).mpr ht₂, hjoin, hcoal, fun i => i.elim0⟩
  | loop l l' l'' cond body _ =>
    simp only [semFwd, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩

/-! ### Key backward-suffix theorem for well-labeled statements -/

/-- Helper: every non-final state in a backward loop prefix has label in `{l} ∪ body.nonExitLabels`,
and every state at label `l` yields a finite slice that coalesces with any valid loop tail into
`⟦while l l' l'' cond body⟧*`. -/
private theorem whileBackLoop_labels_and_suffix [DecidableEq Var]
    {l l' l'' : L} {cond : Set (Env Var Val)} {body : Stmt L Var Val}
    (hs : (Stmt.loop l l' l'' cond body).WellLabeled) :
    ∀ (k : ℕ) (τ : BackSeq (State L Var Val)),
      τ ∈ whileBackLoop l l' cond (semFin body) →
      (τ k).1 ∈ ({l} ∪ body.nonExitLabels : Set L) ∧
      ((τ k).1 = l → ∀ t_end ∈ semFin (.loop l l' l'' cond body),
        τ 0 = t_end.head → (BackSeq.sliceFin τ k).coalesce t_end ∈
          semFin (.loop l l' l'' cond body)) := by
  rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, _, _, _, _, _, hlnot, _⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hτ
    have hstep := mem_whileBackLoop_unfold.mp hτ
    rcases mem_whileBackLoopStep_iff.mp hstep with ⟨ρ, hcond, tb, htb, hbh, hbl, hmatch, hdrop⟩
    set d := tb.tail.length + 1
    have hτ0 : τ 0 = tb.last := by
      have hm := hmatch ⟨d, by simp [FinTrace.length_eq_succ, d]⟩
      have hlen : (FinTrace.cons (l, ρ) tb).tail.length = d := by
        simp [FinTrace.cons_tail, d]
      rw [hlen, Nat.sub_self] at hm
      rw [hm]
      have hg := FinTrace.get_cons_succ (l, ρ) tb ⟨tb.tail.length, Nat.lt_succ_self _⟩
      simpa [d, FinTrace.get_last] using hg
    have hτd : τ d = (l, ρ) := by
      have hm := hmatch ⟨0, (FinTrace.cons (l, ρ) tb).length_pos⟩
      have hlen : (FinTrace.cons (l, ρ) tb).tail.length = d := by
        simp [FinTrace.cons_tail, d]
      rw [hlen, Nat.sub_zero, FinTrace.get_zero, FinTrace.cons_head] at hm
      exact hm
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨Or.inl (by rw [hτ0, hbl]; exact Set.mem_singleton l), fun _ t_end ht_end hjoin => ?_⟩
      have hcoal : (BackSeq.sliceFin τ 0).coalesce t_end = t_end := by
        apply FinTrace.ext
        · simpa [BackSeq.sliceFin_head, FinTrace.coalesce_head] using hjoin
        · simp [FinTrace.coalesce_tail, BackSeq.sliceFin_zero_tail]
      rwa [hcoal]
    · by_cases hlt : k < d
      · have hidx_lt : tb.tail.length - k < tb.tail.length := by omega
        have hm := hmatch ⟨d - k, by simp [FinTrace.length_eq_succ, d]⟩
        have hlen : (FinTrace.cons (l, ρ) tb).tail.length = d := by
          simp [FinTrace.cons_tail, d]
        have hsub : d - (d - k) = k := by omega
        rw [hlen, hsub] at hm
        have hdk : d - k = (tb.tail.length - k) + 1 := by omega
        have hget : (FinTrace.cons (l, ρ) tb).get
            ⟨d - k, by simp [FinTrace.length_eq_succ, d]⟩ =
            tb.get ⟨tb.tail.length - k, Nat.lt_succ_of_lt hidx_lt⟩ := by
          have hi : tb.tail.length - k < tb.length := Nat.lt_succ_of_lt hidx_lt
          have h1 : (FinTrace.cons (l, ρ) tb).get
              ⟨d - k, by simp [FinTrace.length_eq_succ, d]⟩ =
              (FinTrace.cons (l, ρ) tb).get
              ⟨(tb.tail.length - k) + 1, Nat.succ_lt_succ hi⟩ := by
            congr 1; exact Fin.ext hdk
          rw [h1]
          exact FinTrace.get_cons_succ (l, ρ) tb ⟨tb.tail.length - k, hi⟩
        rw [hget] at hm
        have hmid := (semFin_wellLabeled_labels hsb tb htb).2.2 (tb.tail.length - k) hidx_lt
        rw [← hm] at hmid
        refine ⟨Or.inr hmid, fun hlab => absurd (hlab ▸ hmid) hlnot⟩
      · have hle : d ≤ k := Nat.le_of_not_lt hlt
        set k' := k - d
        have hk'lt : k' < k := by omega
        have hkd : k' + d = k := by omega
        have hih := ih k' hk'lt (BackSeq.dropBack d τ) hdrop
        have hval : BackSeq.dropBack d τ k' = τ k := by
          rw [BackSeq.dropBack_apply, hkd]
        refine ⟨by rw [← hval]; exact hih.1, fun hlab t_end ht_end hjoin => ?_⟩
        have hlab' : (BackSeq.dropBack d τ k').1 = l := by rw [hval]; exact hlab
        have hnew_end : FinTrace.cons (l, ρ) (tb.coalesce t_end) ∈
            semFin (.loop l l' l'' cond body) := by
          rw [← semFin_loop_unfold, mem_whileFinStep_iff]
          exact Or.inr ⟨ρ, hcond, tb, htb, t_end, ht_end, hbh, hbl, by rw [← hτ0, hjoin], rfl⟩
        have hjoin' : BackSeq.dropBack d τ 0 = (FinTrace.cons (l, ρ) (tb.coalesce t_end)).head := by
          rw [BackSeq.dropBack_apply, Nat.zero_add, hτd, FinTrace.cons_head]
        have hres := hih.2 hlab' (FinTrace.cons (l, ρ) (tb.coalesce t_end)) hnew_end hjoin'
        have hslice := BackSeq.sliceFin_coalesce_of_matchesFinSuffix hmatch (k := k)
          (by simp [FinTrace.cons_tail]; omega)
        have hlen_c : (FinTrace.cons (l, ρ) tb).tail.length = d := by simp [FinTrace.cons_tail, d]
        rw [hlen_c] at hslice
        have heq_coal : (BackSeq.sliceFin τ k).coalesce t_end =
            (BackSeq.sliceFin (BackSeq.dropBack d τ) k').coalesce
              (FinTrace.cons (l, ρ) (tb.coalesce t_end)) := by
          rw [hslice, FinTrace.coalesce_assoc]
          rfl
        rwa [heq_coal]

/-- Every backward trace `τ ∈ ⟦S⟧^{-δ}` of a well-labeled statement satisfies the label
invariant on its standard part `ℕ^{-0}`: `τ (.std 0)` has label `S.afterLabel`, and every
earlier state `τ (.std (k + 1))` has label in `S.nonExitLabels`. -/
theorem semBack_wellLabeled_stdPart_labels [DecidableEq Var] {δ : ℕ} {s : Stmt L Var Val}
    (hs : s.WellLabeled) :
    ∀ τ ∈ semBack δ s,
      (τ (.std 0)).1 = s.afterLabel ∧
      ∀ k : ℕ, (τ (.std (k + 1))).1 ∈ s.nonExitLabels := by
  induction s with
  | skip l l' =>
    intro τ hτ; exact False.elim hτ
  | assign l l' x rhs =>
    intro τ hτ; exact False.elim hτ
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases Stmt.wellLabeled_seq_iff.mp hs with ⟨hs₁, hs₂, _, _⟩
    rintro τ (h2 | ⟨τ₁, hτ₁, t₂, ht₂, _, _, hmatch, hdrop⟩)
    · rcases ih₂ hs₂ τ h2 with ⟨h0, hsucc⟩
      exact ⟨h0, fun k => by rw [Stmt.nonExitLabels_seq]; exact Or.inr (hsucc k)⟩
    · rcases ih₁ hs₁ τ₁ hτ₁ with ⟨_, h1s⟩
      rcases semFin_wellLabeled_labels hs₂ t₂ ht₂ with ⟨_, h2l, h2m⟩
      have hτ0 : τ (.std 0) = t₂.last := by
        have hm := hmatch ⟨t₂.tail.length, Nat.lt_succ_self _⟩
        rw [Nat.sub_self] at hm
        dsimp only at hm
        rw [hm, FinTrace.get_last]
      refine ⟨by rw [hτ0, h2l]; rfl, fun k => ?_⟩
      rw [Stmt.nonExitLabels_seq]
      by_cases hlt : k + 1 ≤ t₂.tail.length
      · have hidx : t₂.tail.length - (k + 1) < t₂.tail.length := by omega
        have hm := hmatch ⟨t₂.tail.length - (k + 1), Nat.lt_succ_of_lt hidx⟩
        have hsub : t₂.tail.length - (t₂.tail.length - (k + 1)) = k + 1 := by omega
        rw [hsub] at hm
        dsimp only at hm
        rw [hm]
        exact Or.inr (h2m (t₂.tail.length - (k + 1)) hidx)
      · have hge : t₂.tail.length < k + 1 := Nat.lt_of_not_ge hlt
        set m := k - t₂.tail.length
        have hkm : (m + 1) + t₂.tail.length = k + 1 := by omega
        have hd := congrFun hdrop (m + 1)
        simp only [BackSeq.dropBack_apply, hkm] at hd
        rw [hd]
        exact Or.inl (h1s m)
  | loop l l' l'' cond body ihb =>
    rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, _, _, _, _, _, _, _⟩
    rintro τ (⟨ρ', _, hmatch, hback, _⟩ | ⟨τb, hτb, tr, htr, _, _, hmatch, hdrop⟩)
    · have hτ0 : τ (.std 0) = (l'', ρ') := by
        have hm := hmatch ⟨1, by simp [FinTrace.pair_length]⟩
        rw [FinTrace.get_succ _ 0 (by simp)] at hm
        simpa [FinTrace.pair_tail] using hm
      refine ⟨by rw [hτ0]; rfl, fun k => ?_⟩
      rw [Stmt.nonExitLabels_loop]
      have hres := (whileBackLoop_labels_and_suffix hs k
        (BackSeq.dropBack 1 fun n => τ (.std n)) hback).1
      simpa [BackSeq.dropBack_apply] using hres
    · rcases semFin_wellLabeled_labels hs tr htr with ⟨_, hrl, hrm⟩
      have hτ0 : τ (.std 0) = tr.last := by
        have hm := hmatch ⟨tr.tail.length, Nat.lt_succ_self _⟩
        rw [Nat.sub_self] at hm
        dsimp only at hm
        rw [hm, FinTrace.get_last]
      refine ⟨by rw [hτ0, hrl], fun k => ?_⟩
      by_cases hlt : k + 1 ≤ tr.tail.length
      · have hidx : tr.tail.length - (k + 1) < tr.tail.length := by omega
        have hm := hmatch ⟨tr.tail.length - (k + 1), Nat.lt_succ_of_lt hidx⟩
        have hsub : tr.tail.length - (tr.tail.length - (k + 1)) = k + 1 := by omega
        rw [hsub] at hm
        dsimp only at hm
        rw [hm]
        exact hrm (tr.tail.length - (k + 1)) hidx
      · have hge : tr.tail.length < k + 1 := Nat.lt_of_not_ge hlt
        set m := k - tr.tail.length
        have hkm : (m + 1) + tr.tail.length = k + 1 := by omega
        have hd := congrFun hdrop (m + 1)
        simp only [BackSeq.dropBack_apply, hkm] at hd
        rw [hd, Stmt.nonExitLabels_loop]
        exact Or.inr ((ihb hsb τb hτb).2 m)

/-- Key backward-suffix theorem (`main.tex:260-262`, repaired): for any well-labeled statement `s`,
any backward trace `τ ∈ ⟦s⟧^{-δ}`, and any standard-part index `k : ℕ`, if `(τ (.std k)).1 =
s.atLabel`, then the finite trace suffix `[τ (.std k), …, τ (.std 0)]` belongs to `⟦s⟧*`. -/
theorem semBack_wellLabeled_suffix [DecidableEq Var] {δ : ℕ} {s : Stmt L Var Val}
    (hs : s.WellLabeled) :
    ∀ τ ∈ semBack δ s, ∀ k : ℕ, (τ (.std k)).1 = s.atLabel →
      BackSeq.sliceFin (fun n => τ (.std n)) k ∈ semFin s := by
  induction s with
  | skip l l' =>
    intro τ hτ; exact False.elim hτ
  | assign l l' x rhs =>
    intro τ hτ; exact False.elim hτ
  | seq s₁ s₂ ih₁ _ =>
    rcases Stmt.wellLabeled_seq_iff.mp hs with ⟨hs₁, hs₂, _, hdisj⟩
    rintro τ (h2 | ⟨τ₁, hτ₁, t₂, ht₂, hjoin, _, hmatch, hdrop⟩) k hlab
    · exfalso
      rcases semBack_wellLabeled_stdPart_labels hs₂ τ h2 with ⟨h0, hsucc⟩
      have hmem2 : (τ (.std k)).1 ∈ s₂.allLabels := by
        cases k with
        | zero => rw [h0]; exact s₂.afterLabel_mem_allLabels
        | succ m => exact Stmt.mem_allLabels_iff.mpr (Or.inl (hsucc m))
      rw [hlab] at hmem2
      exact Set.disjoint_left.mp hdisj s₁.atLabel_mem_nonExitLabels hmem2
    · by_cases hlt : k ≤ t₂.tail.length
      · exfalso
        have hidx : t₂.tail.length - k < t₂.length := by simp [FinTrace.length_eq_succ]
        have hm := hmatch ⟨t₂.tail.length - k, hidx⟩
        have hsub : t₂.tail.length - (t₂.tail.length - k) = k := by omega
        rw [hsub] at hm
        have hmem2 := semFin_wellLabeled_allLabels hs₂ ht₂ ⟨t₂.tail.length - k, hidx⟩
        rw [← hm, hlab] at hmem2
        exact Set.disjoint_left.mp hdisj s₁.atLabel_mem_nonExitLabels hmem2
      · have hle : t₂.tail.length ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hlt)
        set k₁ := k - t₂.tail.length
        have hk1 : k₁ + t₂.tail.length = k := by omega
        have hd := congrFun hdrop k₁
        simp only [BackSeq.dropBack_apply, hk1] at hd
        have hlab1 : (τ₁ (.std k₁)).1 = s₁.atLabel := by rw [← hd]; exact hlab
        have h1mem := ih₁ hs₁ τ₁ hτ₁ k₁ hlab1
        have hslice := BackSeq.sliceFin_coalesce_of_matchesFinSuffix hmatch hle
        rw [hdrop] at hslice
        rw [hslice, mem_semFin_seq_iff]
        refine ⟨BackSeq.sliceFin (fun n => τ₁ (.std n)) k₁, h1mem, t₂, ht₂, ?_, rfl⟩
        rw [BackSeq.sliceFin_last]
        exact hjoin
  | loop l l' l'' cond body _ =>
    rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, _, _, _, hne, _, hlnot, _⟩
    rintro τ (⟨ρ', hnot, hmatch, hback, _⟩ | ⟨τb, hτb, tr, htr, _, _, hmatch, hdrop⟩) k hlab
    · cases k with
      | zero =>
        exfalso
        have hτ0 : τ (.std 0) = (l'', ρ') := by
          have hm := hmatch ⟨1, by simp [FinTrace.pair_length]⟩
          rw [FinTrace.get_succ _ 0 (by simp)] at hm
          simpa [FinTrace.pair_tail] using hm
        rw [hτ0] at hlab
        exact hne hlab
      | succ m =>
        have hpair_mem : FinTrace.pair (l, ρ') (l'', ρ') ∈ semFin (.loop l l' l'' cond body) := by
          rw [← semFin_loop_unfold, mem_whileFinStep_iff]
          exact Or.inl ⟨ρ', hnot, rfl⟩
        have hτ1 : τ (.std 1) = (l, ρ') := by
          have hm := hmatch ⟨0, (FinTrace.pair (l, ρ') (l'', ρ')).length_pos⟩
          rw [FinTrace.get_zero] at hm
          simpa [FinTrace.pair_tail] using hm
        have hslice := BackSeq.sliceFin_coalesce_of_matchesFinSuffix hmatch (k := m + 1)
          (by simp [FinTrace.pair_tail])
        have hlen1 : (FinTrace.pair (l, ρ') (l'', ρ')).tail.length = 1 := rfl
        rw [hlen1] at hslice
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub] at hslice
        rw [hslice]
        exact (whileBackLoop_labels_and_suffix hs m
          (BackSeq.dropBack 1 fun n => τ (.std n)) hback).2
          (by simpa [BackSeq.dropBack_apply, Stmt.atLabel_loop] using hlab)
          (FinTrace.pair (l, ρ') (l'', ρ')) hpair_mem
          (by rw [BackSeq.dropBack_apply, Nat.zero_add, hτ1]; rfl)
    · by_cases hlt : k ≤ tr.tail.length
      · have hidx : tr.tail.length - k < tr.length := by simp [FinTrace.length_eq_succ]
        have hm := hmatch ⟨tr.tail.length - k, hidx⟩
        have hsub : tr.tail.length - (tr.tail.length - k) = k := by omega
        rw [hsub] at hm
        dsimp only at hm
        have hlab_tr : (tr.get ⟨tr.tail.length - k, hidx⟩).1 = l := by rw [← hm]; exact hlab
        have hsuf := semFin_wellLabeled_suffix hs tr htr (tr.tail.length - k) hidx hlab_tr
        have hlen_d : (tr.drop (tr.tail.length - k) hidx).length = k + 1 := by
          rw [FinTrace.drop_length, FinTrace.length_eq_succ]; omega
        have heq_slice : BackSeq.sliceFin (fun n => τ (.std n)) k =
            tr.drop (tr.tail.length - k) hidx := by
          apply FinTrace.ext
          · rw [BackSeq.sliceFin_head, FinTrace.drop_head, ← hm]
          · apply List.ext_getElem
            · simp only [BackSeq.sliceFin_tail_length]
              have := hlen_d; simp only [FinTrace.length_eq_succ] at this; omega
            · intro i h1 h2
              rw [← FinTrace.get_succ _ i h1, ← FinTrace.get_succ _ i h2, BackSeq.sliceFin_get,
                FinTrace.drop_get tr (tr.tail.length - k) hidx (i + 1) (Nat.succ_lt_succ h2)]
              have hi_k : i < k := by simpa [BackSeq.sliceFin_tail_length] using h1
              have hm' := hmatch ⟨tr.tail.length - k + (i + 1),
                by simp [FinTrace.length_eq_succ]; omega⟩
              have hsub' : tr.tail.length - (tr.tail.length - k + (i + 1)) = k - (i + 1) := by
                omega
              rw [hsub'] at hm'
              exact hm'
        rwa [heq_slice]
      · exfalso
        have hgt : tr.tail.length < k := Nat.lt_of_not_ge hlt
        set m := k - tr.tail.length - 1
        have hkm : (m + 1) + tr.tail.length = k := by omega
        have hd := congrFun hdrop (m + 1)
        simp only [BackSeq.dropBack_apply, hkm] at hd
        have hmid := (semBack_wellLabeled_stdPart_labels hsb τb hτb).2 m
        rw [← hd, hlab] at hmid
        exact hlnot hmid

/-! ### `while true do skip` example (`main.tex:234`) -/

/-- The loop `while^0 true do^1 skip ^2` from `main.tex:234`. -/
def whileTrueSkip : Stmt ℕ Unit Unit :=
  .loop 0 1 2 Set.univ (.skip 1 0)

/-- `whileTrueSkip` never terminates (`⟦while true do skip⟧* = ∅`). -/
theorem whileTrueSkip_semFin_empty : semFin whileTrueSkip = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  suffices ∀ n : ℕ, ∀ t : FinTrace (State ℕ Unit Unit),
      t.length = n → t ∉ semFin whileTrueSkip from
    this t.length t rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hlen hmem
    rw [whileTrueSkip, ← semFin_loop_unfold, mem_whileFinStep_iff] at hmem
    rcases hmem with ⟨_, hnot, _⟩ | ⟨_, _, tb, _, tr, htr, _, _, _, rfl⟩
    · exact hnot trivial
    · have hlt : tr.length < n := by
        rw [← hlen, FinTrace.cons_length, FinTrace.coalesce_length,
          FinTrace.length_eq_succ, FinTrace.length_eq_succ]
        omega
      exact ih tr.length hlt tr rfl htr

/-- `whileTrueSkip` has no terminating backward traces (`⟦while true do skip⟧^{-δ} = ∅`). -/
theorem whileTrueSkip_semBack_empty (δ : ℕ) : semBack δ whileTrueSkip = ∅ := by
  ext τ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, hnot, _, _, _⟩ | ⟨_, hτb, _, _, _, _, _, _⟩)
  · exact hnot trivial
  · exact hτb

/-- Identity from `main.tex:234`:
`⟦while true do skip⟧^{\tilde{∞}} = ⟦while true do skip⟧^{+δ} ∪ ⟦while true do skip⟧^{-δ+δ}`. -/
theorem whileTrueSkip_semNonstd_eq (δ : ℕ) :
    semNonstd δ δ whileTrueSkip =
      (NonstdTrace.fwd '' semFwd δ whileTrueSkip) ∪
      (NonstdTrace.bidir '' semBidir δ δ whileTrueSkip) := by
  simp only [semNonstd, whileTrueSkip_semFin_empty, whileTrueSkip_semBack_empty,
    Set.image_empty, Set.union_empty, Set.empty_union]

/-- Nonemptiness of `semFwd` and `semBidir` for `whileTrueSkip` (`main.tex:234`). -/
theorem whileTrueSkip_fwd_bidir_nonempty (δ : ℕ) :
    (semFwd δ whileTrueSkip).Nonempty ∧ (semBidir δ δ whileTrueSkip).Nonempty := by
  let u : Env Unit Unit := fun _ => ()
  let stepInf : InfTrace (State ℕ Unit Unit) := fun n => (n % 2, u)
  let stepBack : BackSeq (State ℕ Unit Unit) := fun n => (n % 2, u)
  let stepBi : BiSeq (State ℕ Unit Unit) := fun z => (Int.toNat (z % 2), u)
  have hfin_body : FinTrace.pair (1, u) (0, u) ∈ semFin (Stmt.skip 1 0) :=
    mem_semFin_skip_iff.mpr ⟨u, rfl⟩
  have hinf_sub : ({stepInf} : Set (InfTrace (State ℕ Unit Unit))) ⊆
      whileInfStep 0 1 Set.univ (semFin (.skip 1 0)) (semInf (.skip 1 0)) {stepInf} := by
    rintro _ rfl
    rw [mem_whileInfStep_iff]
    refine Or.inl ⟨u, trivial, FinTrace.pair (1, u) (0, u), hfin_body, stepInf, rfl,
      rfl, by simp [FinTrace.pair_last], by simp [stepInf, FinTrace.pair_last], ?_⟩
    funext k
    cases k with
    | zero => simp [stepInf]
    | succ k' =>
      rw [InfTrace.cons_succ]
      cases k' with
      | zero => simp [stepInf]
      | succ k'' =>
        rw [FinTrace.coalesceInf_pair_succ]
        cases k'' with
        | zero => simp [stepInf]
        | succ k''' =>
          rw [InfTrace.cons_succ, InfTrace.tail_apply]
          simp only [stepInf]
          exact Prod.ext (by omega) rfl
  have hinf : stepInf ∈ semInf whileTrueSkip := by
    rw [whileTrueSkip, semInf_loop_eq_gfp]
    exact OrderHom.le_gfp _ hinf_sub rfl
  have hback_sub : ({stepBack} : Set (BackSeq (State ℕ Unit Unit))) ⊆
      whileBackLoopStep 0 1 Set.univ (semFin (.skip 1 0)) {stepBack} := by
    rintro _ rfl
    refine ⟨u, trivial, FinTrace.pair (1, u) (0, u), hfin_body, rfl,
      by simp [FinTrace.pair_last], ?_, ?_⟩
    · intro i
      rcases i with ⟨k, hk⟩
      have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
      interval_cases k
      · rw [FinTrace.get_zero]; simp [stepBack]
      · rw [FinTrace.get_succ _ 0 (by simp)]; simp [stepBack]
      · rw [FinTrace.get_succ _ 1 (by simp)]; simp [stepBack]
    · funext n
      simp only [BackSeq.dropBack_apply, FinTrace.pair_tail, List.length_singleton, stepBack]
      exact Prod.ext (by omega) rfl
  have hback : stepBack ∈ whileBackLoop 0 1 Set.univ (semFin (Stmt.skip 1 0)) :=
    le_whileBackLoop hback_sub rfl
  have hbi_sub : ({stepBi} : Set (BiSeq (State ℕ Unit Unit))) ⊆
      whileBiInfStep 0 1 Set.univ (semFin (.skip 1 0)) {stepBi} := by
    rintro _ rfl
    refine ⟨u, trivial, u, trivial, u, trivial,
      FinTrace.pair (1, u) (0, u), hfin_body, FinTrace.pair (1, u) (0, u), hfin_body,
      rfl, by simp [FinTrace.pair_last], rfl, by simp [FinTrace.pair_last], ?_, ?_, ?_, ?_⟩
    · intro i
      rcases i with ⟨k, hk⟩
      have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
      interval_cases k
      · rw [FinTrace.get_zero]; simp [stepBi]
      · rw [FinTrace.get_succ _ 0 (by simp)]; simp [stepBi]
      · rw [FinTrace.get_succ _ 1 (by simp)]; simp [stepBi]
    · intro i
      rcases i with ⟨k, hk⟩
      have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
      interval_cases k
      · rw [FinTrace.get_zero]; simp [stepBi]
      · rw [FinTrace.get_succ _ 0 (by simp)]; simp [stepBi]
      · rw [FinTrace.get_succ _ 1 (by simp)]; simp [stepBi]
    · funext z
      simp only [BiSeq.shift_apply, FinTrace.pair_tail, List.length_singleton, Nat.cast_one, stepBi]
      exact Prod.ext (congrArg Int.toNat (by omega)) rfl
    · funext z
      simp only [BiSeq.shift_apply, FinTrace.pair_tail, List.length_singleton, Nat.cast_one, stepBi]
      exact Prod.ext (congrArg Int.toNat (by omega)) rfl
  have hbi : stepBi ∈ (whileBiInfStep 0 1 Set.univ (semFin (Stmt.skip 1 0))).gfp :=
    OrderHom.le_gfp _ hbi_sub rfl
  let τfwd : NatPlus δ → State ℕ Unit Unit := fun
    | .std n => stepInf n
    | .nonstd _ z => stepBi z
  let τback : NatMinus δ → State ℕ Unit Unit := fun
    | .std n => stepBack n
    | .nonstd _ z => stepBi z
  have hτfwd : τfwd ∈ semFwd δ whileTrueSkip :=
    ⟨hinf, fun _ => Or.inl ⟨0, by simpa using hbi⟩⟩
  have hτback : τback ∈ semBackLoop δ 0 1 Set.univ (.skip 1 0) :=
    ⟨hback, fun _ => ⟨0, by simpa using hbi⟩⟩
  exact ⟨⟨τfwd, hτfwd⟩, ⟨NatBidir.glue τback τfwd, Or.inr ⟨τback, hτback, τfwd, hτfwd,
    u, rfl, rfl, rfl⟩⟩⟩

end RepairedNonstandardSemantics

end Papers.arxiv_2608_22998
