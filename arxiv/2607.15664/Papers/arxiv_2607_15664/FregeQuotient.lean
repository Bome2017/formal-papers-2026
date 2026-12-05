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

public import Papers.arxiv_2607_15664.Axiomatization

import Mathlib.Data.Set.Finite.Basic

/-!
# Minimal Well-Determined Logic: Frege Relation and Quotient Semilattice

This module formalizes Section 6 of Gorbunov and Rybakov, *Semantics for the minimal
well-determined logic* (`arXiv:2607.15664`):

- The interderivability (Frege) relation `fregeRel C` and quotient `FregeQuotient C` for an
  arbitrary consequence operation `C`.
- Specialization to the minimal well-determined logic `minimalWDOp`: `WRel`, `wSetoid`, `WQuot`,
  and `wClass`, together with the meet-semilattice structure `SemilatticeInf (WQuot α)` induced by
  conjunction and the top element `OrderTop (WQuot α)` representing `logicW` when `Nonempty α`.
- Order characterization `[α] ≤ [β] ↔ α → β ∈ logicW ↔ [α → β] = ⊤`, non-congruence of
  implication on `WQuot α`, infinitude of equivalence classes `[α' → β']` with `WRel α' α₀` and
  `WRel β' β₀` when `α₀ → β₀ ∉ logicW`, and the partial implication `wPartialImp`.

## Main declarations

- `Papers.arxiv_2607_15664.fregeRel`, `Papers.arxiv_2607_15664.fregeRel_equivalence`,
  `Papers.arxiv_2607_15664.fregeSetoid`, `Papers.arxiv_2607_15664.FregeQuotient`:
  interderivability relation and quotient for an arbitrary `ClosureOperator`.
- `Papers.arxiv_2607_15664.WRel`, `Papers.arxiv_2607_15664.wSetoid`,
  `Papers.arxiv_2607_15664.WQuot`, `Papers.arxiv_2607_15664.wClass`,
  `Papers.arxiv_2607_15664.minimalWD_and_mem`,
  `Papers.arxiv_2607_15664.instSemilatticeInfWQuot`,
  `Papers.arxiv_2607_15664.instOrderTopWQuot`: the quotient meet-semilattice of $W$.
- `Papers.arxiv_2607_15664.wClass_le_iff`,
  `Papers.arxiv_2607_15664.wClass_le_iff_imp_eq_top`,
  `Papers.arxiv_2607_15664.wClass_imp_ne_of_notMem_logicW`,
  `Papers.arxiv_2607_15664.wClass_noncongruence_example`,
  `Papers.arxiv_2607_15664.wQuot_imp_set_infinite`,
  `Papers.arxiv_2607_15664.wPartialImp`: order/implication correspondences, non-congruence and
  infinitude of implication classes, and partial implication.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:5`: `fregeRel`,
  `fregeRel_equivalence`, `fregeSetoid`, `FregeQuotient`, `WRel`, `wSetoid`, `WQuot`, `wClass`,
  `instSemilatticeInfWQuot`, `instOrderTopWQuot`, `wQuot_imp_set_infinite`, `wPartialImp`.
- `lem:bwedge`: `minimalWD_and_mem`, `wRel_and`.
- `prop:leq`, `t4`, `eq:2ast`: `wClass_le_iff`.
- `c3`: `wClass_le_iff_imp_eq_top`.
- `prop:diff`: `wClass_imp_ne_of_notMem_logicW`, `wClass_noncongruence_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

section FregeRelation

universe u

variable {α : Type u}

/-- The interderivability (Frege) relation `φ ⊣⊢_C ψ` for a consequence operation `C`:
`ψ ∈ C {φ}` and `φ ∈ C {ψ}`. -/
def fregeRel (C : ClosureOperator (Set (WFormula α))) (φ ψ : WFormula α) : Prop :=
  ψ ∈ C {φ} ∧ φ ∈ C {ψ}

lemma fregeRel_def (C : ClosureOperator (Set (WFormula α))) (φ ψ : WFormula α) :
    fregeRel C φ ψ = (ψ ∈ C {φ} ∧ φ ∈ C {ψ}) := rfl

@[simp, grind =]
lemma fregeRel_iff {C : ClosureOperator (Set (WFormula α))} {φ ψ : WFormula α} :
    fregeRel C φ ψ ↔ ψ ∈ C {φ} ∧ φ ∈ C {ψ} := Iff.rfl

/-- Characterization of `fregeRel C` via the induced consequence relation `consequenceRel C`. -/
theorem fregeRel_iff_consequenceRel {C : ClosureOperator (Set (WFormula α))}
    {φ ψ : WFormula α} :
    fregeRel C φ ψ ↔ consequenceRel C {φ} ψ ∧ consequenceRel C {ψ} φ := by
  rw [fregeRel_iff, consequenceRel_iff, consequenceRel_iff, Finset.coe_singleton,
    Finset.coe_singleton]

/-- Two formulas are `fregeRel C`-related iff they generate the same `C`-closure. -/
theorem fregeRel_iff_closure_eq {C : ClosureOperator (Set (WFormula α))} {φ ψ : WFormula α} :
    fregeRel C φ ψ ↔ C {φ} = C {ψ} := by
  constructor
  · rintro ⟨hψ, hφ⟩
    exact le_antisymm
      (C.closure_min (Set.singleton_subset_iff.mpr hφ) (C.isClosed_closure _))
      (C.closure_min (Set.singleton_subset_iff.mpr hψ) (C.isClosed_closure _))
  · intro hEq
    exact ⟨hEq ▸ C.le_closure _ (Set.mem_singleton _),
      hEq.symm ▸ C.le_closure _ (Set.mem_singleton _)⟩

/-- The Frege relation `fregeRel C` is an equivalence relation for every consequence operation
`C`. -/
theorem fregeRel_equivalence (C : ClosureOperator (Set (WFormula α))) :
    Equivalence (fregeRel C) where
  refl _ := fregeRel_iff_closure_eq.mpr rfl
  symm h := fregeRel_iff_closure_eq.mpr (fregeRel_iff_closure_eq.mp h).symm
  trans h₁ h₂ := fregeRel_iff_closure_eq.mpr
    ((fregeRel_iff_closure_eq.mp h₁).trans (fregeRel_iff_closure_eq.mp h₂))

/-- Setoid on `WFormula α` induced by the Frege relation `fregeRel C`. -/
def fregeSetoid (C : ClosureOperator (Set (WFormula α))) : Setoid (WFormula α) where
  r := fregeRel C
  iseqv := fregeRel_equivalence C

lemma fregeSetoid_def (C : ClosureOperator (Set (WFormula α))) :
    fregeSetoid C = ⟨fregeRel C, fregeRel_equivalence C⟩ := rfl

@[simp]
lemma fregeSetoid_r {C : ClosureOperator (Set (WFormula α))} {φ ψ : WFormula α} :
    (fregeSetoid C).r φ ψ ↔ fregeRel C φ ψ := Iff.rfl

/-- Quotient of formulas modulo the Frege relation of `C`. -/
def FregeQuotient (C : ClosureOperator (Set (WFormula α))) : Type u :=
  Quotient (fregeSetoid C)

lemma fregeQuotient_def (C : ClosureOperator (Set (WFormula α))) :
    FregeQuotient C = Quotient (fregeSetoid C) := rfl

/-- Equivalence class of a formula `φ` in `FregeQuotient C`. -/
def fregeClass (C : ClosureOperator (Set (WFormula α))) (φ : WFormula α) : FregeQuotient C :=
  Quotient.mk (fregeSetoid C) φ

lemma fregeClass_def (C : ClosureOperator (Set (WFormula α))) (φ : WFormula α) :
    fregeClass C φ = Quotient.mk (fregeSetoid C) φ := rfl

@[simp, grind =]
lemma fregeClass_eq_iff {C : ClosureOperator (Set (WFormula α))} {φ ψ : WFormula α} :
    fregeClass C φ = fregeClass C ψ ↔ fregeRel C φ ψ :=
  Quotient.eq

/-- Every element of `FregeQuotient C` is the equivalence class of some formula. -/
theorem fregeClass_surjective (C : ClosureOperator (Set (WFormula α))) :
    Function.Surjective (fregeClass C) :=
  fun x ↦ Quotient.inductionOn x fun φ ↦ ⟨φ, rfl⟩

/-- Induction principle for `FregeQuotient C`. -/
theorem fregeQuotient_ind {C : ClosureOperator (Set (WFormula α))}
    {motive : FregeQuotient C → Prop} (h : ∀ φ : WFormula α, motive (fregeClass C φ))
    (x : FregeQuotient C) : motive x :=
  Quotient.ind h x

end FregeRelation

section WQuotient

universe u

section WRelDefs

variable {α : Type u} [DecidableEq α]

/-- Interderivability relation `φ ⊣⊢_W ψ` for the minimal well-determined logic `minimalWDOp`. -/
def WRel (φ ψ : WFormula α) : Prop :=
  fregeRel (minimalWDOp : ClosureOperator (Set (WFormula α))) φ ψ

lemma wRel_def (φ ψ : WFormula α) :
    WRel φ ψ = fregeRel (minimalWDOp : ClosureOperator (Set (WFormula α))) φ ψ := rfl

@[simp, grind =]
lemma wRel_iff {φ ψ : WFormula α} :
    WRel φ ψ ↔ fregeRel (minimalWDOp : ClosureOperator (Set (WFormula α))) φ ψ := Iff.rfl

/-- Two formulas are `WRel`-equivalent iff each implies the other in `logicW`. -/
theorem wRel_iff_imp {φ ψ : WFormula α} :
    WRel φ ψ ↔ φ.imp ψ ∈ (logicW : Set (WFormula α)) ∧ ψ.imp φ ∈ (logicW : Set (WFormula α)) := by
  have hB1 := (minimalWDOp_isWellDeterminedB12 (α := α)).1
  rw [wRel_iff, fregeRel_iff, ← hB1 ψ φ, ← hB1 φ ψ, minimalWDOp_empty]

/-- Two formulas are `WRel`-equivalent iff their sets of non-tautological elementary conjuncts
coincide: `K(φ) \ logicW = K(ψ) \ logicW`. -/
theorem wRel_iff_elemConj {φ ψ : WFormula α} :
    WRel φ ψ ↔
      (φ.elemConj : Set (WFormula α)) \ logicW = (ψ.elemConj : Set (WFormula α)) \ logicW := by
  rw [wRel_iff_imp, imp_mem_logicW_iff, imp_mem_logicW_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ Set.Subset.antisymm h₂ h₁, fun h ↦ ⟨h.superset, h.subset⟩⟩

/-- `WRel` is an equivalence relation on formulas. -/
theorem wRel_equivalence : Equivalence (WRel (α := α)) :=
  fregeRel_equivalence (minimalWDOp : ClosureOperator (Set (WFormula α)))

end WRelDefs

/-- Setoid on `WFormula α` induced by `WRel`. -/
def wSetoid (α : Type u) [DecidableEq α] : Setoid (WFormula α) where
  r := WRel
  iseqv := wRel_equivalence

lemma wSetoid_def (α : Type u) [DecidableEq α] :
    wSetoid α = ⟨WRel, wRel_equivalence⟩ := rfl

/-- Quotient of conjunctive-implicative formulas modulo `W`-interderivability. -/
def WQuot (α : Type u) [DecidableEq α] : Type u :=
  Quotient (wSetoid α)

lemma wQuot_def (α : Type u) [DecidableEq α] : WQuot α = Quotient (wSetoid α) := rfl

variable {α : Type u} [DecidableEq α]

@[simp]
lemma wSetoid_r {φ ψ : WFormula α} : (wSetoid α).r φ ψ ↔ WRel φ ψ := Iff.rfl

/-- Equivalence class `[φ]` of a formula `φ` in `WQuot α`. -/
def wClass (φ : WFormula α) : WQuot α :=
  Quotient.mk (wSetoid α) φ

lemma wClass_def (φ : WFormula α) : wClass φ = Quotient.mk (wSetoid α) φ := rfl

@[simp, grind =]
lemma wClass_eq_iff {φ ψ : WFormula α} : wClass φ = wClass ψ ↔ WRel φ ψ :=
  Quotient.eq

/-- Every element of `WQuot α` is the equivalence class of some formula. -/
theorem wClass_surjective : Function.Surjective (wClass : WFormula α → WQuot α) :=
  fun x ↦ Quotient.inductionOn x fun φ ↦ ⟨φ, rfl⟩

/-- Induction principle for `WQuot α`. -/
theorem wQuot_ind {motive : WQuot α → Prop} (h : ∀ φ : WFormula α, motive (wClass φ))
    (x : WQuot α) : motive x :=
  Quotient.ind h x

/-- Conjunction preserves singleton derivability in `minimalWDOp`: if `φ' ∈ minimalWDOp {φ}` and
`ψ' ∈ minimalWDOp {ψ}`, then `φ' ∧ ψ' ∈ minimalWDOp {φ ∧ ψ}`. -/
theorem minimalWD_and_mem {φ φ' ψ ψ' : WFormula α}
    (h₁ : φ' ∈ minimalWDOp {φ}) (h₂ : ψ' ∈ minimalWDOp {ψ}) :
    φ'.and ψ' ∈ minimalWDOp {φ.and ψ} := by
  have h1' : φ' ∈ minimalWDOp {φ, ψ} :=
    minimalWDOp.monotone (Set.singleton_subset_iff.mpr (Set.mem_insert φ {ψ})) h₁
  have h2' : ψ' ∈ minimalWDOp {φ, ψ} :=
    minimalWDOp.monotone (Set.subset_insert φ {ψ}) h₂
  have hR'' := ((isTheory_minimalWD_iff (minimalWDOp {φ, ψ})).mp ⟨{φ, ψ}, rfl⟩).2
  rw [minimalWDOp_isWellDeterminedB12.2 φ ψ]
  exact hR''.1 h1' h2'

/-- Conjunction respects `WRel`. -/
theorem wRel_and {φ φ' ψ ψ' : WFormula α} (h₁ : WRel φ φ') (h₂ : WRel ψ ψ') :
    WRel (φ.and ψ) (φ'.and ψ') :=
  ⟨minimalWD_and_mem h₁.1 h₂.1, minimalWD_and_mem h₁.2 h₂.2⟩

/-- Binary conjunction operation on the quotient `WQuot α`. -/
def wInf (x y : WQuot α) : WQuot α :=
  Quotient.lift₂ (fun φ ψ ↦ wClass (φ.and ψ)) (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (wRel_and h₁ h₂))
    x y

lemma wInf_def (x y : WQuot α) :
    wInf x y = Quotient.lift₂ (fun φ ψ ↦ wClass (φ.and ψ))
      (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (wRel_and h₁ h₂)) x y := rfl

lemma wInf_wClass (φ ψ : WFormula α) : wInf (wClass φ) (wClass ψ) = wClass (φ.and ψ) := rfl

/-- Commutativity of `wInf` on `WQuot α`. -/
theorem wInf_comm (x y : WQuot α) : wInf x y = wInf y x :=
  Quotient.inductionOn₂ x y fun φ ψ ↦ Quotient.sound <|
    fregeRel_iff_closure_eq.mpr (minimalWDOp_isWellDeterminedB12.closure_and_comm φ ψ)

/-- Associativity of `wInf` on `WQuot α`. -/
theorem wInf_assoc (x y z : WQuot α) : wInf (wInf x y) z = wInf x (wInf y z) :=
  Quotient.inductionOn₃ x y z fun φ ψ χ ↦ Quotient.sound <|
    fregeRel_iff_closure_eq.mpr (minimalWDOp_isWellDeterminedB12.closure_and_assoc φ ψ χ)

/-- Idempotency of `wInf` on `WQuot α`. -/
theorem wInf_idem (x : WQuot α) : wInf x x = x :=
  Quotient.inductionOn x fun φ ↦ Quotient.sound <|
    fregeRel_iff_closure_eq.mpr (minimalWDOp_isWellDeterminedB12.closure_and_self φ)

/-- Meet-semilattice structure on `WQuot α`, with `x ⊓ y` induced by conjunction and partial
order `x ≤ y` defined as `x ⊓ y = x`. -/
instance instSemilatticeInfWQuot : SemilatticeInf (WQuot α) where
  inf := wInf
  le x y := wInf x y = x
  le_refl := wInf_idem
  le_trans x y z hxy hyz :=
    ((congrArg (fun t ↦ wInf t z) hxy.symm).trans (wInf_assoc x y z)).trans
      ((congrArg (wInf x) hyz).trans hxy)
  le_antisymm x y hxy hyx := hxy.symm.trans ((wInf_comm x y).trans hyx)
  inf_le_left x y :=
    (wInf_assoc x y x).trans
      ((congrArg (wInf x) (wInf_comm y x)).trans
        ((wInf_assoc x x y).symm.trans (congrArg (fun t ↦ wInf t y) (wInf_idem x))))
  inf_le_right x y := (wInf_assoc x y y).trans (congrArg (wInf x) (wInf_idem y))
  le_inf x y z hxy hxz :=
    (wInf_assoc x y z).symm.trans ((congrArg (fun t ↦ wInf t z) hxy).trans hxz)

lemma wQuot_le_def (x y : WQuot α) : (x ≤ y) = (x ⊓ y = x) := rfl

@[simp, grind =]
lemma wClass_inf (φ ψ : WFormula α) : wClass φ ⊓ wClass ψ = wClass (φ.and ψ) := rfl

/-- Characterization of the semilattice order on `WQuot α`: `[φ] ≤ [ψ] ↔ φ → ψ ∈ logicW`. -/
@[simp, grind =]
theorem wClass_le_iff (φ ψ : WFormula α) :
    wClass φ ≤ wClass ψ ↔ φ.imp ψ ∈ (logicW : Set (WFormula α)) := by
  have hCl := logicW_isC1C2C3 (α := α).isClosedAxTRCMAndEA
  change wClass (φ.and ψ) = wClass φ ↔ _
  rw [wClass_eq_iff, wRel_iff_imp]
  constructor
  · rintro ⟨_, hImp⟩
    exact hCl.2.2.1 hImp (DerivesW.ax2 φ ψ)
  · intro hImp
    exact ⟨derives_varphi2 hCl φ ψ, derives_imp_and hCl (derives_varphi1 hCl φ) hImp⟩

/-- Top element `⊤` of `WQuot α` when `α` is nonempty, represented by `a₀ → a₀` (the class
of `logicW`). -/
noncomputable instance instOrderTopWQuot [Nonempty α] : OrderTop (WQuot α) where
  top :=
    wClass ((WFormula.var (Classical.arbitrary α)).imp (WFormula.var (Classical.arbitrary α)))
  le_top x := Quotient.inductionOn x fun φ ↦ (wClass_le_iff φ _).mpr
    (logicW_isC1C2C3.pr_rule (derives_varphi1 logicW_isC1C2C3.isClosedAxTRCMAndEA _))

lemma wQuot_top_def [Nonempty α] :
    (⊤ : WQuot α) =
      wClass ((WFormula.var (Classical.arbitrary α)).imp (WFormula.var (Classical.arbitrary α))) :=
  rfl

/-- Every theorem of `logicW` has equivalence class `⊤` in `WQuot α`. -/
theorem wClass_eq_top_of_mem_logicW [Nonempty α] {φ : WFormula α}
    (hφ : φ ∈ (logicW : Set (WFormula α))) : wClass φ = ⊤ :=
  top_unique ((wClass_le_iff _ φ).mpr (logicW_isC1C2C3.pr_rule hφ))

/-- A formula's equivalence class equals `⊤` in `WQuot α` iff the formula belongs to `logicW`. -/
@[simp, grind =]
theorem wClass_eq_top_iff [Nonempty α] (φ : WFormula α) :
    wClass φ = ⊤ ↔ φ ∈ (logicW : Set (WFormula α)) := by
  refine ⟨fun h ↦ ?_, wClass_eq_top_of_mem_logicW⟩
  have hLe : ⊤ ≤ wClass φ := h.ge
  rw [wQuot_top_def, wClass_le_iff] at hLe
  exact DerivesW.mp (derives_varphi1 logicW_isC1C2C3.isClosedAxTRCMAndEA _) hLe

/-- Equivalence `[φ] ≤ [ψ] ↔ [φ → ψ] = ⊤` in `WQuot α`. -/
theorem wClass_le_iff_imp_eq_top [Nonempty α] (φ ψ : WFormula α) :
    wClass φ ≤ wClass ψ ↔ wClass (φ.imp ψ) = ⊤ := by
  rw [wClass_le_iff, wClass_eq_top_iff]

end WQuotient

section NonCongruenceAndPartialImp

universe u

private theorem imp_imp_notMem_logicW {α : Type u} {α₀ β₀ α₁ β₁ : WFormula α}
    (hNot : α₁.imp β₁ ∉ (logicW : Set (WFormula α)))
    (hNe : α₀.imp β₀ ≠ α₁.imp β₁) :
    (α₀.imp β₀).imp (α₁.imp β₁) ∉ (logicW : Set (WFormula α)) := by
  classical
  rw [imp_mem_logicW_iff]
  intro hSub
  have hMem : α₁.imp β₁ ∈ ((α₁.imp β₁).elemConj : Set (WFormula α)) \ logicW :=
    ⟨by simp, hNot⟩
  have hIn := hSub hMem
  simp only [WFormula.elemConj_imp, Finset.coe_singleton, Set.mem_sdiff,
    Set.mem_singleton_iff] at hIn
  exact hNe hIn.1.symm

/-- An implication `var a → var b` between distinct propositional variables is not in `logicW`. -/
theorem var_imp_var_notMem_logicW {α : Type u} {a b : α} (hab : a ≠ b) :
    (WFormula.var a).imp (WFormula.var b) ∉ (logicW : Set (WFormula α)) := by
  classical
  rw [imp_mem_logicW_iff]
  intro hSub
  have hMem : WFormula.var b ∈ ((WFormula.var b).elemConj : Set (WFormula α)) \ logicW :=
    ⟨by simp, var_notMem_logicW b⟩
  have hIn := hSub hMem
  simp only [WFormula.elemConj_var, Finset.coe_singleton, Set.mem_sdiff,
    Set.mem_singleton_iff] at hIn
  exact hab (WFormula.var.inj hIn.1).symm

private def repeatAnd {α : Type u} (φ : WFormula α) : ℕ → WFormula α
  | 0 => φ
  | n + 1 => (repeatAnd φ n).and φ

private lemma size_repeatAnd_lt {α : Type u} (φ : WFormula α) {m n : ℕ} (hmn : m < n) :
    (repeatAnd φ m).size < (repeatAnd φ n).size := by
  induction hmn with
  | refl =>
    have hpos := φ.size_pos
    simp only [repeatAnd, WFormula.size_and]
    omega
  | step _ ih =>
    have hpos := φ.size_pos
    simp only [repeatAnd, WFormula.size_and]
    omega

private lemma repeatAnd_injective {α : Type u} (φ : WFormula α) :
    Function.Injective (repeatAnd φ) := by
  intro m n hEq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact False.elim (Nat.ne_of_lt (size_repeatAnd_lt φ hlt) (congrArg WFormula.size hEq))
  · rfl
  · exact False.elim (Nat.ne_of_lt (size_repeatAnd_lt φ hgt) (congrArg WFormula.size hEq).symm)

variable {α : Type u} [DecidableEq α]

/-- Non-congruence of implication on `WQuot α`: if `α₀ → β₀ ∉ logicW` and
`α₀ → β₀ ≠ α₁ → β₁`, then `[α₀ → β₀] ≠ [α₁ → β₁]`. -/
theorem wClass_imp_ne_of_notMem_logicW {α₀ β₀ α₁ β₁ : WFormula α}
    (hNot : α₀.imp β₀ ∉ (logicW : Set (WFormula α)))
    (hNe : α₀.imp β₀ ≠ α₁.imp β₁) :
    wClass (α₀.imp β₀) ≠ wClass (α₁.imp β₁) := fun hEq ↦
  imp_imp_notMem_logicW hNot hNe.symm ((wClass_le_iff (α₁.imp β₁) (α₀.imp β₀)).mp hEq.symm.le)

/-- Explicit non-congruence witness for distinct variables `a ≠ b`: `[a ∧ a] = [a]`, while
`[(a ∧ a) → b] ≠ [a → b]`, and neither implication lies in the `minimalWDOp`-theory of the
other. -/
theorem wClass_noncongruence_example {a b : α} (hab : a ≠ b) :
    wClass ((WFormula.var a).and (WFormula.var a)) = wClass (WFormula.var a) ∧
    wClass (((WFormula.var a).and (WFormula.var a)).imp (WFormula.var b)) ≠
      wClass ((WFormula.var a).imp (WFormula.var b)) ∧
    ((WFormula.var a).and (WFormula.var a)).imp (WFormula.var b) ∉
      minimalWDOp {(WFormula.var a).imp (WFormula.var b)} ∧
    (WFormula.var a).imp (WFormula.var b) ∉
      minimalWDOp {((WFormula.var a).and (WFormula.var a)).imp (WFormula.var b)} := by
  have hB1 := (minimalWDOp_isWellDeterminedB12 (α := α)).1
  have hEqAnd : wClass ((WFormula.var a).and (WFormula.var a)) = wClass (WFormula.var a) :=
    wInf_idem (wClass (WFormula.var a))
  have hNot1 : (WFormula.var a).imp (WFormula.var b) ∉ (logicW : Set (WFormula α)) :=
    var_imp_var_notMem_logicW hab
  have hNot2 : ((WFormula.var a).and (WFormula.var a)).imp (WFormula.var b) ∉
      (logicW : Set (WFormula α)) := by
    intro hMem
    apply hNot1
    rw [← wClass_le_iff, ← hEqAnd, wClass_le_iff]
    exact hMem
  refine ⟨hEqAnd, ?_, ?_, ?_⟩
  · exact (wClass_imp_ne_of_notMem_logicW hNot1 (by simp)).symm
  · rw [← hB1, minimalWDOp_empty]
    exact imp_imp_notMem_logicW hNot2 (by simp)
  · rw [← hB1, minimalWDOp_empty]
    exact imp_imp_notMem_logicW hNot1 (by simp)

private lemma wRel_repeatAnd (φ : WFormula α) : ∀ n : ℕ, WRel (repeatAnd φ n) φ
  | 0 => wRel_equivalence.refl φ
  | n + 1 => by
    rw [← wClass_eq_iff]
    change wClass ((repeatAnd φ n).and φ) = wClass φ
    rw [← wClass_inf, wClass_eq_iff.mpr (wRel_repeatAnd φ n)]
    exact wInf_idem (wClass φ)

/-- Whenever `α₀ → β₀ ∉ logicW`, the set of equivalence classes `[α' → β']` with
`WRel α' α₀` and `WRel β' β₀` is infinite. -/
theorem wQuot_imp_set_infinite {α₀ β₀ : WFormula α}
    (hNot : α₀.imp β₀ ∉ (logicW : Set (WFormula α))) :
    {x : WQuot α | ∃ α' β' : WFormula α,
      WRel α' α₀ ∧ WRel β' β₀ ∧ x = wClass (α'.imp β')}.Infinite := by
  let f : ℕ → WQuot α := fun n ↦ wClass ((repeatAnd α₀ n).imp β₀)
  have hfNot : ∀ n : ℕ, (repeatAnd α₀ n).imp β₀ ∉ (logicW : Set (WFormula α)) := by
    intro n hMem
    apply hNot
    rw [← wClass_le_iff, ← wClass_eq_iff.mpr (wRel_repeatAnd α₀ n), wClass_le_iff]
    exact hMem
  have hfInj : Function.Injective f := by
    intro m n hEq
    by_contra hNe
    have hImpNe : (repeatAnd α₀ m).imp β₀ ≠ (repeatAnd α₀ n).imp β₀ := by
      intro hImpEq
      injection hImpEq with hRepEq _
      exact hNe (repeatAnd_injective α₀ hRepEq)
    exact wClass_imp_ne_of_notMem_logicW (hfNot m) hImpNe hEq
  exact Set.infinite_of_injective_forall_mem hfInj fun n ↦
    ⟨repeatAnd α₀ n, β₀, wRel_repeatAnd α₀ n, wRel_equivalence.refl β₀, rfl⟩

/-- Partial implication `x ⇀ y` on `WQuot α`: yields `some ⊤` when `x ≤ y`, and `none`
otherwise. -/
noncomputable def wPartialImp [Nonempty α] (x y : WQuot α) : Option (WQuot α) :=
  @ite _ (x ≤ y) (Classical.propDecidable _) (some ⊤) none

lemma wPartialImp_def [Nonempty α] (x y : WQuot α) :
    wPartialImp x y = @ite _ (x ≤ y) (Classical.propDecidable _) (some ⊤) none := rfl

lemma wPartialImp_of_le [Nonempty α] {x y : WQuot α} (h : x ≤ y) :
    wPartialImp x y = some ⊤ :=
  ite_eq_left h

lemma wPartialImp_of_not_le [Nonempty α] {x y : WQuot α} (h : ¬ x ≤ y) :
    wPartialImp x y = none :=
  ite_eq_right h

@[simp, grind =]
lemma wPartialImp_eq_some_top_iff [Nonempty α] {x y : WQuot α} :
    wPartialImp x y = some ⊤ ↔ x ≤ y := by
  by_cases h : x ≤ y
  · simp [wPartialImp_of_le h, h]
  · simp [wPartialImp_of_not_le h, h]

@[simp, grind =]
lemma wPartialImp_eq_none_iff [Nonempty α] {x y : WQuot α} :
    wPartialImp x y = none ↔ ¬ x ≤ y := by
  by_cases h : x ≤ y
  · simp [wPartialImp_of_le h, h]
  · simp [wPartialImp_of_not_le h, h]

/-- On formula equivalence classes, `wPartialImp [φ] [ψ] = some ⊤` iff `φ → ψ ∈ logicW`. -/
theorem wPartialImp_wClass_eq_some_iff [Nonempty α] (φ ψ : WFormula α) :
    wPartialImp (wClass φ) (wClass ψ) = some ⊤ ↔ φ.imp ψ ∈ (logicW : Set (WFormula α)) := by
  rw [wPartialImp_eq_some_top_iff, wClass_le_iff]

/-- Whenever `[φ] ≤ [ψ]`, `wPartialImp [φ] [ψ]` returns `some [φ → ψ]`. -/
theorem wPartialImp_wClass_eq_some_wClass_imp [Nonempty α] {φ ψ : WFormula α}
    (h : wClass φ ≤ wClass ψ) :
    wPartialImp (wClass φ) (wClass ψ) = some (wClass (φ.imp ψ)) := by
  rw [wPartialImp_of_le h, (wClass_le_iff_imp_eq_top φ ψ).mp h]

end NonCongruenceAndPartialImp

end Papers.arxiv_2607_15664
