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

public import Papers.arxiv_2607_15664.PolyTimeDecidability

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# The Extension $W + (\mathit{MP})$ and Finite-Variable Fragments of $\mathbf{Cl}$ and $\mathbf{W}$

Formalization of Section 9 (`sec:8`, excluding the $\mathrm{coNP}$-completeness of classical
conjunctive-implicative tautologies already proved in `ClassicalComplexity`) of Gorbunov and
Rybakov, *Semantics for the minimal well-determined logic* (`arXiv:2607.15664`, CC0 1.0):

- The consequence operator `wPlusMPOp` of the logic $W + (\mathit{MP})$ (`DerivesWPlusMP`), proving
  that it is a standard consistent consequence operation extending `minimalWDOp` whose tautology
  set `wPlusMPOp ∅` equals `logicW` (hence belongs to $\mathrm{P}$), characterizing its theories,
  and showing that it is neither `(B1)`/`(B2)` well-determined nor `(WD)`-closed.
- Conditional non-reducibility of `ClassicalTautologies ℕ` to `logicW` under `¬ PEqNP`,
  polynomial-time decidability and reducibility to `logicW` of each finite-variable fragment
  `ClassicalFragment k`, and polynomial-time reducibility of `logicW` to `OneVarFragment` and
  `WFragment k` (`1 ≤ k`).

## Main declarations

- `Papers.arxiv_2607_15664.wPlusMPOp`, `Papers.arxiv_2607_15664.wPlusMPOp_isStandard`,
  `Papers.arxiv_2607_15664.wPlusMPOp_mp_closed`,
  `Papers.arxiv_2607_15664.isTheory_wPlusMP_iff`,
  `Papers.arxiv_2607_15664.wPlusMPOp_empty_eq_logicW`,
  `Papers.arxiv_2607_15664.minimalWDOp_le_wPlusMPOp`,
  `Papers.arxiv_2607_15664.wPlusMPOp_not_wellDetermined`,
  `Papers.arxiv_2607_15664.wPlusMPOp_empty_inP`,
  `Papers.arxiv_2607_15664.wPlusMPOp_isConsistent`
- `Papers.arxiv_2607_15664.not_polyTimeManyOneReducible_classicalTautologies_logicW`,
  `Papers.arxiv_2607_15664.ClassicalFragment`, `Papers.arxiv_2607_15664.classicalFragment_inP`,
  `Papers.arxiv_2607_15664.polyTimeManyOneReducible_classicalFragment_logicW`,
  `Papers.arxiv_2607_15664.WFragment`, `Papers.arxiv_2607_15664.OneVarFragment`,
  `Papers.arxiv_2607_15664.oneVarFragment_eq_wFragment_one`,
  `Papers.arxiv_2607_15664.wFragment_inP`, `Papers.arxiv_2607_15664.oneVarFragment_inP`,
  `Papers.arxiv_2607_15664.reduceWToOneVar`,
  `Papers.arxiv_2607_15664.computableInPolyTime_reduceWToOneVar`,
  `Papers.arxiv_2607_15664.polyTimeManyOneReducible_logicW_oneVarFragment`,
  `Papers.arxiv_2607_15664.polyTimeManyOneReducible_logicW_wFragment`

## Source correspondence

- `main-v9-eng-arXiv.tex` (`sec:8`, lines 1505–1511): `wPlusMPOp`,
  `wPlusMPOp_isStandard`, `wPlusMPOp_mp_closed`, `isTheory_wPlusMP_iff`,
  `wPlusMPOp_empty_eq_logicW`, `minimalWDOp_le_wPlusMPOp`, `wPlusMPOp_not_wellDetermined`,
  `wPlusMPOp_empty_inP`, `wPlusMPOp_isConsistent`.
- `main-v9-eng-arXiv.tex` (`sec:8`, lines 1565–1588):
  `not_polyTimeManyOneReducible_classicalTautologies_logicW`, `ClassicalFragment`,
  `classicalFragment_inP`, `polyTimeManyOneReducible_classicalFragment_logicW`, `WFragment`,
  `OneVarFragment`, `oneVarFragment_eq_wFragment_one`, `wFragment_inP`, `oneVarFragment_inP`,
  `reduceWToOneVar`, `computableInPolyTime_reduceWToOneVar`,
  `polyTimeManyOneReducible_logicW_oneVarFragment`, `polyTimeManyOneReducible_logicW_wFragment`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

open Computability
open PaperLib.Computability.Complexity (PEqNP)

universe u

/-! ### 1. The extension $W + (\mathit{MP})$ and failure of well-determinedness -/

section WPlusMP

section DerivesWPlusMPProps

variable {α : Type u}

/-- Cut/substitution of premises for `DerivesWPlusMP`. -/
theorem DerivesWPlusMP.bind {X Y : Set (WFormula α)} (hXY : ∀ ψ ∈ X, DerivesWPlusMP Y ψ)
    {φ : WFormula α} (h : DerivesWPlusMP X φ) : DerivesWPlusMP Y φ := by
  induction h with
  | hyp hMem => exact hXY _ hMem
  | logicW hW => exact DerivesWPlusMP.logicW hW
  | ad _ _ ih₁ ih₂ => exact DerivesWPlusMP.ad ih₁ ih₂
  | sl _ ih => exact DerivesWPlusMP.sl ih
  | sr _ ih => exact DerivesWPlusMP.sr ih
  | mp _ _ ih₁ ih₂ => exact DerivesWPlusMP.mp ih₁ ih₂

/-- Monotonicity of `DerivesWPlusMP` with respect to premise sets. -/
theorem DerivesWPlusMP.mono {X Y : Set (WFormula α)} (hXY : X ⊆ Y) {φ : WFormula α}
    (h : DerivesWPlusMP X φ) : DerivesWPlusMP Y φ :=
  h.bind fun _ hMem ↦ DerivesWPlusMP.hyp (hXY hMem)

/-- Substitution structurality for `DerivesWPlusMP`. -/
theorem DerivesWPlusMP.subst (ε : WSubst α) {X : Set (WFormula α)} {φ : WFormula α}
    (h : DerivesWPlusMP X φ) : DerivesWPlusMP (WFormula.subst ε '' X) (φ.subst ε) := by
  induction h with
  | hyp hMem => exact DerivesWPlusMP.hyp ⟨_, hMem, rfl⟩
  | logicW hW => exact DerivesWPlusMP.logicW (isInvariant_iff.mp logicW_isInvariant ε hW)
  | ad _ _ ih₁ ih₂ => exact DerivesWPlusMP.ad ih₁ ih₂
  | sl _ ih => exact DerivesWPlusMP.sl ih
  | sr _ ih => exact DerivesWPlusMP.sr ih
  | mp _ _ ih₁ ih₂ => exact DerivesWPlusMP.mp ih₁ ih₂

/-- Consequence operator `wPlusMPOp` of the logic $W + (\mathit{MP})$. -/
def wPlusMPOp : ClosureOperator (Set (WFormula α)) :=
  ClosureOperator.mk₂ (fun X ↦ {φ | DerivesWPlusMP X φ})
    (fun _ _ hφ ↦ DerivesWPlusMP.hyp hφ) (fun _ _ hXY _ hφ ↦ hφ.bind hXY)

lemma wPlusMPOp_def (X : Set (WFormula α)) : wPlusMPOp X = {φ | DerivesWPlusMP X φ} := rfl

@[simp, grind =]
lemma mem_wPlusMPOp_iff {X : Set (WFormula α)} {φ : WFormula α} :
    φ ∈ wPlusMPOp X ↔ DerivesWPlusMP X φ := Iff.rfl

/-- `wPlusMPOp` is a standard consequence operation (`(A4)` structurality and `(A5)`
finitariness). -/
theorem wPlusMPOp_isStandard :
    IsStandardConsequence (wPlusMPOp : ClosureOperator (Set (WFormula α))) := by
  classical
  rw [isStandardConsequence_iff]
  refine ⟨fun ε X _ ⟨φ, hφ, hEq⟩ ↦ hEq ▸ hφ.subst ε, fun X φ hφ ↦ ?_⟩
  induction hφ with
  | @hyp φ' hMem => exact ⟨{φ'}, by simpa using hMem, DerivesWPlusMP.hyp (by simp)⟩
  | logicW hW => exact ⟨∅, by simp, DerivesWPlusMP.logicW hW⟩
  | ad _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hSub₁, hD₁⟩; rcases ih₂ with ⟨Δ₂, hSub₂, hD₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hSub₁ hSub₂,
      DerivesWPlusMP.ad (hD₁.mono (by simp)) (hD₂.mono (by simp))⟩
  | sl _ ih => rcases ih with ⟨Δ, hSub, hD⟩; exact ⟨Δ, hSub, DerivesWPlusMP.sl hD⟩
  | sr _ ih => rcases ih with ⟨Δ, hSub, hD⟩; exact ⟨Δ, hSub, DerivesWPlusMP.sr hD⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hSub₁, hD₁⟩; rcases ih₂ with ⟨Δ₂, hSub₂, hD₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hSub₁ hSub₂,
      DerivesWPlusMP.mp (hD₁.mono (by simp)) (hD₂.mono (by simp))⟩

/-- Every theory `wPlusMPOp X` is closed under modus ponens `(MP)`. -/
theorem wPlusMPOp_mp_closed (X : Set (WFormula α)) {φ ψ : WFormula α}
    (hφ : φ ∈ wPlusMPOp X) (hImp : φ.imp ψ ∈ wPlusMPOp X) : ψ ∈ wPlusMPOp X :=
  DerivesWPlusMP.mp hφ hImp

/-- Characterization of the theories of $W + (\mathit{MP})$: `T` is of the form `wPlusMPOp X` iff
`logicW ⊆ T`, `T` is closed under `R''`, and `T` is closed under `(MP)`. -/
theorem isTheory_wPlusMP_iff (T : Set (WFormula α)) :
    (∃ X : Set (WFormula α), T = wPlusMPOp X) ↔
      (logicW : Set (WFormula α)) ⊆ T ∧ IsClosedUnderR'' T ∧
        (∀ {φ ψ : WFormula α}, φ ∈ T → φ.imp ψ ∈ T → ψ ∈ T) := by
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨fun _ hW ↦ DerivesWPlusMP.logicW hW,
      ⟨fun h₁ h₂ ↦ DerivesWPlusMP.ad h₁ h₂, fun h ↦ DerivesWPlusMP.sl h,
        fun h ↦ DerivesWPlusMP.sr h⟩,
      fun h₁ h₂ ↦ DerivesWPlusMP.mp h₁ h₂⟩
  · rintro ⟨hWSub, hR'', hMP⟩
    refine ⟨T, Set.Subset.antisymm (wPlusMPOp.le_closure T) fun φ hφ ↦ ?_⟩
    induction hφ with
    | hyp hMem => exact hMem
    | logicW hW => exact hWSub hW
    | ad _ _ ih₁ ih₂ => exact hR''.1 ih₁ ih₂
    | sl _ ih => exact hR''.2.1 ih
    | sr _ ih => exact hR''.2.2 ih
    | mp _ _ ih₁ ih₂ => exact hMP ih₁ ih₂

/-- The tautology set `wPlusMPOp ∅` of $W + (\mathit{MP})$ coincides with `logicW`. -/
@[simp, grind =]
theorem wPlusMPOp_empty_eq_logicW : wPlusMPOp (∅ : Set (WFormula α)) = logicW := by
  refine Set.Subset.antisymm (fun φ hφ ↦ ?_) (fun _ hW ↦ DerivesWPlusMP.logicW hW)
  induction hφ with
  | hyp hMem => exact False.elim hMem
  | logicW hW => exact hW
  | ad _ _ ih₁ ih₂ => exact DerivesW.ad ih₁ ih₂
  | sl _ ih => exact DerivesW.mp ih (DerivesW.ax2 _ _)
  | sr _ ih => exact DerivesW.mp ih (derives_varphi2 logicW_isC1C2C3.isClosedAxTRCMAndEA _ _)
  | mp _ _ ih₁ ih₂ => exact DerivesW.mp ih₁ ih₂

end DerivesWPlusMPProps

/-- `wPlusMPOp` extends `minimalWDOp` pointwise: `minimalWDOp X ⊆ wPlusMPOp X`. -/
theorem minimalWDOp_le_wPlusMPOp {α : Type u} [DecidableEq α] :
    ∀ X : Set (WFormula α), minimalWDOp X ⊆ wPlusMPOp X := by
  have hCl := logicW_isC1C2C3 (α := α).isClosedAxTRCMAndEA
  intro X φ hφ
  rw [mem_minimalWDOp_iff, mem_extConsequence_iff_bigConj hCl] at hφ
  rcases hφ with ⟨Γ, hΓ, hSub, hImp⟩
  have hΓD : (Γ : Set (WFormula α)) ⊆ wPlusMPOp X := fun ψ hψ ↦
    (hSub hψ).elim DerivesWPlusMP.hyp DerivesWPlusMP.logicW
  have hBigD := mem_of_buildsConj_of_ad (L := wPlusMPOp X)
    (fun h₁ h₂ ↦ DerivesWPlusMP.ad h₁ h₂) (buildsConj_bigConj Γ hΓ) hΓD
  exact DerivesWPlusMP.mp hBigD (DerivesWPlusMP.logicW hImp)

/-- `wPlusMPOp` is not well-determined: it fails both `(B1)` and `(WD)`, as witnessed by
`{(var 0) ∧ ((var 0) → (var 1))}` and `var 1`. -/
theorem wPlusMPOp_not_wellDetermined :
    ¬ IsWellDeterminedB12 (wPlusMPOp : ClosureOperator (Set (WFormula ℕ))) ∧
      ¬ SatisfiesWD (wPlusMPOp : ClosureOperator (Set (WFormula ℕ))) := by
  let p := WFormula.var 0; let q := WFormula.var 1; let φ := p.and (p.imp q)
  have hqMem : q ∈ wPlusMPOp {φ} := by
    have hφ : DerivesWPlusMP {φ} φ := DerivesWPlusMP.hyp (Set.mem_singleton φ)
    exact DerivesWPlusMP.mp (DerivesWPlusMP.sr hφ) (DerivesWPlusMP.sl hφ)
  have hImpNot : φ.imp q ∉ wPlusMPOp (∅ : Set (WFormula ℕ)) := by
    rw [wPlusMPOp_empty_eq_logicW, mem_logicW_iff_isWTautology, isWTautology_imp_eq_true]
    intro hAll
    rcases hAll q (by simp [q]) with hT | hMem
    · simp [q] at hT
    · simp [φ, p, q] at hMem
  refine ⟨fun hB ↦ hImpNot ((hB.1 q φ).mpr hqMem), fun hWD ↦ ?_⟩
  exact hImpNot ((hWD {φ} (Finset.singleton_nonempty φ) q).mpr (by simpa using hqMem)
    (imp_mem_impConjSet (BuildsConj.single φ) q))

/-- The tautology set `wPlusMPOp ∅` belongs to `InP encodeWFormula`. -/
theorem wPlusMPOp_empty_inP : InP encodeWFormula (wPlusMPOp (∅ : Set (WFormula ℕ))) := by
  rw [wPlusMPOp_empty_eq_logicW]; exact inP_logicW

/-- `wPlusMPOp` over `WFormula ℕ` is a consistent logic (`wPlusMPOp ∅ ≠ Set.univ`). -/
theorem wPlusMPOp_isConsistent :
    IsConsistentLogic (wPlusMPOp : ClosureOperator (Set (WFormula ℕ))) := by
  rw [isConsistentLogic_iff, wPlusMPOp_empty_eq_logicW]; intro hUniv
  have hMem : WFormula.var 0 ∈ (logicW : Set (WFormula ℕ)) := by rw [hUniv]; trivial
  exact var_notMem_logicW 0 hMem

end WPlusMP

/-! ### 2. Non-reducibility of classical tautologies and finite-variable fragments -/

section NonReducibilityAndFragments

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma wFormula_encode_id :
    ComputableInPolyTime encodeWFormula (id : List Bool → List Bool) encodeWFormula :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Under `¬ PEqNP`, classical tautologies do not polynomial-time many-one reduce to
`logicW`. -/
theorem not_polyTimeManyOneReducible_classicalTautologies_logicW (hPNeNP : ¬ PEqNP) :
    ¬ PolyTimeManyOneReducible encodeWFormula encodeWFormula (ClassicalTautologies ℕ) logicW :=
  not_polyTimeManyOneReducible_of_compl_threeSAT_of_inP hPNeNP
    polyTimeManyOneReducible_threeSAT_compl_classicalTautologies inP_logicW

/-- The `k`-variable fragment of classical conjunctive-implicative tautologies. -/
def ClassicalFragment (k : ℕ) : Set (WFormula ℕ) :=
  {φ | (∀ a ∈ φ.varSet, a < k) ∧ φ ∈ ClassicalTautologies ℕ}

lemma classicalFragment_def (k : ℕ) :
    ClassicalFragment k = {φ | (∀ a ∈ φ.varSet, a < k) ∧ φ ∈ ClassicalTautologies ℕ} := rfl

@[simp, grind =]
lemma mem_classicalFragment_iff {k : ℕ} {φ : WFormula ℕ} :
    φ ∈ ClassicalFragment k ↔ (∀ a ∈ φ.varSet, a < k) ∧ φ ∈ ClassicalTautologies ℕ := Iff.rfl

/-- `ClassicalFragment 0` is empty because every formula contains at least one variable. -/
theorem classicalFragment_zero : ClassicalFragment 0 = ∅ := by
  ext φ; simp only [mem_classicalFragment_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h _; obtain ⟨a, ha⟩ := φ.varSet_nonempty; exact Nat.not_lt_zero a (h a ha)

/-- Non-vacuity witness for `ClassicalFragment k` when `1 ≤ k`: `(var 0) → (var 0)` is a member
while `var 0` is not. -/
theorem classicalFragment_witness {k : ℕ} (hk : 1 ≤ k) :
    (WFormula.var 0).imp (WFormula.var 0) ∈ ClassicalFragment k ∧
      WFormula.var 0 ∉ ClassicalFragment k := by
  refine ⟨⟨fun a ha ↦ ?_, fun v ↦ ?_⟩, fun h ↦ var_notMem_classicalTautologies 0 h.2⟩
  · simp only [WFormula.varSet_imp, WFormula.varSet_var, Set.union_self,
      Set.mem_singleton_iff] at ha; omega
  · simp only [WFormula.evalBool_imp, WFormula.evalBool_var]; cases v 0 <;> rfl

private def varsLt (k : ℕ) (w : List Bool) : Bool :=
  (List.range (falseBefore w w.length)).all fun i ↦ decide (nthUnaryToken w i < k + 2)

private lemma varsLt_encodeWFormula (k : ℕ) (φ : WFormula ℕ) :
    varsLt k (encodeWFormula φ) = true ↔ ∀ a ∈ φ.varSet, a < k := by
  have hbin : ∀ {c : ℕ} {ψ χ : WFormula ℕ}, c < 2 →
      ((∀ t ∈ wFormulaTokens ψ, t < k + 2) ↔ ∀ a ∈ ψ.varSet, a < k) →
      ((∀ t ∈ wFormulaTokens χ, t < k + 2) ↔ ∀ a ∈ χ.varSet, a < k) →
      ((∀ t ∈ wFormulaTokens ψ ++ wFormulaTokens χ ++ [c], t < k + 2) ↔
        ∀ a ∈ ψ.varSet ∪ χ.varSet, a < k) := by
    intro c ψ χ hc ihψ ihχ
    simp only [List.mem_append, List.mem_singleton, Set.mem_union]
    exact ⟨fun h a ha ↦ ha.elim (fun h1 ↦ ihψ.mp (fun t ht ↦ h t (Or.inl (Or.inl ht))) a h1)
        (fun h2 ↦ ihχ.mp (fun t ht ↦ h t (Or.inl (Or.inr ht))) a h2),
      fun h t ht ↦ ht.elim (fun h1 ↦ h1.elim (ihψ.mpr (fun a ha ↦ h a (Or.inl ha)) t)
        (ihχ.mpr (fun a ha ↦ h a (Or.inr ha)) t)) (fun heq ↦ heq ▸ by omega)⟩
  have htokens : (∀ t ∈ wFormulaTokens φ, t < k + 2) ↔ ∀ a ∈ φ.varSet, a < k := by
    induction φ with
    | var a => simp only [wFormulaTokens_var, List.mem_singleton, forall_eq, WFormula.varSet_var,
        Set.mem_singleton_iff]; omega
    | and ψ χ ihψ ihχ => rw [wFormulaTokens_and, WFormula.varSet_and]; exact hbin (by omega) ihψ ihχ
    | imp ψ χ ihψ ihχ => rw [wFormulaTokens_imp, WFormula.varSet_imp]; exact hbin (by omega) ihψ ihχ
  rw [varsLt, falseBefore_encodeWFormula, List.all_eq_true, ← htokens]
  simp only [List.mem_range, decide_eq_true_eq, nthUnaryToken_encodeWFormula]
  refine ⟨fun h t ht ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; rw [wFormulaTokens_length_eq_size] at hi
    simpa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [wFormulaTokens_length_eq_size]; exact hi)] using h i hi
  · have hi' : i < (wFormulaTokens φ).length := by rw [wFormulaTokens_length_eq_size]; exact hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      h _ (List.getElem_mem hi')

private lemma computableInPolyTime_varsLt (k : ℕ) :
    ComputableInPolyTime encodeWFormula encodeBool (fun φ ↦ varsLt k (encodeWFormula φ)) := by
  let eid := (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime eid unaryUnit (fun w ↦ falseBefore w w.length) :=
    ((computableInPolyTime_id eid).prodMk (computableInPolyTime_length eid)).comp
      computableInPolyTime_falseBefore
  exact wFormula_encode_id.comp
    (hbound.forall_lt (plt computableInPolyTime_nthUnaryToken (pconst (k + 2))))

private def maskList : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, mask => decide (mask % 2 = 1) :: maskList k (mask / 2)

private def encodeValuation : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, v => (if v 0 then 1 else 0) + 2 * encodeValuation k (fun a ↦ v (a + 1))

private lemma encodeValuation_lt (k : ℕ) (v : ℕ → Bool) : encodeValuation k v < 2 ^ k := by
  induction k generalizing v with
  | zero => simp [encodeValuation]
  | succ k ih =>
    simp only [encodeValuation, pow_succ]; have hlt := ih (fun a ↦ v (a + 1))
    by_cases hv0 : v 0 = true <;> simp [hv0] <;> omega

private lemma getD_maskList_encodeValuation (k : ℕ) (v : ℕ → Bool) {a : ℕ} (ha : a < k) :
    (maskList k (encodeValuation k v)).getD a false = v a := by
  induction k generalizing v a with
  | zero => omega
  | succ k ih =>
    cases a with
    | zero =>
      simp only [maskList, encodeValuation, List.getD_cons_zero]
      by_cases hv0 : v 0 = true <;> simp [hv0]
    | succ a =>
      simp only [maskList, encodeValuation, List.getD_cons_succ]
      have hdiv : ((if v 0 then 1 else 0) + 2 * encodeValuation k (fun b ↦ v (b + 1))) / 2 =
          encodeValuation k (fun b ↦ v (b + 1)) := by
        by_cases hv0 : v 0 = true
        · simp [hv0]; omega
        · simp [hv0]
      rw [hdiv]; exact ih (fun b ↦ v (b + 1)) (by omega)

private lemma evalBool_eq_of_eqOn {v₁ v₂ : ℕ → Bool} {φ : WFormula ℕ}
    (h : Set.EqOn v₁ v₂ φ.varSet) : φ.evalBool v₁ = φ.evalBool v₂ := by
  induction φ with
  | var a => exact h (by simp)
  | and ψ χ ihψ ihχ =>
    simp [ihψ (h.mono Set.subset_union_left), ihχ (h.mono Set.subset_union_right)]
  | imp ψ χ ihψ ihχ =>
    simp [ihψ (h.mono Set.subset_union_left), ihχ (h.mono Set.subset_union_right)]

private def evalAllMasks (k : ℕ) : ℕ → WFormula ℕ → Bool
  | 0, _ => true
  | m + 1, φ => evalAllMasks k m φ && φ.evalBool (fun a ↦ (maskList k m).getD a false)

private lemma evalAllMasks_eq_true_iff (k m : ℕ) (φ : WFormula ℕ) :
    evalAllMasks k m φ = true ↔
      ∀ mask < m, φ.evalBool (fun a ↦ (maskList k mask).getD a false) = true := by
  induction m with
  | zero => simp [evalAllMasks]
  | succ m ih =>
    rw [evalAllMasks, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ mask hm ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (h1 mask) (· ▸ h2),
      fun h ↦ ⟨fun mask hm ↦ h mask (Nat.lt_succ_of_lt hm), h m (Nat.lt_succ_self m)⟩⟩

private lemma computableInPolyTime_evalAllMasks (k m : ℕ) :
    ComputableInPolyTime encodeWFormula encodeBool (evalAllMasks k m) := by
  induction m with
  | zero => exact pconst true
  | succ m ih =>
    exact ih.and (((computableInPolyTime_id encodeWFormula).prodMk (pconst (maskList k m))).comp
      computableInPolyTime_evalBool_list)

/-- Every finite-variable fragment `ClassicalFragment k` is decidable in polynomial time under
`encodeWFormula`. -/
theorem classicalFragment_inP (k : ℕ) : InP encodeWFormula (ClassicalFragment k) := by
  refine inP_iff.mpr ⟨fun φ ↦ varsLt k (encodeWFormula φ) && evalAllMasks k (2 ^ k) φ,
    fun φ ↦ ?_, (computableInPolyTime_varsLt k).and (computableInPolyTime_evalAllMasks k (2 ^ k))⟩
  rw [mem_classicalFragment_iff, Bool.and_eq_true, varsLt_encodeWFormula,
    evalAllMasks_eq_true_iff, mem_classicalTautologies_iff]
  refine ⟨fun ⟨hv, ht⟩ ↦ ⟨hv, fun mask _ ↦ ht _⟩, fun ⟨hv, hm⟩ ↦ ⟨hv, fun v ↦ ?_⟩⟩
  have heq : Set.EqOn v (fun a ↦ (maskList k (encodeValuation k v)).getD a false) φ.varSet :=
    fun a ha ↦ (getD_maskList_encodeValuation k v (hv a ha)).symm
  rw [evalBool_eq_of_eqOn heq]; exact hm (encodeValuation k v) (encodeValuation_lt k v)

/-- Every finite-variable classical fragment polynomial-time many-one reduces to `logicW`. -/
theorem polyTimeManyOneReducible_classicalFragment_logicW (k : ℕ) :
    PolyTimeManyOneReducible encodeWFormula encodeWFormula (ClassicalFragment k) logicW := by
  obtain ⟨d, hd_iff, hd_poly⟩ := inP_iff.mp (classicalFragment_inP k)
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun φ ↦ if d φ then (WFormula.var 0).imp (WFormula.var 0) else WFormula.var 0,
      ComputableInPolyTime.ite hd_poly (pconst ((WFormula.var 0).imp (WFormula.var 0)))
        (pconst (WFormula.var 0)), fun φ ↦ ?_⟩
  rw [hd_iff]; cases hd : d φ
  · simp only [hd, Bool.false_eq_true, ↓reduceIte, false_iff]; exact var_notMem_logicW 0
  · simp only [hd, ↓reduceIte, true_iff]
    exact derives_varphi1 logicW_isC1C2C3.isClosedAxTRCMAndEA (WFormula.var 0)

/-- The `k`-variable fragment of `logicW`. -/
def WFragment (k : ℕ) : Set (WFormula ℕ) :=
  {φ | (∀ a ∈ φ.varSet, a < k) ∧ φ ∈ (logicW : Set (WFormula ℕ))}

lemma wFragment_def (k : ℕ) :
    WFragment k = {φ | (∀ a ∈ φ.varSet, a < k) ∧ φ ∈ (logicW : Set (WFormula ℕ))} := rfl

@[simp, grind =]
lemma mem_wFragment_iff {k : ℕ} {φ : WFormula ℕ} :
    φ ∈ WFragment k ↔ (∀ a ∈ φ.varSet, a < k) ∧ φ ∈ (logicW : Set (WFormula ℕ)) := Iff.rfl

/-- The one-variable fragment of `logicW` over variable `0`. -/
def OneVarFragment : Set (WFormula ℕ) :=
  {φ | (∀ a ∈ φ.varSet, a = 0) ∧ φ ∈ (logicW : Set (WFormula ℕ))}

lemma oneVarFragment_def :
    OneVarFragment = {φ | (∀ a ∈ φ.varSet, a = 0) ∧ φ ∈ (logicW : Set (WFormula ℕ))} := rfl

@[simp, grind =]
lemma mem_oneVarFragment_iff {φ : WFormula ℕ} :
    φ ∈ OneVarFragment ↔ (∀ a ∈ φ.varSet, a = 0) ∧ φ ∈ (logicW : Set (WFormula ℕ)) := Iff.rfl

/-- `OneVarFragment` coincides with `WFragment 1`. -/
theorem oneVarFragment_eq_wFragment_one : OneVarFragment = WFragment 1 := by
  ext φ; simp only [mem_oneVarFragment_iff, mem_wFragment_iff, Nat.lt_one_iff]

/-- Every fragment `WFragment k` is decidable in polynomial time under `encodeWFormula`. -/
theorem wFragment_inP (k : ℕ) : InP encodeWFormula (WFragment k) := by
  have hVars : InP encodeWFormula {φ : WFormula ℕ | ∀ a ∈ φ.varSet, a < k} :=
    inP_iff.mpr ⟨fun φ ↦ varsLt k (encodeWFormula φ), fun φ ↦ (varsLt_encodeWFormula k φ).symm,
      computableInPolyTime_varsLt k⟩
  exact hVars.inter inP_logicW

/-- `OneVarFragment` is decidable in polynomial time under `encodeWFormula`. -/
theorem oneVarFragment_inP : InP encodeWFormula OneVarFragment := by
  rw [oneVarFragment_eq_wFragment_one]; exact wFragment_inP 1

/-- `WFragment 0` is empty because every formula contains at least one variable. -/
theorem wFragment_zero : WFragment 0 = ∅ := by
  ext φ; simp only [mem_wFragment_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h _; obtain ⟨a, ha⟩ := φ.varSet_nonempty; exact Nat.not_lt_zero a (h a ha)

/-- Non-vacuity witness for `WFragment k` when `1 ≤ k`: `(var 0) → (var 0)` is a member while
`var 0` is not. -/
theorem wFragment_witness {k : ℕ} (hk : 1 ≤ k) :
    (WFormula.var 0).imp (WFormula.var 0) ∈ WFragment k ∧ WFormula.var 0 ∉ WFragment k :=
  ⟨⟨fun a ha ↦ by
      simp only [WFormula.varSet_imp, WFormula.varSet_var, Set.union_self,
        Set.mem_singleton_iff] at ha; omega,
    derives_varphi1 logicW_isC1C2C3.isClosedAxTRCMAndEA (WFormula.var 0)⟩,
   fun h ↦ var_notMem_logicW 0 h.2⟩

/-- Polynomial-time many-one reduction mapping `logicW` into its one-variable fragment. -/
def reduceWToOneVar (φ : WFormula ℕ) : WFormula ℕ :=
  if isWTautology φ then (WFormula.var 0).imp (WFormula.var 0) else WFormula.var 0

lemma reduceWToOneVar_def (φ : WFormula ℕ) : reduceWToOneVar φ =
    if isWTautology φ then (WFormula.var 0).imp (WFormula.var 0) else WFormula.var 0 := rfl

/-- `reduceWToOneVar` is computable in polynomial time under `encodeWFormula`. -/
theorem computableInPolyTime_reduceWToOneVar :
    ComputableInPolyTime encodeWFormula encodeWFormula reduceWToOneVar :=
  (ComputableInPolyTime.ite computableInPolyTime_isWTautology
    (pconst ((WFormula.var 0).imp (WFormula.var 0))) (pconst (WFormula.var 0))).of_eq fun _ ↦ rfl

/-- `logicW` polynomial-time many-one reduces to its one-variable fragment `OneVarFragment`. -/
theorem polyTimeManyOneReducible_logicW_oneVarFragment :
    PolyTimeManyOneReducible encodeWFormula encodeWFormula logicW OneVarFragment := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨reduceWToOneVar, computableInPolyTime_reduceWToOneVar, fun φ ↦ ?_⟩
  rw [mem_logicW_iff_isWTautology, mem_oneVarFragment_iff, reduceWToOneVar_def]
  cases h : isWTautology φ
  · simp [var_notMem_logicW 0]
  · simp [derives_varphi1 logicW_isC1C2C3.isClosedAxTRCMAndEA (WFormula.var 0)]

/-- For every `1 ≤ k`, `logicW` polynomial-time many-one reduces to `WFragment k`. -/
theorem polyTimeManyOneReducible_logicW_wFragment {k : ℕ} (hk : 1 ≤ k) :
    PolyTimeManyOneReducible encodeWFormula encodeWFormula logicW (WFragment k) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨reduceWToOneVar, computableInPolyTime_reduceWToOneVar, fun φ ↦ ?_⟩
  rw [mem_logicW_iff_isWTautology, mem_wFragment_iff, reduceWToOneVar_def]
  cases h : isWTautology φ
  · simp [var_notMem_logicW 0]
  · simp [derives_varphi1 logicW_isC1C2C3.isClosedAxTRCMAndEA (WFormula.var 0)]; omega

end NonReducibilityAndFragments

end Papers.arxiv_2607_15664
