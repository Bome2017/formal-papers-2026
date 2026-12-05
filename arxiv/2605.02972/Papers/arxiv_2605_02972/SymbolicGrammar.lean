module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Erez, "Non-Monotone Response Modules
   and Cascades from the EML Operator for Reduced Models of Biological Dynamics",
   arXiv:2605.02972, https://arxiv.org/abs/2605.02972. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02972.EMLModule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Restricted EML and Hill Symbolic-Regression Grammars

Formalizes the restricted EML expression grammar, parallel Hill expression grammar, commutative
canonicalization and exact bounded enumeration, the depth-one monotonicity and overshoot
dichotomy, and the empirical least-squares, validation, and information-criterion objective from
Amir Erez (arXiv:2605.02972).

## Main declarations
- `GateParam`, `EMLExpr`, `EMLExpr.eval`, `EMLExpr.CommEq`, `EMLExpr.canon`: restricted EML
  grammar `E ::= R | G(E) | E + E`, parameterized evaluation, and canonical forms up to sum
  commutativity.
- `emlBounded25`, `emlBounded35`, `emlBounded25_complete`, `emlBounded35_complete`: exact
  enumerations of the 11 canonical expressions with depth at most 2 and at most 5 nodes, and
  the 12 canonical expressions with depth at most 3 and at most 5 nodes.
- `HillParam`, `HillExpr`, `HillExpr.eval`, `HillExpr.eval_monotoneOn`,
  `HillExpr.eval_strictMonoOn`: parallel Hill grammar `E ::= R | H(E) | E + E` and monotonicity
  for nonnegative amplitudes.
- `HasRiseThenFall`, `hillOneBlock_not_hasRiseThenFall`, `emlOneGate_hasRiseThenFall_static`,
  `hillTwoSum_hasRiseThenFall_static`: depth-one monotonicity obstruction for Hill blocks versus
  non-monotonicity of a single EML gate or an opposing-amplitude Hill pair.
- `unitRecruitment`, `staticResponse`, `flooredSEM`, `weightedChiSq`, `validationScore`,
  `aicScore`, `bicScore`: model-selection objective, parameter counts, and information criteria.

## Source correspondence
From `main.tex`:

- Section 2.1, Eqs. (6)--(10): `GateParam`, `EMLExpr`, `EMLExpr.depth`, `EMLExpr.nodeCount`,
  `EMLExpr.eval`, `EMLExpr.CommEq`, `EMLExpr.canon`, `unitRecruitment`, `staticResponse`,
  `weightedChiSq`, `validationScore`, and `emlValidationScore`.
- Section 2.1, Eq. (11) and Section 2.3: `HillParam`, `HillExpr`, `HillExpr.eval`,
  `HillExpr.eval_monotoneOn`, `HillExpr.eval_strictMonoOn`, `HasRiseThenFall`,
  `hillOneBlock_not_hasRiseThenFall`, `emlOneGate_hasRiseThenFall_static`, and
  `hillTwoSum_hasRiseThenFall_static`.
- Sections 2.2--2.3, Figs. 1--3, Appendix C (`\label{app:bestfit}`, Tables S1--S3), and
  Appendix F (`\label{app:computational_grammar}`, Eqs. (S23)--(S26)): `EMLExpr.emlBounded25`,
  `EMLExpr.emlBounded35`, `EMLExpr.emlBounded25_complete`, `EMLExpr.emlBounded35_complete`,
  `HillExpr.hillBounded35`, `emlStaticParamCount`, `emlRelaxParamCount`, `hillStaticParamCount`,
  `flooredSEM`, `aicScore`, `bicScore`, `lacroixGateParams`, `nandaPanelAParams`,
  `nandaPanelBParams`, `nandaPanelDParams`, `lacroixGateParams_c_pos`, `nanda_fitted_args_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02972

open Real Set

/-! ### Centered EML Gate Parameters and Restricted EML Grammar -/

/-- Continuous parameters `(a, b, c)` of a centered EML gate `x ↦ (c + x) ^ a - b * x - c ^ a`. -/
@[ext]
structure GateParam where
  /-- Power-law exponent `a`. -/
  a : ℝ
  /-- Linear suppression coefficient `b`. -/
  b : ℝ
  /-- Baseline shift `c`. -/
  c : ℝ

/-- Evaluate a centered EML gate with parameters `p` at scalar input `x`. -/
noncomputable def GateParam.eval (p : GateParam) (x : ℝ) : ℝ :=
  centeredGate p.a p.b p.c x

theorem GateParam.eval_def (p : GateParam) (x : ℝ) :
    p.eval x = (p.c + x) ^ p.a - p.b * x - p.c ^ p.a :=
  rfl

/-- Equivalence between `GateParam.eval p` and `centeredGate p.a p.b p.c`. -/
@[grind =]
theorem GateParam.eval_eq_centeredGate (p : GateParam) (x : ℝ) :
    p.eval x = centeredGate p.a p.b p.c x :=
  rfl

@[simp, grind =]
theorem GateParam.eval_zero (p : GateParam) : p.eval 0 = 0 := by simp [GateParam.eval]

/-- Restricted EML symbolic-regression grammar `E ::= R | G(E) | E + E`. -/
inductive EMLExpr : Type
  | varR : EMLExpr
  | gate : EMLExpr → EMLExpr
  | add : EMLExpr → EMLExpr → EMLExpr
  deriving DecidableEq, Repr

namespace EMLExpr

/-- Nested EML gate depth (`varR` has depth `0`, `gate` adds `1`, `add` takes the maximum). -/
def depth : EMLExpr → ℕ
  | .varR => 0
  | .gate e => e.depth + 1
  | .add e₁ e₂ => max e₁.depth e₂.depth

@[simp, grind =]
theorem depth_varR : varR.depth = 0 := rfl

@[simp, grind =]
theorem depth_gate (e : EMLExpr) : (gate e).depth = e.depth + 1 := rfl

@[simp, grind =]
theorem depth_add (e₁ e₂ : EMLExpr) : (add e₁ e₂).depth = max e₁.depth e₂.depth := rfl

/-- Total number of expression-tree nodes (`varR` counts `1`, `gate` adds `1`, `add` sums both
subtrees plus `1`). -/
def nodeCount : EMLExpr → ℕ
  | .varR => 1
  | .gate e => e.nodeCount + 1
  | .add e₁ e₂ => e₁.nodeCount + e₂.nodeCount + 1

@[simp, grind =]
theorem nodeCount_varR : varR.nodeCount = 1 := rfl

@[simp, grind =]
theorem nodeCount_gate (e : EMLExpr) : (gate e).nodeCount = e.nodeCount + 1 := rfl

@[simp, grind =]
theorem nodeCount_add (e₁ e₂ : EMLExpr) :
    (add e₁ e₂).nodeCount = e₁.nodeCount + e₂.nodeCount + 1 :=
  rfl

/-- Every `EMLExpr` has positive tree node count. -/
theorem nodeCount_pos (e : EMLExpr) : 0 < e.nodeCount := by cases e <;> simp

/-- Number of centered EML gates in an expression tree. -/
def gateCount : EMLExpr → ℕ
  | .varR => 0
  | .gate e => e.gateCount + 1
  | .add e₁ e₂ => e₁.gateCount + e₂.gateCount

@[simp, grind =]
theorem gateCount_varR : varR.gateCount = 0 := rfl

@[simp, grind =]
theorem gateCount_gate (e : EMLExpr) : (gate e).gateCount = e.gateCount + 1 := rfl

@[simp, grind =]
theorem gateCount_add (e₁ e₂ : EMLExpr) :
    (add e₁ e₂).gateCount = e₁.gateCount + e₂.gateCount := rfl

/-- Evaluate a restricted EML expression at input `x`, assigning one `GateParam` to each gate
occurrence in preorder traversal. -/
noncomputable def eval : (e : EMLExpr) → (Fin e.gateCount → GateParam) → ℝ → ℝ
  | .varR, _, x => x
  | .gate e, params, x =>
      (params ⟨0, Nat.succ_pos _⟩).eval (e.eval (fun i ↦ params i.succ) x)
  | .add e₁ e₂, params, x =>
      e₁.eval (fun i ↦ params (Fin.castAdd e₂.gateCount i)) x +
      e₂.eval (fun i ↦ params (Fin.natAdd e₁.gateCount i)) x

@[simp, grind =]
theorem eval_varR (params : Fin 0 → GateParam) (x : ℝ) : varR.eval params x = x := rfl

@[simp, grind =]
theorem eval_gate (e : EMLExpr) (params : Fin (e.gateCount + 1) → GateParam) (x : ℝ) :
    (gate e).eval params x = (params 0).eval (e.eval (fun i ↦ params i.succ) x) := rfl

@[simp, grind =]
theorem eval_add (e₁ e₂ : EMLExpr) (params : Fin (e₁.gateCount + e₂.gateCount) → GateParam)
    (x : ℝ) :
    (add e₁ e₂).eval params x =
      e₁.eval (fun i ↦ params (Fin.castAdd e₂.gateCount i)) x +
      e₂.eval (fun i ↦ params (Fin.natAdd e₁.gateCount i)) x := rfl

/-! ### Commutative Equivalence and Canonical Forms -/

/-- Structural congruence equivalence generated by commutativity of binary sums on `EMLExpr`. -/
inductive CommEq : EMLExpr → EMLExpr → Prop
  | varR : CommEq .varR .varR
  | gate {e₁ e₂ : EMLExpr} : CommEq e₁ e₂ → CommEq (.gate e₁) (.gate e₂)
  | add {e₁ e₂ f₁ f₂ : EMLExpr} :
      CommEq e₁ f₁ → CommEq e₂ f₂ → CommEq (.add e₁ e₂) (.add f₁ f₂)
  | add_comm {e₁ e₂ f₁ f₂ : EMLExpr} :
      CommEq e₁ f₂ → CommEq e₂ f₁ → CommEq (.add e₁ e₂) (.add f₁ f₂)

/-- Reflexivity of `CommEq`. -/
theorem commEq_refl (e : EMLExpr) : CommEq e e := by
  induction e with
  | varR => exact .varR
  | gate e ih => exact .gate ih
  | add e₁ e₂ ih₁ ih₂ => exact .add ih₁ ih₂

/-- Symmetry of `CommEq`. -/
theorem commEq_symm {e₁ e₂ : EMLExpr} (h : CommEq e₁ e₂) : CommEq e₂ e₁ := by
  induction h with
  | varR => exact .varR
  | gate _ ih => exact .gate ih
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | add_comm _ _ ih₁ ih₂ => exact .add_comm ih₂ ih₁

/-- Transitivity of `CommEq`. -/
theorem commEq_trans {e₁ e₂ e₃ : EMLExpr} (h₁ : CommEq e₁ e₂) (h₂ : CommEq e₂ e₃) :
    CommEq e₁ e₃ := by
  induction h₁ generalizing e₃ with
  | varR => exact h₂
  | gate _ ih => cases h₂ with | gate h' => exact .gate (ih h')
  | add _ _ ih₁ ih₂ =>
      cases h₂ with
      | add ha hb => exact .add (ih₁ ha) (ih₂ hb)
      | add_comm ha hb => exact .add_comm (ih₁ ha) (ih₂ hb)
  | add_comm _ _ ih₁ ih₂ =>
      cases h₂ with
      | add ha hb => exact .add_comm (ih₁ hb) (ih₂ ha)
      | add_comm ha hb => exact .add (ih₁ hb) (ih₂ ha)

/-- `CommEq` is an equivalence relation on `EMLExpr`. -/
theorem commEq_equivalence : Equivalence CommEq := ⟨commEq_refl, commEq_symm, commEq_trans⟩

/-- Example congruence identifying `G(R) + R` and `R + G(R)`. -/
theorem commEq_gate_add_varR :
    CommEq (.add (.gate .varR) .varR) (.add .varR (.gate .varR)) :=
  .add_comm (commEq_refl (.gate .varR)) .varR

/-- Congruent EML expressions have equal gate depth. -/
theorem commEq_depth {e₁ e₂ : EMLExpr} (h : CommEq e₁ e₂) : e₁.depth = e₂.depth := by
  induction h <;> simp [*, max_comm]

/-- Congruent EML expressions have equal node count. -/
theorem commEq_nodeCount {e₁ e₂ : EMLExpr} (h : CommEq e₁ e₂) :
    e₁.nodeCount = e₂.nodeCount := by
  induction h <;> simp [*, add_comm]

/-- Congruent EML expressions have equal gate count. -/
theorem commEq_gateCount {e₁ e₂ : EMLExpr} (h : CommEq e₁ e₂) :
    e₁.gateCount = e₂.gateCount := by
  induction h <;> simp [*, add_comm]

/-- Reindexing equivalence between the gate parameters of `add e₂ e₁` and `add e₁ e₂`. -/
def addCommGateEquiv (n₁ n₂ : ℕ) : Fin (n₂ + n₁) ≃ Fin (n₁ + n₂) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n₂) (Fin n₁))).trans finSumFinEquiv

/-- Action of `addCommGateEquiv` on left-block indices. -/
theorem addCommGateEquiv_castAdd (n₁ n₂ : ℕ) (i : Fin n₂) :
    addCommGateEquiv n₁ n₂ (Fin.castAdd n₁ i) = Fin.natAdd n₁ i := by simp [addCommGateEquiv]

/-- Action of `addCommGateEquiv` on right-block indices. -/
theorem addCommGateEquiv_natAdd (n₁ n₂ : ℕ) (i : Fin n₁) :
    addCommGateEquiv n₁ n₂ (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := by simp [addCommGateEquiv]

/-- Swapping summands preserves `EMLExpr.eval` up to the explicit block swap `addCommGateEquiv`. -/
theorem eval_add_comm (e₁ e₂ : EMLExpr) (params : Fin (e₁.gateCount + e₂.gateCount) → GateParam)
    (x : ℝ) :
    (add e₂ e₁).eval (params ∘ addCommGateEquiv e₁.gateCount e₂.gateCount) x =
      (add e₁ e₂).eval params x := by
  simp [addCommGateEquiv_castAdd, addCommGateEquiv_natAdd, add_comm]

/-- Commutatively congruent EML expressions represent the same parameterized function family up to
gate-parameter permutation. -/
theorem exists_param_equiv_of_commEq {e₁ e₂ : EMLExpr} (h : CommEq e₁ e₂) :
    ∃ σ : Fin e₂.gateCount ≃ Fin e₁.gateCount,
      ∀ params x, e₂.eval (params ∘ σ) x = e₁.eval params x := by
  induction h with
  | varR => exact ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
  | @gate e₁ e₂ _ ih =>
      obtain ⟨σ, hσ⟩ := ih
      dsimp only [gateCount]
      let σ' : Fin (e₂.gateCount + 1) ≃ Fin (e₁.gateCount + 1) :=
        { toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
          invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
          left_inv := Fin.cases rfl (fun i ↦ by simp)
          right_inv := Fin.cases rfl (fun j ↦ by simp) }
      refine ⟨σ', fun params x ↦ ?_⟩
      dsimp only [eval]
      exact congrArg₂ GateParam.eval rfl (hσ (fun i ↦ params i.succ) x)
  | @add e₁ e₂ f₁ f₂ _ _ ih₁ ih₂ =>
      obtain ⟨σ₁, hσ₁⟩ := ih₁
      obtain ⟨σ₂, hσ₂⟩ := ih₂
      dsimp only [gateCount]
      let σ : Fin (f₁.gateCount + f₂.gateCount) ≃ Fin (e₁.gateCount + e₂.gateCount) :=
        (finSumFinEquiv.symm.trans (Equiv.sumCongr σ₁ σ₂)).trans finSumFinEquiv
      have hcast : ∀ i : Fin f₁.gateCount,
          σ (Fin.castAdd f₂.gateCount i) = Fin.castAdd e₂.gateCount (σ₁ i) := fun i ↦ by simp [σ]
      have hnat : ∀ i : Fin f₂.gateCount,
          σ (Fin.natAdd f₁.gateCount i) = Fin.natAdd e₁.gateCount (σ₂ i) := fun i ↦ by simp [σ]
      refine ⟨σ, fun params x ↦ ?_⟩
      dsimp only [eval]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine (congrArg (fun f ↦ f₁.eval f x) ?_).trans (hσ₁ _ x)
        funext i; exact congrArg params (hcast i)
      · refine (congrArg (fun f ↦ f₂.eval f x) ?_).trans (hσ₂ _ x)
        funext i; exact congrArg params (hnat i)
  | @add_comm e₁ e₂ f₁ f₂ _ _ ih₁ ih₂ =>
      obtain ⟨σ₁, hσ₁⟩ := ih₁
      obtain ⟨σ₂, hσ₂⟩ := ih₂
      dsimp only [gateCount]
      let σ : Fin (f₁.gateCount + f₂.gateCount) ≃ Fin (e₁.gateCount + e₂.gateCount) :=
        (finSumFinEquiv.symm.trans
          ((Equiv.sumCongr σ₂ σ₁).trans
            (Equiv.sumComm (Fin e₂.gateCount) (Fin e₁.gateCount)))).trans finSumFinEquiv
      have hcast : ∀ i : Fin f₁.gateCount,
          σ (Fin.castAdd f₂.gateCount i) = Fin.natAdd e₁.gateCount (σ₂ i) := fun i ↦ by simp [σ]
      have hnat : ∀ i : Fin f₂.gateCount,
          σ (Fin.natAdd f₁.gateCount i) = Fin.castAdd e₂.gateCount (σ₁ i) := fun i ↦ by simp [σ]
      refine ⟨σ, fun params x ↦ ?_⟩
      dsimp only [eval]
      rw [add_comm (e₁.eval _ x)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine (congrArg (fun f ↦ f₁.eval f x) ?_).trans (hσ₂ _ x)
        funext i; exact congrArg params (hcast i)
      · refine (congrArg (fun f ↦ f₂.eval f x) ?_).trans (hσ₁ _ x)
        funext i; exact congrArg params (hnat i)

/-- Structural total comparison on `EMLExpr` used to orient binary sums canonically. -/
def cmp : EMLExpr → EMLExpr → Ordering
  | .varR, .varR => .eq
  | .varR, _ => .lt
  | .gate _, .varR => .gt
  | .gate e₁, .gate e₂ => cmp e₁ e₂
  | .gate _, .add _ _ => .lt
  | .add _ _, .varR => .gt
  | .add _ _, .gate _ => .gt
  | .add a₁ b₁, .add a₂ b₂ =>
      match cmp a₁ a₂ with
      | .eq => cmp b₁ b₂
      | o => o

/-- `cmp e₁ e₂` equals `.eq` if and only if `e₁ = e₂`. -/
theorem cmp_eq_iff {e₁ e₂ : EMLExpr} : cmp e₁ e₂ = .eq ↔ e₁ = e₂ := by
  induction e₁ generalizing e₂ with
  | varR => cases e₂ <;> simp [cmp]
  | gate e₁ ih => cases e₂ <;> simp [cmp, ih]
  | add a₁ b₁ iha ihb =>
      cases e₂ with
      | varR => simp [cmp]
      | gate _ => simp [cmp]
      | add a₂ b₂ =>
          simp only [cmp, add.injEq]
          cases h : cmp a₁ a₂ with
          | lt =>
              exact ⟨(fun hlt ↦ nomatch hlt), fun ⟨ha, _⟩ ↦ by rw [iha.mpr ha] at h; cases h⟩
          | eq => simpa [iha.mp h] using ihb
          | gt =>
              exact ⟨(fun hgt ↦ nomatch hgt), fun ⟨ha, _⟩ ↦ by rw [iha.mpr ha] at h; cases h⟩

/-- Antisymmetry of `cmp` under `Ordering.swap`. -/
theorem cmp_swap (e₁ e₂ : EMLExpr) : cmp e₁ e₂ = (cmp e₂ e₁).swap := by
  induction e₁ generalizing e₂ with
  | varR => cases e₂ <;> rfl
  | gate e₁ ih => cases e₂ <;> simp [cmp, ih]
  | add a₁ b₁ iha ihb =>
      cases e₂ with
      | varR => rfl
      | gate _ => rfl
      | add a₂ b₂ =>
          simp only [cmp]
          rw [iha a₂, ihb b₂]
          cases cmp a₂ a₁ <;> simp [Ordering.swap]

/-- Canonical representative of an `EMLExpr` modulo sum commutativity. -/
def canon : EMLExpr → EMLExpr
  | .varR => .varR
  | .gate e => .gate e.canon
  | .add e₁ e₂ =>
      let c₁ := e₁.canon
      let c₂ := e₂.canon
      match cmp c₁ c₂ with
      | .gt => .add c₂ c₁
      | _ => .add c₁ c₂

/-- Every expression is commutatively congruent to its canonical form `e.canon`. -/
theorem commEq_canon (e : EMLExpr) : CommEq e e.canon := by
  induction e with
  | varR => exact .varR
  | gate e ih => exact .gate ih
  | add e₁ e₂ ih₁ ih₂ =>
      dsimp only [canon]
      cases cmp e₁.canon e₂.canon <;>
        [exact .add ih₁ ih₂; exact .add ih₁ ih₂; exact .add_comm ih₁ ih₂]

/-- Congruent expressions share identical canonical representatives. -/
theorem canon_eq_of_commEq {e₁ e₂ : EMLExpr} (h : CommEq e₁ e₂) : e₁.canon = e₂.canon := by
  induction h with
  | varR => rfl
  | gate _ ih => simp [canon, ih]
  | add _ _ ih₁ ih₂ => simp [canon, ih₁, ih₂]
  | @add_comm e₁ e₂ f₁ f₂ _ _ ih₁ ih₂ =>
      dsimp only [canon]
      rw [← ih₁, ← ih₂, cmp_swap e₁.canon e₂.canon]
      cases hcmp : cmp e₂.canon e₁.canon with
      | lt => simp [Ordering.swap]
      | eq => have heq : e₂.canon = e₁.canon := cmp_eq_iff.mp hcmp; simp [Ordering.swap, heq]
      | gt => simp [Ordering.swap]

/-- `CommEq e₁ e₂` holds if and only if `e₁.canon = e₂.canon`. -/
theorem commEq_iff_canon_eq {e₁ e₂ : EMLExpr} : CommEq e₁ e₂ ↔ e₁.canon = e₂.canon :=
  ⟨canon_eq_of_commEq, fun h ↦
    commEq_trans (commEq_canon e₁) (h ▸ commEq_symm (commEq_canon e₂))⟩

@[simp, grind =]
theorem canon_idem (e : EMLExpr) : e.canon.canon = e.canon :=
  commEq_iff_canon_eq.mp (commEq_symm (commEq_canon e))

/-- Canonicalization preserves gate depth. -/
theorem canon_depth (e : EMLExpr) : e.canon.depth = e.depth :=
  (commEq_depth (commEq_canon e)).symm

/-- Canonicalization preserves expression node count. -/
theorem canon_nodeCount (e : EMLExpr) : e.canon.nodeCount = e.nodeCount :=
  (commEq_nodeCount (commEq_canon e)).symm

/-- Canonicalization preserves EML gate count. -/
theorem canon_gateCount (e : EMLExpr) : e.canon.gateCount = e.gateCount :=
  (commEq_gateCount (commEq_canon e)).symm

instance : DecidableRel CommEq :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.canon = e₂.canon) commEq_iff_canon_eq.symm

/-! ### Exact Bounded Enumeration (`11` at Depth `≤ 2`, `12` at Depth `≤ 3`) -/

/-- Insert `x` into `xs` only when absent. -/
def insertUnique (x : EMLExpr) (xs : List EMLExpr) : List EMLExpr :=
  if x ∈ xs then xs else x :: xs

/-- Membership characterization for `insertUnique`. -/
theorem mem_insertUnique {x y : EMLExpr} {xs : List EMLExpr} :
    x ∈ insertUnique y xs ↔ x = y ∨ x ∈ xs := by
  dsimp [insertUnique]
  split_ifs with hy
  · constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact hy
      · exact hx
  · simp

/-- Computable deduplication of `List EMLExpr`. -/
def dedupEML : List EMLExpr → List EMLExpr
  | [] => []
  | x :: xs => insertUnique x (dedupEML xs)

@[simp]
theorem mem_dedupEML {x : EMLExpr} {xs : List EMLExpr} :
    x ∈ dedupEML xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupEML]
  | cons y ys ih => simp [dedupEML, mem_insertUnique, ih]

/-- One breadth-first structural closure step retaining canonical representatives with
`depth ≤ maxD` and `nodeCount ≤ maxN`. -/
def boundedStep (maxD maxN : ℕ) (prev : List EMLExpr) : List EMLExpr :=
  dedupEML
    (((prev ++ [EMLExpr.varR] ++ (prev.map EMLExpr.gate) ++
      (prev.flatMap fun e₁ ↦ prev.map fun e₂ ↦ EMLExpr.add e₁ e₂)).filter
        (fun e ↦ decide (e.depth ≤ maxD ∧ e.nodeCount ≤ maxN))).map canon)

/-- `k`-step structurally recursive generator of canonical `EMLExpr`s bounded by `maxD` and
`maxN`. -/
def canonicalIter (maxD maxN : ℕ) : ℕ → List EMLExpr
  | 0 => []
  | k + 1 => boundedStep maxD maxN (canonicalIter maxD maxN k)

/-- Every generated element of `canonicalIter` is canonical and respects both size bounds. -/
theorem canonicalIter_sound {maxD maxN k : ℕ} :
    ∀ e ∈ canonicalIter maxD maxN k, e.canon = e ∧ e.depth ≤ maxD ∧ e.nodeCount ≤ maxN := by
  induction k with
  | zero =>
      intro e he
      simp [canonicalIter] at he
  | succ k _ =>
      intro e he
      simp only [canonicalIter, boundedStep, mem_dedupEML, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at he
      rcases he with ⟨x, ⟨_, hxd, hxn⟩, rfl⟩
      exact ⟨canon_idem x, by simpa [canon_depth] using hxd, by simpa [canon_nodeCount] using hxn⟩

/-- One step of `canonicalIter` preserves all previously generated expressions. -/
theorem canonicalIter_mono_succ (maxD maxN k : ℕ) :
    ∀ e ∈ canonicalIter maxD maxN k, e ∈ canonicalIter maxD maxN (k + 1) := by
  intro e he
  obtain ⟨hc, hd, hn⟩ := canonicalIter_sound e he
  simp only [canonicalIter, boundedStep, mem_dedupEML, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  refine ⟨e, ⟨?_, hd, hn⟩, hc⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))

/-- `canonicalIter maxD maxN` is monotone in the iteration count. -/
theorem canonicalIter_mono {maxD maxN k m : ℕ} (hkm : k ≤ m) :
    ∀ e ∈ canonicalIter maxD maxN k, e ∈ canonicalIter maxD maxN m := by
  induction hkm with
  | refl => intro e he; exact he
  | @step m _ ih => intro e he; exact canonicalIter_mono_succ maxD maxN m e (ih e he)

/-- Canonical representatives of bounded expressions appear within `e.nodeCount` iterations. -/
theorem canon_mem_canonicalIter {maxD maxN : ℕ} (e : EMLExpr)
    (hd : e.depth ≤ maxD) (hn : e.nodeCount ≤ maxN) :
    e.canon ∈ canonicalIter maxD maxN e.nodeCount := by
  induction e with
  | varR =>
      simp only [nodeCount_varR, canonicalIter, boundedStep, mem_dedupEML,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨.varR, ⟨?_, hd, hn⟩, rfl⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
  | gate e ih =>
      have hd' : e.depth ≤ maxD := by simp only [depth_gate] at hd; omega
      have hn' : e.nodeCount ≤ maxN := by simp only [nodeCount_gate] at hn; omega
      have hmem := ih hd' hn'
      simp only [nodeCount_gate, canonicalIter, boundedStep, mem_dedupEML,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨.gate e.canon, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨e.canon, hmem, rfl⟩))
      · simpa [canon_depth] using hd
      · simpa [canon_nodeCount] using hn
      · exact canon_eq_of_commEq (.gate (commEq_symm (commEq_canon e)))
  | add e₁ e₂ ih₁ ih₂ =>
      have hd₁ : e₁.depth ≤ maxD := by
        simp only [depth_add] at hd
        exact le_trans (le_max_left _ _) hd
      have hd₂ : e₂.depth ≤ maxD := by
        simp only [depth_add] at hd
        exact le_trans (le_max_right _ _) hd
      have hn₁ : e₁.nodeCount ≤ maxN := by simp only [nodeCount_add] at hn; omega
      have hn₂ : e₂.nodeCount ≤ maxN := by simp only [nodeCount_add] at hn; omega
      have hm₁ : e₁.canon ∈ canonicalIter maxD maxN (e₁.nodeCount + e₂.nodeCount) :=
        canonicalIter_mono (by omega) _ (ih₁ hd₁ hn₁)
      have hm₂ : e₂.canon ∈ canonicalIter maxD maxN (e₁.nodeCount + e₂.nodeCount) :=
        canonicalIter_mono (by omega) _ (ih₂ hd₂ hn₂)
      simp only [nodeCount_add, canonicalIter, boundedStep, mem_dedupEML,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨.add e₁.canon e₂.canon, ⟨?_, ?_, ?_⟩, ?_⟩
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ?_)
        exact ⟨e₁.canon, hm₁, List.mem_map.mpr ⟨e₂.canon, hm₂, rfl⟩⟩
      · simpa [canon_depth] using hd
      · simpa [canon_nodeCount] using hn
      · exact canon_eq_of_commEq
          (.add (commEq_symm (commEq_canon e₁)) (commEq_symm (commEq_canon e₂)))

/-- Canonical representatives of bounded expressions belong to `canonicalIter maxD maxN maxN`. -/
theorem canon_mem_canonicalIter_top {maxD maxN : ℕ} (e : EMLExpr)
    (hd : e.depth ≤ maxD) (hn : e.nodeCount ≤ maxN) :
    e.canon ∈ canonicalIter maxD maxN maxN :=
  canonicalIter_mono hn _ (canon_mem_canonicalIter e hd hn)

/-- The 11 canonical EML expressions with depth at most 2 and node count at most 5. -/
def emlBounded25 : List EMLExpr :=
  [ .varR
  , .gate .varR
  , .gate (.gate .varR)
  , .add .varR .varR
  , .gate (.add .varR .varR)
  , .add .varR (.gate .varR)
  , .gate (.gate (.add .varR .varR))
  , .gate (.add .varR (.gate .varR))
  , .add .varR (.gate (.gate .varR))
  , .add .varR (.add .varR .varR)
  , .add (.gate .varR) (.gate .varR)
  ]

/-- The 12 canonical EML expressions with depth at most 3 and node count at most 5. -/
def emlBounded35 : List EMLExpr :=
  emlBounded25 ++ [.gate (.gate (.gate .varR))]

/-- `emlBounded25` has length `11`. -/
theorem emlBounded25_length : emlBounded25.length = 11 := rfl

/-- `emlBounded35` has length `12`. -/
theorem emlBounded35_length : emlBounded35.length = 12 := rfl

/-- `canonicalIter 2 5 5` has length `11`. -/
theorem canonicalIter25_length : (canonicalIter 2 5 5).length = 11 := by decide

/-- `canonicalIter 3 5 5` has length `12`. -/
theorem canonicalIter35_length : (canonicalIter 3 5 5).length = 12 := by decide

/-- `emlBounded25` contains no duplicate elements. -/
theorem emlBounded25_nodup : emlBounded25.Nodup := by decide

/-- `emlBounded35` contains no duplicate elements. -/
theorem emlBounded35_nodup : emlBounded35.Nodup := by decide

/-- Distinct entries of `emlBounded25` are pairwise non-congruent under `CommEq`. -/
theorem emlBounded25_pairwise_not_commEq :
    emlBounded25.Pairwise (fun e₁ e₂ ↦ ¬ CommEq e₁ e₂) := by decide

/-- Distinct entries of `emlBounded35` are pairwise non-congruent under `CommEq`. -/
theorem emlBounded35_pairwise_not_commEq :
    emlBounded35.Pairwise (fun e₁ e₂ ↦ ¬ CommEq e₁ e₂) := by decide

/-- Soundness of `emlBounded25`: every entry has depth `≤ 2`, nodes `≤ 5`, and is canonical. -/
theorem emlBounded25_sound :
    ∀ e ∈ emlBounded25, e.depth ≤ 2 ∧ e.nodeCount ≤ 5 ∧ e.canon = e := by decide

/-- Soundness of `emlBounded35`: every entry has depth `≤ 3`, nodes `≤ 5`, and is canonical. -/
theorem emlBounded35_sound :
    ∀ e ∈ emlBounded35, e.depth ≤ 3 ∧ e.nodeCount ≤ 5 ∧ e.canon = e := by decide

/-- Completeness of `emlBounded25`: every expression of depth `≤ 2` and `≤ 5` nodes is `CommEq`
to an entry of `emlBounded25`. -/
theorem emlBounded25_complete (e : EMLExpr) (hd : e.depth ≤ 2) (hn : e.nodeCount ≤ 5) :
    ∃ c ∈ emlBounded25, CommEq e c :=
  ⟨e.canon, (by decide : ∀ x ∈ canonicalIter 2 5 5, x ∈ emlBounded25) _
    (canon_mem_canonicalIter_top e hd hn), commEq_canon e⟩

/-- Completeness of `emlBounded35`: every expression of depth `≤ 3` and `≤ 5` nodes is `CommEq`
to an entry of `emlBounded35`. -/
theorem emlBounded35_complete (e : EMLExpr) (hd : e.depth ≤ 3) (hn : e.nodeCount ≤ 5) :
    ∃ c ∈ emlBounded35, CommEq e c :=
  ⟨e.canon, (by decide : ∀ x ∈ canonicalIter 3 5 5, x ∈ emlBounded35) _
    (canon_mem_canonicalIter_top e hd hn), commEq_canon e⟩

/-- Uniqueness of the `CommEq` representative in `emlBounded25`. -/
theorem emlBounded25_unique {e c₁ c₂ : EMLExpr} (hc₁ : c₁ ∈ emlBounded25)
    (hc₂ : c₂ ∈ emlBounded25) (h₁ : CommEq e c₁) (h₂ : CommEq e c₂) : c₁ = c₂ := by
  rw [← (emlBounded25_sound c₁ hc₁).2.2, ← (emlBounded25_sound c₂ hc₂).2.2]
  exact commEq_iff_canon_eq.mp (commEq_trans (commEq_symm h₁) h₂)

/-- Uniqueness of the `CommEq` representative in `emlBounded35`. -/
theorem emlBounded35_unique {e c₁ c₂ : EMLExpr} (hc₁ : c₁ ∈ emlBounded35)
    (hc₂ : c₂ ∈ emlBounded35) (h₁ : CommEq e c₁) (h₂ : CommEq e c₂) : c₁ = c₂ := by
  rw [← (emlBounded35_sound c₁ hc₁).2.2, ← (emlBounded35_sound c₂ hc₂).2.2]
  exact commEq_iff_canon_eq.mp (commEq_trans (commEq_symm h₁) h₂)

end EMLExpr

/-! ### Benchmark EML Expressions and Parameter Counts -/

/-- Total free continuous parameters `(y₀, B, k)` plus `3` per gate in a static EML model. -/
def emlStaticParamCount (e : EMLExpr) : ℕ := 3 + 3 * e.gateCount

/-- Total free continuous parameters `(τ, B, k)` plus `3` per gate in a normalized first-order
relaxation EML-ODE model. -/
def emlRelaxParamCount (e : EMLExpr) : ℕ := 3 + 3 * e.gateCount

/-- Single centered EML gate `G(R)` (depth `1`, `2` nodes, `1` gate, `6` static parameters). -/
def emlOneGate : EMLExpr := .gate .varR

/-- Sum of two centered EML gates `G₁(R) + G₂(R)` (depth `1`, `5` nodes, `2` gates, `9` ODE
parameters). -/
def emlTwoGateSum : EMLExpr := .add (.gate .varR) (.gate .varR)

/-- Nested branching EML expression `G(G(R) + R)` (depth `2`, `5` nodes, `2` gates, `9` static
parameters). -/
def emlNestedSum : EMLExpr := .gate (.add (.gate .varR) .varR)

@[simp]
theorem emlOneGate_metrics :
    emlOneGate.depth = 1 ∧ emlOneGate.nodeCount = 2 ∧ emlOneGate.gateCount = 1 ∧
      emlStaticParamCount emlOneGate = 6 := by decide

@[simp]
theorem emlTwoGateSum_metrics :
    emlTwoGateSum.depth = 1 ∧ emlTwoGateSum.nodeCount = 5 ∧ emlTwoGateSum.gateCount = 2 ∧
      emlRelaxParamCount emlTwoGateSum = 9 := by decide

@[simp]
theorem emlNestedSum_metrics :
    emlNestedSum.depth = 2 ∧ emlNestedSum.nodeCount = 5 ∧ emlNestedSum.gateCount = 2 ∧
      emlStaticParamCount emlNestedSum = 9 := by decide

@[simp, grind =]
theorem emlOneGate_eval (params : Fin 1 → GateParam) (x : ℝ) :
    emlOneGate.eval params x = (params 0).eval x := rfl

@[simp, grind =]
theorem emlTwoGateSum_eval (params : Fin 2 → GateParam) (x : ℝ) :
    emlTwoGateSum.eval params x = (params 0).eval x + (params 1).eval x := rfl

@[simp, grind =]
theorem emlNestedSum_eval (params : Fin 2 → GateParam) (x : ℝ) :
    emlNestedSum.eval params x = (params 0).eval ((params 1).eval x + x) := rfl

/-! ### Parallel Hill Grammar and Monotonicity -/

/-- Continuous parameters `(A, K_d, h)` of a Hill saturating block
`x ↦ A * x ^ h / (K_d ^ h + x ^ h)`. -/
@[ext]
structure HillParam where
  /-- Amplitude `A`. -/
  A : ℝ
  /-- Half-saturation constant `K_d`. -/
  Kd : ℝ
  /-- Hill exponent `h`. -/
  h : ℝ

/-- Evaluate a Hill block with parameters `p` at scalar input `x`. -/
noncomputable def HillParam.eval (p : HillParam) (x : ℝ) : ℝ :=
  hillStatic p.A p.Kd p.h x

theorem HillParam.eval_def (p : HillParam) (x : ℝ) :
    p.eval x = p.A * x ^ p.h / (p.Kd ^ p.h + x ^ p.h) := rfl

/-- Equivalence between `HillParam.eval p` and `hillStatic p.A p.Kd p.h`. -/
@[grind =]
theorem HillParam.eval_eq_hillStatic (p : HillParam) (x : ℝ) :
    p.eval x = hillStatic p.A p.Kd p.h x := rfl

@[simp, grind =]
theorem HillParam.eval_zero (p : HillParam) (hh : p.h ≠ 0) : p.eval 0 = 0 := by
  rw [HillParam.eval_def, Real.zero_rpow hh, mul_zero, zero_div]

/-- Positivity of the Hill denominator `K_d ^ h + x ^ h` for `x ≥ 0` and `K_d > 0`. -/
theorem HillParam.eval_denom_pos {p : HillParam} (hKd : 0 < p.Kd) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.Kd ^ p.h + x ^ p.h := hillStatic_denom_pos hKd p.h hx

/-- Nonnegativity of `p.eval x` when `A ≥ 0`, `K_d > 0`, and `x ≥ 0`. -/
theorem HillParam.eval_nonneg {p : HillParam} (hA : 0 ≤ p.A) (hKd : 0 < p.Kd)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.eval x := hillStatic_nonneg_of_nonneg hA hKd p.h hx

/-- Strict monotonicity of `p.eval` on `[0, ∞)` when `A > 0`, `K_d > 0`, and `h > 0`. -/
theorem HillParam.eval_strictMonoOn {p : HillParam} (hA : 0 < p.A) (hKd : 0 < p.Kd)
    (hh : 0 < p.h) : StrictMonoOn p.eval (Ici 0) := strictMonoOn_hillStatic hA hKd hh

/-- Monotonicity of `p.eval` on `[0, ∞)` when `A ≥ 0`, `K_d > 0`, and `h > 0`. -/
theorem HillParam.eval_monotoneOn {p : HillParam} (hA : 0 ≤ p.A) (hKd : 0 < p.Kd)
    (hh : 0 < p.h) : MonotoneOn p.eval (Ici 0) := monotoneOn_hillStatic hA hKd hh

/-- Strict antitonicity of `p.eval` on `[0, ∞)` when `A < 0`, `K_d > 0`, and `h > 0`. -/
theorem HillParam.eval_strictAntiOn {p : HillParam} (hA : p.A < 0) (hKd : 0 < p.Kd)
    (hh : 0 < p.h) : StrictAntiOn p.eval (Ici 0) := strictAntiOn_hillStatic hA hKd hh

/-- Antitonicity of `p.eval` on `[0, ∞)` when `A ≤ 0`, `K_d > 0`, and `h > 0`. -/
theorem HillParam.eval_antitoneOn {p : HillParam} (hA : p.A ≤ 0) (hKd : 0 < p.Kd)
    (hh : 0 < p.h) : AntitoneOn p.eval (Ici 0) := antitoneOn_hillStatic hA hKd hh

/-- Parallel Hill symbolic-regression grammar `E ::= R | H(E) | E + E`. -/
inductive HillExpr : Type
  | varR : HillExpr
  | hill : HillExpr → HillExpr
  | add : HillExpr → HillExpr → HillExpr
  deriving DecidableEq, Repr

namespace HillExpr

/-- Structural isomorphism sending a Hill expression tree to the corresponding EML tree. -/
def toEML : HillExpr → EMLExpr
  | .varR => .varR
  | .hill e => .gate e.toEML
  | .add e₁ e₂ => .add e₁.toEML e₂.toEML

/-- Structural inverse sending an EML expression tree to the corresponding Hill tree. -/
def ofEML : EMLExpr → HillExpr
  | .varR => .varR
  | .gate e => .hill (ofEML e)
  | .add e₁ e₂ => .add (ofEML e₁) (ofEML e₂)

@[simp, grind =]
theorem ofEML_toEML (e : HillExpr) : ofEML e.toEML = e := by induction e <;> simp [toEML, ofEML, *]

@[simp, grind =]
theorem toEML_ofEML (e : EMLExpr) : (ofEML e).toEML = e := by induction e <;> simp [toEML, ofEML, *]

/-- Nested Hill-block depth of a Hill expression. -/
def depth : HillExpr → ℕ
  | .varR => 0
  | .hill e => e.depth + 1
  | .add e₁ e₂ => max e₁.depth e₂.depth

/-- Total number of AST nodes in a Hill expression. -/
def nodeCount : HillExpr → ℕ
  | .varR => 1
  | .hill e => e.nodeCount + 1
  | .add e₁ e₂ => e₁.nodeCount + e₂.nodeCount + 1

/-- Number of Hill blocks in a Hill expression. -/
def hillCount : HillExpr → ℕ
  | .varR => 0
  | .hill e => e.hillCount + 1
  | .add e₁ e₂ => e₁.hillCount + e₂.hillCount

@[simp, grind =]
theorem hillCount_varR : varR.hillCount = 0 := rfl

@[simp, grind =]
theorem hillCount_hill (e : HillExpr) : (hill e).hillCount = e.hillCount + 1 := rfl

@[simp, grind =]
theorem hillCount_add (e₁ e₂ : HillExpr) :
    (add e₁ e₂).hillCount = e₁.hillCount + e₂.hillCount := rfl

/-- `toEML` preserves expression depth. -/
theorem toEML_depth (e : HillExpr) : e.toEML.depth = e.depth := by
  induction e <;> simp [toEML, depth, *]

/-- `toEML` preserves AST node count. -/
theorem toEML_nodeCount (e : HillExpr) : e.toEML.nodeCount = e.nodeCount := by
  induction e <;> simp [toEML, nodeCount, *]

/-- `toEML` maps Hill block count to EML gate count. -/
theorem toEML_gateCount (e : HillExpr) : e.toEML.gateCount = e.hillCount := by
  induction e <;> simp [toEML, hillCount, *]

/-- Evaluate a Hill expression at input `x` with one `HillParam` per Hill block in preorder. -/
noncomputable def eval : (e : HillExpr) → (Fin e.hillCount → HillParam) → ℝ → ℝ
  | .varR, _, x => x
  | .hill e, params, x =>
      (params ⟨0, Nat.succ_pos _⟩).eval (e.eval (fun i ↦ params i.succ) x)
  | .add e₁ e₂, params, x =>
      e₁.eval (fun i ↦ params (Fin.castAdd e₂.hillCount i)) x +
      e₂.eval (fun i ↦ params (Fin.natAdd e₁.hillCount i)) x

@[simp, grind =]
theorem eval_varR (params : Fin 0 → HillParam) (x : ℝ) : varR.eval params x = x := rfl

@[simp, grind =]
theorem eval_hill (e : HillExpr) (params : Fin (e.hillCount + 1) → HillParam) (x : ℝ) :
    (hill e).eval params x = (params 0).eval (e.eval (fun i ↦ params i.succ) x) := rfl

@[simp, grind =]
theorem eval_add (e₁ e₂ : HillExpr) (params : Fin (e₁.hillCount + e₂.hillCount) → HillParam)
    (x : ℝ) :
    (add e₁ e₂).eval params x =
      e₁.eval (fun i ↦ params (Fin.castAdd e₂.hillCount i)) x +
      e₂.eval (fun i ↦ params (Fin.natAdd e₁.hillCount i)) x := rfl

/-- Commutative-sum equivalence on `HillExpr`, transported along `toEML`. -/
def CommEq (e₁ e₂ : HillExpr) : Prop := EMLExpr.CommEq e₁.toEML e₂.toEML

/-- The 12 canonical Hill expressions with depth at most 3 and node count at most 5. -/
def hillBounded35 : List HillExpr :=
  EMLExpr.emlBounded35.map ofEML

/-- `hillBounded35` has length `12`. -/
theorem hillBounded35_length : hillBounded35.length = 12 := rfl

/-- Completeness of `hillBounded35` for Hill expressions of depth `≤ 3` and `≤ 5` nodes. -/
theorem hillBounded35_complete (e : HillExpr) (hd : e.depth ≤ 3) (hn : e.nodeCount ≤ 5) :
    ∃ c ∈ hillBounded35, CommEq e c := by
  have hd' : e.toEML.depth ≤ 3 := by simpa [toEML_depth] using hd
  have hn' : e.toEML.nodeCount ≤ 5 := by simpa [toEML_nodeCount] using hn
  obtain ⟨c, hc, hce⟩ := EMLExpr.emlBounded35_complete e.toEML hd' hn'
  refine ⟨ofEML c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  simpa [CommEq] using hce

/-- Nonnegativity admissibility for Hill expression parameters: `0 ≤ A`, `0 < K_d`, `0 < h`. -/
def IsNonnegParams (e : HillExpr) (params : Fin e.hillCount → HillParam) : Prop :=
  ∀ i, 0 ≤ (params i).A ∧ 0 < (params i).Kd ∧ 0 < (params i).h

/-- Positivity admissibility for Hill expression parameters: `0 < A`, `0 < K_d`, `0 < h`. -/
def IsPositiveParams (e : HillExpr) (params : Fin e.hillCount → HillParam) : Prop :=
  ∀ i, 0 < (params i).A ∧ 0 < (params i).Kd ∧ 0 < (params i).h

/-- Nonnegative-amplitude Hill expressions preserve `x ≥ 0`. -/
theorem eval_nonneg {e : HillExpr} {params : Fin e.hillCount → HillParam}
    (hp : IsNonnegParams e params) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ e.eval params x := by
  induction e with
  | varR => exact hx
  | hill e ih =>
      have h0 := hp ⟨0, Nat.succ_pos _⟩
      have hs : IsNonnegParams e (fun i ↦ params i.succ) := fun i ↦ hp i.succ
      exact HillParam.eval_nonneg h0.1 h0.2.1 (ih hs)
  | add e₁ e₂ ih₁ ih₂ =>
      have h1 : IsNonnegParams e₁ (fun i ↦ params (Fin.castAdd e₂.hillCount i)) :=
        fun i ↦ hp (Fin.castAdd e₂.hillCount i)
      have h2 : IsNonnegParams e₂ (fun i ↦ params (Fin.natAdd e₁.hillCount i)) :=
        fun i ↦ hp (Fin.natAdd e₁.hillCount i)
      exact add_nonneg (ih₁ h1) (ih₂ h2)

/-- Same-sign nonnegative Hill expressions are monotone on `[0, ∞)`. -/
theorem eval_monotoneOn {e : HillExpr} {params : Fin e.hillCount → HillParam}
    (hp : IsNonnegParams e params) :
    MonotoneOn (e.eval params) (Ici 0) := by
  induction e with
  | varR => exact monotoneOn_id
  | hill e ih =>
      have h0 := hp ⟨0, Nat.succ_pos _⟩
      have hs : IsNonnegParams e (fun i ↦ params i.succ) := fun i ↦ hp i.succ
      have hmono : MonotoneOn (e.eval (fun i ↦ params i.succ)) (Ici 0) := ih hs
      have hmaps : MapsTo (e.eval (fun i ↦ params i.succ)) (Ici 0) (Ici 0) :=
        fun x hx ↦ eval_nonneg hs hx
      exact (HillParam.eval_monotoneOn h0.1 h0.2.1 h0.2.2).comp hmono hmaps
  | add e₁ e₂ ih₁ ih₂ =>
      have h1 : IsNonnegParams e₁ (fun i ↦ params (Fin.castAdd e₂.hillCount i)) :=
        fun i ↦ hp (Fin.castAdd e₂.hillCount i)
      have h2 : IsNonnegParams e₂ (fun i ↦ params (Fin.natAdd e₁.hillCount i)) :=
        fun i ↦ hp (Fin.natAdd e₁.hillCount i)
      exact (ih₁ h1).add (ih₂ h2)

/-- Strictly positive Hill expressions are strictly monotone on `[0, ∞)`. -/
theorem eval_strictMonoOn {e : HillExpr} {params : Fin e.hillCount → HillParam}
    (hp : IsPositiveParams e params) :
    StrictMonoOn (e.eval params) (Ici 0) := by
  induction e with
  | varR => exact strictMonoOn_id
  | hill e ih =>
      have h0 := hp ⟨0, Nat.succ_pos _⟩
      have hs : IsPositiveParams e (fun i ↦ params i.succ) := fun i ↦ hp i.succ
      have hsNonneg : IsNonnegParams e (fun i ↦ params i.succ) :=
        fun i ↦ ⟨(hs i).1.le, (hs i).2.1, (hs i).2.2⟩
      have hmono : StrictMonoOn (e.eval (fun i ↦ params i.succ)) (Ici 0) := ih hs
      have hmaps : MapsTo (e.eval (fun i ↦ params i.succ)) (Ici 0) (Ici 0) :=
        fun x hx ↦ eval_nonneg hsNonneg hx
      exact (HillParam.eval_strictMonoOn h0.1 h0.2.1 h0.2.2).comp hmono hmaps
  | add e₁ e₂ ih₁ ih₂ =>
      have h1 : IsPositiveParams e₁ (fun i ↦ params (Fin.castAdd e₂.hillCount i)) :=
        fun i ↦ hp (Fin.castAdd e₂.hillCount i)
      have h2 : IsPositiveParams e₂ (fun i ↦ params (Fin.natAdd e₁.hillCount i)) :=
        fun i ↦ hp (Fin.natAdd e₁.hillCount i)
      exact (ih₁ h1).add (ih₂ h2)

/-- Composing a nonnegative-amplitude Hill expression with a monotone nonnegative input remains
monotone. -/
theorem eval_comp_monotoneOn {e : HillExpr} {params : Fin e.hillCount → HillParam}
    (hp : IsNonnegParams e params) {R : ℝ → ℝ} {s : Set ℝ}
    (hRmono : MonotoneOn R s) (hRnonneg : ∀ t ∈ s, 0 ≤ R t) :
    MonotoneOn (fun t ↦ e.eval params (R t)) s :=
  (eval_monotoneOn hp).comp hRmono fun t ht ↦ hRnonneg t ht

end HillExpr

/-- Total free continuous parameters `(y₀, k)` plus `3` parameters `(A, K_d, h)` per Hill block
in the shared-rate static Hill grammar comparator. -/
def hillStaticParamCount (e : HillExpr) : ℕ := 2 + 3 * e.hillCount

/-- Single depth-1 Hill block `H(R)` (depth `1`, `2` nodes, `1` Hill block, `5` static params). -/
def hillOneBlock : HillExpr := .hill .varR

/-- Sum of two Hill blocks `H₁(R) + H₂(R)` (depth `1`, `5` nodes, `2` blocks, `8` static params). -/
def hillTwoSum : HillExpr := .add (.hill .varR) (.hill .varR)

@[simp]
theorem hillOneBlock_metrics :
    hillOneBlock.depth = 1 ∧ hillOneBlock.nodeCount = 2 ∧ hillOneBlock.hillCount = 1 ∧
      hillStaticParamCount hillOneBlock = 5 := by decide

@[simp]
theorem hillTwoSum_metrics :
    hillTwoSum.depth = 1 ∧ hillTwoSum.nodeCount = 5 ∧ hillTwoSum.hillCount = 2 ∧
      hillStaticParamCount hillTwoSum = 8 := by decide

@[simp, grind =]
theorem hillOneBlock_eval (params : Fin 1 → HillParam) (x : ℝ) :
    hillOneBlock.eval params x = (params 0).eval x := rfl

@[simp, grind =]
theorem hillTwoSum_eval (params : Fin 2 → HillParam) (x : ℝ) :
    hillTwoSum.eval params x = (params 0).eval x + (params 1).eval x := rfl

/-! ### Static Recruitment Response and Depth-One Overshoot Dichotomy -/

/-- Normalized monotone recruitment input `R(t; k) = 1 - exp (-k * t)` (`R_∞ = 1`). -/
noncomputable def unitRecruitment (k t : ℝ) : ℝ := recruitmentInput 1 k t

theorem unitRecruitment_def (k t : ℝ) :
    unitRecruitment k t = recruitmentInput 1 k t := rfl

@[grind =]
theorem unitRecruitment_apply (k t : ℝ) :
    unitRecruitment k t = 1 - Real.exp (-k * t) := by simp [unitRecruitment]

@[simp, grind =]
theorem unitRecruitment_zero (k : ℝ) : unitRecruitment k 0 = 0 := by simp [unitRecruitment]

/-- Nonnegativity of `unitRecruitment k t` for `k ≥ 0` and `t ≥ 0`. -/
theorem unitRecruitment_nonneg {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    0 ≤ unitRecruitment k t := recruitmentInput_nonneg zero_le_one hk ht

/-- `unitRecruitment k t` is strictly bounded above by `1`. -/
theorem unitRecruitment_lt_one (k t : ℝ) : unitRecruitment k t < 1 :=
  recruitmentInput_lt one_pos k t

/-- `unitRecruitment k` is monotone when `k ≥ 0`. -/
theorem unitRecruitment_monotone {k : ℝ} (hk : 0 ≤ k) : Monotone (unitRecruitment k) := by
  intro t₁ t₂ ht
  rw [unitRecruitment_apply, unitRecruitment_apply]
  have : Real.exp (-k * t₂) ≤ Real.exp (-k * t₁) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- `unitRecruitment k` is strictly monotone when `k > 0`. -/
theorem unitRecruitment_strictMono {k : ℝ} (hk : 0 < k) : StrictMono (unitRecruitment k) :=
  strictMono_recruitmentInput one_pos hk

/-- Instantaneous static response `y(t) = y₀ + B * E(1 - exp(-k * t))`. -/
noncomputable def staticResponse (y₀ B k : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ + B * E (unitRecruitment k t)

theorem staticResponse_def (y₀ B k : ℝ) (E : ℝ → ℝ) (t : ℝ) :
    staticResponse y₀ B k E t = y₀ + B * E (unitRecruitment k t) := rfl

@[simp, grind =]
theorem staticResponse_zero (y₀ B k : ℝ) (E : ℝ → ℝ) :
    staticResponse y₀ B k E 0 = y₀ + B * E 0 := by simp [staticResponse]

/-- Predicate expressing that `f` achieves an internal rise-then-fall overshoot on `s`. -/
def HasRiseThenFall (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ t₃ ∈ s, t₁ < t₂ ∧ t₂ < t₃ ∧ f t₁ < f t₂ ∧ f t₃ < f t₂

theorem hasRiseThenFall_def (f : ℝ → ℝ) (s : Set ℝ) :
    HasRiseThenFall f s =
      (∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ t₃ ∈ s, t₁ < t₂ ∧ t₂ < t₃ ∧ f t₁ < f t₂ ∧ f t₃ < f t₂) :=
  rfl

@[simp, grind =]
theorem hasRiseThenFall_iff (f : ℝ → ℝ) (s : Set ℝ) :
    HasRiseThenFall f s ↔
      (∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ t₃ ∈ s, t₁ < t₂ ∧ t₂ < t₃ ∧ f t₁ < f t₂ ∧ f t₃ < f t₂) :=
  Iff.rfl

/-- Functions monotone on `s` cannot exhibit a rise-then-fall overshoot on `s`. -/
theorem not_hasRiseThenFall_of_monotoneOn {f : ℝ → ℝ} {s : Set ℝ} (hf : MonotoneOn f s) :
    ¬ HasRiseThenFall f s := by
  rintro ⟨_, _, t₂, ht₂, t₃, ht₃, _, h23, _, h32⟩
  have hle : f t₂ ≤ f t₃ := hf ht₂ ht₃ h23.le
  linarith

/-- Functions antitone on `s` cannot exhibit a rise-then-fall overshoot on `s`. -/
theorem not_hasRiseThenFall_of_antitoneOn {f : ℝ → ℝ} {s : Set ℝ} (hf : AntitoneOn f s) :
    ¬ HasRiseThenFall f s := by
  rintro ⟨t₁, ht₁, t₂, ht₂, _, _, h12, _, h12', _⟩
  have hle : f t₂ ≤ f t₁ := hf ht₁ ht₂ h12.le
  linarith

/-- Nonnegative-amplitude Hill responses under monotone nonnegative input are monotone or
antitone. -/
theorem hillExpr_monotone_or_antitone_static {e : HillExpr} {params : Fin e.hillCount → HillParam}
    (hp : e.IsNonnegParams params) (y₀ B : ℝ) {R : ℝ → ℝ} {s : Set ℝ}
    (hRmono : MonotoneOn R s) (hRnonneg : ∀ t ∈ s, 0 ≤ R t) :
    MonotoneOn (fun t ↦ y₀ + B * e.eval params (R t)) s ∨
      AntitoneOn (fun t ↦ y₀ + B * e.eval params (R t)) s := by
  have hcomp := HillExpr.eval_comp_monotoneOn hp hRmono hRnonneg
  rcases le_total 0 B with hB | hB
  · refine Or.inl fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
    have h := hcomp ht₁ ht₂ hle
    nlinarith
  · refine Or.inr fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
    have h := hcomp ht₁ ht₂ hle
    nlinarith

/-- No nonnegative-amplitude Hill expression composed with a monotone nonnegative input can
exhibit a rise-then-fall overshoot, regardless of baseline `y₀` or scale `B`. -/
theorem hillExpr_not_hasRiseThenFall {e : HillExpr} {params : Fin e.hillCount → HillParam}
    (hp : e.IsNonnegParams params) (y₀ B : ℝ) {R : ℝ → ℝ} {s : Set ℝ}
    (hRmono : MonotoneOn R s) (hRnonneg : ∀ t ∈ s, 0 ≤ R t) :
    ¬ HasRiseThenFall (fun t ↦ y₀ + B * e.eval params (R t)) s := by
  rcases hillExpr_monotone_or_antitone_static hp y₀ B hRmono hRnonneg with hm | ha
  · exact not_hasRiseThenFall_of_monotoneOn hm
  · exact not_hasRiseThenFall_of_antitoneOn ha

/-- A single Hill block `H(R)` is either monotone or antitone on `[0, ∞)` for every amplitude
`A : ℝ`. -/
theorem hillOneBlock_monotone_or_antitone (params : Fin 1 → HillParam)
    (hKd : 0 < (params 0).Kd) (hh : 0 < (params 0).h) :
    MonotoneOn (hillOneBlock.eval params) (Ici 0) ∨
      AntitoneOn (hillOneBlock.eval params) (Ici 0) := by
  rcases le_total 0 (params 0).A with hA | hA
  · exact Or.inl (HillParam.eval_monotoneOn hA hKd hh)
  · exact Or.inr (HillParam.eval_antitoneOn hA hKd hh)

/-- No single Hill block `H(R)` can generate a rise-then-fall overshoot under any monotone
nonnegative input `R`, regardless of the sign of `A` or `B`. -/
theorem hillOneBlock_not_hasRiseThenFall (params : Fin 1 → HillParam)
    (hKd : 0 < (params 0).Kd) (hh : 0 < (params 0).h) (y₀ B : ℝ)
    {R : ℝ → ℝ} {s : Set ℝ} (hRmono : MonotoneOn R s) (hRnonneg : ∀ t ∈ s, 0 ≤ R t) :
    ¬ HasRiseThenFall (fun t ↦ y₀ + B * hillOneBlock.eval params (R t)) s := by
  rcases hillOneBlock_monotone_or_antitone params hKd hh with hm | ha
  · have hcomp : MonotoneOn (fun t ↦ hillOneBlock.eval params (R t)) s :=
      hm.comp hRmono fun t ht ↦ hRnonneg t ht
    rcases le_total 0 B with hB | hB
    · refine not_hasRiseThenFall_of_monotoneOn fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
      have h := hcomp ht₁ ht₂ hle
      nlinarith
    · refine not_hasRiseThenFall_of_antitoneOn fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
      have h := hcomp ht₁ ht₂ hle
      nlinarith
  · have hcomp : AntitoneOn (fun t ↦ hillOneBlock.eval params (R t)) s :=
      fun t₁ ht₁ t₂ ht₂ hle ↦ ha (hRnonneg t₁ ht₁) (hRnonneg t₂ ht₂) (hRmono ht₁ ht₂ hle)
    rcases le_total 0 B with hB | hB
    · refine not_hasRiseThenFall_of_antitoneOn fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
      have h := hcomp ht₁ ht₂ hle
      nlinarith
    · refine not_hasRiseThenFall_of_monotoneOn fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
      have h := hcomp ht₁ ht₂ hle
      nlinarith

/-- Corollary for the exponential recruitment input `R(t; k) = 1 - exp(-k * t)`. -/
theorem hillOneBlock_not_hasRiseThenFall_static (params : Fin 1 → HillParam)
    (hKd : 0 < (params 0).Kd) (hh : 0 < (params 0).h) (y₀ B : ℝ)
    {k : ℝ} (hk : 0 ≤ k) :
    ¬ HasRiseThenFall (staticResponse y₀ B k (hillOneBlock.eval params)) (Ici 0) :=
  hillOneBlock_not_hasRiseThenFall params hKd hh y₀ B
    ((unitRecruitment_monotone hk).monotoneOn _)
    (fun _ ht ↦ unitRecruitment_nonneg hk ht)

/-- By contrast, a single depth-one EML gate `G(R)` achieves a rise-then-fall overshoot under
exponential recruitment `R(t; k)` for every `k > 0`, `B > 0`, and `y₀ : ℝ`. -/
theorem emlOneGate_hasRiseThenFall_static (y₀ : ℝ) {B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    ∃ params : Fin 1 → GateParam,
      (∀ i, 0 < (params i).a ∧ (params i).a < 1 ∧ 0 < (params i).b ∧ 0 < (params i).c) ∧
        HasRiseThenFall (staticResponse y₀ B k (emlOneGate.eval params)) (Ici 0) := by
  let p : GateParam := ⟨1 / 2, 1, 1 / 16⟩
  let params : Fin 1 → GateParam := fun _ ↦ p
  refine ⟨params, fun _ ↦ by norm_num [p], ?_⟩
  let t₁ : ℝ := 0
  let t₂ : ℝ := Real.log (16 / 13) / k
  let t₃ : ℝ := Real.log 16 / k
  have ht₂_pos : 0 < t₂ := div_pos (Real.log_pos (by norm_num)) hk
  have ht₂₃ : t₂ < t₃ :=
    div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hk
  have hR₁ : unitRecruitment k t₁ = 0 := by simp [t₁]
  have hR₂ : unitRecruitment k t₂ = 3 / 16 := by
    rw [unitRecruitment_apply, show -k * t₂ = -Real.log (16 / 13) by
      dsimp [t₂]; field_simp [hk.ne']]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hR₃ : unitRecruitment k t₃ = 15 / 16 := by
    rw [unitRecruitment_apply, show -k * t₃ = -Real.log 16 by
      dsimp [t₃]; field_simp [hk.ne']]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hp0 : p.eval 0 = 0 := p.eval_zero
  have hp2 : p.eval (3 / 16) = 1 / 16 := by
    dsimp [GateParam.eval, p]
    rw [show (1 / 16 + 3 / 16 : ℝ) = (1 / 2) ^ 2 by norm_num,
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hp3 : p.eval (15 / 16) = -3 / 16 := by
    dsimp [GateParam.eval, p]
    rw [show (1 / 16 + 15 / 16 : ℝ) = 1 by norm_num,
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.one_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨t₁, le_rfl, t₂, ht₂_pos.le, t₃, (ht₂_pos.trans ht₂₃).le, ht₂_pos, ht₂₃, ?_, ?_⟩
  · simp only [staticResponse, emlOneGate_eval, params, hR₁, hR₂, hp0, hp2]
    nlinarith
  · simp only [staticResponse, emlOneGate_eval, params, hR₂, hR₃, hp2, hp3]
    nlinarith

/-- A sum of two Hill blocks `H₁(R) + H₂(R)` with opposing amplitudes achieves a rise-then-fall
overshoot under exponential recruitment `R(t; k)` for every `k > 0`, `B > 0`, and `y₀ : ℝ`. -/
theorem hillTwoSum_hasRiseThenFall_static (y₀ : ℝ) {B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    ∃ params : Fin 2 → HillParam,
      0 < (params 0).A ∧ (params 1).A < 0 ∧
        (∀ i, 0 < (params i).Kd ∧ 0 < (params i).h) ∧
        HasRiseThenFall (staticResponse y₀ B k (hillTwoSum.eval params)) (Ici 0) := by
  let p₀ : HillParam := ⟨1, 1 / 4, 1⟩
  let p₁ : HillParam := ⟨-1, 1 / 2, 2⟩
  let params : Fin 2 → HillParam := ![p₀, p₁]
  have hcond : 0 < (params 0).A ∧ (params 1).A < 0 ∧
      ∀ i, 0 < (params i).Kd ∧ 0 < (params i).h := by
    refine ⟨by norm_num [params, p₀], by norm_num [params, p₁], fun i ↦ ?_⟩
    fin_cases i <;> norm_num [params, p₀, p₁]
  refine ⟨params, hcond.1, hcond.2.1, hcond.2.2, ?_⟩
  let t₁ : ℝ := 0
  let t₂ : ℝ := Real.log (4 / 3) / k
  let t₃ : ℝ := Real.log 4 / k
  have ht₂_pos : 0 < t₂ := div_pos (Real.log_pos (by norm_num)) hk
  have ht₂₃ : t₂ < t₃ :=
    div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hk
  have hR₁ : unitRecruitment k t₁ = 0 := by simp [t₁]
  have hR₂ : unitRecruitment k t₂ = 1 / 4 := by
    rw [unitRecruitment_apply, show -k * t₂ = -Real.log (4 / 3) by
      dsimp [t₂]; field_simp [hk.ne']]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hR₃ : unitRecruitment k t₃ = 3 / 4 := by
    rw [unitRecruitment_apply, show -k * t₃ = -Real.log 4 by
      dsimp [t₃]; field_simp [hk.ne']]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hv₁ : hillTwoSum.eval params 0 = 0 := by
    simp [hillTwoSum_eval, params, p₀, p₁, HillParam.eval]
  have hv₂ : hillTwoSum.eval params (1 / 4) = 3 / 10 := by
    simp [hillTwoSum_eval, params, p₀, p₁, HillParam.eval]
    norm_num
  have hv₃ : hillTwoSum.eval params (3 / 4) = 3 / 52 := by
    simp [hillTwoSum_eval, params, p₀, p₁, HillParam.eval]
    norm_num
  refine ⟨t₁, le_rfl, t₂, ht₂_pos.le, t₃, (ht₂_pos.trans ht₂₃).le, ht₂_pos, ht₂₃, ?_, ?_⟩
  · simp only [staticResponse, hR₁, hR₂, hv₁, hv₂]
    nlinarith
  · simp only [staticResponse, hR₂, hR₃, hv₂, hv₃]
    nlinarith

/-! ### Empirical Least Squares, Validation Objective, and Information Criteria -/

/-- Floored standard error of the mean `max σ σFloor`. -/
noncomputable def flooredSEM (σ σFloor : ℝ) : ℝ := max σ σFloor

theorem flooredSEM_def (σ σFloor : ℝ) : flooredSEM σ σFloor = max σ σFloor := rfl

/-- `flooredSEM` bounds `σ` from above. -/
theorem le_flooredSEM_left (σ σFloor : ℝ) : σ ≤ flooredSEM σ σFloor :=
  le_max_left σ σFloor

/-- `flooredSEM` bounds `σFloor` from above. -/
theorem le_flooredSEM_right (σ σFloor : ℝ) : σFloor ≤ flooredSEM σ σFloor :=
  le_max_right σ σFloor

/-- `flooredSEM` is strictly positive whenever `σFloor > 0`. -/
theorem flooredSEM_pos (σ : ℝ) {σFloor : ℝ} (hFloor : 0 < σFloor) :
    0 < flooredSEM σ σFloor :=
  lt_of_lt_of_le hFloor (le_flooredSEM_right σ σFloor)

/-- Floored weighted chi-squared residual sum of squares across `n` data points. -/
noncomputable def weightedChiSq (n : ℕ) (yobs ypred σ : Fin n → ℝ) (σFloor : ℝ) : ℝ :=
  ∑ i : Fin n, ((yobs i - ypred i) / flooredSEM (σ i) σFloor) ^ 2

theorem weightedChiSq_def (n : ℕ) (yobs ypred σ : Fin n → ℝ) (σFloor : ℝ) :
    weightedChiSq n yobs ypred σ σFloor =
      ∑ i : Fin n, ((yobs i - ypred i) / flooredSEM (σ i) σFloor) ^ 2 :=
  rfl

/-- Weighted chi-squared residual sum of squares is nonnegative. -/
theorem weightedChiSq_nonneg (n : ℕ) (yobs ypred σ : Fin n → ℝ) (σFloor : ℝ) :
    0 ≤ weightedChiSq n yobs ypred σ σFloor :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under `σFloor > 0`, `weightedChiSq` vanishes iff predictions match all observations. -/
theorem weightedChiSq_eq_zero_iff (n : ℕ) (yobs ypred σ : Fin n → ℝ) {σFloor : ℝ}
    (hFloor : 0 < σFloor) :
    weightedChiSq n yobs ypred σ σFloor = 0 ↔ ∀ i, ypred i = yobs i := by
  rw [weightedChiSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i
    have hi : ((yobs i - ypred i) / flooredSEM (σ i) σFloor) ^ 2 = 0 := h i (Finset.mem_univ i)
    have hdiv : (yobs i - ypred i) / flooredSEM (σ i) σFloor = 0 := sq_eq_zero_iff.mp hi
    have hne : flooredSEM (σ i) σFloor ≠ 0 := (flooredSEM_pos (σ i) hFloor).ne'
    have hsub : yobs i - ypred i = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith
  · intro h i _
    simp [h i]

/-- Under `σFloor > 0`, any mismatch `ypred i ≠ yobs i` yields strictly positive `weightedChiSq`. -/
theorem weightedChiSq_pos_of_ne (n : ℕ) (yobs ypred σ : Fin n → ℝ) {σFloor : ℝ}
    (hFloor : 0 < σFloor) {i : Fin n} (hi : ypred i ≠ yobs i) :
    0 < weightedChiSq n yobs ypred σ σFloor := by
  refine lt_of_le_of_ne (weightedChiSq_nonneg n yobs ypred σ σFloor) ?_
  intro hzero
  exact hi ((weightedChiSq_eq_zero_iff n yobs ypred σ hFloor).mp hzero.symm i)

/-- Held-out validation score combining weighted mean squared error with depth and node-count
complexity penalties. -/
noncomputable def validationScore (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ)
    (σFloor lamD lamN : ℝ) (d nNodes : ℕ) : ℝ :=
  weightedChiSq nVal yobs ypred σ σFloor / nVal + lamD * d + lamN * nNodes

/-- Held-out validation score specialized to an `EMLExpr` using its `depth` and `nodeCount`. -/
noncomputable def emlValidationScore (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ)
    (σFloor lamD lamN : ℝ) (e : EMLExpr) : ℝ :=
  validationScore nVal yobs ypred σ σFloor lamD lamN e.depth e.nodeCount

theorem validationScore_def (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ)
    (σFloor lamD lamN : ℝ) (d nNodes : ℕ) :
    validationScore nVal yobs ypred σ σFloor lamD lamN d nNodes =
      weightedChiSq nVal yobs ypred σ σFloor / nVal + lamD * d + lamN * nNodes :=
  rfl

theorem emlValidationScore_def (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ)
    (σFloor lamD lamN : ℝ) (e : EMLExpr) :
    emlValidationScore nVal yobs ypred σ σFloor lamD lamN e =
      validationScore nVal yobs ypred σ σFloor lamD lamN e.depth e.nodeCount :=
  rfl

@[simp, grind =]
theorem validationScore_zero_penalties (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ)
    (σFloor : ℝ) (d nNodes : ℕ) :
    validationScore nVal yobs ypred σ σFloor 0 0 d nNodes =
      weightedChiSq nVal yobs ypred σ σFloor / nVal := by
  simp [validationScore]

/-- Held-out validation score is nonnegative for nonnegative penalties. -/
theorem validationScore_nonneg (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ) (σFloor : ℝ)
    {lamD lamN : ℝ} (hlamD : 0 ≤ lamD) (hlamN : 0 ≤ lamN) (d nNodes : ℕ) :
    0 ≤ validationScore nVal yobs ypred σ σFloor lamD lamN d nNodes := by
  have h1 : 0 ≤ weightedChiSq nVal yobs ypred σ σFloor / nVal :=
    div_nonneg (weightedChiSq_nonneg nVal yobs ypred σ σFloor) (Nat.cast_nonneg nVal)
  have h2 : 0 ≤ lamD * d := mul_nonneg hlamD (Nat.cast_nonneg d)
  have h3 : 0 ≤ lamN * nNodes := mul_nonneg hlamN (Nat.cast_nonneg nNodes)
  dsimp [validationScore]
  linarith

/-- Held-out validation score is monotone in complexity metrics when `lamD, lamN ≥ 0`. -/
theorem validationScore_mono_complexity (nVal : ℕ) (yobs ypred σ : Fin nVal → ℝ) (σFloor : ℝ)
    {lamD lamN : ℝ} (hlamD : 0 ≤ lamD) (hlamN : 0 ≤ lamN) {d₁ d₂ n₁ n₂ : ℕ}
    (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    validationScore nVal yobs ypred σ σFloor lamD lamN d₁ n₁ ≤
      validationScore nVal yobs ypred σ σFloor lamD lamN d₂ n₂ := by
  have hd' : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr hd
  have hn' : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  dsimp [validationScore]
  gcongr

/-- Akaike information criterion computed from training chi-squared residuals and parameter
count. -/
noncomputable def aicScore (nTrain : ℕ) (chiSq : ℝ) (p : ℕ) : ℝ :=
  (nTrain : ℝ) * Real.log (chiSq / nTrain) + 2 * (p : ℝ)

/-- Bayesian information criterion computed from training chi-squared residuals and parameter
count. -/
noncomputable def bicScore (nTrain : ℕ) (chiSq : ℝ) (p : ℕ) : ℝ :=
  (nTrain : ℝ) * Real.log (chiSq / nTrain) + (p : ℝ) * Real.log nTrain

theorem aicScore_def (nTrain : ℕ) (chiSq : ℝ) (p : ℕ) :
    aicScore nTrain chiSq p = (nTrain : ℝ) * Real.log (chiSq / nTrain) + 2 * (p : ℝ) :=
  rfl

theorem bicScore_def (nTrain : ℕ) (chiSq : ℝ) (p : ℕ) :
    bicScore nTrain chiSq p =
      (nTrain : ℝ) * Real.log (chiSq / nTrain) + (p : ℝ) * Real.log nTrain :=
  rfl

/-- Difference `aicScore - bicScore = (2 - log nTrain) * p`. -/
theorem aicScore_sub_bicScore (nTrain : ℕ) (chiSq : ℝ) (p : ℕ) :
    aicScore nTrain chiSq p - bicScore nTrain chiSq p = (2 - Real.log nTrain) * p := by
  simp only [aicScore, bicScore]
  ring

private lemma exp_two_lt_eight : Real.exp 2 < (8 : ℝ) := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, one_add_one_eq_two]
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- `aicScore < bicScore` whenever `exp 2 < nTrain` and `p > 0`. -/
theorem aicScore_lt_bicScore {nTrain : ℕ} (chiSq : ℝ) {p : ℕ}
    (hn : Real.exp 2 < (nTrain : ℝ)) (hp : 0 < p) :
    aicScore nTrain chiSq p < bicScore nTrain chiSq p := by
  have hlog : 2 < Real.log (nTrain : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hn
  have hsub : aicScore nTrain chiSq p - bicScore nTrain chiSq p < 0 := by
    rw [aicScore_sub_bicScore]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlog) (Nat.cast_pos.mpr hp)
  linarith

/-- `aicScore < bicScore` for `8 ≤ nTrain` and `p > 0`. -/
theorem aicScore_lt_bicScore_of_eight_le {nTrain : ℕ} (chiSq : ℝ) {p : ℕ}
    (hn : 8 ≤ nTrain) (hp : 0 < p) :
    aicScore nTrain chiSq p < bicScore nTrain chiSq p :=
  aicScore_lt_bicScore chiSq (lt_of_lt_of_le exp_two_lt_eight (by exact_mod_cast hn)) hp

/-- `aicScore` is strictly increasing in positive `chiSq` when `nTrain > 0`. -/
theorem aicScore_strictMono_chiSq {nTrain : ℕ} (hn : 0 < nTrain) (p : ℕ)
    {chiSq₁ chiSq₂ : ℝ} (h₁ : 0 < chiSq₁) (hlt : chiSq₁ < chiSq₂) :
    aicScore nTrain chiSq₁ p < aicScore nTrain chiSq₂ p := by
  have hnpos : (0 : ℝ) < nTrain := Nat.cast_pos.mpr hn
  dsimp [aicScore]
  gcongr

/-- `bicScore` is strictly increasing in positive `chiSq` when `nTrain > 0`. -/
theorem bicScore_strictMono_chiSq {nTrain : ℕ} (hn : 0 < nTrain) (p : ℕ)
    {chiSq₁ chiSq₂ : ℝ} (h₁ : 0 < chiSq₁) (hlt : chiSq₁ < chiSq₂) :
    bicScore nTrain chiSq₁ p < bicScore nTrain chiSq₂ p := by
  have hnpos : (0 : ℝ) < nTrain := Nat.cast_pos.mpr hn
  dsimp [bicScore]
  gcongr

/-- `aicScore` is strictly increasing in parameter count `p`. -/
theorem aicScore_strictMono_param (nTrain : ℕ) (chiSq : ℝ) {p₁ p₂ : ℕ} (hlt : p₁ < p₂) :
    aicScore nTrain chiSq p₁ < aicScore nTrain chiSq p₂ := by
  have hcast : (p₁ : ℝ) < (p₂ : ℝ) := Nat.cast_lt.mpr hlt
  dsimp [aicScore]
  linarith

/-- `bicScore` is strictly increasing in parameter count `p` when `2 ≤ nTrain`. -/
theorem bicScore_strictMono_param {nTrain : ℕ} (hn : 2 ≤ nTrain) (chiSq : ℝ)
    {p₁ p₂ : ℕ} (hlt : p₁ < p₂) :
    bicScore nTrain chiSq p₁ < bicScore nTrain chiSq p₂ := by
  have hn1 : (1 : ℝ) < nTrain := by exact_mod_cast (by omega : 1 < nTrain)
  have hlog : 0 < Real.log (nTrain : ℝ) := Real.log_pos hn1
  have hcast : (p₁ : ℝ) < (p₂ : ℝ) := Nat.cast_lt.mpr hlt
  dsimp [bicScore]
  nlinarith

/-! ### Well-Definedness and Fitted Parameter Instantiations -/

/-- Sufficient positivity guarantee for `emlNestedSum` (`G(G(R) + R)`): when the inner gate
satisfies `0 ≤ a₁`, `0 ≤ c₁`, `b₁ ≤ 1`, and the outer gate has `0 < c₀`, every `R ≥ 0` keeps the
inner argument `G₁(R) + R ≥ 0` and the outer logarithm argument `c₀ + (G₁(R) + R) > 0`. -/
theorem emlNestedSum_args_pos {params : Fin 2 → GateParam}
    (hc₀ : 0 < (params 0).c) (ha₁ : 0 ≤ (params 1).a) (hb₁ : (params 1).b ≤ 1)
    (hc₁ : 0 ≤ (params 1).c) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ (params 1).eval R + R ∧ 0 < (params 0).c + ((params 1).eval R + R) := by
  have hpow : (params 1).c ^ (params 1).a ≤ ((params 1).c + R) ^ (params 1).a :=
    rpow_le_rpow hc₁ (by linarith) ha₁
  have hlin : 0 ≤ (1 - (params 1).b) * R := mul_nonneg (sub_nonneg.mpr hb₁) hR
  have hinner : 0 ≤ (params 1).eval R + R := by
    rw [GateParam.eval_def]
    linarith
  exact ⟨hinner, add_pos_of_pos_of_nonneg hc₀ hinner⟩

/-- Best-fit EML parameters for the LaCroix PKA-R relocalization ODE (`G₁(R) + G₂(R)`). -/
noncomputable def lacroixGateParams : Fin 2 → GateParam :=
  ![⟨102 / 100, 517 / 1000, 611 / 10000⟩, ⟨808 / 1000, 1005 / 1000, 105 / 10⟩]

/-- Best-fit EML parameters for Nanda panel (a) (`G(G(R) + R)`). -/
noncomputable def nandaPanelAParams : Fin 2 → GateParam :=
  ![⟨11 / 100, 378 / 10000, 207 / 10000⟩, ⟨712 / 10, 45 / 10000000, 42 / 1000⟩]

/-- Best-fit EML parameters for Nanda panel (b) (`G(G(R) + R)`). -/
noncomputable def nandaPanelBParams : Fin 2 → GateParam :=
  ![⟨506 / 1000, 868 / 1000, 18 / 1000000000⟩, ⟨749 / 10, 765 / 1000, 33 / 1000000⟩]

/-- Best-fit EML parameters for Nanda panel (d) (`G(G(R) + R)`). -/
noncomputable def nandaPanelDParams : Fin 2 → GateParam :=
  ![⟨481 / 1000, 475 / 1000, 66 / 100000000000⟩, ⟨361 / 10, 664 / 1000, 37 / 1000⟩]

/-- Positivity of the baseline shift `c` for both gates of `lacroixGateParams`. -/
theorem lacroixGateParams_c_pos (i : Fin 2) : 0 < (lacroixGateParams i).c := by
  fin_cases i <;> norm_num [lacroixGateParams]

/-- Strict positivity of the outer logarithm shift arguments across Nanda panels (a), (b), and
(d) under `unitRecruitment k t` for all `k ≥ 0`, `t ≥ 0`. -/
theorem nanda_fitted_args_pos {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    (0 < (nandaPanelAParams 0).c + ((nandaPanelAParams 1).eval (unitRecruitment k t) +
      unitRecruitment k t)) ∧
    (0 < (nandaPanelBParams 0).c + ((nandaPanelBParams 1).eval (unitRecruitment k t) +
      unitRecruitment k t)) ∧
    (0 < (nandaPanelDParams 0).c + ((nandaPanelDParams 1).eval (unitRecruitment k t) +
      unitRecruitment k t)) := by
  have hR := unitRecruitment_nonneg hk ht
  refine ⟨?_, ?_, ?_⟩
  · exact (emlNestedSum_args_pos (by norm_num [nandaPanelAParams])
      (by norm_num [nandaPanelAParams]) (by norm_num [nandaPanelAParams])
      (by norm_num [nandaPanelAParams]) hR).2
  · exact (emlNestedSum_args_pos (by norm_num [nandaPanelBParams])
      (by norm_num [nandaPanelBParams]) (by norm_num [nandaPanelBParams])
      (by norm_num [nandaPanelBParams]) hR).2
  · exact (emlNestedSum_args_pos (by norm_num [nandaPanelDParams])
      (by norm_num [nandaPanelDParams]) (by norm_num [nandaPanelDParams])
      (by norm_num [nandaPanelDParams]) hR).2

end Papers.arxiv_2605_02972
