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

public import Papers.arxiv_2607_15664.FregeQuotient

/-!
# Minimal Well-Determined Logic: $W$-Matrix Semantics, Soundness, and Completeness

This module formalizes Section 7 of Gorbunov and Rybakov, *Semantics for the minimal
well-determined logic* (`arXiv:2607.15664`):

- Matrix semantics on meet-semilattices with a top element `{M : Type v} [SemilatticeInf M]
  [OrderTop M]` via `μ`-extensions `evalMu`, truth predicates `ModelsMu`, `ModelsVal`,
  `ModelsMatrix`, and `ModelsClassW`.
- Soundness (`modelsClassW_of_mem_logicW`), completeness (`mem_logicW_of_modelsClassW`),
  characterization of finite-premise consequence `minimalWDOp Γ` via `ModelsClassW`
  (`mem_minimalWDOp_finset_iff_modelsClassW`), and concrete matrix instantiations on `Bool` and
  `WQuot ℕ`.

## Main declarations

- `Papers.arxiv_2607_15664.evalMu`, `Papers.arxiv_2607_15664.ModelsMu`,
  `Papers.arxiv_2607_15664.ModelsVal`, `Papers.arxiv_2607_15664.ModelsMatrix`,
  `Papers.arxiv_2607_15664.ModelsClassW`: $W$-matrix `μ`-extensions and validity predicates.
- `Papers.arxiv_2607_15664.evalMu_mem_logicW`,
  `Papers.arxiv_2607_15664.modelsClassW_of_mem_logicW`,
  `Papers.arxiv_2607_15664.mem_logicW_of_modelsClassW`,
  `Papers.arxiv_2607_15664.mem_logicW_iff_modelsClassW`,
  `Papers.arxiv_2607_15664.mem_minimalWDOp_finset_iff_modelsClassW`: soundness, completeness,
  and finite-premise semantic consequence for $W$.
- `Papers.arxiv_2607_15664.modelsMatrix_bool_ax1`,
  `Papers.arxiv_2607_15664.not_modelsMatrix_bool_var`,
  `Papers.arxiv_2607_15664.not_modelsMatrix_bool_mp_formula`,
  `Papers.arxiv_2607_15664.nontrivial_wQuot_nat`: concrete model witnesses on `Bool` and
  `WQuot ℕ`.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:6`: `evalMu`, `ModelsMu`,
  `ModelsVal`, `ModelsMatrix`, `ModelsClassW`.
- `lem:for:t5` (`lem:for:t5:item:1`, `lem:for:t5:item:2`): `evalMu_mem_logicW`.
- `t5`: `modelsClassW_of_mem_logicW`.
- `t6a`: `mem_logicW_of_modelsClassW`, `mem_logicW_iff_modelsClassW`,
  `mem_minimalWDOp_finset_iff_modelsClassW`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

/-! ### 1. $W$-matrix semantics, soundness, and completeness -/

section MatrixSemantics

section MatrixDefs

universe u v

section EvalAndModels

variable {α : Type u} {M : Type v} [SemilatticeInf M] [OrderTop M]

/-- The `μ`-extension `v_μ : WFormula α → M` of a valuation `v : α → M` into a $W$-matrix `M`
(a meet-semilattice with greatest element `⊤`), interpreting `φ → ψ` as `⊤` whenever
`v_μ(φ) ≤ v_μ(ψ)` and as `μ(φ → ψ)` otherwise. -/
noncomputable def evalMu (v : α → M) (μ : WFormula α → M) : WFormula α → M
  | WFormula.var a => v a
  | WFormula.and φ ψ => evalMu v μ φ ⊓ evalMu v μ ψ
  | WFormula.imp φ ψ =>
    @ite _ (evalMu v μ φ ≤ evalMu v μ ψ) (Classical.propDecidable _) ⊤ (μ (φ.imp ψ))

lemma evalMu_def (v : α → M) (μ : WFormula α → M) (φ : WFormula α) :
    evalMu v μ φ = match φ with
      | WFormula.var a => v a
      | WFormula.and ψ χ => evalMu v μ ψ ⊓ evalMu v μ χ
      | WFormula.imp ψ χ =>
        @ite _ (evalMu v μ ψ ≤ evalMu v μ χ) (Classical.propDecidable _) ⊤ (μ (ψ.imp χ)) := by
  cases φ <;> rfl

@[simp, grind =]
lemma evalMu_var (v : α → M) (μ : WFormula α → M) (a : α) :
    evalMu v μ (WFormula.var a) = v a := rfl

@[simp, grind =]
lemma evalMu_and (v : α → M) (μ : WFormula α → M) (φ ψ : WFormula α) :
    evalMu v μ (φ.and ψ) = evalMu v μ φ ⊓ evalMu v μ ψ := rfl

@[simp, grind =]
lemma evalMu_imp (v : α → M) (μ : WFormula α → M) (φ ψ : WFormula α) :
    evalMu v μ (φ.imp ψ) =
      @ite _ (evalMu v μ φ ≤ evalMu v μ ψ) (Classical.propDecidable _) ⊤ (μ (φ.imp ψ)) := rfl

lemma evalMu_imp_of_le {v : α → M} {μ : WFormula α → M} {φ ψ : WFormula α}
    (h : evalMu v μ φ ≤ evalMu v μ ψ) :
    evalMu v μ (φ.imp ψ) = ⊤ :=
  ite_eq_left h

lemma evalMu_imp_of_not_le {v : α → M} {μ : WFormula α → M} {φ ψ : WFormula α}
    (h : ¬ evalMu v μ φ ≤ evalMu v μ ψ) :
    evalMu v μ (φ.imp ψ) = μ (φ.imp ψ) :=
  ite_eq_right h

/-- Truth of a formula `φ` in `M` under valuation `v` and `μ`-extension (`M ⊨^v_μ φ`). -/
def ModelsMu (v : α → M) (μ : WFormula α → M) (φ : WFormula α) : Prop :=
  evalMu v μ φ = ⊤

lemma modelsMu_def (v : α → M) (μ : WFormula α → M) (φ : WFormula α) :
    ModelsMu v μ φ = (evalMu v μ φ = ⊤) := rfl

@[simp, grind =]
lemma modelsMu_iff {v : α → M} {μ : WFormula α → M} {φ : WFormula α} :
    ModelsMu v μ φ ↔ evalMu v μ φ = ⊤ := Iff.rfl

/-- Truth of a formula `φ` in `M` under valuation `v` (`M ⊨^v φ`), i.e., for every `μ`. -/
def ModelsVal (v : α → M) (φ : WFormula α) : Prop :=
  ∀ μ : WFormula α → M, ModelsMu v μ φ

lemma modelsVal_def (v : α → M) (φ : WFormula α) :
    ModelsVal v φ = ∀ μ : WFormula α → M, ModelsMu v μ φ := rfl

@[simp, grind =]
lemma modelsVal_iff {v : α → M} {φ : WFormula α} :
    ModelsVal v φ ↔ ∀ μ : WFormula α → M, ModelsMu v μ φ := Iff.rfl

end EvalAndModels

/-- Validity of a formula `φ` on a $W$-matrix `M` (`M ⊨ φ`), i.e., under every valuation `v` and
every `μ`-extension. -/
def ModelsMatrix {α : Type u} (M : Type v) [SemilatticeInf M] [OrderTop M]
    (φ : WFormula α) : Prop :=
  ∀ v : α → M, ModelsVal v φ

lemma modelsMatrix_def {α : Type u} (M : Type v) [SemilatticeInf M] [OrderTop M]
    (φ : WFormula α) :
    ModelsMatrix M φ = ∀ v : α → M, ModelsVal v φ := rfl

@[simp, grind =]
lemma modelsMatrix_iff {α : Type u} {M : Type v} [SemilatticeInf M] [OrderTop M]
    {φ : WFormula α} :
    ModelsMatrix M φ ↔ ∀ v : α → M, ModelsVal v φ := Iff.rfl

end MatrixDefs

/-- Validity of a formula `φ` in the class `W` of all `Type v`-valued $W$-matrices. -/
def ModelsClassW.{v, u} {α : Type u} (φ : WFormula α) : Prop :=
  ∀ (M : Type v) [SemilatticeInf M] [OrderTop M], ModelsMatrix M φ

lemma modelsClassW_def.{v, u} {α : Type u} (φ : WFormula α) :
    ModelsClassW.{v, u} φ = ∀ (M : Type v) [SemilatticeInf M] [OrderTop M], ModelsMatrix M φ :=
  rfl

@[simp, grind =]
lemma modelsClassW_iff.{v, u} {α : Type u} {φ : WFormula α} :
    ModelsClassW.{v, u} φ ↔ ∀ (M : Type v) [SemilatticeInf M] [OrderTop M], ModelsMatrix M φ :=
  Iff.rfl

section SoundnessAndCompleteness

universe u v

/-- Every formula `φ ∈ logicW` evaluates to `⊤` under every `μ`-extension in every $W$-matrix,
and every implication `α₀ → β₀ ∈ logicW` satisfies `v_μ(α₀) ≤ v_μ(β₀)`. -/
theorem evalMu_mem_logicW {α : Type u} {M : Type v} [SemilatticeInf M] [OrderTop M]
    (v : α → M) (μ : WFormula α → M) {φ : WFormula α}
    (hφ : φ ∈ (logicW : Set (WFormula α))) :
    evalMu v μ φ = ⊤ ∧
      (∀ α₀ β₀ : WFormula α, φ = α₀.imp β₀ → evalMu v μ α₀ ≤ evalMu v μ β₀) := by
  rw [← logicW'_eq_logicW, mem_logicW'_iff] at hφ
  induction hφ with
  | ax1 χ =>
    have hLe : evalMu v μ χ ≤ evalMu v μ (χ.and χ) := le_inf le_rfl le_rfl
    refine ⟨evalMu_imp_of_le hLe, fun α₀ β₀ hEq ↦ ?_⟩
    injection hEq with hα hβ
    subst hα hβ
    exact hLe
  | ax2 χ δ =>
    have hLe : evalMu v μ (χ.and δ) ≤ evalMu v μ δ := inf_le_right
    refine ⟨evalMu_imp_of_le hLe, fun α₀ β₀ hEq ↦ ?_⟩
    injection hEq with hα hβ
    subst hα hβ
    exact hLe
  | hyp hMem => exact False.elim hMem
  | tr _ _ ih₁ ih₂ =>
    have hLe := le_trans (ih₁.2 _ _ rfl) (ih₂.2 _ _ rfl)
    refine ⟨evalMu_imp_of_le hLe, fun α₀ β₀ hEq ↦ ?_⟩
    injection hEq with hα hβ
    subst hα hβ
    exact hLe
  | cm _ _ ih₁ ih₂ =>
    have hLe := inf_le_inf (ih₁.2 _ _ rfl) (ih₂.2 _ _ rfl)
    refine ⟨evalMu_imp_of_le hLe, fun α₀ β₀ hEq ↦ ?_⟩
    injection hEq with hα hβ
    subst hα hβ
    exact hLe
  | ad _ _ ih₁ ih₂ =>
    refine ⟨?_, fun _ _ hEq ↦ by nomatch hEq⟩
    simp only [evalMu_and, ih₁.1, ih₂.1, top_inf_eq]
  | @cv γ α₀ β₀ _ _ ih₁ ih₂ =>
    have hLe : evalMu v μ α₀ ≤ evalMu v μ β₀ := by
      have h₂ := ih₂.2 (γ.and α₀) β₀ rfl
      simp only [evalMu_and, ih₁.1, top_inf_eq] at h₂
      exact h₂
    refine ⟨evalMu_imp_of_le hLe, fun α₁ β₁ hEq ↦ ?_⟩
    injection hEq with hα hβ
    subst hα hβ
    exact hLe
  | @ea γ β₀ δ _ ih =>
    have hLe : evalMu v μ (γ.and δ) ≤ evalMu v μ β₀ :=
      le_trans inf_le_left (ih.2 γ β₀ rfl)
    refine ⟨evalMu_imp_of_le hLe, fun α₀ β₁ hEq ↦ ?_⟩
    injection hEq with hα hβ
    subst hα hβ
    exact hLe

/-- Soundness of $W$-matrix semantics: every theorem `φ ∈ logicW` is valid in the class of all
$W$-matrices. -/
theorem modelsClassW_of_mem_logicW {α : Type u} {φ : WFormula α}
    (hφ : φ ∈ (logicW : Set (WFormula α))) : ModelsClassW.{v, u} φ :=
  fun _ _ _ v μ ↦ (evalMu_mem_logicW v μ hφ).1

/-- Completeness of $W$-matrix semantics: every formula valid on all `Type u` $W$-matrices
belongs to `logicW`. -/
theorem mem_logicW_of_modelsClassW {α : Type u} {φ : WFormula α}
    (hMod : ModelsClassW.{u, u} φ) : φ ∈ (logicW : Set (WFormula α)) := by
  obtain ⟨a, _⟩ := φ.varSet_nonempty
  have : Nonempty α := ⟨a⟩
  classical
  let w : α → WQuot α := fun b ↦ wClass (WFormula.var b)
  let μ : WFormula α → WQuot α := wClass
  have hEval : ∀ ψ : WFormula α, evalMu w μ ψ = wClass ψ := by
    intro ψ
    induction ψ with
    | var b => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ => simp only [evalMu_and, ih₁, ih₂, wClass_inf]
    | imp ψ₁ ψ₂ _ _ =>
      by_cases hLe : wClass ψ₁ ≤ wClass ψ₂
      · rw [evalMu_imp_of_le (by rwa [‹evalMu w μ ψ₁ = _›, ‹evalMu w μ ψ₂ = _›]),
          (wClass_le_iff_imp_eq_top ψ₁ ψ₂).mp hLe]
      · rw [evalMu_imp_of_not_le (by rwa [‹evalMu w μ ψ₁ = _›, ‹evalMu w μ ψ₂ = _›])]
  have hTop : evalMu w μ φ = ⊤ := hMod (WQuot α) w μ
  rw [hEval φ, wClass_eq_top_iff] at hTop
  exact hTop

/-- Soundness and completeness characterization of `logicW`: `φ ∈ logicW` iff `φ` is valid on
all `Type u` $W$-matrices. -/
theorem mem_logicW_iff_modelsClassW {α : Type u} (φ : WFormula α) :
    φ ∈ (logicW : Set (WFormula α)) ↔ ModelsClassW.{u, u} φ :=
  ⟨modelsClassW_of_mem_logicW, mem_logicW_of_modelsClassW⟩

/-- Semantic characterization of finite-premise consequence in $W$: for every nonempty finite set
`Γ` and formula `α₀`, `α₀ ∈ minimalWDOp Γ` iff every formula in `[Γ → α₀]^∧` is valid in the class
of all `Type u` $W$-matrices. -/
theorem mem_minimalWDOp_finset_iff_modelsClassW {α : Type u} [DecidableEq α]
    {Γ : Finset (WFormula α)} (hΓ : Γ.Nonempty) (α₀ : WFormula α) :
    α₀ ∈ minimalWDOp (Γ : Set (WFormula α)) ↔
      ∀ ψ ∈ impConjSet Γ α₀, ModelsClassW.{u, u} ψ := by
  have hWD := (minimalWDOp_isWellDeterminedB12 (α := α)).satisfiesWD Γ hΓ α₀
  rw [minimalWDOp_empty] at hWD
  rw [← hWD]
  exact ⟨fun hSub ψ hψ ↦ (mem_logicW_iff_modelsClassW ψ).mp (hSub hψ),
    fun hMod ψ hψ ↦ (mem_logicW_iff_modelsClassW ψ).mpr (hMod ψ hψ)⟩

end SoundnessAndCompleteness

end MatrixSemantics

/-! ### 2. Concrete non-vacuity and matrix instantiations on `Bool` and `WQuot ℕ` -/

section ConcreteInstantiations

universe u

/-- Every theorem of `logicW` is valid on the two-element Boolean $W$-matrix `Bool`. -/
theorem modelsMatrix_bool_of_mem_logicW {α : Type u} {φ : WFormula α}
    (hφ : φ ∈ (logicW : Set (WFormula α))) : ModelsMatrix Bool φ :=
  modelsClassW_of_mem_logicW hφ Bool

/-- Concrete validity on `Bool`: the axiom `p₀ → p₀ ∧ p₀` holds in `Bool`. -/
theorem modelsMatrix_bool_ax1 :
    ModelsMatrix Bool ((WFormula.var (0 : ℕ)).imp ((WFormula.var 0).and (WFormula.var 0))) :=
  modelsMatrix_bool_of_mem_logicW (DerivesW.ax1 _)

/-- No atomic propositional variable is valid on `Bool`. -/
theorem not_modelsMatrix_bool_var (n : ℕ) : ¬ ModelsMatrix Bool (WFormula.var n) := by
  intro hMod
  have hTop : evalMu (fun _ : ℕ ↦ false) (fun _ ↦ false) (WFormula.var n) = (⊤ : Bool) :=
    hMod (fun _ ↦ false) (fun _ ↦ false)
  simp at hTop

/-- Although `(p₀ ∧ (p₀ → p₁)) → p₁` is a classical tautology, it is already refuted on the
two-element matrix `Bool` under a suitable `μ`-extension (and hence does not belong to `logicW`). -/
theorem not_modelsMatrix_bool_mp_formula :
    let φ : WFormula ℕ := ((WFormula.var 0).and ((WFormula.var 0).imp (WFormula.var 1))).imp
      (WFormula.var 1)
    φ ∈ ClassicalTautologies ℕ ∧ ¬ ModelsMatrix Bool φ ∧ φ ∉ (logicW : Set (WFormula ℕ)) := by
  intro φ
  have hCl : φ ∈ ClassicalTautologies ℕ := by
    intro v
    simp only [φ, WFormula.evalBool_imp, WFormula.evalBool_and, WFormula.evalBool_var]
    cases v 0 <;> cases v 1 <;> rfl
  have hNotBool : ¬ ModelsMatrix Bool φ := by
    intro hMod
    let v : ℕ → Bool := fun n ↦ decide (n = 0)
    let μ : WFormula ℕ → Bool := fun ψ ↦ decide (ψ = (WFormula.var 0).imp (WFormula.var 1))
    have hTop : evalMu v μ φ = (⊤ : Bool) := hMod v μ
    have hv0 : evalMu v μ (WFormula.var 0) = true := by simp [v]
    have hv1 : evalMu v μ (WFormula.var 1) = false := by simp [v]
    have hImp01 : evalMu v μ ((WFormula.var 0).imp (WFormula.var 1)) = true := by
      rw [evalMu_imp_of_not_le (by simp [hv0, hv1])]
      simp [μ]
    have hAnt :
        evalMu v μ ((WFormula.var 0).and ((WFormula.var 0).imp (WFormula.var 1))) = true := by
      simp [hv0, hImp01]
    have hFalse : evalMu v μ φ = false := by
      rw [show φ = ((WFormula.var 0).and ((WFormula.var 0).imp (WFormula.var 1))).imp
        (WFormula.var 1) from rfl, evalMu_imp_of_not_le (by simp [hAnt, hv1])]
      simp [μ]
    rw [hFalse] at hTop
    cases hTop
  exact ⟨hCl, hNotBool, fun hW ↦ hNotBool (modelsMatrix_bool_of_mem_logicW hW)⟩

/-- Distinct variables `0` and `1` have distinct equivalence classes in `WQuot ℕ`. -/
theorem wClass_var_zero_ne_var_one :
    wClass (WFormula.var (0 : ℕ)) ≠ wClass (WFormula.var 1) := by
  intro hEq
  exact var_imp_var_notMem_logicW (by decide : (0 : ℕ) ≠ 1)
    ((wClass_le_iff (WFormula.var 0) (WFormula.var 1)).mp hEq.le)

/-- The equivalence class `[var 0]` is strictly below `⊤` in `WQuot ℕ`. -/
theorem wClass_var_zero_lt_top : wClass (WFormula.var (0 : ℕ)) < ⊤ :=
  lt_top_iff_ne_top.mpr fun hTop ↦
    var_notMem_logicW (0 : ℕ) ((wClass_eq_top_iff (WFormula.var 0)).mp hTop)

/-- `WQuot ℕ` is nontrivial (contains at least two distinct elements). -/
theorem nontrivial_wQuot_nat : Nontrivial (WQuot ℕ) :=
  ⟨⟨wClass (WFormula.var 0), wClass (WFormula.var 1), wClass_var_zero_ne_var_one⟩⟩

/-- Every theorem of `logicW` is valid on the canonical quotient matrix `WQuot ℕ`. -/
theorem modelsMatrix_wQuot_of_mem_logicW {α : Type u} {φ : WFormula α}
    (hφ : φ ∈ (logicW : Set (WFormula α))) : ModelsMatrix (WQuot ℕ) φ :=
  modelsClassW_of_mem_logicW hφ (WQuot ℕ)

/-- Atomic variables are refuted in the canonical quotient matrix `WQuot ℕ`. -/
theorem not_modelsMatrix_wQuot_var (n : ℕ) : ¬ ModelsMatrix (WQuot ℕ) (WFormula.var n) := by
  intro hMod
  have hTop : evalMu (fun _ : ℕ ↦ wClass (WFormula.var (0 : ℕ))) (fun _ ↦ ⊤)
      (WFormula.var n) = (⊤ : WQuot ℕ) :=
    hMod (fun _ ↦ wClass (WFormula.var 0)) (fun _ ↦ ⊤)
  rw [evalMu_var] at hTop
  exact wClass_var_zero_lt_top.ne hTop

end ConcreteInstantiations

end Papers.arxiv_2607_15664
