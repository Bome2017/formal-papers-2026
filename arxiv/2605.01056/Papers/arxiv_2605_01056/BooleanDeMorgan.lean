module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.Kernels
public import PaperLib.Logic.Propositional.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# De Morgan Boolean-ODE Translation, Parallel Regulation, and Invariant Boxes

Formalizes the recursive Boolean-to-logistic De Morgan translation `Φ` on canonical
`PropositionalLogic.PropFormula`, multi-gene ODE systems, the product-of-logistics system
`parallelRegField` with pairwise thresholds, global `C^∞` Lipschitz flow existence via
`TauCeti.flowOfLipschitz`, asymptotic convergence for `.bot`/`.top` rules, and the compact
forward-invariant boxes `[0, κᵢ / γᵢ]` and `∏ᵢ [0, max{x₀ᵢ, κᵢ / γᵢ}]` from Sections 2 and 4
(`sec:prelim`, `eq:ode_0`, `eq:multi_gene_system`, `eq:demorgan_0`, `prop:apriori`) of
`arXiv:2605.01056v2`.

## Main declarations

- `regNegLit`, `propNoConsts`, `deMorganEval`, `deMorganPhi`, `deMorganLip`: negative literal and
  constant-free formula helpers, recursive De Morgan evaluation, continuous logistic translation,
  and explicit global Lipschitz constant on `PropositionalLogic.PropFormula`.
- `parallelRegProd`, `multiGeneField`, `multiGeneLip`, `multiGeneFlow`: parallel regulation
  product, multi-gene ODE vector field, global Lipschitz/smoothness theorems, and global flow.
- `multiGene_coord_le_sharp_ceiling`, `multiGene_coord_box_invariant`,
  `multiGene_coord_tendsto_zero_of_bot`, `multiGene_coord_tendsto_cap_of_top`,
  `multiGeneFlow_le_sharp_ceiling`, `multiGeneFlow_box_invariant`,
  `multiGeneFlow_max_box_invariant`: sharp global ceiling, constant-rule limits, and forward
  invariance of `[0, κᵢ / γᵢ]` and `∏ᵢ [0, max{x₀ᵢ, κᵢ / γᵢ}]`.
- `parallelRegField`, `parallelRegLip`, `parallelRegLip_coe_eq_sup`,
  `lipschitzWith_parallelRegField`, `contDiff_parallelRegField`, `parallelRegFlow`,
  `parallelRegFlow_le_sharp_ceiling`, `parallelRegFlow_box_invariant`,
  `parallelRegFlow_max_box_invariant`: product-of-logistics system (`eq:multi_gene_system`),
  explicit global Lipschitz constant, global `C^∞` flow, and compact invariant box `B'`.

## Source correspondence

- `paper2.tex`: `sec:prelim`, `eq:ode_0`,
  `eq:multi_gene_system`, `eq:demorgan_0`, `subsec:protocol`, `prop:apriori`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function PropositionalLogic Real Set
open scoped NNReal Topology ContDiff

/-! ### 1. Boolean Regulatory Formula Helpers and Recursive De Morgan Translation -/

/-- Negative literal `¬ v` represented in `PropositionalLogic.PropFormula`. -/
def regNegLit {V : Type*} (v : V) : PropFormula V := .neg (.var v)

/-- Indicator for formulas built solely from literals and connectives (no `.top` or `.bot`). -/
def propNoConsts {V : Type*} : PropFormula V → Bool
  | .bot => false | .top => false | .var _ => true
  | .neg φ => propNoConsts φ
  | .and φ ψ => propNoConsts φ && propNoConsts ψ | .or φ ψ => propNoConsts φ && propNoConsts ψ

theorem regNegLit_def {V : Type*} (v : V) : regNegLit v = .neg (.var v) := by rfl

@[simp] theorem eval_regNegLit {V : Type*} (b : V → Bool) (v : V) :
    eval b (regNegLit v) = !(b v) := by rfl

@[simp] theorem propNoConsts_bot {V : Type*} : propNoConsts (.bot : PropFormula V) = false := by
  rfl
@[simp] theorem propNoConsts_top {V : Type*} : propNoConsts (.top : PropFormula V) = false := by
  rfl
@[simp] theorem propNoConsts_var {V : Type*} (v : V) : propNoConsts (.var v) = true := by rfl
@[simp] theorem propNoConsts_neg {V : Type*} (φ : PropFormula V) :
    propNoConsts (.neg φ) = propNoConsts φ := by rfl
@[simp] theorem propNoConsts_and {V : Type*} (φ ψ : PropFormula V) :
    propNoConsts (.and φ ψ) = (propNoConsts φ && propNoConsts ψ) := by rfl
@[simp] theorem propNoConsts_or {V : Type*} (φ ψ : PropFormula V) :
    propNoConsts (.or φ ψ) = (propNoConsts φ && propNoConsts ψ) := by rfl

theorem eval_conjList_eq_all {V : Type*} (b : V → Bool) (cs : List (PropFormula V)) :
    eval b (conjList cs) = cs.all (eval b) := by
  induction cs with
  | nil => simp [conjList_nil]
  | cons _ _ ih => simp [conjList_cons, ih]

theorem eval_disjList_eq_any {V : Type*} (b : V → Bool) (cs : List (PropFormula V)) :
    eval b (disjList cs) = cs.any (eval b) := by
  induction cs with
  | nil => simp [disjList_nil]
  | cons _ _ ih => simp [disjList_cons, ih]

/-- Recursive De Morgan evaluation of a propositional formula given literal values `p : V → ℝ`. -/
noncomputable def deMorganEval {V : Type*} (p : V → ℝ) : PropFormula V → ℝ
  | .bot => 0 | .top => 1 | .var j => p j
  | .neg φ => 1 - deMorganEval p φ
  | .and φ ψ => deMorganEval p φ * deMorganEval p ψ
  | .or φ ψ => 1 - (1 - deMorganEval p φ) * (1 - deMorganEval p ψ)

theorem deMorganEval_def {V : Type*} (p : V → ℝ) (φ : PropFormula V) :
    deMorganEval p φ = match φ with
      | .bot => 0 | .top => 1 | .var j => p j
      | .neg ψ => 1 - deMorganEval p ψ
      | .and ψ χ => deMorganEval p ψ * deMorganEval p χ
      | .or ψ χ => 1 - (1 - deMorganEval p ψ) * (1 - deMorganEval p χ) := by
  cases φ <;> rfl

@[simp] theorem deMorganEval_bot {V : Type*} (p : V → ℝ) : deMorganEval p .bot = 0 := by rfl
@[simp] theorem deMorganEval_top {V : Type*} (p : V → ℝ) : deMorganEval p .top = 1 := by rfl
@[simp] theorem deMorganEval_var {V : Type*} (p : V → ℝ) (j : V) :
    deMorganEval p (.var j) = p j := by rfl
@[simp] theorem deMorganEval_neg {V : Type*} (p : V → ℝ) (φ : PropFormula V) :
    deMorganEval p (.neg φ) = 1 - deMorganEval p φ := by rfl
@[simp] theorem deMorganEval_and {V : Type*} (p : V → ℝ) (φ ψ : PropFormula V) :
    deMorganEval p (.and φ ψ) = deMorganEval p φ * deMorganEval p ψ := by rfl
@[simp] theorem deMorganEval_or {V : Type*} (p : V → ℝ) (φ ψ : PropFormula V) :
    deMorganEval p (.or φ ψ) = 1 - (1 - deMorganEval p φ) * (1 - deMorganEval p ψ) := by rfl

/-- Crisp `{0, 1}` Boolean consistency: `deMorganEval` matches `PropositionalLogic.eval`. -/
theorem deMorganEval_eq_eval_of_bool {V : Type*} (b : V → Bool) {p : V → ℝ}
    (hp : ∀ j, p j = if b j then (1 : ℝ) else 0) (φ : PropFormula V) :
    deMorganEval p φ = if eval b φ then (1 : ℝ) else 0 := by
  induction φ with
  | var j => cases h : b j <;> simp [hp j, h]
  | top => rfl
  | bot => rfl
  | neg φ ih => cases h : eval b φ <;> simp [ih, h]
  | and φ ψ ihφ ihψ =>
    cases h1 : eval b φ <;> cases h2 : eval b ψ <;> simp [ihφ, ihψ, h1, h2]
  | or φ ψ ihφ ihψ =>
    cases h1 : eval b φ <;> cases h2 : eval b ψ <;> simp [ihφ, ihψ, h1, h2]

theorem deMorganEval_eq_eval_of_mem_zero_one {V : Type*} {p : V → ℝ}
    (hp : ∀ j, p j = 0 ∨ p j = 1) :
    ∃ b : V → Bool, (∀ j, p j = if b j then (1 : ℝ) else 0) ∧
      ∀ φ : PropFormula V, deMorganEval p φ = if eval b φ then (1 : ℝ) else 0 := by
  classical
  refine ⟨fun j ↦ decide (p j = 1), fun j ↦ ?_, fun φ ↦ deMorganEval_eq_eval_of_bool _ ?_ φ⟩
  · rcases hp j with hj | hj <;> simp [hj]
  · intro j; rcases hp j with hj | hj <;> simp [hj]

private lemma mul_mem_Icc_unit {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith [hb.2])⟩

private lemma mul_mem_Ioo_unit {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : a * b ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2.le hb.1.le).trans_lt (by linarith [hb.2])⟩

/-- Unit-interval containment `deMorganEval p φ ∈ [0, 1]` whenever `p j ∈ [0, 1]` for all `j`. -/
theorem deMorganEval_mem_Icc {V : Type*} {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (φ : PropFormula V) : deMorganEval p φ ∈ Set.Icc (0 : ℝ) 1 := by
  induction φ with
  | var j => exact hp j
  | top => exact ⟨zero_le_one, le_rfl⟩
  | bot => exact ⟨le_rfl, zero_le_one⟩
  | neg _ ih => exact ⟨sub_nonneg.mpr ih.2, sub_le_self 1 ih.1⟩
  | and _ _ ihφ ihψ => exact mul_mem_Icc_unit ihφ ihψ
  | or _ _ ihφ ihψ =>
    have hm := mul_mem_Icc_unit ⟨sub_nonneg.mpr ihφ.2, sub_le_self 1 ihφ.1⟩
      ⟨sub_nonneg.mpr ihψ.2, sub_le_self 1 ihψ.1⟩
    exact ⟨sub_nonneg.mpr hm.2, sub_le_self 1 hm.1⟩

/-- Continuous logistic De Morgan translation `Φ` of a propositional regulatory formula. -/
noncomputable def deMorganPhi {V : Type*} (θ lam : V → ℝ) (φ : PropFormula V) (x : V → ℝ) : ℝ :=
  deMorganEval (fun j ↦ logisticPos (θ j) (lam j) (x j)) φ

theorem deMorganPhi_def {V : Type*} (θ lam : V → ℝ) (φ : PropFormula V) (x : V → ℝ) :
    deMorganPhi θ lam φ x = deMorganEval (fun j ↦ logisticPos (θ j) (lam j) (x j)) φ := by rfl
@[simp] theorem deMorganPhi_bot {V : Type*} (θ lam : V → ℝ) (x : V → ℝ) :
    deMorganPhi θ lam .bot x = 0 := by rfl
@[simp] theorem deMorganPhi_top {V : Type*} (θ lam : V → ℝ) (x : V → ℝ) :
    deMorganPhi θ lam .top x = 1 := by rfl
@[simp] theorem deMorganPhi_var {V : Type*} (θ lam : V → ℝ) (j : V) (x : V → ℝ) :
    deMorganPhi θ lam (.var j) x = logisticPos (θ j) (lam j) (x j) := by rfl
@[simp] theorem deMorganPhi_neg {V : Type*} (θ lam : V → ℝ) (φ : PropFormula V) (x : V → ℝ) :
    deMorganPhi θ lam (.neg φ) x = 1 - deMorganPhi θ lam φ x := by rfl
@[simp] theorem deMorganPhi_and {V : Type*} (θ lam : V → ℝ) (φ ψ : PropFormula V) (x : V → ℝ) :
    deMorganPhi θ lam (.and φ ψ) x = deMorganPhi θ lam φ x * deMorganPhi θ lam ψ x := by rfl
@[simp] theorem deMorganPhi_or {V : Type*} (θ lam : V → ℝ) (φ ψ : PropFormula V) (x : V → ℝ) :
    deMorganPhi θ lam (.or φ ψ) x =
      1 - (1 - deMorganPhi θ lam φ x) * (1 - deMorganPhi θ lam ψ x) := by rfl

/-- Decreasing-logistic identity for negated literal variables:
`deMorganPhi θ lam (regNegLit j) x = logisticNeg (θ j) (lam j) (x j)`. -/
theorem deMorganPhi_regNegLit {V : Type*} (θ lam : V → ℝ) (j : V) (x : V → ℝ) :
    deMorganPhi θ lam (regNegLit j) x = logisticNeg (θ j) (lam j) (x j) := by
  rw [regNegLit_def, deMorganPhi_neg, deMorganPhi_var, logisticNeg_eq_one_sub]

/-- Unit-interval containment `deMorganPhi θ lam φ x ∈ [0, 1]` for all formulas and states. -/
theorem deMorganPhi_mem_Icc {V : Type*} (θ lam : V → ℝ) (φ : PropFormula V) (x : V → ℝ) :
    deMorganPhi θ lam φ x ∈ Set.Icc (0 : ℝ) 1 :=
  deMorganEval_mem_Icc
    (fun j ↦ ⟨logisticPos_nonneg (θ j) (lam j) (x j), logisticPos_le_one (θ j) (lam j) (x j)⟩)
    φ

theorem deMorganPhi_nonneg {V : Type*} (θ lam : V → ℝ) (φ : PropFormula V) (x : V → ℝ) :
    0 ≤ deMorganPhi θ lam φ x := (deMorganPhi_mem_Icc θ lam φ x).1
theorem deMorganPhi_le_one {V : Type*} (θ lam : V → ℝ) (φ : PropFormula V) (x : V → ℝ) :
    deMorganPhi θ lam φ x ≤ 1 := (deMorganPhi_mem_Icc θ lam φ x).2

theorem deMorganPhi_mem_Ioo_of_propNoConsts {V : Type*} (θ lam : V → ℝ) {φ : PropFormula V}
    (hφ : propNoConsts φ = true) (x : V → ℝ) : deMorganPhi θ lam φ x ∈ Set.Ioo (0 : ℝ) 1 := by
  induction φ with
  | var j => exact ⟨logisticPos_pos _ _ _, logisticPos_lt_one _ _ _⟩
  | top => simp at hφ
  | bot => simp at hφ
  | neg _ ih => have h := ih hφ; exact ⟨sub_pos.mpr h.2, sub_lt_self 1 h.1⟩
  | and _ _ ihφ ihψ =>
    simp only [propNoConsts_and, Bool.and_eq_true] at hφ
    exact mul_mem_Ioo_unit (ihφ hφ.1) (ihψ hφ.2)
  | or _ _ ihφ ihψ =>
    simp only [propNoConsts_or, Bool.and_eq_true] at hφ
    have h1 := ihφ hφ.1; have h2 := ihψ hφ.2
    have hm := mul_mem_Ioo_unit ⟨sub_pos.mpr h1.2, sub_lt_self 1 h1.1⟩
      ⟨sub_pos.mpr h2.2, sub_lt_self 1 h2.1⟩
    exact ⟨sub_pos.mpr hm.2, sub_lt_self 1 hm.1⟩

/-- General conjunction product and recursive De Morgan disjunction product formulas. -/
theorem deMorganPhi_conjList {V : Type*} (θ lam : V → ℝ) (cs : List (PropFormula V))
    (x : V → ℝ) :
    deMorganPhi θ lam (conjList cs) x = (cs.map fun C ↦ deMorganPhi θ lam C x).prod := by
  induction cs with
  | nil => simp [conjList_nil]
  | cons _ _ ih => simp [conjList_cons, ih]

theorem deMorganPhi_disjList {V : Type*} (θ lam : V → ℝ) (cs : List (PropFormula V))
    (x : V → ℝ) :
    deMorganPhi θ lam (disjList cs) x =
      1 - (cs.map fun C ↦ 1 - deMorganPhi θ lam C x).prod := by
  induction cs with
  | nil => simp [disjList_nil]
  | cons _ _ ih =>
    simp only [disjList_cons, deMorganPhi_or, ih, List.map_cons, List.prod_cons]; ring

/-- Two-input disjunction in decreasing-logistic product form and polynomial interpolation form. -/
theorem deMorganPhi_or_var_eq_one_sub_neg {V : Type*} (θ lam : V → ℝ) (i j : V) (x : V → ℝ) :
    deMorganPhi θ lam (.or (.var i) (.var j)) x =
      1 - logisticNeg (θ i) (lam i) (x i) * logisticNeg (θ j) (lam j) (x j) := by
  simp [logisticNeg_eq_one_sub]

theorem deMorganPhi_or_var_poly {V : Type*} (θ lam : V → ℝ) (i j : V) (x : V → ℝ) :
    deMorganPhi θ lam (.or (.var i) (.var j)) x =
      logisticPos (θ i) (lam i) (x i) + logisticPos (θ j) (lam j) (x j) -
        logisticPos (θ i) (lam i) (x i) * logisticPos (θ j) (lam j) (x j) := by
  simp only [deMorganPhi_or, deMorganPhi_var]; ring

/-- Contrast with naive additive disjunction: summing `m ≥ 2` active positive literals exceeds `1`,
whereas De Morgan `disjList` stays in `[0, 1]`. -/
theorem additive_or_var_gt_one {m : ℕ} (hm : 2 ≤ m) {θ lam x : Fin m → ℝ}
    (hlam : ∀ k, 0 < lam k) (hx : ∀ k, θ k < x k) :
    1 < (∑ k : Fin m, deMorganPhi θ lam (.var k) x) ∧
      deMorganPhi θ lam (disjList (List.ofFn fun k : Fin m ↦ .var k)) x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, deMorganPhi_mem_Icc θ lam _ x⟩
  have hhalf : ∀ k : Fin m, (2⁻¹ : ℝ) < deMorganPhi θ lam (.var k) x := fun k ↦ by
    rw [deMorganPhi_var, ← logisticPos_at_threshold (θ k) (lam k)]
    exact logisticPos_strictMono (hlam k) (hx k)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hhalf k
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ ∑ _k : Fin m, (2⁻¹ : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  exact hm2.trans_lt hsum

theorem additive_or_top_gt_one {m : ℕ} (hm : 2 ≤ m) (θ lam x : Fin m → ℝ)
    {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    (∑ _k : Fin m, deMorganPhi θ lam .top x = (m : ℝ)) ∧
      (1 : ℝ) < (m : ℝ) ∧ κ / γ < ((m : ℝ) * κ) / γ ∧
      deMorganPhi θ lam (disjList (List.replicate m .top)) x ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ⟨by simp, by linarith, div_lt_div_of_pos_right (by nlinarith) hγ,
    deMorganPhi_mem_Icc θ lam _ x⟩

/-! ### 2. Multi-Gene Logistic ODE System, Parallel Regulation, and Invariant Box -/

/-- Parallel transcriptional regulation product over activator set `act` and repressor set `rep`. -/
noncomputable def parallelRegProd {V : Type*} (act rep : Finset V) (θ lam x : V → ℝ) : ℝ :=
  (∏ j ∈ act, logisticPos (θ j) (lam j) (x j)) * (∏ k ∈ rep, logisticNeg (θ k) (lam k) (x k))

theorem parallelRegProd_def {V : Type*} (act rep : Finset V) (θ lam x : V → ℝ) :
    parallelRegProd act rep θ lam x =
      (∏ j ∈ act, logisticPos (θ j) (lam j) (x j)) *
        (∏ k ∈ rep, logisticNeg (θ k) (lam k) (x k)) := by rfl

private lemma prod_map_toList {V : Type*} (s : Finset V) (f : V → ℝ) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Multiset.coe_toList s.val]; simp [Finset.toList]

private lemma list_prod_mem_Icc {l : List ℝ} (hl : ∀ a ∈ l, a ∈ Set.Icc (0 : ℝ) 1) :
    l.prod ∈ Set.Icc (0 : ℝ) 1 := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    rw [List.prod_cons]
    exact mul_mem_Icc_unit (hl a (by simp)) (ih fun b hb ↦ hl b (by simp [hb]))

theorem parallelRegProd_mem_Icc {V : Type*} (act rep : Finset V) (θ lam x : V → ℝ) :
    parallelRegProd act rep θ lam x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [parallelRegProd_def, ← prod_map_toList, ← prod_map_toList]
  refine mul_mem_Icc_unit (list_prod_mem_Icc fun _ h ↦ ?_) (list_prod_mem_Icc fun _ h ↦ ?_)
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    exact ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩
  · rcases List.mem_map.mp h with ⟨k, _, rfl⟩
    exact ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩

theorem parallelRegProd_eq_deMorganPhi {V : Type*} (act rep : Finset V) (θ lam x : V → ℝ) :
    parallelRegProd act rep θ lam x =
      deMorganPhi θ lam
        (.and (conjList (act.toList.map .var)) (conjList (rep.toList.map regNegLit))) x := by
  rw [parallelRegProd_def, deMorganPhi_and, deMorganPhi_conjList, deMorganPhi_conjList,
    List.map_map, List.map_map, ← prod_map_toList, ← prod_map_toList]
  simp [Function.comp_def, deMorganPhi_var, deMorganPhi_regNegLit]

/-- Multi-gene logistic ODE vector field `F(x)_i = κ_i * Φ_i(x) - γ_i * x_i`. -/
noncomputable def multiGeneField {V : Type*} (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) (x : V → ℝ) : V → ℝ :=
  fun i ↦ κ i * deMorganPhi θ lam (rules i) x - γ i * x i

theorem multiGeneField_def {V : Type*} (κ γ θ lam : V → ℝ) (rules : V → PropFormula V) :
    multiGeneField κ γ θ lam rules =
      fun x i ↦ κ i * deMorganPhi θ lam (rules i) x - γ i * x i := by rfl
@[simp] theorem multiGeneField_apply {V : Type*} (κ γ θ lam : V → ℝ) (rules : V → PropFormula V)
    (x : V → ℝ) (i : V) :
    multiGeneField κ γ θ lam rules x i = κ i * deMorganPhi θ lam (rules i) x - γ i * x i := by rfl

/-- Explicit global Lipschitz constant for `deMorganPhi θ lam φ`. -/
noncomputable def deMorganLip {V : Type*} (lam : V → ℝ) : PropFormula V → ℝ≥0
  | .bot => 0 | .top => 0 | .var j => ‖lam j‖₊ / 4
  | .neg φ => deMorganLip lam φ
  | .and φ ψ => deMorganLip lam φ + deMorganLip lam ψ
  | .or φ ψ => deMorganLip lam φ + deMorganLip lam ψ

private lemma dist_one_sub_eq (a b : ℝ) : dist (1 - a) (1 - b) = dist a b := by
  rw [Real.dist_eq, Real.dist_eq, show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]

private lemma lipschitzWith_one_sub {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K fun x ↦ 1 - f x :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_one_sub_eq]; exact hf.dist_le_mul x y

private lemma lipschitzWith_mul_unit {E : Type*} [PseudoMetricSpace E] {Kf Kg : ℝ≥0}
    {f g : E → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith (Kf + Kg) fun x ↦ f x * g x := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  have h1 : |(f x - f y) * g x| ≤ |f x - f y| := by
    rw [abs_mul, abs_of_nonneg (hg01 x).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hg01 x).2
  have h2 : |f y * (g x - g y)| ≤ |g x - g y| := by
    rw [abs_mul, abs_of_nonneg (hf01 y).1]; exact mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2
  have hd : dist (f x) (f y) + dist (g x) (g y) ≤ ((Kf + Kg : ℝ≥0) : ℝ) * dist x y := by
    have hsum := add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)
    push_cast; linarith
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
    (by simpa [Real.dist_eq] using hd)

/-- Global `deMorganLip lam φ`-Lipschitz continuity and `C^∞` smoothness of `deMorganPhi`. -/
theorem lipschitzWith_deMorganPhi {V : Type*} [Fintype V] (θ lam : V → ℝ) (φ : PropFormula V) :
    LipschitzWith (deMorganLip lam φ) (deMorganPhi θ lam φ) := by
  induction φ with
  | var j =>
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [deMorganPhi_var, deMorganLip] using
      ((lipschitzWith_logisticPos (θ j) (lam j)).dist_le_mul (x j) (y j)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (NNReal.coe_nonneg _))
  | top => simp [deMorganLip]
  | bot => simp [deMorganLip]
  | neg _ ih => exact lipschitzWith_one_sub ih
  | and φ ψ ihφ ihψ =>
    exact lipschitzWith_mul_unit ihφ ihψ
      (deMorganPhi_mem_Icc θ lam φ) (deMorganPhi_mem_Icc θ lam ψ)
  | or φ ψ ihφ ihψ =>
    have h1 : ∀ x, 1 - deMorganPhi θ lam φ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨sub_nonneg.mpr (deMorganPhi_le_one _ _ _ _), sub_le_self 1 (deMorganPhi_nonneg _ _ _ _)⟩
    have h2 : ∀ x, 1 - deMorganPhi θ lam ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨sub_nonneg.mpr (deMorganPhi_le_one _ _ _ _), sub_le_self 1 (deMorganPhi_nonneg _ _ _ _)⟩
    exact lipschitzWith_one_sub (lipschitzWith_mul_unit (lipschitzWith_one_sub ihφ)
      (lipschitzWith_one_sub ihψ) h1 h2)

theorem contDiff_deMorganPhi {V : Type*} [Fintype V] (θ lam : V → ℝ) (φ : PropFormula V)
    {m : WithTop ℕ∞} : ContDiff ℝ m (deMorganPhi θ lam φ) := by
  induction φ with
  | var j =>
    exact (contDiff_logisticPos (θ j) (lam j)).comp (contDiff_apply ℝ (fun _ : V ↦ ℝ) j)
  | top =>
    rw [show deMorganPhi θ lam .top = fun _ ↦ 1 by ext; simp]; exact contDiff_const
  | bot =>
    rw [show deMorganPhi θ lam .bot = fun _ ↦ 0 by ext; simp]; exact contDiff_const
  | neg _ ih => exact contDiff_const.sub ih
  | and _ _ ihφ ihψ => exact ihφ.mul ihψ
  | or _ _ ihφ ihψ =>
    exact contDiff_const.sub ((contDiff_const.sub ihφ).mul (contDiff_const.sub ihψ))

/-- Explicit global Lipschitz constant for `multiGeneField`. -/
noncomputable def multiGeneLip {V : Type*} [Fintype V] (κ γ lam : V → ℝ)
    (rules : V → PropFormula V) : ℝ≥0 :=
  Finset.univ.sup fun i ↦ ‖κ i‖₊ * deMorganLip lam (rules i) + ‖γ i‖₊

theorem multiGeneLip_def {V : Type*} [Fintype V] (κ γ lam : V → ℝ) (rules : V → PropFormula V) :
    multiGeneLip κ γ lam rules =
      Finset.univ.sup fun i ↦ ‖κ i‖₊ * deMorganLip lam (rules i) + ‖γ i‖₊ := by rfl

theorem lipschitzWith_multiGeneField {V : Type*} [Fintype V] (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) :
    LipschitzWith (multiGeneLip κ γ lam rules) (multiGeneField κ γ θ lam rules) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro i; simp only [multiGeneField_apply]
  have h1 := (lipschitzWith_deMorganPhi θ lam (rules i)).dist_le_mul x y
  have h2 := dist_le_pi_dist x y i
  have hle : (‖κ i‖₊ * deMorganLip lam (rules i) + ‖γ i‖₊ : ℝ) ≤
      multiGeneLip κ γ lam rules := NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦ ‖κ j‖₊ * deMorganLip lam (rules j) + ‖γ j‖₊) (Finset.mem_univ i))
  have hdist : dist (κ i * deMorganPhi θ lam (rules i) x - γ i * x i)
      (κ i * deMorganPhi θ lam (rules i) y - γ i * y i) ≤
      (|κ i| * (deMorganLip lam (rules i) : ℝ) + |γ i|) * dist x y := by
    rw [Real.dist_eq, show (κ i * deMorganPhi θ lam (rules i) x - γ i * x i) -
        (κ i * deMorganPhi θ lam (rules i) y - γ i * y i) =
        κ i * (deMorganPhi θ lam (rules i) x - deMorganPhi θ lam (rules i) y) -
        γ i * (x i - y i) by ring]
    have habs : |κ i * (deMorganPhi θ lam (rules i) x - deMorganPhi θ lam (rules i) y) -
        γ i * (x i - y i)| ≤
        |κ i| * dist (deMorganPhi θ lam (rules i) x) (deMorganPhi θ lam (rules i) y) +
        |γ i| * dist (x i) (y i) := by
      simpa only [abs_mul, Real.dist_eq] using
        abs_sub (κ i * (deMorganPhi θ lam (rules i) x - deMorganPhi θ lam (rules i) y))
          (γ i * (x i - y i))
    exact habs.trans (by nlinarith [abs_nonneg (κ i), abs_nonneg (γ i)])
  have hcoe : (‖κ i‖₊ * deMorganLip lam (rules i) + ‖γ i‖₊ : ℝ) =
      |κ i| * (deMorganLip lam (rules i) : ℝ) + |γ i| := by
    rw [coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hdist.trans (mul_le_mul_of_nonneg_right (hcoe ▸ hle) dist_nonneg)

theorem contDiff_multiGeneField {V : Type*} [Fintype V] (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) {m : WithTop ℕ∞} :
    ContDiff ℝ m (multiGeneField κ γ θ lam rules) := by
  rw [contDiff_pi]; intro i
  exact (contDiff_const.mul (contDiff_deMorganPhi θ lam (rules i))).sub
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : V ↦ ℝ) i))

/-- Global flow of the multi-gene logistic ODE system via `TauCeti.flowOfLipschitz`. -/
noncomputable def multiGeneFlow {V : Type*} [Fintype V] (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) : Flow ℝ (V → ℝ) :=
  TauCeti.flowOfLipschitz (multiGeneField κ γ θ lam rules)
    (lipschitzWith_multiGeneField κ γ θ lam rules)

theorem multiGeneFlow_def {V : Type*} [Fintype V] (κ γ θ lam : V → ℝ) (rules : V → PropFormula V) :
    multiGeneFlow κ γ θ lam rules =
      TauCeti.flowOfLipschitz (multiGeneField κ γ θ lam rules)
        (lipschitzWith_multiGeneField κ γ θ lam rules) := by rfl

theorem hasDerivAt_multiGeneFlow {V : Type*} [Fintype V] (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ multiGeneFlow κ γ θ lam rules s x₀)
      (multiGeneField κ γ θ lam rules (multiGeneFlow κ γ θ lam rules t x₀)) t := by
  rw [multiGeneFlow_def]; exact TauCeti.hasDerivAt_flowOfLipschitz _ x₀ t

theorem hasDerivAt_multiGeneFlow_coord {V : Type*} [Fintype V] (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) (x₀ : V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ multiGeneFlow κ γ θ lam rules s x₀ i)
      (κ i * deMorganPhi θ lam (rules i) (multiGeneFlow κ γ θ lam rules t x₀) -
        γ i * multiGeneFlow κ γ θ lam rules t x₀ i) t := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt
    (x := multiGeneFlow κ γ θ lam rules t x₀)
  simpa [Function.comp_def, multiGeneField_apply] using
    hproj.comp_hasDerivAt t (hasDerivAt_multiGeneFlow κ γ θ lam rules x₀ t)

theorem eq_multiGeneFlow_of_hasDerivAt {V : Type*} [Fintype V] {κ γ θ lam : V → ℝ}
    {rules : V → PropFormula V} {x : ℝ → V → ℝ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t) (t : ℝ) :
    x t = multiGeneFlow κ γ θ lam rules t (x 0) := by
  rw [multiGeneFlow_def]
  refine TauCeti.eq_flowOfLipschitz (lipschitzWith_multiGeneField κ γ θ lam rules) (fun s ↦ ?_) t
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.mpr fun i ↦ (hx s i).hasFDerivAt using 1
  ext i; simp [multiGeneField_apply]

theorem contDiff_multiGeneFlow {V : Type*} [Fintype V] (n : ℕ) (κ γ θ lam : V → ℝ)
    (rules : V → PropFormula V) :
    ContDiff ℝ (n + 1) (Function.uncurry (multiGeneFlow κ γ θ lam rules)) := by
  rw [multiGeneFlow_def]
  exact TauCeti.contDiff_flowOfLipschitz n (multiGeneField κ γ θ lam rules)
    (lipschitzWith_multiGeneField κ γ θ lam rules) (contDiff_multiGeneField κ γ θ lam rules)

private lemma hasDerivAt_sub_mul_exp {f : ℝ → ℝ} {f' γ c s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u ↦ (f u - c) * Real.exp (γ * u))
      ((f' + γ * (f s - c)) * Real.exp (γ * s)) s := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (γ * u)) (γ * Real.exp (γ * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
  convert (hf.sub_const c).mul hexp using 1; ring

section MultiGeneCoord

variable {V : Type*} {κ γ θ lam : V → ℝ} {rules : V → PropFormula V} {x : ℝ → V → ℝ} {i : V}

/-- Exponential lower bound and forward non-negativity for global coordinate solutions. -/
theorem multiGene_coord_ge_exp (hκ : 0 ≤ κ i)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t)
    {t : ℝ} (ht : 0 ≤ t) : x 0 i * Real.exp (-γ i * t) ≤ x t i := by
  have hle : ∀ s ∈ Set.Ici (0 : ℝ),
      -(κ i * deMorganPhi θ lam (rules i) (x s) - γ i * x s i) ≤ -γ i * (-x s i) := fun s _ ↦ by
    linarith [mul_nonneg hκ (deMorganPhi_nonneg θ lam (rules i) (x s))]
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s _ ↦ (hx s).neg.continuousAt.continuousWithinAt)
    (fun s _ ↦ (hx s).neg.hasDerivWithinAt) hle ht

theorem multiGene_coord_nonneg (hκ : 0 ≤ κ i) (hx0 : 0 ≤ x 0 i)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t i :=
  (mul_nonneg hx0 (Real.exp_pos _).le).trans (multiGene_coord_ge_exp hκ hx ht)

theorem multiGene_coord_pos_of_phi_pos (hκ : 0 < κ i) (hx0 : 0 ≤ x 0 i)
    (hphi : ∀ s, 0 < deMorganPhi θ lam (rules i) (x s))
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t)
    {t : ℝ} (ht : 0 < t) : 0 < x t i := by
  let g : ℝ → ℝ := fun s ↦ (x s i - 0) * Real.exp (γ i * s)
  let g' : ℝ → ℝ := fun s ↦ κ i * deMorganPhi θ lam (rules i) (x s) * Real.exp (γ i * s)
  have hgd : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
    convert hasDerivAt_sub_mul_exp (c := 0) (hx s) using 1; simp [g']
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
    (fun s _ ↦ (hgd s).continuousAt.continuousWithinAt) (fun s _ ↦ hgd s)
  have hgp : 0 < g' c := mul_pos (mul_pos hκ (hphi c)) (Real.exp_pos _)
  have hgt : g 0 < g t := by
    linarith [(div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp (hslope ▸ hgp)]
  have hg0 : 0 ≤ g 0 := by simpa [g] using hx0
  simpa using (mul_pos_iff_of_pos_right (Real.exp_pos (γ i * t))).mp (hg0.trans_lt hgt)

/-- Universal affine exponential ceiling via ODE comparison. -/
theorem multiGene_coord_le_affine_exp (hκ : 0 ≤ κ i) (hγ : 0 < γ i)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t i ≤ κ i / γ i + (x 0 i - κ i / γ i) * Real.exp (-γ i * t) := by
  have hle : ∀ s ∈ Set.Ici (0 : ℝ),
      κ i * deMorganPhi θ lam (rules i) (x s) - γ i * x s i ≤ -γ i * x s i + κ i := fun s _ ↦ by
    linarith [mul_le_of_le_one_right hκ (deMorganPhi_le_one θ lam (rules i) (x s))]
  have hcmp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hγ
    (fun s _ ↦ (hx s).continuousAt.continuousWithinAt) (fun s _ ↦ (hx s).hasDerivWithinAt) hle ht
  linarith [show x 0 i * Real.exp (-γ i * t) + κ i / γ i * (1 - Real.exp (-γ i * t)) =
    κ i / γ i + (x 0 i - κ i / γ i) * Real.exp (-γ i * t) by ring]

/-- Sharp overshoot bound valid for arbitrary initial data `xᵢ(0)`. -/
theorem multiGene_coord_le_sharp_ceiling (hκ : 0 ≤ κ i) (hγ : 0 < γ i)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t i ≤ κ i / γ i + max 0 (x 0 i - κ i / γ i) * Real.exp (-γ i * t) := by
  refine (multiGene_coord_le_affine_exp hκ hγ hx ht).trans ?_; gcongr; exact le_max_right _ _

/-- Forward invariance of `[0, κᵢ / γᵢ]` whenever `xᵢ(0) ∈ [0, κᵢ / γᵢ]`. -/
theorem multiGene_coord_box_invariant (hκ : 0 ≤ κ i) (hγ : 0 < γ i)
    (hx0 : x 0 i ∈ Set.Icc 0 (κ i / γ i))
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t)
    {t : ℝ} (ht : 0 ≤ t) : x t i ∈ Set.Icc 0 (κ i / γ i) := by
  refine ⟨multiGene_coord_nonneg hκ hx0.1 hx ht, ?_⟩
  have hle := multiGene_coord_le_affine_exp hκ hγ hx ht
  have hneg : (x 0 i - κ i / γ i) * Real.exp (-γ i * t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx0.2) (Real.exp_pos _).le
  linarith

/-- Closed-form solutions for constant false and constant true regulatory rules. -/
theorem multiGene_coord_bot (hrule : rules i = .bot)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t) (t : ℝ) :
    x t i = x 0 i * Real.exp (-γ i * t) := by
  have hgd : ∀ s, HasDerivAt (fun u ↦ (x u i - 0) * Real.exp (γ i * u)) 0 s := fun s ↦ by
    convert hasDerivAt_sub_mul_exp (c := 0) (hx s) using 1; simp [hrule]
  have h1 : x t i * Real.exp (γ i * t) = x 0 i := by
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hgd s).differentiableAt)
      (fun s ↦ (hgd s).deriv) t 0
  calc x t i = x t i * Real.exp (γ i * t) * Real.exp (-γ i * t) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ = x 0 i * Real.exp (-γ i * t) := by rw [h1]

theorem multiGene_coord_top (hrule : rules i = .top) (hγ : γ i ≠ 0)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t) (t : ℝ) :
    x t i = κ i / γ i + (x 0 i - κ i / γ i) * Real.exp (-γ i * t) := by
  have hgd : ∀ s, HasDerivAt (fun u ↦ (x u i - κ i / γ i) * Real.exp (γ i * u)) 0 s := fun s ↦ by
    convert hasDerivAt_sub_mul_exp (c := κ i / γ i) (hx s) using 1
    simp [hrule]; field_simp [hγ]; ring
  have h1 : (x t i - κ i / γ i) * Real.exp (γ i * t) = x 0 i - κ i / γ i := by
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hgd s).differentiableAt)
      (fun s ↦ (hgd s).deriv) t 0
  calc x t i = κ i / γ i + ((x t i - κ i / γ i) * Real.exp (γ i * t)) * Real.exp (-γ i * t) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ = κ i / γ i + (x 0 i - κ i / γ i) * Real.exp (-γ i * t) := by rw [h1]

/-- Exponential convergence to `0` (`rules i = .bot`) and `κᵢ / γᵢ` (`rules i = .top`). -/
theorem multiGene_coord_tendsto_zero_of_bot (hrule : rules i = .bot) (hγ : 0 < γ i)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-γ i * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  have h2 : Tendsto (fun t ↦ x 0 i * Real.exp (-γ i * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := x 0 i)).mul h1
  exact h2.congr fun t ↦ (multiGene_coord_bot hrule hx t).symm

theorem multiGene_coord_tendsto_cap_of_top (hrule : rules i = .top) (hγ : 0 < γ i)
    (hx : ∀ t, HasDerivAt (fun s ↦ x s i)
      (κ i * deMorganPhi θ lam (rules i) (x t) - γ i * x t i) t) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 (κ i / γ i)) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-γ i * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  have h2 : Tendsto (fun t ↦ κ i / γ i + (x 0 i - κ i / γ i) * Real.exp (-γ i * t))
      atTop (𝓝 (κ i / γ i)) := by
    simpa [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := x 0 i - κ i / γ i)).mul h1)
  exact h2.congr fun t ↦ (multiGene_coord_top hrule hγ.ne' hx t).symm

end MultiGeneCoord

theorem multiGeneFlow_le_sharp_ceiling {V : Type*} [Fintype V] {κ γ θ lam : V → ℝ}
    (rules : V → PropFormula V) (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) (x₀ : V → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    multiGeneFlow κ γ θ lam rules t x₀ i ≤
      κ i / γ i + max 0 (x₀ i - κ i / γ i) * Real.exp (-γ i * t) := by
  simpa using multiGene_coord_le_sharp_ceiling (hκ i) (hγ i)
    (fun s ↦ hasDerivAt_multiGeneFlow_coord κ γ θ lam rules x₀ s i) ht

theorem multiGeneFlow_box_invariant {V : Type*} [Fintype V] {κ γ θ lam : V → ℝ}
    (rules : V → PropFormula V) (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i)
    {x₀ : V → ℝ} (hx0 : ∀ i, x₀ i ∈ Set.Icc 0 (κ i / γ i)) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    multiGeneFlow κ γ θ lam rules t x₀ i ∈ Set.Icc 0 (κ i / γ i) := by
  refine multiGene_coord_box_invariant (hκ i) (hγ i) ?_
    (fun s ↦ hasDerivAt_multiGeneFlow_coord κ γ θ lam rules x₀ s i) ht
  simpa using hx0 i

private lemma max_box_upper {a b c y x t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hy : y ≤ max a b)
    (hceil : x ≤ b + max 0 (y - b) * Real.exp (-c * t)) : x ≤ max a b := by
  have hexp : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hmul : max 0 (y - b) * Real.exp (-c * t) ≤ max 0 (y - b) :=
    mul_le_of_le_one_right (le_max_left _ _) hexp
  have hmax : b + max 0 (y - b) ≤ max a b := by
    rcases le_or_gt y b with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), add_zero]; exact le_max_right _ _
    · rw [max_eq_right (sub_nonneg.mpr h.le)]; linarith
  linarith

/-- Compactness and forward invariance of `B' = ∏ᵢ [0, max{x₀ᵢ, κᵢ / γᵢ}]` for `multiGeneFlow`. -/
theorem multiGeneFlow_max_box_invariant {V : Type*} [Fintype V] {κ γ : V → ℝ} (θ lam : V → ℝ)
    (rules : V → PropFormula V) (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i)
    {x₀ : V → ℝ} (hx0 : ∀ i, 0 ≤ x₀ i) :
    IsCompact {x : V → ℝ | ∀ i, x i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))} ∧
      (∀ y₀ : V → ℝ, (∀ i, y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) →
        ∀ {t : ℝ}, 0 ≤ t → ∀ i,
          multiGeneFlow κ γ θ lam rules t y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ i,
        multiGeneFlow κ γ θ lam rules t x₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) := by
  have hinv : ∀ y₀ : V → ℝ, (∀ i, y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ i,
        multiGeneFlow κ γ θ lam rules t y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i)) :=
    fun y₀ hy0 _ ht i ↦ ⟨multiGene_coord_nonneg (hκ i) (by simpa using (hy0 i).1)
      (fun s ↦ hasDerivAt_multiGeneFlow_coord κ γ θ lam rules y₀ s i) ht,
      max_box_upper (hγ i) ht (hy0 i).2
        (multiGeneFlow_le_sharp_ceiling rules hκ hγ y₀ ht i)⟩
  exact ⟨isCompact_pi_infinite fun _ ↦ isCompact_Icc, hinv,
    hinv x₀ fun i ↦ ⟨hx0 i, le_max_left _ _⟩⟩

/-! ### 3. Product-of-Logistics Multi-Gene System and Extended Compact Box -/

/-- Parallel product-of-logistics ODE vector field (`eq:multi_gene_system`). -/
noncomputable def parallelRegField {V : Type*} (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  κ i * ((∏ j ∈ A i, logisticPos (θ i j) lam (x j)) *
    ∏ k ∈ R i, logisticNeg (θ i k) lam (x k)) - γ i * x i

theorem parallelRegField_def {V : Type*} (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) :
    parallelRegField A R κ γ θ lam = fun x i ↦
      κ i * ((∏ j ∈ A i, logisticPos (θ i j) lam (x j)) *
        ∏ k ∈ R i, logisticNeg (θ i k) lam (x k)) - γ i * x i := by rfl

@[simp] theorem parallelRegField_apply {V : Type*} (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) (x : V → ℝ) (i : V) :
    parallelRegField A R κ γ θ lam x i =
      κ i * ((∏ j ∈ A i, logisticPos (θ i j) lam (x j)) *
        ∏ k ∈ R i, logisticNeg (θ i k) lam (x k)) - γ i * x i := by rfl

/-- Explicit global Lipschitz constant `max_i (‖γᵢ‖₊ + ‖κᵢ‖₊ * ‖λ‖₊ * (|Aᵢ| + |Rᵢ|) / 4)`. -/
noncomputable def parallelRegLip {V : Type*} [Fintype V] (A R : V → Finset V)
    (κ γ : V → ℝ) (lam : ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    ‖γ i‖₊ + ‖κ i‖₊ * ‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4

theorem parallelRegLip_def {V : Type*} [Fintype V] (A R : V → Finset V)
    (κ γ : V → ℝ) (lam : ℝ) :
    parallelRegLip A R κ γ lam = Finset.univ.sup fun i ↦
      ‖γ i‖₊ + ‖κ i‖₊ * ‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4 := by rfl

theorem le_parallelRegLip {V : Type*} [Fintype V] (A R : V → Finset V) {κ γ : V → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 ≤ γ i) {lam : ℝ} (hlam : 0 ≤ lam) (i : V) :
    γ i + κ i * lam * (((A i).card + (R i).card : ℕ) : ℝ) / 4 ≤
      parallelRegLip A R κ γ lam := by
  have hle : (‖γ i‖₊ + ‖κ i‖₊ * ‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4 : ℝ) ≤
      parallelRegLip A R κ γ lam := NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦
      ‖γ j‖₊ + ‖κ j‖₊ * ‖lam‖₊ * (((A j).card + (R j).card : ℕ) : ℝ≥0) / 4) (Finset.mem_univ i))
  simpa [coe_nnNorm, abs_of_nonneg (hγ i), abs_of_nonneg (hκ i), abs_of_nonneg hlam] using hle

theorem parallelRegLip_coe_eq_sup {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 ≤ γ i)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (parallelRegLip A R κ γ lam : ℝ) = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      γ i + κ i * lam * (((A i).card + (R i).card : ℕ) : ℝ) / 4 := by
  rw [parallelRegLip_def, ← Finset.sup'_eq_sup Finset.univ_nonempty,
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal NNReal.coe_max]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [coe_nnNorm, abs_of_nonneg (hγ i), abs_of_nonneg (hκ i), abs_of_nonneg hlam]

private lemma finset_prod_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, f j ∈ Set.Icc (0 : ℝ) 1) :
    (∏ j ∈ s, f j) ∈ Set.Icc (0 : ℝ) 1 :=
  Finset.prod_induction f (fun r ↦ r ∈ Set.Icc (0 : ℝ) 1)
    (fun _ _ h1 h2 ↦ mul_mem_Icc_unit h1 h2) (by simp) hf

private lemma parallelReg_prod_mem_Icc {V : Type*} (A R : V → Finset V) (θ : V → V → ℝ)
    (lam : ℝ) (x : V → ℝ) (i : V) :
    (∏ j ∈ A i, logisticPos (θ i j) lam (x j)) *
      (∏ k ∈ R i, logisticNeg (θ i k) lam (x k)) ∈ Set.Icc (0 : ℝ) 1 :=
  mul_mem_Icc_unit
    (finset_prod_mem_Icc _ _ fun _ _ ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩)
    (finset_prod_mem_Icc _ _ fun _ _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩)

private lemma lipschitzWith_finset_prod_unit {E ι : Type*} [PseudoMetricSpace E]
    (s : Finset ι) {K : ℝ≥0} {f : ι → E → ℝ} (hfLip : ∀ j ∈ s, LipschitzWith K (f j))
    (hf01 : ∀ j ∈ s, ∀ x, f j x ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith ((s.card : ℝ≥0) * K) fun x ↦ ∏ j ∈ s, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hcard : (((insert a s).card : ℕ) : ℝ≥0) * K = K + (s.card : ℝ≥0) * K := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    rw [hcard]
    simpa only [Finset.prod_insert ha] using lipschitzWith_mul_unit
      (hfLip a (Finset.mem_insert_self a s))
      (ih (fun j hj ↦ hfLip j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf01 j (Finset.mem_insert_of_mem hj)))
      (hf01 a (Finset.mem_insert_self a s))
      (fun x ↦ finset_prod_mem_Icc s (fun j ↦ f j x)
        fun j hj ↦ hf01 j (Finset.mem_insert_of_mem hj) x)

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) {m : WithTop ℕ∞} (hf : ∀ j ∈ s, ContDiff ℝ m (f j)) :
    ContDiff ℝ m fun x ↦ ∏ j ∈ s, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem lipschitzWith_parallelRegField {V : Type*} [Fintype V] (A R : V → Finset V)
    (κ γ : V → ℝ) (θ : V → V → ℝ) (lam : ℝ) :
    LipschitzWith (parallelRegLip A R κ γ lam) (parallelRegField A R κ γ θ lam) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro i; simp only [parallelRegField_apply]
  let φ : (V → ℝ) → ℝ := fun z ↦
    (∏ j ∈ A i, logisticPos (θ i j) lam (z j)) * ∏ k ∈ R i, logisticNeg (θ i k) lam (z k)
  have hA_lip : LipschitzWith (((A i).card : ℝ≥0) * (‖lam‖₊ / 4))
      fun z : V → ℝ ↦ ∏ j ∈ A i, logisticPos (θ i j) lam (z j) :=
    lipschitzWith_finset_prod_unit (A i)
      (fun j _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦
        ((lipschitzWith_logisticPos (θ i j) lam).dist_le_mul (u j) (v j)).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v j) (NNReal.coe_nonneg _)))
      fun j _ z ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩
  have hR_lip : LipschitzWith (((R i).card : ℝ≥0) * (‖lam‖₊ / 4))
      fun z : V → ℝ ↦ ∏ k ∈ R i, logisticNeg (θ i k) lam (z k) :=
    lipschitzWith_finset_prod_unit (R i)
      (fun k _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦
        ((lipschitzWith_logisticNeg (θ i k) lam).dist_le_mul (u k) (v k)).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v k) (NNReal.coe_nonneg _)))
      fun k _ z ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩
  have hφ_lip : LipschitzWith (‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4) φ := by
    have hmul := lipschitzWith_mul_unit hA_lip hR_lip
      (fun z ↦ finset_prod_mem_Icc (A i) _ fun _ _ ↦
        ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩)
      fun z ↦ finset_prod_mem_Icc (R i) _ fun _ _ ↦
        ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩
    rwa [show ((A i).card : ℝ≥0) * (‖lam‖₊ / 4) + ((R i).card : ℝ≥0) * (‖lam‖₊ / 4) =
      ‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4 by push_cast; ring] at hmul
  have h1 := hφ_lip.dist_le_mul x y
  have h2 := dist_le_pi_dist x y i
  have hle' : ‖γ i‖₊ + ‖κ i‖₊ * (‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4) ≤
      parallelRegLip A R κ γ lam := by
    rw [show ‖κ i‖₊ * (‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4) =
      ‖κ i‖₊ * ‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4 by ring]
    exact Finset.le_sup (f := fun j ↦
      ‖γ j‖₊ + ‖κ j‖₊ * ‖lam‖₊ * (((A j).card + (R j).card : ℕ) : ℝ≥0) / 4) (Finset.mem_univ i)
  have hle : (‖γ i‖₊ + ‖κ i‖₊ * (‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4) : ℝ) ≤
      parallelRegLip A R κ γ lam := NNReal.coe_le_coe.mpr hle'
  have hdist : dist (κ i * φ x - γ i * x i) (κ i * φ y - γ i * y i) ≤
      (|γ i| + |κ i| * ((‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4 : ℝ≥0) : ℝ)) *
        dist x y := by
    rw [Real.dist_eq, show (κ i * φ x - γ i * x i) - (κ i * φ y - γ i * y i) =
      κ i * (φ x - φ y) - γ i * (x i - y i) by ring]
    have habs : |κ i * (φ x - φ y) - γ i * (x i - y i)| ≤
        |κ i| * dist (φ x) (φ y) + |γ i| * dist (x i) (y i) := by
      simpa only [abs_mul, Real.dist_eq] using abs_sub (κ i * (φ x - φ y)) (γ i * (x i - y i))
    exact habs.trans (by nlinarith [abs_nonneg (κ i), abs_nonneg (γ i)])
  have hcoe : (‖γ i‖₊ + ‖κ i‖₊ * (‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4) : ℝ) =
      |γ i| + |κ i| * ((‖lam‖₊ * (((A i).card + (R i).card : ℕ) : ℝ≥0) / 4 : ℝ≥0) : ℝ) := by
    rw [coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  exact hdist.trans (mul_le_mul_of_nonneg_right (hcoe ▸ hle) dist_nonneg)

theorem contDiff_parallelRegField {V : Type*} [Fintype V] (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (parallelRegField A R κ γ θ lam) := by
  rw [contDiff_pi]; intro i
  have hA : ContDiff ℝ m fun z : V → ℝ ↦ ∏ j ∈ A i, logisticPos (θ i j) lam (z j) :=
    contDiff_finset_prod (A i) (fun (j : V) (z : V → ℝ) ↦ logisticPos (θ i j) lam (z j))
      fun j _ ↦ (contDiff_logisticPos (θ i j) lam).comp (contDiff_apply ℝ (fun _ : V ↦ ℝ) j)
  have hR : ContDiff ℝ m fun z : V → ℝ ↦ ∏ k ∈ R i, logisticNeg (θ i k) lam (z k) :=
    contDiff_finset_prod (R i) (fun (k : V) (z : V → ℝ) ↦ logisticNeg (θ i k) lam (z k))
      fun k _ ↦ (contDiff_logisticNeg (θ i k) lam).comp (contDiff_apply ℝ (fun _ : V ↦ ℝ) k)
  simpa only [parallelRegField_apply] using
    (contDiff_const.mul (hA.mul hR)).sub (contDiff_const.mul (contDiff_apply ℝ (fun _ : V ↦ ℝ) i))

/-- Global flow of the parallel product-of-logistics ODE system via `TauCeti.flowOfLipschitz`. -/
noncomputable def parallelRegFlow {V : Type*} [Fintype V] (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) : Flow ℝ (V → ℝ) :=
  TauCeti.flowOfLipschitz (parallelRegField A R κ γ θ lam)
    (lipschitzWith_parallelRegField A R κ γ θ lam)

theorem parallelRegFlow_def {V : Type*} [Fintype V] (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) :
    parallelRegFlow A R κ γ θ lam =
      TauCeti.flowOfLipschitz (parallelRegField A R κ γ θ lam)
        (lipschitzWith_parallelRegField A R κ γ θ lam) := by rfl

theorem hasDerivAt_parallelRegFlow {V : Type*} [Fintype V] (A R : V → Finset V) (κ γ : V → ℝ)
    (θ : V → V → ℝ) (lam : ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ parallelRegFlow A R κ γ θ lam s x₀)
      (parallelRegField A R κ γ θ lam (parallelRegFlow A R κ γ θ lam t x₀)) t := by
  rw [parallelRegFlow_def]; exact TauCeti.hasDerivAt_flowOfLipschitz _ x₀ t

theorem hasDerivAt_parallelRegFlow_coord {V : Type*} [Fintype V] (A R : V → Finset V)
    (κ γ : V → ℝ) (θ : V → V → ℝ) (lam : ℝ) (x₀ : V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ parallelRegFlow A R κ γ θ lam s x₀ i)
      (κ i * ((∏ j ∈ A i, logisticPos (θ i j) lam (parallelRegFlow A R κ γ θ lam t x₀ j)) *
        ∏ k ∈ R i, logisticNeg (θ i k) lam (parallelRegFlow A R κ γ θ lam t x₀ k)) -
        γ i * parallelRegFlow A R κ γ θ lam t x₀ i) t := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt
    (x := parallelRegFlow A R κ γ θ lam t x₀)
  simpa [Function.comp_def, parallelRegField_apply] using
    hproj.comp_hasDerivAt t (hasDerivAt_parallelRegFlow A R κ γ θ lam x₀ t)

theorem eq_parallelRegFlow_of_hasDerivAt {V : Type*} [Fintype V] {A R : V → Finset V}
    {κ γ : V → ℝ} {θ : V → V → ℝ} {lam : ℝ} {x : ℝ → V → ℝ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i)
      (κ i * ((∏ j ∈ A i, logisticPos (θ i j) lam (x t j)) *
        ∏ k ∈ R i, logisticNeg (θ i k) lam (x t k)) - γ i * x t i) t) (t : ℝ) :
    x t = parallelRegFlow A R κ γ θ lam t (x 0) := by
  rw [parallelRegFlow_def]
  refine TauCeti.eq_flowOfLipschitz (lipschitzWith_parallelRegField A R κ γ θ lam) (fun s ↦ ?_) t
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.mpr fun i ↦ (hx s i).hasFDerivAt using 1
  ext i; simp [parallelRegField_apply]

theorem contDiff_parallelRegFlow {V : Type*} [Fintype V] (n : ℕ) (A R : V → Finset V)
    (κ γ : V → ℝ) (θ : V → V → ℝ) (lam : ℝ) :
    ContDiff ℝ (n + 1) (Function.uncurry (parallelRegFlow A R κ γ θ lam)) := by
  rw [parallelRegFlow_def]
  exact TauCeti.contDiff_flowOfLipschitz n (parallelRegField A R κ γ θ lam)
    (lipschitzWith_parallelRegField A R κ γ θ lam) (contDiff_parallelRegField A R κ γ θ lam)

private lemma coord_nonneg_of_mem_Icc {κ γ : ℝ} {φ x : ℝ → ℝ} (hκ : 0 ≤ κ)
    (hφ : ∀ s, 0 ≤ φ s) (hx0 : 0 ≤ x 0) (hx : ∀ t, HasDerivAt x (κ * φ t - γ * x t) t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t := by
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), -(κ * φ s - γ * x s) ≤ -γ * (-x s) := fun s _ ↦ by
    linarith [mul_nonneg hκ (hφ s)]
  have hcmp : -x t ≤ -x 0 * Real.exp (-γ * t) := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s _ ↦ (hx s).neg.continuousAt.continuousWithinAt)
      (fun s _ ↦ (hx s).neg.hasDerivWithinAt) hle ht
  linarith [mul_nonneg hx0 (Real.exp_pos (-γ * t)).le]

theorem parallelRegFlow_le_sharp_ceiling {V : Type*} [Fintype V] (A R : V → Finset V)
    {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i)
    (x₀ : V → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    parallelRegFlow A R κ γ θ lam t x₀ i ≤
      κ i / γ i + max 0 (x₀ i - κ i / γ i) * Real.exp (-γ i * t) := by
  have hd : ∀ s, HasDerivAt (fun u ↦ parallelRegFlow A R κ γ θ lam u x₀ i) _ s :=
    fun s ↦ hasDerivAt_parallelRegFlow_coord A R κ γ θ lam x₀ s i
  have hle : ∀ s ∈ Set.Ici (0 : ℝ),
      κ i * ((∏ j ∈ A i, logisticPos (θ i j) lam (parallelRegFlow A R κ γ θ lam s x₀ j)) *
        ∏ k ∈ R i, logisticNeg (θ i k) lam (parallelRegFlow A R κ γ θ lam s x₀ k)) -
        γ i * parallelRegFlow A R κ γ θ lam s x₀ i ≤
      -γ i * parallelRegFlow A R κ γ θ lam s x₀ i + κ i := fun s _ ↦ by
    linarith [mul_le_of_le_one_right (hκ i)
      (parallelReg_prod_mem_Icc A R θ lam (parallelRegFlow A R κ γ θ lam s x₀) i).2]
  have hcmp : parallelRegFlow A R κ γ θ lam t x₀ i ≤
      x₀ i * Real.exp (-γ i * t) + κ i / γ i * (1 - Real.exp (-γ i * t)) := by
    simpa using ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (hγ i)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).hasDerivWithinAt)
      hle ht
  have hle_m : x₀ i - κ i / γ i ≤ max 0 (x₀ i - κ i / γ i) := le_max_right _ _
  have hp : 0 ≤ Real.exp (-γ i * t) := (Real.exp_pos _).le
  nlinarith

theorem parallelRegFlow_box_invariant {V : Type*} [Fintype V] (A R : V → Finset V)
    {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i)
    {x₀ : V → ℝ} (hx0 : ∀ i, x₀ i ∈ Set.Icc 0 (κ i / γ i)) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    parallelRegFlow A R κ γ θ lam t x₀ i ∈ Set.Icc 0 (κ i / γ i) := by
  refine ⟨coord_nonneg_of_mem_Icc (hκ i)
    (fun s ↦ (parallelReg_prod_mem_Icc A R θ lam (parallelRegFlow A R κ γ θ lam s x₀) i).1)
    (by simpa using (hx0 i).1)
    (fun s ↦ hasDerivAt_parallelRegFlow_coord A R κ γ θ lam x₀ s i) ht, ?_⟩
  have hceil := parallelRegFlow_le_sharp_ceiling A R θ lam hκ hγ x₀ ht i
  rwa [max_eq_left (sub_nonpos.mpr (hx0 i).2), zero_mul, add_zero] at hceil

/-- Compactness and forward invariance of `B' = ∏ᵢ [0, max{x₀ᵢ, κᵢ / γᵢ}]` for `parallelRegFlow`. -/
theorem parallelRegFlow_max_box_invariant {V : Type*} [Fintype V] (A R : V → Finset V)
    {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i)
    {x₀ : V → ℝ} (hx0 : ∀ i, 0 ≤ x₀ i) :
    IsCompact {x : V → ℝ | ∀ i, x i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))} ∧
      (∀ y₀ : V → ℝ, (∀ i, y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) →
        ∀ {t : ℝ}, 0 ≤ t → ∀ i,
          parallelRegFlow A R κ γ θ lam t y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ i,
        parallelRegFlow A R κ γ θ lam t x₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) := by
  have hinv : ∀ y₀ : V → ℝ, (∀ i, y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ i,
        parallelRegFlow A R κ γ θ lam t y₀ i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i)) :=
    fun y₀ hy0 _ ht i ↦ ⟨coord_nonneg_of_mem_Icc (hκ i)
      (fun s ↦ (parallelReg_prod_mem_Icc A R θ lam (parallelRegFlow A R κ γ θ lam s y₀) i).1)
      (by simpa using (hy0 i).1)
      (fun s ↦ hasDerivAt_parallelRegFlow_coord A R κ γ θ lam y₀ s i) ht,
      max_box_upper (hγ i) ht (hy0 i).2
        (parallelRegFlow_le_sharp_ceiling A R θ lam hκ hγ y₀ ht i)⟩
  exact ⟨isCompact_pi_infinite fun _ ↦ isCompact_Icc, hinv,
    hinv x₀ fun i ↦ ⟨hx0 i, le_max_left _ _⟩⟩

end Papers.arxiv_2605_01056
