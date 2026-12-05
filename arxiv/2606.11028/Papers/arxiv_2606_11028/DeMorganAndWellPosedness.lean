module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Logistic Gene Regulatory
   Networks: A Modelling Framework Beyond Hill Functions", arXiv:2606.11028,
   https://arxiv.org/abs/2606.11028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11028.LogisticDefs
public import PaperLib.Logic.Propositional.Basic
public import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# De Morgan Logistic Map and Global Well-Posedness of Multi-Gene Networks

This module formalizes Section 4.1 (Proposition 4.1) and Section 4.2 (Proposition 4.2) of
Ismail Belgacem, *Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill
Functions* (`arXiv:2606.11028`), together with Fréchet derivative and separation-dependent
Lipschitz estimates for the recursive De Morgan map used in Boolean fixed-point recovery and
the cell-cycle case study. All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set PropositionalLogic
open scoped Topology

/-! ### Private Algebraic and Analytical Helpers -/

private theorem le_iSup_fin {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    f i ≤ ⨆ j : Fin N, f j :=
  le_ciSup (Set.finite_range f).bddAbove i

private theorem mul_eq_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a * b = 1) : a = 1 ∧ b = 1 := by
  have ha1 : a = 1 := by
    by_contra hne
    have hlt : a < 1 := lt_of_le_of_ne ha.2 hne
    have : a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb.2 ha.1
    linarith
  subst ha1
  exact ⟨rfl, by simpa using hab⟩

private theorem inv_one_add_exp_le_exp_neg {u : ℝ} :
    1 / (1 + Real.exp u) ≤ Real.exp (-u) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos u) (by linarith)

private theorem abs_mul_sub_mul_le_add (a a' b b' : ℝ)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  calc |(a - a') * b + a' * (b - b')|
      ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
    _ ≤ |a - a'| * 1 + 1 * |b - b'| := by
        have hb1 : |b| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
        have ha'1 : |a'| ≤ 1 := by rw [abs_of_nonneg ha'.1]; exact ha'.2
        gcongr
    _ = |a - a'| + |b - b'| := by ring

private theorem sum_abs_weighted_add_le {N : ℕ} (a b : Fin N → ℝ) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∑ j : Fin N, |a j * v + u * b j| ≤ (∑ j : Fin N, |a j|) + ∑ j : Fin N, |b j| := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hv1 : |v| ≤ 1 := by rw [abs_of_nonneg hv.1]; exact hv.2
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
  calc |a j * v + u * b j|
      ≤ |a j * v| + |u * b j| := abs_add_le _ _
    _ = |a j| * |v| + |u| * |b j| := by rw [abs_mul, abs_mul]
    _ ≤ |a j| * 1 + 1 * |b j| := by gcongr
    _ = |a j| + |b j| := by ring

private theorem hasDerivWithinAt_coord {N : ℕ} {x : ℝ → (Fin N → ℝ)} {v : Fin N → ℝ}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt x v s t) (i : Fin N) :
    HasDerivWithinAt (fun u ↦ x u i) (v i) s t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t h

private theorem prod_lt_one_of_nonempty {α : Type*} {s : Finset α} {f : α → ℝ}
    (hs : s.Nonempty) (hpos : ∀ a ∈ s, 0 < f a) (hlt : ∀ a ∈ s, f a < 1) :
    ∏ a ∈ s, f a < 1 := by
  classical
  rcases hs with ⟨a₀, ha₀⟩
  rw [← Finset.mul_prod_erase s f ha₀]
  have hrest : ∏ a ∈ s.erase a₀, f a ≤ 1 :=
    Finset.prod_le_one₀ (fun a ha ↦ le_of_lt (hpos a (Finset.mem_of_mem_erase ha)))
      (fun a ha ↦ le_of_lt (hlt a (Finset.mem_of_mem_erase ha)))
  calc f a₀ * ∏ a ∈ s.erase a₀, f a
      ≤ f a₀ * 1 := mul_le_mul_of_nonneg_left hrest (le_of_lt (hpos a₀ ha₀))
    _ = f a₀ := mul_one _
    _ < 1 := hlt a₀ ha₀

private theorem abs_prod_sub_prod_le {α : Type*} (s : Finset α) (f g : α → ℝ) {c : ℝ}
    (hf : ∀ a ∈ s, f a ∈ Icc (0 : ℝ) 1) (hg : ∀ a ∈ s, g a ∈ Icc (0 : ℝ) 1)
    (hdiff : ∀ a ∈ s, |f a - g a| ≤ c) :
    |∏ a ∈ s, f a - ∏ a ∈ s, g a| ≤ (s.card : ℝ) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hPs : (∏ b ∈ s, f b) ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun b hb ↦ (hf b (Finset.mem_insert_of_mem hb)).1,
        Finset.prod_le_one₀ (fun b hb ↦ (hf b (Finset.mem_insert_of_mem hb)).1)
          (fun b hb ↦ (hf b (Finset.mem_insert_of_mem hb)).2)⟩
    have h1 := abs_mul_sub_mul_le_add (f a) (g a) (∏ b ∈ s, f b) (∏ b ∈ s, g b)
      (hg a (Finset.mem_insert_self a s)) hPs
    have h2 : |f a - g a| ≤ c := hdiff a (Finset.mem_insert_self a s)
    have h3 : |∏ b ∈ s, f b - ∏ b ∈ s, g b| ≤ (s.card : ℝ) * c :=
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hdiff b (Finset.mem_insert_of_mem hb))
    linarith

/-! ### Section 1: De Morgan Map, Literal Count, and Boolean Discretization -/

/-- Recursive soft De Morgan map $\Phi(\varphi)(x) \in [0, 1]$ with per-variable steepnesses
`lam : ι → ℝ` and thresholds `θ : ι → ℝ`. -/
noncomputable def deMorganPhiVec {ι : Type*} (θ lam : ι → ℝ) :
    PropositionalLogic.PropFormula ι → (ι → ℝ) → ℝ
  | .top, _ => 1
  | .bot, _ => 0
  | .var j, x => logisticPos (x j) (θ j) (lam j)
  | .neg φ, x => 1 - deMorganPhiVec θ lam φ x
  | .and φ ψ, x => deMorganPhiVec θ lam φ x * deMorganPhiVec θ lam ψ x
  | .or φ ψ, x => 1 - (1 - deMorganPhiVec θ lam φ x) * (1 - deMorganPhiVec θ lam ψ x)

@[simp] theorem deMorganPhiVec_top {ι : Type*} (θ lam : ι → ℝ) (x : ι → ℝ) :
    deMorganPhiVec θ lam .top x = 1 := by rfl

@[simp] theorem deMorganPhiVec_bot {ι : Type*} (θ lam : ι → ℝ) (x : ι → ℝ) :
    deMorganPhiVec θ lam .bot x = 0 := by rfl

@[simp] theorem deMorganPhiVec_var {ι : Type*} (θ lam : ι → ℝ) (j : ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.var j) x = logisticPos (x j) (θ j) (lam j) := by rfl

@[simp] theorem deMorganPhiVec_neg {ι : Type*} (θ lam : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.neg φ) x = 1 - deMorganPhiVec θ lam φ x := by rfl

@[simp] theorem deMorganPhiVec_and {ι : Type*} (θ lam : ι → ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.and φ ψ) x =
      deMorganPhiVec θ lam φ x * deMorganPhiVec θ lam ψ x := by rfl

@[simp] theorem deMorganPhiVec_or {ι : Type*} (θ lam : ι → ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.or φ ψ) x =
      1 - (1 - deMorganPhiVec θ lam φ x) * (1 - deMorganPhiVec θ lam ψ x) := by rfl

theorem deMorganPhiVec_neg_var {ι : Type*} (θ lam : ι → ℝ) (j : ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.neg (.var j)) x = logisticNeg (x j) (θ j) (lam j) := by
  simp [logisticNeg_eq_one_sub_logisticPos]

/-- Recursive soft De Morgan map $\Phi(\varphi)(x) \in [0, 1]$ with uniform steepness `lam`. -/
noncomputable def deMorganPhi {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) : ℝ :=
  deMorganPhiVec θ (fun _ ↦ lam) φ x

theorem deMorganPhi_def {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam φ x = deMorganPhiVec θ (fun _ ↦ lam) φ x := by rfl

@[simp] theorem deMorganPhi_top {ι : Type*} (θ : ι → ℝ) (lam : ℝ) (x : ι → ℝ) :
    deMorganPhi θ lam .top x = 1 := by rfl

@[simp] theorem deMorganPhi_bot {ι : Type*} (θ : ι → ℝ) (lam : ℝ) (x : ι → ℝ) :
    deMorganPhi θ lam .bot x = 0 := by rfl

@[simp] theorem deMorganPhi_var {ι : Type*} (θ : ι → ℝ) (lam : ℝ) (j : ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.var j) x = logisticPos (x j) (θ j) lam := by rfl

@[simp] theorem deMorganPhi_neg {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.neg φ) x = 1 - deMorganPhi θ lam φ x := by rfl

@[simp] theorem deMorganPhi_and {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.and φ ψ) x =
      deMorganPhi θ lam φ x * deMorganPhi θ lam ψ x := by rfl

@[simp] theorem deMorganPhi_or {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.or φ ψ) x =
      1 - (1 - deMorganPhi θ lam φ x) * (1 - deMorganPhi θ lam ψ x) := by rfl

theorem deMorganPhi_neg_var {ι : Type*} (θ : ι → ℝ) (lam : ℝ) (j : ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.neg (.var j)) x = logisticNeg (x j) (θ j) lam := by
  simp [logisticNeg_eq_one_sub_logisticPos]

/-- Number of variable occurrences (literals) in a propositional formula. -/
def literalCount {ι : Type*} : PropositionalLogic.PropFormula ι → ℕ
  | .top => 0
  | .bot => 0
  | .var _ => 1
  | .neg φ => literalCount φ
  | .and φ ψ => literalCount φ + literalCount ψ
  | .or φ ψ => literalCount φ + literalCount ψ

@[simp] theorem literalCount_top {ι : Type*} :
    literalCount (.top : PropositionalLogic.PropFormula ι) = 0 := by rfl

@[simp] theorem literalCount_bot {ι : Type*} :
    literalCount (.bot : PropositionalLogic.PropFormula ι) = 0 := by rfl

@[simp] theorem literalCount_var {ι : Type*} (j : ι) :
    literalCount (.var j : PropositionalLogic.PropFormula ι) = 1 := by rfl

@[simp] theorem literalCount_neg {ι : Type*} (φ : PropositionalLogic.PropFormula ι) :
    literalCount (.neg φ) = literalCount φ := by rfl

@[simp] theorem literalCount_and {ι : Type*} (φ ψ : PropositionalLogic.PropFormula ι) :
    literalCount (.and φ ψ) = literalCount φ + literalCount ψ := by rfl

@[simp] theorem literalCount_or {ι : Type*} (φ ψ : PropositionalLogic.PropFormula ι) :
    literalCount (.or φ ψ) = literalCount φ + literalCount ψ := by rfl

/-- Real-valued `{0, 1}` indicator of a Boolean value. -/
noncomputable def boolIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

theorem boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := by rfl

@[simp] theorem boolIndicator_true : boolIndicator true = 1 := by rfl

@[simp] theorem boolIndicator_false : boolIndicator false = 0 := by rfl

@[simp] theorem boolIndicator_not (b : Bool) : boolIndicator (!b) = 1 - boolIndicator b := by
  cases b <;> norm_num

@[simp] theorem boolIndicator_and (a b : Bool) :
    boolIndicator (a && b) = boolIndicator a * boolIndicator b := by
  cases a <;> cases b <;> norm_num

@[simp] theorem boolIndicator_or (a b : Bool) :
    boolIndicator (a || b) = 1 - (1 - boolIndicator a) * (1 - boolIndicator b) := by
  cases a <;> cases b <;> norm_num

theorem boolIndicator_mem_Icc (b : Bool) : boolIndicator b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp

/-- Threshold discretization `x_disc j = decide (θ j < x j)` of a real state `x : ι → ℝ`. -/
noncomputable def thresholdDisc {ι : Type*} (θ x : ι → ℝ) (j : ι) : Bool := by
  classical exact decide (θ j < x j)

theorem thresholdDisc_def {ι : Type*} (θ x : ι → ℝ) (j : ι) :
    thresholdDisc θ x j = by classical exact decide (θ j < x j) := by rfl

@[simp] theorem thresholdDisc_eq_true_iff {ι : Type*} (θ x : ι → ℝ) (j : ι) :
    thresholdDisc θ x j = true ↔ θ j < x j := by
  classical
  rw [thresholdDisc_def, decide_eq_true_iff]

@[simp] theorem thresholdDisc_eq_false_iff {ι : Type*} (θ x : ι → ℝ) (j : ι) :
    thresholdDisc θ x j = false ↔ x j ≤ θ j := by
  classical
  rw [thresholdDisc_def, decide_eq_false_iff_not, not_lt]

/-! ### Section 2: Proposition 4.1 — Structural Properties of the De Morgan Map -/

/-- Every value of `deMorganPhiVec` lies in `[0, 1]`. -/
theorem deMorganPhiVec_mem_Icc {ι : Type*} (θ lam : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam φ x ∈ Icc (0 : ℝ) 1 := by
  induction φ with
  | top | bot => simp
  | var j => exact ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩
  | neg φ ih =>
    simp only [deMorganPhiVec_neg, mem_Icc]
    exact ⟨by linarith [ih.2], by linarith [ih.1]⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [deMorganPhiVec_and, mem_Icc]
    exact ⟨mul_nonneg ih₁.1 ih₂.1, by nlinarith [ih₁.1, ih₁.2, ih₂.1, ih₂.2]⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [deMorganPhiVec_or, mem_Icc]
    exact ⟨by nlinarith [ih₁.1, ih₁.2, ih₂.1, ih₂.2], by nlinarith [ih₁.1, ih₁.2, ih₂.1, ih₂.2]⟩

/-- Every value of `deMorganPhi` lies in `[0, 1]`. -/
theorem deMorganPhi_mem_Icc {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam φ x ∈ Icc (0 : ℝ) 1 :=
  deMorganPhiVec_mem_Icc θ (fun _ ↦ lam) φ x

private theorem deMorganPhiVec_endpoints {ι : Type*} (θ lam : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    (deMorganPhiVec θ lam φ x = 0 → ∀ v, PropositionalLogic.eval v φ = false) ∧
    (deMorganPhiVec θ lam φ x = 1 → ∀ v, PropositionalLogic.eval v φ = true) := by
  induction φ with
  | top => exact ⟨fun h ↦ by simp at h, fun _ v ↦ PropositionalLogic.eval_top v⟩
  | bot => exact ⟨fun _ v ↦ PropositionalLogic.eval_bot v, fun h ↦ by simp at h⟩
  | var j =>
    exact ⟨fun h ↦ absurd h (ne_of_gt (logisticPos_pos _ _ _)),
      fun h ↦ absurd h (ne_of_lt (logisticPos_lt_one _ _ _))⟩
  | neg φ ih =>
    refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · rw [PropositionalLogic.eval_neg, ih.2 (by simp at h; linarith) v]; rfl
    · rw [PropositionalLogic.eval_neg, ih.1 (by simp at h; linarith) v]; rfl
  | and φ ψ ih₁ ih₂ =>
    have hφ := deMorganPhiVec_mem_Icc θ lam φ x
    have hψ := deMorganPhiVec_mem_Icc θ lam ψ x
    refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · rw [deMorganPhiVec_and, mul_eq_zero] at h
      rw [PropositionalLogic.eval_and]
      rcases h with h1 | h2
      · rw [ih₁.1 h1 v]; rfl
      · rw [ih₂.1 h2 v]; simp
    · rcases mul_eq_one_of_mem_Icc hφ hψ (by simpa using h) with ⟨h1, h2⟩
      rw [PropositionalLogic.eval_and, ih₁.2 h1 v, ih₂.2 h2 v]; rfl
  | or φ ψ ih₁ ih₂ =>
    have hφ := deMorganPhiVec_mem_Icc θ lam φ x
    have hψ := deMorganPhiVec_mem_Icc θ lam ψ x
    refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · have hprod : (1 - deMorganPhiVec θ lam φ x) * (1 - deMorganPhiVec θ lam ψ x) = 1 := by
        simp only [deMorganPhiVec_or] at h; linarith
      rcases mul_eq_one_of_mem_Icc ⟨sub_nonneg.mpr hφ.2, by linarith [hφ.1]⟩
          ⟨sub_nonneg.mpr hψ.2, by linarith [hψ.1]⟩ hprod with ⟨h1, h2⟩
      rw [PropositionalLogic.eval_or, ih₁.1 (by linarith) v, ih₂.1 (by linarith) v]; rfl
    · have hprod : (1 - deMorganPhiVec θ lam φ x) * (1 - deMorganPhiVec θ lam ψ x) = 0 := by
        simp only [deMorganPhiVec_or] at h; linarith
      rw [mul_eq_zero] at hprod
      rw [PropositionalLogic.eval_or]
      rcases hprod with h1 | h2
      · rw [ih₁.2 (by linarith) v]; rfl
      · rw [ih₂.2 (by linarith) v]; simp

/-- If `deMorganPhiVec θ lam φ x = 0`, then `φ` is identically false. -/
theorem deMorganPhiVec_eq_zero_imp_unsat {ι : Type*} (θ lam : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ)
    (h : deMorganPhiVec θ lam φ x = 0) :
    ∀ v, PropositionalLogic.eval v φ = false :=
  (deMorganPhiVec_endpoints θ lam φ x).1 h

/-- If `deMorganPhiVec θ lam φ x = 1`, then `φ` is a tautology. -/
theorem deMorganPhiVec_eq_one_imp_taut {ι : Type*} (θ lam : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ)
    (h : deMorganPhiVec θ lam φ x = 1) :
    PropositionalLogic.IsTautology φ :=
  PropositionalLogic.isTautology_iff.mpr ((deMorganPhiVec_endpoints θ lam φ x).2 h)

/-- Strict interior range `(0, 1)` of `deMorganPhiVec` for non-constant formulas
(Proposition 4.1(i)). -/
theorem deMorganPhiVec_mem_Ioo_of_nonconst {ι : Type*} (θ lam : ι → ℝ)
    {φ : PropositionalLogic.PropFormula ι} (htaut : ¬ PropositionalLogic.IsTautology φ)
    (hsat : PropositionalLogic.IsSatisfiable φ) (x : ι → ℝ) :
    deMorganPhiVec θ lam φ x ∈ Ioo (0 : ℝ) 1 := by
  have hIcc := deMorganPhiVec_mem_Icc θ lam φ x
  refine ⟨lt_of_le_of_ne hIcc.1 ?_, lt_of_le_of_ne hIcc.2 ?_⟩
  · intro h0
    rcases PropositionalLogic.isSatisfiable_iff.mp hsat with ⟨v, hv⟩
    have hf := deMorganPhiVec_eq_zero_imp_unsat θ lam φ x h0.symm v
    rw [hv] at hf
    exact Bool.noConfusion hf
  · intro h1
    exact htaut (deMorganPhiVec_eq_one_imp_taut θ lam φ x h1)

/-- Strict interior range `(0, 1)` of `deMorganPhi` for non-constant formulas. -/
theorem deMorganPhi_mem_Ioo_of_nonconst {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    {φ : PropositionalLogic.PropFormula ι} (htaut : ¬ PropositionalLogic.IsTautology φ)
    (hsat : PropositionalLogic.IsSatisfiable φ) (x : ι → ℝ) :
    deMorganPhi θ lam φ x ∈ Ioo (0 : ℝ) 1 :=
  deMorganPhiVec_mem_Ioo_of_nonconst θ (fun _ ↦ lam) htaut hsat x

/-- Exponential error bound between `logisticPos` and the Heaviside indicator at distance `≥ δ`
from the threshold `θ`. -/
theorem abs_logisticPos_sub_indicator_le {x θ lam δ : ℝ}
    (hlam : 0 ≤ lam) (hsep : δ ≤ |x - θ|) :
    |logisticPos x θ lam - boolIndicator (by classical exact decide (θ < x))| ≤
      Real.exp (-(lam * δ)) := by
  classical
  by_cases hlt : θ < x
  · rw [decide_eq_true_iff.mpr hlt, boolIndicator_true]
    have hδ : δ ≤ x - θ := by rwa [abs_of_pos (sub_pos.mpr hlt)] at hsep
    have hsub : |logisticPos x θ lam - 1| = logisticNeg x θ lam := by
      rw [abs_of_nonpos (sub_nonpos.mpr (logisticPos_le_one _ _ _)), neg_sub,
        logisticNeg_eq_one_sub_logisticPos]
    rw [hsub, logisticNeg_eq_inv]
    exact le_trans inv_one_add_exp_le_exp_neg (Real.exp_le_exp.mpr (by nlinarith))
  · have hle : x ≤ θ := not_lt.mp hlt
    rw [decide_eq_false_iff_not.mpr hlt, boolIndicator_false, sub_zero,
      abs_of_nonneg (logisticPos_nonneg _ _ _), logisticPos_eq_inv,
      show -(lam * (x - θ)) = lam * (θ - x) by ring]
    have hδ : δ ≤ θ - x := by
      have habs : |x - θ| = θ - x := by rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rwa [habs] at hsep
    exact le_trans inv_one_add_exp_le_exp_neg (Real.exp_le_exp.mpr (by nlinarith))

/-- Quantitative exponential convergence of `deMorganPhi` to Boolean evaluation at states
separated by at least `δ` from every threshold hyperplane. -/
theorem abs_deMorganPhi_sub_eval_le {ι : Type*} (θ : ι → ℝ) {lam δ : ℝ}
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ)
    (hlam : 0 ≤ lam) (hsep : ∀ j, δ ≤ |x j - θ j|) :
    |deMorganPhi θ lam φ x -
        boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)| ≤
      (literalCount φ : ℝ) * Real.exp (-(lam * δ)) := by
  induction φ with
  | top | bot => simp
  | var j =>
    simpa [deMorganPhi_var, PropositionalLogic.eval_var, thresholdDisc_def,
      literalCount_var] using abs_logisticPos_sub_indicator_le hlam (hsep j)
  | neg φ ih =>
    simp only [deMorganPhi_neg, PropositionalLogic.eval_neg, boolIndicator_not, literalCount_neg]
    rw [show 1 - deMorganPhi θ lam φ x -
        (1 - boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)) =
        -(deMorganPhi θ lam φ x -
          boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)) by ring, abs_neg]
    exact ih
  | and φ ψ ih₁ ih₂ =>
    simp only [deMorganPhi_and, PropositionalLogic.eval_and, boolIndicator_and,
      literalCount_and, Nat.cast_add]
    have h1 := abs_mul_sub_mul_le_add (deMorganPhi θ lam φ x)
      (boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ))
      (deMorganPhi θ lam ψ x)
      (boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) ψ))
      (boolIndicator_mem_Icc _) (deMorganPhi_mem_Icc θ lam ψ x)
    linarith
  | or φ ψ ih₁ ih₂ =>
    simp only [deMorganPhi_or, PropositionalLogic.eval_or, boolIndicator_or,
      literalCount_or, Nat.cast_add]
    set p := deMorganPhi θ lam φ x
    set q := deMorganPhi θ lam ψ x
    set p' := boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)
    set q' := boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) ψ)
    rw [show (1 - (1 - p) * (1 - q)) - (1 - (1 - p') * (1 - q')) =
        -((1 - p) * (1 - q) - (1 - p') * (1 - q')) by ring, abs_neg]
    have hp' := boolIndicator_mem_Icc (PropositionalLogic.eval (thresholdDisc θ x) φ)
    have hq := deMorganPhi_mem_Icc θ lam ψ x
    have h1 := abs_mul_sub_mul_le_add (1 - p) (1 - p') (1 - q) (1 - q')
      ⟨sub_nonneg.mpr hp'.2, by linarith [hp'.1]⟩ ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩
    rw [show (1 - p) - (1 - p') = -(p - p') by ring,
      show (1 - q) - (1 - q') = -(q - q') by ring, abs_neg, abs_neg] at h1
    linarith

/-- Uniform supremum bound on `|deMorganPhi θ lam φ x - boolIndicator (eval ...)|` over any set
`K` bounded away from the threshold hyperplanes by distance `δ`. -/
theorem sSup_abs_deMorganPhi_sub_eval_le {ι : Type*} (θ : ι → ℝ) {lam δ : ℝ}
    (φ : PropositionalLogic.PropFormula ι) (K : Set (ι → ℝ))
    (hlam : 0 ≤ lam) (hK : ∀ x ∈ K, ∀ j, δ ≤ |x j - θ j|) :
    sSup ((fun x ↦ |deMorganPhi θ lam φ x -
        boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)|) '' K) ≤
      (literalCount φ : ℝ) * Real.exp (-(lam * δ)) :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact abs_deMorganPhi_sub_eval_le θ φ x hlam (hK x hx))
    (by positivity)

/-- Uniform exponential convergence of `deMorganPhi` to Boolean evaluation as `lam → ∞` on any
set `K` separated from the threshold hyperplanes by `δ > 0` (Proposition 4.1(ii)). -/
theorem deMorganPhi_tendsto_eval_uniform {ι : Type*} (θ : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (K : Set (ι → ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hK : ∀ x ∈ K, ∀ j, δ ≤ |x j - θ j|) :
    Tendsto (fun lam ↦ sSup ((fun x ↦ |deMorganPhi θ lam φ x -
        boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)|) '' K))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun lam : ℝ ↦ (literalCount φ : ℝ) * Real.exp (-(lam * δ)))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * δ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
    simpa using h2.const_mul (literalCount φ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · exact Filter.Eventually.of_forall fun lam ↦ Real.sSup_nonneg fun y hy ↦ by
      rcases hy with ⟨x, _, rfl⟩; exact abs_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact sSup_abs_deMorganPhi_sub_eval_le θ φ K hlam hK

/-- Pointwise convergence of `deMorganPhi` to Boolean evaluation as `lam → ∞` at every state
`x` off the threshold hyperplanes (`∀ j, x j ≠ θ j`). -/
theorem tendsto_deMorganPhi_atTop {ι : Type*} (θ : ι → ℝ)
    (φ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) (hx : ∀ j, x j ≠ θ j) :
    Tendsto (fun lam ↦ deMorganPhi θ lam φ x) atTop
      (𝓝 (boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ))) := by
  induction φ with
  | top | bot => simp
  | var j =>
    simp only [deMorganPhi_var, PropositionalLogic.eval_var]
    have hfun : (fun lam ↦ logisticPos (x j) (θ j) lam) =
        Real.sigmoid ∘ fun lam ↦ lam * (x j - θ j) :=
      funext fun lam ↦ logisticPos_def (x j) (θ j) lam
    rw [hfun]
    rcases lt_or_gt_of_ne (hx j) with hlt | hgt
    · rw [(thresholdDisc_eq_false_iff θ x j).mpr (le_of_lt hlt), boolIndicator_false]
      exact Real.tendsto_sigmoid_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt))
    · rw [(thresholdDisc_eq_true_iff θ x j).mpr hgt, boolIndicator_true]
      exact Real.tendsto_sigmoid_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hgt))
  | neg φ ih =>
    simp only [deMorganPhi_neg, PropositionalLogic.eval_neg, boolIndicator_not]
    exact tendsto_const_nhds.sub ih
  | and φ ψ ih₁ ih₂ =>
    simp only [deMorganPhi_and, PropositionalLogic.eval_and, boolIndicator_and]
    exact ih₁.mul ih₂
  | or φ ψ ih₁ ih₂ =>
    simp only [deMorganPhi_or, PropositionalLogic.eval_or, boolIndicator_or]
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub ih₁).mul (tendsto_const_nhds.sub ih₂))

/-- De Morgan duality for negated conjunctions (Proposition 4.1(iii)). -/
theorem deMorganPhiVec_neg_and {ι : Type*} (θ lam : ι → ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.neg (.and φ ψ)) x =
      deMorganPhiVec θ lam (.or (.neg φ) (.neg ψ)) x := by
  simp only [deMorganPhiVec_neg, deMorganPhiVec_and, deMorganPhiVec_or]; ring

/-- De Morgan duality for negated disjunctions (Proposition 4.1(iii)). -/
theorem deMorganPhiVec_neg_or {ι : Type*} (θ lam : ι → ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.neg (.or φ ψ)) x =
      deMorganPhiVec θ lam (.and (.neg φ) (.neg ψ)) x := by
  simp only [deMorganPhiVec_neg, deMorganPhiVec_or, deMorganPhiVec_and]; ring

theorem deMorganPhi_neg_and {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.neg (.and φ ψ)) x =
      deMorganPhi θ lam (.or (.neg φ) (.neg ψ)) x :=
  deMorganPhiVec_neg_and θ (fun _ ↦ lam) φ ψ x

theorem deMorganPhi_neg_or {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhi θ lam (.neg (.or φ ψ)) x =
      deMorganPhi θ lam (.and (.neg φ) (.neg ψ)) x :=
  deMorganPhiVec_neg_or θ (fun _ ↦ lam) φ ψ x

/-- Multi-clause De Morgan OR product formula (eq. (9)):
$\Phi(\bigvee_k C_k) = 1 - \prod_k (1 - \Phi(C_k))$. -/
theorem deMorganPhiVec_disjList {ι : Type*} (θ lam : ι → ℝ)
    (L : List (PropositionalLogic.PropFormula ι)) (x : ι → ℝ) :
    deMorganPhiVec θ lam (PropositionalLogic.disjList L) x =
      1 - (L.map (fun ψ ↦ 1 - deMorganPhiVec θ lam ψ x)).prod := by
  induction L with
  | nil => simp [PropositionalLogic.disjList_nil]
  | cons ψ tl ih =>
    rw [PropositionalLogic.disjList_cons, deMorganPhiVec_or, ih, List.map_cons, List.prod_cons]
    ring

/-- Multi-clause AND product formula: $\Phi(\bigwedge_k C_k) = \prod_k \Phi(C_k)$. -/
theorem deMorganPhiVec_conjList {ι : Type*} (θ lam : ι → ℝ)
    (L : List (PropositionalLogic.PropFormula ι)) (x : ι → ℝ) :
    deMorganPhiVec θ lam (PropositionalLogic.conjList L) x =
      (L.map (fun ψ ↦ deMorganPhiVec θ lam ψ x)).prod := by
  induction L with
  | nil => simp [PropositionalLogic.conjList_nil]
  | cons ψ tl ih =>
    rw [PropositionalLogic.conjList_cons, deMorganPhiVec_and, ih, List.map_cons, List.prod_cons]

theorem deMorganPhi_disjList {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (L : List (PropositionalLogic.PropFormula ι)) (x : ι → ℝ) :
    deMorganPhi θ lam (PropositionalLogic.disjList L) x =
      1 - (L.map (fun ψ ↦ 1 - deMorganPhi θ lam ψ x)).prod :=
  deMorganPhiVec_disjList θ (fun _ ↦ lam) L x

theorem deMorganPhi_conjList {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (L : List (PropositionalLogic.PropFormula ι)) (x : ι → ℝ) :
    deMorganPhi θ lam (PropositionalLogic.conjList L) x =
      (L.map (fun ψ ↦ deMorganPhi θ lam ψ x)).prod :=
  deMorganPhiVec_conjList θ (fun _ ↦ lam) L x

/-- Exact distributivity defect of `deMorganPhiVec`:
$\Phi(\varphi \wedge (\psi \vee \chi)) - \Phi((\varphi \wedge \psi) \vee (\varphi \wedge \chi))
= p(p - 1)qr$. -/
theorem deMorganPhiVec_distrib_diff {ι : Type*} (θ lam : ι → ℝ)
    (φ ψ χ : PropositionalLogic.PropFormula ι) (x : ι → ℝ) :
    deMorganPhiVec θ lam (.and φ (.or ψ χ)) x -
        deMorganPhiVec θ lam (.or (.and φ ψ) (.and φ χ)) x =
      deMorganPhiVec θ lam φ x * (deMorganPhiVec θ lam φ x - 1) *
        deMorganPhiVec θ lam ψ x * deMorganPhiVec θ lam χ x := by
  simp only [deMorganPhiVec_and, deMorganPhiVec_or]; ring

/-- Strict non-distributivity of `deMorganPhiVec` on `(0, 1)`. -/
theorem deMorganPhiVec_distrib_lt {ι : Type*} (θ lam : ι → ℝ)
    {φ ψ χ : PropositionalLogic.PropFormula ι} {x : ι → ℝ}
    (hp : deMorganPhiVec θ lam φ x ∈ Ioo (0 : ℝ) 1)
    (hq : deMorganPhiVec θ lam ψ x ∈ Ioo (0 : ℝ) 1)
    (hr : deMorganPhiVec θ lam χ x ∈ Ioo (0 : ℝ) 1) :
    deMorganPhiVec θ lam (.and φ (.or ψ χ)) x <
      deMorganPhiVec θ lam (.or (.and φ ψ) (.and φ χ)) x := by
  have hdiff := deMorganPhiVec_distrib_diff θ lam φ ψ χ x
  have h2 : 0 < deMorganPhiVec θ lam φ x * deMorganPhiVec θ lam ψ x *
      deMorganPhiVec θ lam χ x := mul_pos (mul_pos hp.1 hq.1) hr.1
  nlinarith [hp.2]

/-- Non-idempotence of `deMorganPhiVec`: $\Phi(\varphi \wedge \varphi) \neq \Phi(\varphi)$
whenever $\Phi(\varphi) \in (0, 1)$. -/
theorem deMorganPhiVec_idempotent_ne {ι : Type*} (θ lam : ι → ℝ)
    {φ : PropositionalLogic.PropFormula ι} {x : ι → ℝ}
    (hp : deMorganPhiVec θ lam φ x ∈ Ioo (0 : ℝ) 1) :
    deMorganPhiVec θ lam (.and φ φ) x ≠ deMorganPhiVec θ lam φ x := by
  rw [deMorganPhiVec_and]
  exact ne_of_lt (by nlinarith [hp.1, hp.2])

/-- **Proposition 4.1 (`prop:demorgan`)**: Structural properties of the recursive De Morgan
logistic map $\Phi$ — (i) range and strict interiority, (ii) pointwise and uniform exponential
Boolean convergence, and (iii) De Morgan duality and multi-clause OR product formula. -/
theorem proposition_demorgan {ι : Type*} (θ : ι → ℝ) (lam : ℝ)
    (φ ψ : PropositionalLogic.PropFormula ι) (L : List (PropositionalLogic.PropFormula ι))
    (x : ι → ℝ) :
    (deMorganPhi θ lam φ x ∈ Icc (0 : ℝ) 1 ∧
      (¬ PropositionalLogic.IsTautology φ → PropositionalLogic.IsSatisfiable φ →
        deMorganPhi θ lam φ x ∈ Ioo (0 : ℝ) 1)) ∧
    ((∀ j, x j ≠ θ j) →
      Tendsto (fun l ↦ deMorganPhi θ l φ x) atTop
        (𝓝 (boolIndicator (PropositionalLogic.eval (thresholdDisc θ x) φ)))) ∧
    (∀ (K : Set (ι → ℝ)) (δ : ℝ), 0 < δ → (∀ y ∈ K, ∀ j, δ ≤ |y j - θ j|) →
      (∀ l ≥ 0, sSup ((fun y ↦ |deMorganPhi θ l φ y -
          boolIndicator (PropositionalLogic.eval (thresholdDisc θ y) φ)|) '' K) ≤
        (literalCount φ : ℝ) * Real.exp (-(l * δ))) ∧
      Tendsto (fun l ↦ sSup ((fun y ↦ |deMorganPhi θ l φ y -
          boolIndicator (PropositionalLogic.eval (thresholdDisc θ y) φ)|) '' K))
        atTop (𝓝 0)) ∧
    (deMorganPhi θ lam (.neg (.and φ ψ)) x = deMorganPhi θ lam (.or (.neg φ) (.neg ψ)) x ∧
      deMorganPhi θ lam (.neg (.or φ ψ)) x = deMorganPhi θ lam (.and (.neg φ) (.neg ψ)) x ∧
      deMorganPhi θ lam (PropositionalLogic.disjList L) x =
        1 - (L.map (fun χ ↦ 1 - deMorganPhi θ lam χ x)).prod) :=
  ⟨⟨deMorganPhi_mem_Icc θ lam φ x, fun ht hs ↦ deMorganPhi_mem_Ioo_of_nonconst θ lam ht hs x⟩,
    fun hx ↦ tendsto_deMorganPhi_atTop θ φ x hx,
    fun K _ hδ hK ↦ ⟨fun _ hl ↦ sSup_abs_deMorganPhi_sub_eval_le θ φ K hl hK,
      deMorganPhi_tendsto_eval_uniform θ φ K hδ hK⟩,
    ⟨deMorganPhi_neg_and θ lam φ ψ x, deMorganPhi_neg_or θ lam φ ψ x,
      deMorganPhi_disjList θ lam L x⟩⟩

/-! ### Section 3: Smoothness, Explicit Gradient, and Lipschitz Bounds on `Fin N → ℝ` -/

/-- Smoothness ($C^\infty$) of `deMorganPhiVec θ lam φ` on `Fin N → ℝ`. -/
theorem contDiff_deMorganPhiVec {N : ℕ} (θ lam : Fin N → ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) :
    ContDiff ℝ (⊤ : ℕ∞) (deMorganPhiVec θ lam φ) := by
  induction φ with
  | top =>
    rw [show deMorganPhiVec θ lam .top = fun _ ↦ (1 : ℝ) from funext (deMorganPhiVec_top θ lam)]
    exact contDiff_const
  | bot =>
    rw [show deMorganPhiVec θ lam .bot = fun _ ↦ (0 : ℝ) from funext (deMorganPhiVec_bot θ lam)]
    exact contDiff_const
  | var j =>
    rw [show deMorganPhiVec θ lam (.var j) =
        (fun t ↦ logisticPos t (θ j) (lam j)) ∘ (fun x : Fin N → ℝ ↦ x j) from
      funext (deMorganPhiVec_var θ lam j)]
    exact (contDiff_logisticPos (θ j) (lam j)).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j)
  | neg φ ih =>
    rw [show deMorganPhiVec θ lam (.neg φ) = fun x ↦ 1 - deMorganPhiVec θ lam φ x from
      funext (deMorganPhiVec_neg θ lam φ)]
    exact contDiff_const.sub ih
  | and φ ψ ih₁ ih₂ =>
    rw [show deMorganPhiVec θ lam (.and φ ψ) =
        fun x ↦ deMorganPhiVec θ lam φ x * deMorganPhiVec θ lam ψ x from
      funext (deMorganPhiVec_and θ lam φ ψ)]
    exact ih₁.mul ih₂
  | or φ ψ ih₁ ih₂ =>
    rw [show deMorganPhiVec θ lam (.or φ ψ) =
        fun x ↦ 1 - (1 - deMorganPhiVec θ lam φ x) * (1 - deMorganPhiVec θ lam ψ x) from
      funext (deMorganPhiVec_or θ lam φ ψ)]
    exact contDiff_const.sub ((contDiff_const.sub ih₁).mul (contDiff_const.sub ih₂))

/-- Smoothness ($C^\infty$) of `deMorganPhi θ lam φ` on `Fin N → ℝ`. -/
theorem contDiff_deMorganPhi {N : ℕ} (θ : Fin N → ℝ) (lam : ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) :
    ContDiff ℝ (⊤ : ℕ∞) (deMorganPhi θ lam φ) :=
  contDiff_deMorganPhiVec θ (fun _ ↦ lam) φ

/-- Explicit closed-form partial derivative $\partial \Phi(\varphi)(x) / \partial x_j$ of the
recursive De Morgan map on `Fin N → ℝ`. -/
noncomputable def deMorganGrad {N : ℕ} (θ lam : Fin N → ℝ) :
    PropositionalLogic.PropFormula (Fin N) → (Fin N → ℝ) → Fin N → ℝ
  | .top, _, _ => 0
  | .bot, _, _ => 0
  | .var k, x, j =>
      if j = k then
        lam k * logisticPos (x k) (θ k) (lam k) * (1 - logisticPos (x k) (θ k) (lam k))
      else 0
  | .neg φ, x, j => -deMorganGrad θ lam φ x j
  | .and φ ψ, x, j =>
      deMorganGrad θ lam φ x j * deMorganPhiVec θ lam ψ x +
        deMorganPhiVec θ lam φ x * deMorganGrad θ lam ψ x j
  | .or φ ψ, x, j =>
      deMorganGrad θ lam φ x j * (1 - deMorganPhiVec θ lam ψ x) +
        (1 - deMorganPhiVec θ lam φ x) * deMorganGrad θ lam ψ x j

@[simp] theorem deMorganGrad_top {N : ℕ} (θ lam : Fin N → ℝ) (x : Fin N → ℝ) (j : Fin N) :
    deMorganGrad θ lam .top x j = 0 := by rfl

@[simp] theorem deMorganGrad_bot {N : ℕ} (θ lam : Fin N → ℝ) (x : Fin N → ℝ) (j : Fin N) :
    deMorganGrad θ lam .bot x j = 0 := by rfl

@[simp] theorem deMorganGrad_var {N : ℕ} (θ lam : Fin N → ℝ) (k : Fin N) (x : Fin N → ℝ)
    (j : Fin N) :
    deMorganGrad θ lam (.var k) x j =
      if j = k then
        lam k * logisticPos (x k) (θ k) (lam k) * (1 - logisticPos (x k) (θ k) (lam k))
      else 0 := by rfl

@[simp] theorem deMorganGrad_neg {N : ℕ} (θ lam : Fin N → ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (j : Fin N) :
    deMorganGrad θ lam (.neg φ) x j = -deMorganGrad θ lam φ x j := by rfl

@[simp] theorem deMorganGrad_and {N : ℕ} (θ lam : Fin N → ℝ)
    (φ ψ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (j : Fin N) :
    deMorganGrad θ lam (.and φ ψ) x j =
      deMorganGrad θ lam φ x j * deMorganPhiVec θ lam ψ x +
        deMorganPhiVec θ lam φ x * deMorganGrad θ lam ψ x j := by rfl

@[simp] theorem deMorganGrad_or {N : ℕ} (θ lam : Fin N → ℝ)
    (φ ψ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (j : Fin N) :
    deMorganGrad θ lam (.or φ ψ) x j =
      deMorganGrad θ lam φ x j * (1 - deMorganPhiVec θ lam ψ x) +
        (1 - deMorganPhiVec θ lam φ x) * deMorganGrad θ lam ψ x j := by rfl

/-- Exact Fréchet derivative of `deMorganPhiVec θ lam φ` at `x : Fin N → ℝ` in terms of
`deMorganGrad`. -/
theorem hasFDerivAt_deMorganPhiVec {N : ℕ} (θ lam : Fin N → ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) :
    HasFDerivAt (deMorganPhiVec θ lam φ)
      (∑ j : Fin N, deMorganGrad θ lam φ x j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) x := by
  induction φ with
  | top =>
    rw [show deMorganPhiVec θ lam .top = fun _ ↦ (1 : ℝ) from funext (deMorganPhiVec_top θ lam)]
    simpa using hasFDerivAt_const (1 : ℝ) x
  | bot =>
    rw [show deMorganPhiVec θ lam .bot = fun _ ↦ (0 : ℝ) from funext (deMorganPhiVec_bot θ lam)]
    simpa using hasFDerivAt_const (0 : ℝ) x
  | var k =>
    rw [show deMorganPhiVec θ lam (.var k) =
        (fun t ↦ logisticPos t (θ k) (lam k)) ∘
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k) from
      funext (deMorganPhiVec_var θ lam k)]
    have hd := (hasDerivAt_logisticPos (x k) (θ k) (lam k)).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).hasFDerivAt
    convert hd using 1
    ext v
    simp [Finset.sum_ite_eq']
  | neg φ ih =>
    rw [show deMorganPhiVec θ lam (.neg φ) = fun y ↦ 1 - deMorganPhiVec θ lam φ y from
      funext (deMorganPhiVec_neg θ lam φ)]
    have hd := (hasFDerivAt_const (1 : ℝ) x).sub ih
    convert hd using 1
    ext v
    simp
  | and φ ψ ih₁ ih₂ =>
    rw [show deMorganPhiVec θ lam (.and φ ψ) =
        fun y ↦ deMorganPhiVec θ lam φ y * deMorganPhiVec θ lam ψ y from
      funext (deMorganPhiVec_and θ lam φ ψ)]
    have hd := ih₁.mul ih₂
    convert hd using 1
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      deMorganGrad_and, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  | or φ ψ ih₁ ih₂ =>
    rw [show deMorganPhiVec θ lam (.or φ ψ) =
        fun y ↦ 1 - (1 - deMorganPhiVec θ lam φ y) * (1 - deMorganPhiVec θ lam ψ y) from
      funext (deMorganPhiVec_or θ lam φ ψ)]
    have h1 := (hasFDerivAt_const (1 : ℝ) x).sub ih₁
    have h2 := (hasFDerivAt_const (1 : ℝ) x).sub ih₂
    have hd := (hasFDerivAt_const (1 : ℝ) x).sub (h1.mul h2)
    convert hd using 1
    ext v
    simp only [sub_apply, add_apply, smul_apply, sum_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, deMorganGrad_or, Pi.sub_apply]
    simp only [zero_sub, mul_neg, neg_add, neg_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Exact Fréchet derivative of `deMorganPhi θ lam φ` at `x : Fin N → ℝ`. -/
theorem hasFDerivAt_deMorganPhi {N : ℕ} (θ : Fin N → ℝ) (lam : ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) :
    HasFDerivAt (deMorganPhi θ lam φ)
      (∑ j : Fin N, deMorganGrad θ (fun _ ↦ lam) φ x j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) x :=
  hasFDerivAt_deMorganPhiVec θ (fun _ ↦ lam) φ x

/-- Operator norm bound for `∑ j, g j • proj j` on `Fin N → ℝ` (with the `ℓ^∞` norm): its
operator norm is bounded by `∑ j, |g j|`. -/
theorem opNorm_sum_proj_le {N : ℕ} (g : Fin N → ℝ) :
    ‖∑ j : Fin N, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j‖ ≤
      ∑ j : Fin N, |g j| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  intro v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs]
  calc |∑ j : Fin N, g j * v j|
      ≤ ∑ j : Fin N, |g j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |g j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin N, |g j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _)
    _ = (∑ j : Fin N, |g j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- Unified `ℓ¹`-gradient bound for `deMorganGrad`: if every coordinate logistic derivative is
bounded in absolute value by `M`, then `∑ j, |deMorganGrad θ lam φ x j| ≤ literalCount φ * M`. -/
theorem sum_abs_deMorganGrad_le {N : ℕ} (θ lam : Fin N → ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) {M : ℝ}
    (hvar : ∀ k : Fin N,
      |lam k * logisticPos (x k) (θ k) (lam k) * (1 - logisticPos (x k) (θ k) (lam k))| ≤ M) :
    ∑ j : Fin N, |deMorganGrad θ lam φ x j| ≤ (literalCount φ : ℝ) * M := by
  induction φ with
  | top | bot => simp
  | var k =>
    simp only [deMorganGrad_var, literalCount_var, Nat.cast_one, one_mul]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simpa using hvar k
  | neg φ ih => simpa [deMorganGrad_neg, abs_neg, literalCount_neg] using ih
  | and φ ψ ih₁ ih₂ =>
    simp only [deMorganGrad_and, literalCount_and, Nat.cast_add]
    have hsum := sum_abs_weighted_add_le (deMorganGrad θ lam φ x) (deMorganGrad θ lam ψ x)
      (deMorganPhiVec_mem_Icc θ lam φ x) (deMorganPhiVec_mem_Icc θ lam ψ x)
    linarith
  | or φ ψ ih₁ ih₂ =>
    simp only [deMorganGrad_or, literalCount_or, Nat.cast_add]
    have hφ := deMorganPhiVec_mem_Icc θ lam φ x
    have hψ := deMorganPhiVec_mem_Icc θ lam ψ x
    have hsum := sum_abs_weighted_add_le (deMorganGrad θ lam φ x) (deMorganGrad θ lam ψ x)
      ⟨sub_nonneg.mpr hφ.2, by linarith [hφ.1]⟩ ⟨sub_nonneg.mpr hψ.2, by linarith [hψ.1]⟩
    linarith

/-- Global `ℓ¹`-gradient bound for `deMorganGrad` with per-variable steepnesses `lam j ≥ 0`. -/
theorem sum_abs_deMorganGrad_le_global {N : ℕ} (θ lam : Fin N → ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) :
    ∑ j : Fin N, |deMorganGrad θ lam φ x j| ≤
      (literalCount φ : ℝ) * (⨆ j : Fin N, lam j / 4) := by
  apply sum_abs_deMorganGrad_le
  intro k
  have hd : |lam k * logisticPos (x k) (θ k) (lam k) *
      (1 - logisticPos (x k) (θ k) (lam k))| ≤ lam k / 4 := by
    simpa [deriv_logisticPos] using abs_deriv_logisticPos_le (x := x k) (θ := θ k) (hlam k)
  exact le_trans hd (le_iSup_fin (fun j ↦ lam j / 4) k)

/-- Global `ℓ¹`-gradient bound for `deMorganGrad` with uniform steepness `lam ≥ 0`. -/
theorem sum_abs_deMorganGrad_const_le {N : ℕ} (θ : Fin N → ℝ) {lam : ℝ}
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (hlam : 0 ≤ lam) :
    ∑ j : Fin N, |deMorganGrad θ (fun _ ↦ lam) φ x j| ≤
      (literalCount φ : ℝ) * (lam / 4) := by
  apply sum_abs_deMorganGrad_le
  intro k
  simpa [deriv_logisticPos] using abs_deriv_logisticPos_le (x := x k) (θ := θ k) hlam

/-- Exponentially small `ℓ¹`-gradient bound for `deMorganGrad` at states separated by at least
`δ` from every threshold hyperplane. -/
theorem sum_abs_deMorganGrad_le_of_sep {N : ℕ} (θ : Fin N → ℝ) {lam δ : ℝ}
    (φ : PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ)
    (hlam : 0 < lam) (hsep : ∀ j, δ ≤ |x j - θ j|) :
    ∑ j : Fin N, |deMorganGrad θ (fun _ ↦ lam) φ x j| ≤
      (literalCount φ : ℝ) * lam * Real.exp (-(lam * δ)) := by
  rw [mul_assoc]
  apply sum_abs_deMorganGrad_le
  intro k
  have hp := logisticPos_nonneg (x k) (θ k) lam
  have hp1 := logisticPos_le_one (x k) (θ k) lam
  have h1p : 0 ≤ 1 - logisticPos (x k) (θ k) lam := sub_nonneg.mpr hp1
  rw [abs_of_nonneg (by positivity)]
  by_cases hle : θ k ≤ x k
  · have hδ : δ ≤ x k - θ k := by
      have hk := hsep k
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hk
    have hneg : 1 - logisticPos (x k) (θ k) lam ≤ Real.exp (-(lam * δ)) := by
      rw [← logisticNeg_eq_one_sub_logisticPos, logisticNeg_eq_inv]
      exact le_trans inv_one_add_exp_le_exp_neg (Real.exp_le_exp.mpr (by nlinarith))
    calc lam * logisticPos (x k) (θ k) lam * (1 - logisticPos (x k) (θ k) lam)
        ≤ lam * 1 * Real.exp (-(lam * δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp1 (le_of_lt hlam)) hneg h1p (by positivity)
      _ = lam * Real.exp (-(lam * δ)) := by ring
  · have hlt : x k < θ k := not_le.mp hle
    have hδ : δ ≤ θ k - x k := by
      have hk := hsep k
      rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hk
    have hpos : logisticPos (x k) (θ k) lam ≤ Real.exp (-(lam * δ)) := by
      rw [logisticPos_eq_inv, show -(lam * (x k - θ k)) = lam * (θ k - x k) by ring]
      exact le_trans inv_one_add_exp_le_exp_neg (Real.exp_le_exp.mpr (by nlinarith))
    calc lam * logisticPos (x k) (θ k) lam * (1 - logisticPos (x k) (θ k) lam)
        ≤ lam * Real.exp (-(lam * δ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpos (le_of_lt hlam)) (by linarith) h1p
            (by positivity)
      _ = lam * Real.exp (-(lam * δ)) := by ring

/-- Global Lipschitz bound for `deMorganPhiVec θ lam φ` on `Fin N → ℝ` (in the `ℓ^∞` norm). -/
theorem abs_deMorganPhiVec_sub_le {N : ℕ} (θ lam : Fin N → ℝ)
    (φ : PropositionalLogic.PropFormula (Fin N)) (hlam : ∀ j, 0 ≤ lam j) (x y : Fin N → ℝ) :
    |deMorganPhiVec θ lam φ x - deMorganPhiVec θ lam φ y| ≤
      (literalCount φ : ℝ) * (⨆ j : Fin N, lam j / 4) * ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := deMorganPhiVec θ lam φ)
    (f' := fun z ↦ ∑ j : Fin N, deMorganGrad θ lam φ z j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
    (s := Set.univ) (C := (literalCount φ : ℝ) * (⨆ j : Fin N, lam j / 4))
    (fun z _ ↦ (hasFDerivAt_deMorganPhiVec θ lam φ z).hasFDerivWithinAt)
    (fun z _ ↦ le_trans (opNorm_sum_proj_le _) (sum_abs_deMorganGrad_le_global θ lam φ z hlam))
    convex_univ (mem_univ y) (mem_univ x)

/-- Global Lipschitz bound for `deMorganPhi θ lam φ` on `Fin N → ℝ` (in the `ℓ^∞` norm). -/
theorem abs_deMorganPhi_sub_le {N : ℕ} (θ : Fin N → ℝ) {lam : ℝ}
    (φ : PropositionalLogic.PropFormula (Fin N)) (hlam : 0 ≤ lam) (x y : Fin N → ℝ) :
    |deMorganPhi θ lam φ x - deMorganPhi θ lam φ y| ≤
      (literalCount φ : ℝ) * (lam / 4) * ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := deMorganPhi θ lam φ)
    (f' := fun z ↦ ∑ j : Fin N, deMorganGrad θ (fun _ ↦ lam) φ z j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
    (s := Set.univ) (C := (literalCount φ : ℝ) * (lam / 4))
    (fun z _ ↦ (hasFDerivAt_deMorganPhi θ lam φ z).hasFDerivWithinAt)
    (fun z _ ↦ le_trans (opNorm_sum_proj_le _) (sum_abs_deMorganGrad_const_le θ φ z hlam))
    convex_univ (mem_univ y) (mem_univ x)

/-- Exponentially small local Lipschitz bound for `deMorganPhi θ lam φ` on any convex set `S`
separated by at least `δ` from every threshold hyperplane. -/
theorem abs_deMorganPhi_sub_le_on_convex {N : ℕ} (θ : Fin N → ℝ) {lam δ : ℝ}
    (φ : PropositionalLogic.PropFormula (Fin N)) {S : Set (Fin N → ℝ)}
    (hS : Convex ℝ S) (hlam : 0 < lam)
    (hsep : ∀ z ∈ S, ∀ j, δ ≤ |z j - θ j|) {x y : Fin N → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |deMorganPhi θ lam φ x - deMorganPhi θ lam φ y| ≤
      (literalCount φ : ℝ) * lam * Real.exp (-(lam * δ)) * ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := deMorganPhi θ lam φ)
    (f' := fun z ↦ ∑ j : Fin N, deMorganGrad θ (fun _ ↦ lam) φ z j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
    (s := S) (C := (literalCount φ : ℝ) * lam * Real.exp (-(lam * δ)))
    (fun z _ ↦ (hasFDerivAt_deMorganPhi θ lam φ z).hasFDerivWithinAt)
    (fun z hz ↦ le_trans (opNorm_sum_proj_le _)
      (sum_abs_deMorganGrad_le_of_sep θ φ z hlam (hsep z hz)))
    hS hy hx

/-! ### Boolean-Derived Multi-Gene ODE Well-Posedness and Box Forward Invariance -/

/-- Vector field of a general Boolean-derived logistic multi-gene network (eq. (6)):
`F(x)_i = κ_i Φ(φ_i)(x) - γ_i x_i`. -/
noncomputable def booleanSystemField {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  κ i * deMorganPhiVec θ lam (φ i) x - γ i * x i

theorem booleanSystemField_def {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    booleanSystemField κ γ θ lam φ x i =
      κ i * deMorganPhiVec θ lam (φ i) x - γ i * x i := by rfl

@[simp] theorem booleanSystemField_apply {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    booleanSystemField κ γ θ lam φ x i =
      κ i * deMorganPhiVec θ lam (φ i) x - γ i * x i := by rfl

/-- Smoothness ($C^\infty$) of `booleanSystemField`. -/
theorem contDiff_booleanSystemField {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    ContDiff ℝ (⊤ : ℕ∞) (booleanSystemField κ γ θ lam φ) := by
  rw [contDiff_pi]
  intro i
  exact (contDiff_const.mul (contDiff_deMorganPhiVec θ lam (φ i))).sub
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i))

/-- Global Lipschitz estimate for `booleanSystemField` in the `ℓ^∞` norm on `Fin N → ℝ`. -/
theorem booleanSystemField_lipschitz {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N))
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 ≤ γ i) (hlam : ∀ j, 0 ≤ lam j)
    (x y : Fin N → ℝ) :
    ‖booleanSystemField κ γ θ lam φ x - booleanSystemField κ γ θ lam φ y‖ ≤
      (⨆ i : Fin N,
        (γ i + κ i * (literalCount (φ i) : ℝ) * (⨆ j : Fin N, lam j / 4))) * ‖x - y‖ := by
  set M : ℝ := ⨆ j : Fin N, lam j / 4
  set L : ℝ := ⨆ i : Fin N, (γ i + κ i * (literalCount (φ i) : ℝ) * M)
  have hM : 0 ≤ M := Real.iSup_nonneg fun j ↦ by linarith [hlam j]
  have hL : 0 ≤ L := Real.iSup_nonneg fun i ↦ by
    have h1 := hγ i; have h2 := hκ i; positivity
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))]
  intro i
  simp only [Pi.sub_apply, booleanSystemField_apply, Real.norm_eq_abs]
  rw [show (κ i * deMorganPhiVec θ lam (φ i) x - γ i * x i) -
      (κ i * deMorganPhiVec θ lam (φ i) y - γ i * y i) =
      κ i * (deMorganPhiVec θ lam (φ i) x - deMorganPhiVec θ lam (φ i) y) -
        γ i * (x i - y i) by ring]
  have hphi := abs_deMorganPhiVec_sub_le θ lam (φ i) hlam x y
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i
  have hLi : γ i + κ i * (literalCount (φ i) : ℝ) * M ≤ L :=
    le_iSup_fin (fun k ↦ γ k + κ k * (literalCount (φ k) : ℝ) * M) i
  calc |κ i * (deMorganPhiVec θ lam (φ i) x - deMorganPhiVec θ lam (φ i) y) -
          γ i * (x i - y i)|
      ≤ |κ i * (deMorganPhiVec θ lam (φ i) x - deMorganPhiVec θ lam (φ i) y)| +
          |γ i * (x i - y i)| := abs_sub _ _
    _ = κ i * |deMorganPhiVec θ lam (φ i) x - deMorganPhiVec θ lam (φ i) y| +
          γ i * |x i - y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hκ i), abs_of_nonneg (hγ i)]
    _ ≤ κ i * ((literalCount (φ i) : ℝ) * M * ‖x - y‖) + γ i * ‖x - y‖ := by
        have h1 := mul_le_mul_of_nonneg_left hphi (hκ i)
        have h2 := mul_le_mul_of_nonneg_left hcoord (hγ i)
        linarith
    _ = (γ i + κ i * (literalCount (φ i) : ℝ) * M) * ‖x - y‖ := by ring
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hLi (norm_nonneg _)

/-- Global existence and uniqueness on `[0, ∞)` for any Boolean-derived logistic multi-gene ODE
system. -/
theorem booleanSystem_existsUnique_global_solution {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N))
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 ≤ γ i) (hlam : ∀ j, 0 ≤ lam j) (x₀ : Fin N → ℝ) :
    ∃ x : ℝ → (Fin N → ℝ),
      ODE.IsGlobalODESolutionIci (fun _ ↦ booleanSystemField κ γ θ lam φ) x₀ x ∧
      ∀ y : ℝ → (Fin N → ℝ),
        ODE.IsGlobalODESolutionIci (fun _ ↦ booleanSystemField κ γ θ lam φ) x₀ y →
        EqOn y x (Ici 0) := by
  exact @ODE.existsUnique_isGlobalODESolutionIci (Fin N → ℝ) _ _
    (FiniteDimensional.completeSpace ℝ (Fin N → ℝ))
    (fun _ ↦ booleanSystemField κ γ θ lam φ)
    (fun _ ↦ ⨆ i : Fin N,
      (γ i + κ i * (literalCount (φ i) : ℝ) * (⨆ j : Fin N, lam j / 4)))
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ booleanSystemField_lipschitz κ γ θ lam φ hκ hγ hlam u v) x₀

/-- Forward invariance of the box $\prod_i [0, \kappa_i / \gamma_i]$ for any Boolean-derived
logistic multi-gene ODE system. -/
theorem booleanSystem_box_forward_invariant {N : ℕ} (κ γ θ lam : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N))
    (hκ : ∀ i, 0 < κ i) (hγ : ∀ i, 0 < γ i)
    {x₀ : Fin N → ℝ} {x : ℝ → (Fin N → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ booleanSystemField κ γ θ lam φ) x₀ x)
    (hx₀ : ∀ i, x₀ i ∈ Icc (0 : ℝ) (κ i / γ i)) :
    ∀ t ≥ 0, ∀ i, x t i ∈ Icc (0 : ℝ) (κ i / γ i) := by
  intro t ht i
  exact scalar_ode_forward_invariant_Icc (hκ i) (hγ i)
    ((contDiff_deMorganPhiVec θ lam (φ i)).continuous.comp_continuousOn hx.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt hs) i)
    (fun s _ ↦ deMorganPhiVec_mem_Icc θ lam (φ i) (x s))
    (by rw [hx.apply_zero]; exact hx₀ i) ht

/-! ### Section 4: Proposition 4.2 — Parallel Regulation Multi-Gene System -/

/-- A parallel-regulation multi-gene logistic network (Section 4.1, equations (10)–(11)). -/
structure ParallelNetwork (N : ℕ) where
  /-- Maximal production rates $\kappa_i > 0$. -/
  κ : Fin N → ℝ
  /-- Degradation rates $\gamma_i > 0$. -/
  γ : Fin N → ℝ
  /-- Shared logistic steepness $\lambda > 0$. -/
  lam : ℝ
  /-- Activator index sets $\mathcal{A}_i$. -/
  act : Fin N → Finset (Fin N)
  /-- Repressor index sets $\mathcal{R}_i$. -/
  rep : Fin N → Finset (Fin N)
  /-- Activator thresholds $\theta_{ij} > 0$. -/
  θA : Fin N → Fin N → ℝ
  /-- Repressor thresholds $\theta_{ik} > 0$. -/
  θR : Fin N → Fin N → ℝ
  hκ : ∀ i, 0 < κ i
  hγ : ∀ i, 0 < γ i
  hlam : 0 < lam
  hθA : ∀ i j, 0 < θA i j
  hθR : ∀ i k, 0 < θR i k

/-- Parallel-regulation production factor $f_i(x)$ (eq. (10)). -/
noncomputable def parallelPhi {N : ℕ} (net : ParallelNetwork N) (i : Fin N)
    (x : Fin N → ℝ) : ℝ :=
  (∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam) *
    (∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam)

theorem parallelPhi_def {N : ℕ} (net : ParallelNetwork N) (i : Fin N) (x : Fin N → ℝ) :
    parallelPhi net i x =
      (∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam) *
        (∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam) := by rfl

theorem parallelPhi_pos {N : ℕ} (net : ParallelNetwork N) (i : Fin N) (x : Fin N → ℝ) :
    0 < parallelPhi net i x := by
  rw [parallelPhi_def]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ logisticPos_pos _ _ _)
    (Finset.prod_pos fun _ _ ↦ logisticNeg_pos _ _ _)

theorem parallelPhi_nonneg {N : ℕ} (net : ParallelNetwork N) (i : Fin N) (x : Fin N → ℝ) :
    0 ≤ parallelPhi net i x :=
  le_of_lt (parallelPhi_pos net i x)

theorem parallelPhi_le_one {N : ℕ} (net : ParallelNetwork N) (i : Fin N) (x : Fin N → ℝ) :
    parallelPhi net i x ≤ 1 := by
  rw [parallelPhi_def]
  have h1 : ∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ logisticPos_nonneg _ _ _) (fun _ _ ↦ logisticPos_le_one _ _ _)
  have h2 : ∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ logisticNeg_nonneg _ _ _) (fun _ _ ↦ logisticNeg_le_one _ _ _)
  have h20 : 0 ≤ ∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam :=
    Finset.prod_nonneg fun _ _ ↦ logisticNeg_nonneg _ _ _
  nlinarith

theorem parallelPhi_mem_Icc {N : ℕ} (net : ParallelNetwork N) (i : Fin N) (x : Fin N → ℝ) :
    parallelPhi net i x ∈ Icc (0 : ℝ) 1 :=
  ⟨parallelPhi_nonneg net i x, parallelPhi_le_one net i x⟩

theorem parallelPhi_lt_one_of_nonempty {N : ℕ} (net : ParallelNetwork N) (i : Fin N)
    (hne : (net.act i).Nonempty ∨ (net.rep i).Nonempty) (x : Fin N → ℝ) :
    parallelPhi net i x < 1 := by
  rw [parallelPhi_def]
  have hA_pos : 0 < ∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam :=
    Finset.prod_pos fun _ _ ↦ logisticPos_pos _ _ _
  have hA_le : ∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ logisticPos_nonneg _ _ _) (fun _ _ ↦ logisticPos_le_one _ _ _)
  have hR_pos : 0 < ∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam :=
    Finset.prod_pos fun _ _ ↦ logisticNeg_pos _ _ _
  have hR_le : ∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ logisticNeg_nonneg _ _ _) (fun _ _ ↦ logisticNeg_le_one _ _ _)
  rcases hne with hA | hR
  · have := prod_lt_one_of_nonempty (f := fun j ↦ logisticPos (x j) (net.θA i j) net.lam)
      hA (fun _ _ ↦ logisticPos_pos _ _ _) (fun _ _ ↦ logisticPos_lt_one _ _ _)
    nlinarith
  · have := prod_lt_one_of_nonempty (f := fun k ↦ logisticNeg (x k) (net.θR i k) net.lam)
      hR (fun _ _ ↦ logisticNeg_pos _ _ _) (fun _ _ ↦ logisticNeg_lt_one _ _ _)
    nlinarith

/-- Vector field of the parallel-regulation multi-gene logistic system (eq. (11)). -/
noncomputable def parallelField {N : ℕ} (net : ParallelNetwork N)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  net.κ i * parallelPhi net i x - net.γ i * x i

theorem parallelField_def {N : ℕ} (net : ParallelNetwork N) (x : Fin N → ℝ) (i : Fin N) :
    parallelField net x i = net.κ i * parallelPhi net i x - net.γ i * x i := by rfl

@[simp] theorem parallelField_apply {N : ℕ} (net : ParallelNetwork N) (x : Fin N → ℝ)
    (i : Fin N) :
    parallelField net x i = net.κ i * parallelPhi net i x - net.γ i * x i := by rfl

/-- Explicit global Lipschitz constant (eq. (12)):
$L = \max_i (\gamma_i + \kappa_i (\lambda / 4) (|\mathcal{A}_i| + |\mathcal{R}_i|))$ (`0` when
`N = 0`). -/
noncomputable def parallelLipschitzConst {N : ℕ} (net : ParallelNetwork N) : ℝ :=
  ⨆ i : Fin N,
    (net.γ i + net.κ i * (net.lam / 4) * (((net.act i).card : ℝ) + ((net.rep i).card : ℝ)))

theorem parallelLipschitzConst_def {N : ℕ} (net : ParallelNetwork N) :
    parallelLipschitzConst net =
      ⨆ i : Fin N,
        (net.γ i + net.κ i * (net.lam / 4) *
          (((net.act i).card : ℝ) + ((net.rep i).card : ℝ))) := by rfl

theorem parallelLipschitzConst_nonneg {N : ℕ} (net : ParallelNetwork N) :
    0 ≤ parallelLipschitzConst net := by
  rw [parallelLipschitzConst_def]
  exact Real.iSup_nonneg fun i ↦ by
    have hγ := net.hγ i; have hκ := net.hκ i; have hlam := net.hlam; positivity

theorem parallelLipschitzConst_eq_sup' {N : ℕ} [NeZero N] (net : ParallelNetwork N) :
    parallelLipschitzConst net =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦
        net.γ i + net.κ i * (net.lam / 4) *
          (((net.act i).card : ℝ) + ((net.rep i).card : ℝ))) := by
  rw [parallelLipschitzConst_def]
  let f : Fin N → ℝ := fun i ↦
    net.γ i + net.κ i * (net.lam / 4) * (((net.act i).card : ℝ) + ((net.rep i).card : ℝ))
  exact le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup' f (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_iSup_fin f i)

/-- Smoothness ($C^\infty$) of `parallelPhi net i` on `Fin N → ℝ`. -/
theorem contDiff_parallelPhi {N : ℕ} (net : ParallelNetwork N) (i : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (parallelPhi net i) := by
  rw [show parallelPhi net i = fun x : Fin N → ℝ ↦
      (∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam) *
        (∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam) from
    funext fun x ↦ parallelPhi_def net i x]
  refine ContDiff.mul ?_ ?_
  · exact contDiff_prod fun j _ ↦
      (contDiff_logisticPos (net.θA i j) net.lam).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j)
  · exact contDiff_prod fun k _ ↦
      (contDiff_logisticNeg (net.θR i k) net.lam).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) k)

/-- Smoothness ($C^\infty$) of the parallel-regulation vector field (Proposition 4.2(i)). -/
theorem contDiff_parallelField {N : ℕ} (net : ParallelNetwork N) :
    ContDiff ℝ (⊤ : ℕ∞) (parallelField net) := by
  rw [contDiff_pi]
  intro i
  exact (contDiff_const.mul (contDiff_parallelPhi net i)).sub
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i))

/-- Global Lipschitz bound for `parallelPhi net i` in the `ℓ^∞` norm. -/
theorem parallelPhi_lipschitz {N : ℕ} (net : ParallelNetwork N) (i : Fin N)
    (x y : Fin N → ℝ) :
    |parallelPhi net i x - parallelPhi net i y| ≤
      (net.lam / 4) * (((net.act i).card : ℝ) + ((net.rep i).card : ℝ)) * ‖x - y‖ := by
  rw [parallelPhi_def, parallelPhi_def]
  have hA_Icc : ∀ z : Fin N → ℝ,
      (∏ j ∈ net.act i, logisticPos (z j) (net.θA i j) net.lam) ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ logisticPos_nonneg _ _ _,
      Finset.prod_le_one₀ (fun _ _ ↦ logisticPos_nonneg _ _ _)
        (fun _ _ ↦ logisticPos_le_one _ _ _)⟩
  have hR_Icc : ∀ z : Fin N → ℝ,
      (∏ k ∈ net.rep i, logisticNeg (z k) (net.θR i k) net.lam) ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ logisticNeg_nonneg _ _ _,
      Finset.prod_le_one₀ (fun _ _ ↦ logisticNeg_nonneg _ _ _)
        (fun _ _ ↦ logisticNeg_le_one _ _ _)⟩
  have hsplit := abs_mul_sub_mul_le_add
    (∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam)
    (∏ j ∈ net.act i, logisticPos (y j) (net.θA i j) net.lam)
    (∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam)
    (∏ k ∈ net.rep i, logisticNeg (y k) (net.θR i k) net.lam)
    (hA_Icc y) (hR_Icc x)
  have hA_diff :
      |∏ j ∈ net.act i, logisticPos (x j) (net.θA i j) net.lam -
        ∏ j ∈ net.act i, logisticPos (y j) (net.θA i j) net.lam| ≤
        ((net.act i).card : ℝ) * ((net.lam / 4) * ‖x - y‖) :=
    abs_prod_sub_prod_le _ _ _
      (fun _ _ ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩)
      (fun _ _ ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩)
      (fun j _ ↦ le_trans (abs_logisticPos_sub_le (le_of_lt net.hlam) (x j) (y j))
        (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) j)
          (by linarith [net.hlam])))
  have hR_diff :
      |∏ k ∈ net.rep i, logisticNeg (x k) (net.θR i k) net.lam -
        ∏ k ∈ net.rep i, logisticNeg (y k) (net.θR i k) net.lam| ≤
        ((net.rep i).card : ℝ) * ((net.lam / 4) * ‖x - y‖) :=
    abs_prod_sub_prod_le _ _ _
      (fun _ _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩)
      (fun _ _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩)
      (fun k _ ↦ le_trans (abs_logisticNeg_sub_le (le_of_lt net.hlam) (x k) (y k))
        (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) k)
          (by linarith [net.hlam])))
  linarith

/-- Global Lipschitz bound for `parallelField net` with explicit constant
`parallelLipschitzConst net` (Proposition 4.2(i), eq. (12)). -/
theorem parallelField_lipschitz {N : ℕ} (net : ParallelNetwork N) (x y : Fin N → ℝ) :
    ‖parallelField net x - parallelField net y‖ ≤ parallelLipschitzConst net * ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (parallelLipschitzConst_nonneg net) (norm_nonneg _))]
  intro i
  simp only [Pi.sub_apply, parallelField_apply, Real.norm_eq_abs]
  rw [show (net.κ i * parallelPhi net i x - net.γ i * x i) -
      (net.κ i * parallelPhi net i y - net.γ i * y i) =
      net.κ i * (parallelPhi net i x - parallelPhi net i y) - net.γ i * (x i - y i) by ring]
  have hphi := parallelPhi_lipschitz net i x y
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i
  have hLi : net.γ i + net.κ i * (net.lam / 4) *
      (((net.act i).card : ℝ) + ((net.rep i).card : ℝ)) ≤ parallelLipschitzConst net := by
    rw [parallelLipschitzConst_def]
    exact le_iSup_fin (fun k ↦ net.γ k + net.κ k * (net.lam / 4) *
      (((net.act k).card : ℝ) + ((net.rep k).card : ℝ))) i
  calc |net.κ i * (parallelPhi net i x - parallelPhi net i y) - net.γ i * (x i - y i)|
      ≤ |net.κ i * (parallelPhi net i x - parallelPhi net i y)| + |net.γ i * (x i - y i)| :=
        abs_sub _ _
    _ = net.κ i * |parallelPhi net i x - parallelPhi net i y| + net.γ i * |x i - y i| := by
        rw [abs_mul, abs_mul, abs_of_pos (net.hκ i), abs_of_pos (net.hγ i)]
    _ ≤ net.κ i * ((net.lam / 4) *
          (((net.act i).card : ℝ) + ((net.rep i).card : ℝ)) * ‖x - y‖) +
          net.γ i * ‖x - y‖ := by
        have h1 := mul_le_mul_of_nonneg_left hphi (le_of_lt (net.hκ i))
        have h2 := mul_le_mul_of_nonneg_left hcoord (le_of_lt (net.hγ i))
        linarith
    _ = (net.γ i + net.κ i * (net.lam / 4) *
          (((net.act i).card : ℝ) + ((net.rep i).card : ℝ))) * ‖x - y‖ := by ring
    _ ≤ parallelLipschitzConst net * ‖x - y‖ := mul_le_mul_of_nonneg_right hLi (norm_nonneg _)

/-- Global existence and uniqueness on `[0, ∞)` for the parallel-regulation multi-gene system
(Proposition 4.2(ii)). -/
theorem parallel_existsUnique_global_solution {N : ℕ} (net : ParallelNetwork N)
    (x₀ : Fin N → ℝ) :
    ∃ x : ℝ → (Fin N → ℝ),
      ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ x ∧
      ∀ y : ℝ → (Fin N → ℝ),
        ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ y →
        EqOn y x (Ici 0) := by
  exact @ODE.existsUnique_isGlobalODESolutionIci (Fin N → ℝ) _ _
    (FiniteDimensional.completeSpace ℝ (Fin N → ℝ))
    (fun _ ↦ parallelField net) (fun _ ↦ parallelLipschitzConst net)
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ parallelField_lipschitz net u v) x₀

/-- Forward invariance of the closed box $\mathcal{B} = \prod_i [0, \kappa_i / \gamma_i]$
(Proposition 4.2(iii)). -/
theorem parallel_box_forward_invariant {N : ℕ} (net : ParallelNetwork N)
    {x₀ : Fin N → ℝ} {x : ℝ → (Fin N → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ x)
    (hx₀ : ∀ i, x₀ i ∈ Icc (0 : ℝ) (net.κ i / net.γ i)) :
    ∀ t ≥ 0, ∀ i, x t i ∈ Icc (0 : ℝ) (net.κ i / net.γ i) := by
  intro t ht i
  exact scalar_ode_forward_invariant_Icc (net.hκ i) (net.hγ i)
    ((contDiff_parallelPhi net i).continuous.comp_continuousOn hx.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt hs) i)
    (fun s _ ↦ parallelPhi_mem_Icc net i (x s))
    (by rw [hx.apply_zero]; exact hx₀ i) ht

/-- Global attracting / finite-time entry into $\mathcal{B} = \prod_i [0, \kappa_i / \gamma_i]$:
whenever every gene has at least one regulator, every trajectory enters $\mathcal{B}$ in finite
time and remains there thereafter. -/
theorem parallel_finite_time_entry {N : ℕ} (net : ParallelNetwork N)
    (hreg : ∀ i : Fin N, (net.act i).Nonempty ∨ (net.rep i).Nonempty)
    {x₀ : Fin N → ℝ} {x : ℝ → (Fin N → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ x) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin N, x t i ∈ Icc (0 : ℝ) (net.κ i / net.γ i) := by
  let lo : Fin N → ℝ := fun j ↦ min (x₀ j) 0
  let hi : Fin N → ℝ := fun j ↦ max (x₀ j) (net.κ j / net.γ j)
  have hbox : ∀ s ∈ Ici (0 : ℝ), ∀ j : Fin N, lo j ≤ x s j ∧ x s j ≤ hi j := by
    intro s hs j
    have hgb := scalar_ode_global_bounds_and_invariance (net.hκ j) (net.hγ j)
      ((contDiff_parallelPhi net j).continuous.comp_continuousOn hx.continuousOn)
      (fun u hu ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt hu) j)
      (fun u _ ↦ parallelPhi_mem_Icc net j (x u)) hs
    rw [hx.apply_zero] at hgb
    exact hgb
  have hcoord : ∀ i : Fin N, ∃ Ti ≥ 0, ∀ t ≥ Ti, x t i ∈ Icc (0 : ℝ) (net.κ i / net.γ i) := by
    intro i
    let a : ℝ :=
      (∏ j ∈ net.act i, logisticPos (lo j) (net.θA i j) net.lam) *
        (∏ k ∈ net.rep i, logisticNeg (hi k) (net.θR i k) net.lam)
    let b : ℝ :=
      (∏ j ∈ net.act i, logisticPos (hi j) (net.θA i j) net.lam) *
        (∏ k ∈ net.rep i, logisticNeg (lo k) (net.θR i k) net.lam)
    have ha : 0 < a := mul_pos (Finset.prod_pos fun _ _ ↦ logisticPos_pos _ _ _)
      (Finset.prod_pos fun _ _ ↦ logisticNeg_pos _ _ _)
    have hb : b < 1 := by
      have hA_pos : 0 < ∏ j ∈ net.act i, logisticPos (hi j) (net.θA i j) net.lam :=
        Finset.prod_pos fun _ _ ↦ logisticPos_pos _ _ _
      have hA_le : ∏ j ∈ net.act i, logisticPos (hi j) (net.θA i j) net.lam ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ logisticPos_nonneg _ _ _)
          (fun _ _ ↦ logisticPos_le_one _ _ _)
      have hR_pos : 0 < ∏ k ∈ net.rep i, logisticNeg (lo k) (net.θR i k) net.lam :=
        Finset.prod_pos fun _ _ ↦ logisticNeg_pos _ _ _
      have hR_le : ∏ k ∈ net.rep i, logisticNeg (lo k) (net.θR i k) net.lam ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ logisticNeg_nonneg _ _ _)
          (fun _ _ ↦ logisticNeg_le_one _ _ _)
      rcases hreg i with hA | hR
      · have := prod_lt_one_of_nonempty (f := fun j ↦ logisticPos (hi j) (net.θA i j) net.lam)
          hA (fun _ _ ↦ logisticPos_pos _ _ _) (fun _ _ ↦ logisticPos_lt_one _ _ _)
        nlinarith
      · have := prod_lt_one_of_nonempty (f := fun k ↦ logisticNeg (lo k) (net.θR i k) net.lam)
          hR (fun _ _ ↦ logisticNeg_pos _ _ _) (fun _ _ ↦ logisticNeg_lt_one _ _ _)
        nlinarith
    refine scalar_ode_finite_time_entry (net.hκ i) (net.hγ i) ha hb
      ((contDiff_parallelPhi net i).continuous.comp_continuousOn hx.continuousOn)
      (fun s hs ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt hs) i) ?_ ?_
    · intro s hs
      rw [Function.comp_apply, parallelPhi_def]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ ↦ logisticPos_nonneg _ _ _) fun j _ ↦
          (logisticPos_strictMono net.hlam).monotone (hbox s hs j).1)
        (Finset.prod_le_prod₀ (fun _ _ ↦ logisticNeg_nonneg _ _ _) fun k _ ↦
          (logisticNeg_strictAnti net.hlam).antitone (hbox s hs k).2)
        (Finset.prod_nonneg fun _ _ ↦ logisticNeg_nonneg _ _ _)
        (Finset.prod_nonneg fun _ _ ↦ logisticPos_nonneg _ _ _)
    · intro s hs
      rw [Function.comp_apply, parallelPhi_def]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ ↦ logisticPos_nonneg _ _ _) fun j _ ↦
          (logisticPos_strictMono net.hlam).monotone (hbox s hs j).2)
        (Finset.prod_le_prod₀ (fun _ _ ↦ logisticNeg_nonneg _ _ _) fun k _ ↦
          (logisticNeg_strictAnti net.hlam).antitone (hbox s hs k).1)
        (Finset.prod_nonneg fun _ _ ↦ logisticNeg_nonneg _ _ _)
        (Finset.prod_nonneg fun _ _ ↦ logisticPos_nonneg _ _ _)
  choose Tvec hTnonneg hTentry using hcoord
  refine ⟨⨆ i : Fin N, Tvec i, Real.iSup_nonneg hTnonneg, fun t ht i ↦ ?_⟩
  exact hTentry i t (le_trans (le_iSup_fin Tvec i) ht)

/-- **Proposition 4.2 (`prop:wellposedness`)**: Global well-posedness, explicit Lipschitz bound,
and forward invariance of $\mathcal{B} = \prod_i [0, \kappa_i / \gamma_i]$ for the
parallel-regulation multi-gene logistic system. -/
theorem proposition_wellposedness {N : ℕ} (net : ParallelNetwork N) :
    (ContDiff ℝ (⊤ : ℕ∞) (parallelField net) ∧
      ∀ x y : Fin N → ℝ,
        ‖parallelField net x - parallelField net y‖ ≤ parallelLipschitzConst net * ‖x - y‖) ∧
    (∀ x₀ : Fin N → ℝ, ∃ x : ℝ → (Fin N → ℝ),
      ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ x ∧
      ∀ y : ℝ → (Fin N → ℝ),
        ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ y →
        EqOn y x (Ici 0)) ∧
    (∀ (x₀ : Fin N → ℝ) (x : ℝ → (Fin N → ℝ)),
      ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ x →
      (∀ i, x₀ i ∈ Icc (0 : ℝ) (net.κ i / net.γ i)) →
      ∀ t ≥ 0, ∀ i, x t i ∈ Icc (0 : ℝ) (net.κ i / net.γ i)) :=
  ⟨⟨contDiff_parallelField net, parallelField_lipschitz net⟩,
    parallel_existsUnique_global_solution net,
    fun _ _ hx hx₀ ↦ parallel_box_forward_invariant net hx hx₀⟩

/-- Non-degenerate `ParallelNetwork 2` realization of the Section 3.2 genetic toggle switch
(`paper1_corrected.tex:638`), in which gene 0 is repressed by gene 1 and gene 1 is repressed by
gene 0 with positive kinetic rates and thresholds. -/
def toggleParallelNetwork (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hlam : 0 < lam) : ParallelNetwork 2 where
  κ := ![κ₁, κ₂]
  γ := ![γ₁, γ₂]
  lam := lam
  act := ![∅, ∅]
  rep := ![{1}, {0}]
  θA := fun _ _ ↦ 1
  θR := ![![θ₁, θ₂], ![θ₁, θ₂]]
  hκ := fun i ↦ by fin_cases i <;> assumption
  hγ := fun i ↦ by fin_cases i <;> assumption
  hlam := hlam
  hθA := fun _ _ ↦ zero_lt_one
  hθR := fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption

/-- Exact coordinate vector field of `toggleParallelNetwork` matching system (5). -/
theorem toggleParallelNetwork_field {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hlam : 0 < lam) (x : Fin 2 → ℝ) :
    parallelField (toggleParallelNetwork κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam hκ₁ hκ₂ hγ₁ hγ₂ hθ₁ hθ₂ hlam)
        x 0 = κ₁ * logisticNeg (x 1) θ₂ lam - γ₁ * x 0 ∧
    parallelField (toggleParallelNetwork κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam hκ₁ hκ₂ hγ₁ hγ₂ hθ₁ hθ₂ hlam)
        x 1 = κ₂ * logisticNeg (x 0) θ₁ lam - γ₂ * x 1 := by
  constructor <;> simp [parallelField_apply, parallelPhi_def, toggleParallelNetwork]

/-- Instantiation of `proposition_wellposedness` and `parallel_finite_time_entry` on the concrete
two-gene toggle switch `ParallelNetwork 2` (non-vacuity witness for `ParallelNetwork`). -/
theorem toggleParallelNetwork_wellposedness_and_entry {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hlam : 0 < lam) :
    let net := toggleParallelNetwork κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam hκ₁ hκ₂ hγ₁ hγ₂ hθ₁ hθ₂ hlam
    (ContDiff ℝ (⊤ : ℕ∞) (parallelField net) ∧
      ∀ x y : Fin 2 → ℝ,
        ‖parallelField net x - parallelField net y‖ ≤ parallelLipschitzConst net * ‖x - y‖) ∧
    (∀ x₀ : Fin 2 → ℝ, ∃ x : ℝ → (Fin 2 → ℝ),
      ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ x ∧
      (∀ y : ℝ → (Fin 2 → ℝ),
        ODE.IsGlobalODESolutionIci (fun _ ↦ parallelField net) x₀ y → EqOn y x (Ici 0)) ∧
      (∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin 2, x t i ∈ Icc (0 : ℝ) (net.κ i / net.γ i))) := by
  intro net
  obtain ⟨hsmooth, hex, _⟩ := proposition_wellposedness net
  refine ⟨hsmooth, fun x₀ ↦ ?_⟩
  obtain ⟨x, hx, huniq⟩ := hex x₀
  have hreg : ∀ i : Fin 2, (net.act i).Nonempty ∨ (net.rep i).Nonempty := by
    intro i
    fin_cases i
    · exact Or.inr (Finset.singleton_nonempty 1)
    · exact Or.inr (Finset.singleton_nonempty 0)
  exact ⟨x, hx, huniq, parallel_finite_time_entry net hreg hx⟩

end Papers.arxiv_2606_11028
