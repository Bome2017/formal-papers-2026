module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_06088.Convergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Example 1: Lorentz-Cone Geometry, KKT Set, and Closed-Form Metric Projection

Formalization of the problem setup, KKT/solution set characterization, and closed-form metric
projection formula `\eqref{eq:proj_form}` in Section 4.1 (`\ref{ex:1}`) of Nguyen Nang Thieu's
*Dynamical Systems and Nonconvex Quadratic Programs* (`arXiv:2609.06088`, 2026-09-05).

## Main declarations

* `Papers.arxiv_2609_06088.ex1Q`, `Papers.arxiv_2609_06088.ex1q`,
  `Papers.arxiv_2609_06088.ex1A`, `Papers.arxiv_2609_06088.ex1b`: problem data for Example 1.
* `Papers.arxiv_2609_06088.mem_ex1Feasible_iff`, `Papers.arxiv_2609_06088.ex1Obj_eq`,
  `Papers.arxiv_2609_06088.ex1_bddBelow_sInf`: feasible cone $C = \{x \mid |x_1| \le x_0\}$,
  objective $f(x) = x_0^2 - x_1^2 \ge 0$, and infimal value $v^* = 0$.
* `Papers.arxiv_2609_06088.ex1EPlus`, `Papers.arxiv_2609_06088.ex1EMinus`,
  `Papers.arxiv_2609_06088.ex1KKTSet_eq`, `Papers.arxiv_2609_06088.ex1KKTSet_isConnected`,
  `Papers.arxiv_2609_06088.ex1KKTSet_eq_isMinOn`: $C_* = E_+ \cup E_-$, its connectedness,
  and coincidence with the global minimizer set.
* `Papers.arxiv_2609_06088.ex1Proj_eq`: exact closed-form metric projection `\eqref{eq:proj_form}`
  onto $C$.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 4.1, Example `\ref{ex:1}` (`\eqref{eq:proj_form}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section ExampleOneData

/-- Symmetric indefinite Hessian $Q = \mathrm{diag}(2, -2)$ for Example 1. -/
def ex1Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then -2 else 0

/-- Zero linear term $q = 0$ for Example 1. -/
def ex1q : EuclideanSpace ℝ (Fin 2) := 0

/-- Constraint matrix $A = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ for Example 1. -/
def ex1A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 1

/-- Zero right-hand side $b = 0$ for Example 1. -/
def ex1b : Fin 2 → ℝ := 0

lemma ex1Q_isSymm : ex1Q.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1Q]

lemma ex1Feasible_nonempty : (iqpFeasible ex1A ex1b).Nonempty :=
  ⟨0, fun i ↦ by fin_cases i <;> simp [ex1A, ex1b]⟩

lemma mem_ex1Feasible_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ iqpFeasible ex1A ex1b ↔ |x 1| ≤ x 0 := by
  rw [mem_iqpFeasible_iff, Fin.forall_fin_two]
  have hr0 : (ex1A *ᵥ x.ofLp) 0 = x 0 - x 1 := by
    simp [ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hr1 : (ex1A *ᵥ x.ofLp) 1 = x 0 + x 1 := by
    simp [ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [ex1b, Pi.zero_apply, hr0, hr1, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

lemma ex1Obj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    iqpObj ex1Q ex1q x = (x 0) ^ 2 - (x 1) ^ 2 := by
  have hQ : ⟪x, ex1Q.toEuclideanLin x⟫_ℝ = 2 * (x 0) ^ 2 - 2 * (x 1) ^ 2 := by
    change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ex1Q x⟫_ℝ = _
    rw [Matrix.inner_toEuclideanCLM]
    simp [ex1Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [iqpObj_def, hQ]
  simp [ex1q]
  ring

lemma ex1_bddBelow_sInf :
    BddBelow (iqpObj ex1Q ex1q '' iqpFeasible ex1A ex1b) ∧
      sInf (iqpObj ex1Q ex1q '' iqpFeasible ex1A ex1b) = 0 := by
  have hnn : ∀ y ∈ iqpObj ex1Q ex1q '' iqpFeasible ex1A ex1b, (0 : ℝ) ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ex1Obj_eq]
    have hx' := (mem_ex1Feasible_iff x).mp hx
    nlinarith [abs_le.mp hx', sq_nonneg (x 0), sq_nonneg (x 1)]
  have hbdd : BddBelow (iqpObj ex1Q ex1q '' iqpFeasible ex1A ex1b) := ⟨0, fun y hy ↦ hnn y hy⟩
  have h0_mem : (0 : ℝ) ∈ iqpObj ex1Q ex1q '' iqpFeasible ex1A ex1b :=
    ⟨0, (mem_ex1Feasible_iff 0).mpr (by simp), by simp⟩
  exact ⟨hbdd, le_antisymm (csInf_le hbdd h0_mem)
    (le_csInf ⟨0, h0_mem⟩ fun y hy ↦ hnn y hy)⟩

/-- Upper ray $E_+ = \{(t, t) \mid t \ge 0\}$. -/
def ex1EPlus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 1 = x 0}

/-- Lower ray $E_- = \{(t, -t) \mid t \ge 0\}$. -/
def ex1EMinus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 1 = -x 0}

lemma ex1KKTSet_eq : iqpKKTSet ex1Q ex1q ex1A ex1b = ex1EPlus ∪ ex1EMinus := by
  ext x
  rw [mem_iqpKKTSet_iff_isVariationalInequalitySol, GameTheory.isVariationalInequalitySol_iff,
    mem_ex1Feasible_iff]
  have hQ_apply : ∀ (u v : EuclideanSpace ℝ (Fin 2)),
      ⟪ex1Q.toEuclideanLin u + ex1q, v⟫_ℝ = 2 * u 0 * v 0 - 2 * u 1 * v 1 := fun u v ↦ by
    have hinner : ⟪v, ex1Q.toEuclideanLin u⟫_ℝ = v.ofLp ⬝ᵥ (ex1Q *ᵥ u.ofLp) := by
      change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) ex1Q u⟫_ℝ = _
      exact Matrix.inner_toEuclideanCLM ex1Q v u
    rw [ex1q, add_zero, real_inner_comm, hinner]
    simp [ex1Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  constructor
  · rintro ⟨hxC, hvi⟩
    have h0 := hvi 0 ((mem_ex1Feasible_iff 0).mpr (by simp))
    have h2x_feas : (2 : ℝ) • x ∈ iqpFeasible ex1A ex1b := (mem_ex1Feasible_iff _).mpr (by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith)
    have h2x := hvi ((2 : ℝ) • x) h2x_feas
    rw [zero_sub, hQ_apply] at h0
    have h2sub : (2 : ℝ) • x - x = x := by rw [two_smul, add_sub_cancel_right]
    rw [h2sub, hQ_apply] at h2x
    simp only [PiLp.neg_apply] at h0
    have hsq : (x 0) ^ 2 - (x 1) ^ 2 = 0 := by linarith
    have habs : |x 1| = x 0 := by
      have h0le : 0 ≤ x 0 := le_trans (abs_nonneg _) hxC
      nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
    rcases le_total 0 (x 1) with hx1 | hx1
    · left; exact ⟨le_trans (abs_nonneg _) hxC, by rw [abs_of_nonneg hx1] at habs; exact habs⟩
    · right; exact ⟨le_trans (abs_nonneg _) hxC, by rw [abs_of_nonpos hx1] at habs; linarith⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · refine ⟨by rw [hx1, abs_of_nonneg hx0], fun u huC ↦ ?_⟩
      have huC' := (mem_ex1Feasible_iff u).mp huC
      rw [hQ_apply]; simp only [PiLp.sub_apply]
      nlinarith [abs_le.mp huC', show x 1 = x 0 from hx1]
    · refine ⟨by rw [hx1, abs_neg, abs_of_nonneg hx0], fun u huC ↦ ?_⟩
      have huC' := (mem_ex1Feasible_iff u).mp huC
      rw [hQ_apply]; simp only [PiLp.sub_apply]
      nlinarith [abs_le.mp huC', show x 1 = -x 0 from hx1]

lemma ex1KKTSet_isConnected : IsConnected (iqpKKTSet ex1Q ex1q ex1A ex1b) := by
  rw [ex1KKTSet_eq]
  have h0_plus : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex1EPlus := ⟨le_rfl, by simp⟩
  have h0_minus : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex1EMinus := ⟨le_rfl, by simp⟩
  have hEPlus_conv : Convex ℝ ex1EPlus := fun x hx y hy a b ha hb hab ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hx.2, hy.2]⟩
  have hEMinus_conv : Convex ℝ ex1EMinus := fun x hx y hy a b ha hb hab ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hx.2, hy.2]; ring⟩
  have hconn_plus : IsConnected ex1EPlus := ⟨⟨0, h0_plus⟩, hEPlus_conv.isPreconnected⟩
  have hconn_minus : IsConnected ex1EMinus := ⟨⟨0, h0_minus⟩, hEMinus_conv.isPreconnected⟩
  exact ⟨⟨0, Or.inl h0_plus⟩,
    hconn_plus.isPreconnected.union' ⟨0, h0_plus, h0_minus⟩ hconn_minus.isPreconnected⟩

lemma ex1KKTSet_eq_isMinOn :
    iqpKKTSet ex1Q ex1q ex1A ex1b =
      {x | x ∈ iqpFeasible ex1A ex1b ∧ IsMinOn (iqpObj ex1Q ex1q) (iqpFeasible ex1A ex1b) x} := by
  ext x
  rw [ex1KKTSet_eq]
  constructor
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · refine ⟨(mem_ex1Feasible_iff x).mpr (by rw [hx1, abs_of_nonneg hx0]), fun y hy ↦ ?_⟩
      change iqpObj ex1Q ex1q x ≤ iqpObj ex1Q ex1q y
      rw [ex1Obj_eq, ex1Obj_eq, hx1, sub_self]
      have hy' := (mem_ex1Feasible_iff y).mp hy
      nlinarith [abs_le.mp hy', sq_nonneg (y 0), sq_nonneg (y 1)]
    · refine ⟨(mem_ex1Feasible_iff x).mpr (by rw [hx1, abs_neg, abs_of_nonneg hx0]),
        fun y hy ↦ ?_⟩
      change iqpObj ex1Q ex1q x ≤ iqpObj ex1Q ex1q y
      rw [ex1Obj_eq, ex1Obj_eq, hx1, neg_sq, sub_self]
      have hy' := (mem_ex1Feasible_iff y).mp hy
      nlinarith [abs_le.mp hy', sq_nonneg (y 0), sq_nonneg (y 1)]
  · rintro ⟨hxC, hmin⟩
    have hxC' := (mem_ex1Feasible_iff x).mp hxC
    have h0_le := hmin ((mem_ex1Feasible_iff 0).mpr (by simp))
    change iqpObj ex1Q ex1q x ≤ iqpObj ex1Q ex1q 0 at h0_le
    rw [ex1Obj_eq, ex1Obj_eq] at h0_le
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_self] at h0_le
    have hsq : (x 0) ^ 2 - (x 1) ^ 2 = 0 :=
      le_antisymm h0_le (by nlinarith [abs_le.mp hxC', sq_nonneg (x 0), sq_nonneg (x 1)])
    have h0_nn : 0 ≤ x 0 := le_trans (abs_nonneg _) hxC'
    have habs : |x 1| = x 0 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
    rcases le_total 0 (x 1) with hx1 | hx1
    · left; exact ⟨h0_nn, by rw [abs_of_nonneg hx1] at habs; exact habs⟩
    · right; exact ⟨h0_nn, by rw [abs_of_nonpos hx1] at habs; linarith⟩

/-- Explicit closed-form metric projection formula `\eqref{eq:proj_form}` onto $C$. -/
theorem ex1Proj_eq (u : EuclideanSpace ℝ (Fin 2)) :
    iqpProj ex1A ex1b ex1Feasible_nonempty u =
      if |u 1| ≤ u 0 then u
      else if u 0 ≤ -|u 1| then 0
      else WithLp.toLp 2
        ![(u 0 + |u 1|) / 2, ((u 0 + |u 1|) / 2) * (if 0 ≤ u 1 then 1 else -1)] := by
  symm
  rw [eq_iqpProj_iff]
  have hinner2 : ∀ p y : EuclideanSpace ℝ (Fin 2),
      ⟪u - p, y - p⟫_ℝ = (u 0 - p 0) * (y 0 - p 0) + (u 1 - p 1) * (y 1 - p 1) := by
    intro p y
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply]
    ring
  split_ifs with h1 h2 h3
  · refine ⟨(mem_ex1Feasible_iff u).mpr h1, fun y _ ↦ by simp⟩
  · refine ⟨(mem_ex1Feasible_iff 0).mpr (by simp), fun y hy ↦ ?_⟩
    have hy' := (mem_ex1Feasible_iff y).mp hy
    rw [hinner2]; simp only [PiLp.zero_apply, sub_zero]
    have habs : u 1 * y 1 ≤ |u 1| * y 0 := by
      have h_le : u 1 * y 1 ≤ |u 1 * y 1| := le_abs_self _
      rw [abs_mul] at h_le
      exact h_le.trans (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))
    have h0 : u 0 * y 0 ≤ -|u 1| * y 0 :=
      mul_le_mul_of_nonneg_right h2 (le_trans (abs_nonneg _) hy')
    linarith
  · have hsum_nn : 0 ≤ u 0 + u 1 := by rw [abs_of_nonneg h3] at h2; linarith
    refine ⟨(mem_ex1Feasible_iff _).mpr ?_, fun y hy ↦ ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, abs_of_nonneg h3]
      exact (abs_of_nonneg (by linarith)).le
    · have hy' := (mem_ex1Feasible_iff y).mp hy
      rw [hinner2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, abs_of_nonneg h3]
      have hfac : (u 0 - (u 0 + u 1) / 2) * (y 0 - (u 0 + u 1) / 2) +
          (u 1 - (u 0 + u 1) / 2) * (y 1 - (u 0 + u 1) / 2) =
          ((u 0 - u 1) / 2) * (y 0 - y 1) := by ring
      rw [hfac]
      have hneg_u : u 0 - u 1 < 0 := by rw [abs_of_nonneg h3] at h1; linarith
      have hy_diff : 0 ≤ y 0 - y 1 := by linarith [(abs_le.mp hy').2]
      nlinarith
  · push Not at h3
    have hsum_nn : 0 ≤ u 0 - u 1 := by rw [abs_of_neg h3] at h2; linarith
    refine ⟨(mem_ex1Feasible_iff _).mpr ?_, fun y hy ↦ ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, abs_neg,
        abs_of_neg h3]
      exact (abs_of_nonneg (by linarith)).le
    · have hy' := (mem_ex1Feasible_iff y).mp hy
      rw [hinner2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, abs_of_neg h3]
      have hfac : (u 0 - (u 0 + -u 1) / 2) * (y 0 - (u 0 + -u 1) / 2) +
          (u 1 - -((u 0 + -u 1) / 2)) * (y 1 - -((u 0 + -u 1) / 2)) =
          ((u 0 + u 1) / 2) * (y 0 + y 1) := by ring
      rw [hfac]
      have hneg_u : u 0 + u 1 < 0 := by rw [abs_of_neg h3] at h1; linarith
      have hy_sum : 0 ≤ y 0 + y 1 := by linarith [(abs_le.mp hy').1]
      nlinarith

lemma ex1_z_coords (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) 0 = (1 - 2 / ρ) * x 0 ∧
    (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) 1 = (1 + 2 / ρ) * x 1 := by
  have hQ0 : (ex1Q.toEuclideanLin x) 0 = 2 * x 0 := by
    change (ex1Q *ᵥ x.ofLp) 0 = 2 * x 0; simp [ex1Q, Matrix.mulVec, dotProduct]
  have hQ1 : (ex1Q.toEuclideanLin x) 1 = -2 * x 1 := by
    change (ex1Q *ᵥ x.ofLp) 1 = -2 * x 1; simp [ex1Q, Matrix.mulVec, dotProduct]
  simp only [PiLp.sub_apply, PiLp.smul_apply, ex1q, add_zero, smul_eq_mul, hQ0, hQ1]
  constructor <;> ring

lemma ex1_flow_coords {η ρ : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    let z := x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)
    let p := iqpProj ex1A ex1b ex1Feasible_nonempty z
    (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x) 0 = η⁻¹ * (p 0 - x 0) ∧
    (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x) 1 = η⁻¹ * (p 1 - x 1) :=
  ⟨rfl, rfl⟩

lemma hasDerivWithinAt_fin2 {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ → ℝ}
    {v₀ v₁ t : ℝ} (h₀ : ∀ s, γ s 0 = g₀ s) (h₁ : ∀ s, γ s 1 = g₁ s)
    (hd₀ : HasDerivWithinAt g₀ v₀ (Set.Ici 0) t)
    (hd₁ : HasDerivWithinAt g₁ v₁ (Set.Ici 0) t) :
    HasDerivWithinAt γ (WithLp.toLp 2 ![v₀, v₁]) (Set.Ici 0) t := by
  have heq : γ = fun s ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![g₀ s, g₁ s] := by
    funext s; ext i; fin_cases i <;> [exact h₀ s; exact h₁ s]
  rw [heq]
  have hvec : HasFDerivWithinAt (fun s ↦ ![g₀ s, g₁ s])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (if i = 0 then v₀ else v₁))
      (Set.Ici 0) t := by
    rw [hasFDerivWithinAt_pi]
    intro i; fin_cases i
    · exact hd₀.hasFDerivWithinAt
    · exact hd₁.hasFDerivWithinAt
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt
    |>.comp_hasFDerivWithinAt t hvec
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine hcomp.congr_fderiv ?_
  ext1
  ext i
  fin_cases i <;> rfl

lemma continuousOn_Ici_of_coords {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc0 : ContinuousOn (fun t ↦ γ t 0) (Set.Ici 0))
    (hc1 : ContinuousOn (fun t ↦ γ t 1) (Set.Ici 0)) :
    ContinuousOn γ (Set.Ici 0) := by
  have hpair : ContinuousOn (fun t : ℝ ↦ ![γ t 0, γ t 1]) (Set.Ici 0) := by
    rw [continuousOn_pi]; intro i; fin_cases i <;> [exact hc0; exact hc1]
  have heq : γ = fun t ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
      ![γ t 0, γ t 1] := by
    funext t; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp_continuousOn hpair

lemma tendsto_fin2_of_coords {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ht0 : Tendsto (fun t : ℝ ↦ γ t 0) atTop (𝓝 a))
    (ht1 : Tendsto (fun t : ℝ ↦ γ t 1) atTop (𝓝 b)) :
    Tendsto γ atTop (𝓝 (WithLp.toLp 2 ![a, b])) := by
  have hpair : Tendsto (fun t : ℝ ↦ ![γ t 0, γ t 1]) atTop (𝓝 ![a, b]) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i <;> [exact ht0; exact ht1]
  have heq : γ = fun t ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
      ![γ t 0, γ t 1] := by
    funext t; ext i; fin_cases i <;> rfl
  rw [heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.continuousAt.tendsto
    |>.comp hpair)

lemma continuousOn_Ici_zero_exp_neg (η c a : ℝ) :
    ContinuousOn (fun t : ℝ ↦ c + a * Real.exp (-t / η)) (Set.Ici 0) :=
  (continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (continuous_id.neg.div_const η)))).continuousOn

lemma hasDerivWithinAt_exp_neg (η c a t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ c + a * Real.exp (-s / η))
      (-(a / η) * Real.exp (-t / η)) (Set.Ici 0) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / η) (-1 / η) t := by
    simpa using ((hasDerivAt_id t).neg.div_const η)
  exact (((h1.exp.const_mul a).const_add c).congr_deriv (by ring)).hasDerivWithinAt

lemma tendsto_c_add_exp_neg {η : ℝ} (hη : 0 < η) (c a t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ c + a * Real.exp (-(t - t₀) / η)) atTop (𝓝 c) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(t - t₀) / η) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ ↦ (-η⁻¹) * t + t₀ / η) atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hη)) tendsto_id).atBot_add
        (tendsto_const_nhds (x := t₀ / η))
    refine h1.congr fun t ↦ ?_
    field_simp [hη.ne']; ring
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin))

lemma ex1Proj_z_ge {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : |(1 + 2 / ρ) * x 1| ≤ (1 - 2 / ρ) * x 0) :
    iqpProj ex1A ex1b ex1Feasible_nonempty (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) =
      WithLp.toLp 2 ![(1 - 2 / ρ) * x 0, (1 + 2 / ρ) * x 1] := by
  rw [ex1Proj_eq]
  have hz0 := (ex1_z_coords ρ x).1
  have hz1 := (ex1_z_coords ρ x).2
  change _ = _ at hz0 hz1
  have hcond : |(x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) 1| ≤
      (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) 0 := by
    rwa [hz0, hz1]
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
  ext i; fin_cases i <;> [exact hz0; exact hz1]

lemma ex1Proj_z_le_neg {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : (1 - 2 / ρ) * x 0 ≤ -|(1 + 2 / ρ) * x 1|) :
    iqpProj ex1A ex1b ex1Feasible_nonempty (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) = 0 := by
  rw [ex1Proj_eq]
  have hz0 := (ex1_z_coords ρ x).1
  have hz1 := (ex1_z_coords ρ x).2
  change _ = _ at hz0 hz1
  split_ifs with h1 h2
  · rw [hz0, hz1] at h1
    have h_eq : (1 - 2 / ρ) * x 0 = 0 := by linarith [abs_nonneg ((1 + 2 / ρ) * x 1)]
    have h_abs0 : |(1 + 2 / ρ) * x 1| = 0 := by linarith [abs_nonneg ((1 + 2 / ρ) * x 1)]
    ext i; fin_cases i
    · change (x - ρ⁻¹ • ((ex1Q.toEuclideanLin) x + ex1q)) 0 = 0
      rw [hz0, h_eq]
    · change (x - ρ⁻¹ • ((ex1Q.toEuclideanLin) x + ex1q)) 1 = 0
      rw [hz1, abs_eq_zero.mp h_abs0]
  · rfl
  · exfalso; rw [hz0, hz1] at h2; exact h2 h
  · exfalso; rw [hz0, hz1] at h2; exact h2 h

lemma ex1Proj_z_mid_pos {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : |(1 - 2 / ρ) * x 0| < (1 + 2 / ρ) * x 1) :
    iqpProj ex1A ex1b ex1Feasible_nonempty (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) =
      WithLp.toLp 2 ![((1 - 2 / ρ) * x 0 + (1 + 2 / ρ) * x 1) / 2,
        ((1 - 2 / ρ) * x 0 + (1 + 2 / ρ) * x 1) / 2] := by
  rw [ex1Proj_eq]
  have hz0 := (ex1_z_coords ρ x).1
  have hz1 := (ex1_z_coords ρ x).2
  change _ = _ at hz0 hz1
  rw [hz0, hz1]
  have hgt0 : 0 < (1 + 2 / ρ) * x 1 := lt_of_le_of_lt (abs_nonneg _) h
  have habs : |(1 + 2 / ρ) * x 1| = (1 + 2 / ρ) * x 1 := abs_of_pos hgt0
  split_ifs with c1 c2 c3
  · exfalso; rw [habs] at c1; linarith [le_abs_self ((1 - 2 / ρ) * x 0)]
  · exfalso; rw [habs] at c2; linarith [neg_abs_le ((1 - 2 / ρ) * x 0)]
  · rw [habs, mul_one]
  · exfalso; exact c3 hgt0.le

lemma ex1Proj_z_mid_neg {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : |(1 - 2 / ρ) * x 0| < -(1 + 2 / ρ) * x 1) :
    iqpProj ex1A ex1b ex1Feasible_nonempty (x - ρ⁻¹ • (ex1Q.toEuclideanLin x + ex1q)) =
      WithLp.toLp 2 ![((1 - 2 / ρ) * x 0 - (1 + 2 / ρ) * x 1) / 2,
        -(((1 - 2 / ρ) * x 0 - (1 + 2 / ρ) * x 1) / 2)] := by
  rw [ex1Proj_eq]
  have hz0 := (ex1_z_coords ρ x).1
  have hz1 := (ex1_z_coords ρ x).2
  change _ = _ at hz0 hz1
  rw [hz0, hz1]
  have hlt0 : (1 + 2 / ρ) * x 1 < 0 := by linarith [abs_nonneg ((1 - 2 / ρ) * x 0)]
  have habs : |(1 + 2 / ρ) * x 1| = -(1 + 2 / ρ) * x 1 := by rw [abs_of_neg hlt0]; ring
  split_ifs with c1 c2 c3
  · exfalso; rw [habs] at c1; linarith [le_abs_self ((1 - 2 / ρ) * x 0)]
  · exfalso; rw [habs] at c2; linarith [neg_abs_le ((1 - 2 / ρ) * x 0)]
  · exfalso; linarith
  · rw [habs]; ext i; fin_cases i <;> simp <;> ring

end ExampleOneData

section TrajectoryHelper

/-- Uniqueness and forward feasibility helper for closed-form trajectories in Example 1. -/
lemma ex1_unique_and_invariant {η ρ : ℝ} (hη : 0 < η)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ iqpFeasible ex1A ex1b)
    {sol : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn sol (Set.Ici 0)) (h0 : sol 0 = x₀)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt sol
        (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t))
        (Set.Ici 0) t) :
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t = sol t) ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t ∈ iqpFeasible ex1A ex1b) :=
  ⟨fun t ht ↦
      (eq_iqpTrajectory_of_hasDerivWithinAt_Ici ex1Q ex1q ex1A ex1b ex1Feasible_nonempty
        η ρ x₀ hcont h0 hderiv t ht).symm,
    fun t ht ↦
      iqpFeasible_flow_invariant ex1Q ex1q ex1A ex1b ex1Feasible_nonempty hη ρ hx₀ t ht⟩

end TrajectoryHelper

end Papers.arxiv_2609_06088
