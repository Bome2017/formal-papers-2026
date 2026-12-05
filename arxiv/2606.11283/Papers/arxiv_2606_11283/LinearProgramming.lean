module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.PrivacyBackground
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Probability.PMF.Expect
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Programming Duality and Sparse Primal Recovery (arXiv:2606.11283)

Formalization of the linear programming formulation in Section 3 (`main.tex:396-434`) of Ghazi et
al. (`arXiv:2606.11283`):

* The primal LP `(P)` (`eqn:LP_histogram`, `main.tex:408-410`) minimizing worst-case deviation `α`
  over fractional histograms `h ∈ Δ_D`.
* The paper's literal dual LP `(D)` (`eqn:dual_LP_histogram`, `main.tex:412-414`), which omits the
  unconstrained dual variable `λ ∈ ℝ` for the simplex constraint `∑_x h_x = 1`.
* A concrete counterexample (`paper_dual_duality_gap`) demonstrating a strict duality gap
  `OPT(P) = 1 / 2 > 0 = OPT(D)` for `d = 1`, `F = {x ↦ x, x ↦ 1 - x}`, `f̂ = (1, 1)`.
* The repaired dual LP `(D')` restoring `λ ∈ ℝ`, together with exact strong LP duality
  (`repaired_strong_duality`), separation oracle equivalence (`repairedDual_feasible_iff_max_le`),
  existence of a sparse optimal primal histogram of support size at most `|F| + 1` (hence `≤ 2 |F|`
  for `|F| ≥ 1`, `exists_sparse_primal_opt`), and the statistical DP post-processing + subsampling
  accuracy bound (`lp_postprocessing_dp_and_accuracy`).

Note: The FPT running-time claims `lem:dual_LP` (`main.tex:421-424`) and
`thm:DP_synth_data_noisy_LP` (`main.tex:426-428`) depend strictly on the refuted dynamic program
`thm:correctness_dyn_prog` (see `DynamicProgram.lean` and `README.md`) and are omitted here.
-/

open scoped ENNReal NNReal BigOperators Matrix

public section

namespace Papers.arxiv_2606_11283

/-! ### Primal LP `(P)` and Literal vs. Repaired Dual LPs (`main.tex:407-418`) -/

/-- Feasibility of `(α, h)` in the primal LP `(P)` (`eqn:LP_histogram`, `main.tex:408-410`). -/
def PrimalFeasible {ι : Type*} {d : ℕ} (F : ι → BoolQuery d) (fhat : ι → ℝ)
    (α : ℝ) (h : Domain d → ℝ) : Prop :=
  0 ≤ α ∧ IsFracHist h ∧ ∀ q : ι, fhat q - α ≤ histEval (F q) h ∧ histEval (F q) h ≤ fhat q + α

/-- Feasibility of `(y⁺, y⁻)` in the paper's literal dual LP `(D)` (`eqn:dual_LP_histogram`,
`main.tex:412-414`), which omits the simplex constraint's dual multiplier `λ ∈ ℝ`. -/
def PaperDualFeasible {ι : Type*} [Fintype ι] {d : ℕ} (F : ι → BoolQuery d)
    (yPos yNeg : ι → ℝ) : Prop :=
  (∀ q, 0 ≤ yPos q) ∧ (∀ q, 0 ≤ yNeg q) ∧
  (∀ x : Domain d, ∑ q : ι, boolToReal (F q x) * (yNeg q - yPos q) ≤ 0) ∧
  ∑ q : ι, (yNeg q + yPos q) ≤ 1

/-- Objective of the paper's literal dual LP `(D)` (`main.tex:413`). -/
def paperDualObj {ι : Type*} [Fintype ι] (fhat yPos yNeg : ι → ℝ) : ℝ :=
  ∑ q : ι, fhat q * (yNeg q - yPos q)

/-- Feasibility of `(lam, y⁺, y⁻)` in the repaired dual LP `(D')`, adding the unconstrained dual
variable `lam ∈ ℝ` corresponding to `∑_{x ∈ D} h_x = 1`. -/
def RepairedDualFeasible {ι : Type*} [Fintype ι] {d : ℕ} (F : ι → BoolQuery d)
    (lam : ℝ) (yPos yNeg : ι → ℝ) : Prop :=
  (∀ q, 0 ≤ yPos q) ∧ (∀ q, 0 ≤ yNeg q) ∧
  (∀ x : Domain d, ∑ q : ι, boolToReal (F q x) * (yNeg q - yPos q) + lam ≤ 0) ∧
  ∑ q : ι, (yNeg q + yPos q) ≤ 1

/-- Objective of the repaired dual LP `(D')`. -/
def repairedDualObj {ι : Type*} [Fintype ι] (fhat : ι → ℝ) (lam : ℝ) (yPos yNeg : ι → ℝ) : ℝ :=
  lam + ∑ q : ι, fhat q * (yNeg q - yPos q)

/-! ### Counterexample: Strict Duality Gap in the Paper's Literal Dual `(D)` -/

/-- Counterexample showing that the paper's literal dual LP `(D)` (`eqn:dual_LP_histogram`,
`main.tex:412-414`) has a strict duality gap relative to `(P)` (`eqn:LP_histogram`,
`main.tex:408-410`): on `d = 1`, `F = {x ↦ x₀, x ↦ ¬x₀}` with noisy counts `f̂ = (1, 1)`,
every primal feasible `(α, h)` has `α ≥ 1 / 2` (attained at `α = 1 / 2`), whereas every feasible
`(y⁺, y⁻)` of `(D)` has objective `≤ 0`. -/
theorem paper_dual_duality_gap :
    let F : Fin 2 → BoolQuery 1 := fun q x ↦ if q = 0 then x 0 else !(x 0)
    let fhat : Fin 2 → ℝ := fun _ ↦ 1
    (∃ h, PrimalFeasible F fhat (1 / 2) h) ∧
    (∀ α h, PrimalFeasible F fhat α h → 1 / 2 ≤ α) ∧
    (∀ yPos yNeg, PaperDualFeasible F yPos yNeg → paperDualObj fhat yPos yNeg ≤ 0) := by
  intro F fhat
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1 / 2, by norm_num, ⟨fun _ ↦ by norm_num, ?_⟩, ?_⟩
    · have hcard : (Finset.univ : Finset (Domain 1)).card = 2 := by
        simp
      simp [Finset.sum_const, hcard]
    · intro q
      have hsum : histEval (F q) (fun _ ↦ 1 / 2) = 1 / 2 := by
        rw [histEval_eq_sum]
        let e : Domain 1 ≃ Bool :=
          { toFun := fun x ↦ x 0
            invFun := fun b _ ↦ b
            left_inv := fun x ↦ by ext i; fin_cases i; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv e _ (fun b ↦ boolToReal (F q (fun _ ↦ b)) * (1 / 2))
          (fun x ↦ by
            have hx : (fun _ : Fin 1 ↦ e x) = x := by ext i; fin_cases i; rfl
            rw [hx])]
        fin_cases q <;> simp [F]
      rw [hsum]
      norm_num [fhat]
  · intro α h ⟨_, ⟨_, hsum⟩, hq⟩
    have h0 := (hq 0).1
    have h1 := (hq 1).1
    have hadd : histEval (F 0) h + histEval (F 1) h = 1 := by
      rw [histEval_eq_sum, histEval_eq_sum]
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x : Domain 1,
          boolToReal (F 0 x) * h x + boolToReal (F 1 x) * h x = h x := fun x ↦ by
        cases hx : x 0 <;> simp [F, hx]
      simp_rw [hpt]
      exact hsum
    dsimp [fhat] at h0 h1
    linarith
  · intro yPos yNeg ⟨_, _, hcon, _⟩
    have hx0 := hcon (fun _ ↦ false)
    have hx1 := hcon (fun _ ↦ true)
    simp [Fin.sum_univ_two, F] at hx0 hx1
    unfold paperDualObj
    simp only [Fin.sum_univ_two, fhat, one_mul]
    linarith

/-! ### Repaired Dual `(D')`: Separation Equivalence, Strong Duality & Sparsity -/

/-- Separation oracle equivalence for the repaired dual `(D')` (`eqn:dual_sep`, `main.tex:417`):
the `2^d` dual inequalities hold iff `max_{x ∈ {0, 1}^d} ∑_f f(x)(y⁻_f - y⁺_f) ≤ -lam`. -/
theorem repairedDual_feasible_iff_max_le {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (lam : ℝ) (yPos yNeg : ι → ℝ) :
    RepairedDualFeasible F lam yPos yNeg ↔
      (∀ q, 0 ≤ yPos q) ∧ (∀ q, 0 ≤ yNeg q) ∧
      (Finset.univ.sup' Finset.univ_nonempty
        (fun x : Domain d ↦ ∑ q : ι, boolToReal (F q x) * (yNeg q - yPos q)) ≤ -lam) ∧
      ∑ q : ι, (yNeg q + yPos q) ≤ 1 := by
  unfold RepairedDualFeasible
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [Finset.sup'_le_iff]
  constructor
  · intro h x _
    linarith [h x]
  · intro h x
    linarith [h x (Finset.mem_univ x)]

/-- Weak duality between `(P)` and the repaired dual `(D')`. -/
theorem repaired_weak_duality {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (fhat : ι → ℝ) {α : ℝ} {h : Domain d → ℝ}
    {lam : ℝ} {yPos yNeg : ι → ℝ}
    (hP : PrimalFeasible F fhat α h) (hD : RepairedDualFeasible F lam yPos yNeg) :
    repairedDualObj fhat lam yPos yNeg ≤ α := by
  rcases hP with ⟨hα, ⟨hh_nonneg, hh_sum⟩, hq⟩
  rcases hD with ⟨hyP, hyN, hcon, hsumy⟩
  have h1 : ∑ x : Domain d, (∑ q : ι, boolToReal (F q x) * (yNeg q - yPos q) + lam) * h x ≤ 0 :=
    Finset.sum_nonpos fun x _ ↦ mul_nonpos_of_nonpos_of_nonneg (hcon x) (hh_nonneg x)
  have h1_expand :
      ∑ x : Domain d, (∑ q : ι, boolToReal (F q x) * (yNeg q - yPos q) + lam) * h x =
      (∑ q : ι, histEval (F q) h * (yNeg q - yPos q)) + lam := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hh_sum, mul_one]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [histEval_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ q : ι, (fhat q - histEval (F q) h) * (yNeg q - yPos q) ≤
      ∑ q : ι, α * (yNeg q + yPos q) := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hlo := (hq q).1
    have hhi := (hq q).2
    have hp : (fhat q - histEval (F q) h) * yNeg q ≤ α * yNeg q :=
      mul_le_mul_of_nonneg_right (by linarith) (hyN q)
    have hm : -(fhat q - histEval (F q) h) * yPos q ≤ α * yPos q :=
      mul_le_mul_of_nonneg_right (by linarith) (hyP q)
    linarith
  have h3 : ∑ q : ι, α * (yNeg q + yPos q) ≤ α := by
    rw [← Finset.mul_sum]
    calc α * ∑ q : ι, (yNeg q + yPos q) ≤ α * 1 := mul_le_mul_of_nonneg_left hsumy hα
      _ = α := mul_one α
  unfold repairedDualObj
  have hsplit : ∑ q : ι, fhat q * (yNeg q - yPos q) =
      (∑ q : ι, (fhat q - histEval (F q) h) * (yNeg q - yPos q)) +
        ∑ q : ι, histEval (F q) h * (yNeg q - yPos q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  linarith

/-- **Strong LP Duality for `(P)` and the repaired dual `(D')`**: both optima are attained and
equal (`OPT(P) = OPT(D')`), proved via `CslibFrontier`'s LP duality theorem. -/
theorem repaired_strong_duality {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (fhat : ι → ℝ) :
    ∃ (v : ℝ),
      (∃ h, PrimalFeasible F fhat v h) ∧
      (∀ α h, PrimalFeasible F fhat α h → v ≤ α) ∧
      (∃ lam yPos yNeg, RepairedDualFeasible F lam yPos yNeg ∧
        repairedDualObj fhat lam yPos yNeg = v) ∧
      (∀ lam yPos yNeg, RepairedDualFeasible F lam yPos yNeg →
        repairedDualObj fhat lam yPos yNeg ≤ v) := by
  classical
  -- Matrix encoding for `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`:
  -- rows `R = Unit ⊕ Domain d` (primal vars `(α, h)`),
  -- cols `C = (ι ⊕ ι) ⊕ Bool` (dual vars `(y⁺, y⁻, λ⁺, λ⁻)`).
  let A : Matrix (Unit ⊕ Domain d) ((ι ⊕ ι) ⊕ Bool) ℝ := Matrix.of fun r k ↦
    match r, k with
    | Sum.inl (), Sum.inl (Sum.inl _) => 1
    | Sum.inl (), Sum.inl (Sum.inr _) => 1
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr x, Sum.inl (Sum.inl q) => -boolToReal (F q x)
    | Sum.inr x, Sum.inl (Sum.inr q) => boolToReal (F q x)
    | Sum.inr _, Sum.inr true => 1
    | Sum.inr _, Sum.inr false => -1
  let b : Unit ⊕ Domain d → ℝ := fun r ↦ match r with | Sum.inl () => 1 | Sum.inr _ => 0
  let c : (ι ⊕ ι) ⊕ Bool → ℝ := fun k ↦
    match k with
    | Sum.inl (Sum.inl q) => -fhat q
    | Sum.inl (Sum.inr q) => fhat q
    | Sum.inr true => 1
    | Sum.inr false => -1
  have hDualZero : ∃ z : (ι ⊕ ι) ⊕ Bool → ℝ, 0 ≤ z ∧ A *ᵥ z ≤ b := by
    refine ⟨0, le_rfl, ?_⟩
    intro r
    simp only [Matrix.mulVec_zero, Pi.zero_apply]
    cases r <;> simp [b]
  have hPrimalEx : ∃ w : Unit ⊕ Domain d → ℝ, 0 ≤ w ∧ c ≤ w ᵥ* A := by
    let x₀ : Domain d := fun _ ↦ false
    let α₀ : ℝ := (∑ q : ι, |fhat q|) + 1
    let w : Unit ⊕ Domain d → ℝ := fun r ↦
      match r with
      | Sum.inl () => α₀
      | Sum.inr x => if x = x₀ then 1 else 0
    refine ⟨w, ?_, ?_⟩
    · intro r
      cases r with
      | inl u =>
        cases u
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
      | inr x =>
        dsimp [w]; split_ifs <;> norm_num
    · intro k
      have hvecMul : (w ᵥ* A) k =
          α₀ * A (Sum.inl ()) k +
            ∑ x : Domain d, (if x = x₀ then (1 : ℝ) else 0) * A (Sum.inr x) k := by
        simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, w]
      have hsum_single :
          ∑ x : Domain d, (if x = x₀ then (1 : ℝ) else 0) * A (Sum.inr x) k = A (Sum.inr x₀) k := by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ x₀) h
      rw [hvecMul, hsum_single]
      rcases k with (q | q) | b'
      · have hle : |fhat q| ≤ ∑ r : ι, |fhat r| :=
          Finset.single_le_sum (f := fun r : ι ↦ |fhat r|)
            (fun r _ ↦ abs_nonneg _) (Finset.mem_univ q)
        simp only [c, A, Matrix.of_apply, mul_one]
        linarith [neg_abs_le (fhat q), boolToReal_le_one (F q x₀)]
      · have hle : |fhat q| ≤ ∑ r : ι, |fhat r| :=
          Finset.single_le_sum (f := fun r : ι ↦ |fhat r|)
            (fun r _ ↦ abs_nonneg _) (Finset.mem_univ q)
        simp only [c, A, Matrix.of_apply, mul_one]
        linarith [le_abs_self (fhat q), boolToReal_nonneg (F q x₀)]
      · cases b' <;> simp [c, A]
  obtain ⟨v, hMax, hMin⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c
    hDualZero hPrimalEx
  rcases hMax.1 with ⟨z, ⟨hz0, hAz⟩, hcz⟩
  rcases hMin.1 with ⟨w, ⟨hw0, hcw⟩, hwb⟩
  -- Unpack `w` into a primal feasible `(v, h)`.
  have hv_eq : w (Sum.inl ()) = v := by
    rw [← hwb]
    simp [dotProduct, Fintype.sum_sum_type, b]
  let h : Domain d → ℝ := fun x ↦ w (Sum.inr x)
  have hP_feas : PrimalFeasible F fhat v h := by
    have hsum1 : ∑ x : Domain d, h x = 1 := by
      have hge := hcw (Sum.inr true)
      have hle := hcw (Sum.inr false)
      simp only [c, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply,
        mul_zero, Finset.sum_const_zero, zero_add, mul_one, mul_neg] at hge hle
      simp only [Finset.sum_neg_distrib] at hle
      exact le_antisymm (by linarith) (by linarith)
    refine ⟨hv_eq ▸ hw0 (Sum.inl ()), ⟨fun x ↦ hw0 (Sum.inr x), hsum1⟩, fun q ↦ ?_⟩
    have hhi := hcw (Sum.inl (Sum.inl q))
    have hlo := hcw (Sum.inl (Sum.inr q))
    simp only [c, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply,
      Fintype.sum_unique, mul_one, mul_neg] at hhi hlo
    have heval : ∑ x : Domain d, h x * boolToReal (F q x) = histEval (F q) h := by
      rw [histEval_eq_sum]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    simp only [Finset.sum_neg_distrib] at hhi
    rw [hv_eq] at hhi hlo
    change -fhat q ≤ v + -(∑ x : Domain d, h x * boolToReal (F q x)) at hhi
    change fhat q ≤ v + ∑ x : Domain d, h x * boolToReal (F q x) at hlo
    rw [heval] at hhi hlo
    exact ⟨by linarith, by linarith⟩
  -- Unpack `z` into a repaired dual feasible `(lam, yPos, yNeg)` achieving `v`.
  let yPos : ι → ℝ := fun q ↦ z (Sum.inl (Sum.inl q))
  let yNeg : ι → ℝ := fun q ↦ z (Sum.inl (Sum.inr q))
  let lam : ℝ := z (Sum.inr true) - z (Sum.inr false)
  have hD_feas : RepairedDualFeasible F lam yPos yNeg := by
    refine ⟨fun q ↦ hz0 (Sum.inl (Sum.inl q)), fun q ↦ hz0 (Sum.inl (Sum.inr q)), ?_, ?_⟩
    · intro x
      have hx := hAz (Sum.inr x)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply,
        Fintype.sum_bool, one_mul, neg_mul, b] at hx
      have hrewrite :
          (∑ q : ι, -(boolToReal (F q x) * yPos q)) +
            (∑ q : ι, boolToReal (F q x) * yNeg q) +
            (z (Sum.inr true) + -z (Sum.inr false)) =
          ∑ q : ι, boolToReal (F q x) * (yNeg q - yPos q) + lam := by
        dsimp [lam]
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ q : ι, -(boolToReal (F q x) * yPos q) + boolToReal (F q x) * yNeg q =
            boolToReal (F q x) * (yNeg q - yPos q) := fun q ↦ by ring
        simp_rw [hpt]
        ring
      have hx' : (∑ q : ι, -(boolToReal (F q x) * yPos q)) +
          (∑ q : ι, boolToReal (F q x) * yNeg q) +
          (z (Sum.inr true) + -z (Sum.inr false)) ≤ 0 := by
        simpa [yPos, yNeg, neg_mul] using hx
      linarith
    · have h0 := hAz (Sum.inl ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply,
        Fintype.sum_bool, zero_mul, one_mul, add_zero, b] at h0
      have hsum : ∑ q : ι, (yNeg q + yPos q) = (∑ q : ι, yPos q) + ∑ q : ι, yNeg q := by
        rw [Finset.sum_add_distrib, add_comm]
      rw [hsum]
      exact h0
  have hD_obj : repairedDualObj fhat lam yPos yNeg = v := by
    rw [← hcz]
    unfold repairedDualObj
    simp only [dotProduct, Fintype.sum_sum_type, c, Fintype.sum_bool, one_mul, neg_mul]
    have hpt : ∀ q : ι, fhat q * (yNeg q - yPos q) = -(fhat q * yPos q) + fhat q * yNeg q :=
      fun q ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    dsimp [lam, yPos, yNeg]
    ring
  refine ⟨v, ⟨h, hP_feas⟩, ?_, ⟨lam, yPos, yNeg, hD_feas, hD_obj⟩, ?_⟩
  · intro α h' hP'
    rw [← hD_obj]
    exact repaired_weak_duality F fhat hP' hD_feas
  · intro lam' yPos' yNeg' hD'
    exact repaired_weak_duality F fhat hP_feas hD'

/-- **Sparse primal optimal histogram (`main.tex:432`)**: for any query family `F` and noisy counts
`f̂`, there exists an optimal primal fractional histogram `h̃ ∈ Δ_D` whose support has cardinality
at most `|F| + 1` (and hence at most `2 |F|` whenever `1 ≤ |F|`). -/
theorem exists_sparse_primal_opt {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (fhat : ι → ℝ) :
    ∃ (v : ℝ) (h : Domain d → ℝ),
      PrimalFeasible F fhat v h ∧
      (∀ α h', PrimalFeasible F fhat α h' → v ≤ α) ∧
      (Finset.univ.filter fun x : Domain d ↦ h x ≠ 0).card ≤ Fintype.card ι + 1 := by
  classical
  obtain ⟨v, ⟨h₀, hP₀⟩, hmin, _, _⟩ := repaired_strong_duality F fhat
  -- Build the `(|ι| + 1) × 2^d` moment matrix preserving `∑ h = 1` and all `⟨F q, h⟩`.
  let M : Matrix (Option ι) (Domain d) ℝ := Matrix.of fun r x ↦
    match r with
    | none => 1
    | some q => boolToReal (F q x)
  let rhs : Option ι → ℝ := fun r ↦
    match r with
    | none => 1
    | some q => histEval (F q) h₀
  have hMh₀ : M *ᵥ h₀ = rhs := by
    ext r
    cases r with
    | none =>
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, one_mul, rhs]
      exact hP₀.2.1.2
    | some q =>
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, rhs, histEval_eq_sum]
  obtain ⟨h, hh0, hMh, _, hinj⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hP₀.2.1.1 hMh₀
  have hP_h : PrimalFeasible F fhat v h := by
    have hsum1 : ∑ x : Domain d, h x = 1 := by
      have h0 := congrFun hMh none
      simpa [Matrix.mulVec, dotProduct, M, rhs] using h0
    refine ⟨hP₀.1, ⟨hh0, hsum1⟩, fun q ↦ ?_⟩
    have hq := congrFun hMh (some q)
    have heval : histEval (F q) h = histEval (F q) h₀ := by
      simpa [Matrix.mulVec, dotProduct, M, rhs, histEval_eq_sum] using hq
    rw [heval]
    exact hP₀.2.2 q
  -- Bound the support cardinality via linear injectivity of `M` restricted to `supp(h)`.
  set S : Finset (Domain d) := Finset.univ.filter fun x : Domain d ↦ h x ≠ 0
  let embed : (S → ℝ) →ₗ[ℝ] (Domain d → ℝ) :=
    { toFun := fun u x ↦ if hx : x ∈ S then u ⟨x, hx⟩ else 0
      map_add' := fun u v ↦ by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      map_smul' := fun r u ↦ by
        ext x; by_cases hx : x ∈ S <;> simp [hx] }
  let L : (S → ℝ) →ₗ[ℝ] (Option ι → ℝ) := (Matrix.mulVecLin M).comp embed
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hw0 : ∀ x : Domain d, h x = 0 → embed u x = 0 := by
      intro x hx
      have hnot : x ∉ S := by simp [S, hx]
      simp [embed, hnot]
    have hMw : M *ᵥ embed u = 0 := hu
    have hzero : embed u = 0 := hinj (embed u) hw0 hMw
    ext ⟨x, hx⟩
    have hpx := congrFun hzero x
    simpa [embed, hx] using hpx
  have hrank : Module.finrank ℝ (S → ℝ) ≤ Module.finrank ℝ (Option ι → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hL_inj
  simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_option] at hrank
  exact ⟨v, h, hP_h, hmin, hrank⟩

/-- Corollary: when `1 ≤ |F|`, there is an optimal primal histogram of support size `≤ 2 |F|`
(`main.tex:432`). -/
theorem exists_sparse_primal_opt_two_mul {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : 1 ≤ Fintype.card ι) (F : ι → BoolQuery d) (fhat : ι → ℝ) :
    ∃ (v : ℝ) (h : Domain d → ℝ),
      PrimalFeasible F fhat v h ∧
      (∀ α h', PrimalFeasible F fhat α h' → v ≤ α) ∧
      (Finset.univ.filter fun x : Domain d ↦ h x ≠ 0).card ≤ 2 * Fintype.card ι := by
  obtain ⟨v, h, hP, hmin, hsupp⟩ := exists_sparse_primal_opt F fhat
  exact ⟨v, h, hP, hmin, hsupp.trans (by omega)⟩

/-! ### Statistical Post-Processing & Subsampling Error Bound (Section 3, `main.tex:429-433`) -/

/-- Convert any fractional histogram `h ∈ Δ_D` to a `PMF (Domain d)`. -/
noncomputable def fracHistToPMF {d : ℕ} (h : Domain d → ℝ) (hh : IsFracHist h) :
    PMF (Domain d) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (h x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hh.1 x), hh.2, ENNReal.ofReal_one])

theorem pmfQueryEval_fracHistToPMF {d : ℕ} (f : BoolQuery d) (h : Domain d → ℝ)
    (hh : IsFracHist h) :
    pmfQueryEval f (fracHistToPMF h hh) = histEval f h := by
  rw [pmfQueryEval_eq_sum, histEval_eq_sum]
  unfold fracHistToPMF
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hh.1 x), mul_comm]

/-- Sound statistical core of Section 3 (`main.tex:429-433`): given any `(ε, δ)`-DP query
answering mechanism `M` on `F` with expected `ℓ∞` error at most `α ∈ (0, 1]` and any optimal
primal LP solver `solve`, post-processing `M` by `solve` and drawing
`m ≥ ⌈(1 / α²) ln (2 |F| / α)⌉` i.i.d. samples yields an `(ε, δ)`-DP synthetic data mechanism
with expected `ℓ∞` error at most `4 α`. -/
theorem lp_postprocessing_dp_and_accuracy {ι : Type*} [Fintype ι] {n d m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (F : ι → BoolQuery d)
    (M : Dataset n d → PMF (ι → ℝ))
    (ε α : ℝ) (δ : ℝ≥0∞) (hα : 0 < α)
    (hDP : DifferentiallyPrivate HammingAdjacent M ε δ)
    (hAcc : ∀ X : Dataset n d,
      (∑' fhat : ι → ℝ, (M X fhat).toReal *
        ((Finset.univ.sup (α := ℝ≥0) fun q : ι ↦
          Real.toNNReal |fhat q - queryAvg (F q) X|) : ℝ)) ≤ α)
    (hSummable : ∀ X : Dataset n d, Summable fun fhat : ι → ℝ ↦
      (M X fhat).toReal * ((Finset.univ.sup (α := ℝ≥0) fun q : ι ↦
        Real.toNNReal |fhat q - queryAvg (F q) X|) : ℝ))
    (solve : (ι → ℝ) → Domain d → ℝ)
    (hSolve_hist : ∀ fhat, IsFracHist (solve fhat))
    (hSolve_opt : ∀ fhat α' h', PrimalFeasible F fhat α' h' →
      ∀ q : ι, |histEval (F q) (solve fhat) - fhat q| ≤ α')
    (hm_bound : Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / α)) ≤ α) :
    let synMech : Dataset n d → PMF (Dataset m d) := fun X ↦
      (M X).bind fun fhat ↦
        Cslib.Probability.PMF.pi fun _ : Fin m ↦ fracHistToPMF (solve fhat) (hSolve_hist fhat)
    DifferentiallyPrivate HammingAdjacent synMech ε δ ∧
    ∀ X : Dataset n d, expectedQueryError F X (synMech X) ≤ 4 * α := by
  intro synMech
  refine ⟨hDP.bind _, fun X ↦ ?_⟩
  -- For each realization `fhat`, let `E(fhat) = max_q |fhat q - f_q(X)|`.
  let E : (ι → ℝ) → ℝ := fun fhat ↦
    ((Finset.univ.sup (α := ℝ≥0) fun q : ι ↦ Real.toNNReal |fhat q - queryAvg (F q) X|) : ℝ)
  have hE_nonneg : ∀ fhat, 0 ≤ E fhat := fun _ ↦ NNReal.coe_nonneg _
  have hinner : ∀ fhat : ι → ℝ,
      expectedQueryError F X
        (Cslib.Probability.PMF.pi fun _ : Fin m ↦ fracHistToPMF (solve fhat) (hSolve_hist fhat)) ≤
        2 * E fhat + 2 * α := by
    intro fhat
    set h := solve fhat
    have hh := hSolve_hist fhat
    set p := fracHistToPMF h hh
    set μ := Cslib.Probability.PMF.pi fun _ : Fin m ↦ p
    -- Since `empiricalHist X` is feasible with error `E fhat`, `h` has error `≤ E fhat` to `fhat`.
    have hEmp : PrimalFeasible F fhat (E fhat) (empiricalHist X) := by
      refine ⟨hE_nonneg fhat, isFracHist_empiricalHist hn X, fun q ↦ ?_⟩
      rw [histEval_empiricalHist]
      have hq : |fhat q - queryAvg (F q) X| ≤ E fhat := by
        dsimp [E]
        have hle : Real.toNNReal |fhat q - queryAvg (F q) X| ≤
            Finset.univ.sup (α := ℝ≥0) fun r : ι ↦ Real.toNNReal |fhat r - queryAvg (F r) X| :=
          Finset.le_sup (α := ℝ≥0)
            (f := fun r : ι ↦ Real.toNNReal |fhat r - queryAvg (F r) X|) (Finset.mem_univ q)
        have hcoe := NNReal.coe_le_coe.mpr hle
        rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
      rw [abs_le] at hq
      exact ⟨by linarith, by linarith⟩
    have hHistErr : ∀ q : ι, |pmfQueryEval (F q) p - queryAvg (F q) X| ≤ 2 * E fhat := by
      intro q
      rw [pmfQueryEval_fracHistToPMF]
      have h1 : |histEval (F q) h - fhat q| ≤ E fhat := hSolve_opt fhat (E fhat) _ hEmp q
      have h2 : |fhat q - queryAvg (F q) X| ≤ E fhat := by
        have hq := hEmp.2.2 q
        rw [histEval_empiricalHist] at hq
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      calc |histEval (F q) h - queryAvg (F q) X|
          = |(histEval (F q) h - fhat q) + (fhat q - queryAvg (F q) X)| := by ring_nf
        _ ≤ |histEval (F q) h - fhat q| + |fhat q - queryAvg (F q) X| := abs_add_le _ _
        _ ≤ E fhat + E fhat := add_le_add h1 h2
        _ = 2 * E fhat := by ring
    -- Split `Dataset m d` into the good subsampling event and its complement.
    set rad := Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / α))
    set Bad : Set (Dataset m d) :=
      {Y | ∃ q : ι, rad < |queryAvg (F q) Y - pmfQueryEval (F q) p|}
    have hBad : (μ.toOuterMeasure Bad).toReal ≤ α :=
      (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hα.le).mp
        (subsampling_bad_event_le hm p F hα)
    rw [expectedQueryError_eq_sum]
    have hpt : ∀ Y : Dataset m d,
        queryError F X Y ≤ 2 * E fhat + α + if Y ∈ Bad then (1 : ℝ) else 0 := by
      intro Y
      by_cases hY : Y ∈ Bad
      · simp only [hY, ↓reduceIte]
        have h1 := queryError_le_one F X Y
        have h2 := hE_nonneg fhat
        linarith
      · simp only [hY, ↓reduceIte, add_zero]
        rw [queryError_le_iff F X Y (by linarith [hE_nonneg fhat])]
        intro q
        have hnot : |queryAvg (F q) Y - pmfQueryEval (F q) p| ≤ rad := by
          by_contra hgt
          push Not at hgt
          exact hY ⟨q, hgt⟩
        calc |queryAvg (F q) X - queryAvg (F q) Y|
            = |(queryAvg (F q) X - pmfQueryEval (F q) p) +
                (pmfQueryEval (F q) p - queryAvg (F q) Y)| := by ring_nf
          _ ≤ |queryAvg (F q) X - pmfQueryEval (F q) p| +
                |pmfQueryEval (F q) p - queryAvg (F q) Y| := abs_add_le _ _
          _ = |pmfQueryEval (F q) p - queryAvg (F q) X| +
                |queryAvg (F q) Y - pmfQueryEval (F q) p| := by
              rw [abs_sub_comm (queryAvg (F q) X) (pmfQueryEval (F q) p),
                abs_sub_comm (pmfQueryEval (F q) p) (queryAvg (F q) Y)]
          _ ≤ 2 * E fhat + rad := add_le_add (hHistErr q) hnot
          _ ≤ 2 * E fhat + α := by linarith
    calc ∑ Y : Dataset m d, (μ Y).toReal * queryError F X Y
        ≤ ∑ Y : Dataset m d, (μ Y).toReal * (2 * E fhat + α + if Y ∈ Bad then 1 else 0) :=
          Finset.sum_le_sum fun Y _ ↦ mul_le_mul_of_nonneg_left (hpt Y) ENNReal.toReal_nonneg
      _ = (2 * E fhat + α) * (∑ Y : Dataset m d, (μ Y).toReal) +
            ∑ Y : Dataset m d, if Y ∈ Bad then (μ Y).toReal else 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero]
          ring_nf
      _ = 2 * E fhat + α + (μ.toOuterMeasure Bad).toReal := by
          have hsum1 : ∑ Y : Dataset m d, (μ Y).toReal = 1 := by
            have h1 : ∑ Y : Dataset m d, μ Y = 1 := by simpa [tsum_fintype] using μ.tsum_coe
            rw [← ENNReal.toReal_sum (fun Y _ ↦ μ.apply_ne_top Y), h1, ENNReal.toReal_one]
          rw [hsum1, mul_one, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          congr 1
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          by_cases hY : Y ∈ Bad <;> simp [hY]
      _ ≤ 2 * E fhat + 2 * α := by linarith
  -- Average `hinner` over `fhat ~ M X`.
  rw [expectedQueryError_eq_sum]
  have hbind :
      ∑ Y : Dataset m d, (synMech X Y).toReal * queryError F X Y =
      ∑' fhat : ι → ℝ, (M X fhat).toReal *
        expectedQueryError F X
          (Cslib.Probability.PMF.pi fun _ : Fin m ↦
            fracHistToPMF (solve fhat) (hSolve_hist fhat)) := by
    have htsum_eq : ∀ Y : Dataset m d,
        (synMech X Y).toReal =
          ∑' fhat : ι → ℝ, (M X fhat).toReal *
            ((Cslib.Probability.PMF.pi fun _ : Fin m ↦
              fracHistToPMF (solve fhat) (hSolve_hist fhat)) Y).toReal := by
      intro Y
      change ((M X).bind (fun fhat ↦ Cslib.Probability.PMF.pi fun _ : Fin m ↦
        fracHistToPMF (solve fhat) (hSolve_hist fhat)) Y).toReal = _
      rw [PMF.bind_apply]
      have hne : ∀ fhat : ι → ℝ,
          M X fhat * (Cslib.Probability.PMF.pi fun _ : Fin m ↦
            fracHistToPMF (solve fhat) (hSolve_hist fhat)) Y ≠ ⊤ :=
        fun fhat ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
      rw [ENNReal.tsum_toReal_eq hne]
      exact tsum_congr fun fhat ↦ ENNReal.toReal_mul
    simp_rw [htsum_eq, ← tsum_mul_right]
    have hsummY : ∀ Y : Dataset m d, Summable fun fhat : ι → ℝ ↦
        (M X fhat).toReal *
          ((Cslib.Probability.PMF.pi fun _ : Fin m ↦
            fracHistToPMF (solve fhat) (hSolve_hist fhat)) Y).toReal * queryError F X Y := by
      intro Y
      have hM_sum : Summable fun fhat : ι → ℝ ↦ (M X fhat).toReal :=
        ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
      refine hM_sum.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (queryError_nonneg F X Y))
        fun fhat ↦ ?_
      set qf : PMF (Dataset m d) := Cslib.Probability.PMF.pi fun _ : Fin m ↦
        fracHistToPMF (solve fhat) (hSolve_hist fhat)
      have hle1 : (qf Y).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one qf Y)
      have hle2 : queryError F X Y ≤ 1 := queryError_le_one F X Y
      calc (M X fhat).toReal * (qf Y).toReal * queryError F X Y
          ≤ (M X fhat).toReal * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg) hle2
              (queryError_nonneg F X Y) (mul_nonneg ENNReal.toReal_nonneg zero_le_one)
        _ = (M X fhat).toReal := by ring
    rw [← Summable.tsum_finsetSum (fun Y _ ↦ hsummY Y)]
    refine tsum_congr fun fhat ↦ ?_
    rw [expectedQueryError_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ by ring
  rw [hbind]
  have hM_sum : Summable fun fhat : ι → ℝ ↦ (M X fhat).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hM_one : ∑' fhat : ι → ℝ, (M X fhat).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun fhat ↦ PMF.apply_ne_top _ _), PMF.tsum_coe,
      ENNReal.toReal_one]
  have hL_summ : Summable fun fhat : ι → ℝ ↦ (M X fhat).toReal *
      expectedQueryError F X
        (Cslib.Probability.PMF.pi fun _ : Fin m ↦ fracHistToPMF (solve fhat) (hSolve_hist fhat)) :=
    hM_sum.of_nonneg_of_le
      (fun fhat ↦ mul_nonneg ENNReal.toReal_nonneg (expectedQueryError_nonneg _ _ _))
      (fun fhat ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (expectedQueryError_le_one _ _ _))
  have hR_summ : Summable fun fhat : ι → ℝ ↦ (M X fhat).toReal * (2 * E fhat + 2 * α) := by
    have h1 : Summable fun fhat : ι → ℝ ↦ 2 * ((M X fhat).toReal * E fhat) :=
      (hSummable X).mul_left 2
    have h2 : Summable fun fhat : ι → ℝ ↦ (M X fhat).toReal * (2 * α) :=
      hM_sum.mul_right (2 * α)
    exact (h1.add h2).congr fun fhat ↦ by ring
  calc ∑' fhat : ι → ℝ, (M X fhat).toReal * _
      ≤ ∑' fhat : ι → ℝ, (M X fhat).toReal * (2 * E fhat + 2 * α) :=
        hL_summ.tsum_le_tsum (fun fhat ↦ mul_le_mul_of_nonneg_left (hinner fhat)
          ENNReal.toReal_nonneg) hR_summ
    _ = ∑' fhat : ι → ℝ, (2 * ((M X fhat).toReal * E fhat) + (M X fhat).toReal * (2 * α)) :=
        tsum_congr fun fhat ↦ by ring
    _ = 2 * (∑' fhat : ι → ℝ, (M X fhat).toReal * E fhat) +
          (∑' fhat : ι → ℝ, (M X fhat).toReal) * (2 * α) := by
        have hS1 : Summable fun fhat : ι → ℝ ↦ 2 * ((M X fhat).toReal * E fhat) :=
          (hSummable X).mul_left 2
        have hS2 : Summable fun fhat : ι → ℝ ↦ (M X fhat).toReal * (2 * α) :=
          hM_sum.mul_right (2 * α)
        rw [hS1.tsum_add hS2, tsum_mul_left, tsum_mul_right]
    _ ≤ 2 * α + 1 * (2 * α) := by
        rw [hM_one]
        gcongr
        exact hAcc X
    _ = 4 * α := by ring

end Papers.arxiv_2606_11283
