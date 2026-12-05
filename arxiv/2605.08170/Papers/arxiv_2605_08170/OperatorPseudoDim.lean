module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.BudgetPseudoDimension
public import Papers.arxiv_2605_08170.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Dimensional Complexity Reduction for Finite-Rank ReLU Neural Operators

This module proves the finite-dimensional ReLU network reduction, binary-labeling
non-approximability, and explicit asymptotic dimension-vs.-budget separation used to analyze the
parameter-count scaling of finite-rank ReLU neural operators on Hilbert spaces (under standard Lean
axioms).

## Main results

* `Papers.arxiv_2605_08170.mem_reluBudgetClass_inner_eval_sum`: restricting a
  `FiniteRankNeuralOperator` with `G.paramCount ≤ P` to the linear span of `m` vectors and taking
  the inner product with a test vector `ψ` yields a function in
  `NeuralNetwork.reluBudgetClass m (P + 1) (max 2 ((P + 1) * (m + 2)))`.
* `Papers.arxiv_2605_08170.exists_unapproximable_binary_labeling`: whenever the
  pseudo-dimension budget upper bound is strictly below `2 ^ m - 1`, there exists a binary labeling
  on `{0, 1}^m \ {0}` that no `FiniteRankNeuralOperator` with `≤ P` parameters can approximate
  within error `< δ / 4`.
* `Papers.arxiv_2605_08170.pseudoDim_budget_lt_two_pow_sub_one`: explicit choice of `m` for which
  the pseudo-dimension bound for the quadratic-in-`m` parameter budget lies strictly below
  `2 ^ m - 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open NeuralNetwork
open scoped InnerProductSpace

/-! ### Section 1: Reduction of `FiniteRankNeuralOperator` to `reluBudgetClass` -/

section Reduction

private lemma const_mem_reluBudgetClass {m D W : ℕ} (hD : 1 ≤ D) (hW : m + 1 ≤ W) (c : ℝ) :
    (fun _ : Fin m → ℝ ↦ c) ∈ NeuralNetwork.reluBudgetClass m D W := by
  let L : NeuralNetwork.AffineLayer m 1 := ⟨0, fun _ ↦ c⟩
  let Φ : NeuralNetwork.ANN := NeuralNetwork.ANN.single L
  rw [NeuralNetwork.mem_reluBudgetClass_iff]
  refine ⟨Φ, NeuralNetwork.ANN.inDim_single L, NeuralNetwork.ANN.outDim_single L, ?_, ?_, ?_⟩
  · simpa [Φ, NeuralNetwork.ANN.length_single] using hD
  · simpa [Φ, NeuralNetwork.ANN.paramCount_single] using hW
  · funext t
    rw [NeuralNetwork.ANN.realizeAt_apply]
    simp [Φ, L, NeuralNetwork.ANN.realize_single, NeuralNetwork.AffineLayer.eval_apply]

private lemma length_le_paramCount_of_hasPosDims {Φ : NeuralNetwork.ANN} (hpos : Φ.HasPosDims) :
    Φ.length ≤ Φ.paramCount := by
  rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt]
  have hpos_iff := (NeuralNetwork.ANN.hasPosDims_iff Φ).mp hpos
  calc
    Φ.length = ∑ _k ∈ Finset.range Φ.length, 1 := by simp
    _ ≤ ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < Φ.length := Finset.mem_range.mp hk
      have h1 : 1 ≤ Φ.dimAt (k + 1) := hpos_iff (k + 1) (Nat.succ_le_of_lt hk_lt)
      have h0 : 1 ≤ Φ.dimAt k := hpos_iff k (le_of_lt hk_lt)
      nlinarith

private lemma dimAt_one_le_paramCount {Φ : NeuralNetwork.ANN} :
    Φ.dimAt 1 ≤ Φ.paramCount := by
  rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt]
  have h0_mem : 0 ∈ Finset.range Φ.length := Finset.mem_range.mpr Φ.length_pos
  have hterm : Φ.dimAt 1 * (Φ.dimAt 0 + 1) ≤
      ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) :=
    Finset.single_le_sum (f := fun k ↦ Φ.dimAt (k + 1) * (Φ.dimAt k + 1))
      (fun _ _ ↦ Nat.zero_le _) h0_mem
  have hle : Φ.dimAt 1 ≤ Φ.dimAt 1 * (Φ.dimAt 0 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact hle.trans hterm

private lemma dimAt_le_of_sandwich {m : ℕ} (Φ : NeuralNetwork.ANN)
    (hpos : Φ.HasPosDims)
    (E : Matrix (Fin Φ.inDim) (Fin m) ℝ)
    (D : Matrix (Fin 1) (Fin Φ.outDim) ℝ) :
    let h₁ : Φ.inDim = (NeuralNetwork.ANN.matrixANN E).outDim :=
      (NeuralNetwork.ANN.outDim_matrixANN E).symm
    let Φ₁ := Φ.comp (NeuralNetwork.ANN.matrixANN E) h₁
    let h₂ : (NeuralNetwork.ANN.matrixANN D).inDim = Φ₁.outDim :=
      (NeuralNetwork.ANN.inDim_matrixANN D).trans (NeuralNetwork.ANN.outDim_comp Φ _ h₁).symm
    let Φ₂ := (NeuralNetwork.ANN.matrixANN D).comp Φ₁ h₂
    Φ₂.length = Φ.length ∧
      Φ₂.paramCount ≤ Φ.paramCount * (m + 2) := by
  intro h₁ Φ₁ h₂ Φ₂
  have hlen₁ : Φ₁.length = Φ.length := by
    dsimp only [Φ₁]
    rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]
    omega
  have hlen₂ : Φ₂.length = Φ.length := by
    dsimp only [Φ₂]
    rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN, hlen₁]
    omega
  refine ⟨hlen₂, ?_⟩
  have hM : 1 ≤ Φ.outDim := NeuralNetwork.ANN.outDim_pos_of_hasPosDims hpos
  have hdim_zero : Φ₂.dimAt 0 = m := by
    rw [NeuralNetwork.ANN.dimAt_zero]
    dsimp only [Φ₂, Φ₁]
    rw [NeuralNetwork.ANN.inDim_comp, NeuralNetwork.ANN.inDim_comp,
      NeuralNetwork.ANN.inDim_matrixANN]
  have hdim_last : Φ₂.dimAt Φ.length = 1 := by
    rw [← hlen₂, NeuralNetwork.ANN.dimAt_length]
    dsimp only [Φ₂]
    rw [NeuralNetwork.ANN.outDim_comp, NeuralNetwork.ANN.outDim_matrixANN]
  have hdim_mid : ∀ k : ℕ, 1 ≤ k → k < Φ.length → Φ₂.dimAt k = Φ.dimAt k := by
    intro k hk1 hkL
    have hk_lt1 : k < Φ₁.length := by omega
    dsimp only [Φ₂]
    rw [NeuralNetwork.ANN.dimAt_comp_of_lt _ _ _ hk_lt1]
    have h1_le : (NeuralNetwork.ANN.matrixANN E).length ≤ k := by
      rw [NeuralNetwork.ANN.length_matrixANN]; exact hk1
    dsimp only [Φ₁]
    rw [NeuralNetwork.ANN.dimAt_comp_of_le _ _ _ h1_le, NeuralNetwork.ANN.length_matrixANN]
    simp
  rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt, hlen₂]
  have hL_pos : 0 < Φ.length := Φ.length_pos
  have hsplit : Finset.range Φ.length = insert 0 ((Finset.range Φ.length).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr hL_pos)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hhead : Φ₂.dimAt 1 * (Φ₂.dimAt 0 + 1) ≤ Φ.paramCount * (m + 1) := by
    rw [hdim_zero]
    have hd1 : Φ₂.dimAt 1 ≤ Φ.paramCount := by
      by_cases hL1 : Φ.length = 1
      · rw [← hL1, hdim_last]
        exact hL_pos.trans_le (length_le_paramCount_of_hasPosDims hpos)
      · have h1_lt : 1 < Φ.length := by omega
        rw [hdim_mid 1 le_rfl h1_lt]
        exact dimAt_one_le_paramCount
    exact Nat.mul_le_mul_right (m + 1) hd1
  have htail : ∑ k ∈ (Finset.range Φ.length).erase 0, Φ₂.dimAt (k + 1) * (Φ₂.dimAt k + 1) ≤
      Φ.paramCount := by
    rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt]
    calc
      ∑ k ∈ (Finset.range Φ.length).erase 0, Φ₂.dimAt (k + 1) * (Φ₂.dimAt k + 1)
          ≤ ∑ k ∈ (Finset.range Φ.length).erase 0, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
            have hk_lt : k < Φ.length := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
            have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
            have hdk : Φ₂.dimAt k = Φ.dimAt k := hdim_mid k hk_ge1 hk_lt
            have hdk1 : Φ₂.dimAt (k + 1) ≤ Φ.dimAt (k + 1) := by
              by_cases hlast : k + 1 = Φ.length
              · rw [hlast, hdim_last, NeuralNetwork.ANN.dimAt_length]
                exact hM
              · have hk1_lt : k + 1 < Φ.length := by omega
                rw [hdim_mid (k + 1) (by omega) hk1_lt]
            rw [hdk]
            exact Nat.mul_le_mul_right _ hdk1
      _ ≤ ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset 0 _)
  calc
    Φ₂.dimAt 1 * (Φ₂.dimAt 0 + 1) +
        ∑ k ∈ (Finset.range Φ.length).erase 0, Φ₂.dimAt (k + 1) * (Φ₂.dimAt k + 1)
        ≤ Φ.paramCount * (m + 1) + Φ.paramCount := Nat.add_le_add hhead htail
    _ = Φ.paramCount * (m + 2) := by ring

/-- Restricting a `FiniteRankNeuralOperator` with `G.paramCount ≤ P` to the linear span of `m`
vectors `v : Fin m → X` and projecting onto `ψ : Y` produces a scalar function in the budgeted
ReLU network class `reluBudgetClass m (P + 1) (max 2 ((P + 1) * (m + 2)))`. -/
theorem mem_reluBudgetClass_inner_eval_sum
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {m P : ℕ} (v : Fin m → X) (ψ : Y)
    (G : FiniteRankNeuralOperator X Y) (hP : G.paramCount ≤ P) :
    (fun t : Fin m → ℝ ↦ ⟪ψ, G.eval (∑ j : Fin m, t j • v j)⟫_ℝ) ∈
      NeuralNetwork.reluBudgetClass m (P + 1) (max 2 ((P + 1) * (m + 2))) := by
  have hP_net : G.net.paramCount ≤ P := by simpa [FiniteRankNeuralOperator.paramCount_def] using hP
  have hW_const : m + 1 ≤ max 2 ((P + 1) * (m + 2)) := by
    refine le_trans ?_ (le_max_right 2 _)
    nlinarith
  by_cases hpos : G.net.HasPosDims
  · let E : Matrix (Fin G.net.inDim) (Fin m) ℝ :=
      Matrix.of fun i j ↦ ⟪G.encoder i, v j⟫_ℝ
    let D : Matrix (Fin 1) (Fin G.net.outDim) ℝ :=
      Matrix.of fun _ j ↦ ⟪ψ, G.decoder j⟫_ℝ
    let h₁ : G.net.inDim = (NeuralNetwork.ANN.matrixANN E).outDim :=
      (NeuralNetwork.ANN.outDim_matrixANN E).symm
    let Φ₁ : NeuralNetwork.ANN :=
      G.net.comp (NeuralNetwork.ANN.matrixANN E) h₁
    let h₂ : (NeuralNetwork.ANN.matrixANN D).inDim = Φ₁.outDim :=
      (NeuralNetwork.ANN.inDim_matrixANN D).trans (NeuralNetwork.ANN.outDim_comp G.net _ h₁).symm
    let Φ₂ : NeuralNetwork.ANN :=
      (NeuralNetwork.ANN.matrixANN D).comp Φ₁ h₂
    have hbounds := dimAt_le_of_sandwich G.net hpos E D
    have hlen_le : Φ₂.length ≤ P + 1 := by
      have h1 : Φ₂.length = G.net.length := hbounds.1
      have h2 : G.net.length ≤ G.net.paramCount := length_le_paramCount_of_hasPosDims hpos
      omega
    have hparam_le : Φ₂.paramCount ≤ max 2 ((P + 1) * (m + 2)) := by
      refine le_trans ?_ (le_max_right 2 _)
      have h1 : Φ₂.paramCount ≤ G.net.paramCount * (m + 2) := hbounds.2
      have h2 : G.net.paramCount * (m + 2) ≤ P * (m + 2) := Nat.mul_le_mul_right _ hP_net
      nlinarith
    have hin₁ : Φ₁.inDim = m :=
      (NeuralNetwork.ANN.inDim_comp _ _ _).trans (NeuralNetwork.ANN.inDim_matrixANN E)
    have hout₁ : Φ₁.outDim = G.net.outDim := NeuralNetwork.ANN.outDim_comp _ _ _
    have hin : Φ₂.inDim = m :=
      (NeuralNetwork.ANN.inDim_comp _ _ _).trans hin₁
    have hout : Φ₂.outDim = 1 :=
      (NeuralNetwork.ANN.outDim_comp _ _ _).trans (NeuralNetwork.ANN.outDim_matrixANN D)
    rw [NeuralNetwork.mem_reluBudgetClass_iff]
    refine ⟨Φ₂, hin, hout, hlen_le, hparam_le, ?_⟩
    funext t
    have hcomp₂ : Φ₂.realizeAt NeuralNetwork.relu hin hout t 0 =
        D.mulVec (Φ₁.realizeAt NeuralNetwork.relu hin₁ hout₁ t) 0 := by
      have hstep := NeuralNetwork.ANN.realizeAt_comp (NeuralNetwork.ANN.matrixANN D) Φ₁ h₂
        NeuralNetwork.relu hin₁ hout₁ (NeuralNetwork.ANN.inDim_matrixANN D)
        (NeuralNetwork.ANN.outDim_matrixANN D) t
      have hD : (NeuralNetwork.ANN.matrixANN D).realizeAt NeuralNetwork.relu
          (NeuralNetwork.ANN.inDim_matrixANN D) (NeuralNetwork.ANN.outDim_matrixANN D)
          (Φ₁.realizeAt NeuralNetwork.relu hin₁ hout₁ t) =
          D.mulVec (Φ₁.realizeAt NeuralNetwork.relu hin₁ hout₁ t) := by
        change (NeuralNetwork.ANN.matrixANN D).realize NeuralNetwork.relu
          (Φ₁.realizeAt NeuralNetwork.relu hin₁ hout₁ t) = _
        exact NeuralNetwork.ANN.realize_matrixANN D NeuralNetwork.relu _
      exact congrFun (hstep.trans hD) 0
    have hcomp₁ : Φ₁.realizeAt NeuralNetwork.relu hin₁ hout₁ t =
        G.net.realize NeuralNetwork.relu (E.mulVec t) := by
      have hstep := NeuralNetwork.ANN.realizeAt_comp G.net (NeuralNetwork.ANN.matrixANN E) h₁
        NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN E)
        (NeuralNetwork.ANN.outDim_matrixANN E) rfl rfl t
      have hE : (NeuralNetwork.ANN.matrixANN E).realizeAt NeuralNetwork.relu
          (NeuralNetwork.ANN.inDim_matrixANN E) (NeuralNetwork.ANN.outDim_matrixANN E) t =
          E.mulVec t := by
        change (NeuralNetwork.ANN.matrixANN E).realize NeuralNetwork.relu t = _
        exact NeuralNetwork.ANN.realize_matrixANN E NeuralNetwork.relu t
      rw [hE] at hstep
      ext i
      have hi := congrFun hstep i
      rw [NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.castVec_rfl] at hi
      exact hi
    rw [hcomp₂, hcomp₁]
    have hE_eval : E.mulVec t = fun i : Fin G.net.inDim ↦
        ⟪G.encoder i, ∑ j : Fin m, t j • v j⟫_ℝ := by
      funext i
      simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hE_eval, FiniteRankNeuralOperator.eval_apply, inner_sum]
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rw [NeuralNetwork.ANN.hasPosDims_iff] at hpos
    push Not at hpos
    rcases hpos with ⟨l, hl_le, hdim_le⟩
    have hdim_zero : G.net.dimAt l = 0 := Nat.eq_zero_of_le_zero hdim_le
    by_cases hl_lt : l < G.net.length
    · have hconst_fn :
          (fun t : Fin m → ℝ ↦ ⟪ψ, G.eval (∑ j : Fin m, t j • v j)⟫_ℝ) =
            fun _ ↦ ⟪ψ, G.eval 0⟫_ℝ := by
        funext t
        have hchain_eq :
            G.net.chain.realize NeuralNetwork.relu
              (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, ∑ j : Fin m, t j • v j⟫_ℝ) =
            G.net.chain.realize NeuralNetwork.relu
              (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, (0 : X)⟫_ℝ) :=
          NeuralNetwork.ANNChain.realize_eq_of_dimAt_eq_zero G.net.chain NeuralNetwork.relu
            hl_lt hdim_zero _ _
        simp only [FiniteRankNeuralOperator.eval_apply]
        have hreal_eq :
            G.net.realize NeuralNetwork.relu
              (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, ∑ j : Fin m, t j • v j⟫_ℝ) =
            G.net.realize NeuralNetwork.relu
              (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, (0 : X)⟫_ℝ) := hchain_eq
        rw [hreal_eq]
      rw [hconst_fn]
      exact const_mem_reluBudgetClass (Nat.succ_pos P) hW_const _
    · have hl_eq : l = G.net.length := Nat.le_antisymm hl_le (Nat.not_lt.mp hl_lt)
      have hout_zero : G.net.outDim = 0 := by
        rw [← NeuralNetwork.ANN.dimAt_length, ← hl_eq, hdim_zero]
      have hzero_fn :
          (fun t : Fin m → ℝ ↦ ⟪ψ, G.eval (∑ j : Fin m, t j • v j)⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
        funext t
        have heval_zero : G.eval (∑ j : Fin m, t j • v j) = 0 := by
          rw [FiniteRankNeuralOperator.eval_apply]
          have : IsEmpty (Fin G.net.outDim) := by
            rw [hout_zero]
            infer_instance
          exact Finset.sum_eq_zero fun j _ ↦ isEmptyElim j
        rw [heval_zero, inner_zero_right]
      rw [hzero_fn]
      exact const_mem_reluBudgetClass (Nat.succ_pos P) hW_const 0

end Reduction

/-! ### Section 2: Non-Approximable Binary Labelings on `{0, 1}^m \ {0}` -/

section NonApproximableLabeling

private lemma card_nonzero_bool_vec (m : ℕ) :
    Fintype.card {b : Fin m → Bool // b ≠ fun _ ↦ false} = 2 ^ m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

/-- Whenever the Pollard pseudo-dimension budget bound for `m`-input ReLU networks of depth
`≤ P + 1` and parameter count `≤ max 2 ((P + 1) * (m + 2))` is strictly smaller than `2 ^ m - 1`,
there exists a binary labeling `s` of the nonzero vertices of `{0, 1}^m` such that every
`FiniteRankNeuralOperator` with at most `P` parameters incurs error at least `δ / 4` at some
vertex. -/
theorem exists_unapproximable_binary_labeling
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {m P : ℕ}
    (v : Fin m → X) (ψ : Y) (hψ : ‖ψ‖ = 1)
    {δ : ℝ}
    (hbig : 64 * ((max 2 ((P + 1) * (m + 2)) : ℕ) : ℝ) * ((P + 1 : ℕ) : ℝ) *
      Real.log ((max 2 ((P + 1) * (m + 2)) : ℕ) : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ)) :
    ∃ s : {b : Fin m → Bool // b ≠ fun _ ↦ false} → Bool,
      ∀ G : FiniteRankNeuralOperator X Y, G.paramCount ≤ P →
        ∃ b : {b : Fin m → Bool // b ≠ fun _ ↦ false},
          let f : X := ∑ j : Fin m, (if b.1 j then (1 : ℝ) else 0) • v j
          let target : Y := (if s b then δ / 2 else 0) • ψ
          δ / 4 ≤ ‖target - G.eval f‖ := by
  let n : ℕ := 2 ^ m - 1
  let W : ℕ := max 2 ((P + 1) * (m + 2))
  let D : ℕ := P + 1
  have hcard : Fintype.card {b : Fin m → Bool // b ≠ fun _ ↦ false} = n :=
    card_nonzero_bool_vec m
  let e : Fin n ≃ {b : Fin m → Bool // b ≠ fun _ ↦ false} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin n → Fin m → ℝ := fun r j ↦ if (e r).1 j then (1 : ℝ) else 0
  let y : Fin n → ℝ := fun _ ↦ δ / 4
  have hnot_shat : ¬ ProbabilityTheory.PseudoShatters (NeuralNetwork.reluBudgetClass m D W) x y :=
    by
      intro hshat
      have hle : (n : ℝ) ≤ 64 * (W : ℝ) * (D : ℝ) * Real.log (W : ℝ) :=
        NeuralNetwork.ANN.pseudoShatters_reluBudgetClass_le (le_max_left 2 _) hshat
      linarith
  rw [ProbabilityTheory.pseudoShatters_iff] at hnot_shat
  push Not at hnot_shat
  rcases hnot_shat with ⟨γ, hγ⟩
  refine ⟨fun b ↦ γ (e.symm b), ?_⟩
  intro G hGP
  let h : (Fin m → ℝ) → ℝ := fun t ↦ ⟪ψ, G.eval (∑ j : Fin m, t j • v j)⟫_ℝ
  have hh_mem : h ∈ NeuralNetwork.reluBudgetClass m D W :=
    mem_reluBudgetClass_inner_eval_sum v ψ G hGP
  rcases hγ h hh_mem with ⟨r, hr⟩
  refine ⟨e r, ?_⟩
  dsimp only
  have hsymm : e.symm (e r) = r := e.symm_apply_apply r
  simp only [hsymm]
  have hfx : (∑ j : Fin m, (if (e r).1 j then (1 : ℝ) else 0) • v j) =
      ∑ j : Fin m, x r j • v j := rfl
  rw [hfx]
  cases hγr : γ r with
  | true =>
    simp only [hγr, ite_true, ne_eq, not_true_eq_false, and_false, and_true, false_or] at hr ⊢
    have hle : h (x r) ≤ δ / 4 := hr
    have hinner : ⟪ψ, (δ / 2) • ψ - G.eval (∑ j : Fin m, x r j • v j)⟫_ℝ = δ / 2 - h (x r) := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hψ]
      simp [h]
    have hcs : ⟪ψ, (δ / 2) • ψ - G.eval (∑ j : Fin m, x r j • v j)⟫_ℝ ≤
        ‖ψ‖ * ‖(δ / 2) • ψ - G.eval (∑ j : Fin m, x r j • v j)‖ :=
      real_inner_le_norm _ _
    rw [hinner, hψ, one_mul] at hcs
    linarith
  | false =>
    simp only [hγr, Bool.false_eq_true, ite_false, ne_eq, not_false_eq_true, and_true, and_false,
      or_false, zero_smul, zero_sub, norm_neg] at hr ⊢
    have hlt : δ / 4 < h (x r) := hr
    have hcs : ⟪ψ, G.eval (∑ j : Fin m, x r j • v j)⟫_ℝ ≤
        ‖ψ‖ * ‖G.eval (∑ j : Fin m, x r j • v j)‖ :=
      real_inner_le_norm _ _
    rw [hψ, one_mul] at hcs
    change δ / 4 < ⟪ψ, G.eval (∑ j : Fin m, x r j • v j)⟫_ℝ at hlt
    linarith

end NonApproximableLabeling

/-! ### Section 3: Explicit Dimension-vs.-Budget Separation -/

section NumericalSeparation

private lemma two_mul_add_two_pow_eight_le_two_pow_add (d : ℕ) :
    (2 * (64 + d) + 2) ^ 8 ≤ 2 ^ (64 + d) := by
  induction d with
  | zero =>
    norm_num
  | succ d ih =>
    have h12 : 12 * (2 * (64 + (d + 1)) + 2) ≤ 13 * (2 * (64 + d) + 2) := by omega
    have hpow : (12 * (2 * (64 + (d + 1)) + 2)) ^ 8 ≤ (13 * (2 * (64 + d) + 2)) ^ 8 :=
      Nat.pow_le_pow_left h12 8
    have h13 : (13 : ℕ) ^ 8 ≤ 2 * 12 ^ 8 := by norm_num
    have hstep : 12 ^ 8 * (2 * (64 + (d + 1)) + 2) ^ 8 ≤
        12 ^ 8 * (2 * (2 * (64 + d) + 2) ^ 8) := by
      calc
        12 ^ 8 * (2 * (64 + (d + 1)) + 2) ^ 8 = (12 * (2 * (64 + (d + 1)) + 2)) ^ 8 := by
          rw [Nat.mul_pow]
        _ ≤ (13 * (2 * (64 + d) + 2)) ^ 8 := hpow
        _ = 13 ^ 8 * (2 * (64 + d) + 2) ^ 8 := by rw [Nat.mul_pow]
        _ ≤ (2 * 12 ^ 8) * (2 * (64 + d) + 2) ^ 8 := Nat.mul_le_mul_right _ h13
        _ = 12 ^ 8 * (2 * (2 * (64 + d) + 2) ^ 8) := by ring
    have hle_step : (2 * (64 + (d + 1)) + 2) ^ 8 ≤ 2 * (2 * (64 + d) + 2) ^ 8 :=
      Nat.le_of_mul_le_mul_left hstep (by norm_num)
    calc
      (2 * (64 + (d + 1)) + 2) ^ 8 ≤ 2 * (2 * (64 + d) + 2) ^ 8 := hle_step
      _ ≤ 2 * 2 ^ (64 + d) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (64 + (d + 1)) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]

private lemma two_mul_add_two_pow_eight_le_two_pow (q : ℕ) (hq : 64 ≤ q) :
    (2 * q + 2) ^ 8 ≤ 2 ^ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact two_mul_add_two_pow_eight_le_two_pow_add d

private lemma real_budget_le_nat_bound (m P : ℕ) :
    let W : ℕ := max 2 ((P + 1) * (m + 2))
    64 * (W : ℝ) * ((P + 1 : ℕ) : ℝ) * Real.log (W : ℝ) ≤
      ((64 * (P + 1) ^ 3 * (m + 2) ^ 2 : ℕ) : ℝ) := by
  intro W
  have hW_pos : (0 : ℝ) < (W : ℝ) := by
    have : (2 : ℕ) ≤ W := le_max_left 2 _
    exact_mod_cast (by omega : 0 < W)
  have hlog : Real.log (W : ℝ) ≤ (W : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hW_pos
    linarith
  have hW_eq : W = (P + 1) * (m + 2) := by
    apply max_eq_right
    have hm2 : 2 ≤ m + 2 := by omega
    have hP1 : 1 ≤ P + 1 := Nat.succ_pos P
    nlinarith
  have h1 : 64 * (W : ℝ) * ((P + 1 : ℕ) : ℝ) * Real.log (W : ℝ) ≤
      64 * (W : ℝ) * ((P + 1 : ℕ) : ℝ) * (W : ℝ) := by
    gcongr
  have h2 : 64 * (W : ℝ) * ((P + 1 : ℕ) : ℝ) * (W : ℝ) =
      ((64 * (P + 1) ^ 3 * (m + 2) ^ 2 : ℕ) : ℝ) := by
    rw [hW_eq]
    push_cast
    ring
  linarith

private lemma nat_budget_lt_two_pow_sub_one (K₀ k m P q : ℕ) (hK₀ : 1 ≤ K₀)
    (hm_eq : m = 2 * q) (hq_def : q = 3 * K₀ + 9 * (k + 1) + 20 + 64)
    (hP_def : P = (k + 1) * 4 * K₀ * 2 ^ (2 * k + 2) * m ^ 2) :
    64 * (P + 1) ^ 3 * (m + 2) ^ 2 < 2 ^ m - 1 := by
  have hq64 : 64 ≤ q := by omega
  have hq_pow : (m + 2) ^ 8 ≤ 2 ^ q := by
    rw [hm_eq]
    exact two_mul_add_two_pow_eight_le_two_pow q hq64
  have hm_pos : 1 ≤ m := by omega
  have hP_pos : 1 ≤ P := by
    rw [hP_def]
    have h1 : 0 < (k + 1) * 4 * K₀ := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (by decide)) hK₀
    have h2 : 0 < (k + 1) * 4 * K₀ * 2 ^ (2 * k + 2) := Nat.mul_pos h1 Nat.one_le_two_pow
    exact Nat.mul_pos h2 (Nat.pow_pos hm_pos)
  have hP1_le : P + 1 ≤ 8 * K₀ * (k + 1) * 2 ^ (2 * k + 2) * (m + 2) ^ 2 := by
    have hm_le : m ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2P : P + 1 ≤ 2 * P := by omega
    calc
      P + 1 ≤ 2 * P := h2P
      _ = 8 * K₀ * (k + 1) * 2 ^ (2 * k + 2) * m ^ 2 := by rw [hP_def]; ring
      _ ≤ 8 * K₀ * (k + 1) * 2 ^ (2 * k + 2) * (m + 2) ^ 2 :=
        Nat.mul_le_mul_left _ hm_le
  have hK0_pow : K₀ ≤ 2 ^ K₀ := Nat.le_of_lt Nat.lt_two_pow_self
  have hk1_pow : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hcoeff : 8 * K₀ * (k + 1) * 2 ^ (2 * k + 2) ≤ 2 ^ (K₀ + 3 * (k + 1) + 3) := by
    calc
      8 * K₀ * (k + 1) * 2 ^ (2 * k + 2)
          ≤ 2 ^ 3 * 2 ^ K₀ * 2 ^ (k + 1) * 2 ^ (2 * (k + 1)) := by
            have h1 : 8 * K₀ ≤ 2 ^ 3 * 2 ^ K₀ := Nat.mul_le_mul_left 8 hK0_pow
            have h2 : 8 * K₀ * (k + 1) ≤ 2 ^ 3 * 2 ^ K₀ * 2 ^ (k + 1) :=
              Nat.mul_le_mul h1 hk1_pow
            have h3 : 2 ^ (2 * k + 2) = 2 ^ (2 * (k + 1)) := by
              congr 1
            rw [h3]
            exact Nat.mul_le_mul_right _ h2
      _ = 2 ^ (K₀ + 3 * (k + 1) + 3) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
            congr 1
            ring
  have hP1_pow : (P + 1) ^ 3 ≤ 2 ^ (3 * K₀ + 9 * (k + 1) + 9) * (m + 2) ^ 6 := by
    have hexp : (K₀ + 3 * (k + 1) + 3) * 3 = 3 * K₀ + 9 * (k + 1) + 9 := by ring
    calc
      (P + 1) ^ 3 ≤ (8 * K₀ * (k + 1) * 2 ^ (2 * k + 2) * (m + 2) ^ 2) ^ 3 :=
        Nat.pow_le_pow_left hP1_le 3
      _ = (8 * K₀ * (k + 1) * 2 ^ (2 * k + 2)) ^ 3 * ((m + 2) ^ 2) ^ 3 := by
        rw [Nat.mul_pow]
      _ ≤ (2 ^ (K₀ + 3 * (k + 1) + 3)) ^ 3 * ((m + 2) ^ 2) ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcoeff 3)
      _ = 2 ^ ((K₀ + 3 * (k + 1) + 3) * 3) * (m + 2) ^ (2 * 3) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 2 ^ (3 * K₀ + 9 * (k + 1) + 9) * (m + 2) ^ 6 := by
        rw [hexp]
  have hfinal_le : 64 * (P + 1) ^ 3 * (m + 2) ^ 2 ≤ 2 ^ (3 * K₀ + 9 * (k + 1) + 15 + q) := by
    have h64 : (64 : ℕ) = 2 ^ 6 := by decide
    have h69 : 2 ^ 6 * 2 ^ (3 * K₀ + 9 * (k + 1) + 9) =
        2 ^ (3 * K₀ + 9 * (k + 1) + 15) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hm68 : (m + 2) ^ 6 * (m + 2) ^ 2 = (m + 2) ^ 8 := by
      rw [← Nat.pow_add]
    calc
      64 * (P + 1) ^ 3 * (m + 2) ^ 2
          ≤ 64 * (2 ^ (3 * K₀ + 9 * (k + 1) + 9) * (m + 2) ^ 6) * (m + 2) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hP1_pow)
      _ = (2 ^ 6 * 2 ^ (3 * K₀ + 9 * (k + 1) + 9)) * ((m + 2) ^ 6 * (m + 2) ^ 2) := by
            rw [h64, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ 6)]
      _ = 2 ^ (3 * K₀ + 9 * (k + 1) + 15) * (m + 2) ^ 8 := by rw [h69, hm68]
      _ ≤ 2 ^ (3 * K₀ + 9 * (k + 1) + 15) * 2 ^ q := Nat.mul_le_mul_left _ hq_pow
      _ = 2 ^ (3 * K₀ + 9 * (k + 1) + 15 + q) := by rw [← Nat.pow_add]
  have hexp_lt : 3 * K₀ + 9 * (k + 1) + 15 + q + 1 ≤ m := by omega
  have hpow_strict : 2 ^ (3 * K₀ + 9 * (k + 1) + 15 + q) + 1 < 2 ^ m := by
    have h1 : 2 ^ (3 * K₀ + 9 * (k + 1) + 15 + q + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hexp_lt
    have h2 : 2 ^ (3 * K₀ + 9 * (k + 1) + 15 + q) ≥ 2 := by
      have : 1 ≤ 3 * K₀ + 9 * (k + 1) + 15 + q := by omega
      exact Nat.pow_le_pow_right (by omega : 0 < 2) this
    rw [Nat.pow_succ] at h1
    omega
  omega

/-- For `m = 2 * (3 * K₀ + 9 * (k + 1) + 20) + 128` and the quadratic-in-`m` parameter budget
`P = (k + 1) * 4 * K₀ * 2 ^ (2 * k + 2) * m ^ 2`, the pseudo-dimension upper bound
`64 * W * (P + 1) * log W` with `W = max 2 ((P + 1) * (m + 2))` is strictly smaller than
`2 ^ m - 1`. -/
theorem pseudoDim_budget_lt_two_pow_sub_one (K₀ k : ℕ) (hK₀ : 1 ≤ K₀) :
    let m : ℕ := 2 * (3 * K₀ + 9 * (k + 1) + 20) + 128
    let P : ℕ := (k + 1) * 4 * K₀ * 2 ^ (2 * k + 2) * m ^ 2
    let W : ℕ := max 2 ((P + 1) * (m + 2))
    64 * (W : ℝ) * ((P + 1 : ℕ) : ℝ) * Real.log (W : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
  intro m P W
  have hreal : 64 * (W : ℝ) * ((P + 1 : ℕ) : ℝ) * Real.log (W : ℝ) ≤
      ((64 * (P + 1) ^ 3 * (m + 2) ^ 2 : ℕ) : ℝ) :=
    real_budget_le_nat_bound m P
  have hnat : 64 * (P + 1) ^ 3 * (m + 2) ^ 2 < 2 ^ m - 1 :=
    nat_budget_lt_two_pow_sub_one K₀ k m P (3 * K₀ + 9 * (k + 1) + 20 + 64)
      hK₀ (by dsimp only [m]; omega) rfl rfl
  have hcast : ((64 * (P + 1) ^ 3 * (m + 2) ^ 2 : ℕ) : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

end NumericalSeparation

end Papers.arxiv_2605_08170
