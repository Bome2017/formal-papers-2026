module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.QuantumQuery

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Warm-Up Doubly Exponential Bound for Parallel Quantum Algorithms

This module formalizes Section 5 (`firstproof.tex`) and Section 2.2 (`technical-overview.tex`)
of `arXiv:2608.19158` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `goodUpTo`, `badUpTo`, `goodInputs`, `badInputs`: round-wise `ℓ_∞` good/bad input predicates
  (`firstproof.tex:38-44,214-215`).

## Main results

- `warmup_good_inputs_biased`: `Pr[Acc] · Pr[Rej ∩ Good] ≤ δ` (`lem:good inputs are biased`).
- `warmup_query_weight_tail`: per-coordinate exponential tail bound
  (`lem:query-weights-tail-overview`).
- `warmup_inductive_step`: round-by-round goodness preservation (`claim:induction`, with explicit
  universal expectation hypothesis `∀ i, 𝔼[w_i^{(r)}] ≤ γ_r`; see `README.md` Formalization Notes).
- `warmup_regularity_few_bad`: `Pr[Bad] ≤ δ` (`lem:regularity implies few bad inputs`).
- `warmup_regular_implies_biased`: doubly-exponential `N`-dependent bound
  (`lem:regular implies biased`).
-/

public section

namespace Papers.arxiv_2608_19158

open scoped BigOperators
open Finset

namespace ParallelQuantumAlg

variable {N t d : ℕ} {W : Type*} [Fintype W]

/-- Good inputs up to round `r` (`firstproof.tex:214`): all query weights in rounds `< r`
are at most `γ`. -/
def goodUpTo (A : ParallelQuantumAlg N t d W) (r : ℕ) (γ : ℝ) (x : Fin N → Bool) : Prop :=
  ∀ r' : Fin d, r'.val < r → ∀ i : Fin N, A.roundIndexWeight x r' i ≤ γ

lemma goodUpTo_iff (A : ParallelQuantumAlg N t d W) (r : ℕ) (γ : ℝ) (x : Fin N → Bool) :
    A.goodUpTo r γ x ↔ ∀ r' : Fin d, r'.val < r → ∀ i : Fin N, A.roundIndexWeight x r' i ≤ γ :=
  Iff.rfl

/-- Bad inputs up to round `r` (`firstproof.tex:215`): complement of `goodUpTo`. -/
def badUpTo (A : ParallelQuantumAlg N t d W) (r : ℕ) (γ : ℝ) (x : Fin N → Bool) : Prop :=
  ¬ A.goodUpTo r γ x

lemma badUpTo_iff (A : ParallelQuantumAlg N t d W) (r : ℕ) (γ : ℝ) (x : Fin N → Bool) :
    A.badUpTo r γ x ↔ ¬ A.goodUpTo r γ x :=
  Iff.rfl

/-- Good inputs across all `d` rounds (`firstproof.tex:42`). -/
def goodInputs (A : ParallelQuantumAlg N t d W) (γ : ℝ) (x : Fin N → Bool) : Prop :=
  A.goodUpTo d γ x

/-- Bad inputs across all `d` rounds (`firstproof.tex:39`). -/
def badInputs (A : ParallelQuantumAlg N t d W) (γ : ℝ) (x : Fin N → Bool) : Prop :=
  A.badUpTo d γ x

/-- Round-averaged weight vector `W̄_i(x) = (1 / d) ∑_{r ∈ [d]} w_i^{(r)}(x)`
(`firstproof.tex:162`). -/
noncomputable def avgWeight (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (i : Fin N) : ℝ :=
  A.totalIndexWeight x i / (d : ℝ)

/-- Prefix round-averaged weight vector `W̄_i^{(≤ k)}(x) = (1 / k) ∑_{r' < k} w_i^{(r')}(x)`
(`firstproof.tex:234`). -/
noncomputable def avgWeightPrefix (A : ParallelQuantumAlg N t d W) (k : ℕ) (hk : k ≤ d)
    (x : Fin N → Bool) (i : Fin N) : ℝ :=
  (∑ r' : Fin k, A.roundIndexWeight x ⟨r'.val, lt_of_lt_of_le r'.isLt hk⟩ i) / (k : ℝ)

/-- **Good inputs are biased** (`lem:good inputs are biased`, `firstproof.tex:50-53,154-201`):
for any `γ > 0`, `Pr[Acc] · Pr[Rej ∩ Good(γ)] ≤ exp(-1 / (40000 d^4 γ t))`. -/
theorem warmup_good_inputs_biased (A : ParallelQuantumAlg N t d W)
    (hd : 0 < d) (ht : 0 < t) {γ : ℝ} (hγ : 0 < γ) :
    unifProb (accSet A.acceptProb) *
        unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.goodInputs γ x) ≤
      Real.exp (-(1 : ℝ) / (40000 * (d : ℝ) ^ 4 * γ * (t : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  by_cases hAcc : (accSet A.acceptProb).Nonempty
  · have hW0 : ∀ x i, 0 ≤ A.avgWeight x i := fun x i ↦
      div_nonneg (A.totalIndexWeight_nonneg x i) hd_pos.le
    have hW1 : ∀ x, ∑ i : Fin N, A.avgWeight x i ≤ (t : ℝ) := fun x ↦ by
      unfold avgWeight
      rw [← Finset.sum_div, div_le_iff₀ hd_pos]
      simpa [mul_comm] using A.sum_totalIndexWeight_le x
    have hsub : unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.goodInputs γ x) ≤
        unifProbPred (fun x ↦ (∀ i, A.avgWeight x i ≤ γ) ∧
          (1 / (100 * (d : ℝ) ^ 2) : ℝ) ≤ distWSet (A.avgWeight x) x (accSet A.acceptProb)) := by
      refine unifProbPred_mono fun x ⟨hxRej, hxGood⟩ ↦ ⟨?_, ?_⟩
      · intro i
        unfold avgWeight
        rw [A.totalIndexWeight_eq_sum, div_le_iff₀ hd_pos]
        calc ∑ r : Fin d, A.roundIndexWeight x r i
            ≤ ∑ _r : Fin d, γ := Finset.sum_le_sum fun r _ ↦ hxGood r r.isLt i
          _ = γ * (d : ℝ) := by simp [mul_comm]
      · rw [le_distWSet_iff _ _ hAcc]
        intro y hyAcc
        have hfx : A.acceptProb x ≤ 1 / 3 := mem_rejSet.mp hxRej
        have hfy : 2 / 3 ≤ A.acceptProb y := mem_accSet.mp hyAcc
        have hgap : (1 / 5 : ℝ) ≤ Real.sqrt (A.acceptProb y) - Real.sqrt (A.acceptProb x) := by
          have h1 : Real.sqrt (2 / 3 : ℝ) ≤ Real.sqrt (A.acceptProb y) := Real.sqrt_le_sqrt hfy
          have h2 : Real.sqrt (A.acceptProb x) ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_le_sqrt hfx
          have h3 : (1 / 5 : ℝ) ≤ Real.sqrt (2 / 3 : ℝ) - Real.sqrt (1 / 3 : ℝ) := by
            have hsq : ((1 / 5 : ℝ) + Real.sqrt (1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt (2 / 3 : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by norm_num)]
              have hrt : Real.sqrt (1 / 3 : ℝ) ≤ 3 / 5 :=
                Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
              have hsq3 : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
              nlinarith
            nlinarith [Real.sqrt_nonneg (1 / 3 : ℝ), Real.sqrt_nonneg (2 / 3 : ℝ)]
          linarith
        have hhyb := (A.quantum_model_distinguish x y).1.trans (A.quantum_model_distinguish x y).2
        have hsum_sq : (1 / 100 : ℝ) ≤
            (∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y)) ^ 2 := by
          have h1 : (1 / 25 : ℝ) ≤
              (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 := by
            nlinarith
          nlinarith [mul_pow 2 (∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y)) 2]
        have hcs : (∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y)) ^ 2 ≤
            (d : ℝ) * ∑ r : Fin d, distW (A.roundIndexWeight x r) x y := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
            (fun _ ↦ (1 : ℝ)) (fun r ↦ Real.sqrt (distW (A.roundIndexWeight x r) x y))
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at h
          have hsq : ∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y) ^ 2 =
              ∑ r : Fin d, distW (A.roundIndexWeight x r) x y :=
            Finset.sum_congr rfl fun r _ ↦
              Real.sq_sqrt (distW_nonneg (A.roundIndexWeight_nonneg x r) x y)
          rw [hsq] at h
          exact h
        have hdist_eq : distW (A.avgWeight x) x y =
            (∑ r : Fin d, distW (A.roundIndexWeight x r) x y) / (d : ℝ) := by
          simp_rw [distW_eq_sum]
          unfold avgWeight
          simp_rw [A.totalIndexWeight_eq_sum]
          rw [← Finset.sum_div, Finset.sum_comm]
        rw [hdist_eq, div_le_div_iff₀ (by positivity) hd_pos]
        nlinarith
    have htal := talagrand_linf (accSet A.acceptProb) A.avgWeight hW0 ht_pos hW1 hγ
      (by positivity : (0 : ℝ) ≤ 1 / (100 * (d : ℝ) ^ 2))
    calc unifProb (accSet A.acceptProb) *
            unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.goodInputs γ x)
        ≤ unifProb (accSet A.acceptProb) *
            unifProbPred (fun x ↦ (∀ i, A.avgWeight x i ≤ γ) ∧
              (1 / (100 * (d : ℝ) ^ 2) : ℝ) ≤ distWSet (A.avgWeight x) x (accSet A.acceptProb)) :=
          mul_le_mul_of_nonneg_left hsub (unifProb_nonneg _)
      _ ≤ Real.exp (-((1 / (100 * (d : ℝ) ^ 2)) ^ 2) / (4 * γ * (t : ℝ))) := htal
      _ = Real.exp (-(1 : ℝ) / (40000 * (d : ℝ) ^ 4 * γ * (t : ℝ))) := by
          congr 1; field_simp [hd_pos.ne', hγ.ne', ht_pos.ne']; ring
  · have h0 : unifProb (accSet A.acceptProb) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hAcc, unifProb_empty]
    rw [h0, zero_mul]
    exact (Real.exp_pos _).le

/-- **Per-coordinate exponential tail bound** (`lem:query-weights-tail-overview`,
`technical-overview.tex:118-123` and core of `claim:induction`, `firstproof.tex:217-285`):
for any round `r` with `r ≥ 1` (0-indexed, i.e., round `r + 1 ≥ 2`), coordinate `i`, and
`𝔼[w_i^{(r)}] ≤ γ_r`,
`Pr[w_i^{(r)}(x) ≥ 4 γ_r ∧ x ∈ Good^{(< r)}(γ_{prev})] ≤ 2 exp(-γ_r^2 / (1024 r^4 γ_{prev} t))`. -/
theorem warmup_coord_tail_good (A : ParallelQuantumAlg N t d W)
    (ht : 0 < t) (r : Fin d) (hr : 0 < r.val) (i : Fin N)
    {γ_r γ_prev : ℝ} (hγr : 0 < γ_r) (hγprev : 0 < γ_prev)
    (hreg : 𝔼 x : Fin N → Bool, A.roundIndexWeight x r i ≤ γ_r) :
    unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i ∧ A.goodUpTo r.val γ_prev x) ≤
      2 * Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) := by
  classical
  have hr_pos : (0 : ℝ) < (r.val : ℝ) := Nat.cast_pos.mpr hr
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  set Aset : Finset (Fin N → Bool) := Finset.univ.filter fun y ↦ A.roundIndexWeight y r i < 2 * γ_r
  have hAset_prob : (1 / 2 : ℝ) ≤ unifProb Aset := by
    have hcomp : unifProb Asetᶜ ≤ 1 / 2 := by
      have hsub : unifProb Asetᶜ ≤ unifProbPred (fun y ↦ 2 * γ_r ≤ A.roundIndexWeight y r i) := by
        rw [unifProb_eq_unifProbPred]
        refine unifProbPred_mono fun y hy ↦ ?_
        simp only [Aset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hy
        exact hy
      have hmark := unifProbPred_markov (fun y ↦ A.roundIndexWeight_nonneg y r i)
        (by positivity : 0 < 2 * γ_r)
      have hdiv : (𝔼 y, A.roundIndexWeight y r i) / (2 * γ_r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hsub.trans (hmark.trans hdiv)
    have hc := unifProb_compl Aset
    linarith
  have hAset_ne : Aset.Nonempty := unifProb_pos_iff.mp (by linarith)
  set Wp := A.avgWeightPrefix r.val r.isLt.le
  have hW0 : ∀ x j, 0 ≤ Wp x j := fun x j ↦
    div_nonneg (Finset.sum_nonneg fun r' _ ↦ A.roundIndexWeight_nonneg x _ j) hr_pos.le
  have hW1 : ∀ x, ∑ j : Fin N, Wp x j ≤ (t : ℝ) := fun x ↦ by
    unfold Wp avgWeightPrefix
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hr_pos]
    calc ∑ r' : Fin r.val, ∑ j : Fin N,
            A.roundIndexWeight x ⟨r'.val, lt_of_lt_of_le r'.isLt r.isLt.le⟩ j
        ≤ ∑ _r' : Fin r.val, (t : ℝ) := Finset.sum_le_sum fun r' _ ↦ A.sum_roundIndexWeight_le x _
      _ = (t : ℝ) * (r.val : ℝ) := by simp [mul_comm]
  have hsub : unifProbPred (fun x ↦
        4 * γ_r ≤ A.roundIndexWeight x r i ∧ A.goodUpTo r.val γ_prev x) ≤
      unifProbPred (fun x ↦ (∀ j, Wp x j ≤ γ_prev) ∧
        (γ_r / (16 * (r.val : ℝ) ^ 2)) ≤ distWSet (Wp x) x Aset) := by
    refine unifProbPred_mono fun x ⟨hxw, hxGood⟩ ↦ ⟨?_, ?_⟩
    · intro j
      unfold Wp avgWeightPrefix
      rw [div_le_iff₀ hr_pos]
      calc ∑ r' : Fin r.val, A.roundIndexWeight x ⟨r'.val, lt_of_lt_of_le r'.isLt r.isLt.le⟩ j
          ≤ ∑ _r' : Fin r.val, γ_prev := Finset.sum_le_sum fun r' _ ↦ hxGood _ r'.isLt j
        _ = γ_prev * (r.val : ℝ) := by simp [mul_comm]
    · rw [le_distWSet_iff _ _ hAset_ne]
      intro y hyA
      have hyw : A.roundIndexWeight y r i ≤ (4 * γ_r) / 2 := by
        have hlt : A.roundIndexWeight y r i < 2 * γ_r := (Finset.mem_filter.mp hyA).2
        linarith
      have hprog := A.quantum_model_progress_index x y r i (by positivity : 0 ≤ 4 * γ_r) hxw hyw
      have hsqrt4 : Real.sqrt (4 * γ_r) = 2 * Real.sqrt γ_r := by
        rw [Real.sqrt_mul (by norm_num)]
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [hsqrt4] at hprog
      have hsum_ge : (1 / 4 : ℝ) * Real.sqrt γ_r ≤
          ∑ r' : Fin r.val,
            Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) := by
        linarith
      have hcs : (∑ r' : Fin r.val,
            Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y)) ^ 2 ≤
          (r.val : ℝ) * ∑ r' : Fin r.val,
            distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r.val))
          (fun _ ↦ (1 : ℝ))
          (fun r' ↦ Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h
        have hsq : ∑ r' : Fin r.val,
            Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) ^ 2 =
            ∑ r' : Fin r.val, distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y :=
          Finset.sum_congr rfl fun r' _ ↦
            Real.sq_sqrt (distW_nonneg (A.roundIndexWeight_nonneg x _ ) x y)
        rw [hsq] at h
        exact h
      have hsq_ge : γ_r / 16 ≤
          (r.val : ℝ) * ∑ r' : Fin r.val,
            distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y := by
        have h1 : ((1 / 4 : ℝ) * Real.sqrt γ_r) ^ 2 = γ_r / 16 := by
          rw [mul_pow, Real.sq_sqrt hγr.le]; ring
        have h2 : ((1 / 4 : ℝ) * Real.sqrt γ_r) ^ 2 ≤
            (∑ r' : Fin r.val,
              Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y)) ^ 2 :=
          by nlinarith [Real.sqrt_nonneg γ_r]
        linarith
      have hdist_eq : distW (Wp x) x y =
          (∑ r' : Fin r.val,
            distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) / (r.val : ℝ) := by
        simp_rw [distW_eq_sum]
        unfold Wp avgWeightPrefix
        rw [← Finset.sum_div, Finset.sum_comm]
      rw [hdist_eq, div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
  have htal := talagrand_linf Aset Wp hW0 ht_pos hW1 hγprev
    (by positivity : 0 ≤ γ_r / (16 * (r.val : ℝ) ^ 2))
  have hprod : (1 / 2 : ℝ) *
      unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i ∧ A.goodUpTo r.val γ_prev x) ≤
      Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) := by
    calc (1 / 2 : ℝ) *
          unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i ∧ A.goodUpTo r.val γ_prev x)
        ≤ unifProb Aset *
            unifProbPred (fun x ↦ (∀ j, Wp x j ≤ γ_prev) ∧
              (γ_r / (16 * (r.val : ℝ) ^ 2)) ≤ distWSet (Wp x) x Aset) :=
          mul_le_mul hAset_prob hsub (unifProbPred_nonneg _) (unifProb_nonneg Aset)
      _ ≤ Real.exp (-((γ_r / (16 * (r.val : ℝ) ^ 2)) ^ 2) / (4 * γ_prev * (t : ℝ))) := htal
      _ = Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) := by
          congr 1; field_simp [hr_pos.ne', hγprev.ne', ht_pos.ne']; ring
  linarith

/-- **Overview inductive step** (`lem:query-weights-tail-overview`,
`technical-overview.tex:118-123`). -/
theorem warmup_query_weight_tail (A : ParallelQuantumAlg N t d W)
    (ht : 0 < t) (r : Fin d) (hr : 0 < r.val) (i : Fin N)
    {γ_r γ_prev : ℝ} (hγr : 0 < γ_r) (hγprev : 0 < γ_prev)
    (hreg : 𝔼 x : Fin N → Bool, A.roundIndexWeight x r i ≤ γ_r) :
    unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i) ≤
      unifProbPred (A.badUpTo r.val γ_prev) +
        2 * Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) := by
  have hcover : unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i) ≤
      unifProbPred (A.badUpTo r.val γ_prev) +
        unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i ∧ A.goodUpTo r.val γ_prev x) := by
    refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
    by_cases hg : A.goodUpTo r.val γ_prev x
    · exact Or.inr ⟨hx, hg⟩
    · exact Or.inl hg
  linarith [A.warmup_coord_tail_good ht r hr i hγr hγprev hreg]

/-- **Inductive step: goodness is preserved w.h.p.** (`claim:induction`, `firstproof.tex:217-229`,
requiring `∀ i, 𝔼[w_i^{(r)}] ≤ γ_r` and `γ_{prev} ≤ 4 γ_r`). -/
theorem warmup_inductive_step (A : ParallelQuantumAlg N t d W)
    (ht : 0 < t) (r : Fin d) (hr : 0 < r.val)
    {γ_r γ_prev : ℝ} (hγr : 0 < γ_r) (hγprev : 0 < γ_prev) (hle : γ_prev ≤ 4 * γ_r)
    (hreg : ∀ i : Fin N, 𝔼 x : Fin N → Bool, A.roundIndexWeight x r i ≤ γ_r) :
    unifProbPred (fun x ↦ A.badUpTo (r.val + 1) (4 * γ_r) x ∧ A.goodUpTo r.val γ_prev x) ≤
      2 * (N : ℝ) * Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) := by
  have hsub : unifProbPred (fun x ↦ A.badUpTo (r.val + 1) (4 * γ_r) x ∧ A.goodUpTo r.val γ_prev x) ≤
      unifProbPred (fun x ↦ ∃ i ∈ (Finset.univ : Finset (Fin N)),
        4 * γ_r ≤ A.roundIndexWeight x r i ∧ A.goodUpTo r.val γ_prev x) := by
    refine unifProbPred_mono fun x ⟨hbad, hgood⟩ ↦ ?_
    unfold badUpTo goodUpTo at hbad
    push Not at hbad
    obtain ⟨r', hr'lt, i, hi⟩ := hbad
    have hr'eq : r' = r := by
      by_contra hne
      have hlt : r'.val < r.val := by
        have : r'.val ≠ r.val := fun heq ↦ hne (Fin.ext heq)
        omega
      linarith [hgood r' hlt i]
    subst hr'eq
    exact ⟨i, Finset.mem_univ i, hi.le, hgood⟩
  calc unifProbPred (fun x ↦ A.badUpTo (r.val + 1) (4 * γ_r) x ∧ A.goodUpTo r.val γ_prev x)
      ≤ ∑ i : Fin N, unifProbPred (fun x ↦ 4 * γ_r ≤ A.roundIndexWeight x r i ∧
          A.goodUpTo r.val γ_prev x) :=
        hsub.trans (unifProbPred_exists_le Finset.univ _)
    _ ≤ ∑ _i : Fin N, 2 * Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ A.warmup_coord_tail_good ht r hr i hγr hγprev (hreg i)
    _ = 2 * (N : ℝ) * Real.exp (-(γ_r ^ 2) / (1024 * (r.val : ℝ) ^ 4 * γ_prev * (t : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Regularity implies few bad inputs** (`lem:regularity implies few bad inputs`,
`firstproof.tex:55-58,291-308`):
with explicit doubly-exponential threshold `B = 40000 d^4 t · max(1, ln(2 d N / δ))`, if `A`
is `B^{-(2^d)}`-regular, then `Pr[Bad(B⁻¹)] ≤ δ`. -/
theorem warmup_regularity_few_bad (A : ParallelQuantumAlg N t d W)
    (hd : 0 < d) (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ)
    (hreg : A.IsRegular ((40000 * (d : ℝ) ^ 4 * (t : ℝ) *
      max 1 (Real.log (2 * (d : ℝ) * (N : ℝ) / δ))) ^ (-(2 ^ d : ℤ)))) :
    unifProbPred (A.badInputs ((40000 * (d : ℝ) ^ 4 * (t : ℝ) *
      max 1 (Real.log (2 * (d : ℝ) * (N : ℝ) / δ)))⁻¹)) ≤ δ := by
  set L := max 1 (Real.log (2 * (d : ℝ) * (N : ℝ) / δ))
  set B := 40000 * (d : ℝ) ^ 4 * (t : ℝ) * L
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hL1 : 1 ≤ L := le_max_left _ _
  have hB_ge : 40000 ≤ B := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd1
    have hdt : (1 : ℝ) ≤ (d : ℝ) ^ 4 * (t : ℝ) := one_le_mul_of_one_le_of_one_le hd4 ht1
    have hdtL : (1 : ℝ) ≤ (d : ℝ) ^ 4 * (t : ℝ) * L := one_le_mul_of_one_le_of_one_le hdt hL1
    simp only [B]
    linarith
  have hB_pos : 0 < B := by linarith
  -- Define thresholds `γ k = B ^ (-(2^(d - k + 1) - 1))` for `k = 1, ..., d`.
  let a : ℕ → ℕ := fun k ↦ 2 ^ (d - k + 1) - 1
  let γ : ℕ → ℝ := fun k ↦ B ^ (-(a k : ℤ))
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ zpow_pos hB_pos _
  have hγ_d : γ d = B⁻¹ := by
    have had : a d = 1 := by simp [a]
    simp [γ, had]
  have hγ_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ d → γ k₁ ≤ γ k₂ := fun k₁ k₂ h12 h2d ↦ by
    apply zpow_le_zpow_right₀ (by linarith)
    have hpow : (2 : ℕ) ^ (d - k₂ + 1) ≤ 2 ^ (d - k₁ + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have ha : a k₂ ≤ a k₁ := Nat.sub_le_sub_right hpow 1
    exact Int.neg_le_neg (Int.ofNat_le.mpr ha)
  have hγ_step : ∀ k, 1 ≤ k → k < d → γ k = (γ (k + 1)) ^ 2 / B := fun k hk hkd ↦ by
    have heq : a k = 2 * a (k + 1) + 1 := by
      simp only [a]
      have hsub : d - k + 1 = (d - (k + 1) + 1) + 1 := by omega
      have h1 : 1 ≤ 2 ^ (d - (k + 1) + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [hsub, pow_succ]
      omega
    simp only [γ]
    rw [← zpow_natCast, ← zpow_mul, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hB_pos.ne']
    congr 1
    rw [heq]
    push_cast
    ring
  have hγ_le_one : ∀ k, γ k ≤ 1 := fun k ↦ by
    apply zpow_le_one_of_nonpos₀ (by linarith)
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
  have hη_le_γ1 : B ^ (-(2 ^ d : ℤ)) ≤ γ 1 := by
    apply zpow_le_zpow_right₀ (by linarith)
    have ha1 : a 1 ≤ 2 ^ d := by
      simp only [a]
      have heq : d - 1 + 1 = d := by omega
      rw [heq]
      exact Nat.sub_le _ 1
    have h1 : ((a 1 : ℕ) : ℤ) ≤ ((2 ^ d : ℕ) : ℤ) := Int.ofNat_le.mpr ha1
    simpa using Int.neg_le_neg h1
  -- Round 1 is always good (`w_i^{(0)}(x) = 𝔼[w_i^{(0)}] ≤ 𝔼[W_i] ≤ η ≤ γ 1`).
  have hgood1 : ∀ x : Fin N → Bool, A.goodUpTo 1 (γ 1) x := by
    intro x r' hr' i
    have hr'0 : r' = ⟨0, hd⟩ := Fin.ext (by dsimp only; omega)
    subst hr'0
    have hconst : A.roundIndexWeight x ⟨0, hd⟩ i = 𝔼 y, A.roundIndexWeight y ⟨0, hd⟩ i := by
      have : ∀ y, A.roundIndexWeight y ⟨0, hd⟩ i = A.roundIndexWeight x ⟨0, hd⟩ i :=
        fun y ↦ A.quantum_model_initial_index hd i y x
      simp [this]
    have hle_tot : 𝔼 y, A.roundIndexWeight y ⟨0, hd⟩ i ≤ 𝔼 y, A.totalIndexWeight y i :=
      Finset.expect_le_expect fun y _ ↦ A.roundIndexWeight_le_totalIndexWeight y ⟨0, hd⟩ i
    linarith [hreg.le i, hη_le_γ1]
  -- Telescope: `Bad^{(≤ d)}(γ d) ⊆ ⋃_{r = 1}^{d-1} (Bad^{(≤ r+1)}(γ (r+1)) ∩ Good^{(≤ r)}(γ r))`.
  have htele : ∀ k, 1 ≤ k → k ≤ d →
      unifProbPred (A.badUpTo k (γ k)) ≤
        ∑ j ∈ Finset.Ico 1 k,
          unifProbPred (fun x ↦ A.badUpTo (j + 1) (γ (j + 1)) x ∧ A.goodUpTo j (γ j) x) := by
    intro k hk hkd
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hzero : unifProbPred (A.badUpTo 1 (γ 1)) = 0 := by
          classical
          rw [unifProbPred_eq_unifProb]
          have hemp : (Finset.univ.filter (A.badUpTo 1 (γ 1))) = ∅ := by
            ext x; simp [badUpTo, hgood1 x]
          rw [hemp, unifProb_empty]
        simp [hzero]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [Finset.sum_Ico_succ_top hk1]
        have hsplit : unifProbPred (A.badUpTo (k + 1) (γ (k + 1))) ≤
            unifProbPred (A.badUpTo k (γ k)) +
              unifProbPred (fun x ↦ A.badUpTo (k + 1) (γ (k + 1)) x ∧ A.goodUpTo k (γ k) x) := by
          refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
          by_cases hg : A.goodUpTo k (γ k) x
          · exact Or.inr ⟨hx, hg⟩
          · exact Or.inl hg
        linarith [ih hk1 (Nat.le_of_succ_le hkd)]
  have hslice : ∀ j ∈ Finset.Ico 1 d,
      unifProbPred (fun x ↦ A.badUpTo (j + 1) (γ (j + 1)) x ∧ A.goodUpTo j (γ j) x) ≤
        δ / (d : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjd : j < d := hj.2
    let r : Fin d := ⟨j, hjd⟩
    have hγ_rec := hγ_step j hj1 hjd
    have hle4 : γ j ≤ 4 * (γ (j + 1) / 4) := by
      have := hγ_mono j (j + 1) (by omega) hjd
      linarith
    have hreg_r : ∀ i : Fin N, 𝔼 x, A.roundIndexWeight x r i ≤ γ (j + 1) / 4 := fun i ↦ by
      have h1 : 𝔼 x, A.roundIndexWeight x r i ≤ 𝔼 x, A.totalIndexWeight x i :=
        Finset.expect_le_expect fun x _ ↦ A.roundIndexWeight_le_totalIndexWeight x r i
      have h2 : B ^ (-(2 ^ d : ℤ)) ≤ γ j :=
        hη_le_γ1.trans (hγ_mono 1 j hj1 hjd.le)
      have h3 : γ j ≤ γ (j + 1) / 4 := by
        rw [hγ_rec]
        have hle1 : γ (j + 1) ≤ 1 := hγ_le_one (j + 1)
        have hsq : γ (j + 1) ^ 2 ≤ γ (j + 1) := by nlinarith [hγ_pos (j + 1)]
        have : γ (j + 1) ^ 2 / B ≤ γ (j + 1) / 40000 := by
          calc γ (j + 1) ^ 2 / B ≤ γ (j + 1) / B := div_le_div_of_nonneg_right hsq hB_pos.le
            _ ≤ γ (j + 1) / 40000 :=
                div_le_div_of_nonneg_left (hγ_pos _).le (by norm_num) hB_ge
        linarith [hγ_pos (j + 1)]
      linarith [hreg.le i]
    have hind := A.warmup_inductive_step ht r hj1 (by positivity : 0 < γ (j + 1) / 4)
      (hγ_pos j) hle4 hreg_r
    rw [show 4 * (γ (j + 1) / 4) = γ (j + 1) by ring] at hind
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Nat.cast_zero, mul_zero, zero_mul] at hind
      exact hind.trans (by positivity)
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hexp_arg : L ≤ (γ (j + 1) / 4) ^ 2 / (1024 * (j : ℝ) ^ 4 * γ j * (t : ℝ)) := by
        rw [hγ_rec]
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hjd_le : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hjd.le
        have hjd4 : (j : ℝ) ^ 4 ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ hjpos.le hjd_le 4
        have hsimp : (γ (j + 1) / 4) ^ 2 /
              (1024 * (j : ℝ) ^ 4 * (γ (j + 1) ^ 2 / B) * (t : ℝ)) =
            B / (16384 * (j : ℝ) ^ 4 * (t : ℝ)) := by
          field_simp [(hγ_pos (j + 1)).ne', hB_pos.ne', hjpos.ne', ht_pos.ne']
          ring
        rw [hsimp, le_div_iff₀ (by positivity)]
        simp only [B]
        have hcoef : 16384 * (j : ℝ) ^ 4 * (t : ℝ) ≤ 40000 * (d : ℝ) ^ 4 * (t : ℝ) := by
          have hj4_nn : 0 ≤ (j : ℝ) ^ 4 := by positivity
          have : 16384 * (j : ℝ) ^ 4 ≤ 40000 * (d : ℝ) ^ 4 := by linarith
          exact mul_le_mul_of_nonneg_right this ht_pos.le
        nlinarith [hL1, hcoef]
      have hexp_le : Real.exp (-((γ (j + 1) / 4) ^ 2) / (1024 * (j : ℝ) ^ 4 * γ j * (t : ℝ))) ≤
          δ / (2 * (d : ℝ) * (N : ℝ)) := by
        have hLlog : Real.log (2 * (d : ℝ) * (N : ℝ) / δ) ≤ L := le_max_right _ _
        have h1 : Real.exp (-((γ (j + 1) / 4) ^ 2) / (1024 * (j : ℝ) ^ 4 * γ j * (t : ℝ))) ≤
            Real.exp (-Real.log (2 * (d : ℝ) * (N : ℝ) / δ)) := by
          apply Real.exp_le_exp.mpr
          have : -((γ (j + 1) / 4) ^ 2) / (1024 * (j : ℝ) ^ 4 * γ j * (t : ℝ)) =
              -((γ (j + 1) / 4) ^ 2 / (1024 * (j : ℝ) ^ 4 * γ j * (t : ℝ))) := by ring
          linarith
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
        exact h1
      calc unifProbPred (fun x ↦ A.badUpTo (j + 1) (γ (j + 1)) x ∧ A.goodUpTo j (γ j) x)
          ≤ 2 * (N : ℝ) *
              Real.exp (-((γ (j + 1) / 4) ^ 2) / (1024 * (j : ℝ) ^ 4 * γ j * (t : ℝ))) := hind
        _ ≤ 2 * (N : ℝ) * (δ / (2 * (d : ℝ) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = δ / (d : ℝ) := by field_simp [hNpos.ne', hd_pos.ne']
  unfold badInputs
  rw [← hγ_d]
  calc unifProbPred (A.badUpTo d (γ d))
      ≤ ∑ j ∈ Finset.Ico 1 d,
          unifProbPred (fun x ↦ A.badUpTo (j + 1) (γ (j + 1)) x ∧ A.goodUpTo j (γ j) x) :=
        htele d hd le_rfl
    _ ≤ ∑ _j ∈ Finset.Ico 1 d, (δ / (d : ℝ)) := Finset.sum_le_sum hslice
    _ = ((d - 1 : ℕ) : ℝ) * (δ / (d : ℝ)) := by simp
    _ ≤ (d : ℝ) * (δ / (d : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le d 1
    _ = δ := by field_simp [hd_pos.ne']

/-- **Warm-up doubly-exponential bound with `N`-dependence** (`lem:regular implies biased`,
`firstproof.tex:13-18`):
if `A` is `η`-regular with `η ≤ (40000 d^4 t · max(1, ln(4 d N / δ^2)))^{-(2^d)}`,
then `min(Pr[Acc_f], Pr[Rej_f]) ≤ δ`. -/
theorem warmup_regular_implies_biased (A : ParallelQuantumAlg N t d W)
    (hd : 0 < d) (ht : 0 < t) {δ : ℝ} (hδ0 : 0 < δ)
    {η : ℝ}
    (hη : η ≤ (40000 * (d : ℝ) ^ 4 * (t : ℝ) *
      max 1 (Real.log (4 * (d : ℝ) * (N : ℝ) / δ ^ 2))) ^ (-(2 ^ d : ℤ)))
    (hreg : A.IsRegular η) :
    min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb)) ≤ δ := by
  by_cases hN0 : N = 0
  · subst hN0
    let x0 : Fin 0 → Bool := Fin.elim0
    by_cases hacc : x0 ∈ accSet A.acceptProb
    · have hrej : rejSet A.acceptProb = ∅ := by
        ext y
        have hy : y = x0 := Subsingleton.elim y x0
        subst hy
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        have h1 := mem_accSet.mp hacc
        have h2 := mem_rejSet.mp hmem
        linarith
      rw [hrej, unifProb_empty]
      exact (min_le_right _ _).trans hδ0.le
    · have hacc_empty : accSet A.acceptProb = ∅ := by
        ext y
        have hy : y = x0 := Subsingleton.elim y x0
        subst hy
        simpa using hacc
      rw [hacc_empty, unifProb_empty]
      exact (min_le_left _ _).trans hδ0.le
  · set δ' := δ ^ 2 / 2
    have hδ'0 : 0 < δ' := by positivity
    have hlog_eq : 2 * (d : ℝ) * (N : ℝ) / δ' = 4 * (d : ℝ) * (N : ℝ) / δ ^ 2 := by
      simp only [δ']; field_simp [hδ0.ne']; ring
    set L := max 1 (Real.log (4 * (d : ℝ) * (N : ℝ) / δ ^ 2))
    set B := 40000 * (d : ℝ) ^ 4 * (t : ℝ) * L
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hL1 : 1 ≤ L := le_max_left _ _
    have hLpos : 0 < L := by linarith
    have hB_pos : 0 < B := by positivity
    have hreg' : A.IsRegular (B ^ (-(2 ^ d : ℤ))) := hreg.mono hη
    have hbad : unifProbPred (A.badInputs B⁻¹) ≤ δ' := by
      have h := A.warmup_regularity_few_bad hd ht hδ'0 (by simpa only [hlog_eq] using hreg')
      simpa only [hlog_eq] using h
    have hgood := A.warmup_good_inputs_biased hd ht (inv_pos.mpr hB_pos)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hgood_le : Real.exp (-(1 : ℝ) / (40000 * (d : ℝ) ^ 4 * B⁻¹ * (t : ℝ))) ≤ δ' := by
      have hsimp : -(1 : ℝ) / (40000 * (d : ℝ) ^ 4 * B⁻¹ * (t : ℝ)) = -L := by
        simp only [B]; field_simp [hd_pos.ne', ht_pos.ne', hLpos.ne']
      rw [hsimp]
      have hge : 1 / δ' ≤ 4 * (d : ℝ) * (N : ℝ) / δ ^ 2 := by
        simp only [δ', one_div, inv_div]
        have : 2 ≤ 4 * (d : ℝ) * (N : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_right this (by positivity)
      have hlog : Real.log (1 / δ') ≤ L :=
        (Real.log_le_log (by positivity) hge).trans (le_max_right _ _)
      calc Real.exp (-L) ≤ Real.exp (-Real.log (1 / δ')) := Real.exp_le_exp.mpr (by linarith)
        _ = δ' := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hrej_split : unifProb (rejSet A.acceptProb) ≤
        unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.goodInputs B⁻¹ x) +
          unifProbPred (A.badInputs B⁻¹) := by
      have h1 : unifProb (rejSet A.acceptProb) =
          unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb) := by
        classical
        rw [unifProbPred_eq_unifProb]
        congr 1; ext x; simp
      rw [h1]
      refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
      by_cases hg : A.goodInputs B⁻¹ x
      · exact Or.inl ⟨hx, hg⟩
      · exact Or.inr hg
    have hacc0 : 0 ≤ unifProb (accSet A.acceptProb) := unifProb_nonneg _
    have hacc1 : unifProb (accSet A.acceptProb) ≤ 1 := unifProb_le_one _
    have hrej0 : 0 ≤ unifProb (rejSet A.acceptProb) := unifProb_nonneg _
    have hprod : unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb) ≤ δ ^ 2 := by
      calc unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb)
          ≤ unifProb (accSet A.acceptProb) *
              (unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.goodInputs B⁻¹ x) +
                unifProbPred (A.badInputs B⁻¹)) :=
            mul_le_mul_of_nonneg_left hrej_split hacc0
        _ = unifProb (accSet A.acceptProb) *
              unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.goodInputs B⁻¹ x) +
              unifProb (accSet A.acceptProb) * unifProbPred (A.badInputs B⁻¹) := by ring
        _ ≤ Real.exp (-(1 : ℝ) / (40000 * (d : ℝ) ^ 4 * B⁻¹ * (t : ℝ))) +
              1 * unifProbPred (A.badInputs B⁻¹) := by
            gcongr
            exact unifProbPred_nonneg _
        _ ≤ δ' + δ' := by linarith
        _ = δ ^ 2 := by simp only [δ']; ring
    set m := min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))
    have hm0 : 0 ≤ m := le_min hacc0 hrej0
    have hm_sq : m ^ 2 ≤ δ ^ 2 := by
      have hm1 : m ≤ unifProb (accSet A.acceptProb) := min_le_left _ _
      have hm2 : m ≤ unifProb (rejSet A.acceptProb) := min_le_right _ _
      nlinarith
    nlinarith [sq_nonneg (m - δ)]

end ParallelQuantumAlg

end Papers.arxiv_2608_19158
