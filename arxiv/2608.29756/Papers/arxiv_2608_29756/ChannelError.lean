module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2608_29756.L1Bound

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PRHS Channel Error Bounds and Analysis of the Multi-Step Bound (`eq:accuracy`)

This file formalizes the main-text PRHS channel definitions and accuracy analysis
(`main.tex:129-174`) of *Pathwise Random Hamiltonian Simulation* (`arXiv:2608.29756`):

1. **General Banach-algebra PRHS channel and single-step error bound**: using Theorem 1
   (`qDist_isOrderMScheme`), all Taylor terms of degree `≤ M` cancel between the PRHS channel
   `𝒞_M(t)` and the exact evolution `e^{t ℒ}`, yielding the rigorous single-step norm bound
   `(1/2) ‖𝒞_M(t) - e^{t ℒ}‖ ≤ ((1 + ‖q_M‖₁)/2) · ((2 Λ t)^{M+1} / (M+1)!) e^{2 Λ t}`,
   which reduces identically to Campbell's exact qDrift bound `2 (Λ t)² e^{2 Λ t}` at `M = 1`.
2. **Rigorous `N`-step error bounds**: subadditivity `‖ℰ^N - 𝒰^N‖ ≤ N ‖ℰ - 𝒰‖` holds whenever
   `‖ℰ‖ ≤ 1` (in particular at `M = 1`), while in general `‖ℰ^N - 𝒰^N‖ ≤ (1 + ‖ℰ - 𝒰‖)^N - 1`.
3. **Counterexample to literal `eq:accuracy` (`main.tex:170`) for `M ≥ 3`**: because `q_3` is a
   signed quasi-probability with `‖q_3‖₁ > 1`, the PRHS superoperator `𝒞_3(t)` is not in general
   trace-norm contractive; on a 1-qubit diagonal Pauli Hamiltonian (`H₀ = Z`, `H₁ = -Z`,
   `μ = (1/4, 3/4)`, `M = 3`, `t = 3π/4`, `N = 100`, `ρ = |+⟩⟨+|`), the trace distance exceeds
   the literal RHS `N · ((2 Λ T / N)^{M+1} / (M+1)!) e^{2 Λ T / N}`.

## Main definitions

- `Papers.arxiv_2608_29756.wordChannel`, `Papers.arxiv_2608_29756.prhsChannel`,
  `Papers.arxiv_2608_29756.exactChannel`: Banach-algebra PRHS and exact evolution channels.
- `Papers.arxiv_2608_29756.unitaryChannel`, `Papers.arxiv_2608_29756.prhsMatrixChannel`,
  `Papers.arxiv_2608_29756.exactMatrixChannel`: quantum matrix channels on `Matrix d d ℂ`.

## Main results

- `Papers.arxiv_2608_29756.prhsChannel_sub_exactChannel_norm_le`: sharp single-step error bound
  with factor `(1 + ‖q_M‖₁) / 2`.
- `Papers.arxiv_2608_29756.prhsChannel_one_sub_exactChannel_norm_le`: exact `M = 1` qDrift
  single-step bound `2 (Λ t)² e^{2 Λ t}`.
- `Papers.arxiv_2608_29756.pow_sub_pow_norm_le_of_contraction`,
  `Papers.arxiv_2608_29756.pow_sub_pow_norm_le`: contractive and general `N`-step bounds.
- `Papers.arxiv_2608_29756.counterexample_not_traceNorm_contractive`,
  `Papers.arxiv_2608_29756.counterexample_eq_accuracy`: 1-qubit counterexample showing
  non-contractivity of `𝒞_3` and refuting literal `eq:accuracy` (`main.tex:170`).
-/

namespace Papers.arxiv_2608_29756

open Finset FormalNoncommSeries Matrix
open scoped BigOperators MatrixOrder

public section

/-! ### Banach-Algebra PRHS Channels and Taylor-Series Error Bounds -/

section BanachChannel

variable {ι : Type*} {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B]
  [CompleteSpace B]

/-- Single-word channel `𝒰_α(t) = ∏_{j=M}^1 exp((Λ t / M) L_{α_j})` (`main.tex:137-149`). -/
noncomputable def wordChannel (L : ι → B) (Λ t : ℝ) {M : ℕ} (α : Fin M → ι) : B :=
  ((wordOfFn α).reverse.map fun γ ↦ NormedSpace.exp (((Λ * t / (M : ℝ)) : ℝ) • L γ)).prod

/-- Order-`M` PRHS channel `𝒞_M(t) = ∑_{α ∈ Ω^M} q_M(α) 𝒰_α(t)` (`main.tex:149`). -/
noncomputable def prhsChannel [Fintype ι] [DecidableEq ι] (L : ι → B) (μ : ι → ℝ) (Λ t : ℝ)
    (M : ℕ) : B :=
  ∑ α : Fin M → ι, qDist M μ α • wordChannel L Λ t α

/-- Exact evolution channel `e^{t ℒ} = exp((Λ t) ∑_γ μ_γ L_γ)` (`main.tex:134`). -/
noncomputable def exactChannel [Fintype ι] (L : ι → B) (μ : ι → ℝ) (Λ t : ℝ) : B :=
  NormedSpace.exp ((Λ * t) • ∑ γ : ι, μ γ • L γ)

/-- Degree-`k` evaluation of a formal noncommutative series in `B` at step scale `c`. -/
private noncomputable def evalFormalDeg [Fintype ι] (L : ι → B) (c : ℝ) (k : ℕ)
    (f : FormalNoncommSeries ℝ ι) : B :=
  ∑ w : Fin k → ι, (f.coeff (wordOfFn w) * c ^ k) • ((wordOfFn w).map L).prod

/-- Scalar exponential tail bound `∑' k, x^{n+k} / (n+k)! ≤ (x^n / n!) e^x` for `x ≥ 0`. -/
private lemma real_exp_tail_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∑' k : ℕ, x ^ (n + k) / ((n + k).factorial : ℝ)) ≤
      (x ^ n / (n.factorial : ℝ)) * Real.exp x := by
  have hterm : ∀ k : ℕ, x ^ (n + k) / ((n + k).factorial : ℝ) ≤
      (x ^ n / (n.factorial : ℝ)) * (x ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac : n.factorial * k.factorial ≤ (n + k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
      rw [Nat.add_sub_cancel_left] at h
      have hpos : 1 ≤ Nat.choose (n + k) n := Nat.choose_pos (Nat.le_add_right n k)
      calc
        n.factorial * k.factorial
          = 1 * (n.factorial * k.factorial) := (one_mul _).symm
        _ ≤ Nat.choose (n + k) n * (n.factorial * k.factorial) :=
            Nat.mul_le_mul_right _ hpos
        _ = (n + k).factorial := by linarith
    have hfacR : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
      exact_mod_cast hfac
    rw [pow_add, ← mul_div_mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfacR
  have hsum_exp : Summable fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) := by
    simpa [div_eq_inv_mul] using
      (Real.summable_pow_div_factorial x)
  have hsum_rhs : Summable fun k : ℕ ↦
      (x ^ n / (n.factorial : ℝ)) * (x ^ k / (k.factorial : ℝ)) :=
    hsum_exp.mul_left _
  have hsum_lhs : Summable fun k : ℕ ↦ x ^ (n + k) / ((n + k).factorial : ℝ) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hterm hsum_rhs
  calc
    (∑' k : ℕ, x ^ (n + k) / ((n + k).factorial : ℝ))
      ≤ ∑' k : ℕ, (x ^ n / (n.factorial : ℝ)) * (x ^ k / (k.factorial : ℝ)) :=
          hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (x ^ n / (n.factorial : ℝ)) * ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = (x ^ n / (n.factorial : ℝ)) * Real.exp x := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Degree-`k` Cauchy-product evaluation for a product of formal exponentials. -/
private lemma list_exp_hasSum_evalFormalDeg [Fintype ι] [DecidableEq ι] (L : ι → B)
    {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hL : ∀ γ, ‖L γ‖ ≤ K) :
    ∀ u : List ι,
      (∀ k, ‖evalFormalDeg L c k ((u.map fun γ ↦ formalExp (gen γ)).prod)‖ ≤
          ((u.length : ℝ) * c * K) ^ k / (k.factorial : ℝ)) ∧
      (∑' k : ℕ, evalFormalDeg L c k ((u.map fun γ ↦ formalExp (gen γ)).prod)) =
        (u.map fun γ ↦ NormedSpace.exp (c • L γ)).prod := by
  intro u
  induction u with
  | nil =>
    have hf : ∀ k, evalFormalDeg L c k (1 : FormalNoncommSeries ℝ ι) = if k = 0 then 1 else 0 := by
      intro k
      unfold evalFormalDeg
      cases k with
      | zero =>
        rw [Fintype.sum_unique]
        have hw : wordOfFn (default : Fin 0 → ι) = [] :=
          List.eq_nil_of_length_eq_zero (length_wordOfFn _)
        simp [hw]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        refine sum_eq_zero fun w _ ↦ ?_
        have hne : wordOfFn w ≠ [] := by
          intro h; have := congrArg List.length h; rw [length_wordOfFn] at this; simp at this
        simp [coeff_one, hne]
    constructor
    · intro k
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, zero_mul, hf]
      cases k <;> simp
    · simp only [List.map_nil, List.prod_nil, hf]
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [hk]
  | cons γ tl ih =>
    rcases ih with ⟨ih_norm, ih_tsum⟩
    set F : FormalNoncommSeries ℝ ι := (tl.map fun g ↦ formalExp (gen g)).prod
    let a : ℕ → B := fun m ↦ (c ^ m / (m.factorial : ℝ)) • (L γ) ^ m
    let g : ℕ → B := fun n ↦ evalFormalDeg L c n F
    have ha_norm : ∀ m, ‖a m‖ ≤ (c * K) ^ m / (m.factorial : ℝ) := by
      intro m
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_mul_eq_mul_div]
      gcongr
      exact (norm_pow_le (L γ) m).trans (pow_le_pow_left₀ (norm_nonneg _) (hL γ) m)
    have ha_sum : Summable fun m ↦ ‖a m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_norm
        (Real.summable_pow_div_factorial (c * K))
    have hg_sum : Summable fun n ↦ ‖g n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ih_norm
        (Real.summable_pow_div_factorial ((tl.length : ℝ) * c * K))
    have ha_tsum : ∑' m : ℕ, a m = NormedSpace.exp (c • L γ) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      refine tsum_congr fun m ↦ ?_
      simp only [a, smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
    -- Cauchy product of `a` and `g` equals `evalFormalDeg L c k (exp(gen γ) * F)`
    have hcauchy_eq : ∀ k,
        evalFormalDeg L c k (formalExp (gen γ) * F) =
        ∑ kl ∈ antidiagonal k, a kl.1 * g kl.2 := by
      intro k
      unfold evalFormalDeg
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hcoeff : ∀ w : Fin k → ι,
          (formalExp (gen γ) * F).coeff (wordOfFn w) =
          ∑ m ∈ range (k + 1),
            (if (wordOfFn w).take m = List.replicate m γ
              then (1 : ℝ) / (m.factorial : ℝ) else 0) *
              F.coeff ((wordOfFn w).drop m) := by
        intro w
        rw [coeff_mul, length_wordOfFn]
        refine sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have hlen_take : ((wordOfFn w).take m).length = m := by
          rw [List.length_take_of_le (by rw [length_wordOfFn]; exact hm_le)]
        have hexp1 : (formalExp (gen γ)).coeff ((wordOfFn w).take m) =
            if (wordOfFn w).take m = List.replicate m γ
            then (1 : ℝ) / (m.factorial : ℝ) else 0 := by
          have h1 := formalExp_gen_eq_embedGen γ 1
          rw [one_smul] at h1
          rw [h1, coeff_embedGen, hlen_take]
          split_ifs with h
          · simp [PowerSeries.coeff_exp]
          · rfl
        rw [hexp1]
      simp_rw [hcoeff, sum_mul, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      dsimp only [a, g, evalFormalDeg]
      rw [mul_sum]
      -- Filter words starting with `m` copies of `γ`, then biject with `Fin (k - m) → ι`
      let S : Finset (Fin k → ι) :=
        univ.filter fun w ↦ (wordOfFn w).take m = List.replicate m γ
      have hfilter :
          (∑ w : Fin k → ι,
            ((if (wordOfFn w).take m = List.replicate m γ
              then (1 : ℝ) / (m.factorial : ℝ) else 0) *
              F.coeff ((wordOfFn w).drop m) * c ^ k) • ((wordOfFn w).map L).prod) =
          ∑ w ∈ S,
            ((1 / (m.factorial : ℝ)) * F.coeff ((wordOfFn w).drop m) * c ^ k) •
              ((wordOfFn w).map L).prod := by
        symm
        rw [← sum_subset (subset_univ S)]
        · refine sum_congr rfl fun w hw ↦ ?_
          simp only [S, mem_filter, mem_univ, true_and] at hw
          rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
        · intro w _ hnot
          simp only [S, mem_filter, mem_univ, true_and] at hnot
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, zero_mul, zero_mul, zero_smul]
      rw [hfilter]
      symm
      refine sum_bij (fun (v : Fin (k - m) → ι) _ (i : Fin k) ↦
          if h : i.1 < m then γ else v ⟨i.1 - m, by omega⟩) ?_ ?_ ?_ ?_
      · intro v _
        simp only [S, mem_filter, mem_univ, true_and]
        apply List.ext_getElem
        · rw [List.length_take_of_le (by rw [length_wordOfFn]; exact hm_le), List.length_replicate]
        · intro i h1 h2
          rw [List.length_replicate] at h2
          rw [List.getElem_take, getElem_wordOfFn, List.getElem_replicate]
          simp [h2]
      · intro v₁ _ v₂ _ heq
        ext j
        have h := congrFun heq ⟨m + j.1, by omega⟩
        have hnot : ¬ m + j.1 < m := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at h
        exact h
      · intro w hw
        simp only [S, mem_filter, mem_univ, true_and] at hw
        refine ⟨fun j ↦ w ⟨m + j.1, by omega⟩, mem_univ _, ?_⟩
        ext i
        by_cases hi : i.1 < m
        · simp only [hi, ↓reduceDIte]
          have hget := congrArg (fun l ↦ l[i.1]?) hw
          simp only [List.getElem?_take_of_lt hi, List.getElem?_replicate, hi, ↓reduceIte] at hget
          have hw_i : (wordOfFn w)[i.1]? = some (w i) := by
            rw [List.getElem?_eq_getElem (by rw [length_wordOfFn]; exact i.2), getElem_wordOfFn]
          rw [hw_i, Option.some.injEq] at hget
          exact hget.symm
        · simp only [hi, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      · intro v _
        let w : Fin k → ι := fun i ↦ if h : i.1 < m then γ else v ⟨i.1 - m, by omega⟩
        have hword_eq : wordOfFn w = List.replicate m γ ++ wordOfFn v := by
          apply List.ext_getElem
          · rw [length_wordOfFn, List.length_append, List.length_replicate, length_wordOfFn]; omega
          · intro i h1 h2
            rw [getElem_wordOfFn]
            by_cases hi : i < m
            · simp only [w, hi, ↓reduceDIte]
              rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
            · simp only [w, hi, ↓reduceDIte]
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate, getElem_wordOfFn]
        have hdrop : (wordOfFn w).drop m = wordOfFn v := by
          rw [hword_eq, List.drop_append_of_le_length (by simp), List.drop_replicate,
            Nat.sub_self, List.replicate_zero, List.nil_append]
        have hprod : ((wordOfFn w).map L).prod = (L γ) ^ m * ((wordOfFn v).map L).prod := by
          rw [hword_eq, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
        rw [hdrop, hprod, smul_mul_smul_comm]
        congr 1
        have hpow : c ^ k = c ^ m * c ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hm_le]
        rw [hpow]; ring
    constructor
    · intro k
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [hcauchy_eq k, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      calc
        ‖∑ j ∈ range (k + 1), a j * g (k - j)‖
          ≤ ∑ j ∈ range (k + 1), ‖a j * g (k - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range (k + 1), ‖a j‖ * ‖g (k - j)‖ :=
            sum_le_sum fun j _ ↦ norm_mul_le _ _
        _ ≤ ∑ j ∈ range (k + 1),
              ((c * K) ^ j / (j.factorial : ℝ)) *
                (((tl.length : ℝ) * c * K) ^ (k - j) / ((k - j).factorial : ℝ)) :=
            sum_le_sum fun j _ ↦ mul_le_mul (ha_norm j) (ih_norm (k - j)) (norm_nonneg _)
              (by positivity)
        _ = (((tl.length : ℝ) + 1) * c * K) ^ k / (k.factorial : ℝ) := by
            have hbin := add_pow (c * K) ((tl.length : ℝ) * c * K) k
            have hsum_eq : c * K + (tl.length : ℝ) * c * K =
                ((tl.length : ℝ) + 1) * c * K := by ring
            rw [hsum_eq] at hbin
            rw [hbin, Finset.sum_div]
            refine sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
            have hch := Nat.choose_mul_factorial_mul_factorial hj_le
            have hchR : (Nat.choose k j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
                (k.factorial : ℝ) := by exact_mod_cast hch
            have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
            have h2 : ((k - j).factorial : ℝ) ≠ 0 := by positivity
            have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
            field_simp
            rw [← hchR]; ring
    · simp only [List.map_cons, List.prod_cons]
      rw [← ha_tsum, ← ih_tsum,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_sum hg_sum]
      exact tsum_congr fun k ↦ hcauchy_eq k

omit [NormOneClass B] [CompleteSpace B] in
/-- Degree-`k` evaluation of `formalExp (M • weightedGen μ)` at step scale `c = Λ * t / M`
equals the `k`-th Taylor term of `exactChannel L μ Λ t`. -/
private lemma evalFormalDeg_exact [Fintype ι] [DecidableEq ι] (L : ι → B) (μ : ι → ℝ)
    {M : ℕ} (hM : 1 ≤ M) (Λ t : ℝ) (k : ℕ) :
    evalFormalDeg L (Λ * t / (M : ℝ)) k (formalExp ((M : ℝ) • weightedGen μ)) =
      (((Λ * t) ^ k / (k.factorial : ℝ)) • (∑ γ : ι, μ γ • L γ) ^ k) := by
  unfold evalFormalDeg
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hword_rev : ∀ w : Fin k → ι, (wordOfFn w).reverse = wordOfFn (fun i ↦ w (Fin.rev i)) := by
    intro w
    apply List.ext_getElem (by simp [length_wordOfFn])
    intro i h1 h2
    rw [List.getElem_reverse, getElem_wordOfFn, getElem_wordOfFn]
    congr 1; apply Fin.ext; simp only [length_wordOfFn, Fin.val_rev]; omega
  have hpow : (∑ γ : ι, μ γ • L γ) ^ k =
      ∑ w : Fin k → ι, (∏ i : Fin k, μ (w i)) • ((wordOfFn w).map L).prod := by
    rw [sum_pow_eq_sum_word_prod]
    let e : (Fin k → ι) ≃ (Fin k → ι) :=
      { toFun := fun w i ↦ w (Fin.rev i)
        invFun := fun w i ↦ w (Fin.rev i)
        left_inv := fun w ↦ funext fun i ↦ by simp
        right_inv := fun w ↦ funext fun i ↦ by simp }
    refine Fintype.sum_equiv e _ _ fun w ↦ ?_
    rw [hword_rev w]
    have hsmul : ∀ (l : List ι), (l.map fun γ ↦ μ γ • L γ).prod =
        (l.map μ).prod • (l.map L).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ihl => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, ihl, smul_mul_smul_comm]
    rw [hsmul]
    congr 1
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [length_wordOfFn]
    · intro i h1 h2
      rw [List.getElem_map, getElem_wordOfFn, List.getElem_ofFn]
      rfl
  rw [hpow, smul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [smul_smul, coeff_formalExp_weightedGen, length_wordOfFn]
  congr 1
  have hprod : ((wordOfFn w).map μ).prod = ∏ i : Fin k, μ (w i) := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [length_wordOfFn]
    · intro i h1 h2
      rw [List.getElem_map, getElem_wordOfFn, List.getElem_ofFn]
  rw [hprod, div_pow]
  field_simp

omit [NormOneClass B] [NormedAlgebra ℝ B] in
/-- Abstract tail bound for a Banach-space series dominated termwise by `C ^ k / k!`. -/
private lemma norm_tsum_sub_range_le {g : ℕ → B} {C : ℝ} (hC : 0 ≤ C) (M : ℕ)
    (hnorm : ∀ k, ‖g k‖ ≤ C ^ k / (k.factorial : ℝ)) :
    ‖(∑' k : ℕ, g k) - ∑ k ∈ range (M + 1), g k‖ ≤
      (C ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp C := by
  have hsum_norm : Summable fun k ↦ ‖g k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm (Real.summable_pow_div_factorial C)
  have hsplit := hsum_norm.of_norm.sum_add_tsum_nat_add (M + 1)
  have hdiff : (∑' k : ℕ, g k) - ∑ k ∈ range (M + 1), g k = ∑' k : ℕ, g (k + (M + 1)) :=
    (eq_sub_of_add_eq' hsplit).symm
  rw [hdiff]
  have hsum_shift : Summable fun k : ℕ ↦ ‖g (k + (M + 1))‖ :=
    (summable_nat_add_iff (M + 1)).mpr hsum_norm
  have hsum_bound : Summable fun k : ℕ ↦ C ^ (M + 1 + k) / ((M + 1 + k).factorial : ℝ) :=
    ((summable_nat_add_iff (M + 1)).mpr (Real.summable_pow_div_factorial C)).congr
      fun k ↦ by rw [add_comm]
  calc
    ‖∑' k : ℕ, g (k + (M + 1))‖
      ≤ ∑' k : ℕ, ‖g (k + (M + 1))‖ := norm_tsum_le_tsum_norm hsum_shift
    _ ≤ ∑' k : ℕ, C ^ (M + 1 + k) / ((M + 1 + k).factorial : ℝ) :=
          hsum_shift.tsum_le_tsum (fun k ↦ by rw [add_comm (M + 1) k]; exact hnorm _) hsum_bound
    _ ≤ (C ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp C := real_exp_tail_le hC (M + 1)

/-- **Repaired single-step PRHS error bound (`main.tex:169-170`, `## Formalization Notes`)**:
For every `M ≥ 1`, nonnegative normalized weights `μ`, `Λ, t, K ≥ 0`, and generators with
`‖L γ‖ ≤ K`, the single-step error between `𝒞_M(t)` and `e^{t ℒ}` satisfies
`(1/2) ‖𝒞_M(t) - e^{t ℒ}‖ ≤ ((1 + ‖q_M‖₁)/2) · ((K Λ t)^{M+1} / (M+1)!) e^{K Λ t}`. -/
theorem prhsChannel_sub_exactChannel_norm_le [Fintype ι] [DecidableEq ι] (L : ι → B) {μ : ι → ℝ}
    (hμ_nonneg : ∀ γ, 0 ≤ μ γ) (hμ_sum : ∑ γ : ι, μ γ = 1) {Λ t K : ℝ}
    (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (hK : 0 ≤ K) (hL : ∀ γ, ‖L γ‖ ≤ K)
    {M : ℕ} (hM : 1 ≤ M) :
    (1 / 2) * ‖prhsChannel L μ Λ t M - exactChannel L μ Λ t‖ ≤
      ((1 + qL1Norm M μ) / 2) *
        ((K * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (K * Λ * t) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  set c : ℝ := Λ * t / (M : ℝ)
  have hc : 0 ≤ c := by positivity
  -- Split each `wordChannel L Λ t α` into degree `≤ M` plus tail `≥ M + 1`
  have hword_tail : ∀ α : Fin M → ι,
      ‖wordChannel L Λ t α - ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α)‖ ≤
        ((K * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (K * Λ * t) := by
    intro α
    obtain ⟨hnorm, htsum⟩ := list_exp_hasSum_evalFormalDeg L hc hK hL (wordOfFn α).reverse
    have hlen : ((wordOfFn α).reverse.length : ℝ) * c * K = K * Λ * t := by
      rw [List.length_reverse, length_wordOfFn]
      simp only [c]; field_simp
    have hnorm' : ∀ k, ‖evalFormalDeg L c k (wordExp α)‖ ≤
        (K * Λ * t) ^ k / (k.factorial : ℝ) := fun k ↦ by
      rw [wordExp_eq_map_prod, ← hlen]
      exact hnorm k
    have htsum' : (∑' k : ℕ, evalFormalDeg L c k (wordExp α)) = wordChannel L Λ t α := by
      simp_rw [wordExp_eq_map_prod]
      exact htsum
    rw [← htsum']
    exact norm_tsum_sub_range_le (by positivity) M hnorm'
  -- Split `exactChannel L μ Λ t` into degree `≤ M` plus tail `≥ M + 1`
  have hexact_tail :
      ‖exactChannel L μ Λ t -
        ∑ k ∈ range (M + 1), evalFormalDeg L c k (formalExp ((M : ℝ) • weightedGen μ))‖ ≤
        ((K * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (K * Λ * t) := by
    have hLavg : ‖∑ γ : ι, μ γ • L γ‖ ≤ K := by
      calc
        ‖∑ γ : ι, μ γ • L γ‖
          ≤ ∑ γ : ι, ‖μ γ • L γ‖ := norm_sum_le _ _
        _ = ∑ γ : ι, μ γ * ‖L γ‖ := sum_congr rfl fun γ _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hμ_nonneg γ)]
        _ ≤ ∑ γ : ι, μ γ * K := sum_le_sum fun γ _ ↦
              mul_le_mul_of_nonneg_left (hL γ) (hμ_nonneg γ)
        _ = (∑ γ : ι, μ γ) * K := (sum_mul _ _ _).symm
        _ = K := by rw [hμ_sum, one_mul]
    let eTerm : ℕ → B := fun k ↦ (((Λ * t) ^ k / (k.factorial : ℝ)) • (∑ γ : ι, μ γ • L γ) ^ k)
    have he_eq : ∀ k, evalFormalDeg L c k (formalExp ((M : ℝ) • weightedGen μ)) = eTerm k :=
      fun k ↦ evalFormalDeg_exact L μ hM Λ t k
    have he_norm : ∀ k, ‖eTerm k‖ ≤ (K * Λ * t) ^ k / (k.factorial : ℝ) := by
      intro k
      simp only [eTerm, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (Λ * t) ^ k / (k.factorial : ℝ))]
      calc
        (Λ * t) ^ k / (k.factorial : ℝ) * ‖(∑ γ : ι, μ γ • L γ) ^ k‖
          ≤ (Λ * t) ^ k / (k.factorial : ℝ) * K ^ k := by
              gcongr
              exact (norm_pow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) hLavg k)
        _ = (K * Λ * t) ^ k / (k.factorial : ℝ) := by rw [mul_assoc, mul_pow]; ring
    have he_tsum : ∑' k : ℕ, eTerm k = exactChannel L μ Λ t := by
      unfold exactChannel
      rw [NormedSpace.exp_eq_tsum ℝ]
      refine tsum_congr fun k ↦ ?_
      simp only [eTerm, smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
    simp_rw [he_eq]
    rw [← he_tsum]
    exact norm_tsum_sub_range_le (by positivity) M he_norm
  -- Order-`M` cancellation via Theorem 1 (`qDist_isOrderMScheme`)
  have hcancel :
      (∑ α : Fin M → ι, qDist M μ α • ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α)) =
      ∑ k ∈ range (M + 1), evalFormalDeg L c k (formalExp ((M : ℝ) • weightedGen μ)) := by
    simp_rw [smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
    unfold evalFormalDeg
    simp_rw [smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    have hord := modEqDeg_iff.mp (isOrderMScheme_iff.mp (qDist_isOrderMScheme M hμ_sum))
      (wordOfFn w) (by rw [length_wordOfFn]; exact hk_le)
    rw [coeff_sum] at hord
    simp_rw [smul_smul]
    rw [← sum_smul]
    congr 1
    calc
      ∑ α : Fin M → ι, qDist M μ α * ((wordExp α).coeff (wordOfFn w) * c ^ k)
        = (∑ α : Fin M → ι, (qDist M μ α • wordExp α).coeff (wordOfFn w)) * c ^ k := by
            rw [sum_mul]; refine sum_congr rfl fun α _ ↦ by rw [coeff_smul]; ring
      _ = (formalExp ((M : ℝ) • weightedGen μ)).coeff (wordOfFn w) * c ^ k := by rw [hord]
  -- Combine tails via the triangle inequality
  have hdiff_eq : prhsChannel L μ Λ t M - exactChannel L μ Λ t =
      (∑ α : Fin M → ι, qDist M μ α •
        (wordChannel L Λ t α - ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α))) -
      (exactChannel L μ Λ t -
        ∑ k ∈ range (M + 1), evalFormalDeg L c k (formalExp ((M : ℝ) • weightedGen μ))) := by
    unfold prhsChannel
    simp_rw [smul_sub, sum_sub_distrib, hcancel]
    abel
  set tailB : ℝ := ((K * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (K * Λ * t)
  have hnorm_sum : ‖prhsChannel L μ Λ t M - exactChannel L μ Λ t‖ ≤ (1 + qL1Norm M μ) * tailB := by
    rw [hdiff_eq]
    calc
      ‖(∑ α : Fin M → ι, qDist M μ α •
          (wordChannel L Λ t α - ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α))) -
        (exactChannel L μ Λ t -
          ∑ k ∈ range (M + 1), evalFormalDeg L c k (formalExp ((M : ℝ) • weightedGen μ)))‖
        ≤ ‖∑ α : Fin M → ι, qDist M μ α •
            (wordChannel L Λ t α - ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α))‖ +
          ‖exactChannel L μ Λ t -
            ∑ k ∈ range (M + 1), evalFormalDeg L c k (formalExp ((M : ℝ) • weightedGen μ))‖ :=
            norm_sub_le _ _
      _ ≤ (∑ α : Fin M → ι, |qDist M μ α| * tailB) + tailB := by
            gcongr
            · calc
                ‖∑ α : Fin M → ι, qDist M μ α •
                    (wordChannel L Λ t α - ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α))‖
                  ≤ ∑ α : Fin M → ι, ‖qDist M μ α •
                      (wordChannel L Λ t α -
                        ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α))‖ := norm_sum_le _ _
                _ = ∑ α : Fin M → ι, |qDist M μ α| *
                      ‖wordChannel L Λ t α -
                        ∑ k ∈ range (M + 1), evalFormalDeg L c k (wordExp α)‖ :=
                      sum_congr rfl fun α _ ↦ by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ∑ α : Fin M → ι, |qDist M μ α| * tailB :=
                      sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hword_tail α) (abs_nonneg _)
      _ = (1 + qL1Norm M μ) * tailB := by rw [← sum_mul, ← qL1Norm_eq_sum]; ring
  linarith

/-- Specialization of `prhsChannel_sub_exactChannel_norm_le` to Liouvillian normalization `K = 2`
(`‖ℒ_γ‖ ≤ 2 ‖H_γ‖ ≤ 2`, `main.tex:129-170`) combined with Theorem 3 (`qL1Norm_le_choose`). -/
theorem prhsChannel_sub_exactChannel_norm_le_choose [Fintype ι] [DecidableEq ι] (L : ι → B)
    {μ : ι → ℝ} (hμ_nonneg : ∀ γ, 0 ≤ μ γ) (hμ_sum : ∑ γ : ι, μ γ = 1) {Λ t : ℝ}
    (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (hL : ∀ γ, ‖L γ‖ ≤ 2) {M : ℕ} (hM : 1 ≤ M) :
    (1 / 2) * ‖prhsChannel L μ Λ t M - exactChannel L μ Λ t‖ ≤
      ((1 + (Nat.choose (2 * M - 1) M : ℝ)) / 2) *
        ((2 * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (2 * Λ * t) := by
  have h1 := prhsChannel_sub_exactChannel_norm_le L hμ_nonneg hμ_sum hΛ ht
    (by norm_num : (0 : ℝ) ≤ 2) hL hM
  have h2 := qL1Norm_le_choose M hM hμ_nonneg hμ_sum
  have htail_nn : 0 ≤ ((2 * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (2 * Λ * t) := by
    positivity
  calc
    (1 / 2) * ‖prhsChannel L μ Λ t M - exactChannel L μ Λ t‖
      ≤ ((1 + qL1Norm M μ) / 2) *
          (((2 * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (2 * Λ * t)) := by
            linarith
    _ ≤ ((1 + (Nat.choose (2 * M - 1) M : ℝ)) / 2) *
          (((2 * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (2 * Λ * t)) :=
          mul_le_mul_of_nonneg_right (by linarith) htail_nn
    _ = ((1 + (Nat.choose (2 * M - 1) M : ℝ)) / 2) *
          ((2 * Λ * t) ^ (M + 1) / ((M + 1).factorial : ℝ)) * Real.exp (2 * Λ * t) := by ring

/-- Exact `M = 1` (Campbell's qDrift) single-step error bound (`main.tex:167-170`): since
`‖q_1‖₁ = 1`, `(1/2) ‖𝒞_1(t) - e^{t ℒ}‖ ≤ 2 (Λ t)² e^{2 Λ t}`. -/
theorem prhsChannel_one_sub_exactChannel_norm_le [Fintype ι] [DecidableEq ι] (L : ι → B)
    {μ : ι → ℝ} (hμ_nonneg : ∀ γ, 0 ≤ μ γ) (hμ_sum : ∑ γ : ι, μ γ = 1) {Λ t : ℝ}
    (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (hL : ∀ γ, ‖L γ‖ ≤ 2) :
    (1 / 2) * ‖prhsChannel L μ Λ t 1 - exactChannel L μ Λ t‖ ≤
      2 * (Λ * t) ^ 2 * Real.exp (2 * Λ * t) := by
  have h1 := prhsChannel_sub_exactChannel_norm_le L hμ_nonneg hμ_sum hΛ ht
    (by norm_num : (0 : ℝ) ≤ 2) hL le_rfl
  have hq1 : qL1Norm 1 μ = 1 :=
    (qL1Norm_eq_one_iff 1 hμ_sum).mpr fun α ↦ by rw [qDist_one]; exact hμ_nonneg (α 0)
  rw [hq1] at h1
  norm_num [Nat.factorial] at h1 ⊢
  linarith

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
/-- Contractive `N`-step subadditivity (`main.tex:169`): if `‖E‖ ≤ 1` and `‖U‖ ≤ 1`, then
`‖E ^ N - U ^ N‖ ≤ N * ‖E - U‖`. -/
theorem pow_sub_pow_norm_le_of_contraction {E U : B} (hE : ‖E‖ ≤ 1) (hU : ‖U‖ ≤ 1) (N : ℕ) :
    ‖E ^ N - U ^ N‖ ≤ (N : ℝ) * ‖E - U‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : E ^ (N + 1) - U ^ (N + 1) = E * (E ^ N - U ^ N) + (E - U) * U ^ N := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hUn : ‖U ^ N‖ ≤ 1 := (norm_pow_le U N).trans (pow_le_one₀ (norm_nonneg _) hU)
    calc
      ‖E ^ (N + 1) - U ^ (N + 1)‖
        = ‖E * (E ^ N - U ^ N) + (E - U) * U ^ N‖ := by rw [hsplit]
      _ ≤ ‖E * (E ^ N - U ^ N)‖ + ‖(E - U) * U ^ N‖ := norm_add_le _ _
      _ ≤ ‖E‖ * ‖E ^ N - U ^ N‖ + ‖E - U‖ * ‖U ^ N‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ((N : ℝ) * ‖E - U‖) + ‖E - U‖ * 1 :=
            add_le_add (mul_le_mul hE ih (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left hUn (norm_nonneg _))
      _ = ((N + 1 : ℕ) : ℝ) * ‖E - U‖ := by push_cast; ring

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
/-- General (non-contractive) `N`-step error bound: if `‖U‖ ≤ 1` and `‖E - U‖ ≤ δ`, then
`‖E ^ N - U ^ N‖ ≤ (1 + δ) ^ N - 1`. -/
theorem pow_sub_pow_norm_le {E U : B} (hU : ‖U‖ ≤ 1) {δ : ℝ} (hδ : ‖E - U‖ ≤ δ) (N : ℕ) :
    ‖E ^ N - U ^ N‖ ≤ (1 + δ) ^ N - 1 := by
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) hδ
  have hE : ‖E‖ ≤ 1 + δ := by
    calc
      ‖E‖ = ‖U + (E - U)‖ := by rw [add_sub_cancel]
      _ ≤ ‖U‖ + ‖E - U‖ := norm_add_le _ _
      _ ≤ 1 + δ := add_le_add hU hδ
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : E ^ (N + 1) - U ^ (N + 1) = E * (E ^ N - U ^ N) + (E - U) * U ^ N := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hUn : ‖U ^ N‖ ≤ 1 := (norm_pow_le U N).trans (pow_le_one₀ (norm_nonneg _) hU)
    calc
      ‖E ^ (N + 1) - U ^ (N + 1)‖
        = ‖E * (E ^ N - U ^ N) + (E - U) * U ^ N‖ := by rw [hsplit]
      _ ≤ ‖E * (E ^ N - U ^ N)‖ + ‖(E - U) * U ^ N‖ := norm_add_le _ _
      _ ≤ ‖E‖ * ‖E ^ N - U ^ N‖ + ‖E - U‖ * ‖U ^ N‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (1 + δ) * ((1 + δ) ^ N - 1) + δ * 1 :=
            add_le_add (mul_le_mul hE ih (norm_nonneg _) (by linarith))
              (mul_le_mul hδ hUn (norm_nonneg _) hδ0)
      _ = (1 + δ) ^ (N + 1) - 1 := by rw [pow_succ']; ring

end BanachChannel

/-! ### Quantum Matrix Channels and 1-Qubit Counterexample to Literal `eq:accuracy` -/

section MatrixCounterexample

/-- Unitary evolution superoperator `e^{t ℒ_H}(ρ) = e^{-i t H} ρ e^{i t H}` (`main.tex:135`). -/
noncomputable def unitaryChannel {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (t : ℝ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * ρ * NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- Single-word unitary composition `𝒰_α(t)(ρ) = e^{(Λ t / M) ℒ_{α_M}} ⋯ e^{(Λ t / M) ℒ_{α_1}}(ρ)`
(`main.tex:137-149`). -/
noncomputable def wordUnitaryChannel {d ι : Type*} [Fintype d] [DecidableEq d]
    (H : ι → Matrix d d ℂ) (Λ t : ℝ) {M : ℕ} (α : Fin M → ι) (ρ : Matrix d d ℂ) :
    Matrix d d ℂ :=
  (wordOfFn α).reverse.foldr (fun γ σ ↦ unitaryChannel (H γ) (Λ * t / (M : ℝ)) σ) ρ

/-- Order-`M` PRHS matrix channel `𝒞_M(t)(ρ) = ∑_{α ∈ Ω^M} q_M(α) 𝒰_α(t)(ρ)` (`main.tex:149`). -/
noncomputable def prhsMatrixChannel {d ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι] (H : ι → Matrix d d ℂ) (μ : ι → ℝ) (Λ t : ℝ) (M : ℕ)
    (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ α : Fin M → ι, (qDist M μ α : ℂ) • wordUnitaryChannel H Λ t α ρ

/-- Exact matrix evolution `e^{t ℒ}(ρ)` for `H = Λ ∑_γ μ_γ H_γ` (`main.tex:134`). -/
noncomputable def exactMatrixChannel {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (H : ι → Matrix d d ℂ) (μ : ι → ℝ) (Λ t : ℝ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  unitaryChannel (∑ γ : ι, (μ γ : ℂ) • H γ) (Λ * t) ρ

/-- Pauli `Z` matrix `diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Pauli `X` matrix `!![0, 1; 1, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pure density matrix `|+⟩⟨+| = !![1/2, 1/2; 1/2, 1/2]`. -/
noncomputable def plusState : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]

/-- Two-term counterexample Hamiltonian `H₀ = Z`, `H₁ = -Z` (both Hermitian and unitary). -/
def counterexampleH : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliZ, -pauliZ]

/-- Two-term counterexample weights `μ = (1/4, 3/4)` (`Λ = 1`). -/
noncomputable def counterexampleMu : Fin 2 → ℝ := ![(1 / 4 : ℝ), 3 / 4]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem pauliZ_unitary : pauliZ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]

theorem pauliX_unitary : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]

theorem counterexampleH_isHermitian (γ : Fin 2) : (counterexampleH γ).IsHermitian := by
  fin_cases γ
  · exact pauliZ_isHermitian
  · simpa [counterexampleH] using pauliZ_isHermitian.neg

theorem counterexampleH_unitary (γ : Fin 2) : counterexampleH γ ∈ unitaryGroup (Fin 2) ℂ := by
  fin_cases γ
  · exact pauliZ_unitary
  · rw [Matrix.mem_unitaryGroup_iff]
    simpa [counterexampleH] using Matrix.mem_unitaryGroup_iff.mp pauliZ_unitary

theorem counterexampleMu_nonneg (γ : Fin 2) : 0 ≤ counterexampleMu γ := by
  fin_cases γ <;> norm_num [counterexampleMu]

theorem counterexampleMu_sum : ∑ γ : Fin 2, counterexampleMu γ = 1 := by
  rw [Fin.sum_univ_two]; norm_num [counterexampleMu]

/-- `|+⟩⟨+|` is a genuine 1-qubit density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_plusState : Cslib.Quantum.IsDensityMatrix plusState := by
  let ψ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]
  have hnorm : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ψ,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpure : Cslib.Quantum.pureState ψ = plusState := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cslib.Quantum.pureState_apply, plusState, ψ, hsq]
  rw [← hpure]
  exact Cslib.Quantum.isDensityMatrix_pureState hnorm

private lemma unitaryChannel_pauliZ_apply (s : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryChannel pauliZ s ρ =
      !![ρ 0 0, Complex.exp (-2 * Complex.I * (s : ℂ)) * ρ 0 1;
         Complex.exp (2 * Complex.I * (s : ℂ)) * ρ 1 0, ρ 1 1] := by
  unfold unitaryChannel
  have hL : (-Complex.I * (s : ℂ)) • pauliZ =
      Matrix.diagonal ![-Complex.I * (s : ℂ), Complex.I * (s : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hR : (Complex.I * (s : ℂ)) • pauliZ =
      Matrix.diagonal ![Complex.I * (s : ℂ), -Complex.I * (s : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  rw [hL, hR, Matrix.exp_diagonal, Matrix.exp_diagonal]
  have hexp_eq : ∀ z : ℂ, NormedSpace.exp z = Complex.exp z := fun z ↦
    (congrFun Complex.exp_eq_exp_ℂ z).symm
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.zero_eta, Fin.isValue,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.coe_exp, Matrix.cons_val_zero,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, hexp_eq]
    rw [mul_right_comm, ← Complex.exp_add]
    simp
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.coe_exp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, Matrix.cons_val', hexp_eq]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.mk_one, Fin.isValue,
      Fin.zero_eta, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.coe_exp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.of_apply, Matrix.cons_val', hexp_eq]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.mk_one, Fin.isValue,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.coe_exp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, Matrix.cons_val', hexp_eq]
    rw [mul_right_comm, ← Complex.exp_add]
    simp

private lemma unitaryChannel_neg_pauliZ_apply (s : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryChannel (-pauliZ) s ρ =
      !![ρ 0 0, Complex.exp (2 * Complex.I * (s : ℂ)) * ρ 0 1;
         Complex.exp (-2 * Complex.I * (s : ℂ)) * ρ 1 0, ρ 1 1] := by
  have h : unitaryChannel (-pauliZ) s ρ = unitaryChannel pauliZ (-s) ρ := by
    unfold unitaryChannel
    simp [smul_neg, neg_smul]
  rw [h, unitaryChannel_pauliZ_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma qWeightOfRuns_one_run (g : Fin 2) :
    qWeightOfRuns 3 counterexampleMu [(g, 3)] =
      (3 : ℝ) * counterexampleMu g * (1 / 3) +
      (9 / 2 : ℝ) * counterexampleMu g ^ 2 * (-1) +
      (9 / 2 : ℝ) * counterexampleMu g ^ 3 * 1 := by
  rw [qWeightOfRuns_eq_sum]
  have hpi : Fintype.piFinset (fun l : Fin ([(g, 3)] : List (Fin 2 × ℕ)).length ↦
      Icc 1 (([(g, 3)] : List (Fin 2 × ℕ)).get l).2) =
      {fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} := by
    ext b
    simp only [Fintype.mem_piFinset, mem_Icc, mem_insert, mem_singleton]
    constructor
    · intro h
      have h0 := h 0
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero] at h0
      have hcases : b 0 = 1 ∨ b 0 = 2 ∨ b 0 = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · left; ext i; fin_cases i; exact h1
      · right; left; ext i; fin_cases i; exact h2
      · right; right; ext i; fin_cases i; exact h3
    · rintro (rfl | rfl | rfl) i <;>
        (fin_cases i; simp only [List.get_eq_getElem, List.getElem_cons_zero]; omega)
  have hst31 : signedStirlingFirst 3 1 = 2 := by
    rw [signedStirlingFirst_one_right]; norm_num [Nat.factorial]
  have hst32 : signedStirlingFirst 3 2 = -3 := by
    rw [signedStirlingFirst_succ_succ, signedStirlingFirst_one_right, signedStirlingFirst_self]
    norm_num [Nat.factorial]
  have hst33 : signedStirlingFirst 3 3 = 1 := signedStirlingFirst_self 3
  have hnd12 : (fun _ : Fin 1 ↦ (1 : ℕ)) ≠ (fun _ ↦ 2) := fun h ↦ by
    have := congrFun h 0; omega
  have hnd13 : (fun _ : Fin 1 ↦ (1 : ℕ)) ≠ (fun _ ↦ 3) := fun h ↦ by
    have := congrFun h 0; omega
  have hnd23 : (fun _ : Fin 1 ↦ (2 : ℕ)) ≠ (fun _ ↦ 3) := fun h ↦ by
    have := congrFun h 0; omega
  have huniv : (univ : Finset (Fin ([(g, 3)] : List (Fin 2 × ℕ)).length)) = {0} := by
    ext x; fin_cases x; simp
  rw [hpi, sum_insert (by simp [hnd12, hnd13]), sum_insert (by simp [hnd23]), sum_singleton]
  simp only [huniv, sum_singleton, prod_singleton, List.get_eq_getElem, Fin.val_zero,
    List.getElem_cons_zero]
  rw [hst31, hst32, hst33]
  norm_num [Nat.factorial]
  ring

private lemma qWeightOfRuns_two_runs (g₁ g₂ : Fin 2) :
    qWeightOfRuns 3 counterexampleMu [(g₁, 2), (g₂, 1)] =
      (9 / 2 : ℝ) * (counterexampleMu g₁ * (-1 / 2) * counterexampleMu g₂) +
      (9 / 2 : ℝ) * (counterexampleMu g₁ ^ 2 * counterexampleMu g₂) := by
  rw [qWeightOfRuns_eq_sum]
  have hpi : Fintype.piFinset (fun l : Fin ([(g₁, 2), (g₂, 1)] : List (Fin 2 × ℕ)).length ↦
      Icc 1 (([(g₁, 2), (g₂, 1)] : List (Fin 2 × ℕ)).get l).2) =
      {![1, 1], ![2, 1]} := by
    ext b
    simp only [Fintype.mem_piFinset, mem_Icc, mem_insert, mem_singleton]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ] at h0 h1
      have hc0 : b 0 = 1 ∨ b 0 = 2 := by omega
      have hc1 : b 1 = 1 := by omega
      rcases hc0 with h0' | h0'
      · left; ext i; fin_cases i <;> simp [h0', hc1]
      · right; ext i; fin_cases i <;> simp [h0', hc1]
    · rintro (rfl | rfl) i <;>
        (fin_cases i <;> simp [List.get_eq_getElem])
  have hst21 : signedStirlingFirst 2 1 = -1 := by
    rw [signedStirlingFirst_one_right]; norm_num [Nat.factorial]
  have hst22 : signedStirlingFirst 2 2 = 1 := signedStirlingFirst_self 2
  have hst11 : signedStirlingFirst 1 1 = 1 := signedStirlingFirst_self 1
  have hnd : (![1, 1] : Fin 2 → ℕ) ≠ ![2, 1] := fun h ↦ by
    have := congrFun h 0; simp at this
  have huniv : (univ : Finset (Fin ([(g₁, 2), (g₂, 1)] : List (Fin 2 × ℕ)).length)) = {0, 1} := by
    ext x; fin_cases x <;> simp
  have hne01 : (0 : Fin ([(g₁, 2), (g₂, 1)] : List (Fin 2 × ℕ)).length) ≠ 1 := by simp
  rw [hpi, sum_insert (by simp [hnd]), sum_singleton]
  simp only [huniv, sum_pair hne01, prod_pair hne01, List.get_eq_getElem, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hst21, hst22, hst11]
  norm_num [Nat.factorial]

private lemma qWeightOfRuns_two_runs' (g₁ g₂ : Fin 2) :
    qWeightOfRuns 3 counterexampleMu [(g₁, 1), (g₂, 2)] =
      (9 / 2 : ℝ) * (counterexampleMu g₁ * (counterexampleMu g₂ * (-1 / 2))) +
      (9 / 2 : ℝ) * (counterexampleMu g₁ * counterexampleMu g₂ ^ 2) := by
  rw [qWeightOfRuns_eq_sum]
  have hpi : Fintype.piFinset (fun l : Fin ([(g₁, 1), (g₂, 2)] : List (Fin 2 × ℕ)).length ↦
      Icc 1 (([(g₁, 1), (g₂, 2)] : List (Fin 2 × ℕ)).get l).2) =
      {![1, 1], ![1, 2]} := by
    ext b
    simp only [Fintype.mem_piFinset, mem_Icc, mem_insert, mem_singleton]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ] at h0 h1
      have hc0 : b 0 = 1 := by omega
      have hc1 : b 1 = 1 ∨ b 1 = 2 := by omega
      rcases hc1 with h1' | h1'
      · left; ext i; fin_cases i <;> simp [hc0, h1']
      · right; ext i; fin_cases i <;> simp [hc0, h1']
    · rintro (rfl | rfl) i <;>
        (fin_cases i <;> simp [List.get_eq_getElem])
  have hst21 : signedStirlingFirst 2 1 = -1 := by
    rw [signedStirlingFirst_one_right]; norm_num [Nat.factorial]
  have hst22 : signedStirlingFirst 2 2 = 1 := signedStirlingFirst_self 2
  have hst11 : signedStirlingFirst 1 1 = 1 := signedStirlingFirst_self 1
  have hnd : (![1, 1] : Fin 2 → ℕ) ≠ ![1, 2] := fun h ↦ by
    have := congrFun h 1; simp at this
  have huniv : (univ : Finset (Fin ([(g₁, 1), (g₂, 2)] : List (Fin 2 × ℕ)).length)) = {0, 1} := by
    ext x; fin_cases x <;> simp
  have hne01 : (0 : Fin ([(g₁, 1), (g₂, 2)] : List (Fin 2 × ℕ)).length) ≠ 1 := by simp
  rw [hpi, sum_insert (by simp [hnd]), sum_singleton]
  simp only [huniv, sum_pair hne01, prod_pair hne01, List.get_eq_getElem, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hst21, hst22, hst11]
  norm_num [Nat.factorial]

private lemma qWeightOfRuns_three_runs (g₁ g₂ g₃ : Fin 2) :
    qWeightOfRuns 3 counterexampleMu [(g₁, 1), (g₂, 1), (g₃, 1)] =
      (9 / 2 : ℝ) * (counterexampleMu g₁ * counterexampleMu g₂ * counterexampleMu g₃) := by
  rw [qWeightOfRuns_eq_sum]
  let L : List (Fin 2 × ℕ) := [(g₁, 1), (g₂, 1), (g₃, 1)]
  have hpi : Fintype.piFinset (fun l : Fin L.length ↦ Icc 1 (L.get l).2) = {fun _ ↦ 1} := by
    ext b
    simp only [Fintype.mem_piFinset, mem_Icc, mem_singleton]
    constructor
    · intro h; ext i; have hi := h i
      fin_cases i <;>
        (simp only [L, List.get_eq_getElem, List.getElem_cons_zero] at hi;
         exact le_antisymm hi.2 hi.1)
    · rintro rfl i; fin_cases i <;> simp [L, List.get_eq_getElem]
  have huniv : (univ : Finset (Fin L.length)) = {0, 1, 2} := by
    ext x; fin_cases x <;> simp [L, Fin.ext_iff]
  have h0_nm : (0 : Fin L.length) ∉ ({1, 2} : Finset (Fin L.length)) := by
    simp [L, Fin.ext_iff]
  have h12 : (1 : Fin L.length) ≠ 2 := by
    simp [L, Fin.ext_iff]
  rw [hpi, sum_singleton]
  simp only [huniv, sum_insert h0_nm, sum_pair h12, prod_insert h0_nm, prod_pair h12,
    L, List.get_eq_getElem, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getElem_cons_zero, List.getElem_cons_succ, signedStirlingFirst_self]
  norm_num [Nat.factorial]
  ring

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma qDist_counterexample_three (α : Fin 3 → Fin 2) :
    qDist 3 counterexampleMu α =
      if α 0 = 0 then
        if α 1 = 0 then (if α 2 = 0 then 5 / 128 else -27 / 128)
        else (if α 2 = 0 then 27 / 128 else 27 / 128)
      else
        if α 1 = 0 then (if α 2 = 0 then -27 / 128 else 81 / 128)
        else (if α 2 = 0 then 27 / 128 else 15 / 128) := by
  have ha0 := fin2_cases (α 0)
  have ha1 := fin2_cases (α 1)
  have ha2 := fin2_cases (α 2)
  have hword : wordOfFn α = [α 0, α 1, α 2] := by
    apply List.ext_getElem (by simp [length_wordOfFn])
    intro i h1 h2
    rw [length_wordOfFn] at h1
    rw [getElem_wordOfFn]
    interval_cases i <;> rfl
  have hexp3 : ∀ g : Fin 2, expandRuns [(g, 3)] = [g, g, g] := fun g ↦ by
    rw [expandRuns_cons, expandRuns_nil]; rfl
  have hexp21 : ∀ g₁ g₂ : Fin 2, expandRuns [(g₁, 2), (g₂, 1)] = [g₁, g₁, g₂] := fun g₁ g₂ ↦ by
    rw [expandRuns_cons, expandRuns_cons, expandRuns_nil]; rfl
  have hexp12 : ∀ g₁ g₂ : Fin 2, expandRuns [(g₁, 1), (g₂, 2)] = [g₁, g₂, g₂] := fun g₁ g₂ ↦ by
    rw [expandRuns_cons, expandRuns_cons, expandRuns_nil]; rfl
  have hexp111 : ∀ g₁ g₂ g₃ : Fin 2,
      expandRuns [(g₁, 1), (g₂, 1), (g₃, 1)] = [g₁, g₂, g₃] := fun g₁ g₂ g₃ ↦ by
    rw [expandRuns_cons, expandRuns_cons, expandRuns_cons, expandRuns_nil]; rfl
  rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
  · have hr : runDecompFn α = [(0, 3)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp3]
      exact runDecomp_expandRuns (isValidRunDecomp_singleton (by omega))
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_one_run, h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(0, 2), (1, 1)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp21]
      exact runDecomp_expandRuns (isValidRunDecomp_cons_iff.mpr
        ⟨by omega, isValidRunDecomp_singleton (by omega), by simp⟩)
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_two_runs, h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(0, 1), (1, 1), (0, 1)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp111]
      exact runDecomp_expandRuns (isValidRunDecomp_cons_iff.mpr
        ⟨by omega, isValidRunDecomp_cons_iff.mpr
          ⟨by omega, isValidRunDecomp_singleton (by omega), by simp⟩, by simp⟩)
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_three_runs, h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(0, 1), (1, 2)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp12]
      exact runDecomp_expandRuns (isValidRunDecomp_cons_iff.mpr
        ⟨by omega, isValidRunDecomp_singleton (by omega), by simp⟩)
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_two_runs', h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(1, 1), (0, 2)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp12]
      exact runDecomp_expandRuns (isValidRunDecomp_cons_iff.mpr
        ⟨by omega, isValidRunDecomp_singleton (by omega), by simp⟩)
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_two_runs', h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(1, 1), (0, 1), (1, 1)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp111]
      exact runDecomp_expandRuns (isValidRunDecomp_cons_iff.mpr
        ⟨by omega, isValidRunDecomp_cons_iff.mpr
          ⟨by omega, isValidRunDecomp_singleton (by omega), by simp⟩, by simp⟩)
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_three_runs, h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(1, 2), (0, 1)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp21]
      exact runDecomp_expandRuns (isValidRunDecomp_cons_iff.mpr
        ⟨by omega, isValidRunDecomp_singleton (by omega), by simp⟩)
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_two_runs, h0, h1, h2]
    norm_num [counterexampleMu]
  · have hr : runDecompFn α = [(1, 3)] := by
      rw [runDecompFn_eq_runDecomp, hword, h0, h1, h2, ← hexp3]
      exact runDecomp_expandRuns (isValidRunDecomp_singleton (by omega))
    rw [qDist_eq_qWeightOfRuns, hr, qWeightOfRuns_one_run, h0, h1, h2]
    norm_num [counterexampleMu]

private lemma prhsMatrixChannel_counterexample_step (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    prhsMatrixChannel counterexampleH counterexampleMu 1 (3 * Real.pi / 4) 3 ρ =
      !![ρ 0 0, ((19 / 16 : ℂ) * Complex.I) * ρ 0 1;
         (-(19 / 16 : ℂ) * Complex.I) * ρ 1 0, ρ 1 1] := by
  have hs : (1 : ℝ) * (3 * Real.pi / 4) / (3 : ℕ) = Real.pi / 4 := by push_cast; ring
  have hexp_pos : Complex.exp (2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [show 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
      -(2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) by ring,
      Complex.exp_neg, hexp_pos, Complex.inv_I]
  let c : Fin 2 → ℂ := fun γ ↦ if γ = 0 then -Complex.I else Complex.I
  have hcomp : ∀ (γ : Fin 2) (a b : ℂ),
      unitaryChannel (counterexampleH γ) (Real.pi / 4) !![ρ 0 0, a; b, ρ 1 1] =
        !![ρ 0 0, (c γ * a); ((-c γ) * b), ρ 1 1] := by
    intro γ a b
    rcases fin2_cases γ with rfl | rfl
    · rw [show counterexampleH 0 = pauliZ from rfl, unitaryChannel_pauliZ_apply,
        hexp_pos, hexp_neg]
      ext i j; fin_cases i <;> fin_cases j <;> simp [c]
    · rw [show counterexampleH 1 = -pauliZ from rfl, unitaryChannel_neg_pauliZ_apply,
        hexp_pos, hexp_neg]
      ext i j; fin_cases i <;> fin_cases j <;> simp [c]
  have hword_eval : ∀ α : Fin 3 → Fin 2,
      wordUnitaryChannel counterexampleH 1 (3 * Real.pi / 4) α ρ =
        !![ρ 0 0, (c (α 2) * c (α 1) * c (α 0)) * ρ 0 1;
           ((-c (α 2)) * (-c (α 1)) * (-c (α 0))) * ρ 1 0, ρ 1 1] := by
    intro α
    unfold wordUnitaryChannel
    have hword : (wordOfFn α).reverse = [α 2, α 1, α 0] := by
      have hw : wordOfFn α = [α 0, α 1, α 2] := by
        apply List.ext_getElem (by simp [length_wordOfFn])
        intro i h1 h2
        rw [length_wordOfFn] at h1; rw [getElem_wordOfFn]; interval_cases i <;> rfl
      rw [hw]; rfl
    have hρ_eq : ρ = !![ρ 0 0, ρ 0 1; ρ 1 0, ρ 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hword, hs]
    simp only [List.foldr_cons, List.foldr_nil]
    conv_lhs => arg 3; arg 3; arg 3; rw [hρ_eq]
    rw [hcomp, hcomp, hcomp]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  unfold prhsMatrixChannel
  -- Sum over all 8 words in `Fin 3 → Fin 2`
  have hsum8 : ∀ f : (Fin 3 → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
      (∑ α : Fin 3 → Fin 2, f α) =
        f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
        f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
    intro f
    have hfin : (univ : Finset (Fin 3 → Fin 2)) =
        {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
         ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} := by
      ext α
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      have h0 := fin2_cases (α 0)
      have h1 := fin2_cases (α 1)
      have h2 := fin2_cases (α 2)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; right; right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; right; right; right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; right; right; right; right; funext i; fin_cases i <;> simp [h0, h1, h2]
    rw [hfin]
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_insert (by simp), sum_singleton]
    abel
  rw [hsum8]
  simp_rw [qDist_counterexample_three, hword_eval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c, Matrix.add_apply] <;> ring_nf

private lemma prhsMatrixChannel_counterexample_iter (N : ℕ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (prhsMatrixChannel counterexampleH counterexampleMu 1 (3 * Real.pi / 4) 3)^[N] ρ =
      !![ρ 0 0, (((19 / 16 : ℂ) * Complex.I) ^ N) * ρ 0 1;
         ((-(19 / 16 : ℂ) * Complex.I) ^ N) * ρ 1 0, ρ 1 1] := by
  induction N with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, prhsMatrixChannel_counterexample_step]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ'] <;> ring

/-- **Non-contractivity of `𝒞_3`**: on the 1-qubit pure state `|+⟩⟨+|`, the single-step order-3
PRHS channel strictly increases trace norm from `1` to `≥ 19/16`. -/
theorem counterexample_not_traceNorm_contractive :
    plusState.traceNorm <
      (prhsMatrixChannel counterexampleH counterexampleMu 1 (3 * Real.pi / 4) 3
        plusState).traceNorm := by
  have hplus_norm : plusState.traceNorm = 1 := by
    have htr := isDensityMatrix_plusState.trace_eq_one
    have hle : plusState.traceNorm ≤ 1 := by
      -- Conjugate `plusState = H * E₀₀ * Hᴴ` by Hadamard unitary `H`
      let H : Matrix (Fin 2) (Fin 2) ℂ :=
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), 1; 1, -1]
      have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hH : Hᴴ * H = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [H, Matrix.mul_apply, Fin.sum_univ_two, hsq] <;>
          ring_nf
      have hconj : H * !![(1 : ℂ), 0; 0, 0] * Hᴴ = plusState := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [H, plusState, Matrix.mul_apply, Fin.sum_univ_two, hsq]
      rw [← hconj, Matrix.traceNorm_isometry_conj hH]
      obtain ⟨V, hV, hV_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace !![(1 : ℂ), 0; 0, 0]
      rw [← hV_eq]
      have hre_eq : (Vᴴ * !![(1 : ℂ), 0; 0, 0]).trace.re = (V 0 0).re := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hre_eq]
      have hV00 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hV) 0) 0
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two] at hV00
      have hre1 := congrArg Complex.re hV00
      simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.one_re, neg_mul, sub_neg_eq_add] at hre1
      nlinarith [sq_nonneg ((V 0 0).re - 1), sq_nonneg (V 0 0).im,
        sq_nonneg (V 1 0).re, sq_nonneg (V 1 0).im]
    have hge : 1 ≤ plusState.traceNorm := by
      have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm plusState 1
        (OneMemClass.one_mem (unitaryGroup (Fin 2) ℂ))
      simpa [htr] using h
    linarith
  rw [hplus_norm, prhsMatrixChannel_counterexample_step]
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]
  have hge := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    !![plusState 0 0, ((19 / 16 : ℂ) * Complex.I) * plusState 0 1;
       (-(19 / 16 : ℂ) * Complex.I) * plusState 1 0, plusState 1 1] U hU
  have htr : (Uᴴ * !![plusState 0 0, ((19 / 16 : ℂ) * Complex.I) * plusState 0 1;
      (-(19 / 16 : ℂ) * Complex.I) * plusState 1 0, plusState 1 1]).trace.re = 19 / 16 := by
    simp [U, plusState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  rw [htr] at hge
  linarith

/-- **Counterexample to literal `eq:accuracy` (`main.tex:170`)**: on the 1-qubit Pauli system
`H₀ = Z`, `H₁ = -Z` (`‖H_γ‖ = 1`), `μ = (1/4, 3/4)` (`Λ = 1`), `M = 3`, `N = 100`, `T = 75π`,
and initial density matrix `ρ = |+⟩⟨+|`, the `N`-step trace distance strictly exceeds the literal
right-hand side `N · ((2 Λ T / N)^{M+1} / (M+1)!) e^{2 Λ T / N}`. -/
theorem counterexample_eq_accuracy :
    let T : ℝ := 75 * Real.pi
    let N : ℕ := 100
    let M : ℕ := 3
    (N : ℝ) * ((2 * 1 * T / (N : ℝ)) ^ (M + 1) / ((M + 1).factorial : ℝ)) *
        Real.exp (2 * 1 * T / (N : ℝ)) <
      (1 / 2) * ((prhsMatrixChannel counterexampleH counterexampleMu 1 (T / (N : ℝ)) M)^[N]
        plusState -
          exactMatrixChannel counterexampleH counterexampleMu 1 T plusState).traceNorm := by
  intro T N M
  have ht : T / (N : ℝ) = 3 * Real.pi / 4 := by
    simp only [T, N]; push_cast; ring
  rw [ht, prhsMatrixChannel_counterexample_iter]
  have hI_pow : Complex.I ^ 100 = 1 := by
    rw [show (100 : ℕ) = 4 * 25 by rfl, pow_mul, Complex.I_pow_four, one_pow]
  have hI100 : (((19 / 16 : ℂ) * Complex.I) ^ 100) = (((19 / 16 : ℝ) ^ 100 : ℝ) : ℂ) := by
    rw [mul_pow, hI_pow, mul_one]; push_cast; rfl
  have hnegI100 : ((-(19 / 16 : ℂ) * Complex.I) ^ 100) = (((19 / 16 : ℝ) ^ 100 : ℝ) : ℂ) := by
    rw [mul_pow, neg_pow, hI_pow, mul_one, show (-1 : ℂ) ^ (100 : ℕ) = 1 by norm_num, one_mul]
    push_cast; rfl
  -- Exact evolution at `T = 75π`: `∑ μ_γ H_γ = (-1/2) Z`, so `e^{75π ℒ}(|+⟩⟨+|) = |-⟩⟨-|`
  have hexact : exactMatrixChannel counterexampleH counterexampleMu 1 T plusState =
      !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), 1 / 2] := by
    unfold exactMatrixChannel
    have hHsum : (∑ γ : Fin 2, (counterexampleMu γ : ℂ) • counterexampleH γ) =
        (-(1 / 2 : ℂ)) • pauliZ := by
      rw [Fin.sum_univ_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [counterexampleMu, counterexampleH, pauliZ] <;> norm_num
    rw [hHsum, one_mul]
    have hch : unitaryChannel ((-(1 / 2 : ℂ)) • pauliZ) T plusState =
        unitaryChannel pauliZ (-(T / 2)) plusState := by
      unfold unitaryChannel
      have h1 : (-Complex.I * (T : ℂ)) • (-(1 / 2 : ℂ)) • pauliZ =
          (-Complex.I * ((-(T / 2) : ℝ) : ℂ)) • pauliZ := by
        rw [smul_smul]; congr 1; push_cast; ring
      have h2 : (Complex.I * (T : ℂ)) • (-(1 / 2 : ℂ)) • pauliZ =
          (Complex.I * ((-(T / 2) : ℝ) : ℂ)) • pauliZ := by
        rw [smul_smul]; congr 1; push_cast; ring
      rw [h1, h2]
    rw [hch, unitaryChannel_pauliZ_apply]
    have hexp_pi : Complex.exp (2 * Complex.I * ((-(T / 2) : ℝ) : ℂ)) = -1 := by
      have harg : 2 * Complex.I * ((-(T / 2) : ℝ) : ℂ) =
          ((-(75 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simp only [T]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos : Real.cos (-(75 * Real.pi)) = -1 := by
        rw [Real.cos_neg, show (75 : ℝ) * Real.pi = ((75 : ℕ) : ℝ) * Real.pi by norm_num,
          Real.cos_nat_mul_pi]
        norm_num
      have hsin : Real.sin (-(75 * Real.pi)) = 0 := by
        rw [Real.sin_neg, show (75 : ℝ) * Real.pi = ((75 : ℕ) : ℝ) * Real.pi by norm_num,
          Real.sin_nat_mul_pi, neg_zero]
      rw [hcos, hsin]; simp
    have hexp_neg_pi : Complex.exp (-2 * Complex.I * ((-(T / 2) : ℝ) : ℂ)) = -1 := by
      rw [show -2 * Complex.I * ((-(T / 2) : ℝ) : ℂ) =
        -(2 * Complex.I * ((-(T / 2) : ℝ) : ℂ)) by ring,
        Complex.exp_neg, hexp_pi, inv_neg, inv_one]
    rw [hexp_pi, hexp_neg_pi]
    ext i j; fin_cases i <;> fin_cases j <;> simp [plusState]
  -- Lower bound trace norm via `pauliX ∈ unitaryGroup (Fin 2) ℂ`
  set r : ℝ := (19 / 16 : ℝ) ^ 100
  have hge := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    (!![plusState 0 0, (((19 / 16 : ℂ) * Complex.I) ^ N) * plusState 0 1;
        ((-(19 / 16 : ℂ) * Complex.I) ^ N) * plusState 1 0, plusState 1 1] -
      exactMatrixChannel counterexampleH counterexampleMu 1 T plusState)
    pauliX pauliX_unitary
  rw [hexact, show N = 100 from rfl, hI100, hnegI100] at hge
  have htr : (pauliXᴴ * (!![plusState 0 0, (r : ℂ) * plusState 0 1;
      (r : ℂ) * plusState 1 0, plusState 1 1] -
      !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), 1 / 2])).trace.re = r + 1 := by
    simp [pauliX, plusState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [htr] at hge
  -- Compare numerical upper bound on literal RHS with `(1 / 2) * (r + 1)`
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have harg_lt : 2 * 1 * T / (N : ℝ) < 5 := by
    simp only [T, N]; push_cast; linarith
  have harg_nn : 0 ≤ 2 * 1 * T / (N : ℝ) := by
    simp only [T, N]; positivity
  have hexp_lt : Real.exp (2 * 1 * T / (N : ℝ)) < (3 : ℝ) ^ 5 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc
      Real.exp (2 * 1 * T / (N : ℝ)) < Real.exp 5 := Real.exp_lt_exp.mpr harg_lt
      _ = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hrhs_lt :
      (N : ℝ) * ((2 * 1 * T / (N : ℝ)) ^ (M + 1) / ((M + 1).factorial : ℝ)) *
        Real.exp (2 * 1 * T / (N : ℝ)) < 650000 := by
    have hpow_lt : (2 * 1 * T / (N : ℝ)) ^ 4 < (5 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ harg_lt harg_nn (by norm_num)
    have h1 : (100 : ℝ) * ((2 * 1 * T / (N : ℝ)) ^ 4 / (24 : ℝ)) *
        Real.exp (2 * 1 * T / (N : ℝ)) < (100 : ℝ) * ((5 : ℝ) ^ 4 / 24) * (3 : ℝ) ^ 5 := by
      have hpos2 : 0 < (100 : ℝ) * ((5 : ℝ) ^ 4 / 24) := by norm_num
      calc
        (100 : ℝ) * ((2 * 1 * T / (N : ℝ)) ^ 4 / 24) * Real.exp (2 * 1 * T / (N : ℝ))
          ≤ (100 : ℝ) * ((5 : ℝ) ^ 4 / 24) * Real.exp (2 * 1 * T / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
        _ < (100 : ℝ) * ((5 : ℝ) ^ 4 / 24) * (3 : ℝ) ^ 5 :=
              mul_lt_mul_of_pos_left hexp_lt hpos2
    simp only [N, M, Nat.factorial] at h1 ⊢
    norm_num at h1 ⊢
    linarith
  have hlhs_gt : (650000 : ℝ) < (1 / 2) * (r + 1) := by
    simp only [r]
    norm_num
  rw [hexact, show N = 100 from rfl, hI100, hnegI100]
  linarith

end MatrixCounterexample

end

end Papers.arxiv_2608_29756
