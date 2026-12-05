module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Konstantinovsky, Gur Yaari,
   "Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings", arXiv:2604.26190,
   https://arxiv.org/abs/2604.26190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_26190.Structural

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flashback: Expected Token Count, Variance, and Kernel Statistics for Random Strings

This module formalizes Section 5.2 (`sec:average`, `thm:expected_k`) and Appendix A.2
(`app:random_string_stats`, `cor:var_k`, `cor:kernel_random`) of Thomas Konstantinovsky and
Gur Yaari, *Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings*
(`arXiv:2604.26190`).

## Main definitions

- `uniformCharMeasure`, `iidStringMeasure`: the uniform probability measure on a finite alphabet `α`
  and the i.i.d. product probability measure on length-`n` strings `Fin n → α`.
- `transitionProb`: the adjacent-difference probability `p = (σ - 1) / σ ∈ [0, 1]` for an
  alphabet of size `σ = Fintype.card α ≥ 2`.
- `randomTokenCount`: the random variable `k(s) = |(decompose (List.ofFn s))|`.

## Main results

- `hasLaw_numRuns_sub_one`: `r(s) - 1 ~ Bin(n - 1, p)` under `iidStringMeasure α n`
  (Theorem 5.2, `thm:expected_k`).
- `expected_token_count`, `expected_token_count_asymptotic_bound`, `expected_token_count_isBigO`:
  **Theorem 5.2 (Expected token count, `thm:expected_k`)** — exact formula
  `𝔼[k] = 1 + (1 + (n - 1) p) / 2 + (1 + ((2 - σ) / σ)^(n - 1)) / 4` and `O(1)` deviation from
  `n (σ - 1) / (2 σ)`.
- `variance_token_count`, `variance_token_count_two`: **Corollary A.1 (Variance of `k`,
  `cor:var_k`)** — exact closed-form variance
  `Var[k] = m p (1 - p) / 4 - m p (1 - p) q^(m - 1) / 2 + (1 - q^(2 m)) / 16`, vanishing at
  `n = 2`.
- `prob_kernel_alphabet_eq_one`, `prob_kernel_alphabet_eq_one_binary`,
  `tendsto_prob_kernel_alphabet_eq_one`: **Corollary A.2 (Kernel alphabet statistics,
  `cor:kernel_random`)** — `Pr(|alphabet(𝒦)| = 1) = (1 + q^(n - 1)) / 2`, equal to `1/2` for
  `σ = 2` and converging exponentially to `1/2` for `σ ≥ 3`.
-/

public section

namespace Papers.arxiv_2604_26190

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Uniform i.i.d. random string model -/

/-- The uniform probability measure on a finite non-empty alphabet `α`. -/
@[expose] noncomputable def uniformCharMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : Measure α :=
  (Cslib.Probability.PMF.uniformOfFintype α).toMeasure

/-- The i.i.d. uniform product probability measure on length-`n` strings `Fin n → α`. -/
@[expose] noncomputable def iidStringMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (n : ℕ) : Measure (Fin n → α) :=
  Measure.pi fun _ : Fin n => uniformCharMeasure α

instance instIsProbabilityMeasureUniformChar (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (uniformCharMeasure α) := by
  unfold uniformCharMeasure
  infer_instance

instance instIsProbabilityMeasureIidString (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (n : ℕ) : IsProbabilityMeasure (iidStringMeasure α n) := by
  unfold iidStringMeasure
  infer_instance

/-- Adjacent-character inequality probability `p = (σ - 1) / σ ∈ [0, 1]` for an alphabet of
size `σ = Fintype.card α ≥ 2`. -/
@[expose] noncomputable def transitionProb (α : Type*) [Fintype α]
    (hσ : 2 ≤ Fintype.card α) : unitInterval :=
  ⟨((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ), by
    have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    have hge : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hσ
    constructor
    · exact div_nonneg (by linarith) hpos.le
    · rw [div_le_one hpos]; linarith⟩

/-- The real-valued token count `k(s) = |(decompose (List.ofFn s))|` on `Fin n → α`. -/
@[expose] def randomTokenCount {α : Type*} [DecidableEq α] {n : ℕ} (s : Fin n → α) : ℝ :=
  ((decompose (List.ofFn s)).length : ℝ)

/-! ### Exact combinatorial counting of strings by run count -/

section CombinatorialCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact count of length-`n` strings (`n ≥ 1`) over `α` with `numRuns s - 1 = j`:
`σ · C(n - 1, j) · (σ - 1)^j`, where `σ = Fintype.card α`. -/
theorem card_fin_fun_numRuns_sub_one_eq (n j : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun s : Fin n → α => numRuns (List.ofFn s) - 1 = j).card =
      Fintype.card α * (n - 1).choose j * (Fintype.card α - 1) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp [Fintype.card_pi]
    | succ k =>
      have hemp : (Finset.univ.filter fun s : Fin 1 → α =>
          numRuns (List.ofFn s) - 1 = k + 1) = ∅ := by
        ext s; simp
      rw [hemp, Finset.card_empty]
      simp
  | succ m ih =>
    let e : (α × (Fin (m + 1) → α)) ≃ (Fin (m + 2) → α) :=
      { toFun := fun p => Fin.cons (α := fun _ => α) p.1 p.2
        invFun := fun s => (s 0, fun i => s i.succ)
        left_inv := fun ⟨a, t⟩ => by
          ext
          · simp
          · simp
        right_inv := fun s => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have he_ofFn : ∀ (a : α) (t : Fin (m + 1) → α),
        List.ofFn (e (a, t)) = a :: List.ofFn t := by
      intro a t
      rw [List.ofFn_succ]
      simp [e]
    have hruns_cons : ∀ (a : α) (t : Fin (m + 1) → α),
        numRuns (List.ofFn (e (a, t))) - 1 =
          (numRuns (List.ofFn t) - 1) + if a = t 0 then 0 else 1 := by
      intro a t
      rw [he_ofFn]
      have ht_eq : List.ofFn t = t 0 :: List.ofFn (fun i : Fin m => t i.succ) :=
        List.ofFn_succ
      have ht_pos : 1 ≤ numRuns (List.ofFn t) :=
        numRuns_pos (by rw [ht_eq]; exact List.cons_ne_nil _ _)
      rw [ht_eq, numRuns_cons_cons, ← ht_eq]
      omega
    have hbij : (Finset.univ.filter fun s : Fin (m + 2) → α =>
          numRuns (List.ofFn s) - 1 = j).card =
        (Finset.univ.filter fun p : α × (Fin (m + 1) → α) =>
          (numRuns (List.ofFn p.2) - 1) + (if p.1 = p.2 0 then 0 else 1) = j).card := by
      refine Finset.card_bij (fun s _ => e.symm s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have h1 := hruns_cons (e.symm s).1 (e.symm s).2
        rw [Prod.mk.eta, e.apply_symm_apply] at h1
        omega
      · intro s₁ _ s₂ _ h; exact e.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hruns_cons p.1 p.2]
        exact hp
    rw [hbij]
    have hsplit : ∀ (S : Finset (α × (Fin (m + 1) → α))) (P : α × (Fin (m + 1) → α) → Prop)
        [DecidablePred P],
        (S.filter P).card =
          (S.filter fun p => P p ∧ p.1 = p.2 0).card +
          (S.filter fun p => P p ∧ p.1 ≠ p.2 0).card := by
      intro S P _
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hp2.2.2 hp1.2.2
    rw [hsplit]
    have hsame : (Finset.univ.filter fun p : α × (Fin (m + 1) → α) =>
          (numRuns (List.ofFn p.2) - 1) + (if p.1 = p.2 0 then 0 else 1) = j ∧
            p.1 = p.2 0).card =
        (Finset.univ.filter fun t : Fin (m + 1) → α =>
          numRuns (List.ofFn t) - 1 = j).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨hsum, heq⟩
        simp only [heq, ↓reduceIte, Nat.add_zero] at hsum
        exact hsum
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans (h2 ▸ hp₂.2.symm)) h2
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨(t 0, t), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, Nat.add_zero]
        exact ⟨ht, trivial⟩
    rw [hsame, ih j]
    cases j with
    | zero =>
      have hdiff0 : (Finset.univ.filter fun p : α × (Fin (m + 1) → α) =>
            (numRuns (List.ofFn p.2) - 1) + (if p.1 = p.2 0 then 0 else 1) = 0 ∧
              p.1 ≠ p.2 0) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hsum hne
        simp only [hne, ↓reduceIte] at hsum
        omega
      rw [hdiff0, Finset.card_empty]
      simp
    | succ k =>
      have hdiff : (Finset.univ.filter fun p : α × (Fin (m + 1) → α) =>
            (numRuns (List.ofFn p.2) - 1) + (if p.1 = p.2 0 then 0 else 1) = k + 1 ∧
              p.1 ≠ p.2 0).card =
          (Fintype.card α - 1) *
            (Finset.univ.filter fun t : Fin (m + 1) → α =>
              numRuns (List.ofFn t) - 1 = k).card := by
        have hfib : (Finset.univ.filter fun p : α × (Fin (m + 1) → α) =>
              (numRuns (List.ofFn p.2) - 1) + (if p.1 = p.2 0 then 0 else 1) = k + 1 ∧
                p.1 ≠ p.2 0) =
            (Finset.univ.filter fun t : Fin (m + 1) → α =>
                numRuns (List.ofFn t) - 1 = k).biUnion
              (fun t => (Finset.univ.erase (t 0)).image fun a => (a, t)) := by
          ext ⟨a, t⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨hsum, hne⟩
            simp only [hne, ↓reduceIte] at hsum
            exact ⟨t, by omega, a, ⟨hne, trivial⟩, rfl, rfl⟩
          · rintro ⟨t', ht', a', ⟨hne, _⟩, rfl, rfl⟩
            simp only [hne, ↓reduceIte]
            exact ⟨by omega, hne⟩
        rw [hfib, Finset.card_biUnion]
        · have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin (m + 1) → α =>
              numRuns (List.ofFn t) - 1 = k),
              ((Finset.univ.erase (t 0)).image fun a => (a, t)).card = Fintype.card α - 1 := by
            intro t _
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      rw [hdiff, ih k, Nat.choose_succ_succ]
      ring

end CombinatorialCounting

/-! ### Exact binomial moment identities -/

section BinomialMoments

/-- Normalization of binomial weights: `∑_{j=0}^m C(m, j) p^j (1 - p)^{m - j} = 1`. -/
private theorem sum_binomial_eq_one (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Iic m, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)
      = ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (m.choose j : ℝ) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

/-- Alternating binomial sum: `∑_{j=0}^m C(m, j) p^j (1 - p)^{m - j} (-1)^j = (1 - 2p)^m`. -/
private theorem sum_binomial_neg_one_pow (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Iic m, ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) * (-1 : ℝ) ^ j =
      (1 - 2 * p) ^ m := by
  rw [← Nat.range_succ_eq_Iic]
  have h := add_pow (-p) (1 - p) m
  have h1 : -p + (1 - p) = 1 - 2 * p := by ring
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-- Term-shifting identity for binomial moments:
`C(k + 1, j + 1) p^{j+1} (1 - p)^{k - j} (j + 1) = (k + 1) p · C(k, j) p^j (1 - p)^{k - j}`. -/
private theorem binomial_shift_term (k j : ℕ) (p : ℝ) :
    ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) *
      ((j + 1 : ℕ) : ℝ) =
    ((k + 1 : ℕ) : ℝ) * p * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by
  have hch : ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k j |>.symm |>.trans (by ring)
  have hpow : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
  have hsub : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ k j
  rw [hsub, hpow]
  calc ((k + 1).choose (j + 1) : ℝ) * (p * p ^ j) * (1 - p) ^ (k - j) * ((j + 1 : ℕ) : ℝ)
      = (((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (p * p ^ j * (1 - p) ^ (k - j)) :=
        by ring
    _ = (((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ)) * (p * p ^ j * (1 - p) ^ (k - j)) := by
        rw [hch]
    _ = ((k + 1 : ℕ) : ℝ) * p * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by ring

/-- First moment of the binomial distribution: `∑_{j=0}^m C(m, j) p^j (1 - p)^{m - j} j = m p`. -/
private theorem sum_binomial_mul_id (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Iic m, ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) * (j : ℝ) =
      (m : ℝ) * p := by
  rw [← Nat.range_succ_eq_Iic]
  cases m with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hshift :
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * p *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => binomial_shift_term k j p
    rw [hshift, Nat.range_succ_eq_Iic, sum_binomial_eq_one, mul_one]

/-- Signed first moment: for `m ≥ 1`,
`∑_{j=0}^m C(m, j) p^j (1 - p)^{m - j} j (-1)^j = -m p (1 - 2p)^{m - 1}`. -/
private theorem sum_binomial_mul_id_neg_one_pow {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    ∑ j ∈ Finset.Iic m,
        ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) * ((j : ℝ) * (-1 : ℝ) ^ j) =
      -((m : ℝ) * p * (1 - 2 * p) ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hshift :
      ∑ j ∈ Finset.range (k + 1),
        ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) *
          (((j + 1 : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1)) =
      -(((k + 1 : ℕ) : ℝ) * p) *
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) * (-1 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ']; ring
    rw [hneg, ← mul_assoc, mul_neg, binomial_shift_term k j p]
    ring
  rw [hshift, Nat.range_succ_eq_Iic, sum_binomial_neg_one_pow]
  ring

/-- Second moment of the binomial distribution:
`∑_{j=0}^m C(m, j) p^j (1 - p)^{m - j} j^2 = m p (1 - p) + (m p)^2`. -/
private theorem sum_binomial_mul_sq (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Iic m, ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) * (j : ℝ) ^ 2 =
      (m : ℝ) * p * (1 - p) + ((m : ℝ) * p) ^ 2 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have hshift :
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) ^ 2 =
        ((k + 1 : ℕ) : ℝ) * p *
          (∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) * (j : ℝ) +
           ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 = ((j + 1 : ℕ) : ℝ) * ((j : ℝ) + 1) := by
        push_cast; ring
      rw [hsq, ← mul_assoc, binomial_shift_term k j p]
      ring
    rw [hshift, Nat.range_succ_eq_Iic, sum_binomial_mul_id, sum_binomial_eq_one]
    push_cast
    ring

/-- Exact real-valued identity relating `k = 1 + ⌈(x + 1) / 2⌉` to `x` and `(-1)^x`:
`((1 + (x + 2) / 2 : ℕ) : ℝ) = 7 / 4 + (x : ℝ) / 2 + (-1 : ℝ)^x / 4`. -/
private theorem tokenCount_real_eq (x : ℕ) :
    ((1 + (x + 2) / 2 : ℕ) : ℝ) = 7 / 4 + (x : ℝ) / 2 + (-1 : ℝ) ^ x / 4 := by
  rcases Nat.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    have hdiv : (t + t + 2) / 2 = t + 1 := by omega
    have hpow : (-1 : ℝ) ^ (t + t) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hdiv, hpow]
    push_cast
    ring
  · subst ht
    have hdiv : (2 * t + 1 + 2) / 2 = t + 1 := by omega
    have hpow : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hdiv, hpow]
    push_cast
    ring

end BinomialMoments

/-! ### Theorem 5.2, Corollary A.1, and Corollary A.2 -/

section RandomStringTheorems

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

omit [DecidableEq α] in
/-- Every singleton `{s}` has measure `(Fintype.card α : ℝ≥0∞)⁻¹ ^ n` under `iidStringMeasure`. -/
private theorem iidStringMeasure_singleton (n : ℕ) (s : Fin n → α) :
    iidStringMeasure α n {s} = ((Fintype.card α : ℝ≥0∞) ^ n)⁻¹ := by
  unfold iidStringMeasure uniformCharMeasure
  have hset : ({s} : Set (Fin n → α)) = Set.univ.pi fun i => ({s i} : Set α) := by
    ext t
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  have hsingle : ∀ i : Fin n,
      (Cslib.Probability.PMF.uniformOfFintype α).toMeasure {s i} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    intro i
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.inv_pow]

omit [DecidableEq α] in
/-- Measure of any subset `S` under `iidStringMeasure α n` is `S.card * (σ^n)⁻¹`. -/
private theorem iidStringMeasure_apply_finset (n : ℕ) (S : Finset (Fin n → α)) :
    iidStringMeasure α n (S : Set (Fin n → α)) =
      (S.card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞) ^ n)⁻¹ := by
  classical
  have hset : (S : Set (Fin n → α)) = ⋃ s ∈ S, ({s} : Set (Fin n → α)) := by
    ext x; simp
  rw [hset, measure_biUnion_finset]
  · simp only [iidStringMeasure_singleton, Finset.sum_const, nsmul_eq_mul]
  · intro x _ y _ hxy
    simp [hxy]
  · intro _ _; exact MeasurableSet.singleton _

/-- **Theorem 5.2 (Binomial law of `r(s) - 1`, `thm:expected_k`)**:
for a length-`n` (`n ≥ 2`) i.i.d. uniform string over an alphabet of size `σ ≥ 2`,
`r(s) - 1 ~ Bin(n - 1, (σ - 1) / σ)`. -/
theorem hasLaw_numRuns_sub_one (n : ℕ) (hn : 2 ≤ n) (hσ : 2 ≤ Fintype.card α) :
    HasLaw (fun s : Fin n → α => numRuns (List.ofFn s) - 1)
      (ProbabilityTheory.binomial (n - 1) (transitionProb α hσ))
      (iidStringMeasure α n) := by
  refine ⟨Measurable.aemeasurable .of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun j => ?_
  rw [Measure.map_apply .of_discrete (MeasurableSet.singleton j),
    ProbabilityTheory.binomial_singleton]
  have hpre : (fun s : Fin n → α => numRuns (List.ofFn s) - 1) ⁻¹' {j} =
      ((Finset.univ.filter fun s : Fin n → α => numRuns (List.ofFn s) - 1 = j) :
        Set (Fin n → α)) := by
    ext s; simp
  rw [hpre, iidStringMeasure_apply_finset, card_fin_fun_numRuns_sub_one_eq n j (by omega)]
  have hσ_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hσ_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hσ_pos
  have h1mp : (1 : ℝ) - (transitionProb α hσ : ℝ) = 1 / (Fintype.card α : ℝ) := by
    dsimp only [transitionProb]
    field_simp
    ring
  have hreal :
      (((n - 1).choose j : ℝ) * (transitionProb α hσ : ℝ) ^ j *
          (1 - (transitionProb α hσ : ℝ)) ^ (n - 1 - j)) =
        (((Fintype.card α * (n - 1).choose j * (Fintype.card α - 1) ^ j : ℕ) : ℝ) /
          ((Fintype.card α : ℝ) ^ n)) := by
    by_cases hj : j ≤ n - 1
    · rw [h1mp]
      simp only [transitionProb, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
      rw [div_pow, div_pow, one_pow]
      have hpow_eq : (Fintype.card α : ℝ) ^ n =
          (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) ^ j *
            (Fintype.card α : ℝ) ^ (n - 1 - j)) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      rw [hpow_eq]
      field_simp
    · have hch0 : (n - 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
  rw [hreal, ENNReal.ofReal_div_of_pos (pow_pos hσ_pos n), div_eq_mul_inv]
  congr 1
  · exact (ENNReal.ofReal_natCast _).symm
  · congr 1
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Theorem 5.2 (Expected token count, `thm:expected_k`)**:
for a length-`n` (`n ≥ 2`) i.i.d. uniform string over an alphabet of size `σ ≥ 2` with
`p = (σ - 1) / σ`,
`𝔼[k] = 1 + (1 + (n - 1) p) / 2 + (1 + ((2 - σ) / σ)^(n - 1)) / 4`. -/
theorem expected_token_count (n : ℕ) (hn : 2 ≤ n) (hσ : 2 ≤ Fintype.card α) :
    ∫ s, randomTokenCount s ∂(iidStringMeasure α n) =
      let σ : ℝ := Fintype.card α
      let p : ℝ := (σ - 1) / σ
      1 + (1 + ((n - 1 : ℕ) : ℝ) * p) / 2 + (1 + ((2 - σ) / σ) ^ (n - 1)) / 4 := by
  dsimp only
  have hlaw := hasLaw_numRuns_sub_one (α := α) n hn hσ
  let f : ℕ → ℝ := fun x => 7 / 4 + (x : ℝ) / 2 + (-1 : ℝ) ^ x / 4
  have hcomp : (fun s : Fin n → α => randomTokenCount s) =
      f ∘ (fun s : Fin n → α => numRuns (List.ofFn s) - 1) := by
    funext s
    have hne : List.ofFn s ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hrpos : 1 ≤ numRuns (List.ofFn s) := numRuns_pos hne
    unfold randomTokenCount
    rw [length_decompose_eq_one_add_ceil_half_numRuns hne]
    have hr_eq : numRuns (List.ofFn s) + 1 = (numRuns (List.ofFn s) - 1) + 2 := by omega
    rw [hr_eq]
    exact tokenCount_real_eq (numRuns (List.ofFn s) - 1)
  rw [hcomp]
  have hint := hlaw.integral_comp (f := f) (hf := .of_discrete)
  change ∫ x, (f ∘ fun s : Fin n → α => numRuns (List.ofFn s) - 1) x ∂(iidStringMeasure α n) = _
  rw [hint, ProbabilityTheory.integral_binomial]
  simp only [f, smul_eq_mul]
  have hsplit :
      ∑ x ∈ Finset.Iic (n - 1),
        ((n - 1).choose x : ℝ) * (transitionProb α hσ : ℝ) ^ x *
          (1 - (transitionProb α hσ : ℝ)) ^ (n - 1 - x) *
          (7 / 4 + (x : ℝ) / 2 + (-1 : ℝ) ^ x / 4) =
      (7 / 4) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * (transitionProb α hσ : ℝ) ^ x *
            (1 - (transitionProb α hσ : ℝ)) ^ (n - 1 - x) +
      (1 / 2) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * (transitionProb α hσ : ℝ) ^ x *
            (1 - (transitionProb α hσ : ℝ)) ^ (n - 1 - x) * (x : ℝ) +
      (1 / 4) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * (transitionProb α hσ : ℝ) ^ x *
            (1 - (transitionProb α hσ : ℝ)) ^ (n - 1 - x) * (-1 : ℝ) ^ x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, sum_binomial_eq_one, sum_binomial_mul_id, sum_binomial_neg_one_pow]
  have hσ_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  have hq : 1 - 2 * (transitionProb α hσ : ℝ) = (2 - (Fintype.card α : ℝ)) / Fintype.card α := by
    dsimp only [transitionProb]
    field_simp
    ring
  rw [hq]
  dsimp only [transitionProb]
  ring

/-- **Theorem 5.2 (Uniform `O(1)` asymptotic bound, `thm:expected_k`)**:
for every `n ≥ 2` and `σ ≥ 2`, `|𝔼[k] - n (σ - 1) / (2 σ)| ≤ 2`. -/
theorem expected_token_count_asymptotic_bound (n : ℕ) (hn : 2 ≤ n) (hσ : 2 ≤ Fintype.card α) :
    |(∫ s, randomTokenCount s ∂(iidStringMeasure α n)) -
      (n : ℝ) * ((Fintype.card α : ℝ) - 1) / (2 * (Fintype.card α : ℝ))| ≤ 2 := by
  rw [expected_token_count n hn hσ]
  dsimp only
  have hσ_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hσ_ge : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hσ
  have hq_abs : |(2 - (Fintype.card α : ℝ)) / (Fintype.card α : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hσ_pos, div_le_one hσ_pos, abs_le]
    constructor <;> linarith
  have hq_pow : |((2 - (Fintype.card α : ℝ)) / (Fintype.card α : ℝ)) ^ (n - 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hq_abs
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hdiff :
      (1 + (1 + ((n - 1 : ℕ) : ℝ) * (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ))) / 2 +
          (1 + ((2 - (Fintype.card α : ℝ)) / (Fintype.card α : ℝ)) ^ (n - 1)) / 4) -
        (n : ℝ) * ((Fintype.card α : ℝ) - 1) / (2 * (Fintype.card α : ℝ)) =
      7 / 4 - ((Fintype.card α : ℝ) - 1) / (2 * (Fintype.card α : ℝ)) +
        ((2 - (Fintype.card α : ℝ)) / (Fintype.card α : ℝ)) ^ (n - 1) / 4 := by
    rw [hcast]
    field_simp
    ring
  rw [hdiff]
  have hp_lo : (0 : ℝ) ≤ ((Fintype.card α : ℝ) - 1) / (2 * (Fintype.card α : ℝ)) :=
    div_nonneg (by linarith) (by positivity)
  have hp_hi : ((Fintype.card α : ℝ) - 1) / (2 * (Fintype.card α : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hq_bounds := abs_le.mp hq_pow
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 5.2 (`Asymptotics.IsBigO` form, `thm:expected_k`)**:
as `n → ∞`, `𝔼[k] - n (σ - 1) / (2 σ) = O(1)`. -/
theorem expected_token_count_isBigO (hσ : 2 ≤ Fintype.card α) :
    (fun n : ℕ =>
      (∫ s, randomTokenCount s ∂(iidStringMeasure α n)) -
        (n : ℝ) * ((Fintype.card α : ℝ) - 1) / (2 * (Fintype.card α : ℝ))) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  simpa [Real.norm_eq_abs] using expected_token_count_asymptotic_bound (α := α) n hn hσ

/-- **Corollary A.1 (Variance of `k`, `cor:var_k`)**:
for a length-`n` (`n ≥ 2`) i.i.d. uniform string over an alphabet of size `σ ≥ 2`, setting
`m = n - 1`, `p = (σ - 1) / σ`, and `q = 1 - 2p = (2 - σ) / σ`:
`Var[k] = m p (1 - p) / 4 - m p (1 - p) q^(m - 1) / 2 + (1 - q^(2 m)) / 16`. -/
theorem variance_token_count (n : ℕ) (hn : 2 ≤ n) (hσ : 2 ≤ Fintype.card α) :
    variance (randomTokenCount (α := α) (n := n)) (iidStringMeasure α n) =
      let σ : ℝ := Fintype.card α
      let p : ℝ := (σ - 1) / σ
      let m : ℕ := n - 1
      let q : ℝ := (2 - σ) / σ
      (m : ℝ) * p * (1 - p) / 4 - (m : ℝ) * p * (1 - p) * q ^ (m - 1) / 2 +
        (1 - q ^ (2 * m)) / 16 := by
  dsimp only
  have hlaw := hasLaw_numRuns_sub_one (α := α) n hn hσ
  let f : ℕ → ℝ := fun x => 7 / 4 + (x : ℝ) / 2 + (-1 : ℝ) ^ x / 4
  have hcomp : (randomTokenCount (α := α) (n := n)) =
      f ∘ (fun s : Fin n → α => numRuns (List.ofFn s) - 1) := by
    funext s
    have hne : List.ofFn s ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hrpos : 1 ≤ numRuns (List.ofFn s) := numRuns_pos hne
    unfold randomTokenCount
    rw [length_decompose_eq_one_add_ceil_half_numRuns hne]
    have hr_eq : numRuns (List.ofFn s) + 1 = (numRuns (List.ofFn s) - 1) + 2 := by omega
    rw [hr_eq]
    exact tokenCount_real_eq (numRuns (List.ofFn s) - 1)
  have hmem : MemLp (randomTokenCount (α := α) (n := n)) 2 (iidStringMeasure α n) :=
    MemLp.of_discrete
  rw [ProbabilityTheory.variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  have hmean := expected_token_count (α := α) n hn hσ
  dsimp only at hmean
  have hsq : ∫ s, (randomTokenCount s) ^ 2 ∂(iidStringMeasure α n) =
      ∫ x, (f x) ^ 2 ∂(ProbabilityTheory.binomial (n - 1) (transitionProb α hσ)) := by
    have hcomp2 : (fun s : Fin n → α => (randomTokenCount s) ^ 2) =
        (fun x => (f x) ^ 2) ∘ (fun s : Fin n → α => numRuns (List.ofFn s) - 1) := by
      funext s; simp [hcomp]
    rw [hcomp2]
    exact hlaw.integral_comp (f := fun x => (f x) ^ 2) (hf := .of_discrete)
  have hpow2 : ∀ x : ℕ, ((-1 : ℝ) ^ x) ^ 2 = 1 := by
    intro x; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hfsq : ∀ x : ℕ, (f x) ^ 2 =
      25 / 8 + (7 / 4) * (x : ℝ) + (1 / 4) * (x : ℝ) ^ 2 +
        (7 / 8) * (-1 : ℝ) ^ x + (1 / 4) * ((x : ℝ) * (-1 : ℝ) ^ x) := by
    intro x
    dsimp only [f]
    have h1 := hpow2 x
    linear_combination (1 / 16 : ℝ) * h1
  rw [hsq, ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul, hfsq]
  set pI : ℝ := (transitionProb α hσ : ℝ)
  have hsplit :
      ∑ x ∈ Finset.Iic (n - 1),
        ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) *
          (25 / 8 + (7 / 4) * (x : ℝ) + (1 / 4) * (x : ℝ) ^ 2 +
            (7 / 8) * (-1 : ℝ) ^ x + (1 / 4) * ((x : ℝ) * (-1 : ℝ) ^ x)) =
      (25 / 8) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) +
      (7 / 4) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) * (x : ℝ) +
      (1 / 4) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) * (x : ℝ) ^ 2 +
      (7 / 8) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) * (-1 : ℝ) ^ x +
      (1 / 4) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) *
            ((x : ℝ) * (-1 : ℝ) ^ x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hq : 1 - 2 * pI = (2 - (Fintype.card α : ℝ)) / Fintype.card α := by
    have hσ_ne : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card α ≠ 0)
    dsimp only [pI, transitionProb]
    field_simp
    ring
  have hq_pow_step : ((2 - (Fintype.card α : ℝ)) / Fintype.card α) ^ (n - 1) =
      (1 - 2 * pI) * ((2 - (Fintype.card α : ℝ)) / Fintype.card α) ^ (n - 1 - 1) := by
    rw [hq, ← pow_succ']
    congr 1
    omega
  have hq_pow_2m : (((2 - (Fintype.card α : ℝ)) / Fintype.card α) ^ (n - 1)) ^ 2 =
      ((2 - (Fintype.card α : ℝ)) / Fintype.card α) ^ (2 * (n - 1)) := by
    rw [← pow_mul, mul_comm]
  rw [hsplit, sum_binomial_eq_one, sum_binomial_mul_id, sum_binomial_mul_sq,
    sum_binomial_neg_one_pow, sum_binomial_mul_id_neg_one_pow (by omega : 1 ≤ n - 1), hmean]
  have hpI_def : pI = ((Fintype.card α : ℝ) - 1) / Fintype.card α := rfl
  rw [hq]
  set q : ℝ := (2 - (Fintype.card α : ℝ)) / Fintype.card α
  set m : ℕ := n - 1
  have h1 : q ^ m = (1 - 2 * pI) * q ^ (m - 1) := hq_pow_step
  have h2 : (q ^ m) ^ 2 = q ^ (2 * m) := hq_pow_2m
  rw [← hpI_def]
  calc (25 / 8 * 1 + 7 / 4 * ((m : ℝ) * pI) +
          1 / 4 * ((m : ℝ) * pI * (1 - pI) + ((m : ℝ) * pI) ^ 2) +
          7 / 8 * q ^ m + 1 / 4 * -((m : ℝ) * pI * q ^ (m - 1))) -
        (1 + (1 + (m : ℝ) * pI) / 2 + (1 + q ^ m) / 4) ^ 2
      = (m : ℝ) * pI * (1 - pI) / 4 -
          (m : ℝ) * pI * (q ^ (m - 1) + q ^ m) / 4 + (1 - (q ^ m) ^ 2) / 16 := by ring
    _ = (m : ℝ) * pI * (1 - pI) / 4 -
          (m : ℝ) * pI * (1 - pI) * q ^ (m - 1) / 2 + (1 - q ^ (2 * m)) / 16 := by
      rw [h2, h1]; ring

/-- **Corollary A.1 (Specialization at `n = 2`, `cor:var_k`)**:
`Var[k] = 0` when `n = 2` (every length-`2` string has `k = 2`). -/
theorem variance_token_count_two (hσ : 2 ≤ Fintype.card α) :
    variance (randomTokenCount (α := α) (n := 2)) (iidStringMeasure α 2) = 0 := by
  rw [variance_token_count 2 (Nat.le_refl 2) hσ]
  dsimp only
  have hσ_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  norm_num
  field_simp
  ring

/-- **Corollary A.2 (Kernel alphabet probability, `cor:kernel_random`)**:
for a length-`n` (`n ≥ 2`) i.i.d. uniform string over an alphabet of size `σ ≥ 2`,
`Pr(|alphabet(𝒦(s))| = 1) = (1 + ((2 - σ) / σ)^(n - 1)) / 2`. -/
theorem prob_kernel_alphabet_eq_one (n : ℕ) (hn : 2 ≤ n) (hσ : 2 ≤ Fintype.card α) :
    (iidStringMeasure α n).real
        {s : Fin n → α | alphabetCard (peelingKernel (List.ofFn s)) = 1} =
      let σ : ℝ := Fintype.card α
      (1 + ((2 - σ) / σ) ^ (n - 1)) / 2 := by
  dsimp only
  have hlaw := hasLaw_numRuns_sub_one (α := α) n hn hσ
  have hevent :
      {s : Fin n → α | alphabetCard (peelingKernel (List.ofFn s)) = 1} =
      (fun s : Fin n → α => numRuns (List.ofFn s) - 1) ⁻¹' {x : ℕ | Even x} := by
    ext s
    have hne : List.ofFn s ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hrpos : 1 ≤ numRuns (List.ofFn s) := numRuns_pos hne
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, alphabetCard_peelingKernel_eq_one_iff hne]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩
  rw [hevent]
  have hmeas : MeasurableSet {x : ℕ | Even x} := .of_discrete
  have hmap : (iidStringMeasure α n).real
        ((fun s : Fin n → α => numRuns (List.ofFn s) - 1) ⁻¹' {x : ℕ | Even x}) =
      (ProbabilityTheory.binomial (n - 1) (transitionProb α hσ)).real {x : ℕ | Even x} := by
    rw [Measure.real, Measure.real, ← Measure.map_apply .of_discrete hmeas, hlaw.map_eq]
  rw [hmap]
  have hind : (ProbabilityTheory.binomial (n - 1) (transitionProb α hσ)).real {x : ℕ | Even x} =
      ∫ x, ({x : ℕ | Even x}).indicator (1 : ℕ → ℝ) x
        ∂(ProbabilityTheory.binomial (n - 1) (transitionProb α hσ)) := by
    rw [integral_indicator_one hmeas]
  rw [hind, ProbabilityTheory.integral_binomial]
  have hind_eq : ∀ x : ℕ, ({x : ℕ | Even x}).indicator (1 : ℕ → ℝ) x =
      (1 + (-1 : ℝ) ^ x) / 2 := by
    intro x
    by_cases hev : Even x
    · rcases hev with ⟨t, rfl⟩
      have hpow : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [Set.indicator_of_mem, hpow]
    · have hodd : Odd x := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨t, rfl⟩
      have hpow : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      simp [Set.indicator_of_notMem, hev, hpow]
  simp only [smul_eq_mul, hind_eq]
  set pI : ℝ := (transitionProb α hσ : ℝ)
  have hsplit :
      ∑ x ∈ Finset.Iic (n - 1),
        ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) *
          ((1 + (-1 : ℝ) ^ x) / 2) =
      (1 / 2) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) +
      (1 / 2) * ∑ x ∈ Finset.Iic (n - 1),
          ((n - 1).choose x : ℝ) * pI ^ x * (1 - pI) ^ (n - 1 - x) * (-1 : ℝ) ^ x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hq : 1 - 2 * pI = (2 - (Fintype.card α : ℝ)) / Fintype.card α := by
    have hσ_ne : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card α ≠ 0)
    dsimp only [pI, transitionProb]
    field_simp
    ring
  rw [hsplit, sum_binomial_eq_one, sum_binomial_neg_one_pow, hq]
  ring

/-- **Corollary A.2 (Binary alphabet specialization, `cor:kernel_random`)**:
for a binary alphabet (`σ = 2`) and any `n ≥ 2`, `Pr(|alphabet(𝒦(s))| = 1) = 1 / 2` exactly. -/
theorem prob_kernel_alphabet_eq_one_binary (n : ℕ) (hn : 2 ≤ n) (hσ : Fintype.card α = 2) :
    (iidStringMeasure α n).real
        {s : Fin n → α | alphabetCard (peelingKernel (List.ofFn s)) = 1} = 1 / 2 := by
  rw [prob_kernel_alphabet_eq_one n hn (by omega), hσ]
  have hne : n - 1 ≠ 0 := by omega
  simp [zero_pow hne]

/-- **Corollary A.2 (Exponential convergence to `1/2`, `cor:kernel_random`)**:
for any alphabet of size `σ ≥ 3`, `Pr(|alphabet(𝒦(s))| = 1) → 1 / 2` as `n → ∞`. -/
theorem tendsto_prob_kernel_alphabet_eq_one (hσ : 3 ≤ Fintype.card α) :
    Filter.Tendsto
      (fun n : ℕ => (iidStringMeasure α n).real
        {s : Fin n → α | alphabetCard (peelingKernel (List.ofFn s)) = 1})
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  let q : ℝ := (2 - (Fintype.card α : ℝ)) / Fintype.card α
  have hq_lt : |q| < 1 := by
    have hσ_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    have hσ_ge : (3 : ℝ) ≤ Fintype.card α := by exact_mod_cast hσ
    simp only [q]
    rw [abs_div, abs_of_pos hσ_pos, div_lt_one hσ_pos, abs_lt]
    constructor <;> linarith
  have htend0 : Filter.Tendsto (fun n : ℕ => q ^ (n - 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_lt).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have htend_half : Filter.Tendsto (fun n : ℕ => (1 + q ^ (n - 1)) / 2) Filter.atTop
      (nhds ((1 + 0) / 2)) :=
    (tendsto_const_nhds.add htend0).div_const 2
  rw [add_zero] at htend_half
  refine htend_half.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (prob_kernel_alphabet_eq_one (α := α) n hn (by omega)).symm

end RandomStringTheorems

end Papers.arxiv_2604_26190

end
