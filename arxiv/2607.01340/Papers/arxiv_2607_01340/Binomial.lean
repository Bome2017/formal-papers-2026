module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial Distribution, Bernoulli PMF, and Finite-Product Count Laws

Exact binomial probability mass function `binomPmf`, cumulative distribution function `binomCdf`,
Bernoulli PMF `bernoulliPMF`, block partitioning `extractBlocks`, and finite-product PMF binomial
count laws supporting Section 2 (`main.tex:325-587`) of Blanco-Chacón, Martín Sánchez-Ledesma, and
Durán Díaz, *Extensions of root-based attacks against PLWE via isomorphisms of rings*
(`arXiv:2607.01340`).
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2607_01340

/-! ### Binomial Distribution PMF, CDF, and Bernoulli PMF -/

/-- Exact binomial probability mass function
$\mathrm{P}(B(n, p) = k) = \binom{n}{k} p^k (1 - p)^{n - k}$. -/
@[nolint defsWithUnderscore]
public def binomPmf (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Exact cumulative binomial distribution function
$F(k, n, p) = \sum_{i=0}^{k} \mathrm{P}(B(n, p) = i)$ for integer threshold $k \in \mathbb{Z}$,
returning $0$ whenever $k < 0$. -/
@[nolint defsWithUnderscore]
public def binomCdf (k : ℤ) (n : ℕ) (p : ℝ) : ℝ :=
  if k < 0 then 0 else ∑ i ∈ Finset.range (k.toNat + 1), binomPmf n p i

/-- Bernoulli probability mass function on `Bool` returning `true` with probability $p \in [0, 1]$
and `false` with probability $1 - p$. -/
@[nolint defsWithUnderscore]
public noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Value of `bernoulliPMF` at `true`. -/
public theorem bernoulliPMF_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal hp0

/-- Event probability of `{true}` under `bernoulliPMF`. -/
public theorem bernoulliPMF_prob_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((bernoulliPMF p hp0 hp1).toOuterMeasure {b : Bool | b = true}).toReal = p := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_bool]
  simp only [Set.mem_ofPred_eq, ↓reduceIte, Bool.false_eq_true, add_zero]
  exact bernoulliPMF_apply_true hp0 hp1

/-- Characterization of `binomPmf`. -/
public theorem binomPmf_eq (n : ℕ) (p : ℝ) (k : ℕ) :
    binomPmf n p k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  rfl

/-- Characterization of `binomCdf` for negative thresholds. -/
public theorem binomCdf_of_neg {k : ℤ} (hk : k < 0) (n : ℕ) (p : ℝ) :
    binomCdf k n p = 0 := by
  simp [binomCdf, hk]

/-- Characterization of `binomCdf` for nonnegative thresholds. -/
public theorem binomCdf_of_nonneg {k : ℤ} (hk : 0 ≤ k) (n : ℕ) (p : ℝ) :
    binomCdf k n p = ∑ i ∈ Finset.range (k.toNat + 1), binomPmf n p i := by
  have hnot : ¬ k < 0 := not_lt.mpr hk
  simp [binomCdf, hnot]

/-- `binomPmf n p k = 0` for `n < k`. -/
public theorem binomPmf_eq_zero_of_lt {n k : ℕ} (h : n < k) (p : ℝ) :
    binomPmf n p k = 0 := by
  simp [binomPmf, Nat.choose_eq_zero_of_lt h]

/-- Nonnegativity of `binomPmf` for $p \in [0, 1]$. -/
public theorem binomPmf_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomPmf n p k := by
  unfold binomPmf
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Pascal recurrence for `binomPmf`. -/
public theorem binomPmf_succ (n : ℕ) (p : ℝ) (j : ℕ) :
    binomPmf (n + 1) p (j + 1) = p * binomPmf n p j + (1 - p) * binomPmf n p (j + 1) := by
  unfold binomPmf
  by_cases hjn : j < n
  · have hsub1 : n + 1 - (j + 1) = n - j := by omega
    have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, hsub1, hsub2, pow_succ, pow_succ]
    ring
  · by_cases hjeq : j = n
    · subst hjeq
      simp [pow_succ]
      ring
    · have hgt : n < j := by omega
      have hgt1 : n + 1 < j + 1 := by omega
      have hgt2 : n < j + 1 := by omega
      simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt hgt1,
        Nat.choose_eq_zero_of_lt hgt2]

/-- Total probability $\sum_{k=0}^n \mathrm{P}(B(n, p) = k) = 1$. -/
public theorem sum_binomPmf (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomPmf n p k = 1 := by
  have h := add_pow p (1 - p) n
  have hsum : p + (1 - p) = 1 := by ring
  rw [hsum, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold binomPmf
  ring

/-- `binomCdf k 0 p` is $0$ for $k < 0$ and $1$ for $k \ge 0$. -/
public theorem binomCdf_zero (k : ℤ) (p : ℝ) :
    binomCdf k 0 p = if k < 0 then 0 else 1 := by
  unfold binomCdf
  split_ifs with hk
  · rfl
  · rw [Finset.sum_eq_single 0]
    · simp [binomPmf]
    · intro i _ hi
      exact binomPmf_eq_zero_of_lt (Nat.pos_of_ne_zero hi) p
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim

/-- Pascal recurrence for `binomCdf`. -/
public theorem binomCdf_succ (k : ℤ) (n : ℕ) (p : ℝ) :
    binomCdf k (n + 1) p = (1 - p) * binomCdf k n p + p * binomCdf (k - 1) n p := by
  by_cases hk : k < 0
  · have hk1 : k - 1 < 0 := by omega
    simp [binomCdf, hk, hk1]
  · have hkn : 0 ≤ k := not_lt.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [binomCdf, binomPmf, pow_succ]
      ring
    · set m : ℕ := (k - 1).toNat
      have hm1 : k.toNat = m + 1 := by omega
      rw [binomCdf_of_nonneg hkn, binomCdf_of_nonneg hkn, binomCdf_of_nonneg (by omega), hm1]
      rw [Finset.sum_range_succ' (f := binomPmf (n + 1) p) (m + 1),
        Finset.sum_range_succ' (f := binomPmf n p) (m + 1)]
      have h0 : binomPmf (n + 1) p 0 = (1 - p) * binomPmf n p 0 := by
        simp [binomPmf, pow_succ]
        ring
      have hstep : ∑ j ∈ Finset.range (m + 1), binomPmf (n + 1) p (j + 1) =
          p * (∑ j ∈ Finset.range (m + 1), binomPmf n p j) +
            (1 - p) * (∑ j ∈ Finset.range (m + 1), binomPmf n p (j + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ binomPmf_succ n p j
      rw [hstep, h0]
      ring

/-- `binomCdf k n p` is monotone increasing in the threshold `k`. -/
public theorem binomCdf_mono_left {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binomCdf k₁ n p ≤ binomCdf k₂ n p := by
  by_cases h1 : k₁ < 0
  · rw [binomCdf_of_neg h1]
    by_cases h2 : k₂ < 0
    · rw [binomCdf_of_neg h2]
    · rw [binomCdf_of_nonneg (not_lt.mp h2)]
      exact Finset.sum_nonneg fun i _ ↦ binomPmf_nonneg hp0 hp1
  · have h1' : 0 ≤ k₁ := not_lt.mp h1
    have h2' : 0 ≤ k₂ := h1'.trans hk
    rw [binomCdf_of_nonneg h1', binomCdf_of_nonneg h2']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ binomPmf_nonneg hp0 hp1)
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega

/-- `binomCdf k n p` is antitone in the success probability $p \in [0, 1]$. -/
public theorem binomCdf_antitone_prob (k : ℤ) (n : ℕ) {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    binomCdf k n p₂ ≤ binomCdf k n p₁ := by
  induction n generalizing k with
  | zero => simp [binomCdf_zero]
  | succ n ih =>
    rw [binomCdf_succ, binomCdf_succ]
    have hih1 : binomCdf k n p₂ ≤ binomCdf k n p₁ := ih k
    have hih2 : binomCdf (k - 1) n p₂ ≤ binomCdf (k - 1) n p₁ := ih (k - 1)
    have hmono : binomCdf (k - 1) n p₁ ≤ binomCdf k n p₁ :=
      binomCdf_mono_left (by omega) n hp₁ (h12.trans hp₂)
    have hp₂0 : 0 ≤ p₂ := hp₁.trans h12
    nlinarith

/-! ### Finite-Product PMF Identities and Exact Binomial Count Law -/

/-- Event probability via `PMF.toOuterMeasure` is at most `1`. -/
public theorem toOuterMeasure_toReal_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    (μ.toOuterMeasure s).toReal ≤ 1 := by
  calc
    (μ.toOuterMeasure s).toReal ≤ (1 : ENNReal).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one μ s)
    _ = 1 := by simp

/-- Pushforward formula for finite-type `PMF.toOuterMeasure`. -/
public theorem toOuterMeasure_map_toReal {α β : Type*} [Finite α] [Finite β]
    (μ : PMF α) (f : α → β) (s : Set β) :
    ((μ.map f).toOuterMeasure s).toReal = (μ.toOuterMeasure (f ⁻¹' s)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.sum_map_mul]
  rfl

/-- Law of total probability for `PMF.bind` on finite types. -/
public theorem toOuterMeasure_bind_toReal {α β : Type*} [Fintype α] [Finite β]
    (μ : PMF α) (κ : α → PMF β) (s : Set β) :
    ((μ.bind κ).toOuterMeasure s).toReal =
      ∑ a : α, (μ a).toReal * ((κ a).toOuterMeasure s).toReal := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]

/-- Finite union bound for `PMF.toOuterMeasure` on finite types. -/
public theorem toOuterMeasure_iUnion_toReal_le_sum {α ι : Type*} [Finite α] [Fintype ι]
    (μ : PMF α) (s : ι → Set α) :
    (μ.toOuterMeasure (⋃ i, s i)).toReal ≤ ∑ i : ι, (μ.toOuterMeasure (s i)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hrhs : ∑ i : ι, (μ.toOuterMeasure (s i)).toReal =
      ∑ a : α, ∑ i : ι, if a ∈ s i then (μ a).toReal else 0 := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs with ha
  · rcases Set.mem_iUnion.mp ha with ⟨i₀, hi₀⟩
    have hle : (if a ∈ s i₀ then (μ a).toReal else 0) ≤
        ∑ i : ι, (if a ∈ s i then (μ a).toReal else 0) :=
      Finset.single_le_sum (f := fun i ↦ if a ∈ s i then (μ a).toReal else 0)
        (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀)
    simpa [hi₀] using hle
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

/-- Product probability of a coordinatewise universal event under `Cslib.Probability.PMF.pi`. -/
public theorem toOuterMeasure_pi_forall_toReal {α : Type*} [Finite α]
    (μ : PMF α) (m : ℕ) (P : α → Prop) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).toOuterMeasure
        {xs : Fin m → α | ∀ i, P (xs i)}).toReal =
      ((μ.toOuterMeasure {x | P x}).toReal) ^ m := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  induction m with
  | zero =>
    rw [pow_zero, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp [Cslib.Probability.PMF.pi_apply]
  | succ m ih =>
    rw [Cslib.Probability.PMF.pi_fin_succ, toOuterMeasure_bind_toReal]
    have hinner : ∀ first : α,
        (((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).map (Fin.cons first)).toOuterMeasure
            {xs : Fin (m + 1) → α | ∀ i, P (xs i)}).toReal =
          if P first then ((μ.toOuterMeasure {x | P x}).toReal) ^ m else 0 := by
      intro first
      rw [toOuterMeasure_map_toReal]
      by_cases hf : P first
      · simp only [hf, ↓reduceIte]
        have hset : (Fin.cons first ⁻¹' {xs : Fin (m + 1) → α | ∀ i, P (xs i)}) =
            {xs : Fin m → α | ∀ i, P (xs i)} := by
          ext xs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ, hf, true_and]
        rw [hset, ih]
      · simp only [hf, ↓reduceIte]
        have hset : (Fin.cons first ⁻¹' {xs : Fin (m + 1) → α | ∀ i, P (xs i)}) = ∅ := by
          ext xs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hall
          exact hf (by simpa using hall 0)
        rw [hset]
        simp
    simp_rw [hinner]
    rw [pow_succ', Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring

/-- Exact binomial PMF law for the number of successes among `m` i.i.d. trials. -/
public theorem toOuterMeasure_pi_count_eq_toReal {α : Type*} [Finite α]
    (μ : PMF α) (m k : ℕ) (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).toOuterMeasure
        {xs : Fin m → α | (Finset.univ.filter fun i ↦ P (xs i)).card = k}).toReal =
      binomPmf m ((μ.toOuterMeasure {x | P x}).toReal) k := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  induction m generalizing k with
  | zero =>
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    cases k with
    | zero => simp [Cslib.Probability.PMF.pi_apply, binomPmf]
    | succ k => simp [binomPmf]
  | succ m ih =>
    rw [Cslib.Probability.PMF.pi_fin_succ, toOuterMeasure_bind_toReal]
    have hcard_cons : ∀ (first : α) (rest : Fin m → α),
        (Finset.univ.filter fun i : Fin (m + 1) ↦
            P (Fin.cons (α := fun _ ↦ α) first rest i)).card =
          (if P first then 1 else 0) +
            (Finset.univ.filter fun i : Fin m ↦ P (rest i)).card := by
      intro first rest
      rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, Finset.card_filter]
    have hcompl : (μ.toOuterMeasure {x | ¬ P x}).toReal =
        1 - (μ.toOuterMeasure {x | P x}).toReal := by
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ {x | P x}
      change (μ.toOuterMeasure {x | P x}).toReal + (μ.toOuterMeasure {x | ¬ P x}).toReal = 1 at h
      linarith
    cases k with
    | zero =>
      have hinner : ∀ first : α,
          (((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).map (Fin.cons first)).toOuterMeasure
              {xs : Fin (m + 1) → α |
                (Finset.univ.filter fun i ↦ P (xs i)).card = 0}).toReal =
            if ¬ P first then binomPmf m ((μ.toOuterMeasure {x | P x}).toReal) 0 else 0 := by
        intro first
        rw [toOuterMeasure_map_toReal]
        by_cases hf : P first
        · simp only [hf, not_true_eq_false, ↓reduceIte]
          have hset : (Fin.cons first ⁻¹' {xs : Fin (m + 1) → α |
              (Finset.univ.filter fun i ↦ P (xs i)).card = 0}) = ∅ := by
            ext rest
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcard_cons, hf, ↓reduceIte,
              Set.mem_empty_iff_false, iff_false]
            omega
          rw [hset]
          simp
        · simp only [hf, not_false_eq_true, ↓reduceIte]
          have hset : (Fin.cons first ⁻¹' {xs : Fin (m + 1) → α |
              (Finset.univ.filter fun i ↦ P (xs i)).card = 0}) =
              {rest : Fin m → α | (Finset.univ.filter fun i ↦ P (rest i)).card = 0} := by
            ext rest
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcard_cons, hf, ↓reduceIte, zero_add]
          rw [hset, ih 0]
      simp_rw [hinner]
      have hsum : ∑ a : α, (μ a).toReal *
          (if ¬ P a then binomPmf m (μ.toOuterMeasure {x | P x}).toReal 0 else 0) =
          (μ.toOuterMeasure {x | ¬ P x}).toReal *
            binomPmf m (μ.toOuterMeasure {x | P x}).toReal 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite μ {x | ¬ P x}, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
      rw [hsum, hcompl]
      simp [binomPmf, pow_succ]
      ring
    | succ j =>
      have hinner : ∀ first : α,
          (((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).map (Fin.cons first)).toOuterMeasure
              {xs : Fin (m + 1) → α |
                (Finset.univ.filter fun i ↦ P (xs i)).card = j + 1}).toReal =
            if P first then binomPmf m ((μ.toOuterMeasure {x | P x}).toReal) j
            else binomPmf m ((μ.toOuterMeasure {x | P x}).toReal) (j + 1) := by
        intro first
        rw [toOuterMeasure_map_toReal]
        by_cases hf : P first
        · simp only [hf, ↓reduceIte]
          have hset : (Fin.cons first ⁻¹' {xs : Fin (m + 1) → α |
              (Finset.univ.filter fun i ↦ P (xs i)).card = j + 1}) =
              {rest : Fin m → α | (Finset.univ.filter fun i ↦ P (rest i)).card = j} := by
            ext rest
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcard_cons, hf, ↓reduceIte]
            omega
          rw [hset, ih j]
        · simp only [hf, ↓reduceIte]
          have hset : (Fin.cons first ⁻¹' {xs : Fin (m + 1) → α |
              (Finset.univ.filter fun i ↦ P (xs i)).card = j + 1}) =
              {rest : Fin m → α | (Finset.univ.filter fun i ↦ P (rest i)).card = j + 1} := by
            ext rest
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcard_cons, hf, ↓reduceIte, zero_add]
          rw [hset, ih (j + 1)]
      simp_rw [hinner]
      have hsplit : ∑ a : α, (μ a).toReal *
          (if P a then binomPmf m (μ.toOuterMeasure {x | P x}).toReal j
            else binomPmf m (μ.toOuterMeasure {x | P x}).toReal (j + 1)) =
          (μ.toOuterMeasure {x | P x}).toReal * binomPmf m (μ.toOuterMeasure {x | P x}).toReal j +
            (μ.toOuterMeasure {x | ¬ P x}).toReal *
              binomPmf m (μ.toOuterMeasure {x | P x}).toReal (j + 1) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
          Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
      rw [hsplit, hcompl, ← binomPmf_succ]

/-- Exact binomial lower-tail CDF law for `< T` successes among `m` i.i.d. trials. -/
public theorem toOuterMeasure_pi_count_lt_toReal {α : Type*} [Finite α]
    (μ : PMF α) (m T : ℕ) (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).toOuterMeasure
        {xs : Fin m → α | (Finset.univ.filter fun i ↦ P (xs i)).card < T}).toReal =
      binomCdf ((T : ℤ) - 1) m ((μ.toOuterMeasure {x | P x}).toReal) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  cases T with
  | zero =>
    have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
    rw [binomCdf_of_neg hneg]
    have hempty : {xs : Fin m → α | (Finset.univ.filter fun i ↦ P (xs i)).card < 0} = ∅ := by
      ext xs; simp
    rw [hempty]
    simp
  | succ T =>
    have hnn : (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) - 1 := by omega
    rw [binomCdf_of_nonneg hnn]
    have htoNat : (((T + 1 : ℕ) : ℤ) - 1).toNat = T := by omega
    rw [htoNat]
    simp_rw [← toOuterMeasure_pi_count_eq_toReal μ m _ P]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    by_cases hlt : (Finset.univ.filter fun i ↦ P (xs i)).card < T + 1
    · simp only [Set.mem_ofPred_eq, hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ((Finset.univ.filter fun i ↦ P (xs i)).card)]
      · simp
      · intro k _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hlt)).elim
    · simp only [Set.mem_ofPred_eq, hlt, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hne : (Finset.univ.filter fun i ↦ P (xs i)).card ≠ k := by omega
      simp [hne]

/-- Exact binomial upper-tail law for `≥ T` successes among `m` i.i.d. trials. -/
public theorem toOuterMeasure_pi_count_ge_toReal {α : Type*} [Finite α]
    (μ : PMF α) (m T : ℕ) (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ)).toOuterMeasure
        {xs : Fin m → α | T ≤ (Finset.univ.filter fun i ↦ P (xs i)).card}).toReal =
      1 - binomCdf ((T : ℤ) - 1) m ((μ.toOuterMeasure {x | P x}).toReal) := by
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μ))
    {xs : Fin m → α | (Finset.univ.filter fun i ↦ P (xs i)).card < T}
  have hset : ({xs : Fin m → α | (Finset.univ.filter fun i ↦ P (xs i)).card < T})ᶜ =
      {xs : Fin m → α | T ≤ (Finset.univ.filter fun i ↦ P (xs i)).card} := by
    ext xs
    simp
  rw [hset, toOuterMeasure_pi_count_lt_toReal] at hcompl
  linarith

private theorem pi_map_comp_inj {α I J : Type*} [Finite α] [Fintype I] [Fintype J]
    (μ : PMF α) (ι : J → I) (hι : Function.Injective ι) :
    (Cslib.Probability.PMF.pi (fun _ : I ↦ μ)).map (fun xs j ↦ xs (ι j)) =
      Cslib.Probability.PMF.pi (fun _ : J ↦ μ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext y
  let K := {i : I // i ∉ Set.range ι}
  let e : I ≃ J ⊕ K :=
    { toFun := fun i ↦
        if h : i ∈ Set.range ι then Sum.inl (Classical.choose h) else Sum.inr ⟨i, h⟩
      invFun := fun s ↦ Sum.elim ι Subtype.val s
      left_inv := fun i ↦ by
        dsimp only
        split_ifs with h
        · exact Classical.choose_spec h
        · rfl
      right_inv := fun s ↦ by
        cases s with
        | inl j =>
          have hmem : ι j ∈ Set.range ι := ⟨j, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte]
          congr 1
          exact hι (Classical.choose_spec hmem)
        | inr k =>
          simp only [Sum.elim_inr, k.2, ↓reduceDIte]
          rfl }
  let eFun : (I → α) ≃ (J → α) × (K → α) :=
    (Equiv.arrowCongr e (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J K α)
  rw [PMF.map_apply, tsum_fintype]
  refine (Fintype.sum_equiv eFun _
    (fun p : (J → α) × (K → α) ↦
      if y = p.1 then
        Cslib.Probability.PMF.pi (fun _ : J ↦ μ) p.1 *
          Cslib.Probability.PMF.pi (fun _ : K ↦ μ) p.2
      else 0) fun xs ↦ ?_).trans ?_
  · have h1 : (eFun xs).1 = fun j ↦ xs (ι j) := by
      ext j
      simp [eFun, e]
    have h2 : Cslib.Probability.PMF.pi (fun _ : I ↦ μ) xs =
        Cslib.Probability.PMF.pi (fun _ : J ↦ μ) (eFun xs).1 *
          Cslib.Probability.PMF.pi (fun _ : K ↦ μ) (eFun xs).2 := by
      simp only [Cslib.Probability.PMF.pi_apply]
      have hprod : (∏ s : J ⊕ K, μ (xs (e.symm s))) =
          (∏ j : J, μ (xs (e.symm (Sum.inl j)))) * (∏ k : K, μ (xs (e.symm (Sum.inr k)))) :=
        Fintype.prod_sum_type fun s : J ⊕ K ↦ μ (xs (e.symm s))
      have heq : (∏ i : I, μ (xs i)) = ∏ s : J ⊕ K, μ (xs (e.symm s)) :=
        Fintype.prod_equiv e _ _ fun i ↦ by simp
      rw [heq, hprod]
      rfl
    rw [h2, h1]
    split_ifs <;> rfl
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, ← Finset.mul_sum]
      have htot : ∑ z : K → α, Cslib.Probability.PMF.pi (fun _ : K ↦ μ) z = 1 :=
        (tsum_fintype _).symm.trans (Cslib.Probability.PMF.pi (fun _ : K ↦ μ)).tsum_coe
      rw [htot, mul_one]
    · intro y' _ hne
      exact Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm hne]
    · intro hnot
      exact (hnot (Finset.mem_univ y)).elim

/-- Partition of `M` samples into `⌊M / M₀⌋` disjoint consecutive blocks of size `M₀`
(Algorithms 2 and 4, `main.tex:386-389, 484-487`). -/
@[nolint defsWithUnderscore]
public def extractBlocks {α : Type*} (M M₀ : ℕ) (xs : Fin M → α) :
    Fin (M / M₀) → Fin M₀ → α :=
  fun j t ↦ xs ⟨j.1 * M₀ + t.1, by
    have hj : j.1 + 1 ≤ M / M₀ := j.2
    have ht : t.1 < M₀ := t.2
    have hmul : (j.1 + 1) * M₀ ≤ (M / M₀) * M₀ := Nat.mul_le_mul_right M₀ hj
    have hdiv : (M / M₀) * M₀ ≤ M := Nat.div_mul_le_self M M₀
    nlinarith⟩

/-- Action of `extractBlocks` on block index `j` and offset `t`. -/
public theorem extractBlocks_apply {α : Type*} (M M₀ : ℕ) (xs : Fin M → α)
    (j : Fin (M / M₀)) (t : Fin M₀) :
    extractBlocks M M₀ xs j t = xs ⟨j.1 * M₀ + t.1, by
      have hj : j.1 + 1 ≤ M / M₀ := j.2
      have ht : t.1 < M₀ := t.2
      have hmul : (j.1 + 1) * M₀ ≤ (M / M₀) * M₀ := Nat.mul_le_mul_right M₀ hj
      have hdiv : (M / M₀) * M₀ ≤ M := Nat.div_mul_le_self M M₀
      nlinarith⟩ := by
  rfl

/-- Pushforward of `M` i.i.d. samples under `extractBlocks M M₀` yields `⌊M / M₀⌋` i.i.d. blocks. -/
public theorem pi_map_extractBlocks {α : Type*} [Finite α] (μ : PMF α) (M M₀ : ℕ) :
    (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ μ)).map (extractBlocks M M₀) =
      Cslib.Probability.PMF.pi (fun _ : Fin (M / M₀) ↦
        Cslib.Probability.PMF.pi (fun _ : Fin M₀ ↦ μ)) := by
  let ι : Fin (M / M₀) × Fin M₀ → Fin M := fun p ↦
    ⟨p.1.1 * M₀ + p.2.1, by
      have hj : p.1.1 + 1 ≤ M / M₀ := p.1.2
      have ht : p.2.1 < M₀ := p.2.2
      have hmul : (p.1.1 + 1) * M₀ ≤ (M / M₀) * M₀ := Nat.mul_le_mul_right M₀ hj
      have hdiv : (M / M₀) * M₀ ≤ M := Nat.div_mul_le_self M M₀
      nlinarith⟩
  have hι : Function.Injective ι := by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
    have hv : j₁.1 * M₀ + t₁.1 = j₂.1 * M₀ + t₂.1 := congrArg Fin.val h
    have ht1 : t₁.1 < M₀ := t₁.2
    have ht2 : t₂.1 < M₀ := t₂.2
    have hj : j₁.1 = j₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j₁.1 + 1) * M₀ ≤ j₂.1 * M₀ := Nat.mul_le_mul_right M₀ hlt
        nlinarith
      · have : (j₂.1 + 1) * M₀ ≤ j₁.1 * M₀ := Nat.mul_le_mul_right M₀ hgt
        nlinarith
    have ht : t₁.1 = t₂.1 := by nlinarith
    exact Prod.ext (Fin.ext hj) (Fin.ext ht)
  have hcomp : extractBlocks M M₀ =
      (Equiv.curry (Fin (M / M₀)) (Fin M₀) α) ∘ (fun (xs : Fin M → α) p ↦ xs (ι p)) := rfl
  rw [hcomp, ← PMF.map_comp, pi_map_comp_inj μ ι hι]
  ext B
  rw [Cslib.Probability.PMF.map_equiv_apply]
  simp only [Cslib.Probability.PMF.pi_apply, Fintype.prod_prod_type]
  rfl


end Papers.arxiv_2607_01340
