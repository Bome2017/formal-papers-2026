module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.ChainDefs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Weight Markov Chain $P$, Multi-Step Lumpability, and Canonical Path Laws

This module develops the lumped Hamming-weight Markov chain $P$ (Algorithm 2), multi-step
lumpability from the string chain $Q_0$ to $P$, and the
canonical `TauCeti` / `Mathlib` `ProbabilityTheory.Kernel` and
`TauCeti.Probability.markovChainLaw` lifts from Section 3 of Emile Anand, Elia Gorokhovsky,
Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with
Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.canonicalWeightString`,
  `Papers.arxiv_2608_18536.exists_perm_of_bitStringWeight_eq`,
  `Papers.arxiv_2608_18536.weightChainKernel`,
  `Papers.arxiv_2608_18536.sum_stringChainKernel_eq_weightChainKernel`: one-step weight chain
  $P$ and lumpability.
* `Papers.arxiv_2608_18536.stringChainStepProb`,
  `Papers.arxiv_2608_18536.weightChainStepProb`,
  `Papers.arxiv_2608_18536.sum_stringChainStepProb_eq_weightChainStepProb`,
  `Papers.arxiv_2608_18536.weightChainIntervalProb`,
  `Papers.arxiv_2608_18536.weightChainLeProb`: multi-step transition probabilities and
  lumpability.
* `Papers.arxiv_2608_18536.stringChainMarkovKernel`,
  `Papers.arxiv_2608_18536.weightChainMarkovKernel`,
  `Papers.arxiv_2608_18536.stringChainPathLaw`,
  `Papers.arxiv_2608_18536.weightChainPathLaw`,
  `Papers.arxiv_2608_18536.stringChainPathLaw_map_bitStringWeightFin`: canonical
  `ProbabilityTheory` Markov kernels, path laws, and path-law lumpability via
  `Measure.markovChainLaw_map_comp`.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 3 (`\label{sec:markov-chain}`, lines 632–645): Algorithm 2 (`\label{permutation_M2}`,
    `weightChainKernel`, `weightChainStepProb`, `weightChainIntervalProb`, `weightChainLeProb`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Weight Chain $P$, Multi-Step Probabilities, and Lumpability -/

/-- Canonical binary string of length $n$ and weight $\min(w, n)$. -/
def canonicalWeightString (n w : ℕ) : Fin n → Bool := fun i ↦ decide (i.1 < w)

/-- Unfolding lemma for `canonicalWeightString`. -/
lemma canonicalWeightString_def (n w : ℕ) (i : Fin n) :
    canonicalWeightString n w i = decide (i.1 < w) := rfl

/-- The canonical binary string of weight $0$ is the all-false string. -/
@[simp, grind =] lemma canonicalWeightString_zero (n : ℕ) :
    canonicalWeightString n 0 = fun _ ↦ false := by ext i; simp [canonicalWeightString_def]

/-- The canonical binary string of weight $n$ is the all-true string. -/
@[simp, grind =] lemma canonicalWeightString_self (n : ℕ) :
    canonicalWeightString n n = fun _ ↦ true := by ext ⟨i, hi⟩; simp [canonicalWeightString_def, hi]

/-- `canonicalWeightString n w` has Hamming weight $w$ when $w \le n$. -/
@[simp, grind =]
lemma bitStringWeight_canonicalWeightString {n w : ℕ} (hw : w ≤ n) :
    bitStringWeight (canonicalWeightString n w) = w := by
  rw [bitStringWeight_def]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ canonicalWeightString n w i = true)).card =
      Fintype.card {i : Fin n // i.1 < w} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i : Fin n ↦ by
      simp [canonicalWeightString_def])
  rw [hcard]
  exact (Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ (⟨i.1, hi⟩ : Fin w)
      invFun := fun ⟨j, hj⟩ ↦ ⟨⟨j, lt_of_lt_of_le hj hw⟩, hj⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }).trans (Fintype.card_fin w)

/-- Two binary strings of the same Hamming weight differ by a coordinate permutation. -/
lemma exists_perm_of_bitStringWeight_eq {n : ℕ} {y₁ y₂ : Fin n → Bool}
    (hw : bitStringWeight y₁ = bitStringWeight y₂) :
    ∃ τ : Equiv.Perm (Fin n), y₁ = y₂ ∘ τ := by
  let p₁ : Fin n → Prop := fun i ↦ y₁ i = true
  let p₂ : Fin n → Prop := fun i ↦ y₂ i = true
  have hcard₁ : Fintype.card {i : Fin n // p₁ i} = Fintype.card {i : Fin n // p₂ i} := by
    simpa [p₁, p₂, bitStringWeight_def, Fintype.card_subtype] using hw
  have hcard₂ : Fintype.card {i : Fin n // ¬p₁ i} = Fintype.card {i : Fin n // ¬p₂ i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard₁]
  let e₁ := Fintype.equivOfCardEq hcard₁; let e₂ := Fintype.equivOfCardEq hcard₂
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl p₁).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p₂))
  refine ⟨τ, ?_⟩; ext i
  by_cases hi : p₁ i
  · have hτ : τ i = (e₁ ⟨i, hi⟩).1 := by simp [τ, Equiv.sumCompl_symm_apply_of_pos hi]
    have h₂ : y₂ (τ i) = true := hτ ▸ (e₁ ⟨i, hi⟩).2
    rw [Function.comp_apply, hi, h₂]
  · have hτ : τ i = (e₂ ⟨i, hi⟩).1 := by simp [τ, Equiv.sumCompl_symm_apply_of_neg hi]
    have h₂ : y₂ (τ i) = false := Bool.eq_false_iff.mpr (hτ ▸ (e₂ ⟨i, hi⟩).2)
    rw [Function.comp_apply, Bool.eq_false_iff.mpr hi, h₂]

/-- Every binary string $y$ is a coordinate permutation of `canonicalWeightString n (w(y))`. -/
lemma exists_perm_canonicalWeightString {n : ℕ} (y : Fin n → Bool) :
    ∃ τ : Equiv.Perm (Fin n), y = canonicalWeightString n (bitStringWeight y) ∘ τ :=
  exists_perm_of_bitStringWeight_eq
    (bitStringWeight_canonicalWeightString (bitStringWeight_le y)).symm

/-- One-step transition matrix $P(w, \ell)$ of the weight Markov chain (Algorithm 2). -/
noncomputable def weightChainKernel (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (w ℓ : ℕ) : ℝ :=
  if w ≤ n then
    ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
      stringChainKernel K (canonicalWeightString n w) z
  else 0

/-- Unfolding lemma for `weightChainKernel`. -/
lemma weightChainKernel_def (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (w ℓ : ℕ) :
    weightChainKernel n K w ℓ =
      if w ≤ n then
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
          stringChainKernel K (canonicalWeightString n w) z
      else 0 := rfl

/-- One-step lumpability: summing $Q_0(y, z)$ over $w(z) = \ell$ equals $P(w(y), \ell)$. -/
theorem sum_stringChainKernel_eq_weightChainKernel {n : ℕ}
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (y : Fin n → Bool) (ℓ : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
      stringChainKernel K y z) =
    weightChainKernel n K (bitStringWeight y) ℓ := by
  obtain ⟨τ, hτ⟩ := exists_perm_canonicalWeightString y
  have hle : bitStringWeight y ≤ n := bitStringWeight_le y
  rw [weightChainKernel_def]; simp only [hle, ↓reduceIte]
  refine Finset.sum_bij (fun z _ ↦ z ∘ τ.symm) ?_ ?_ ?_ ?_
  · intro z hz; rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, by rw [bitStringWeight_comp_perm, hz.2]⟩
  · intro z₁ _ z₂ _ h; ext i; simpa [Function.comp_apply] using congrFun h (τ i)
  · intro z hz; rw [Finset.mem_filter] at hz
    refine ⟨z ∘ τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext i; simp⟩
    rw [bitStringWeight_comp_perm, hz.2]
  · intro z _; have hz : (z ∘ τ.symm) ∘ τ = z := by ext i; simp
    rw [← stringChainKernel_comp_perm K τ (canonicalWeightString n (bitStringWeight y))
      (z ∘ τ.symm), ← hτ, hz]

/-- Symmetrizing the two-bit kernel $K$ leaves the weight chain kernel $P$ unchanged. -/
@[simp, grind =]
lemma weightChainKernel_symmetrizeTwoBitKernel (n : ℕ)
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (w ℓ : ℕ) :
    weightChainKernel n (symmetrizeTwoBitKernel K) w ℓ = weightChainKernel n K w ℓ := by
  simp [weightChainKernel_def]

/-- $t$-step transition probability $Q_0^t(y, z)$ of the string Markov chain. -/
noncomputable def stringChainStepProb {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ) :
    ℕ → (Fin n → Bool) → (Fin n → Bool) → ℝ
  | 0, y, z => if y = z then 1 else 0
  | t + 1, y, z => ∑ u : Fin n → Bool, stringChainStepProb K t y u * stringChainKernel K u z

/-- Zero-step transition probability $Q_0^0(y, z) = \mathbf{1}_{y = z}$. -/
@[simp, grind =]
lemma stringChainStepProb_zero {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (y z : Fin n → Bool) : stringChainStepProb K 0 y z = if y = z then 1 else 0 := rfl

/-- Chapman-Kolmogorov recursion $Q_0^{t+1}(y, z) = \sum_u Q_0^t(y, u) Q_0(u, z)$. -/
lemma stringChainStepProb_succ {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t : ℕ) (y z : Fin n → Bool) :
    stringChainStepProb K (t + 1) y z =
      ∑ u : Fin n → Bool, stringChainStepProb K t y u * stringChainKernel K u z := rfl

/-- One-step transition probability $Q_0^1(y, z) = Q_0(y, z)$. -/
@[simp, grind =]
lemma stringChainStepProb_one {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (y z : Fin n → Bool) : stringChainStepProb K 1 y z = stringChainKernel K y z := by
  simp [stringChainStepProb_succ]

/-- The $t$-step string chain transition probability is invariant under coordinate permutations. -/
@[simp, grind =]
lemma stringChainStepProb_comp_perm {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t : ℕ) (τ : Equiv.Perm (Fin n)) (y z : Fin n → Bool) :
    stringChainStepProb K t (y ∘ τ) (z ∘ τ) = stringChainStepProb K t y z := by
  induction t generalizing y z with
  | zero =>
    simp only [stringChainStepProb_zero]
    have heq : (y ∘ τ = z ∘ τ) ↔ (y = z) :=
      ⟨fun h ↦ by ext i; simpa using congrFun h (τ.symm i), fun h ↦ by rw [h]⟩
    simp [heq]
  | succ t ih =>
    rw [stringChainStepProb_succ, stringChainStepProb_succ]
    rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl Bool))
      (fun u ↦ stringChainStepProb K t (y ∘ τ) u * stringChainKernel K u (z ∘ τ))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu : Equiv.arrowCongr τ.symm (Equiv.refl Bool) u = u ∘ τ := rfl
    rw [hu, ih, stringChainKernel_comp_perm]

/-- Chapman-Kolmogorov semigroup identity $Q_0^{t_1 + t_2} = Q_0^{t_1} Q_0^{t_2}$. -/
lemma stringChainStepProb_add {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t₁ t₂ : ℕ) (y z : Fin n → Bool) :
    stringChainStepProb K (t₁ + t₂) y z =
      ∑ u : Fin n → Bool, stringChainStepProb K t₁ y u * stringChainStepProb K t₂ u z := by
  induction t₂ generalizing z with
  | zero => simp
  | succ t₂ ih =>
    rw [← Nat.add_assoc, stringChainStepProb_succ]
    simp_rw [ih, Finset.sum_mul, stringChainStepProb_succ, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Symmetrizing the two-bit kernel $K$ leaves $Q_0^t$ unchanged. -/
@[simp, grind =]
lemma stringChainStepProb_symmetrizeTwoBitKernel {n : ℕ}
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (t : ℕ) (y z : Fin n → Bool) :
    stringChainStepProb (symmetrizeTwoBitKernel K) t y z = stringChainStepProb K t y z := by
  induction t generalizing y z with
  | zero => rfl
  | succ t ih => simp [stringChainStepProb_succ, ih]

/-- $t$-step transition probability $P^t(w, \ell)$ of the weight Markov chain (Section 3,
line 644). -/
noncomputable def weightChainStepProb (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ) :
    ℕ → ℕ → ℕ → ℝ
  | 0, w, ℓ => if w = ℓ then 1 else 0
  | t + 1, w, ℓ =>
      ∑ u ∈ Finset.range (n + 1), weightChainStepProb n K t w u * weightChainKernel n K u ℓ

/-- Zero-step transition probability $P^0(w, \ell) = \mathbf{1}_{w = \ell}$. -/
@[simp, grind =]
lemma weightChainStepProb_zero (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (w ℓ : ℕ) : weightChainStepProb n K 0 w ℓ = if w = ℓ then 1 else 0 := rfl

/-- Chapman-Kolmogorov recursion $P^{t+1}(w, \ell) = \sum_{u=0}^n P^t(w, u) P(u, \ell)$. -/
lemma weightChainStepProb_succ (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t w ℓ : ℕ) :
    weightChainStepProb n K (t + 1) w ℓ =
      ∑ u ∈ Finset.range (n + 1), weightChainStepProb n K t w u * weightChainKernel n K u ℓ := rfl

/-- One-step transition probability $P^1(w, \ell) = P(w, \ell)$ for $w \le n$. -/
@[simp, grind =]
lemma weightChainStepProb_one {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    {w : ℕ} (hw : w ≤ n) (ℓ : ℕ) :
    weightChainStepProb n K 1 w ℓ = weightChainKernel n K w ℓ := by
  rw [weightChainStepProb_succ]; simp [Finset.mem_range, Nat.lt_succ_of_le hw]

/-- Multi-step lumpability: summing $Q_0^t(y, z)$ over $w(z) = \ell$ equals $P^t(w(y), \ell)$. -/
theorem sum_stringChainStepProb_eq_weightChainStepProb {n : ℕ}
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (t : ℕ) (y : Fin n → Bool) (ℓ : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
      stringChainStepProb K t y z) =
    weightChainStepProb n K t (bitStringWeight y) ℓ := by
  induction t generalizing y ℓ with
  | zero =>
    simp only [stringChainStepProb_zero, weightChainStepProb_zero]
    by_cases h : bitStringWeight y = ℓ
    · subst h; rw [Finset.sum_ite_eq]; simp
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hne : y ≠ z := fun hyz ↦ h (hyz ▸ (Finset.mem_filter.mp hz).2)
      simp [hne]
  | succ t ih =>
    simp_rw [stringChainStepProb_succ]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stringChainKernel_eq_weightChainKernel]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n → Bool))) (t := Finset.range (n + 1))
      (g := bitStringWeight)
      (fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitStringWeight_le u))),
      weightChainStepProb_succ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    calc
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ bitStringWeight x = u),
          stringChainStepProb K t y x * weightChainKernel n K (bitStringWeight x) ℓ)
          = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ bitStringWeight x = u),
              stringChainStepProb K t y x * weightChainKernel n K u ℓ :=
            Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      _ = weightChainStepProb n K t (bitStringWeight y) u * weightChainKernel n K u ℓ := by
            rw [← Finset.sum_mul, ih]

/-- Probability $P^t(w, [k_1, k_2]) = \sum_{\ell = k_1}^{k_2} P^t(w, \ell)$. -/
noncomputable def weightChainIntervalProb (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t w k₁ k₂ : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc k₁ k₂, weightChainStepProb n K t w ℓ

/-- Unfolding lemma for `weightChainIntervalProb`. -/
lemma weightChainIntervalProb_def (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t w k₁ k₂ : ℕ) :
    weightChainIntervalProb n K t w k₁ k₂ =
      ∑ ℓ ∈ Finset.Icc k₁ k₂, weightChainStepProb n K t w ℓ := rfl

/-- Probability $P^t(w, \le d) = P^t(w, [1, d])$ (Section 3, Theorem 3.4, line 750). -/
noncomputable def weightChainLeProb (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t w d : ℕ) : ℝ :=
  weightChainIntervalProb n K t w 1 d

/-- Unfolding lemma for `weightChainLeProb`. -/
lemma weightChainLeProb_def (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (t w d : ℕ) :
    weightChainLeProb n K t w d = weightChainIntervalProb n K t w 1 d := rfl

/-! ### 2. Stochasticity and Canonical `TauCeti` Markov Kernel / Path Law Lifts -/

/-- Non-negativity of the conditional string transition probability under an ordered matching. -/
lemma stringChainCondProb_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (σ : Equiv.Perm (Fin n)) (y z : Fin n → Bool) :
    0 ≤ stringChainCondProb K σ y z :=
  Finset.prod_nonneg fun _ _ ↦ hK.nonneg _ _

/-- Non-negativity of the string chain transition kernel $Q_0(y, z)$. -/
lemma stringChainKernel_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (y z : Fin n → Bool) :
    0 ≤ stringChainKernel K y z :=
  div_nonneg (Finset.sum_nonneg fun σ _ ↦ stringChainCondProb_nonneg hK σ y z) (by positivity)

/-- Non-negativity of the $t$-step string chain transition probability $Q_0^t(y, z)$. -/
lemma stringChainStepProb_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (t : ℕ) (y z : Fin n → Bool) :
    0 ≤ stringChainStepProb K t y z := by
  induction t generalizing y z with
  | zero => rw [stringChainStepProb_zero]; split_ifs <;> norm_num
  | succ t ih =>
    rw [stringChainStepProb_succ]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih y u) (stringChainKernel_nonneg hK u z)

/-- Non-negativity of the weight chain transition kernel $P(w, \ell)$. -/
lemma weightChainKernel_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (w ℓ : ℕ) : 0 ≤ weightChainKernel n K w ℓ := by
  rw [weightChainKernel_def]
  split_ifs <;> [exact Finset.sum_nonneg fun z _ ↦ stringChainKernel_nonneg hK _ z; exact le_rfl]

/-- Non-negativity of the $t$-step weight chain transition probability $P^t(w, \ell)$. -/
lemma weightChainStepProb_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (t w ℓ : ℕ) : 0 ≤ weightChainStepProb n K t w ℓ := by
  induction t generalizing w ℓ with
  | zero => rw [weightChainStepProb_zero]; split_ifs <;> norm_num
  | succ t ih =>
    rw [weightChainStepProb_succ]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih w u) (weightChainKernel_nonneg hK u ℓ)

/-- Row-stochasticity of the conditional string transition probability under an ordered matching. -/
lemma sum_stringChainCondProb {n : ℕ} (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (σ : Equiv.Perm (Fin n)) (y : Fin n → Bool) :
    ∑ z : Fin n → Bool, stringChainCondProb K σ y z = 1 := by
  rw [← Equiv.sum_comp (stringToPairsEquiv hn σ).symm (fun z ↦ stringChainCondProb K σ y z)]
  have hrew : ∀ q : Fin (n / 2) → Bool × Bool,
      stringChainCondProb K σ y ((stringToPairsEquiv hn σ).symm q) =
        ∏ k : Fin (n / 2), K (stringToPairsEquiv hn σ y k) (q k) := fun q ↦ by
    rw [stringChainCondProb_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact congrArg (K (stringToPairsEquiv hn σ y k))
      (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) k)
  simp_rw [hrew, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun k _ ↦ hK.row_sum _

/-- Row-stochasticity of the string chain transition kernel $Q_0$. -/
lemma sum_stringChainKernel {n : ℕ} (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (y : Fin n → Bool) :
    ∑ z : Fin n → Bool, stringChainKernel K y z = 1 := by
  simp_rw [stringChainKernel_def, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]; simp_rw [sum_stringChainCondProb hn hK]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Row-stochasticity of the weight chain transition kernel $P$ over $\{0, \dots, n\}$. -/
lemma sum_weightChainKernel {n : ℕ} (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) {w : ℕ} (hw : w ≤ n) :
    ∑ ℓ ∈ Finset.range (n + 1), weightChainKernel n K w ℓ = 1 := by
  have hrew : ∀ ℓ ∈ Finset.range (n + 1),
      weightChainKernel n K w ℓ =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
          stringChainKernel K (canonicalWeightString n w) z := fun ℓ _ ↦ by
    simp [weightChainKernel_def, hw]
  rw [Finset.sum_congr rfl hrew, Finset.sum_fiberwise_of_maps_to
    (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitStringWeight_le z)))]
  exact sum_stringChainKernel hn hK _

/-- Weight of a binary string valued in `Fin (n + 1)`. -/
def bitStringWeightFin (n : ℕ) (y : Fin n → Bool) : Fin (n + 1) :=
  ⟨bitStringWeight y, Nat.lt_succ_of_le (bitStringWeight_le y)⟩

@[simp] lemma bitStringWeightFin_val {n : ℕ} (y : Fin n → Bool) :
    (bitStringWeightFin n y).1 = bitStringWeight y := rfl

/-- Row `PMF` of the string chain $Q_0$ at $y \in \{0, 1\}^n$. -/
noncomputable def stringChainPMF {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y : Fin n → Bool) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (stringChainKernel K y z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ stringChainKernel_nonneg hK y z,
      sum_stringChainKernel hn hK y, ENNReal.ofReal_one])

@[simp] lemma stringChainPMF_apply {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y z : Fin n → Bool) :
    stringChainPMF hn hK y z = ENNReal.ofReal (stringChainKernel K y z) := by
  simp [stringChainPMF]

/-- Canonical `ProbabilityTheory.Kernel` for the string Markov chain $Q_0$ on `Fin n → Bool`. -/
noncomputable def stringChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.ofPMF (stringChainPMF hn hK)

instance instIsMarkovKernelStringChain {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    IsMarkovKernel (stringChainMarkovKernel hn hK) := by
  rw [stringChainMarkovKernel]; infer_instance

@[simp] lemma stringChainMarkovKernel_apply_singleton {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y z : Fin n → Bool) :
    stringChainMarkovKernel hn hK y {z} = ENNReal.ofReal (stringChainKernel K y z) := by
  simp [stringChainMarkovKernel]

/-- Agreement of $t$-step kernel powers of `stringChainMarkovKernel` with `stringChainStepProb`. -/
theorem stringChainMarkovKernel_pow_apply_singleton {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (y z : Fin n → Bool) :
    (stringChainMarkovKernel hn hK ^ t) y {z} = ENNReal.ofReal (stringChainStepProb K t y z) := by
  induction t generalizing z with
  | zero =>
    rw [_root_.pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton z)]
    by_cases hyz : y = z <;> simp [hyz]
  | succ t ih =>
    rw [Kernel.pow_add_apply_singleton (stringChainMarkovKernel hn hK) t 1 y z]
    simp_rw [tsum_fintype, _root_.pow_one, ih, stringChainMarkovKernel_apply_singleton,
      stringChainStepProb_succ,
      ENNReal.ofReal_sum_of_nonneg fun u _ ↦
        mul_nonneg (stringChainStepProb_nonneg hK t y u) (stringChainKernel_nonneg hK u z)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.ofReal_mul (stringChainStepProb_nonneg hK t y u)]

/-- Row `PMF` of the weight chain $P$ on `Fin (n + 1)`. -/
noncomputable def weightChainPMF {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w : Fin (n + 1)) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun ℓ ↦ ENNReal.ofReal (weightChainKernel n K w.1 ℓ.1)) (by
    have hsum : ∑ ℓ : Fin (n + 1), weightChainKernel n K w.1 ℓ.1 =
        ∑ ℓ ∈ Finset.range (n + 1), weightChainKernel n K w.1 ℓ := Fin.sum_univ_eq_sum_range _ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ weightChainKernel_nonneg hK w.1 ℓ.1, hsum,
      sum_weightChainKernel hn hK (Nat.lt_succ_iff.mp w.2), ENNReal.ofReal_one])

@[simp] lemma weightChainPMF_apply {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w ℓ : Fin (n + 1)) :
    weightChainPMF hn hK w ℓ = ENNReal.ofReal (weightChainKernel n K w.1 ℓ.1) := by
  simp [weightChainPMF]

/-- Canonical `ProbabilityTheory.Kernel` for the weight Markov chain $P$ on `Fin (n + 1)`. -/
noncomputable def weightChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    Kernel (Fin (n + 1)) (Fin (n + 1)) :=
  Kernel.ofPMF (weightChainPMF hn hK)

instance instIsMarkovKernelWeightChain {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    IsMarkovKernel (weightChainMarkovKernel hn hK) := by
  rw [weightChainMarkovKernel]; infer_instance

@[simp] lemma weightChainMarkovKernel_apply_singleton {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w ℓ : Fin (n + 1)) :
    weightChainMarkovKernel hn hK w {ℓ} = ENNReal.ofReal (weightChainKernel n K w.1 ℓ.1) := by
  simp [weightChainMarkovKernel]

/-- Agreement of $t$-step kernel powers of `weightChainMarkovKernel` with `weightChainStepProb`. -/
theorem weightChainMarkovKernel_pow_apply_singleton {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (w ℓ : Fin (n + 1)) :
    (weightChainMarkovKernel hn hK ^ t) w {ℓ} =
      ENNReal.ofReal (weightChainStepProb n K t w.1 ℓ.1) := by
  induction t generalizing ℓ with
  | zero =>
    rw [_root_.pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton ℓ)]
    by_cases hwℓ : w = ℓ
    · subst hwℓ; simp
    · have hne : w.1 ≠ ℓ.1 := fun h ↦ hwℓ (Fin.ext h)
      simp [hwℓ, hne]
  | succ t ih =>
    rw [Kernel.pow_add_apply_singleton (weightChainMarkovKernel hn hK) t 1 w ℓ,
      weightChainStepProb_succ, ← Fin.sum_univ_eq_sum_range]
    simp_rw [tsum_fintype, _root_.pow_one, ih, weightChainMarkovKernel_apply_singleton]
    rw [ENNReal.ofReal_sum_of_nonneg fun (u : Fin (n + 1)) _ ↦
      mul_nonneg (weightChainStepProb_nonneg hK t w.1 u.1) (weightChainKernel_nonneg hK u.1 ℓ.1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.ofReal_mul (weightChainStepProb_nonneg hK t w.1 u.1)]

/-- Canonical homogeneous Markov chain path law for $Q_0$ started from $y_0 \in \{0, 1\}^n$. -/
noncomputable def stringChainPathLaw {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y₀ : Fin n → Bool) : Measure (ℕ → Fin n → Bool) :=
  markovChainLaw (Measure.dirac y₀) (stringChainMarkovKernel hn hK)

/-- Canonical homogeneous Markov chain path law for $P$ started from $w_0 \in \{0, \dots, n\}$. -/
noncomputable def weightChainPathLaw {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) : Measure (ℕ → Fin (n + 1)) :=
  markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)

/-- Definitional unfolding of `weightChainPathLaw`. -/
lemma weightChainPathLaw_def {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) :
    weightChainPathLaw hn hK w₀ =
      markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK) := rfl

instance instIsProbabilityMeasureWeightChainPathLaw {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) :
    IsProbabilityMeasure (weightChainPathLaw hn hK w₀) := by
  rw [weightChainPathLaw_def]; infer_instance

/-- Pushing forward the transition kernel of $Q_0$ along `bitStringWeightFin` yields the transition
kernel of $P$. -/
lemma stringChainMarkovKernel_map_bitStringWeightFin {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y : Fin n → Bool) :
    (stringChainMarkovKernel hn hK y).map (bitStringWeightFin n) =
      weightChainMarkovKernel hn hK (bitStringWeightFin n y) := by
  refine Measure.ext_of_singleton fun ℓ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ℓ),
    weightChainMarkovKernel_apply_singleton]
  have hpre : bitStringWeightFin n ⁻¹' ({ℓ} : Set (Fin (n + 1))) =
      (Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ.1) : Finset _) := by
    ext z; simp [Fin.ext_iff]
  rw [hpre, ← Measure.tsum_indicator_apply_singleton (stringChainMarkovKernel hn hK y) _
    (Finset.countable_toSet _).measurableSet, tsum_fintype]
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.indicator_apply,
    stringChainMarkovKernel_apply_singleton]
  rw [← Finset.sum_filter,
    ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ stringChainKernel_nonneg hK y z,
    bitStringWeightFin_val, sum_stringChainKernel_eq_weightChainKernel]

/-- **Path-law lumpability**: the Hamming-weight process $(w(Y_t))_{t \ge 0}$ under the string
chain path law $Q_0$ has the exact path law of the weight chain $P$. -/
theorem stringChainPathLaw_map_bitStringWeightFin {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y₀ : Fin n → Bool) :
    (stringChainPathLaw hn hK y₀).map (fun ω t ↦ bitStringWeightFin n (ω t)) =
      weightChainPathLaw hn hK (bitStringWeightFin n y₀) := by
  have hdirac : (Measure.dirac y₀).map (bitStringWeightFin n) =
      Measure.dirac (bitStringWeightFin n y₀) :=
    Measure.map_dirac' (measurable_of_countable _) y₀
  rw [stringChainPathLaw, weightChainPathLaw,
    Measure.markovChainLaw_map_comp (Measure.dirac y₀) (stringChainMarkovKernel hn hK)
      (weightChainMarkovKernel hn hK) (measurable_of_countable _)
      (stringChainMarkovKernel_map_bitStringWeightFin hn hK),
    hdirac]

end Papers.arxiv_2608_18536
