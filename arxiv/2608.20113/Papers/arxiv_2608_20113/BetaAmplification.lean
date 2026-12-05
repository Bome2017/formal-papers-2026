module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jędrzej Stempin, Santiago Llorens, Felix
   Huber, "Counterexamples to the fractional coloring conjecture for triply efficient shadow
   tomography", arXiv:2608.20113, https://arxiv.org/abs/2608.20113. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_20113.AntiHeptagon
public import Papers.arxiv_2608_20113.BetaNumber
public import Papers.arxiv_2608_20113.GraphInvariants
public import Papers.arxiv_2608_20113.PauliStrings

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplification Through the `β`-Number and Theorem B

This module formalizes Section 6 of `arXiv:2608.20113` unconditionally under standard Lean axioms:

* Harmonic partial sums `h_N = ∑_{k=1}^N 1/k` (`eq:part_harmonic`) and the integral bound
  `h_M ≤ 1 + log M` (`main.tex:895-897`).
* **Threshold Lemma** (`threshold_selection`, `lem:threshold-selection`, `main.tex:685-731`) and
  its unsorted finite-type corollary `threshold_selection_fintype`.
* **Theorem `thm:general-amplification`** (`theorem_general_amplification`, `eq:bound1`): for
  every finite nonempty graph `G` on `N > 0` vertices and every `m : ℕ`, there exist `n`, an
  `n`-qubit density matrix `σ_m`, and `ε_m ∈ (0, 1)` such that
  `χ_f(B_{ε_m}(σ_m)) · ε_m^2 ≥ (0.99 / (1 + m log N)) · (β(G) / α(G))^m`.
* **Theorem B** (`theorem_B`, `thm:thmB`): every finite graph `G` with `α(G) < β(G)` yields an
  explicit counterexample family refuting Conjecture 13 (`FractionalColoringConjecture`).
* Non-vacuity witness `theorem_B_witness_antiHeptagon` instantiating `theorem_B` on `antiHeptagon`.
-/

public section

namespace Papers.arxiv_2608_20113

open Matrix Finset SimpleGraph Cslib.Quantum

/-! ### 1. Harmonic Partial Sums and Logarithmic Upper Bound -/

section HarmonicSums

/-- Partial sum of the harmonic series `h_N = ∑_{k=1}^N 1 / k` (`eq:part_harmonic`). -/
noncomputable def harmonicSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)

/-- `harmonicSum 1 = 1`. -/
theorem harmonicSum_one : harmonicSum 1 = 1 := by
  simp [harmonicSum]

/-- Recurrence `h_{N + 1} = h_N + 1 / (N + 1)`. -/
theorem harmonicSum_succ (N : ℕ) :
    harmonicSum (N + 1) = harmonicSum N + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  unfold harmonicSum
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
  rw [hIcc, Finset.sum_insert hnot, add_comm]

/-- `0 < harmonicSum N` for every `1 ≤ N`. -/
theorem harmonicSum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicSum N := by
  unfold harmonicSum
  refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by norm_num⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  positivity

/-- Standard logarithmic bound `h_M ≤ 1 + log M` for all `M ≥ 1` (`main.tex:895-897`). -/
theorem harmonicSum_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    harmonicSum M ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp [harmonicSum_one]
  | succ k hk ih =>
    rw [harmonicSum_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
      have hfrac : -(1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      rw [hfrac] at hexp
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_exp, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      linarith
    linarith

/-- Power specialization `h_{N^m} ≤ 1 + m · log N` for `1 ≤ N` (`main.tex:896`). -/
theorem harmonicSum_pow_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    harmonicSum (N ^ m) ≤ 1 + (m : ℝ) * Real.log (N : ℝ) := by
  have h1 : 1 ≤ N ^ m := Nat.one_le_pow m N hN
  have hle := harmonicSum_le_one_add_log h1
  rwa [Nat.cast_pow, Real.log_pow] at hle

end HarmonicSums

/-! ### 2. Threshold Lemma (`lem:threshold-selection`) -/

section ThresholdLemma

/-- **Threshold Lemma (`lem:threshold-selection`, `main.tex:685-731`)**: for any non-increasing
sequence `y : Fin N → ℝ` of non-negative numbers not all equal to zero, there exists
`0 < t ≤ y 0` such that `t · |{i | y i ≥ t}| ≥ (1 / h_N) · ∑ i, y i`. -/
theorem threshold_selection {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ)
    (hanti : Antitone y) (hnonneg : ∀ i : Fin N, 0 ≤ y i) (hne_zero : ∃ i : Fin N, y i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ y ⟨0, hN⟩ ∧
      (1 / harmonicSum N) * (∑ i : Fin N, y i) ≤
        t * ((Finset.univ.filter fun i : Fin N ↦ t ≤ y i).card : ℝ) := by
  classical
  let g : Fin N → ℝ := fun i ↦ ((i.val + 1 : ℕ) : ℝ) * y i
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨iStar, _, hiStar_max⟩ := Finset.exists_max_image Finset.univ g hne
  let M : ℝ := g iStar
  have hM_pos : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := hne_zero
    have hi₀_pos : 0 < y i₀ := lt_of_le_of_ne (hnonneg i₀) hi₀.symm
    have hgi₀ : 0 < g i₀ := by
      dsimp only [g]
      have : (0 : ℝ) < ((i₀.val + 1 : ℕ) : ℝ) := by positivity
      exact mul_pos this hi₀_pos
    exact lt_of_lt_of_le hgi₀ (hiStar_max i₀ (Finset.mem_univ i₀))
  let t : ℝ := y iStar
  have ht_pos : 0 < t := by
    by_contra hle
    push Not at hle
    have : M ≤ 0 := by
      dsimp only [M, g]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have ht_le : t ≤ y ⟨0, hN⟩ := hanti (Nat.zero_le iStar.val)
  have hsum_le : ∑ i : Fin N, y i ≤ M * harmonicSum N := by
    have hterm (i : Fin N) : y i ≤ M * ((1 : ℝ) / ((i.val + 1 : ℕ) : ℝ)) := by
      have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
      have hle : ((i.val + 1 : ℕ) : ℝ) * y i ≤ M := hiStar_max i (Finset.mem_univ i)
      rw [mul_one_div, le_div_iff₀ hi_pos, mul_comm]
      exact hle
    have hharm : ∑ i : Fin N, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) = harmonicSum N := by
      unfold harmonicSum
      refine Finset.sum_bij (fun i _ ↦ i.val + 1) (fun i _ ↦ ?_) (fun a _ b _ h ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Icc]
        exact ⟨Nat.succ_pos _, i.isLt⟩
      · exact Fin.ext (Nat.succ.inj h)
      · simp only [Finset.mem_Icc] at hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    calc ∑ i : Fin N, y i
        ≤ ∑ i : Fin N, M * ((1 : ℝ) / ((i.val + 1 : ℕ) : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = M * ∑ i : Fin N, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = M * harmonicSum N := by rw [hharm]
  have hcard_ge : ((iStar.val + 1 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun i : Fin N ↦ t ≤ y i).card : ℝ) := by
    have hsub : Finset.univ.filter (fun i : Fin N ↦ i ≤ iStar) ⊆
        Finset.univ.filter (fun i : Fin N ↦ t ≤ y i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hanti hi
    have hcard_le : (Finset.univ.filter (fun i : Fin N ↦ i ≤ iStar)).card = iStar.val + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin N ↦ i ≤ iStar)).card =
          (Finset.range (iStar.val + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]
          exact Nat.lt_succ_of_le hi
        · simp only [Finset.mem_range] at hk
          refine ⟨⟨k, lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.succ_le_of_lt iStar.isLt))
            le_rfl⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.lt_succ_iff.mp hk
      rw [hbij, Finset.card_range]
    exact_mod_cast hcard_le ▸ Finset.card_le_card hsub
  have hharm_pos : 0 < harmonicSum N := harmonicSum_pos (Nat.succ_le_of_lt hN)
  refine ⟨t, ht_pos, ht_le, ?_⟩
  calc (1 / harmonicSum N) * (∑ i : Fin N, y i)
      ≤ (1 / harmonicSum N) * (M * harmonicSum N) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = M := by field_simp [hharm_pos.ne']
    _ = t * ((iStar.val + 1 : ℕ) : ℝ) := by dsimp only [M, g, t]; ring
    _ ≤ t * ((Finset.univ.filter fun i : Fin N ↦ t ≤ y i).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_ge ht_pos.le

private lemma exists_antitone_equiv {α : Type*} [Fintype α] (y : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Antitone (y ∘ e) := by
  classical
  induction hcard : Fintype.card α generalizing α with
  | zero =>
    have hE : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨Equiv.equivOfIsEmpty (Fin 0) α, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have hne_type : Nonempty α := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos n)
    have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty_iff.mpr hne_type
    obtain ⟨aMax, _, haMax⟩ := Finset.exists_max_image Finset.univ y hne
    let β := {a : α // a ≠ aMax}
    have hβ_card : Fintype.card β = n := by
      have h1 : Fintype.card β = (Finset.univ.erase aMax).card := by
        rw [Fintype.card_of_subtype (Finset.univ.erase aMax) (fun a ↦ by simp)]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ aMax), Finset.card_univ, hcard]
      omega
    obtain ⟨e', he'_anti⟩ := ih (fun b : β ↦ y b.1) hβ_card
    let e : Fin (n + 1) ≃ α := {
      toFun := Fin.cases aMax (fun k ↦ (e' k).1)
      invFun := fun a ↦ if h : a = aMax then 0 else (e'.symm ⟨a, h⟩).succ
      left_inv := fun k ↦ by
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · simp
        · simp [(e' k').2]
      right_inv := fun a ↦ by
        by_cases h : a = aMax
        · subst h; simp
        · simp [h]
    }
    refine ⟨e, fun i j hij ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' =>
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
        exact haMax (e' j').1 (Finset.mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd (Nat.le_zero.mp hij) (Nat.succ_ne_zero _)
      | succ j' =>
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.cases_succ]
        exact he'_anti (Fin.succ_le_succ_iff.mp hij)

/-- Unsorted finite-type version of the Threshold Lemma (`main.tex:732-733`): any non-negative
function `y : α → ℝ` on a finite nonempty type `α` with at least one positive value admits
`t = y a₀ > 0` with `t · |{a | y a ≥ t}| ≥ (1 / h_{|α|}) · ∑ a, y a`. -/
theorem threshold_selection_fintype {α : Type*} [Fintype α] [Nonempty α] (y : α → ℝ)
    (hnonneg : ∀ a : α, 0 ≤ y a) (hpos : ∃ a : α, 0 < y a) :
    ∃ t : ℝ, 0 < t ∧ (∃ a : α, t = y a) ∧
      (1 / harmonicSum (Fintype.card α)) * (∑ a : α, y a) ≤
        t * ((Finset.univ.filter fun a : α ↦ t ≤ y a).card : ℝ) := by
  classical
  obtain ⟨e, he_anti⟩ := exists_antitone_equiv y
  have hN : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨a₀, ha₀⟩ := hpos
  obtain ⟨t, ht_pos, _, hineq⟩ := threshold_selection hN (y ∘ e) he_anti
    (fun i ↦ hnonneg (e i)) ⟨e.symm a₀, by simpa using ha₀.ne'⟩
  have hsum : ∑ i : Fin (Fintype.card α), (y ∘ e) i = ∑ a : α, y a :=
    Equiv.sum_comp e y
  have hcard : (Finset.univ.filter fun i : Fin (Fintype.card α) ↦ t ≤ (y ∘ e) i).card =
      (Finset.univ.filter fun a : α ↦ t ≤ y a).card := by
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun a ha ↦ ?_)
    · simpa using hi
    · refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
      simpa using ha
  rw [hsum, hcard] at hineq
  have hS_ne : (Finset.univ.filter fun a : α ↦ t ≤ y a).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hineq
    have hsum_pos : 0 < ∑ a : α, y a :=
      Finset.sum_pos' (fun a _ ↦ hnonneg a) ⟨a₀, Finset.mem_univ a₀, ha₀⟩
    have hharm_pos : 0 < harmonicSum (Fintype.card α) := harmonicSum_pos (Nat.succ_le_of_lt hN)
    have : 0 < (1 / harmonicSum (Fintype.card α)) * ∑ a : α, y a := by positivity
    linarith
  obtain ⟨aMin, haMin_mem, haMin_le⟩ := Finset.exists_min_image _ y hS_ne
  have ht_le_min : t ≤ y aMin := (Finset.mem_filter.mp haMin_mem).2
  have hsub : Finset.univ.filter (fun a : α ↦ t ≤ y a) ⊆
      Finset.univ.filter (fun a : α ↦ y aMin ≤ y a) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, haMin_le a ha⟩
  refine ⟨y aMin, lt_of_lt_of_le ht_pos ht_le_min, ⟨aMin, rfl⟩, ?_⟩
  calc (1 / harmonicSum (Fintype.card α)) * ∑ a : α, y a
      ≤ t * ((Finset.univ.filter fun a : α ↦ t ≤ y a).card : ℝ) := hineq
    _ ≤ y aMin * ((Finset.univ.filter fun a : α ↦ t ≤ y a).card : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le_min (Nat.cast_nonneg _)
    _ ≤ y aMin * ((Finset.univ.filter fun a : α ↦ y aMin ≤ y a).card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub))
            (lt_of_lt_of_le ht_pos ht_le_min).le

end ThresholdLemma

/-! ### 3. General `β`-Number Amplification (`thm:general-amplification`) and Theorem B -/

section BetaAmplificationTheorems

/-- **Theorem `thm:general-amplification` (`eq:bound1`, `main.tex:645-654`)**: for every finite
nonempty simple graph `G` on `N > 0` vertices and every `m : ℕ`, there exist a qubit count `n`,
an `n`-qubit density matrix `σ_m`, and `ε_m ∈ (0, 1)` such that
`χ_f(B_{ε_m}(σ_m)) · ε_m^2 ≥ (0.99 / (1 + m log N)) · (β(G) / α(G))^m`. -/
theorem theorem_general_amplification {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) :
    ∃ (n : ℕ) (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ),
      IsDensityMatrix σ ∧ 0 < ε ∧ ε < 1 ∧
      (0.99 / (1 + (m : ℝ) * Real.log (Fintype.card V))) *
        (betaNumber G / (G.indepNum : ℝ)) ^ m ≤
      chifBigExpectation n σ ε * ε ^ 2 := by
  classical
  let N := Fintype.card V
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hα_pos_nat : 0 < G.indepNum :=
    lt_of_lt_of_le Nat.zero_lt_one SimpleGraph.one_le_indepNum
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by exact_mod_cast hα_pos_nat
  have hβ_ge_one : (1 : ℝ) ≤ betaNumber G := by
    have h1 : (1 : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hα_pos_nat
    exact le_trans h1 (indepNum_le_betaNumber G)
  let T := canonicalPauliRealization G
  let Tm := lexPowRealization T m
  let n := lexPowQubits N N m
  obtain ⟨σ, hσ, hσ_beta⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber Tm
  let y : (Fin m → V) → ℝ := fun x ↦ pauliExpect σ (Tm x) ^ 2
  have hy_nonneg (x : Fin m → V) : 0 ≤ y x := sq_nonneg _
  have hy_sum : ∑ x : Fin m → V, y x = betaNumber (lexPow G m) := hσ_beta
  have hβm_pos : 0 < betaNumber (lexPow G m) := by
    rw [betaNumber_lexPow]
    exact pow_pos (lt_of_lt_of_le zero_lt_one hβ_ge_one) m
  have hy_pos : ∃ x : Fin m → V, 0 < y x := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x : Fin m → V, y x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ le_antisymm (hall x) (hy_nonneg x)
    linarith
  obtain ⟨t, ht_pos, ⟨x₀, ht_eq⟩, hthresh⟩ := threshold_selection_fintype y hy_nonneg hy_pos
  have ht_le_one : t ≤ 1 := by
    rw [ht_eq]
    have habs : |pauliExpect σ (Tm x₀)| ≤ 1 := abs_pauliExpect_le_one hσ (Tm x₀)
    have hsq : |pauliExpect σ (Tm x₀)| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [y, sq_abs] using hsq
  let ε : ℝ := Real.sqrt (0.99 * t)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_sq : ε ^ 2 = 0.99 * t := Real.sq_sqrt (by positivity)
  have hε_lt_one : ε < 1 := by
    have hsq_lt : ε ^ 2 < 1 ^ 2 := by rw [hε_sq]; linarith
    nlinarith [hε_pos]
  let S : Finset (Fin m → V) := Finset.univ.filter fun x : Fin m → V ↦ t ≤ y x
  have hx₀_mem : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, le_of_eq ht_eq⟩
  let Hsub : SimpleGraph S := (lexPow G m).induce (S : Set (Fin m → V))
  have hcard_S_pos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
  -- Inclusion 1 (`eq:graph_inlcusion1`): `Hsub ↪g G(B_ε(σ))`
  have hchif_le : fractionalChromaticNumber Hsub ≤ chifBigExpectation n σ ε := by
    let fSub : Hsub ↪g pauliAnticommGraph n := {
      toFun := fun x ↦ Tm x.1
      inj' := fun a b h ↦ Subtype.ext (Tm.injective h)
      map_rel_iff' := fun {a b} ↦ Tm.map_rel_iff
    }
    refine fractionalChromaticNumber_le_chifBigExpectation fSub fun x ↦ ?_
    rw [norm_trace_mul_pauliMatrix hσ]
    have hx_ge : t ≤ pauliExpect σ (Tm x.1) ^ 2 := (Finset.mem_filter.mp x.2).2
    have hsq : ε ^ 2 ≤ |pauliExpect σ (Tm x.1)| ^ 2 := by
      rw [hε_sq, sq_abs]
      linarith
    exact le_of_sq_le_sq hsq (abs_nonneg _)
  -- Inclusion 2 (`eq:graph_inclusion2`): `Hsub ↪g G^{lex m}`
  have hα_sub_le : Hsub.indepNum ≤ (lexPow G m).indepNum := by
    let embSub : Hsub ↪g lexPow G m := {
      toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl
    }
    exact indepNum_le_of_embedding embSub
  have hα_sub_pos : (0 : ℝ) < (Hsub.indepNum : ℝ) := by
    let _ : Nonempty S := ⟨⟨x₀, hx₀_mem⟩⟩
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one SimpleGraph.one_le_indepNum : 0 < Hsub.indepNum)
  have hα_lex_pos : (0 : ℝ) < ((lexPow G m).indepNum : ℝ) := by
    rw [indepNum_lexPow, Nat.cast_pow]
    exact pow_pos hα_pos m
  have hcard_fun : Fintype.card (Fin m → V) = N ^ m := by
    simp [N, Fintype.card_fin]
  have hharm_pos : 0 < harmonicSum (N ^ m) := harmonicSum_pos (Nat.one_le_pow m N hN1)
  have hden_pos : 0 < 1 + (m : ℝ) * Real.log (N : ℝ) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    positivity
  have hharm_le : harmonicSum (N ^ m) ≤ 1 + (m : ℝ) * Real.log (N : ℝ) :=
    harmonicSum_pow_le hN1 m
  rw [hcard_fun, hy_sum] at hthresh
  refine ⟨n, σ, ε, hσ, hε_pos, hε_lt_one, ?_⟩
  have hstep1 :
      (0.99 / (1 + (m : ℝ) * Real.log (N : ℝ))) * (betaNumber G / (G.indepNum : ℝ)) ^ m ≤
      (0.99 / harmonicSum (N ^ m)) * (betaNumber G / (G.indepNum : ℝ)) ^ m := by
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg (by linarith) hα_pos.le) m)
    exact div_le_div_of_nonneg_left (by norm_num) hharm_pos hharm_le
  have hstep2 :
      (0.99 / harmonicSum (N ^ m)) * (betaNumber G / (G.indepNum : ℝ)) ^ m =
      (0.99 / harmonicSum (N ^ m)) * (betaNumber (lexPow G m) / ((lexPow G m).indepNum : ℝ)) := by
    rw [betaNumber_lexPow, indepNum_lexPow, Nat.cast_pow, div_pow]
  have hstep3 :
      (0.99 / harmonicSum (N ^ m)) * (betaNumber (lexPow G m) / ((lexPow G m).indepNum : ℝ)) ≤
      (0.99 / harmonicSum (N ^ m)) * (betaNumber (lexPow G m) / (Hsub.indepNum : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left hβm_pos.le hα_sub_pos (by exact_mod_cast hα_sub_le)
  have hstep4 :
      (0.99 / harmonicSum (N ^ m)) * (betaNumber (lexPow G m) / (Hsub.indepNum : ℝ)) ≤
      0.99 * (t * (S.card : ℝ)) / (Hsub.indepNum : ℝ) := by
    have hre :
        (0.99 / harmonicSum (N ^ m)) * (betaNumber (lexPow G m) / (Hsub.indepNum : ℝ)) =
        0.99 * ((1 / harmonicSum (N ^ m)) * betaNumber (lexPow G m)) / (Hsub.indepNum : ℝ) := by
      ring
    rw [hre]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hthresh (by norm_num)) hα_sub_pos.le
  have hstep5 :
      0.99 * (t * (S.card : ℝ)) / (Hsub.indepNum : ℝ) ≤
      fractionalChromaticNumber Hsub * ε ^ 2 := by
    let _ : Nonempty S := ⟨⟨x₀, hx₀_mem⟩⟩
    have hfc := card_div_indepNum_le_fractionalChromaticNumber Hsub
    have hcard_coe : (Fintype.card S : ℝ) = (S.card : ℝ) := by simp
    rw [hcard_coe] at hfc
    rw [hε_sq]
    calc 0.99 * (t * (S.card : ℝ)) / (Hsub.indepNum : ℝ)
        = ((S.card : ℝ) / (Hsub.indepNum : ℝ)) * (0.99 * t) := by ring
      _ ≤ fractionalChromaticNumber Hsub * (0.99 * t) :=
          mul_le_mul_of_nonneg_right hfc (by positivity)
  have hstep6 : fractionalChromaticNumber Hsub * ε ^ 2 ≤ chifBigExpectation n σ ε * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hchif_le (sq_nonneg ε)
  linarith

private lemma quadratic_binomial_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, 1 + (m : ℝ) * δ + ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ m
  | 0 => by norm_num
  | 1 => by norm_num
  | m + 1 => by
    have ih := quadratic_binomial_lower_bound hδ m
    have hstep :
        (1 + (m : ℝ) * δ + ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ (m + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hrem : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 3 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        rcases m with _ | k
        · norm_num
        · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast
          nlinarith
      positivity
    push_cast
    linarith

/-- **Theorem B (`thm:thmB`, `main.tex:233-243`, `656-667`)**: any finite simple graph `G` with
`α(G) < β(G)` provides an explicit counterexample family to Conjecture 13
(`FractionalColoringConjecture`), showing that `χ_f(B_{ε_m}(σ_m)) · ε_m^2` is unbounded. -/
theorem theorem_B {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hsep : (G.indepNum : ℝ) < betaNumber G) :
    (∀ C : ℝ, ∃ (n : ℕ) (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ),
      IsDensityMatrix σ ∧ 0 < ε ∧ ε < 1 ∧ C < chifBigExpectation n σ ε * ε ^ 2) ∧
    ¬ FractionalColoringConjecture := by
  have hne : Nonempty V := by
    by_contra h
    let _ : IsEmpty V := not_nonempty_iff.mp h
    have hβ0 : betaNumber G = 0 := betaNumber_of_isEmpty G
    have hα0 : (0 : ℝ) ≤ (G.indepNum : ℝ) := Nat.cast_nonneg _
    linarith
  let _ : Nonempty V := hne
  have hα_pos_nat : 0 < G.indepNum :=
    lt_of_lt_of_le Nat.zero_lt_one SimpleGraph.one_le_indepNum
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by exact_mod_cast hα_pos_nat
  have hratio_gt : (1 : ℝ) < betaNumber G / (G.indepNum : ℝ) := (one_lt_div hα_pos).mpr hsep
  let δ : ℝ := betaNumber G / (G.indepNum : ℝ) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hratio_gt
  have hN1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hunb : ∀ C : ℝ, ∃ (n : ℕ) (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ),
      IsDensityMatrix σ ∧ 0 < ε ∧ ε < 1 ∧ C < chifBigExpectation n σ ε * ε ^ 2 := by
    intro C
    let coeff : ℝ := 0.99 * δ ^ 2 / (2 * (1 + Real.log (Fintype.card V : ℝ)))
    have hcoeff_pos : 0 < coeff := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (max (C / coeff) 0 + 2)
    let m : ℕ := max M 2
    have hm2 : 2 ≤ m := le_max_right M 2
    have hm_gt : max (C / coeff) 0 + 2 < (m : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 2)
    obtain ⟨n, σ, ε, hσ, hε_pos, hε_lt, hbound⟩ := theorem_general_amplification G m
    refine ⟨n, σ, ε, hσ, hε_pos, hε_lt, ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hden_le : 1 + (m : ℝ) * Real.log (Fintype.card V : ℝ) ≤
        (m : ℝ) * (1 + Real.log (Fintype.card V : ℝ)) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have hden_pos : 0 < 1 + (m : ℝ) * Real.log (Fintype.card V : ℝ) := by positivity
    have hpow_ge : ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤
        (betaNumber G / (G.indepNum : ℝ)) ^ m := by
      have h1 := quadratic_binomial_lower_bound hδ_pos.le m
      have h1d : 1 + δ = betaNumber G / (G.indepNum : ℝ) := by dsimp only [δ]; ring
      rw [h1d] at h1
      linarith [mul_nonneg hm_pos.le hδ_pos.le]
    have hchain :
        coeff * ((m : ℝ) - 1) ≤
          (0.99 / (1 + (m : ℝ) * Real.log (Fintype.card V : ℝ))) *
            (betaNumber G / (G.indepNum : ℝ)) ^ m := by
      have h1 :
          coeff * ((m : ℝ) - 1) =
            (0.99 / ((m : ℝ) * (1 + Real.log (Fintype.card V : ℝ)))) *
              (((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) := by
        dsimp only [coeff]
        have hden2 : (1 + Real.log (Fintype.card V : ℝ)) ≠ 0 := by positivity
        field_simp [hm_pos.ne', hden2]
      rw [h1]
      calc (0.99 / ((m : ℝ) * (1 + Real.log (Fintype.card V : ℝ)))) *
              (((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2)
          ≤ (0.99 / (1 + (m : ℝ) * Real.log (Fintype.card V : ℝ))) *
              (((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
        _ ≤ (0.99 / (1 + (m : ℝ) * Real.log (Fintype.card V : ℝ))) *
              (betaNumber G / (G.indepNum : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hC_lt : C < coeff * ((m : ℝ) - 1) := by
      have hlt : C / coeff < (m : ℝ) - 1 := by linarith [le_max_left (C / coeff) 0]
      have := (div_lt_iff₀ hcoeff_pos).mp hlt
      linarith
    linarith
  refine ⟨hunb, fun hFCC ↦ ?_⟩
  obtain ⟨C, hC⟩ := fractionalColoringConjecture_iff.mp hFCC
  obtain ⟨n, σ, ε, hσ, hε_pos, hε_lt, hgt⟩ := hunb C
  linarith [hC n σ hσ ε hε_pos hε_lt]

/-- Concrete non-vacuity witness instantiating `theorem_B` on `antiHeptagon` (`main.tex:242-243`,
`main.tex:633`). -/
theorem theorem_B_witness_antiHeptagon : ¬ FractionalColoringConjecture :=
  (theorem_B antiHeptagon antiHeptagon_alpha_lt_beta).2

end BetaAmplificationTheorems

end Papers.arxiv_2608_20113
