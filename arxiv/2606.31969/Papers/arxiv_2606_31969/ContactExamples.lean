module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2606_31969.ContactTemperature

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Passivity Characterization and Corollary 1

This module formalizes Section 3.1 passivity
theory from Joye and Merkli, *The contact temperature of arbitrary quantum states*
(`arXiv:2606.31969v1`); see `Papers.arxiv-2606.31969.EffectiveTemperature` for the effective
temperature `\label{defbeta^*}`, Section 3.2 Examples (1)–(2), and qutrit sharpness:

- Passive and active quantum states (`IsPassiveState`, `IsActiveState`), complete diagonal and
  population-monotone characterization of passivity (`isPassiveState_iff`), and sharp contact-
  temperature consequences (`\label{pass/act:corollary}`, Sec. 3.1 example, and
  `exists_activeState_pos_contactTemperature`).

## Source correspondence

Corresponds to Section 3.1 of `arXiv:2606.31969v1`.

## Formalization Notes

In `arXiv:2606.31969v1`, Corollary 1 states $\beta_{\mathrm{c}} >
0$ for every passive state other than the ground state $|\psi_1\rangle\langle\psi_1|$; however, the
maximally mixed passive state $\rho = \frac{1}{d} I_d$ ($d \ge 2$) satisfies $Q_{\mathrm{A}}(0) =
0$ and hence $\beta_{\mathrm{c}} = 0$. The sharp conclusion is $\beta_{\mathrm{c}} \ge 0$, with
strict inequality iff $\rho \neq \frac{1}{d} I_d$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### 1. Passivity Characterization and Corollary 1 -/

section PassivityTheory

/-- A density matrix $\rho$ is passive with respect to the system Hamiltonian
`systemHamiltonianMatrix ε` iff no unitary conjugation decreases its expected energy. -/
def IsPassiveState {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
    RCLike.re (ρ * systemHamiltonianMatrix ε).trace ≤
      RCLike.re (V * ρ * Vᴴ * systemHamiltonianMatrix ε).trace

/-- Definitional expansion of `IsPassiveState`. -/
theorem isPassiveState_def {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsPassiveState ε ρ =
      (∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
        RCLike.re (ρ * systemHamiltonianMatrix ε).trace ≤
          RCLike.re (V * ρ * Vᴴ * systemHamiltonianMatrix ε).trace) := by rfl

/-- Characterization of `IsPassiveState`. -/
theorem isPassiveState_iff_unitary {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsPassiveState ε ρ ↔
      ∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
        RCLike.re (ρ * systemHamiltonianMatrix ε).trace ≤
          RCLike.re (V * ρ * Vᴴ * systemHamiltonianMatrix ε).trace := by rfl

/-- A state is active iff it is not passive. -/
def IsActiveState {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ¬ IsPassiveState ε ρ

/-- Definitional expansion of `IsActiveState`. -/
theorem isActiveState_def {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsActiveState ε ρ = ¬ IsPassiveState ε ρ := by rfl

/-- Characterization of `IsActiveState`. -/
@[simp, grind =]
theorem isActiveState_iff {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsActiveState ε ρ ↔ ¬ IsPassiveState ε ρ := by rfl

private lemma re_trace_mul_systemHamiltonianMatrix {d : ℕ} (ε : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    RCLike.re (M * systemHamiltonianMatrix ε).trace = ∑ j : Fin d, ε j * (M j j).re := by
  change ((M * systemHamiltonianMatrix ε).trace).re = _
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, systemHamiltonianMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

private lemma unitary_diag_normSq_sum_row {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
    ∑ k : Fin d, Complex.normSq (V i k) = 1 := by
  have h1 : (V * star V) i i = 1 := by
    rw [Matrix.mem_unitaryGroup_iff.mp hV, Matrix.one_apply_eq]
  have hre := congrArg Complex.re h1
  rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
  have hpt : ∀ z : ℂ, Complex.normSq z = (z * star z).re := fun z ↦ by
    simp [Complex.mul_re, Complex.normSq_apply]
  calc ∑ k : Fin d, Complex.normSq (V i k)
    _ = ∑ k : Fin d, (V i k * (star V) k i).re := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.star_apply, hpt]
    _ = 1 := hre

private lemma unitary_diag_normSq_sum_col {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    ∑ i : Fin d, Complex.normSq (V i k) = 1 := by
  have h1 : (star V * V) k k = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.one_apply_eq]
  have hre := congrArg Complex.re h1
  rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
  have hpt : ∀ z : ℂ, Complex.normSq z = (star z * z).re := fun z ↦ by
    simp [Complex.mul_re, Complex.normSq_apply]
  calc ∑ i : Fin d, Complex.normSq (V i k)
    _ = ∑ i : Fin d, ((star V) k i * V i k).re := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.star_apply, hpt]
    _ = 1 := hre

private lemma conj_diagonal_re_diag {d : ℕ} (p : Fin d → ℝ) (V : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) :
    ((V * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Vᴴ) j j).re =
      ∑ k : Fin d, Complex.normSq (V j k) * p k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hz : V j k * (p k : ℂ) * star (V j k) = ((Complex.normSq (V j k) * p k : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hz, Complex.ofReal_re]

private lemma sum_weighted_le_sum_prefix {d : ℕ} (a p : Fin d → ℝ)
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) (hp : Antitone p) (s : Fin d)
    (hasum : ∑ k : Fin d, a k = (s.1 + 1 : ℝ)) :
    ∑ k : Fin d, a k * p k ≤ ∑ k : Fin d, (if k.1 ≤ s.1 then p k else 0) := by
  rw [← sub_nonneg]
  have hdiff : ∑ k : Fin d, (if k.1 ≤ s.1 then p k else 0) - ∑ k : Fin d, a k * p k =
      ∑ k : Fin d, if k.1 ≤ s.1 then (1 - a k) * p k else -(a k * p k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 ≤ s.1
    · simp only [hk, ↓reduceIte]; ring
    · simp [hk]
  have hbal : (∑ k : Fin d, if k.1 ≤ s.1 then (1 - a k) else -a k) = 0 := by
    have hcard : (∑ k : Fin d, if k.1 ≤ s.1 then (1 : ℝ) else 0) = (s.1 + 1 : ℝ) := by
      rw [← Finset.sum_filter]
      have hbij : (∑ _k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 ≤ s.1), (1 : ℝ)) =
          ∑ _n ∈ Finset.range (s.1 + 1), (1 : ℝ) :=
        Finset.sum_bij' (fun k _ ↦ k.1)
          (fun n hn ↦ ⟨n, Nat.lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.succ_le_of_lt s.isLt)⟩)
          (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
          (fun n hn ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
    have hsplit : (∑ k : Fin d, if k.1 ≤ s.1 then (1 - a k) else -a k) =
        ∑ k : Fin d, (if k.1 ≤ s.1 then (1 : ℝ) else 0) - ∑ k : Fin d, a k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 ≤ s.1
      · simp [hk]
      · simp [hk]
    rw [hsplit, hasum, hcard, sub_self]
  rw [hdiff, show ∑ k : Fin d, (if k.1 ≤ s.1 then (1 - a k) * p k else -(a k * p k)) =
      ∑ k : Fin d, (if k.1 ≤ s.1 then (1 - a k) * p k else -(a k * p k)) -
        p s * ∑ k : Fin d, (if k.1 ≤ s.1 then (1 - a k) else -a k) by rw [hbal, mul_zero, sub_zero]]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hk : k.1 ≤ s.1
  · simp only [hk, ↓reduceIte]
    have hps : p s ≤ p k := hp (Fin.le_iff_val_le_val.mpr hk)
    have h1 : 0 ≤ 1 - a k := sub_nonneg.mpr (ha1 k)
    rw [show (1 - a k) * p k - p s * (1 - a k) = (1 - a k) * (p k - p s) by ring]
    exact mul_nonneg h1 (sub_nonneg.mpr hps)
  · simp only [hk, ↓reduceIte]
    have hks : s ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
    have hps : p k ≤ p s := hp hks
    have ha' : 0 ≤ a k := ha0 k
    rw [show -(a k * p k) - p s * -a k = a k * (p s - p k) by ring]
    exact mul_nonneg ha' (sub_nonneg.mpr hps)

private lemma energy_rearrangement_antitone {d : ℕ} [NeZero d] {ε p q : Fin d → ℝ}
    (hε : Monotone ε) (hpq : ∑ j, p j = ∑ j, q j)
    (hpref : ∀ s : Fin d, ∑ j : Fin d, (if j.1 ≤ s.1 then q j else 0) ≤
      ∑ j : Fin d, (if j.1 ≤ s.1 then p j else 0)) :
    ∑ j : Fin d, ε j * p j ≤ ∑ j : Fin d, ε j * q j := by
  let S : Fin d → ℝ := fun s ↦ ∑ j : Fin d, if j.1 ≤ s.1 then q j - p j else 0
  have hS_le : ∀ s : Fin d, S s ≤ 0 := fun s ↦ by
    dsimp only [S]
    have hs : (∑ j : Fin d, if j.1 ≤ s.1 then q j - p j else 0) =
        (∑ j : Fin d, if j.1 ≤ s.1 then q j else 0) -
          ∑ j : Fin d, if j.1 ≤ s.1 then p j else 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 ≤ s.1 <;> simp [hj]
    rw [hs]; exact sub_nonpos.mpr (hpref s)
  have hS_last : S (lastIdx d) = 0 := by
    have hall : ∀ j : Fin d, j.1 ≤ (lastIdx d).1 := fun j ↦ by
      have hj := j.isLt; simp only [val_lastIdx]; omega
    simp only [S, hall, ↓reduceIte, Finset.sum_sub_distrib, hpq, sub_self]
  let Δ : Fin d → ℝ := fun s ↦ if h : s.1 + 1 < d then ε ⟨s.1 + 1, h⟩ - ε s else 0
  have hΔ_nonneg : ∀ s : Fin d, 0 ≤ Δ s := fun s ↦ by
    dsimp [Δ]
    by_cases hs : s.1 + 1 < d
    · rw [dite_eq_left hs]
      exact sub_nonneg.mpr (hε (Fin.lt_def.mpr (Nat.lt_succ_self s.1)).le)
    · rw [dite_eq_right hs]
  have hε_eq : ∀ j : Fin d, ε j = ε 0 + ∑ s : Fin d, if s.1 < j.1 then Δ s else 0 := fun j ↦ by
    let g : ℕ → ℝ := fun n ↦ if h : n < d then ε ⟨n, h⟩ else 0
    have hsum : (∑ s : Fin d, if s.1 < j.1 then Δ s else 0) =
        ∑ n ∈ Finset.range j.1, (g (n + 1) - g n) := by
      have hite : ∀ s : Fin d, (if s.1 < j.1 then Δ s else 0) =
          if s.1 < j.1 then g (s.1 + 1) - g s.1 else 0 := fun s ↦ by
        by_cases hsj : s.1 < j.1
        · have hs1 : s.1 + 1 < d := lt_of_le_of_lt hsj j.isLt
          simp only [hsj, ↓reduceIte, Δ, hs1, ↓reduceDIte, g, s.isLt]
        · simp [hsj]
      simp_rw [hite, ← Finset.sum_filter]
      exact Finset.sum_bij' (fun s _ ↦ s.1)
        (fun n hn ↦ ⟨n, lt_trans (Finset.mem_range.mp hn) j.isLt⟩)
        (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
        (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have htel : ∀ k : ℕ, ∑ n ∈ Finset.range k, (g (n + 1) - g n) = g k - g 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum, htel, show g j.1 = ε j by simp [g, j.isLt],
      show g 0 = ε 0 by simp [g, NeZero.pos d]]
    ring
  rw [← sub_nonneg]
  have hdiff : ∑ j : Fin d, ε j * q j - ∑ j : Fin d, ε j * p j =
      ∑ s : Fin d, Δ s * (-(S s)) := by
    have h0 : ∑ j : Fin d, ε 0 * (q j - p j) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hpq, sub_self]
    calc ∑ j : Fin d, ε j * q j - ∑ j : Fin d, ε j * p j
      _ = ∑ j : Fin d, ε j * (q j - p j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, (ε 0 + ∑ s : Fin d, if s.1 < j.1 then Δ s else 0) * (q j - p j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hε_eq j]
      _ = ∑ j : Fin d, (∑ s : Fin d, if s.1 < j.1 then Δ s * (q j - p j) else 0) := by
          simp_rw [add_mul, Finset.sum_add_distrib, h0, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by by_cases hsj : s.1 < j.1 <;> simp [hsj]
      _ = ∑ s : Fin d, Δ s * (∑ j : Fin d, if s.1 < j.1 then q j - p j else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by by_cases hsj : s.1 < j.1 <;> simp [hsj]
      _ = ∑ s : Fin d, Δ s * (-S s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hadd : (∑ j : Fin d, if s.1 < j.1 then q j - p j else 0) + S s = 0 := by
            simp only [S, ← Finset.sum_add_distrib]
            have hpt : ∀ j : Fin d, (if s.1 < j.1 then q j - p j else 0) +
                (if j.1 ≤ s.1 then q j - p j else 0) = q j - p j := fun j ↦ by
              by_cases hj : s.1 < j.1
              · have hj' : ¬ j.1 ≤ s.1 := by omega
                simp [hj, hj']
              · have hj' : j.1 ≤ s.1 := by omega
                simp [hj, hj']
            simp only [hpt, Finset.sum_sub_distrib, hpq, sub_self]
          have hsum_gt : (∑ j : Fin d, if s.1 < j.1 then q j - p j else 0) = -S s := by linarith
          rw [hsum_gt]
  rw [hdiff]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hΔ_nonneg s) (neg_nonneg.mpr (hS_le s))

private lemma twoByTwoUnitary_mem {d : ℕ} (i j : Fin d) (hij : i ≠ j) (u₀₀ u₀₁ u₁₀ u₁₁ : ℂ)
    (hr0 : star u₀₀ * u₀₀ + star u₁₀ * u₁₀ = 1)
    (hr1 : star u₀₁ * u₀₁ + star u₁₁ * u₁₁ = 1)
    (hcross : star u₀₀ * u₀₁ + star u₁₀ * u₁₁ = 0) :
    Matrix.of (fun r c : Fin d ↦
      if r = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
      else if r = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
      else if r = c then 1 else 0) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r c ↦
    if r = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
    else if r = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
    else if r = c then 1 else 0
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hji : j ≠ i := hij.symm
  have hcol : ∀ x : Fin d, (star U * U) a x = if a = x then 1 else 0 := fun x ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, U, Matrix.of_apply]
    have hsum : (∑ k : Fin d, star (if k = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
        else if k = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
        else if k = a then 1 else 0) *
        (if k = i then (if x = i then u₀₀ else if x = j then u₀₁ else 0)
        else if k = j then (if x = i then u₁₀ else if x = j then u₁₁ else 0)
        else if k = x then 1 else 0)) =
        (star (if a = i then u₀₀ else if a = j then u₀₁ else 0) *
          (if x = i then u₀₀ else if x = j then u₀₁ else 0)) +
        (star (if a = i then u₁₀ else if a = j then u₁₁ else 0) *
          (if x = i then u₁₀ else if x = j then u₁₁ else 0)) +
        if a ≠ i ∧ a ≠ j ∧ a = x then 1 else 0 := by
      have h0 : ∀ k : Fin d, k ≠ i → k ≠ j →
          star (if k = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
            else if k = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
            else if k = a then 1 else 0) *
            (if k = i then (if x = i then u₀₀ else if x = j then u₀₁ else 0)
            else if k = j then (if x = i then u₁₀ else if x = j then u₁₁ else 0)
            else if k = x then 1 else 0) =
          if k = a ∧ a = x then 1 else 0 := fun k hki hkj ↦ by
        simp only [hki, hkj, ↓reduceIte]
        by_cases hka : k = a
        · subst hka; by_cases hax : k = x <;> simp [hax]
        · simp [hka]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
      simp only [↓reduceIte, hji]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          star (if k = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
            else if k = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
            else if k = a then 1 else 0) *
            (if k = i then (if x = i then u₀₀ else if x = j then u₀₁ else 0)
            else if k = j then (if x = i then u₁₀ else if x = j then u₁₁ else 0)
            else if k = x then 1 else 0) =
          if a ≠ i ∧ a ≠ j ∧ a = x then 1 else 0 := by
        have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
            star (if k = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
              else if k = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
              else if k = a then 1 else 0) *
              (if k = i then (if x = i then u₀₀ else if x = j then u₀₁ else 0)
              else if k = j then (if x = i then u₁₀ else if x = j then u₁₁ else 0)
              else if k = x then 1 else 0) =
            ∑ k ∈ (Finset.univ.erase i).erase j, if k = a ∧ a = x then 1 else 0 :=
          Finset.sum_congr rfl fun k hk ↦ h0 k
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
        rw [hcongr]
        by_cases hcond : a ≠ i ∧ a ≠ j ∧ a = x
        · rw [ite_eq_left hcond, Finset.sum_eq_single a]
          · simp [hcond.2.2]
          · intro k _ hka; simp [hka]
          · intro ha_mem
            exact (ha_mem (Finset.mem_erase.mpr ⟨hcond.2.1,
              Finset.mem_erase.mpr ⟨hcond.1, Finset.mem_univ a⟩⟩)).elim
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          by_cases hka : k = a
          · subst hka; exact ite_eq_right fun h ↦ hcond ⟨hki, hkj, h.2⟩
          · exact ite_eq_right fun h ↦ hka h.1
      rw [hrest]; ring
    rw [hsum]
    have hcross' : star u₀₁ * u₀₀ + star u₁₁ * u₁₀ = 0 := by
      have h := congrArg star hcross
      simp only [star_add, star_mul', star_star, star_zero] at h
      simpa [add_comm, mul_comm] using h
    by_cases hai : a = i
    · by_cases hxi : x = i
      · rw [hai, hxi]; simpa [hij] using hr0
      · by_cases hxj : x = j
        · rw [hai, hxj]; simpa [hij, hji] using hcross
        · rw [hai]; simp [hij, hxi, hxj, Ne.symm hxi]
    · by_cases haj : a = j
      · by_cases hxi : x = i
        · rw [haj, hxi]; simpa [hji] using hcross'
        · by_cases hxj : x = j
          · rw [haj, hxj]; simpa [hji] using hr1
          · rw [haj]; simp [hji, hxi, hxj, Ne.symm hxj]
      · by_cases hax : a = x
        · subst hax; simp [hai, haj]
        · simp [hai, haj, hax]
  simpa [Matrix.one_apply] using hcol b

private lemma twoByTwo_diag_eq {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {i j : Fin d} (hij : i ≠ j) {u₀₀ u₀₁ u₁₀ u₁₁ : ℂ}
    (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V = Matrix.of (fun r c : Fin d ↦
      if r = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
      else if r = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
      else if r = c then 1 else 0)) :
    (∀ k : Fin d, k ≠ i → k ≠ j → (V * ρ * Vᴴ) k k = ρ k k) ∧
      (V * ρ * Vᴴ) i i =
        u₀₀ * ρ i i * star u₀₀ + u₀₀ * ρ i j * star u₀₁ +
        u₀₁ * ρ j i * star u₀₀ + u₀₁ * ρ j j * star u₀₁ ∧
      (V * ρ * Vᴴ) j j =
        u₁₀ * ρ i i * star u₁₀ + u₁₀ * ρ i j * star u₁₁ +
        u₁₁ * ρ j i * star u₁₀ + u₁₁ * ρ j j * star u₁₁ := by
  subst hV
  have hji : j ≠ i := hij.symm
  have entry_diag : ∀ k : Fin d,
      ((Matrix.of (fun r c : Fin d ↦
        if r = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
        else if r = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
        else if r = c then 1 else 0)) * ρ *
        (Matrix.of (fun r c : Fin d ↦
          if r = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
          else if r = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
          else if r = c then 1 else 0))ᴴ) k k =
        ∑ c : Fin d, (∑ a : Fin d,
          (if k = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
          else if k = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
          else if k = a then 1 else 0) * ρ a c) *
          star (if k = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
            else if k = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
            else if k = c then 1 else 0) := fun k ↦ by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ⟨fun k hki hkj ↦ ?_, ?_, ?_⟩
  · rw [entry_diag k, Finset.sum_eq_single k]
    · simp only [hki, hkj, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single k]
      · simp
      · intro a _ hak; simp [hak.symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro c _ hck; simp [hki, hkj, hck.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · rw [entry_diag i]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    have hrest : ∑ c ∈ (Finset.univ.erase i).erase j,
        (∑ a : Fin d, (if i = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
          else if i = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
          else if i = a then 1 else 0) * ρ a c) *
          star (if i = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
            else if i = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
            else if i = c then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        simp [hci, hcj]
    have hrow_i : ∀ c : Fin d, (∑ a : Fin d,
        (if a = i then u₀₀ else if a = j then u₀₁ else 0) * ρ a c) =
        u₀₀ * ρ i c + u₀₁ * ρ j c := fun c ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
        Finset.sum_eq_zero fun a ha ↦ by
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          simp [hai, haj]]
      simp [hji]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hji, hrow_i]; ring
  · rw [entry_diag j]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    have hrest : ∑ c ∈ (Finset.univ.erase i).erase j,
        (∑ a : Fin d, (if j = i then (if a = i then u₀₀ else if a = j then u₀₁ else 0)
          else if j = j then (if a = i then u₁₀ else if a = j then u₁₁ else 0)
          else if j = a then 1 else 0) * ρ a c) *
          star (if j = i then (if c = i then u₀₀ else if c = j then u₀₁ else 0)
            else if j = j then (if c = i then u₁₀ else if c = j then u₁₁ else 0)
            else if j = c then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        simp [hji, hci, hcj]
    have hrow_j : ∀ c : Fin d, (∑ a : Fin d,
        (if a = i then u₁₀ else if a = j then u₁₁ else 0) * ρ a c) =
        u₁₀ * ρ i c + u₁₁ * ρ j c := fun c ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
        Finset.sum_eq_zero fun a ha ↦ by
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          simp [hai, haj]]
      simp [hji]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hji, hrow_j]; ring

/-- Complete passivity characterization (`\label{pass/act:corollary}` context): for strictly
ordered energy levels $\varepsilon_0 < \dots < \varepsilon_{d-1}$, a density matrix $\rho$ is
passive iff it is diagonal in the energy eigenbasis with decreasing populations
$p_0 \ge p_1 \ge \dots \ge p_{d-1}$. -/
theorem isPassiveState_iff {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsPassiveState ε ρ ↔ ρ.IsDiag ∧ Antitone (population ρ) := by
  constructor
  · intro hpass
    have hanti : Antitone (population ρ) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · by_contra! hlt_p
        let σ := Equiv.swap i j
        have hVmem : σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
          Matrix.permMatrix_mem_unitary σ
        have hineq := hpass (σ.permMatrix ℂ) hVmem
        have hperm : ∀ a b : Fin d, σ.permMatrix ℂ a b = if σ a = b then 1 else 0 := fun a b ↦ by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        have hdiag_swap : ∀ k : Fin d, ((σ.permMatrix ℂ * ρ * (σ.permMatrix ℂ)ᴴ) k k).re =
            population ρ (σ k) := fun k ↦ by
          have h1 : (σ.permMatrix ℂ * ρ * (σ.permMatrix ℂ)ᴴ) k k = ρ (σ k) (σ k) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hperm, ite_mul, one_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [Finset.sum_eq_single (σ k)]
            · simp
            · intro x _ hx; simp [hx.symm]
            · intro hk; exact (hk (Finset.mem_univ (σ k))).elim
          rw [h1, population_apply]
        rw [re_trace_mul_systemHamiltonianMatrix, re_trace_mul_systemHamiltonianMatrix] at hineq
        simp_rw [hdiag_swap, ← population_apply] at hineq
        have hdiff : ∑ k : Fin d, ε k * population ρ (σ k) - ∑ k : Fin d, ε k * population ρ k =
            (ε j - ε i) * (population ρ i - population ρ j) := by
          rw [← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              (ε k * population ρ (σ k) - ε k * population ρ k) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hrest, add_zero]
          ring
        have hneg : (ε j - ε i) * (population ρ i - population ρ j) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr (hε hlt)) (sub_neg.mpr hlt_p)
        linarith
    refine ⟨?_, hanti⟩
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · have hij' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
      have hne' : ρ j i ≠ 0 := fun h ↦ hne (by rw [← hρ.isHermitian.apply i j, h, star_zero])
      exact this hij'.ne hne' hij'
    have hdiag_im : ∀ k : Fin d, (ρ k k).im = 0 := fun k ↦
      Complex.conj_eq_iff_im.mp (by simpa using hρ.isHermitian.apply k k)
    let a : ℝ := (ρ i i).re
    let b : ℝ := (ρ j j).re
    let z : ℂ := ρ i j
    have ha_eq : ρ i i = (a : ℂ) := Complex.ext rfl (hdiag_im i)
    have hb_eq : ρ j j = (b : ℂ) := Complex.ext rfl (hdiag_im j)
    have hji_eq : ρ j i = star z := (hρ.isHermitian.apply j i).symm
    have hba : b ≤ a := by simpa only [a, b, ← population_apply] using hanti hlt.le
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hne
    let δ : ℝ := Real.sqrt ((a - b) ^ 2 + 4 * ‖z‖ ^ 2)
    have hδ_gt : a - b < δ := by
      have hsq : (a - b) ^ 2 < (a - b) ^ 2 + 4 * ‖z‖ ^ 2 := by nlinarith [sq_pos_of_pos hz_pos]
      calc a - b ≤ |a - b| := le_abs_self _
        _ = Real.sqrt ((a - b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < δ := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hδ_pos : 0 < δ := by linarith
    let c : ℝ := Real.sqrt ((1 + (a - b) / δ) / 2)
    let s : ℝ := Real.sqrt ((1 - (a - b) / δ) / 2)
    have hfrac_le : |a - b| / δ < 1 := by
      rw [div_lt_one hδ_pos]
      calc |a - b| = Real.sqrt ((a - b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < δ := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hz_pos])
    have habs_lt : (a - b) / δ < 1 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (le_abs_self _) hδ_pos.le) hfrac_le
    have habs_gt : -1 < (a - b) / δ := by
      have h2 : -(a - b) / δ < 1 :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (neg_le_abs _) hδ_pos.le) hfrac_le
      rw [neg_div] at h2
      linarith
    have hc_arg : 0 < (1 + (a - b) / δ) / 2 := by linarith
    have hs_arg : 0 < (1 - (a - b) / δ) / 2 := by linarith
    have hc2 : c ^ 2 = (1 + (a - b) / δ) / 2 := Real.sq_sqrt hc_arg.le
    have hs2 : s ^ 2 = (1 - (a - b) / δ) / 2 := Real.sq_sqrt hs_arg.le
    have hcs_sq : (c * s) ^ 2 = ‖z‖ ^ 2 / δ ^ 2 := by
      rw [mul_pow, hc2, hs2]
      have hδ2 : δ ^ 2 = (a - b) ^ 2 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hδ_pos.ne']
      nlinarith [hδ2]
    have hcs : c * s = ‖z‖ / δ := by
      have hlhs : 0 ≤ c * s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hrhs : 0 ≤ ‖z‖ / δ := div_nonneg (norm_nonneg _) hδ_pos.le
      rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs, hcs_sq, div_pow]
    let w : ℂ := z / (‖z‖ : ℂ)
    have hw_norm : w * star w = 1 := by
      have hn0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      simp only [w, div_eq_mul_inv, star_mul', star_inv₀, RCLike.star_def, Complex.conj_ofReal]
      rw [mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp [hn0]; push_cast; ring
    have hw_star : star w * w = 1 := by rw [mul_comm, hw_norm]
    let u₀₀ : ℂ := (c : ℂ)
    let u₀₁ : ℂ := (s : ℂ) * w
    let u₁₀ : ℂ := -(s : ℂ) * star w
    let u₁₁ : ℂ := (c : ℂ)
    have hsc : star (c : ℂ) = (c : ℂ) := by simp
    have hss : star (s : ℂ) = (s : ℂ) := by simp
    have hunit_0 : star u₀₀ * u₀₀ + star u₁₀ * u₁₀ = 1 := by
      have hexpr : star u₀₀ * u₀₀ + star u₁₀ * u₁₀ =
          (c : ℂ) ^ 2 + (s : ℂ) ^ 2 * (w * star w) := by
        simp only [u₀₀, u₁₀, star_mul', star_neg, star_star, hsc, hss]; ring
      rw [hexpr, hw_norm, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_add, hc2, hs2]
      rw [show (1 + (a - b) / δ) / 2 + (1 - (a - b) / δ) / 2 = 1 by ring, Complex.ofReal_one]
    have hunit_1 : star u₀₁ * u₀₁ + star u₁₁ * u₁₁ = 1 := by
      have hexpr : star u₀₁ * u₀₁ + star u₁₁ * u₁₁ =
          (s : ℂ) ^ 2 * (star w * w) + (c : ℂ) ^ 2 := by
        simp only [u₀₁, u₁₁, star_mul', hsc, hss]; ring
      rw [hexpr, hw_star, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_add, hs2, hc2]
      rw [show (1 - (a - b) / δ) / 2 + (1 + (a - b) / δ) / 2 = 1 by ring, Complex.ofReal_one]
    have hunit_c : star u₀₀ * u₀₁ + star u₁₀ * u₁₁ = 0 := by
      simp only [u₀₀, u₀₁, u₁₀, u₁₁, star_mul', star_neg, star_star, hsc, hss]
      ring
    let V : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r c' ↦
      if r = i then (if c' = i then u₀₀ else if c' = j then u₀₁ else 0)
      else if r = j then (if c' = i then u₁₀ else if c' = j then u₁₁ else 0)
      else if r = c' then 1 else 0
    have hVmem := twoByTwoUnitary_mem i j hij u₀₀ u₀₁ u₁₀ u₁₁ hunit_0 hunit_1 hunit_c
    have hdiag_V := twoByTwo_diag_eq (ρ := ρ) hij V rfl
    have hineq := hpass V hVmem
    rw [re_trace_mul_systemHamiltonianMatrix, re_trace_mul_systemHamiltonianMatrix] at hineq
    have htr_same : (V * ρ * Vᴴ) i i + (V * ρ * Vᴴ) j j = ρ i i + ρ j j := by
      rw [hdiag_V.2.1, hdiag_V.2.2]
      have hww : w * star w = 1 := hw_norm
      have hww' : star w * w = 1 := hw_star
      have hcs2 : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hc2, hs2]
        rw [show (1 + (a - b) / δ) / 2 + (1 - (a - b) / δ) / 2 = 1 by ring, Complex.ofReal_one]
      have hexpr : u₀₀ * ρ i i * star u₀₀ + u₀₀ * ρ i j * star u₀₁ +
            u₀₁ * ρ j i * star u₀₀ + u₀₁ * ρ j j * star u₀₁ +
            (u₁₀ * ρ i i * star u₁₀ + u₁₀ * ρ i j * star u₁₁ +
            u₁₁ * ρ j i * star u₁₀ + u₁₁ * ρ j j * star u₁₁) =
          ((c : ℂ) ^ 2 + (s : ℂ) ^ 2 * (star w * w)) * ρ i i +
            ((c : ℂ) ^ 2 + (s : ℂ) ^ 2 * (w * star w)) * ρ j j := by
        simp only [u₀₀, u₀₁, u₁₀, u₁₁, star_mul', star_neg, star_star, hsc, hss]
        ring
      rw [hexpr, hww, hww', mul_one, hcs2]
      ring
    have hVii : ((V * ρ * Vᴴ) i i).re = (a + b + δ) / 2 := by
      rw [hdiag_V.2.1, ha_eq, hb_eq, hji_eq]
      have hz_eq : z = (‖z‖ : ℂ) * w := by
        have hn0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        dsimp [w]; field_simp [hn0]
      have hsn : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := by simp
      have hz_w : z * star w = (‖z‖ : ℂ) := by
        conv_lhs => rw [hz_eq]
        rw [mul_assoc, hw_norm, mul_one]
      have hw_z : w * star z = (‖z‖ : ℂ) := by
        conv_lhs => rw [hz_eq, star_mul', hsn, mul_comm, mul_assoc, hw_star, mul_one]
      have hterm : (u₀₀ * (a : ℂ) * star u₀₀ + u₀₀ * z * star u₀₁ +
          u₀₁ * star z * star u₀₀ + u₀₁ * (b : ℂ) * star u₀₁) =
          (((c ^ 2 * a + s ^ 2 * b + 2 * (c * s) * ‖z‖ : ℝ) : ℂ)) := by
        have hexpr : u₀₀ * (a : ℂ) * star u₀₀ + u₀₀ * z * star u₀₁ +
            u₀₁ * star z * star u₀₀ + u₀₁ * (b : ℂ) * star u₀₁ =
            (c : ℂ) ^ 2 * (a : ℂ) + (s : ℂ) ^ 2 * (b : ℂ) * (w * star w) +
              (c : ℂ) * (s : ℂ) * (z * star w + w * star z) := by
          simp only [u₀₀, u₀₁, star_mul', hsc, hss]; ring
        rw [hexpr, hz_w, hw_z, hw_norm, mul_one]
        push_cast; ring
      rw [hterm, Complex.ofReal_re]
      have hδ2 : δ ^ 2 = (a - b) ^ 2 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [hc2, hs2, hcs]
      field_simp [hδ_pos.ne']
      nlinarith [hδ2]
    have hVjj : ((V * ρ * Vᴴ) j j).re = (a + b - δ) / 2 := by
      have hre := congrArg Complex.re htr_same
      simp only [Complex.add_re] at hre
      change ((V * ρ * Vᴴ) i i).re + ((V * ρ * Vᴴ) j j).re = a + b at hre
      linarith
    have hdiff : ∑ k : Fin d, ε k * ((V * ρ * Vᴴ) k k).re - ∑ k : Fin d, ε k * (ρ k k).re =
        (ε j - ε i) * ((a - δ - b) / 2) := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (ε k * ((V * ρ * Vᴴ) k k).re - ε k * (ρ k k).re) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          rw [hdiag_V.1 k hki hkj, sub_self]
      rw [hrest, add_zero, hVii, hVjj]
      change ε i * ((a + b + δ) / 2) - ε i * a + (ε j * ((a + b - δ) / 2) - ε j * b) = _
      ring
    have hneg : (ε j - ε i) * ((a - δ - b) / 2) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr (hε hlt)) (by linarith)
    linarith
  · rintro ⟨hdiag, hanti⟩ V hVmem
    by_cases hd0 : d = 0
    · subst hd0; simp
    have : NeZero d := ⟨hd0⟩
    rw [re_trace_mul_systemHamiltonianMatrix, re_trace_mul_systemHamiltonianMatrix]
    simp_rw [← population_apply]
    have hρ_diag : ρ = Matrix.diagonal (fun k ↦ (population ρ k : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have him : (ρ i i).im = 0 :=
          Complex.conj_eq_iff_im.mp (by simpa using hρ.isHermitian.apply i i)
        simp [Complex.ext_iff, population_apply, him]
      · simp [hdiag hij, hij]
    have hVdiag : ∀ j : Fin d, population (V * ρ * Vᴴ) j =
        ∑ k : Fin d, Complex.normSq (V j k) * population ρ k := fun j ↦ by
      rw [population_apply]
      conv_lhs => rw [hρ_diag]
      exact conj_diagonal_re_diag (population ρ) V j
    simp_rw [hVdiag]
    have hsum_eq : ∑ j : Fin d, population ρ j =
        ∑ j : Fin d, ∑ k : Fin d, Complex.normSq (V j k) * population ρ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, unitary_diag_normSq_sum_col hVmem k, one_mul]
    refine energy_rearrangement_antitone hε.monotone hsum_eq fun s ↦ ?_
    have hsplit : (∑ j : Fin d, if j.1 ≤ s.1 then
          ∑ k : Fin d, Complex.normSq (V j k) * population ρ k else 0) =
        ∑ k : Fin d, (∑ j : Fin d, if j.1 ≤ s.1 then Complex.normSq (V j k) else 0) *
          population ρ k := by
      have hite : ∀ j : Fin d, (if j.1 ≤ s.1 then
            ∑ k : Fin d, Complex.normSq (V j k) * population ρ k else 0) =
          ∑ k : Fin d, (if j.1 ≤ s.1 then Complex.normSq (V j k) else 0) * population ρ k :=
        fun j ↦ by by_cases hj : j.1 ≤ s.1 <;> simp [hj]
      simp_rw [hite]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hsplit]
    let a : Fin d → ℝ := fun k ↦ ∑ j : Fin d, if j.1 ≤ s.1 then Complex.normSq (V j k) else 0
    refine sum_weighted_le_sum_prefix a (population ρ)
      (fun k ↦ Finset.sum_nonneg fun j _ ↦ by
        by_cases hj : j.1 ≤ s.1 <;> simp [hj, Complex.normSq_nonneg])
      (fun k ↦ (Finset.sum_le_sum fun j _ ↦ by
        by_cases hj : j.1 ≤ s.1 <;> simp [hj, Complex.normSq_nonneg]).trans
        (unitary_diag_normSq_sum_col hVmem k).le)
      hanti s ?_
    calc ∑ k : Fin d, a k
      _ = ∑ j : Fin d, ∑ k : Fin d, if j.1 ≤ s.1 then Complex.normSq (V j k) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin d, if j.1 ≤ s.1 then ∑ k : Fin d, Complex.normSq (V j k) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 ≤ s.1 <;> simp [hj]
      _ = ∑ j : Fin d, if j.1 ≤ s.1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : j.1 ≤ s.1 <;> simp [hj, unitary_diag_normSq_sum_row hVmem j]
      _ = (s.1 + 1 : ℝ) := by
          rw [← Finset.sum_filter]
          have hbij : (∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≤ s.1), (1 : ℝ)) =
              ∑ _n ∈ Finset.range (s.1 + 1), (1 : ℝ) :=
            Finset.sum_bij' (fun j _ ↦ j.1)
              (fun n hn ↦ ⟨n, Nat.lt_of_lt_of_le (Finset.mem_range.mp hn)
                (Nat.succ_le_of_lt s.isLt)⟩)
              (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              (fun n hn ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩)
              (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl

/-- Zero-temperature upper heat flow formula for any probability vector $\sum_j p_j = 1$:
$Q_{\mathrm{A}}^+(p, 0) = \sum_{j < d - 1} (p_j - 1/d)(\varepsilon_{d-1} - \varepsilon_j)$. -/
theorem upperHeatFlow_zero_eq_sum_gaps {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hp1 : ∑ j : Fin d, p j = 1) :
    upperHeatFlow ε p 0 =
      ∑ j : Fin d, if j.1 + 1 < d then (p j - (d : ℝ)⁻¹) * (ε (lastIdx d) - ε j) else 0 := by
  rw [upperHeatFlow_zero_of_sum_eq_one ε hp1]
  simp_rw [one_div]
  have hconst : ∑ j : Fin d, ε (lastIdx d) * ((d : ℝ)⁻¹ - p j) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hp1]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp [hd0]
  have heq : ∑ j : Fin d, ε j * ((d : ℝ)⁻¹ - p j) =
      ∑ j : Fin d, (p j - (d : ℝ)⁻¹) * (ε (lastIdx d) - ε j) := by
    have hdiff : ∑ j : Fin d, (p j - (d : ℝ)⁻¹) * (ε (lastIdx d) - ε j) -
        ∑ j : Fin d, ε j * ((d : ℝ)⁻¹ - p j) =
        -(∑ j : Fin d, ε (lastIdx d) * ((d : ℝ)⁻¹ - p j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hconst, neg_zero] at hdiff
    linarith
  rw [heq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 + 1 < d
  · rw [ite_eq_left hj]
  · obtain rfl : j = lastIdx d := Fin.ext (by
      have hjlt := j.isLt; simp only [val_lastIdx]; omega)
    simp

private lemma chebyshev_identity {d : ℕ} (a b : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, (a i - a j) * (b i - b j) =
      2 * ((d : ℝ) * ∑ j : Fin d, a j * b j - (∑ j : Fin d, a j) * (∑ j : Fin d, b j)) := by
  have hexp : ∀ i j : Fin d,
      (a i - a j) * (b i - b j) = a i * b i - a i * b j - a j * b i + a j * b j :=
    fun i j ↦ by ring
  have hsplit : ∑ i : Fin d, ∑ j : Fin d, (a i - a j) * (b i - b j) =
      (∑ i : Fin d, ∑ _j : Fin d, a i * b i) - (∑ i : Fin d, ∑ j : Fin d, a i * b j) -
        (∑ i : Fin d, ∑ j : Fin d, a j * b i) + (∑ _i : Fin d, ∑ j : Fin d, a j * b j) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin d, ∑ _j : Fin d, a i * b i) = (d : ℝ) * ∑ i : Fin d, a i * b i := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : (∑ i : Fin d, ∑ j : Fin d, a i * b j) = (∑ i : Fin d, a i) * (∑ j : Fin d, b j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]
  have h3 : (∑ i : Fin d, ∑ j : Fin d, a j * b i) = (∑ j : Fin d, a j) * (∑ i : Fin d, b i) := by
    rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have h4 : (∑ _i : Fin d, ∑ j : Fin d, a j * b j) = (d : ℝ) * ∑ j : Fin d, a j * b j := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, h1, h2, h3, h4]; ring

/-- Nonnegativity and sharp positivity of `stateContactTemperature` for passive states other than
the ground state, including maximally mixed boundary disclosure. -/
theorem corollary_passive_stateContactTemperature {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hpass : IsPassiveState ε ρ)
    (hng : ρ ≠ eigenstateDensity 0) :
    0 ≤ stateContactTemperature ε ρ ∧
      (0 < stateContactTemperature ε ρ ↔ ρ ≠ ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  obtain ⟨hdiag, hanti⟩ := (isPassiveState_iff hε hρ).mp hpass
  have hp_last_ne : ρ ≠ eigenstateDensity (lastIdx d) := by
    intro hlast
    have h01 : population ρ (lastIdx d) ≤ population ρ 0 :=
      hanti (Fin.zero_le (lastIdx d))
    have h1 : population ρ (lastIdx d) = 1 :=
      (eq_eigenstateDensity_iff_population_eq_one hρ (lastIdx d)).mp hlast
    have hsum := sum_population_eq_one hρ
    have hnonneg := population_nonneg hρ.posSemidef
    have h0_le : population ρ 0 + population ρ (lastIdx d) ≤ 1 := by
      have h0_ne_last : (0 : Fin d) ≠ lastIdx d := by
        intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, val_lastIdx] at hv; omega
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({0, lastIdx d} : Finset (Fin d)) ⊆ Finset.univ from Finset.subset_univ _)
        (fun j _ _ ↦ hnonneg j)
      rw [Finset.sum_pair h0_ne_last] at hsub; linarith
    linarith
  have hne := (isNonExtremalPopulations_population_iff hρ).mpr ⟨hng, hp_last_ne⟩
  have hlt := exists_lt_last_pos_of_isNonExtremalPopulations hne
  have hgt := exists_pos_idx_pos_of_isNonExtremalPopulations hne
  have hp_sum := sum_population_eq_one hρ
  have hQ0_nonneg : 0 ≤ extendedHeatFlow ε (population ρ) 0 := by
    rw [extendedHeatFlow_of_nonpos _ _ le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero,
      upperHeatFlow_zero_of_sum_eq_one ε hp_sum]
    simp only [one_div]
    have hcheb : (d : ℝ) * ∑ j : Fin d, ε j * population ρ j ≤
        (∑ j : Fin d, ε j) * (∑ j : Fin d, population ρ j) := by
      have hdouble := chebyshev_identity ε (population ρ)
      have hsum_nonpos : ∑ i : Fin d, ∑ j : Fin d,
          (ε i - ε j) * (population ρ i - population ρ j) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ by
          rcases le_total i j with hij | hij
          · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hε.monotone hij))
              (sub_nonneg.mpr (hanti hij))
          · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hε.monotone hij))
              (sub_nonpos.mpr (hanti hij))
      linarith
    have hnonpos : (d : ℝ) * ∑ j : Fin d, ε j * population ρ j -
        (∑ j : Fin d, ε j) * (∑ j : Fin d, population ρ j) ≤ 0 := by linarith
    have hd_pos : (0 : ℝ) < d := by positivity
    rw [hp_sum, mul_one] at hnonpos
    have hdiv : ∑ j : Fin d, ε j * ((d : ℝ)⁻¹ - population ρ j) =
        ((∑ j : Fin d, ε j) - (d : ℝ) * ∑ j : Fin d, ε j * population ρ j) / (d : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      field_simp [hd_pos.ne']
    rw [hdiv]
    exact div_nonneg (by linarith) hd_pos.le
  have hQ0_pos_iff : 0 < extendedHeatFlow ε (population ρ) 0 ↔
      ρ ≠ ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have heq_iff : extendedHeatFlow ε (population ρ) 0 = 0 ↔
        ρ = ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [extendedHeatFlow_of_nonpos _ _ le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero,
        upperHeatFlow_zero_of_sum_eq_one ε hp_sum]
      simp only [one_div]
      constructor
      · intro h0
        have hcheb_eq : ∑ i : Fin d, ∑ j : Fin d,
            (ε i - ε j) * (population ρ i - population ρ j) = 0 := by
          have hid := chebyshev_identity ε (population ρ)
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          have h0' : ∑ j : Fin d, ε j = (d : ℝ) * ∑ j : Fin d, ε j * population ρ j := by
            have hmul := congrArg (fun x ↦ (d : ℝ) * x) h0
            simp only [mul_zero, Finset.mul_sum] at hmul
            have hlhs : ∑ x : Fin d, (d : ℝ) * (ε x * ((d : ℝ)⁻¹ - population ρ x)) =
                (∑ x : Fin d, ε x) - (d : ℝ) * ∑ x : Fin d, ε x * population ρ x := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ ↦ ?_; field_simp [hd0]
            linarith
          rw [hid, hp_sum, mul_one, h0', sub_self, mul_zero]
        have hnonpos : ∀ i j : Fin d, (ε i - ε j) * (population ρ i - population ρ j) ≤ 0 :=
          fun i j ↦ by
            rcases le_total i j with hij | hij
            · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hε.monotone hij))
                (sub_nonneg.mpr (hanti hij))
            · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hε.monotone hij))
                (sub_nonpos.mpr (hanti hij))
        have hpair : ∀ i j : Fin d, (ε i - ε j) * (population ρ i - population ρ j) = 0 := by
          have hneg : ∑ i : Fin d, ∑ j : Fin d,
              -((ε i - ε j) * (population ρ i - population ρ j)) = 0 := by
            simp_rw [Finset.sum_neg_distrib, hcheb_eq, neg_zero]
          intro i j
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
            Finset.sum_nonneg fun b _ ↦ neg_nonneg.mpr (hnonpos a b)).mp hneg i (Finset.mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
            neg_nonneg.mpr (hnonpos i b)).mp h1 j (Finset.mem_univ j)
          linarith
        have hpop_const : ∀ i : Fin d, population ρ i = (d : ℝ)⁻¹ := fun i ↦ by
          have hpi : ∀ j : Fin d, population ρ j = population ρ i := fun j ↦ by
            by_cases hij : i = j
            · subst hij; rfl
            · have hmul := hpair i j
              rcases mul_eq_zero.mp hmul with heps | hp
              · exact (hij (hε.injective (sub_eq_zero.mp heps))).elim
              · linarith
          have hsum_i : (d : ℝ) * population ρ i = 1 := by
            calc (d : ℝ) * population ρ i = ∑ _j : Fin d, population ρ i := by simp
              _ = ∑ j : Fin d, population ρ j := Finset.sum_congr rfl fun j _ ↦ (hpi j).symm
              _ = 1 := hp_sum
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          field_simp [hd0]; linarith
        ext i j
        by_cases hij : i = j
        · subst hij
          have him : (ρ i i).im = 0 :=
            Complex.conj_eq_iff_im.mp (by simpa using hρ.isHermitian.apply i i)
          apply Complex.ext
          · simp [← population_apply, hpop_const i]
          · simp [him]
        · simp [hdiag hij, Matrix.one_apply_ne hij]
      · rintro rfl
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [population_apply]
    constructor
    · intro hpos hmax; exact hpos.ne' (heq_iff.mpr hmax)
    · intro hne_max; exact lt_of_le_of_ne hQ0_nonneg (Ne.symm (mt heq_iff.mp hne_max))
  have hnonneg_ct : 0 ≤ stateContactTemperature ε ρ := by
    rw [stateContactTemperature_def]
    by_contra! hlt_ct
    have hlt_flow := (contactTemperature_neg_iff hε
      (isNonExtremalPopulations_iff.mp hne).1 hlt hgt).mp hlt_ct
    linarith
  refine ⟨hnonneg_ct, ?_⟩
  rw [stateContactTemperature_def]
  exact (contactTemperature_pos_iff hε
    (isNonExtremalPopulations_iff.mp hne).1 hlt hgt).trans hQ0_pos_iff

/-- Existence of active states with strictly positive contact temperature in every dimension
$d \ge 2$: both off-diagonal coherent states (all $d \ge 2$) and
diagonal population-inverted states ($d \ge 3$). -/
theorem exists_activeState_pos_contactTemperature {d : ℕ} (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    (∃ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.IsDensityMatrix ∧ IsActiveState ε ρ ∧
      0 < stateContactTemperature ε ρ) ∧
    (3 ≤ d → ∃ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.IsDensityMatrix ∧ ρ.IsDiag ∧
      IsActiveState ε ρ ∧ 0 < stateContactTemperature ε ρ) := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · let γ := systemGibbs ε (1 : ℝ)
    let j₀ : Fin d := 0
    let j₁ : Fin d := ⟨1, by omega⟩
    let δ : ℝ := Real.sqrt (population γ j₀ * population γ j₁) / 2
    let ρ : Matrix (Fin d) (Fin d) ℂ :=
      γ + (δ : ℂ) • (Matrix.single j₀ j₁ (1 : ℂ) + Matrix.single j₁ j₀ (1 : ℂ))
    have hpos_pop : ∀ j : Fin d, 0 < population γ j := fun j ↦ by
      rw [population_systemGibbs]
      exact div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    have hδ_pos : 0 < δ := by
      have := hpos_pop j₀
      have := hpos_pop j₁
      positivity
    have hj01 : j₀ ≠ j₁ := by
      intro h; have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hγh := (posDef_systemGibbs ε 1).isHermitian
    have hherm : ρ.IsHermitian := by
      ext a b
      simp only [ρ, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, star_add, star_mul', RCLike.star_def,
        Complex.conj_ofReal]
      have hγh_ab : (starRingEnd ℂ) (γ b a) = γ a b := hγh.apply a b
      rw [hγh_ab]
      by_cases h1 : a = j₀ ∧ b = j₁
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hj01, hj01.symm]
      · by_cases h2 : a = j₁ ∧ b = j₀
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hj01, hj01.symm]
        · have hb1 : ¬ (j₀ = b ∧ j₁ = a) := fun h ↦ h2 ⟨h.2.symm, h.1.symm⟩
          have hb2 : ¬ (j₁ = b ∧ j₀ = a) := fun h ↦ h1 ⟨h.2.symm, h.1.symm⟩
          have ha1 : ¬ (j₀ = a ∧ j₁ = b) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
          have ha2 : ¬ (j₁ = a ∧ j₀ = b) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
          simp [hb1, hb2, ha1, ha2]
    have htr : ρ.trace = 1 := by
      have ht1 : (Matrix.single j₀ j₁ (1 : ℂ)).trace = 0 := by
        simp [Matrix.trace, hj01]
      have ht2 : (Matrix.single j₁ j₀ (1 : ℂ)).trace = 0 := by
        simp [Matrix.trace, hj01.symm]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add, ht1, ht2, add_zero, smul_zero,
        add_zero, (isDensityMatrix_systemGibbs ε 1).trace]
    have hpsd : ρ.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hherm, fun v ↦ ?_⟩
      have hγ_diag : γ = Matrix.diagonal (fun j ↦ (population γ j : ℂ)) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          rw [Matrix.diagonal_apply_eq]
          have him : (γ a a).im = 0 := by
            have := congrArg Complex.im (hγh.apply a a)
            simp only [RCLike.star_def, Complex.conj_im] at this
            linarith
          exact Complex.ext (by rw [population_apply]; rfl) him
        · simp [γ, hab]
      have hq_diag : star v ⬝ᵥ γ.mulVec v =
          ((∑ j : Fin d, population γ j * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hγ_diag]
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
          Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hn : ((‖v j‖ : ℂ) ^ 2) = star (v j) * v j := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          rfl
        rw [hn, RCLike.star_def]
        ring
      have hq_off : star v ⬝ᵥ
            (Matrix.single j₀ j₁ (1 : ℂ) + Matrix.single j₁ j₀ (1 : ℂ)).mulVec v =
          ((2 * (star (v j₀) * v j₁).re : ℝ) : ℂ) := by
        have hsing : ∀ (a b : Fin d), star v ⬝ᵥ (Matrix.single a b (1 : ℂ)).mulVec v =
            star (v a) * v b := fun a b ↦ by
          rw [dotProduct, Finset.sum_eq_single a]
          · simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.star_apply]
            rw [Finset.sum_eq_single b]
            · simp
            · intro y _ hyb; simp [hyb.symm]
            · intro hb; exact (hb (Finset.mem_univ b)).elim
          · intro x _ hxa
            have hmv : (Matrix.single a b (1 : ℂ)).mulVec v x = 0 := by
              simp [Matrix.mulVec, dotProduct, hxa.symm]
            simp [hmv]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [Matrix.add_mulVec, dotProduct_add, hsing j₀ j₁, hsing j₁ j₀]
        have hc : star (star (v j₀) * v j₁) = star (v j₁) * v j₀ := by
          simp [star_mul', mul_comm]
        apply Complex.ext
        · have hre := congrArg Complex.re hc
          simp only [RCLike.star_def, Complex.conj_re] at hre
          simp [hre]; ring
        · have him := congrArg Complex.im hc
          simp only [RCLike.star_def, Complex.conj_im] at him
          simp only [Complex.add_im, Complex.ofReal_im, RCLike.star_def] at him ⊢
          linarith
      have hmul : star v ⬝ᵥ ρ.mulVec v =
          (((∑ j : Fin d, population γ j * ‖v j‖ ^ 2) +
            2 * δ * (star (v j₀) * v j₁).re : ℝ) : ℂ) := by
        rw [show ρ = γ + (δ : ℂ) • (Matrix.single j₀ j₁ (1 : ℂ) + Matrix.single j₁ j₀ (1 : ℂ))
          from rfl]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          hq_diag, hq_off, smul_eq_mul]
        push_cast; ring
      rw [hmul, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      have hpair : population γ j₀ * ‖v j₀‖ ^ 2 + population γ j₁ * ‖v j₁‖ ^ 2 ≤
          ∑ j : Fin d, population γ j * ‖v j‖ ^ 2 := by
        calc population γ j₀ * ‖v j₀‖ ^ 2 + population γ j₁ * ‖v j₁‖ ^ 2
          _ = ∑ j ∈ ({j₀, j₁} : Finset (Fin d)), population γ j * ‖v j‖ ^ 2 :=
              (Finset.sum_pair (f := fun j ↦ population γ j * ‖v j‖ ^ 2) hj01).symm
          _ ≤ ∑ j : Fin d, population γ j * ‖v j‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ ↦ mul_nonneg (hpos_pop j).le (sq_nonneg _)
      have habs : |(star (v j₀) * v j₁).re| ≤ ‖v j₀‖ * ‖v j₁‖ := by
        calc |(star (v j₀) * v j₁).re|
          _ ≤ ‖star (v j₀) * v j₁‖ := Complex.abs_re_le_norm _
          _ = ‖v j₀‖ * ‖v j₁‖ := by rw [norm_mul, norm_star]
      have hlow : -(‖v j₀‖ * ‖v j₁‖) ≤ (star (v j₀) * v j₁).re := (abs_le.mp habs).1
      have h2δ : 2 * δ = Real.sqrt (population γ j₀) * Real.sqrt (population γ j₁) := by
        dsimp only [δ]
        rw [Real.sqrt_mul (hpos_pop j₀).le]; ring
      have ham : 2 * (Real.sqrt (population γ j₀) * ‖v j₀‖) *
            (Real.sqrt (population γ j₁) * ‖v j₁‖) ≤
          (Real.sqrt (population γ j₀) * ‖v j₀‖) ^ 2 +
            (Real.sqrt (population γ j₁) * ‖v j₁‖) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (population γ j₀) * ‖v j₀‖ -
          Real.sqrt (population γ j₁) * ‖v j₁‖)]
      have hs0 : Real.sqrt (population γ j₀) ^ 2 = population γ j₀ :=
        Real.sq_sqrt (hpos_pop j₀).le
      have hs1 : Real.sqrt (population γ j₁) ^ 2 = population γ j₁ :=
        Real.sq_sqrt (hpos_pop j₁).le
      have hcross : 2 * δ * (‖v j₀‖ * ‖v j₁‖) ≤
          population γ j₀ * ‖v j₀‖ ^ 2 + population γ j₁ * ‖v j₁‖ ^ 2 := by
        rw [h2δ]
        have hsq0 : (Real.sqrt (population γ j₀) * ‖v j₀‖) ^ 2 =
            population γ j₀ * ‖v j₀‖ ^ 2 := by
          rw [mul_pow, hs0]
        have hsq1 : (Real.sqrt (population γ j₁) * ‖v j₁‖) ^ 2 =
            population γ j₁ * ‖v j₁‖ ^ 2 := by
          rw [mul_pow, hs1]
        have hprod_nn : 0 ≤ Real.sqrt (population γ j₀) * ‖v j₀‖ *
            (Real.sqrt (population γ j₁) * ‖v j₁‖) := by positivity
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * δ)]
    have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩
    have hact : IsActiveState ε ρ := by
      intro hpass
      obtain ⟨hdiag, _⟩ := (isPassiveState_iff hε hρ_dm).mp hpass
      have h0 : ρ j₀ j₁ = 0 := hdiag hj01
      have hval : ρ j₀ j₁ = (δ : ℂ) := by
        simp [ρ, γ, hj01, hj01.symm]
      rw [hval, Complex.ofReal_eq_zero] at h0
      linarith
    have hpop_eq : population ρ = population γ := by
      ext j
      rw [population_apply, population_apply]
      have h01 : Matrix.single j₀ j₁ (1 : ℂ) j j = 0 := by
        simp [show ¬ (j₀ = j ∧ j₁ = j) from fun h ↦ hj01 (h.1.trans h.2.symm)]
      have h10 : Matrix.single j₁ j₀ (1 : ℂ) j j = 0 := by
        simp [show ¬ (j₁ = j ∧ j₀ = j) from fun h ↦ hj01 (h.2.trans h.1.symm)]
      simp only [ρ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h01, h10, add_zero, mul_zero]
    have hct : stateContactTemperature ε ρ = 1 := by
      rw [stateContactTemperature_def, hpop_eq, ← stateContactTemperature_def]
      exact stateContactTemperature_systemGibbs hd hε 1
    exact ⟨ρ, hρ_dm, hact, by linarith⟩
  · intro hd3
    let j₀ : Fin d := 0
    let j₁ : Fin d := ⟨1, by omega⟩
    let j₂ : Fin d := lastIdx d
    have hj01 : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hj02 : j₀ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₂] at this; omega
    have hj12 : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₁, j₂] at this; omega
    let δ : ℝ := (1 : ℝ) / (4 * (d : ℝ))
    have hd_pos : (0 : ℝ) < d := by positivity
    have hδ_pos : 0 < δ := by positivity
    let p : Fin d → ℝ := fun j ↦
      (d : ℝ)⁻¹ + if j = j₀ then δ else if j = j₁ then 2 * δ else if j = j₂ then -(3 * δ) else 0
    have hp_pos : ∀ j : Fin d, 0 < p j := fun j ↦ by
      dsimp only [p]
      have h4 : (d : ℝ)⁻¹ = 4 * δ := by dsimp [δ]; field_simp [hd_pos.ne']
      rw [h4]
      split_ifs <;> linarith
    have hp_sum : ∑ j : Fin d, p j = 1 := by
      simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hd_pos.ne']
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _
          (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase j₀).erase j₁) _
          (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj02.symm, Finset.mem_univ j₂⟩⟩)]
      have h0 : ∑ j ∈ ((Finset.univ.erase j₀).erase j₁).erase j₂,
          (if j = j₀ then δ else if j = j₁ then 2 * δ else if j = j₂ then -(3 * δ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj2 := (Finset.mem_erase.mp hj).1
          have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
          simp [hj0, hj1, hj2]
      simp [hj01.symm, hj02.symm, hj12.symm, h0]; ring
    let ρ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (p j : ℂ)
    have hρ_herm : ρ.IsHermitian := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [ρ]
      · simp [ρ, hab, Ne.symm hab]
    have hρ_psd : ρ.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hρ_herm, fun v ↦ ?_⟩
      have hsum_v : star v ⬝ᵥ ρ.mulVec v = ((∑ j : Fin d, p j * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [ρ, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hn : ((‖v j‖ : ℂ) ^ 2) = star (v j) * v j := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          rfl
        rw [hn, RCLike.star_def]; ring
      rw [hsum_v, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos j).le (sq_nonneg _), rfl⟩
    have hρ_tr : ρ.trace = 1 := by
      simp [ρ, Matrix.trace, ← Complex.ofReal_sum, hp_sum]
    have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ_psd, hρ_tr⟩
    have hρ_diag : ρ.IsDiag := Matrix.isDiag_diagonal _
    have hpop : population ρ = p := by
      ext j; simp [population_apply, ρ]
    have hact : IsActiveState ε ρ := by
      intro hpass
      obtain ⟨_, hanti⟩ := (isPassiveState_iff hε hρ_dm).mp hpass
      have hle := hanti (show j₀ ≤ j₁ from Fin.zero_le j₁)
      rw [hpop] at hle
      dsimp only [p] at hle
      simp [hj01.symm] at hle
      linarith
    have hQ0 : 0 < upperHeatFlow ε (population ρ) 0 := by
      rw [hpop, upperHeatFlow_zero_eq_sum_gaps hp_sum]
      have h0lt : j₀.1 + 1 < d := by simp [j₀]; omega
      have h1lt : j₁.1 + 1 < d := by simp [j₁]; omega
      have h2nlt : ¬ j₂.1 + 1 < d := by dsimp [j₂]; rw [val_lastIdx]; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _
          (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
          (if j.1 + 1 < d then (p j - (d : ℝ)⁻¹) * (ε (lastIdx d) - ε j) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 := (Finset.mem_erase.mp hj).1
          have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          by_cases hjlt : j.1 + 1 < d
          · have hj2 : j ≠ j₂ := fun h ↦ h2nlt (h ▸ hjlt)
            simp [p, hj0, hj1, hj2, hjlt]
          · simp [hjlt]
      simp only [h0lt, h1lt, ↓reduceIte, hrest, add_zero]
      have hp0_eq : p j₀ - (d : ℝ)⁻¹ = δ := by simp [p]
      have hp1_eq : p j₁ - (d : ℝ)⁻¹ = 2 * δ := by simp [p, hj01.symm]
      rw [hp0_eq, hp1_eq]
      have hg0 : 0 < ε (lastIdx d) - ε j₀ := sub_pos.mpr (hε (Fin.lt_def.mpr (by
        simp [j₀, val_lastIdx]; omega)))
      have hg1 : 0 < ε (lastIdx d) - ε j₁ := sub_pos.mpr (hε (Fin.lt_def.mpr (by
        simp [j₁, val_lastIdx]; omega)))
      nlinarith
    have hct : 0 < stateContactTemperature ε ρ := by
      rw [stateContactTemperature_def]
      exact (existsUnique_pos_upperHeatFlow_eq_zero hε (fun j ↦ (hpop ▸ hp_pos j).le)
        ⟨j₀, by simp [j₀]; omega, by rw [hpop]; exact hp_pos j₀⟩
        ⟨j₁, by simp [j₁], by rw [hpop]; exact hp_pos j₁⟩ hQ0).2.2
    exact ⟨ρ, hρ_dm, hρ_diag, hact, hct⟩

/-- Qubit (`d = 2`) zero-temperature equivalence (Sec. 3.1 example, L385–386):
$Q_{\mathrm{A}}(0) \ge 0 \iff p_0 \ge p_1$ and $Q_{\mathrm{A}}(0) = 0 \iff p_0 = p_1$. -/
theorem qubit_upperHeatFlow_zero_iff {ε p : Fin 2 → ℝ} (hε : StrictMono ε)
    (hp1 : ∑ j : Fin 2, p j = 1) :
    (0 ≤ upperHeatFlow ε p 0 ↔ p 1 ≤ p 0) ∧
      (upperHeatFlow ε p 0 = 0 ↔ p 0 = p 1) := by
  have hgap : 0 < ε 1 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 2) < 1))
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp1
  have hq : upperHeatFlow ε p 0 = (p 0 - p 1) * (ε 1 - ε 0) / 2 := by
    rw [upperHeatFlow_zero_eq_sum_gaps hp1, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.reduceAdd, Nat.one_lt_ofNat, ↓reduceIte, lastIdx_def,
      Fin.val_one, lt_self_iff_false, add_zero]
    have hfin1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hp0' : p 0 - (2 : ℝ)⁻¹ = (p 0 - p 1) / 2 := by linarith
    rw [hfin1]
    norm_cast
    rw [hp0']
    ring
  rw [hq]
  constructor
  · constructor
    · intro h
      have hmul : 0 ≤ (p 0 - p 1) * (ε 1 - ε 0) := by linarith
      linarith [nonneg_of_mul_nonneg_left hmul hgap]
    · intro hle
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) hgap.le) (by norm_num)
  · constructor
    · intro h
      have hmul : (p 0 - p 1) * (ε 1 - ε 0) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · linarith
    · intro heq; simp [heq]

/-- Qubit (`d = 2`) diagonal passivity characterization via contact temperature (Sec. 3.1 example,
L386): for a diagonal non-extremal qubit density matrix $\rho$,
$0 \le \beta_{\mathrm{c}}(\rho) \iff \mathrm{IsPassiveState}\ \varepsilon\ \rho$. -/
theorem qubit_stateContactTemperature_nonneg_iff_isPassiveState {ε : Fin 2 → ℝ} (hε : StrictMono ε)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) (hdiag : ρ.IsDiag)
    (h0 : ρ ≠ eigenstateDensity 0) (h1 : ρ ≠ eigenstateDensity (lastIdx 2)) :
    0 ≤ stateContactTemperature ε ρ ↔ IsPassiveState ε ρ := by
  have hne := (isNonExtremalPopulations_population_iff hρ).mpr ⟨h0, h1⟩
  have hlt := exists_lt_last_pos_of_isNonExtremalPopulations hne
  have hgt := exists_pos_idx_pos_of_isNonExtremalPopulations hne
  have hp0 := (isNonExtremalPopulations_iff.mp hne).1
  have hneg_iff : 0 ≤ stateContactTemperature ε ρ ↔
      0 ≤ extendedHeatFlow ε (population ρ) 0 := by
    rw [stateContactTemperature_def, ← not_lt, ← not_lt,
      contactTemperature_neg_iff hε hp0 hlt hgt]
  rw [hneg_iff, extendedHeatFlow_of_nonpos _ _ le_rfl,
    ← upperHeatFlow_zero_eq_lowerHeatFlow_zero,
    (qubit_upperHeatFlow_zero_iff hε (sum_population_eq_one hρ)).1,
    isPassiveState_iff hε hρ]
  refine ⟨fun hpop ↦ ⟨hdiag, fun i j hij ↦ ?_⟩, fun ⟨_, hanti⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    simpa [population_apply] using hpop
  · simpa [population_apply] using hanti (by decide : (0 : Fin 2) ≤ 1)

/-- Qutrit (`d = 3`) zero-temperature energy flow formula (Sec. 3.1 example, L386):
$Q_{\mathrm{A}}(0) = (p_0 - 1/3)(\varepsilon_2 - \varepsilon_0) + (p_1 - 1/3)(\varepsilon_2 -
\varepsilon_1)$. -/
theorem qutrit_upperHeatFlow_zero_eq (ε p : Fin 3 → ℝ) (hp1 : ∑ j : Fin 3, p j = 1) :
    upperHeatFlow ε p 0 = (p 0 - 1 / 3) * (ε 2 - ε 0) + (p 1 - 1 / 3) * (ε 2 - ε 1) := by
  rw [upperHeatFlow_zero_eq_sum_gaps hp1, Fin.sum_univ_three]
  simp [lastIdx_def, one_div]

/-- Qutrit (`d = 3`) general active state example (Sec. 3.1 example, L386–387): choosing
$0 \le p_0 < p_1$, $p_0 + p_1 \le 1$, and $\varepsilon_0 < \varepsilon_1 < \varepsilon_2$ with
$(p_0 - 1/3)(\varepsilon_2 - \varepsilon_0) + (p_1 - 1/3)(\varepsilon_2 - \varepsilon_1) > 0$
yields a diagonal active density matrix with $\beta_{\mathrm{c}} > 0$. -/
theorem qutrit_diag_active_pos_contactTemperature {ε : Fin 3 → ℝ} (hε : StrictMono ε)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (h01 : p₀ < p₁) (hle : p₀ + p₁ ≤ 1)
    (hpos : 0 < (p₀ - 1 / 3) * (ε 2 - ε 0) + (p₁ - 1 / 3) * (ε 2 - ε 1)) :
    let ρ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal (fun j : Fin 3 ↦ ((![p₀, p₁, 1 - p₀ - p₁] j : ℝ) : ℂ))
    ρ.IsDensityMatrix ∧ ρ.IsDiag ∧ IsActiveState ε ρ ∧ 0 < stateContactTemperature ε ρ := by
  intro ρ
  have hp₁ : 0 < p₁ := lt_of_le_of_lt hp₀ h01
  have hp₂ : 0 ≤ 1 - p₀ - p₁ := by linarith
  have hpop : population ρ = ![p₀, p₁, 1 - p₀ - p₁] := by
    ext j; fin_cases j <;> simp [ρ, population_apply]
  have hsum : ∑ j : Fin 3, population ρ j = 1 := by
    rw [hpop, Fin.sum_univ_three]; simp
  have hρ_herm : ρ.IsHermitian := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [ρ]
    · simp [ρ, hab, Ne.symm hab]
  have hρ_psd : ρ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hρ_herm, fun v ↦ ?_⟩
    have hsum_v : star v ⬝ᵥ ρ.mulVec v =
        ((∑ j : Fin 3, ![p₀, p₁, 1 - p₀ - p₁] j * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ρ, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hn : ((‖v j‖ : ℂ) ^ 2) = star (v j) * v j := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
        rfl
      rw [hn, RCLike.star_def]; ring
    rw [hsum_v, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _), rfl⟩
    fin_cases j
    · simpa using hp₀
    · simpa using hp₁.le
    · simpa using hp₂
  have hρ_tr : ρ.trace = 1 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, ρ, Matrix.diagonal_apply_eq, ← Complex.ofReal_add]
    rw [show (![p₀, p₁, 1 - p₀ - p₁] 0 + ![p₀, p₁, 1 - p₀ - p₁] 1 +
      ![p₀, p₁, 1 - p₀ - p₁] 2 : ℝ) = 1 by simp, Complex.ofReal_one]
  have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ_psd, hρ_tr⟩
  have hact : IsActiveState ε ρ := by
    intro hpass
    obtain ⟨_, hanti⟩ := (isPassiveState_iff hε hρ_dm).mp hpass
    have hle_pop := hanti (by decide : (0 : Fin 3) ≤ 1)
    rw [hpop] at hle_pop
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle_pop
    linarith
  have hQ0 : 0 < upperHeatFlow ε (population ρ) 0 := by
    rw [qutrit_upperHeatFlow_zero_eq ε (population ρ) hsum, hpop]
    simpa using hpos
  have hct : 0 < stateContactTemperature ε ρ := by
    rw [stateContactTemperature_def]
    refine (existsUnique_pos_upperHeatFlow_eq_zero hε (population_nonneg hρ_psd)
      ⟨1, by decide, by rw [hpop]; simpa using hp₁⟩
      ⟨1, by decide, by rw [hpop]; simpa using hp₁⟩ hQ0).2.2
  exact ⟨hρ_dm, Matrix.isDiag_diagonal _, hact, hct⟩

/-- Qutrit (`d = 3`) explicit parametric family (Sec. 3.1 example, L387): any `p₀, p₁` with
`1 / 3 < p₀ < p₁` and `p₀ + p₁ ≤ 1` defines a diagonal active density matrix with `0 < β_c`. -/
theorem qutrit_diag_active_pos_contactTemperature_of_gt_third {ε : Fin 3 → ℝ} (hε : StrictMono ε)
    {p₀ p₁ : ℝ} (h13 : 1 / 3 < p₀) (h01 : p₀ < p₁) (hle : p₀ + p₁ ≤ 1) :
    let ρ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal (fun j : Fin 3 ↦ ((![p₀, p₁, 1 - p₀ - p₁] j : ℝ) : ℂ))
    ρ.IsDensityMatrix ∧ ρ.IsDiag ∧ IsActiveState ε ρ ∧ 0 < stateContactTemperature ε ρ :=
  qutrit_diag_active_pos_contactTemperature hε (by linarith) h01 hle
    (add_pos (mul_pos (by linarith) (sub_pos.mpr (hε (by decide : (0 : Fin 3) < 2))))
      (mul_pos (by linarith) (sub_pos.mpr (hε (by decide : (1 : Fin 3) < 2)))))

end PassivityTheory

end Papers.arxiv_2606_31969

end
