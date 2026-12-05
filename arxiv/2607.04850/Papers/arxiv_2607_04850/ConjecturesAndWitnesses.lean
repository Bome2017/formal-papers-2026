module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import Papers.arxiv_2607_04850.Defs
public import Papers.arxiv_2607_04850.DualAdversary
public import Papers.arxiv_2607_04850.PDTLifting
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Tactic
import Papers.arxiv_2607_04850.CoveringArrays
import Papers.arxiv_2607_04850.LinearCodes

/-!
# Open Conjectures and Non-Degenerate Witnesses

This module formalizes the two open conjectures in Section 1.1 of Arjan Cornelissen, Nikhil S.
Mande, and Nithish Raja, *Subcube Stifling* (`arXiv:2607.04850`), proves that Conjecture 1.4
implies Conjecture 1.5 via the polynomial method, and exhibits concrete non-degenerate witnesses
for all key predicates and structures in the formalization.

## Main definitions

* `Papers.arxiv_2607_04850.quantumQueryComplexity`: bounded-error quantum query complexity
  `Q_ε(f)` in the `Cslib.Quantum.run` oracle model.
* `Papers.arxiv_2607_04850.SubcubeStiflingApproxDegreeConjecture`: Conjecture 1.4 (`conj`,
  `arxiv-v1.tex:186-188`), asserting `adeg_{1/3}(f) = Ω(μ(f))` for all Boolean functions `f`.
* `Papers.arxiv_2607_04850.SubcubeStiflingQuantumConjecture`: Conjecture 1.5
  (`arxiv-v1.tex:192-194`), asserting `Q_{1/3}(f) = Ω(μ(f))` for all Boolean functions `f`.
* `Papers.arxiv_2607_04850.extendedHammingCode8`: the `[8, 4, 4]_2` extended Hamming self-dual
  binary linear code, giving concrete non-degenerate witnesses for `codeIndicator`,
  `subcubeStiflingNumber`, `spectralSensitivity`, `approxDegree`, `IsBinaryCoveringArray`, and
  `IsBinaryOrthogonalArray`.

## Main results

* `Papers.arxiv_2607_04850.approxDegree_le_two_mul_quantumQueryComplexity`: `adeg_ε(f) ≤ 2 Q_ε(f)`
  for all `ε ≥ 1 / 6`.
* `Papers.arxiv_2607_04850.subcubeStiflingQuantumConjecture_of_approxDegreeConjecture`:
  Conjecture 1.4 implies Conjecture 1.5.
* `Papers.arxiv_2607_04850.subcubeStiflingNumber_extendedHammingCode8`,
  `Papers.arxiv_2607_04850.spectralSensitivity_extendedHammingCode8`,
  `Papers.arxiv_2607_04850.approxDegree_extendedHammingCode8`,
  `Papers.arxiv_2607_04850.extendedHammingCode8_isBinaryOrthogonalArray`: concrete witness
  theorems for the extended Hamming `[8, 4, 4]_2` code.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity Finset

/-! ### Bounded-error quantum query complexity and open conjectures -/

/-- Bounded-error quantum query complexity `Q_ε(f)`: the minimum number of oracle queries `T` of a
normalized (`‖ψ₀‖ = 1`) `Cslib.Quantum.run` algorithm over a finite workspace `W : Type` computing
`f : BooleanFunction n` to error at most `ε` on every input `x : BitString n` (and `0` when `n = 0`,
as every `0`-variable Boolean function is constant). -/
noncomputable def quantumQueryComplexity (ε : ℝ≥0) {n : ℕ} (f : BooleanFunction n) : ℕ :=
  if n = 0 then 0
  else sInf {T : ℕ | ∃ (W : Type) (_ : Fintype W)
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) (ψ₀ : State n W) (S : Finset (Fin n × Bool × W)),
    ‖ψ₀‖ = 1 ∧ ∀ x : BitString n, |measureProb (run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε}

/-- Trivial dual adversary witness for any Boolean function `f : BooleanFunction n`, used to show
every Boolean function is computable by a finite-query quantum algorithm with error `≤ 1 / 6`. -/
private noncomputable def trivialDualAdversaryWitness {n : ℕ} (f : BooleanFunction n) :
    DualAdversaryWitness Set.univ f :=
  let e : BitString n ≃ Fin (Fintype.card (BitString n)) := Fintype.equivFin (BitString n)
  { hdim := Fintype.card (BitString n)
    cost := (n : ℝ) * (Fintype.card (BitString n) : ℝ)
    cost_nonneg := by positivity
    u := fun x _ h => if e.symm h = x then 1 else 0
    v := fun y j h =>
      let x := e.symm h
      if x j ≠ y j then (1 : ℝ) / (hammingDist x y : ℝ) else 0
    inner_eq_one := fun x _ hfx y _ hfy => by
      have hxy : x ≠ y := fun h => by rw [h, hfy] at hfx; exact Bool.noConfusion hfx
      have hd_pos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
      have hd_ne : (hammingDist x y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hinner : ∀ j : Fin n,
          (if x j ≠ y j then
            ∑ h : Fin (Fintype.card (BitString n)),
              (if e.symm h = x then (1 : ℝ) else 0) *
                (if e.symm h j ≠ y j then (1 : ℝ) / (hammingDist (e.symm h) y : ℝ) else 0)
          else 0) = if x j ≠ y j then (1 : ℝ) / (hammingDist x y : ℝ) else 0 := by
        intro j
        split_ifs with hj
        · rw [Finset.sum_eq_single (e x)]
          · simp [hj]
          · intro h _ hne
            have hne' : e.symm h ≠ x := fun hs => hne (e.symm.injective (by simpa using hs))
            simp [hne']
          · intro h; exact (h (mem_univ _)).elim
        · rfl
      rw [sum_congr rfl fun j _ => hinner j, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
      have hcard : #(Finset.univ.filter fun j : Fin n => x j ≠ y j) = hammingDist x y := rfl
      rw [hcard]
      field_simp [hd_ne]
    u_norm_sq_le := fun x _ _ => by
      have h1 : ∀ j : Fin n,
          ∑ h : Fin (Fintype.card (BitString n)),
            (if e.symm h = x then (1 : ℝ) else 0) ^ 2 = 1 := by
        intro j
        rw [Finset.sum_eq_single (e x)]
        · simp
        · intro h _ hne
          have hne' : e.symm h ≠ x := fun hs => hne (e.symm.injective (by simpa using hs))
          simp [hne']
        · intro h; exact (h (mem_univ _)).elim
      rw [sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have hcard_ge : (1 : ℝ) ≤ (Fintype.card (BitString n) : ℝ) := by
        have : 1 ≤ Fintype.card (BitString n) := Fintype.card_pos
        exact_mod_cast this
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    v_norm_sq_le := fun y _ _ => by
      have hle1 : ∀ (j : Fin n) (h : Fin (Fintype.card (BitString n))),
          (if e.symm h j ≠ y j then (1 : ℝ) / (hammingDist (e.symm h) y : ℝ) else 0) ^ 2 ≤ 1 := by
        intro j h
        split_ifs with hj
        · have hne : e.symm h ≠ y := fun hs => hj (congrFun hs j)
          have hd1 : (1 : ℝ) ≤ (hammingDist (e.symm h) y : ℝ) := by
            exact_mod_cast hammingDist_pos.mpr hne
          have hdiv : (1 : ℝ) / (hammingDist (e.symm h) y : ℝ) ≤ 1 :=
            div_le_one_of_le₀ hd1 (by linarith)
          have hnn : 0 ≤ (1 : ℝ) / (hammingDist (e.symm h) y : ℝ) := by positivity
          nlinarith
        · norm_num
      calc ∑ j : Fin n, ∑ h : Fin (Fintype.card (BitString n)),
            (if e.symm h j ≠ y j then (1 : ℝ) / (hammingDist (e.symm h) y : ℝ) else 0) ^ 2
          ≤ ∑ _j : Fin n, ∑ _h : Fin (Fintype.card (BitString n)), (1 : ℝ) :=
            sum_le_sum fun j _ => sum_le_sum fun h _ => hle1 j h
        _ = (n : ℝ) * (Fintype.card (BitString n) : ℝ) := by
            simp [sum_const, nsmul_eq_mul] }

/-- Polynomial method in terms of `quantumQueryComplexity`: `adeg_ε(f) ≤ 2 Q_ε(f)` for every
`ε ≥ 1 / 6`. -/
theorem approxDegree_le_two_mul_quantumQueryComplexity {n : ℕ} (f : BooleanFunction n)
    {ε : ℝ≥0} (hε : (1 / 6 : ℝ) ≤ ε) :
    approxDegree ε f ≤ 2 * quantumQueryComplexity ε f := by
  by_cases hn : n = 0
  · subst hn
    exact (approxDegree_le_card (ε := ε) (f := f)).trans (Nat.zero_le _)
  · have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
    simp only [quantumQueryComplexity, hn, ↓reduceIte]
    let Sset : Set ℕ := {T : ℕ | ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → State n W →ₗᵢ[ℂ] State n W) (ψ₀ : State n W) (S : Finset (Fin n × Bool × W)),
      ‖ψ₀‖ = 1 ∧ ∀ x : BitString n, |measureProb (run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε}
    have hne : Sset.Nonempty := by
      obtain ⟨W, hFin, U, ψ₀, S, hψ₀, herr⟩ :=
        exists_quantum_algorithm_of_dualAdversaryWitness hpos (trivialDualAdversaryWitness f)
      exact ⟨_, W, hFin, U, ψ₀, S, hψ₀, fun x => (herr x trivial).trans hε⟩
    obtain ⟨W, hFin, U, ψ₀, S, -, herr⟩ := Nat.sInf_mem hne
    exact Cslib.Quantum.approxDegree_le_two_mul U ψ₀ (sInf Sset) S herr

/-- **Conjecture 1.4 (`conj`, `arxiv-v1.tex:186-188`)**: for all Boolean functions
`f : {0, 1}^n → {0, 1}`, `adeg_{1/3}(f) = Ω(μ(f))`. -/
def SubcubeStiflingApproxDegreeConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : BooleanFunction n),
    c * (subcubeStiflingNumber f : ℝ) ≤ (approxDegree (1 / 3) f : ℝ)

/-- **Conjecture 1.5 (`arxiv-v1.tex:192-194`)**: for all Boolean functions
`f : {0, 1}^n → {0, 1}`, `Q_{1/3}(f) = Ω(μ(f))`. -/
def SubcubeStiflingQuantumConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : BooleanFunction n),
    c * (subcubeStiflingNumber f : ℝ) ≤ (quantumQueryComplexity (1 / 3) f : ℝ)

/-- Conjecture 1.4 implies the weaker Conjecture 1.5 (`arxiv-v1.tex:190-194`), by the polynomial
method `adeg_{1/3}(f) ≤ 2 Q_{1/3}(f)`. -/
theorem subcubeStiflingQuantumConjecture_of_approxDegreeConjecture :
    SubcubeStiflingApproxDegreeConjecture → SubcubeStiflingQuantumConjecture := by
  rintro ⟨c, hc, h⟩
  refine ⟨c / 2, by positivity, fun n f => ?_⟩
  have h1 := h n f
  have h2 : (approxDegree (1 / 3) f : ℝ) ≤ 2 * (quantumQueryComplexity (1 / 3) f : ℝ) := by
    exact_mod_cast approxDegree_le_two_mul_quantumQueryComplexity f (by norm_num)
  linarith

/-! ### Non-degenerate witness 1: Extended Hamming `[8, 4, 4]_2` self-dual linear code -/

/-- The `[8, 4, 4]_2` extended Hamming self-dual binary linear code, defined by the four systematic
parity-check equations on `Fin 8 → ZMod 2`. -/
def extendedHammingCode8 : TauCeti.LinearCode (ZMod 2) (Fin 8) where
  carrier := {v | v 4 = v 1 + v 2 + v 3 ∧ v 5 = v 0 + v 2 + v 3 ∧
    v 6 = v 0 + v 1 + v 3 ∧ v 7 = v 0 + v 1 + v 2}
  add_mem' := fun {u v} hu hv => by
    rcases hu with ⟨h4, h5, h6, h7⟩
    rcases hv with ⟨k4, k5, k6, k7⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, h4, h5, h6, h7, k4, k5, k6, k7] <;> ring
  zero_mem' := by simp
  smul_mem' := fun c {v} hv => by
    rcases hv with ⟨h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, h4, h5, h6, h7] <;> ring

private theorem mem_extendedHammingCode8_iff (v : Fin 8 → ZMod 2) :
    v ∈ extendedHammingCode8 ↔
      v 4 = v 1 + v 2 + v 3 ∧ v 5 = v 0 + v 2 + v 3 ∧
      v 6 = v 0 + v 1 + v 3 ∧ v 7 = v 0 + v 1 + v 2 :=
  Iff.rfl

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h a

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h0 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h0 a b h

/-- The `[8, 4, 4]_2` extended Hamming code is self-dual (`S^⊥ = S`). -/
theorem extendedHammingCode8_euclideanDual :
    extendedHammingCode8.euclideanDual = extendedHammingCode8 := by
  ext v
  rw [Submodule.mem_euclideanDual, mem_extendedHammingCode8_iff]
  constructor
  · intro hv
    let p0 : Fin 8 → ZMod 2 := ![0, 1, 1, 1, 1, 0, 0, 0]
    let p1 : Fin 8 → ZMod 2 := ![1, 0, 1, 1, 0, 1, 0, 0]
    let p2 : Fin 8 → ZMod 2 := ![1, 1, 0, 1, 0, 0, 1, 0]
    let p3 : Fin 8 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0, 1]
    have hp0 : p0 ∈ extendedHammingCode8 := by
      rw [mem_extendedHammingCode8_iff]; decide
    have hp1 : p1 ∈ extendedHammingCode8 := by
      rw [mem_extendedHammingCode8_iff]; decide
    have hp2 : p2 ∈ extendedHammingCode8 := by
      rw [mem_extendedHammingCode8_iff]; decide
    have hp3 : p3 ∈ extendedHammingCode8 := by
      rw [mem_extendedHammingCode8_iff]; decide
    have h0 := hv p0 hp0
    have h1 := hv p1 hp1
    have h2 := hv p2 hp2
    have h3 := hv p3 hp3
    simp only [dotProduct, Fin.sum_univ_eight, p0, p1, p2, p3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    refine ⟨zmod2_eq_of_add_eq_zero (by linear_combination h0),
      zmod2_eq_of_add_eq_zero (by linear_combination h1),
      zmod2_eq_of_add_eq_zero (by linear_combination h2),
      zmod2_eq_of_add_eq_zero (by linear_combination h3)⟩
  · rintro ⟨v4, v5, v6, v7⟩ u hu
    rcases (mem_extendedHammingCode8_iff u).mp hu with ⟨u4, u5, u6, u7⟩
    simp only [dotProduct, Fin.sum_univ_eight, u4, u5, u6, u7, v4, v5, v6, v7]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h4 : (4 : ZMod 2) = 0 := rfl
    calc u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
          (u 1 + u 2 + u 3) * (v 1 + v 2 + v 3) +
          (u 0 + u 2 + u 3) * (v 0 + v 2 + v 3) +
          (u 0 + u 1 + u 3) * (v 0 + v 1 + v 3) +
          (u 0 + u 1 + u 2) * (v 0 + v 1 + v 2)
        = 4 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) +
          2 * (u 0 * v 1 + u 1 * v 0 + u 0 * v 2 + u 2 * v 0 + u 0 * v 3 + u 3 * v 0 +
            u 1 * v 2 + u 2 * v 1 + u 1 * v 3 + u 3 * v 1 + u 2 * v 3 + u 3 * v 2) := by ring
      _ = 0 := by rw [h2, h4]; ring

/-- `extendedHammingCode8` is nontrivial (`≠ ⊥`) and proper (`≠ ⊤`). -/
theorem extendedHammingCode8_ne_bot : extendedHammingCode8 ≠ ⊥ := by
  intro h0
  let p0 : Fin 8 → ZMod 2 := ![0, 1, 1, 1, 1, 0, 0, 0]
  have hp0 : p0 ∈ extendedHammingCode8 := by rw [mem_extendedHammingCode8_iff]; decide
  rw [h0] at hp0
  have := congrFun hp0 1
  simp [p0] at this

theorem extendedHammingCode8_ne_top : extendedHammingCode8 ≠ ⊤ := by
  intro htop
  let e0 : Fin 8 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0, 0]
  have he0 : e0 ∈ extendedHammingCode8 := by rw [htop]; trivial
  rw [mem_extendedHammingCode8_iff] at he0
  exact (by decide : ¬ (e0 5 = e0 0 + e0 2 + e0 3)) he0.2.1

/-- The `[8, 4, 4]_2` extended Hamming code has minimum distance `d(S) = 4`. -/
theorem codeDist_extendedHammingCode8 : codeDist extendedHammingCode8 = 4 := by
  apply le_antisymm
  · rw [codeDist_of_ne_bot extendedHammingCode8_ne_bot]
    refine Nat.cast_le.mpr ?_
    let p0 : Fin 8 → ZMod 2 := ![0, 1, 1, 1, 1, 0, 0, 0]
    have hp0 : p0 ∈ extendedHammingCode8 := by rw [mem_extendedHammingCode8_iff]; decide
    have hp0_ne : p0 ≠ 0 := by intro h; have := congrFun h 1; simp [p0] at this
    have hwt : hammingNorm p0 = 4 := by decide
    simpa [hwt] using Set.hammingMinDist_le_hammingNorm
      extendedHammingCode8.zero_mem hp0 hp0_ne
  · rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, le_codeDist_iff]
    intro v hv hv0
    rcases (mem_extendedHammingCode8_iff v).mp hv with ⟨h4, h5, h6, h7⟩
    have hv_eq : v = ![v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3,
        v 0 + v 1 + v 3, v 0 + v 1 + v 2] := by
      funext i; fin_cases i <;> simp [h4, h5, h6, h7]
    have hnz : (v 0, v 1, v 2, v 3) ≠ (0, 0, 0, 0) := by
      intro h0
      apply hv0
      rcases Prod.mk.inj h0 with ⟨a0, hrest⟩
      rcases Prod.mk.inj hrest with ⟨a1, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨a2, a3⟩
      rw [hv_eq, a0, a1, a2, a3]
      funext i; fin_cases i <;> decide
    have hdec : ∀ a b c d : ZMod 2, (a, b, c, d) ≠ (0, 0, 0, 0) →
        4 ≤ hammingNorm ![a, b, c, d, b + c + d, a + c + d, a + b + d, a + b + c] := by decide
    rw [hv_eq]
    exact hdec (v 0) (v 1) (v 2) (v 3) hnz

/-- Concrete non-degenerate witness: the indicator of the extended Hamming `[8, 4, 4]_2` code has
`μ(I_S) = 3`, `λ(I_S) = √8`, and `adeg_{1/3}(I_S) ≥ 4`. -/
theorem subcubeStiflingNumber_extendedHammingCode8 :
    subcubeStiflingNumber (codeIndicator extendedHammingCode8) = 3 := by
  rw [subcubeStiflingNumber_codeIndicator (by omega) extendedHammingCode8,
    extendedHammingCode8_euclideanDual, codeDist_extendedHammingCode8]
  decide

theorem spectralSensitivity_extendedHammingCode8 :
    spectralSensitivity (codeIndicator extendedHammingCode8) = √(8 : ℝ) := by
  refine spectralSensitivity_codeIndicator_of_three_le_codeDist ?_
  rw [codeDist_extendedHammingCode8]
  decide

theorem approxDegree_extendedHammingCode8 :
    4 ≤ approxDegree (1 / 3) (codeIndicator extendedHammingCode8) := by
  have h := codeDist_dual_le_approxDegree_codeIndicator extendedHammingCode8_ne_top
    (ε := 1 / 3) (by norm_num)
  rw [extendedHammingCode8_euclideanDual, codeDist_extendedHammingCode8] at h
  simpa using h

/-- Concrete non-degenerate witness for `IsBinaryCoveringArray` and `IsBinaryOrthogonalArray`:
the `16` codewords of the `[8, 4, 4]_2` extended Hamming code form a binary orthogonal array
`OA_2(16; 3, 8, 2)` of strength `3`. -/
theorem extendedHammingCode8_isBinaryOrthogonalArray :
    ∃ lam : ℕ, IsBinaryOrthogonalArray
      (Finset.univ.filter fun x : BitString 8 => codeIndicator extendedHammingCode8 x = true)
      3 lam := by
  refine linearCode_isBinaryOrthogonalArray extendedHammingCode8 ?_
  rw [extendedHammingCode8_euclideanDual, codeDist_extendedHammingCode8]
  decide

theorem extendedHammingCode8_isBinaryCoveringArray :
    IsBinaryCoveringArray
      (Finset.univ.filter fun x : BitString 8 => codeIndicator extendedHammingCode8 x = true) 3 :=
  support_isBinaryCoveringArray (by omega)
    (by rw [subcubeStiflingNumber_extendedHammingCode8])

/-! ### Non-degenerate witness 2: `DualAdversaryWitness` on `XOR_2` -/

/-- Concrete non-degenerate `DualAdversaryWitness` for `booleanXor 2` with `hdim = 1` and
`cost = 2`. -/
def dualAdversaryWitness_booleanXor_two : DualAdversaryWitness Set.univ (booleanXor 2) where
  hdim := 1
  cost := 2
  cost_nonneg := by norm_num
  u := fun _ _ _ => 1
  v := fun _ _ _ => 1
  inner_eq_one := fun x _ hfx y _ hfy => by
    have hsum : ∀ x y : BitString 2,
        booleanXor 2 x = true → booleanXor 2 y = false →
        (∑ j : Fin 2, if x j ≠ y j then (1 : ℕ) else 0) = 1 := by decide
    have h1 := hsum x y hfx hfy
    have h2 : (∑ j : Fin 2, if x j ≠ y j then (1 : ℝ) else 0) =
        ((∑ j : Fin 2, if x j ≠ y j then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast; refine sum_congr rfl fun j _ => by split_ifs <;> simp
    simp only [Fin.sum_univ_one, mul_one]
    rw [h2, h1]; norm_num
  u_norm_sq_le := fun _ _ _ => by norm_num
  v_norm_sq_le := fun _ _ _ => by norm_num

/-! ### Non-degenerate witness 3: PDT lifting on `XOR_2 ∘ Maj_3` -/

/-- Concrete non-degenerate `ParityDecisionTree` of depth `6` computing
`(fun x => {XOR_2(x)}) ∘ Maj_3`, witnessing the hypotheses of Theorem 1.1
(`exists_decisionTree_of_parityDecisionTree` and `dtRelComplexity_mul_le_pdtRelComplexity`). -/
theorem pdtWitness_xor2_maj3 :
    ∃ P : ParityDecisionTree (2 * 3) Bool,
      P.ComputesRel (composeRel (fun x : BitString 2 => {booleanXor 2 x}) (booleanMaj 3)) := by
  have hdown : ∀ (r : ℕ) (hr : r ≤ 6) (pref : Fin (6 - r) → Bool),
      ∃ P : ParityDecisionTree 6 Bool,
        ∀ x : BitString 6, (∀ j : Fin (6 - r), x ⟨j.1, by omega⟩ = pref j) →
          P.eval x = booleanXor 2 (fun i : Fin 2 => booleanMaj 3 (unflatten x i)) := by
    intro r
    induction r with
    | zero =>
      intro _ pref
      let x0 : BitString 6 := fun i => pref ⟨i.1, by omega⟩
      refine ⟨.leaf (booleanXor 2 (fun i : Fin 2 => booleanMaj 3 (unflatten x0 i))), fun x hx => ?_⟩
      have hxeq : x = x0 := funext fun i => hx ⟨i.1, by omega⟩
      rw [hxeq]; rfl
    | succ r ih =>
      intro hr pref
      let t : ℕ := 6 - (r + 1)
      have ht_lt : t < 6 := by omega
      let pref0 : Fin (6 - r) → Bool := fun j =>
        if hj : j.1 < t then pref ⟨j.1, hj⟩ else false
      let pref1 : Fin (6 - r) → Bool := fun j =>
        if hj : j.1 < t then pref ⟨j.1, hj⟩ else true
      obtain ⟨P0, hP0⟩ := ih (by omega) pref0
      obtain ⟨P1, hP1⟩ := ih (by omega) pref1
      let q : Fin 6 → ZMod 2 := fun i => if i = ⟨t, ht_lt⟩ then 1 else 0
      refine ⟨.branch q P0 P1, fun x hx => ?_⟩
      have hdot : dotProduct q (bitStringEquivZMod2 6 x) =
          bitStringEquivZMod2 6 x ⟨t, ht_lt⟩ := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single (⟨t, ht_lt⟩ : Fin 6)]
        · simp [q]
        · intro i _ hne; simp [q, hne]
        · intro h; exact (h (mem_univ _)).elim
      rw [ParityDecisionTree.eval_branch, hdot, bitStringEquivZMod2_apply]
      cases hxt : x ⟨t, ht_lt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine hP0 x fun j => ?_
        dsimp [pref0]
        by_cases hj : j.1 < t
        · simp only [hj, ↓reduceDIte]; exact hx ⟨j.1, hj⟩
        · simp only [hj, ↓reduceDIte]
          have hjt : j.1 = t := by omega
          have : (⟨j.1, by omega⟩ : Fin 6) = ⟨t, ht_lt⟩ := Fin.ext hjt
          rw [this, hxt]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [↓reduceIte, h10]
        refine hP1 x fun j => ?_
        dsimp [pref1]
        by_cases hj : j.1 < t
        · simp only [hj, ↓reduceDIte]; exact hx ⟨j.1, hj⟩
        · simp only [hj, ↓reduceDIte]
          have hjt : j.1 = t := by omega
          have : (⟨j.1, by omega⟩ : Fin 6) = ⟨t, ht_lt⟩ := Fin.ext hjt
          rw [this, hxt]
  obtain ⟨P, hP⟩ := hdown 6 le_rfl (fun j => False.elim (by have := j.isLt; omega))
  refine ⟨P, fun x => ?_⟩
  rw [composeRel_apply, Set.mem_singleton_iff]
  exact hP x (fun j => False.elim (by have := j.isLt; omega))

end Papers.arxiv_2607_04850
