module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16697.CayleySystem
import Papers.arxiv_2601_16697.OracleSimulation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity-Dependent Query-Complexity Lower Bound of QLS (Theorem 2)

Exact solution analysis of the Cayley-transform clock linear system
(`Papers.arxiv_2601_16697.CayleySystem`) and proof of Theorem 2 (`lem:qls_bounded`) of Mori,
Kikuchi, Benedetti, and Rosenkranz, *"Sparsity-dependent Complexity Lower Bound of Quantum Linear
System Solvers"* (`arXiv:2601.16697`): for constant target error `0 < ε ≤ 1 / 5`, condition number
`κ ≥ 6`, and sparsity `s ≥ 4`, every sparse-matrix QLS solver requires `Ω(κ √s)` queries.

## Main definitions

* `Papers.arxiv_2601_16697.cayleyOrbitCount`, `cayleyOrbitBit`: active-block counter and parity
  along the `(3n + 1)`-step Cayley orbit.
* `Papers.arxiv_2601_16697.cayleyEntries`: the 7-element entry alphabet of `cayleyAMatFin`.

## Main results

* `Papers.arxiv_2601_16697.cayleyAMatFin_targetState_clock_probs`: exact solution state with
  clock acceptance probability `p ≥ 1 / 9`.
* `Papers.arxiv_2601_16697.qls_sparsity_reduction` and `qls_sparsity_lower_bound` (Theorem 2,
  `lem:qls_bounded`): `Ω(κ √s)` query lower bound for constant error `0 < ε ≤ 1 / 5`.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### Exact solution state and constant clock probability `p ≥ 1 / 9` -/

/-- Accumulated number of active (`f_OR = 1`) blocks along the `(3n + 1)`-step Cayley orbit. -/
def cayleyOrbitCount (n m : ℕ) (X : BitString (n * m)) (r : ℕ) : ℕ :=
  if r ≤ n then
    #{t : Fin n | t.val < r ∧ partialOrFun m (blockOf n m X t) = true}
  else if r ≤ 2 * n then
    #{t : Fin n | partialOrFun m (blockOf n m X t) = true}
  else
    #{t : Fin n | t.val < 3 * n - r ∧ partialOrFun m (blockOf n m X t) = true}

/-- Orbit parity bit `decide (Odd (cayleyOrbitCount n m X r))`. -/
def cayleyOrbitBit (n m : ℕ) (X : BitString (n * m)) (r : ℕ) : Bool :=
  decide (Odd (cayleyOrbitCount n m X r))

/-- Step relation for `cayleyOrbitCount` across `r ∈ [0, 3n]`. -/
theorem cayleyOrbitCount_step {n m : ℕ} (X : BitString (n * m)) {r : ℕ}
    (hr : r < 3 * n + 1) :
    if h1 : r < n then
      cayleyOrbitCount n m X (r + 1) =
        cayleyOrbitCount n m X r + if partialOrFun m (blockOf n m X ⟨r, h1⟩) then 1 else 0
    else if h2 : r < 2 * n then
      cayleyOrbitCount n m X (r + 1) = cayleyOrbitCount n m X r
    else if h3 : r < 3 * n then
      cayleyOrbitCount n m X r =
        cayleyOrbitCount n m X (r + 1) +
          if partialOrFun m (blockOf n m X ⟨3 * n - 1 - r, by omega⟩) then 1 else 0
    else
      cayleyOrbitCount n m X r = 0 := by
  by_cases h1 : r < n
  · simp only [h1, ↓reduceDIte, cayleyOrbitCount, h1.le, show r + 1 ≤ n by omega, ↓reduceIte]
    have hset : (univ.filter fun t : Fin n =>
          t.val < r + 1 ∧ partialOrFun m (blockOf n m X t) = true) =
        if partialOrFun m (blockOf n m X ⟨r, h1⟩) = true then
          insert ⟨r, h1⟩ (univ.filter fun t : Fin n =>
            t.val < r ∧ partialOrFun m (blockOf n m X t) = true)
        else
          univ.filter fun t : Fin n => t.val < r ∧ partialOrFun m (blockOf n m X t) = true := by
      split_ifs with hor
      · ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, ht⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr ⟨h, ht⟩
          · exact Or.inl h
        · rintro (heq | ⟨hlt, ht⟩)
          · have ht : t = ⟨r, h1⟩ := Fin.ext heq
            exact ⟨by omega, by rw [ht]; exact hor⟩
          · exact ⟨by omega, ht⟩
      · ext t; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hlt, ht⟩
          refine ⟨?_, ht⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · exfalso; apply hor
            have hteq : t = ⟨r, h1⟩ := Fin.ext h
            rw [← hteq]; exact ht
        · rintro ⟨hlt, ht⟩; exact ⟨by omega, ht⟩
    rw [hset]
    have hnotmem : (⟨r, h1⟩ : Fin n) ∉ univ.filter (fun t : Fin n =>
        t.val < r ∧ partialOrFun m (blockOf n m X t) = true) := by
      simp
    cases hor : partialOrFun m (blockOf n m X ⟨r, h1⟩)
    · simp
    · simp only [↓reduceIte, card_insert_of_notMem hnotmem]
  · by_cases h2 : r < 2 * n
    · simp only [h1, h2, ↓reduceDIte, cayleyOrbitCount, show ¬r + 1 ≤ n by omega,
        show r + 1 ≤ 2 * n by omega, ↓reduceIte]
      by_cases hrn : r = n
      · rw [hrn]
        simp only [le_refl, ↓reduceIte]
        congr 1; ext t; simp
      · simp [show ¬r ≤ n by omega, show r ≤ 2 * n by omega]
    · by_cases h3 : r < 3 * n
      · simp only [h1, h2, h3, ↓reduceDIte, cayleyOrbitCount, show ¬r ≤ n by omega,
          show ¬r + 1 ≤ n by omega, show ¬r + 1 ≤ 2 * n by omega, ↓reduceIte]
        have hidx : 3 * n - 1 - r < n := by omega
        have hset : (if r ≤ 2 * n then
              univ.filter fun t : Fin n => partialOrFun m (blockOf n m X t) = true
            else univ.filter fun t : Fin n =>
              t.val < 3 * n - r ∧ partialOrFun m (blockOf n m X t) = true) =
            if partialOrFun m (blockOf n m X ⟨3 * n - 1 - r, hidx⟩) = true then
              insert ⟨3 * n - 1 - r, hidx⟩ (univ.filter fun t : Fin n =>
                t.val < 3 * n - (r + 1) ∧ partialOrFun m (blockOf n m X t) = true)
            else
              univ.filter fun t : Fin n =>
                t.val < 3 * n - (r + 1) ∧ partialOrFun m (blockOf n m X t) = true := by
          have hleft : (if r ≤ 2 * n then
                univ.filter fun t : Fin n => partialOrFun m (blockOf n m X t) = true
              else univ.filter fun t : Fin n =>
                t.val < 3 * n - r ∧ partialOrFun m (blockOf n m X t) = true) =
              univ.filter fun t : Fin n =>
                t.val < 3 * n - r ∧ partialOrFun m (blockOf n m X t) = true := by
            split_ifs with hle
            · ext t; simp only [mem_filter, mem_univ, true_and]
              have hr2n : r = 2 * n := by omega
              rw [hr2n]; simp [show 3 * n - 2 * n = n by omega]
            · rfl
          rw [hleft]
          split_ifs with hor
          · ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨hlt, ht⟩
              by_cases heq : t.val = 3 * n - 1 - r
              · exact Or.inl heq
              · exact Or.inr ⟨by omega, ht⟩
            · rintro (heq | ⟨hlt, ht⟩)
              · have ht : t = ⟨3 * n - 1 - r, hidx⟩ := Fin.ext heq
                exact ⟨by omega, by rw [ht]; exact hor⟩
              · exact ⟨by omega, ht⟩
          · ext t; simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hlt, ht⟩
              refine ⟨?_, ht⟩
              by_cases heq : t.val = 3 * n - 1 - r
              · exfalso; apply hor
                have hteq : t = ⟨3 * n - 1 - r, hidx⟩ := Fin.ext heq
                rw [← hteq]; exact ht
              · omega
            · rintro ⟨hlt, ht⟩; exact ⟨by omega, ht⟩
        have hnotmem : (⟨3 * n - 1 - r, hidx⟩ : Fin n) ∉ univ.filter (fun t : Fin n =>
            t.val < 3 * n - (r + 1) ∧ partialOrFun m (blockOf n m X t) = true) := by
          simp only [mem_filter, mem_univ, true_and, not_and]
          intro hlt; omega
        by_cases hle : r ≤ 2 * n
        · simp only [hle, ↓reduceIte] at hset ⊢
          rw [hset]
          cases hor : partialOrFun m (blockOf n m X ⟨3 * n - 1 - r, hidx⟩)
          · simp
          · simp only [↓reduceIte, card_insert_of_notMem hnotmem]
        · simp only [hle, ↓reduceIte] at hset ⊢
          rw [hset]
          cases hor : partialOrFun m (blockOf n m X ⟨3 * n - 1 - r, hidx⟩)
          · simp
          · simp only [↓reduceIte, card_insert_of_notMem hnotmem]
      · simp only [h1, h2, h3, ↓reduceDIte, cayleyOrbitCount]
        have hr3n : r = 3 * n := by omega
        rw [hr3n]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [show ¬3 * n ≤ n by omega, show ¬3 * n ≤ 2 * n by omega]

/-- Parity of `PARITY_n ∘ OR_m` equals the parity of the active-block count. -/
theorem parityOrFun_eq_decide_odd_card {n m : ℕ} (X : BitString (n * m)) :
    parityOrFun n m X =
      decide (Odd #{t : Fin n | partialOrFun m (blockOf n m X t) = true}) := by
  have hcard : ∀ (s : Finset (Fin n)) (g : Fin n → Bool),
      Cslib.parityOn s g = decide (Odd #{t ∈ s | g t = true}) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [Cslib.parityOn_empty]
    | @insert a s ha ih =>
      rw [Cslib.parityOn_insert ha, ih, Finset.filter_insert]
      cases hga : g a
      · simp
      · simp only [↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
        cases hodd : decide (Odd #{t ∈ s | g t = true})
        · have heven : ¬Odd #{t ∈ s | g t = true} := of_decide_eq_false hodd
          have hodd' : Odd (#{t ∈ s | g t = true} + 1) := by
            rcases Nat.even_or_odd #{t ∈ s | g t = true} with ⟨r, hr⟩ | ho
            · exact ⟨r, by omega⟩
            · exact absurd ho heven
          simp [hodd']
        · have ho : Odd #{t ∈ s | g t = true} := of_decide_eq_true hodd
          have heven : ¬Odd (#{t ∈ s | g t = true} + 1) := by
            rcases ho with ⟨r, hr⟩
            intro ⟨r', hr'⟩; omega
          simp [heven]
  rw [parityOrFun_apply, parityFun_apply, Cslib.parity, hcard]

/-- `cayleyOrbitBit` equals `false` at `r = 0`. -/
theorem cayleyOrbitBit_zero (n m : ℕ) (X : BitString (n * m)) :
    cayleyOrbitBit n m X 0 = false := by
  simp [cayleyOrbitBit, cayleyOrbitCount]

/-- `cayleyOrbitBit` equals `false` at `r = 3 * n` for `n ≥ 1`. -/
theorem cayleyOrbitBit_three_mul {n m : ℕ} (hn : 0 < n) (X : BitString (n * m)) :
    cayleyOrbitBit n m X (3 * n) = false := by
  simp [cayleyOrbitBit, cayleyOrbitCount, show ¬3 * n ≤ n by omega, show ¬3 * n ≤ 2 * n by omega]

/-- On the middle plateau `n ≤ r ≤ 2 * n`, `cayleyOrbitBit` equals `parityOrFun n m X`. -/
theorem cayleyOrbitBit_mid {n m : ℕ} (X : BitString (n * m)) {r : ℕ}
    (hge : n ≤ r) (hle : r ≤ 2 * n) :
    cayleyOrbitBit n m X r = parityOrFun n m X := by
  rw [cayleyOrbitBit, parityOrFun_eq_decide_odd_card]
  congr 1; congr 1
  simp only [cayleyOrbitCount]
  by_cases hrn : r = n
  · simp only [hrn, le_refl, ↓reduceIte]
    congr 1; ext t; simp
  · simp only [show ¬r ≤ n by omega, hle, ↓reduceIte]

/-- Characterization of `cayleyOrbitBit` in terms of `cayleyOrbitCount`. -/
theorem cayleyOrbitBit_eq (n m : ℕ) (X : BitString (n * m)) (r : ℕ) :
    cayleyOrbitBit n m X r = decide (Odd (cayleyOrbitCount n m X r)) := by
  rw [cayleyOrbitBit]

/-- **Exact Cayley solution state and universal `p ≥ 1 / 9` clock probability bound**:
for `n ≥ 1`, `m ≥ 1`, and `X` satisfying `parityOrPromise n m X`, the exact target state
`|Ψ⟩ = A⁻¹(|0⟩ ⊗ |u_m⟩ ⊗ |0⟩_c) / ‖A⁻¹(|0⟩ ⊗ |u_m⟩ ⊗ |0⟩_c)‖` has clock acceptance
probability `p ≥ 1 / 9` on `S_c = {c | n ≤ c < 2n}`, supported exclusively on the correct
parity bit `parityOrFun n m X`. -/
theorem cayleyAMatFin_targetState_clock_probs {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : BitString (n * m)} (hX : parityOrPromise n m X) :
    let e := cayleyIndexEquiv n m
    let b_vec : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1)))) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
        (tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩)))
    let ψ : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm (qlsTargetState (cayleyAMatFin X) b_vec)
    let S_c : Finset (Fin m × Fin (3 * n + 1)) :=
      univ.filter fun p => n ≤ p.2.val ∧ p.2.val < 2 * n
    ∃ p : ℝ, (1 / 9 : ℝ) ≤ p ∧
      (∑ q ∈ S_c, ‖ψ.ofLp (parityOrFun n m X, q)‖ ^ 2 = p) ∧
      (∀ q ∈ S_c, ψ.ofLp (!parityOrFun n m X, q) = 0) := by
  intro e b_vec ψ S_c
  let α : ℝ := Real.exp (-(1 / (n : ℝ)))
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α < 1 := by
    rw [show α = Real.exp (-(1 / (n : ℝ))) by rfl, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  -- Exact unnormalized solution vector `v` with clock-`r` slice
  -- `α^r * I^{cnt(r)} • (|orbitBit r⟩ ⊗ |u_m⟩)`.
  let v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))) := WithLp.toLp 2 fun (k, i, c) =>
    if k = cayleyOrbitBit n m X c.val then
      (α ^ c.val : ℂ) * Complex.I ^ (cayleyOrbitCount n m X c.val) *
        (uniformSuperposition m).ofLp i
    else 0
  have hclk_v (c : Fin (3 * n + 1)) :
      clkSlice v c =
        ((α ^ c.val : ℂ) * Complex.I ^ (cayleyOrbitCount n m X c.val)) •
          tensorVec (ket (cayleyOrbitBit n m X c.val)) (uniformSuperposition m) := by
    ext ⟨k, i⟩
    simp only [clkSlice_ofLp, v, PiLp.smul_apply, smul_eq_mul, tensorVec_ofLp, ket_apply]
    by_cases hk : k = cayleyOrbitBit n m X c.val <;> simp [hk]
  -- Helper lemmas for `applyMat` linearity on `Bool × Fin m`.
  have hzero_mat (u : EuclideanSpace ℂ (Bool × Fin m)) :
      applyMat (0 : Matrix (Bool × Fin m) (Bool × Fin m) ℂ) u = 0 := by
    ext p; simp [applyMat_ofLp]
  have hsmul_mat (M : Matrix (Bool × Fin m) (Bool × Fin m) ℂ) (c₀ : ℂ)
      (u : EuclideanSpace ℂ (Bool × Fin m)) :
      applyMat M (c₀ • u) = c₀ • applyMat M u := by
    ext p; simp [applyMat_ofLp, Matrix.mulVec_smul]
  have hneg_mat (M : Matrix (Bool × Fin m) (Bool × Fin m) ℂ)
      (u : EuclideanSpace ℂ (Bool × Fin m)) :
      applyMat (-M) u = -applyMat M u := by
    ext p; simp [applyMat_ofLp, Matrix.neg_mulVec]
  -- Verify `applyMat (cayleyAMat X) v = (1 - α^{3n + 1}) • (|0⟩ ⊗ |u_m⟩ ⊗ |0⟩_c)` slice by slice!
  have hAv : applyMat (cayleyAMat X) v =
      ((1 - α ^ (3 * n + 1) : ℝ) : ℂ) •
        tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩)) := by
    have hslice (c : Fin (3 * n + 1)) :
        clkSlice (applyMat (cayleyAMat X) v) c =
          clkSlice (((1 - α ^ (3 * n + 1) : ℝ) : ℂ) •
            tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩))) c := by
      have hA_slice : clkSlice (applyMat (cayleyAMat X) v) c =
          clkSlice (applyMat (cayleyDMat X) v) c -
            (α : ℂ) • clkSlice (applyMat (cayleyEMat X) v) c :=
        clkSlice_applyMat_A X v c
      rw [hA_slice, clkSlice_applyMat_D, clkSlice_applyMat_E, hclk_v c, hclk_v (prevClock c)]
      by_cases hc0 : c.val = 0
      · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
        rw [hceq]
        have hprev : prevClock (⟨0, by omega⟩ : Fin (3 * n + 1)) = ⟨3 * n, by omega⟩ :=
          prevClock_zero hn
        have hM0 : cayleyStepBlock X (prevClock (⟨0, by omega⟩ : Fin (3 * n + 1))) = 0 := by
          rw [hprev]; exact cayleyStepBlock_last X
        have hcnt0 : cayleyOrbitCount n m X 0 = 0 := by simp [cayleyOrbitCount]
        have hcnt3n : cayleyOrbitCount n m X (3 * n) = 0 := by
          simp [cayleyOrbitCount, show ¬3 * n ≤ n by omega, show ¬3 * n ≤ 2 * n by omega]
        have hbit0 : cayleyOrbitBit n m X 0 = false := by simp [cayleyOrbitBit, hcnt0]
        have hbit3n : cayleyOrbitBit n m X (3 * n) = false := by simp [cayleyOrbitBit, hcnt3n]
        rw [hM0, hprev, hcnt0, hcnt3n, hbit0, hbit3n, hzero_mat, hzero_mat]
        simp only [smul_zero, sub_zero, add_zero, pow_zero, mul_one, one_smul, smul_smul]
        ext ⟨k, i⟩
        simp only [clkSlice_ofLp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          tensorVec_ofLp, ket_apply, ↓reduceIte, mul_one]
        have hpow : (α : ℂ) * (α : ℂ) ^ (3 * n) = (α : ℂ) ^ (3 * n + 1) := by
          rw [pow_succ']
        push_cast
        rw [← hpow]
        ring
      · -- Interior step `c.val > 0`, so `prevClock c = ⟨c.val - 1, _⟩`.
        have hprev : prevClock c = ⟨c.val - 1, by omega⟩ := prevClock_of_ne_zero hc0
        set r : ℕ := c.val - 1
        have hr_lt : r < 3 * n := by omega
        have hc_eq : c.val = r + 1 := by omega
        have hprev_eq : prevClock c = ⟨r, by omega⟩ := hprev
        have hrhs0 : clkSlice (((1 - α ^ (3 * n + 1) : ℝ) : ℂ) •
            tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩))) c =
            0 := by
          ext ⟨k, i⟩
          have hne : c ≠ 0 := fun h => hc0 (by rw [h]; rfl)
          simp [clkSlice_ofLp, tensorVec_ofLp, ket_apply, hne]
        rw [hrhs0, hprev_eq]
        dsimp only
        rw [hc_eq]
        have hstep := cayleyOrbitCount_step X (r := r) (by omega)
        -- Evaluate the three segments `r < n`, `n ≤ r < 2n`, `2n ≤ r < 3n`.
        by_cases h1 : r < n
        · simp only [h1, ↓reduceDIte] at hstep
          have hM : cayleyStepBlock X ⟨r, by omega⟩ =
              hermitianCirculantBlock (blockOf n m X ⟨r, h1⟩) :=
            cayleyStepBlock_lt X h1
          rw [hM, hsmul_mat, hsmul_mat,
            applyMat_hermitianCirculantBlock_uniform (parityOrPromise_iff.mp hX ⟨r, h1⟩),
            applyMat_hermitianCirculantBlock_uniform (parityOrPromise_iff.mp hX ⟨r, h1⟩)]
          cases hor : partialOrFun m (blockOf n m X ⟨r, h1⟩)
          · simp only [hor, Bool.false_eq_true, ↓reduceIte, add_zero] at hstep
            have hbit : cayleyOrbitBit n m X (r + 1) = cayleyOrbitBit n m X r := by
              simp [cayleyOrbitBit, hstep]
            rw [hstep, hbit]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, smul_zero, sub_zero,
              add_zero, smul_smul]
            rw [show (α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r) =
                (α : ℂ) ^ (r + 1) * Complex.I ^ cayleyOrbitCount n m X r by rw [pow_succ']; ring,
              sub_self]
          · simp only [hor, ↓reduceIte] at hstep
            have hbit : cayleyOrbitBit n m X (r + 1) = !cayleyOrbitBit n m X r := by
              simp only [cayleyOrbitBit, hstep]
              cases hodd : decide (Odd (cayleyOrbitCount n m X r))
              · have hev : ¬Odd (cayleyOrbitCount n m X r) := of_decide_eq_false hodd
                have ho : Odd (cayleyOrbitCount n m X r + 1) := by
                  rcases Nat.even_or_odd (cayleyOrbitCount n m X r) with ⟨q, hq⟩ | ho
                  · exact ⟨q, by omega⟩
                  · exact absurd ho hev
                simp [ho]
              · have ho : Odd (cayleyOrbitCount n m X r) := of_decide_eq_true hodd
                have hev : ¬Odd (cayleyOrbitCount n m X r + 1) := by
                  rcases ho with ⟨q, hq⟩; intro ⟨q', hq'⟩; omega
                simp [hev]
            rw [hstep, hbit]
            simp only [↓reduceIte, one_smul, Bool.not_not, smul_add, smul_smul, pow_succ]
            have hcoeff1 : (α : ℂ) ^ r * (α : ℂ) *
                (Complex.I ^ cayleyOrbitCount n m X r * Complex.I) =
                (α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r * Complex.I) := by
              ring
            have hcoeff2 : Complex.I * ((α : ℂ) ^ r * (α : ℂ) *
                (Complex.I ^ cayleyOrbitCount n m X r * Complex.I)) =
                -((α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r)) := by
              calc _ = (α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r) *
                      (Complex.I * Complex.I) := by ring
                _ = _ := by rw [Complex.I_mul_I]; ring
            have hcoeff3 : (α : ℂ) * (Complex.I *
                ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r)) =
                (α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r * Complex.I) := by
              ring
            rw [hcoeff2, hcoeff1, hcoeff3, neg_smul]
            abel
        · by_cases h2 : r < 2 * n
          · simp only [h1, h2, ↓reduceDIte] at hstep
            have hM : cayleyStepBlock X ⟨r, by omega⟩ = 0 := cayleyStepBlock_mid X h1 h2
            have hbit : cayleyOrbitBit n m X (r + 1) = cayleyOrbitBit n m X r := by
              simp [cayleyOrbitBit, hstep]
            rw [hM, hstep, hbit, hzero_mat, hzero_mat]
            simp only [smul_zero, sub_zero, add_zero, smul_smul]
            rw [show (α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X r) =
                (α : ℂ) ^ (r + 1) * Complex.I ^ cayleyOrbitCount n m X r by rw [pow_succ']; ring,
              sub_self]
          · simp only [h1, h2, hr_lt, ↓reduceDIte] at hstep
            have hM : cayleyStepBlock X ⟨r, by omega⟩ =
                -hermitianCirculantBlock (blockOf n m X ⟨3 * n - 1 - r, by omega⟩) :=
              cayleyStepBlock_rev X h1 h2 hr_lt
            rw [hM, hneg_mat, hneg_mat, hsmul_mat, hsmul_mat,
              applyMat_hermitianCirculantBlock_uniform
                (parityOrPromise_iff.mp hX ⟨3 * n - 1 - r, by omega⟩),
              applyMat_hermitianCirculantBlock_uniform
                (parityOrPromise_iff.mp hX ⟨3 * n - 1 - r, by omega⟩)]
            cases hor : partialOrFun m (blockOf n m X ⟨3 * n - 1 - r, by omega⟩)
            · simp only [hor, Bool.false_eq_true, ↓reduceIte, add_zero] at hstep
              have hbit : cayleyOrbitBit n m X r = cayleyOrbitBit n m X (r + 1) := by
                simp [cayleyOrbitBit, hstep]
              rw [hstep, hbit]
              simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, smul_zero, neg_zero,
                sub_zero, add_zero, smul_smul]
              rw [show (α : ℂ) * ((α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X (r + 1)) =
                  (α : ℂ) ^ (r + 1) * Complex.I ^ cayleyOrbitCount n m X (r + 1) by
                    rw [pow_succ']; ring,
                sub_self]
            · simp only [hor, ↓reduceIte] at hstep
              have hbit : cayleyOrbitBit n m X r = !cayleyOrbitBit n m X (r + 1) := by
                simp only [cayleyOrbitBit, hstep]
                cases hodd : decide (Odd (cayleyOrbitCount n m X (r + 1)))
                · have hev : ¬Odd (cayleyOrbitCount n m X (r + 1)) := of_decide_eq_false hodd
                  have ho : Odd (cayleyOrbitCount n m X (r + 1) + 1) := by
                    rcases Nat.even_or_odd (cayleyOrbitCount n m X (r + 1)) with ⟨q, hq⟩ | ho
                    · exact ⟨q, by omega⟩
                    · exact absurd ho hev
                  simp [ho]
                · have ho : Odd (cayleyOrbitCount n m X (r + 1)) := of_decide_eq_true hodd
                  have hev : ¬Odd (cayleyOrbitCount n m X (r + 1) + 1) := by
                    rcases ho with ⟨q, hq⟩; intro ⟨q', hq'⟩; omega
                  simp [hev]
              rw [hstep, hbit]
              simp only [↓reduceIte, one_smul, Bool.not_not, smul_neg, sub_neg_eq_add,
                smul_add, smul_smul, pow_succ]
              have hcoeff1 : Complex.I * ((α : ℂ) ^ r * (α : ℂ) *
                  Complex.I ^ cayleyOrbitCount n m X (r + 1)) =
                  (α : ℂ) * ((α : ℂ) ^ r * (Complex.I ^ cayleyOrbitCount n m X (r + 1) *
                    Complex.I)) := by ring
              have hcoeff2 : (α : ℂ) * (Complex.I * ((α : ℂ) ^ r *
                  (Complex.I ^ cayleyOrbitCount n m X (r + 1) * Complex.I))) =
                  -((α : ℂ) ^ r * (α : ℂ) * Complex.I ^ cayleyOrbitCount n m X (r + 1)) := by
                calc _ = (α : ℂ) * (α : ℂ) ^ r * Complex.I ^ cayleyOrbitCount n m X (r + 1) *
                        (Complex.I * Complex.I) := by ring
                  _ = _ := by rw [Complex.I_mul_I]; ring
              rw [hcoeff1, hcoeff2, neg_smul]
              abel
    ext ⟨k, i, c⟩
    have h := congrFun (congrArg WithLp.ofLp (hslice c)) (k, i)
    simpa only [clkSlice_ofLp] using h
  -- Identify `ψ = ‖v‖⁻¹ • v`.
  let eIso : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1)))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have h1sub_pos : 0 < 1 - α ^ (3 * n + 1) := by
    nlinarith [pow_lt_one₀ hα0.le hα1 (by omega : 3 * n + 1 ≠ 0)]
  have hdet := (cayleyAMatFin_invertible_and_cond hn hX).1
  have hsol : applyMat (cayleyAMatFin X)
      (eIso.symm ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v)) = b_vec := by
    apply eIso.injective
    have hsub : eIso (applyMat (cayleyAMatFin X)
        (eIso.symm ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v))) =
        applyMat (cayleyAMat X) ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v) := by
      have h0 := piLpCongrLeft_applyMat_cayleyAMatFin X
        (eIso.symm ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v))
      change eIso (applyMat (cayleyAMatFin X)
          (eIso.symm ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v))) =
        applyMat (cayleyAMat X)
          (eIso (eIso.symm ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v))) at h0
      rwa [LinearIsometryEquiv.apply_symm_apply] at h0
    have hsmulA : applyMat (cayleyAMat X) ((((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • v) =
        (((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • applyMat (cayleyAMat X) v := by
      ext p; simp [applyMat_ofLp, Matrix.mulVec_smul]
    rw [hsub, hsmulA, hAv, smul_smul]
    have hcancel : (((1 - α ^ (3 * n + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
        ((1 - α ^ (3 * n + 1) : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ h1sub_pos.ne'
    rw [hcancel, one_smul]
    ext p
    simp [eIso, b_vec, Equiv.piCongrLeft'_apply]
  have hv_sq_slice (c : Fin (3 * n + 1)) : ‖clkSlice v c‖ ^ 2 = α ^ (2 * c.val) := by
    rw [hclk_v c, norm_smul, norm_mul, norm_pow, Complex.norm_real, norm_pow, Complex.norm_I,
      one_pow, mul_one, Real.norm_of_nonneg hα0.le, norm_tensorVec, norm_ket,
      norm_uniformSuperposition hm, mul_one, mul_one, ← pow_mul, mul_comm]
  have hv_sq : ‖v‖ ^ 2 = ∑ r ∈ range (3 * n + 1), α ^ (2 * r) := by
    rw [norm_sq_eq_sum_clkSlice]
    simp_rw [hv_sq_slice]
    exact Fin.sum_univ_eq_sum_range (fun r => α ^ (2 * r)) (3 * n + 1)
  have hv_pos : 0 < ‖v‖ := by
    have hpos_sq : 0 < ‖v‖ ^ 2 := by
      rw [hv_sq]
      exact Finset.sum_pos (fun _ _ => pow_pos hα0 _) ⟨0, mem_range.mpr (by omega)⟩
    exact lt_of_le_of_ne (norm_nonneg v) (sq_pos_iff.mp hpos_sq).symm
  have hψ_eq : ψ = (((‖v‖⁻¹ : ℝ) : ℂ)) • v := by
    change eIso (qlsTargetState (cayleyAMatFin X) b_vec) = _
    rw [qlsTargetState_eq_of_applyMat hdet hsol, map_smul, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h1sub_pos.le), smul_smul]
    congr 1
    have hreal : ((1 - α ^ (3 * n + 1))⁻¹ * ‖v‖)⁻¹ * (1 - α ^ (3 * n + 1))⁻¹ = ‖v‖⁻¹ := by
      field_simp [h1sub_pos.ne', hv_pos.ne']
    exact_mod_cast hreal
  -- On `c ∈ [n, 2n)`, `cayleyOrbitBit n m X c = parityOrFun n m X`.
  have horbit_mid (c : Fin (3 * n + 1)) (hge : n ≤ c.val) (hlt : c.val < 2 * n) :
      cayleyOrbitBit n m X c.val = parityOrFun n m X := by
    rw [cayleyOrbitBit, parityOrFun_eq_decide_odd_card]
    congr 1; congr 1
    simp only [cayleyOrbitCount]
    by_cases hcn : c.val = n
    · simp only [hcn, le_refl, ↓reduceIte]
      congr 1; ext t; simp
    · simp only [show ¬c.val ≤ n by omega, show c.val ≤ 2 * n by omega, ↓reduceIte]
  -- Compute exact probability `p` on `S_c` and prove `p ≥ 1 / 9`.
  let Sn : ℝ := ∑ t ∈ range n, α ^ (2 * t)
  have hSn_ge1 : 1 ≤ Sn := by
    have h0 : (0 : ℕ) ∈ range n := mem_range.mpr hn
    have hle := Finset.single_le_sum (f := fun t => α ^ (2 * t))
      (fun _ _ => pow_nonneg hα0.le _) h0
    simpa using hle
  have hα2n : α ^ (2 * n) = Real.exp (-2) := by
    simp only [α, ← Real.exp_nat_mul]
    congr 1
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
    push_cast; ring
  have hdenom_eq : ‖v‖ ^ 2 = (1 + Real.exp (-2) + Real.exp (-4)) * Sn + Real.exp (-6) := by
    rw [hv_sq, sum_range_succ, show 3 * n = 2 * n + n by omega, sum_range_add,
      show 2 * n = n + n by omega, sum_range_add]
    have hS1 : ∑ j ∈ range n, α ^ (2 * (n + j)) = Real.exp (-2) * Sn := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show 2 * (n + j) = 2 * n + 2 * j by omega, pow_add, hα2n]
    have hS2 : ∑ j ∈ range n, α ^ (2 * (n + n + j)) = Real.exp (-4) * Sn := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show 2 * (n + n + j) = 2 * n + 2 * n + 2 * j by omega, pow_add, pow_add, hα2n,
        ← Real.exp_add]
      norm_num
    have hlast : α ^ (2 * (n + n + n)) = Real.exp (-6) := by
      rw [show 2 * (n + n + n) = 2 * n + 2 * n + 2 * n by omega, pow_add, pow_add, hα2n,
        ← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [hS1, hS2, hlast]
    ring
  have hmid_v : ∑ q ∈ S_c, ‖v.ofLp (parityOrFun n m X, q)‖ ^ 2 = Real.exp (-2) * Sn := by
    have hprod_filt : S_c = (univ : Finset (Fin m)) ×ˢ
        (univ.filter fun c : Fin (3 * n + 1) => n ≤ c.val ∧ c.val < 2 * n) := by
      ext ⟨i, c⟩; simp [S_c]
    rw [hprod_filt, sum_product_right]
    have hcol (c : Fin (3 * n + 1)) (hc : c ∈ univ.filter fun c : Fin (3 * n + 1) =>
        n ≤ c.val ∧ c.val < 2 * n) :
        ∑ i : Fin m, ‖v.ofLp (parityOrFun n m X, i, c)‖ ^ 2 = α ^ (2 * c.val) := by
      obtain ⟨hge, hlt⟩ := (mem_filter.mp hc).2
      have hbit := horbit_mid c hge hlt
      simp only [v, hbit, ↓reduceIte, norm_mul, mul_pow, norm_pow,
        Complex.norm_real, Complex.norm_I, one_pow, mul_one, Real.norm_of_nonneg hα0.le]
      rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, norm_uniformSuperposition hm, one_pow, mul_one,
        ← pow_mul, mul_comm]
    rw [sum_congr rfl hcol]
    have hbij : ∑ c ∈ univ.filter (fun c : Fin (3 * n + 1) => n ≤ c.val ∧ c.val < 2 * n),
          α ^ (2 * c.val) = ∑ j ∈ range n, α ^ (2 * (n + j)) := by
      symm
      refine Finset.sum_bij
        (fun j hj => (⟨n + j, by rw [mem_range] at hj; omega⟩ : Fin (3 * n + 1)))
        (fun j hj => mem_filter.mpr ⟨mem_univ _, by dsimp; omega,
          by rw [mem_range] at hj; dsimp; omega⟩)
        (fun j₁ _ j₂ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun c hc => ⟨c.val - n, mem_range.mpr (by have := (mem_filter.mp hc).2; omega),
          Fin.ext (by have := (mem_filter.mp hc).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show 2 * (n + j) = 2 * n + 2 * j by omega, pow_add, hα2n]
  let p : ℝ := Real.exp (-2) * Sn / ‖v‖ ^ 2
  refine ⟨p, ?_, ?_, ?_⟩
  · -- Prove `1 / 9 ≤ p` using `2.718 < e < 2.719` (`exp (-2) > 0.135`, denominator `< 1.16 * Sn`).
    have he_lt : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_gt : 2.7182 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he2_lt : Real.exp 2 < 7.39 := by rw [he2_eq]; nlinarith [Real.exp_pos 1]
    have he2_gt : 7.38 < Real.exp 2 := by rw [he2_eq]; nlinarith [Real.exp_pos 1]
    have hem2_gt : (1 / 7.39 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) he2_lt
    have hem2_lt : Real.exp (-2) < 1 / 7.38 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he2_gt
    have hem4_eq : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    have hem6_eq : Real.exp (-6) = Real.exp (-2) * Real.exp (-4) := by
      rw [← Real.exp_add]; norm_num
    have hem4_lt : Real.exp (-4) < 0.02 := by rw [hem4_eq]; nlinarith [Real.exp_pos (-2)]
    have hem6_lt : Real.exp (-6) < 0.003 := by rw [hem6_eq]; nlinarith [Real.exp_pos (-2)]
    rw [show p = Real.exp (-2) * Sn / ‖v‖ ^ 2 by rfl, le_div_iff₀ (pow_pos hv_pos 2), hdenom_eq]
    nlinarith [Real.exp_pos (-2), Real.exp_pos (-4), Real.exp_pos (-6)]
  · rw [hψ_eq]
    have hscale : ∑ q ∈ S_c, ‖((((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp (parityOrFun n m X, q))‖ ^ 2 =
        (‖v‖ ^ 2)⁻¹ * ∑ q ∈ S_c, ‖v.ofLp (parityOrFun n m X, q)‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_pow]
    rw [hscale, hmid_v]
    simp only [p, div_eq_inv_mul]
  · intro ⟨i, c⟩ hq
    obtain ⟨hge, hlt⟩ := (mem_filter.mp hq).2
    have hbit := horbit_mid c hge hlt
    rw [hψ_eq]
    simp [v, hbit]

/-- The 7-element entry alphabet `{0, 1, -α, -i, i, -iα, iα}` of `cayleyAMatFin`
(`α = exp(-1 / n)`). -/
noncomputable def cayleyEntries (n : ℕ) : Finset ℂ :=
  let α : ℂ := ((Real.exp (-(1 / (n : ℝ))) : ℝ) : ℂ)
  {0, 1, -α, -Complex.I, Complex.I, -(α * Complex.I), α * Complex.I}

/-- `cayleyEntries n` has cardinality at most `7`. -/
theorem card_cayleyEntries_le (n : ℕ) : (cayleyEntries n).card ≤ 7 := by
  simp only [cayleyEntries]
  repeat' apply (Finset.card_insert_le _ _).trans; apply Nat.succ_le_succ
  simp

/-- Every entry of `cayleyAMatFin X` belongs to `cayleyEntries n` (for `n ≥ 1`). -/
theorem cayleyAMatFin_entry_mem {n m : ℕ} (hn : 0 < n) (X : BitString (n * m))
    (row col : Fin (2 * (m * (3 * n + 1)))) :
    cayleyAMatFin X row col ∈ cayleyEntries n := by
  let e := cayleyIndexEquiv n m
  let α : ℂ := ((Real.exp (-(1 / (n : ℝ))) : ℝ) : ℂ)
  set p := e.symm row
  set q := e.symm col
  set s_val := cayleyStepBlock X (prevClock p.2.2) (p.1, p.2.1) (q.1, q.2.1)
  have hprev_ne : prevClock p.2.2 ≠ p.2.2 := prevClock_ne_self hn p.2.2
  have hstep_vals : s_val = 0 ∨ s_val = 1 ∨ s_val = -1 :=
    cayleyStepBlock_entry_values X (prevClock p.2.2) (p.1, p.2.1) (q.1, q.2.1)
  have hstep_diag : (p.1, p.2.1) = (q.1, q.2.1) → s_val = 0 := by
    intro heq
    simp only [s_val, heq]
    exact cayleyStepBlock_diag_zero X (prevClock p.2.2) (q.1, q.2.1)
  rw [cayleyAMatFin_apply]
  change (if p.2.2 = q.2.2 then
        (if (p.1, p.2.1) = (q.1, q.2.1) then (1 : ℂ) else 0) - Complex.I * s_val else 0) -
      α * (if q.2.2 = prevClock p.2.2 then
        (if (p.1, p.2.1) = (q.1, q.2.1) then (1 : ℂ) else 0) + Complex.I * s_val else 0) ∈
      cayleyEntries n
  by_cases hc1 : p.2.2 = q.2.2
  · have hc2 : q.2.2 ≠ prevClock p.2.2 := fun h => hprev_ne (h.symm.trans hc1.symm)
    simp only [hc2, ↓reduceIte, mul_zero, sub_zero]
    simp only [hc1, ↓reduceIte]
    by_cases hpq : (p.1, p.2.1) = (q.1, q.2.1)
    · have h0 := hstep_diag hpq
      simp [cayleyEntries, hpq, h0]
    · simp only [hpq, ↓reduceIte, zero_sub]
      rcases hstep_vals with h | h | h <;> simp [cayleyEntries, h]
  · by_cases hc2 : q.2.2 = prevClock p.2.2
    · simp only [hc1, ↓reduceIte, zero_sub]
      simp only [hc2, ↓reduceIte]
      by_cases hpq : (p.1, p.2.1) = (q.1, q.2.1)
      · have h0 := hstep_diag hpq
        simp [cayleyEntries, hpq, h0, α]
      · simp only [hpq, ↓reduceIte, zero_add]
        rcases hstep_vals with h | h | h <;> simp [cayleyEntries, h, α]
    · simp [cayleyEntries, hc1, hc2]

/-! ### Theorem 2 (`lem:qls_bounded`): `Ω(κ √s)` sparsity-dependent lower bound -/

/-- **Theorem 2 (`lem:qls_bounded`)**, fixed-parameter reduction form: for any `n ≥ 1`, `m ≥ 1`,
constant error `0 < ε ≤ 1 / 5`, condition number `κ ≥ 6 n`, sparsity `s ≥ 2m + 2`, and
representable entry set `ValSet` containing `cayleyEntries n`, any `SparseMatrixAlg` solving
`SolvesQLS ValSet` at `(N, s, κ, b_vec, ε)` makes at least
`((1 / 9 - 2 ε²) / 4)² · n √m / 2` queries. -/
theorem qls_sparsity_reduction {n m s b : ℕ} {W : Type} [Fintype W] (hn : 0 < n) (hm : 0 < m)
    (hs : 2 * m + 2 ≤ s) {ε κ : ℝ} (hε0 : 0 < ε) (hε5 : ε ≤ 1 / 5) (hκ : 6 * (n : ℝ) ≤ κ)
    (ValSet : Set ℂ) (hVal : (cayleyEntries n : Set ℂ) ⊆ ValSet)
    (enc : ℂ → BitString b)
    (alg : SparseMatrixAlg (2 * (m * (3 * n + 1))) s b W)
    (hsolve : SolvesQLS ValSet alg enc κ
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cayleyIndexEquiv n m)
        (tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩)))) ε) :
    ((1 / 9 - 2 * ε ^ 2) / 4) ^ 2 * (n : ℝ) * Real.sqrt m / 2 ≤ alg.queries := by
  let e := cayleyIndexEquiv n m
  let b_vec : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1)))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
      (tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩)))
  let posExt : Fin (2 * (m * (3 * n + 1))) → Fin s → Fin (2 * (m * (3 * n + 1))) := fun row ν =>
    if h : ν.val < 2 * m + 2 then cayleyPosOracle n m row ⟨ν.val, h⟩ else row
  have hposExt (X : BitString (n * m)) : IsSparsePosOracle s (cayleyAMatFin X) posExt := by
    rw [isSparsePosOracle_iff]
    intro row col hne
    obtain ⟨ν, hν⟩ := isSparsePosOracle_iff.mp (cayleyAMatFin_sparse X).2 row col hne
    refine ⟨⟨ν.val, lt_of_lt_of_le ν.isLt hs⟩, ?_⟩
    simpa [posExt, ν.isLt] using hν
  obtain ⟨idx, v₀, v₁, hdep⟩ := cayleyAMatFin_oneBitDependent hn enc
  obtain ⟨U, hsim⟩ := sim_sparseMatrixAlg_of_oneBitDependent (Nat.mul_pos hn hm) posExt enc
    (fun X => cayleyAMatFin X) idx v₀ v₁ hdep alg
  let η : ℝ := (1 / 9 - 2 * ε ^ 2) / 4
  have hη0 : 0 < η := by simp only [η]; nlinarith
  have hη_half : η ≤ 1 / 2 := by simp only [η]; nlinarith [sq_nonneg ε]
  let S_c : Finset (Fin m × Fin (3 * n + 1)) :=
    univ.filter fun p => n ≤ p.2.val ∧ p.2.val < 2 * n
  have hsolves_parOr :
      QuantumQuerySolvesWithBias (parityOrPromise n m) (parityOrFun n m) alg.queries η := by
    refine quantumQuerySolvesWithBias_of_clockPostProcess (Nat.mul_pos hn hm) e S_c hη0
      (embedSparseState (Nat.mul_pos hn hm)) (embedSparseState_apply (Nat.mul_pos hn hm)) U
      alg.norm_init
      (fun X => runSparseAlg alg posExt enc (cayleyAMatFin X))
      (fun X => hsim X)
      (fun X => norm_runSparseAlg alg posExt enc (cayleyAMatFin X))
      (fun X hX hf => ?_) (fun X hX hf => ?_)
    all_goals
      have hcond := cayleyAMatFin_invertible_and_cond hn hX
      have hsp := (cayleyAMatFin_sparse X).1.mono hs
      obtain ⟨w, hw, happrox⟩ := solvesQLSInstance_iff.mp
        (solvesQLS_iff.mp hsolve (cayleyAMatFin X) posExt hcond.1 hsp (hposExt X)
          (fun r c => hVal (cayleyAMatFin_entry_mem hn X r c)) (hcond.2.trans hκ))
      obtain ⟨p, hp9, hp_hit, hp_miss⟩ := cayleyAMatFin_targetState_clock_probs hn hm hX
      have hgap : 2 * ε ^ 2 < p := by nlinarith
      let eIso : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1))) ×
            SparseAux (2 * (m * (3 * n + 1))) s b W) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Bool × (Fin m × Fin (3 * n + 1))) ×
            SparseAux (2 * (m * (3 * n + 1))) s b W) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodCongr e.symm (Equiv.refl _))
      let φ : EuclideanSpace ℂ ((Bool × (Fin m × Fin (3 * n + 1))) ×
            SparseAux (2 * (m * (3 * n + 1))) s b W) :=
        eIso (runSparseAlg alg posExt enc (cayleyAMatFin X))
      let ψ : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm (qlsTargetState (cayleyAMatFin X) b_vec)
      have hφ_approx : ‖φ - tensorVec ψ w‖ ≤ ε := by
        have htens : eIso (tensorVec (qlsTargetState (cayleyAMatFin X) b_vec) w) =
            tensorVec ψ w := by
          ext ⟨⟨k, q⟩, a⟩
          simp [eIso, ψ, tensorVec_ofLp, Equiv.piCongrLeft'_apply]
        rw [← htens, ← map_sub, eIso.norm_map]
        exact happrox
      have hbound := clockPostProcess_bias_of_approx S_c hw hφ_approx (parityOrFun n m X)
        hp_hit hp_miss hgap
      have hφ_coord (k : Bool) (q : Fin m × Fin (3 * n + 1))
          (a : SparseAux (2 * (m * (3 * n + 1))) s b W) :
          φ.ofLp ((k, q), a) =
            (runSparseAlg alg posExt enc (cayleyAMatFin X)).ofLp (e (k, q), a) := by
        simp [φ, eIso, Equiv.piCongrLeft'_apply]
      simp_rw [← hφ_coord]
      have hη_le : η ≤ (p - 2 * ε ^ 2) / 4 := by simp only [η]; linarith
      first | linarith [hbound.1 hf] | linarith [hbound.2 hf]
  exact parityOr_bounded_lower_bound hη_half hsolves_parOr

/-- **Theorem 2 (`lem:qls_bounded`, Lower bound of QLS with sparsity)**:
For any constant target error `0 < ε ≤ 1 / 5`, condition number `κ ≥ 6`, and sparsity `s ≥ 4`,
there exist a dimension `N > 0`, unit state `|b⟩ ∈ ℂ^N`, and a 7-element entry alphabet
`S_entries` such that EVERY `s`-sparse QLS solver (for any representable entry domain
`ValSet ⊇ S_entries`, any binary entry encoding `enc : ℂ → BitString b`, and arbitrary finite
workspace `W`) solving Problem 1 (`prob:QLS`) to error `ε` for condition number `≤ κ` requires
at least `c(ε) · κ √s` queries, where `c(ε) = ((1 / 9 - 2 ε²) / 4)² / (24 √8) > 0`
(`Ω(κ √s)`). -/
theorem qls_sparsity_lower_bound {ε κ : ℝ} {s : ℕ}
    (hε0 : 0 < ε) (hε5 : ε ≤ 1 / 5) (hκ : 6 ≤ κ) (hs : 4 ≤ s) :
    ∃ (N : ℕ) (b_vec : EuclideanSpace ℂ (Fin N)) (S_entries : Finset ℂ),
      0 < N ∧ ‖b_vec‖ = 1 ∧ S_entries.card ≤ 7 ∧
      ∀ {b : ℕ} {W : Type} [Fintype W] (ValSet : Set ℂ) (enc : ℂ → BitString b)
        (alg : SparseMatrixAlg N s b W),
        (S_entries : Set ℂ) ⊆ ValSet →
        SolvesQLS ValSet alg enc κ b_vec ε →
        ((1 / 9 - 2 * ε ^ 2) / 4) ^ 2 / (24 * Real.sqrt 8) * κ * Real.sqrt s ≤ alg.queries := by
  let n : ℕ := ⌊κ / 6⌋₊
  let m : ℕ := (s - 2) / 2
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hm : 0 < m := by omega
  have hκ_cond : 6 * (n : ℝ) ≤ κ := by
    have hle : (n : ℝ) ≤ κ / 6 := Nat.floor_le (by linarith)
    linarith
  have hs_cond : 2 * m + 2 ≤ s := by omega
  let e := cayleyIndexEquiv n m
  let b_vec : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1)))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
      (tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩)))
  have hb_norm : ‖b_vec‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_tensorVec, norm_ket, norm_tensorVec,
      norm_uniformSuperposition hm, norm_ket, mul_one, mul_one]
  refine ⟨2 * (m * (3 * n + 1)), b_vec, cayleyEntries n, by positivity, hb_norm,
    card_cayleyEntries_le n, fun ValSet enc alg hVal hsolve => ?_⟩
  have hred := qls_sparsity_reduction hn hm hs_cond hε0 hε5 hκ_cond ValSet hVal enc alg hsolve
  have hn_ge : κ / 12 ≤ (n : ℝ) := by
    have hlt : κ / 6 < (n : ℝ) + 1 := Nat.lt_floor_add_one (κ / 6)
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_ge : (s : ℝ) / 8 ≤ (m : ℝ) := by
    have hnat : s ≤ 8 * m := by omega
    have hreal : (s : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hsqrt_m : Real.sqrt s / Real.sqrt 8 ≤ Real.sqrt m := by
    rw [← Real.sqrt_div (Nat.cast_nonneg s)]
    exact Real.sqrt_le_sqrt hm_ge
  let η : ℝ := (1 / 9 - 2 * ε ^ 2) / 4
  have hη_sq : 0 ≤ η ^ 2 := sq_nonneg η
  have hchain : η ^ 2 / (24 * Real.sqrt 8) * κ * Real.sqrt s ≤
      η ^ 2 * (n : ℝ) * Real.sqrt m / 2 := by
    have h1 : (κ / 12) * (Real.sqrt s / Real.sqrt 8) ≤ (n : ℝ) * Real.sqrt m :=
      mul_le_mul hn_ge hsqrt_m (by positivity) (by positivity)
    have h2 : η ^ 2 * ((κ / 12) * (Real.sqrt s / Real.sqrt 8)) / 2 ≤
        η ^ 2 * ((n : ℝ) * Real.sqrt m) / 2 := by
      gcongr
    have hEq : η ^ 2 * ((κ / 12) * (Real.sqrt s / Real.sqrt 8)) / 2 =
        η ^ 2 / (24 * Real.sqrt 8) * κ * Real.sqrt s := by ring
    linarith
  exact hchain.trans hred

end Papers.arxiv_2601_16697
