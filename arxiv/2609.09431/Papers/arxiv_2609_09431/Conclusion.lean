module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Lee Condrey, "Finite Configurations Cannot Generate a Constant Trace in Rule 30",
arXiv:2609.09431, https://arxiv.org/abs/2609.09431. Original paper copyright (c) 2026 David Lee
Condrey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_09431.Horizon

/-!
# Section 5 Structural Observation: Prescribed Finite Traces and Linear Period-2 Growth

This module formalizes the structural observation in Section 5 (Conclusion) of
`zero-tail-note.tex`: for any prescribed central trace
`c : ℕ → Bool` and any compatible right half `R : ℕ → Bool` (with `R 0 = c 0`), left permutivity
constructs a unique configuration `x : ℤ → Bool` extending `R` with `Tr(x) = c`. Truncating `x`
to `[-w, w]` preserves the prescribed trace through time `w` by light-cone locality. In
particular, taking a period-`2` alternating trace `c_t = (t % 2 = 1)` yields, for every support
radius `w ≥ 1`, a nonzero configuration supported in `[-w, w]` whose central trace is `2`-periodic
for at least `w + 1` steps (`0 ≤ t ≤ w`), witnessing the linear lower bound `H(2, w) ≥ w` of
Section 5.

## Main declarations

* `Dynamics.Rule30.rightSpaceTime`, `Dynamics.Rule30.leftSpaceTime`,
  `Dynamics.Rule30.prescribedGrid`, `Dynamics.Rule30.prescribedTraceRow`: recursive space-time
  reconstruction of the unique configuration matching a prescribed trace `c : ℕ → Bool` and
  compatible right half `R : ℕ → Bool`.
* `Dynamics.Rule30.existsUnique_of_prescribed_trace`: existence and uniqueness of a Rule 30
  configuration realizing any prescribed central trace `c` and compatible right half `R`.
* `Dynamics.Rule30.exists_finite_radius_matching_trace`: for any radius `w` and prescribed trace
  `c` with `R 0 = c 0`, there is a configuration supported in `[-w, w]` whose central trace agrees
  with `c` for all `0 ≤ t ≤ w`.
* `Dynamics.Rule30.periodTwo_horizon_ge`: Section 5 lower bound — for every `w ≥ 1`, there exists
  a nonzero configuration `x` with `supp(x) ⊆ [-w, w]` whose central trace satisfies
  `Tr(x)_t = decide (t % 2 = 1)` for all `0 ≤ t ≤ w` (hence `Tr(x)_{t+2} = Tr(x)_t` for all
  `t + 2 ≤ w`), demonstrating that no constant-independent bounded horizon exists at period `2`.

## Source correspondence

Corresponds to `zero-tail-note.tex`, Section 5 (lines 442–451):

- Unique left-half realization of an arbitrary prescribed trace by left permutivity:
  `Dynamics.Rule30.existsUnique_of_prescribed_trace`.
- Finite support radius `w` realization through time `w` and the period-`2` lower bound
  `H(2, w) ≥ w`: `Dynamics.Rule30.exists_finite_radius_matching_trace`,
  `Dynamics.Rule30.periodTwo_horizon_ge`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Dynamics.Rule30

/-! ### Exact space-time inversion for an arbitrary prescribed central trace -/

/-- The right-side evolution of a right half `R : ℕ → Bool` under Rule 30, coupled to a prescribed
central trace `c : ℕ → Bool` at site `0`. -/
def rightSpaceTime (c R : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, j => R j
  | t + 1, 0 => c (t + 1)
  | t + 1, j + 1 =>
    localRule (rightSpaceTime c R t j) (rightSpaceTime c R t (j + 1))
      (rightSpaceTime c R t (j + 2))

/-- The left-side space-time grid `leftSpaceTime c R k t` representing `(F^[t] x) (-k)` for
`k : ℕ`, defined recursively column by column via the left-permutive inversion
`x_{i-1} = F(x)_i ⊕ (x_i ∨ x_{i+1})`. -/
def leftSpaceTime (c R : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, t => c t
  | 1, t => xor (c (t + 1)) (c t || rightSpaceTime c R t 1)
  | k + 2, t =>
    xor (leftSpaceTime c R (k + 1) (t + 1))
      (leftSpaceTime c R (k + 1) t || leftSpaceTime c R k t)

/-- The combined space-time grid `prescribedGrid c R t i` on `ℕ × ℤ`. -/
def prescribedGrid (c R : ℕ → Bool) (t : ℕ) (i : ℤ) : Bool :=
  if 0 ≤ i then rightSpaceTime c R t i.toNat else leftSpaceTime c R (-i).toNat t

private lemma rightSpaceTime_zero_col {c R : ℕ → Bool} (h0 : R 0 = c 0) (t : ℕ) :
    rightSpaceTime c R t 0 = c t := by
  cases t with
  | zero => exact h0
  | succ t => rfl

private lemma prescribedGrid_nonneg (c R : ℕ → Bool) (t : ℕ) (j : ℕ) :
    prescribedGrid c R t (j : ℤ) = rightSpaceTime c R t j := by
  simp [prescribedGrid]

private lemma prescribedGrid_zero {c R : ℕ → Bool} (h0 : R 0 = c 0) (t : ℕ) :
    prescribedGrid c R t 0 = c t := by
  simpa [prescribedGrid] using rightSpaceTime_zero_col h0 t

private lemma prescribedGrid_neg_pos (c R : ℕ → Bool) (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    prescribedGrid c R t (-(k : ℤ)) = leftSpaceTime c R k t := by
  have hneg : ¬ (0 ≤ -(k : ℤ)) := by omega
  rw [prescribedGrid, ite_eq_right hneg]
  have hto : (- -(k : ℤ)).toNat = k := by omega
  rw [hto]

private lemma prescribedGrid_step {c R : ℕ → Bool} (h0 : R 0 = c 0) (t : ℕ) (i : ℤ) :
    prescribedGrid c R (t + 1) i =
      localRule (prescribedGrid c R t (i - 1)) (prescribedGrid c R t i)
        (prescribedGrid c R t (i + 1)) := by
  by_cases hi : 0 < i
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.toNat ≠ 0)
    have hi_sub : i - 1 = (j : ℤ) := by omega
    have hi_add : i + 1 = ((j + 2 : ℕ) : ℤ) := by omega
    have hi_eq : i = ((j + 1 : ℕ) : ℤ) := by omega
    rw [hi_sub, hi_add, hi_eq, prescribedGrid_nonneg, prescribedGrid_nonneg,
      prescribedGrid_nonneg, prescribedGrid_nonneg]
    rfl
  · by_cases hi0 : i = 0
    · subst hi0
      rw [prescribedGrid_zero h0 (t + 1), prescribedGrid_zero h0 t]
      have hm1 : (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) := by omega
      have hp1 : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) := by omega
      rw [hm1, hp1, prescribedGrid_neg_pos c R t le_rfl, prescribedGrid_nonneg]
      change c (t + 1) =
        xor (xor (c (t + 1)) (c t || rightSpaceTime c R t 1)) (c t || rightSpaceTime c R t 1)
      cases c (t + 1) <;> cases (c t || rightSpaceTime c R t 1) <;> rfl
    · set k := (-i).toNat
      have hk1 : 1 ≤ k := by omega
      have hi_sub : i - 1 = -((k + 1 : ℕ) : ℤ) := by omega
      have hi_add : i + 1 = -((k - 1 : ℕ) : ℤ) := by omega
      have hi_eq : i = -(k : ℤ) := by omega
      rw [hi_sub, hi_add, hi_eq, prescribedGrid_neg_pos c R (t + 1) hk1,
        prescribedGrid_neg_pos c R t (by omega), prescribedGrid_neg_pos c R t hk1]
      by_cases hk_eq : k = 1
      · rw [hk_eq]
        simp only [Nat.sub_self, Nat.cast_zero, neg_zero, prescribedGrid_zero h0 t]
        change leftSpaceTime c R 1 (t + 1) =
          xor (xor (leftSpaceTime c R 1 (t + 1)) (leftSpaceTime c R 1 t || c t))
            (leftSpaceTime c R 1 t || c t)
        cases leftSpaceTime c R 1 (t + 1) <;> cases (leftSpaceTime c R 1 t || c t) <;> rfl
      · have hkm1 : 1 ≤ k - 1 := by omega
        rw [prescribedGrid_neg_pos c R t hkm1]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
        rw [hm]
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        rw [hsub1]
        change leftSpaceTime c R (m + 2) (t + 1) =
          xor (xor (leftSpaceTime c R (m + 2) (t + 1))
              (leftSpaceTime c R (m + 2) t || leftSpaceTime c R (m + 1) t))
            (leftSpaceTime c R (m + 2) t || leftSpaceTime c R (m + 1) t)
        cases leftSpaceTime c R (m + 2) (t + 1) <;>
          cases (leftSpaceTime c R (m + 2) t || leftSpaceTime c R (m + 1) t) <;> rfl

/-- The initial row `t = 0` of the space-time inversion for prescribed central trace `c` and
compatible right half `R`. -/
def prescribedTraceRow (c R : ℕ → Bool) : ℤ → Bool :=
  prescribedGrid c R 0

/-- Definitional expansion of `prescribedTraceRow`. -/
theorem prescribedTraceRow_def (c R : ℕ → Bool) :
    prescribedTraceRow c R = prescribedGrid c R 0 := rfl

private lemma step_iterate_prescribedTraceRow {c R : ℕ → Bool} (h0 : R 0 = c 0) (t : ℕ) :
    step^[t] (prescribedTraceRow c R) = prescribedGrid c R t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    rw [step_apply]
    exact (prescribedGrid_step h0 t i).symm

/-- Existence and uniqueness of a Rule 30 configuration realizing any prescribed central trace
`c : ℕ → Bool` and any compatible right half `R : ℕ → Bool` (`R 0 = c 0`). -/
theorem existsUnique_of_prescribed_trace {c R : ℕ → Bool} (h0 : R 0 = c 0) :
    ∃! x : ℤ → Bool, rightCoord x = R ∧ trace x = c := by
  refine ⟨prescribedTraceRow c R, ⟨?_, ?_⟩, ?_⟩
  · funext j
    simp [rightCoord_apply, prescribedTraceRow, prescribedGrid_nonneg, rightSpaceTime]
  · funext t
    rw [trace_apply, step_iterate_prescribedTraceRow h0 t, prescribedGrid_zero h0 t]
  · rintro y ⟨hyR, hyTr⟩
    apply eq_of_eq_on_nonneg_of_trace_eq
    · intro i hi
      have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
      have hy := congrFun hyR i.toNat
      simp only [rightCoord_apply, hcast] at hy
      rw [hy, prescribedTraceRow, ← hcast, prescribedGrid_nonneg]
      rfl
    · rw [hyTr]
      funext t
      rw [trace_apply, step_iterate_prescribedTraceRow h0 t, prescribedGrid_zero h0 t]

/-- Truncating `prescribedTraceRow c R` to `[-w, w]` produces a configuration supported in
`[-w, w]` whose central trace matches `c` at every time `0 ≤ t ≤ w`. -/
theorem exists_finite_radius_matching_trace (w : ℕ) (c R : ℕ → Bool) (h0 : R 0 = c 0) :
    ∃ x : ℤ → Bool,
      SuppInRadius w x ∧
      (∀ t : ℕ, t ≤ w → trace x t = c t) ∧
      (∀ j : ℕ, j ≤ w → rightCoord x j = R j) := by
  let x : ℤ → Bool := fun i ↦
    if -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) then prescribedTraceRow c R i else false
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem_supp_iff] at hi
    by_contra hnot
    rw [Set.mem_Icc] at hnot
    simp only [x, ite_eq_right hnot] at hi
    exact Bool.false_ne_true hi
  · intro t ht
    have hcone : trace x t = trace (prescribedTraceRow c R) t :=
      trace_eq_of_eq_on_Icc fun j hj1 hj2 ↦ by
        simp only [x, ite_eq_left (show -(w : ℤ) ≤ j ∧ j ≤ (w : ℤ) by omega)]
    rw [hcone, trace_apply, step_iterate_prescribedTraceRow h0 t, prescribedGrid_zero h0 t]
  · intro j hj
    have hbd : -(w : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (w : ℤ) := by omega
    simp only [rightCoord_apply, x, ite_eq_left hbd, prescribedTraceRow, prescribedGrid_nonneg,
      rightSpaceTime]

/-- Linear lower bound for period-`2` central-trace prefixes: for every support radius `w ≥ 1`,
there exists a nonzero configuration `x` with `supp(x) ⊆ [-w, w]` whose central trace follows the
strictly period-`2` sequence `t ↦ decide (t % 2 = 1)` for all `0 ≤ t ≤ w` (in particular,
`trace x (t + 2) = trace x t` whenever `t + 2 ≤ w`). -/
theorem periodTwo_horizon_ge {w : ℕ} (hw : 1 ≤ w) :
    ∃ x : ℤ → Bool,
      x ∈ nonzeroRadiusSet w ∧
      (∀ t : ℕ, t ≤ w → trace x t = decide (t % 2 = 1)) ∧
      (∀ t : ℕ, t + 2 ≤ w → trace x (t + 2) = trace x t) := by
  let c : ℕ → Bool := fun t ↦ decide (t % 2 = 1)
  let R : ℕ → Bool := fun _ ↦ false
  have h0 : R 0 = c 0 := rfl
  obtain ⟨x, hsupp, htr, _⟩ := exists_finite_radius_matching_trace w c R h0
  have hne : x ≠ zeroConfig := by
    intro hx0
    have h1 := htr 1 hw
    rw [hx0, trace_zeroConfig] at h1
    exact Bool.false_ne_true h1
  refine ⟨x, ⟨hne, hsupp⟩, htr, ?_⟩
  intro t ht
  rw [htr (t + 2) ht, htr t (by omega)]
  have hmod : (t + 2) % 2 = t % 2 := by omega
  simp [c, hmod]

end Dynamics.Rule30
