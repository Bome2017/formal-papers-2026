module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rutschmann, "Small and Large
   Quasi-Kernels in General Digraphs", arXiv:2610.29659, https://arxiv.org/abs/2610.29659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29659.LargeQuasiKernel
public import Papers.arxiv_2610_29659.SmallReduction

/-!
# Small Quasi-Kernels of Size at Most `n - n^{2/3} / (51 ln^{2/3} n)`

This module formalizes Section 4.3 and Theorem 3 of Rutschmann's paper
(`arxiv.tex`) under standard Lean axioms, combining the main large
quasi-kernel bound (`main_large`) with the sublinear reduction (`main_reduction`) and the
Chvátal–Lovász baseline (`small_root_n`) to prove that every source-free finite loopless digraph on
`n` vertices admits a quasi-kernel of cardinality at most `n - n^{2/3} / (51 (ln n)^{2/3})`.

We also construct concrete directed cycles on `Fin n` (`n ≥ 3`) and instantiate `main_large`,
`main_reduction`, and `main_small` on them to witness joint hypothesis satisfiability on genuine
non-degenerate source-free digraphs.

## Main declarations

- `Papers.arxiv_2610_29659.largeQuasiKernelBoundFn`,
  `Papers.arxiv_2610_29659.largeQuasiKernelBoundFn_mono`,
  `Papers.arxiv_2610_29659.exists_isStepKernel_two_largeQuasiKernelBoundFn`
- `Papers.arxiv_2610_29659.main_small`
- `Papers.arxiv_2610_29659.directedCycle`,
  `Papers.arxiv_2610_29659.directedCycle_exists_small_and_large_quasiKernel`

## Source correspondence

- `arxiv.tex` (Section 1, lines 200–202; Section 4.3, lines 643–650):
  - Truncated monotone large-quasi-kernel bound function (lines 644–647):
    `largeQuasiKernelBoundFn`, `largeQuasiKernelBoundFn_mono`,
    `exists_isStepKernel_two_largeQuasiKernelBoundFn`.
  - `\label{theo:main_small}` (lines 200–202, 647–650): `main_small`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29659

/-! ### 1. Monotone Truncated Large Quasi-Kernel Bound Function -/

section MonotoneLargeBoundFn

/-- The truncated non-decreasing lower-bound function from Section 4.3 (`arxiv.tex` line 646):
`0` for `m < 3` and `0.2917 * m^{2/3} / (ln m)^{2/3}` for `m ≥ 3`. -/
noncomputable def largeQuasiKernelBoundFn (m : ℕ) : ℝ :=
  if m < 3 then 0
  else (2917 / 10000 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (m : ℝ)) ^ ((2 : ℝ) / 3)

/-- Definitional unfolding of `largeQuasiKernelBoundFn`. -/
lemma largeQuasiKernelBoundFn_def (m : ℕ) :
    largeQuasiKernelBoundFn m =
      if m < 3 then 0
      else (2917 / 10000 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) :=
  rfl

/-- `largeQuasiKernelBoundFn` is non-negative for all `m : ℕ`. -/
theorem largeQuasiKernelBoundFn_nonneg (m : ℕ) : 0 ≤ largeQuasiKernelBoundFn m := by
  rw [largeQuasiKernelBoundFn_def]
  split_ifs with hm
  · exact le_rfl
  · have hm3 : 3 ≤ m := Nat.le_of_not_lt hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    positivity

private lemma div_log_mono_of_three_le {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (a : ℝ) / Real.log (a : ℝ) ≤ (b : ℝ) / Real.log (b : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hloga_gt1 : 1 < Real.log (a : ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log ha_pos]
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast ha)
  have hloga_pos : 0 < Real.log (a : ℝ) := by linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    hloga_pos.trans_le (Real.log_le_log ha_pos hab_real)
  rw [div_le_div_iff₀ hloga_pos hlogb_pos]
  let u : ℝ := Real.log ((b : ℝ) / (a : ℝ))
  have hu_nonneg : 0 ≤ u := Real.log_nonneg ((one_le_div ha_pos).mpr hab_real)
  have hb_eq : (b : ℝ) = (a : ℝ) * Real.exp u := by
    dsimp only [u]
    rw [Real.exp_log (div_pos hb_pos ha_pos), mul_div_cancel₀ _ ha_pos.ne']
  have hlogb_eq : Real.log (b : ℝ) = Real.log (a : ℝ) + u := by
    rw [hb_eq, Real.log_mul ha_pos.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hexp_ge : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  rw [hlogb_eq, hb_eq]
  nlinarith

/-- `largeQuasiKernelBoundFn` is non-decreasing (`Monotone`) on `ℕ`. -/
theorem largeQuasiKernelBoundFn_mono : Monotone largeQuasiKernelBoundFn := by
  intro a b hab
  by_cases hb3 : b < 3
  · have ha3 : a < 3 := lt_of_le_of_lt hab hb3
    simp [largeQuasiKernelBoundFn_def, ha3, hb3]
  · by_cases ha3 : a < 3
    · rw [largeQuasiKernelBoundFn_def, ite_eq_left ha3]
      exact largeQuasiKernelBoundFn_nonneg b
    · have ha_ge3 : 3 ≤ a := Nat.le_of_not_lt ha3
      have hb_ge3 : 3 ≤ b := Nat.le_of_not_lt hb3
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      rw [largeQuasiKernelBoundFn_def, ite_eq_right ha3, largeQuasiKernelBoundFn_def,
        ite_eq_right hb3, mul_div_assoc, mul_div_assoc, ← Real.div_rpow ha_pos.le hloga_pos.le,
        ← Real.div_rpow hb_pos.le hlogb_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Real.rpow_le_rpow (div_nonneg ha_pos.le hloga_pos.le)
        (div_log_mono_of_three_le ha_ge3 hab) (by norm_num)

/-- Every finite loopless digraph `E` on `Fin m` admits a quasi-kernel `Q` with closed
out-neighborhood size at least `largeQuasiKernelBoundFn m`. -/
theorem exists_isStepKernel_two_largeQuasiKernelBoundFn (m : ℕ) (E : Digraph (Fin m))
    (hE : E.IsLoopless) :
    ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧
      largeQuasiKernelBoundFn m ≤ ((E.closedOutImage Q).ncard : ℝ) := by
  by_cases hm3 : m < 3
  · obtain ⟨Q, hQ⟩ := hE.exists_isStepKernel_two
    refine ⟨Q, hQ, ?_⟩
    rw [largeQuasiKernelBoundFn_def, ite_eq_left hm3]
    exact Nat.cast_nonneg _
  · have hm2 : 2 ≤ Nat.card (Fin m) := by
      rw [Nat.card_fin]
      omega
    obtain ⟨Q, hQ, hle⟩ := main_large hE hm2
    rw [Nat.card_fin] at hle
    refine ⟨Q, hQ, ?_⟩
    rwa [largeQuasiKernelBoundFn_def, ite_eq_right hm3]

end MonotoneLargeBoundFn

/-! ### 2. Main Small Quasi-Kernel Theorem -/

section MainSmallTheorem

private lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma small_n_bound_le_sqrt {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n ≤ 10) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
      Real.sqrt (n : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [div_lt_iff₀ (by norm_num), ← Real.exp_lt_exp,
      show Real.log 2 * 2 = ((2 : ℕ) : ℝ) * Real.log 2 by ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    hlog2_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_rpow_gt : (1 / 2 : ℝ) < (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by linarith)]
    norm_num
    have hsq : (1 / 2 : ℝ) ^ 2 < (Real.log (n : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlogn_gt (by norm_num) (by norm_num)
    linarith
  have hn_rpow_lt : (n : ℝ) ^ ((2 : ℝ) / 3) < 5 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hn_pos.le]
    norm_num
    have hn_le10 : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
    nlinarith
  have hlhs_lt : (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) < 2 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsqrt_ge : (2 / 5 : ℝ) ≤ Real.sqrt (n : ℝ) - 1 := by
    have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hn2)
    linarith [sqrt_two_bounds.1]
  exact hlhs_lt.le.trans hsqrt_ge

private lemma two_sub_sqrt_two_rpow_gt :
    (699 / 1000 : ℝ) < (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3) := by
  have hsub_gt : (585 / 1000 : ℝ) < 2 - Real.sqrt 2 := by linarith [sqrt_two_bounds.2]
  have hsub_pos : 0 < 2 - Real.sqrt 2 := by linarith
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [← Real.rpow_natCast ((2 - Real.sqrt 2) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hsub_pos.le]
  norm_num
  have hsq : (585 / 1000 : ℝ) ^ 2 < (2 - Real.sqrt 2) ^ 2 :=
    pow_lt_pow_left₀ hsub_gt (by norm_num) (by norm_num)
  linarith [show (699 / 1000 : ℝ) ^ 3 < (585 / 1000 : ℝ) ^ 2 by norm_num]

/-- **Theorem 3**: every source-free finite loopless digraph `D` on `n`
vertices admits a quasi-kernel `Q` of cardinality at most `n - n^{2/3} / (51 * (ln n)^{2/3})`. -/
theorem main_small {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hsrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) -
        (Nat.card V : ℝ) ^ ((2 : ℝ) / 3) /
          (51 * (Real.log (Nat.card V : ℝ)) ^ ((2 : ℝ) / 3)) := by
  by_cases hne : Nonempty V
  · have hn2 : 2 ≤ Nat.card V := two_le_card_of_isLoopless_of_not_isSource hD hsrc
    let n : ℕ := Nat.card V
    by_cases hn10 : n ≤ 10
    · obtain ⟨Q, hQ, hroot⟩ := small_root_n hD hsrc
      refine ⟨Q, hQ, ?_⟩
      have hbd := small_n_bound_le_sqrt hn2 hn10
      linarith
    · have hn11 : 11 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨Q, hQ, hred⟩ :=
        main_reduction largeQuasiKernelBoundFn_mono exists_isStepKernel_two_largeQuasiKernelBoundFn
          hD hsrc
      let m' : ℕ := ⌈(2 - Real.sqrt 2) * (n : ℝ)⌉₊
      have h2sub_gt : (585 / 1000 : ℝ) < 2 - Real.sqrt 2 := by linarith [sqrt_two_bounds.2]
      have h2sub_lt1 : 2 - Real.sqrt 2 < 1 := by linarith [sqrt_two_bounds.1]
      have hm'_gt3 : (3 : ℝ) < (2 - Real.sqrt 2) * (n : ℝ) := by
        have hn11_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
        nlinarith
      have hm'_ge3 : 3 ≤ m' := by
        have hlt : 3 < m' := Nat.lt_ceil.mpr hm'_gt3
        omega
      have hm'_not_lt3 : ¬ m' < 3 := by omega
      have hm'_le_n : m' ≤ n := by
        refine Nat.ceil_le.mpr ?_
        nlinarith
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
      have hlog_m'_pos : 0 < Real.log (m' : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < m'))
      have hlog_n_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_le :
          (Real.log (m' : ℝ)) ^ ((2 : ℝ) / 3) ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hlog_m'_pos.le
          (Real.log_le_log hm'_pos (by exact_mod_cast hm'_le_n)) (by norm_num)
      have hm'_rpow_ge :
          (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
            (m' : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.mul_rpow (by linarith : 0 ≤ 2 - Real.sqrt 2) hn_pos.le]
        exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
      have hcoeff1 :
          (1414 / 1000 - 1) / (3 * (1415 / 1000)) ≤
            (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) := by
        obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have hcoeff_prod :
          (1 / 51 : ℝ) ≤
            ((Real.sqrt 2 - 1) / (3 * Real.sqrt 2)) *
              (2917 / 10000 : ℝ) * (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3) := by
        have hrpow := two_sub_sqrt_two_rpow_gt.le
        have hnum :
            (1 / 51 : ℝ) ≤
              ((1414 / 1000 - 1) / (3 * (1415 / 1000))) *
                (2917 / 10000 : ℝ) * (699 / 1000 : ℝ) := by norm_num
        refine hnum.trans ?_
        have h1 :
            ((1414 / 1000 - 1) / (3 * (1415 / 1000))) * (2917 / 10000 : ℝ) ≤
              ((Real.sqrt 2 - 1) / (3 * Real.sqrt 2)) * (2917 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff1 (by norm_num)
        exact mul_le_mul h1 hrpow (by norm_num) (by positivity)
      have hf_eval :
          largeQuasiKernelBoundFn m' =
            (2917 / 10000 : ℝ) * (m' : ℝ) ^ ((2 : ℝ) / 3) /
              (Real.log (m' : ℝ)) ^ ((2 : ℝ) / 3) := by
        rw [largeQuasiKernelBoundFn_def, ite_eq_right hm'_not_lt3]
      have hterm_ge :
          (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
            (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * largeQuasiKernelBoundFn m' := by
        rw [hf_eval]
        have hstep1 :
            (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
              (((Real.sqrt 2 - 1) / (3 * Real.sqrt 2)) *
                (2917 / 10000 : ℝ) * (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3)) *
                ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) := by
          have hrew :
              (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) =
                (1 / 51 : ℝ) *
                  ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hcoeff_prod (by positivity)
        have hstep2 :
            (((Real.sqrt 2 - 1) / (3 * Real.sqrt 2)) *
              (2917 / 10000 : ℝ) * (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3)) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
            (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) *
              ((2917 / 10000 : ℝ) * (m' : ℝ) ^ ((2 : ℝ) / 3) /
                (Real.log (m' : ℝ)) ^ ((2 : ℝ) / 3)) := by
          have hfrac :
              (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
                  (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
                (m' : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (m' : ℝ)) ^ ((2 : ℝ) / 3) := by
            refine (div_le_div_of_nonneg_right hm'_rpow_ge (by positivity)).trans ?_
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_le
          have hrew1 :
              (((Real.sqrt 2 - 1) / (3 * Real.sqrt 2)) *
                (2917 / 10000 : ℝ) * (2 - Real.sqrt 2) ^ ((2 : ℝ) / 3)) *
                ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) =
              ((Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * (2917 / 10000 : ℝ)) *
                ((2 - Real.sqrt 2) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
                  (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) := by ring
          have hrew2 :
              (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) *
                ((2917 / 10000 : ℝ) * (m' : ℝ) ^ ((2 : ℝ) / 3) /
                  (Real.log (m' : ℝ)) ^ ((2 : ℝ) / 3)) =
              ((Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * (2917 / 10000 : ℝ)) *
                ((m' : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (m' : ℝ)) ^ ((2 : ℝ) / 3)) := by ring
          rw [hrew1, hrew2]
          have hc_nn : 0 ≤ (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * (2917 / 10000 : ℝ) := by
            have hgt : 1 < Real.sqrt 2 := by linarith [sqrt_two_bounds.1]
            positivity
          exact mul_le_mul_of_nonneg_left hfrac hc_nn
        exact hstep1.trans hstep2
      refine ⟨Q, hQ, ?_⟩
      change (Q.ncard : ℝ) ≤
        (n : ℝ) - (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3))
      change (Q.ncard : ℝ) ≤
        (n : ℝ) - (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * largeQuasiKernelBoundFn m' at hred
      linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (.inl ‹IsEmpty V›)
    refine ⟨∅, ⟨Digraph.isStableSet_empty D, fun v ↦ isEmptyElim v⟩, ?_⟩
    rw [hcard0, Set.ncard_empty, Nat.cast_zero, Real.zero_rpow (by norm_num), zero_div, sub_zero]

end MainSmallTheorem

/-! ### 3. Concrete Non-Degenerate Intended-Domain Benchmarks -/

section ConcreteBenchmarks

/-- The directed `n`-cycle on `Fin n`, with arcs `i → (i + 1) mod n` for `i ≠ j`. For `n ≥ 3`
(and in particular odd `n ≥ 3`, which have no 1-step kernel), this forms an infinite family of
non-degenerate loopless source-free digraphs. -/
def directedCycle (n : ℕ) : Digraph (Fin n) where
  Adj i j := i ≠ j ∧ j.val = (i.val + 1) % n

/-- Definitional characterization of adjacency in `directedCycle n`. -/
@[simp]
lemma directedCycle_adj {n : ℕ} (i j : Fin n) :
    (directedCycle n).Adj i j ↔ i ≠ j ∧ j.val = (i.val + 1) % n :=
  Iff.rfl

/-- `directedCycle n` is loopless for every `n : ℕ`. -/
theorem directedCycle_isLoopless (n : ℕ) : (directedCycle n).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- For `2 ≤ n`, `directedCycle n` is source-free: every vertex `j` has predecessor `(j - 1) mod n`.
-/
theorem directedCycle_not_isSource {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ¬ (directedCycle n).IsSource j := by
  rw [Digraph.isSource_iff]
  push Not
  let prevVal : ℕ := (j.val + (n - 1)) % n
  have hprev_lt : prevVal < n := Nat.mod_lt _ (by omega)
  refine ⟨⟨prevVal, hprev_lt⟩, ?_⟩
  rw [directedCycle_adj]
  have hmod_succ : (prevVal + 1) % n = j.val := by
    dsimp only [prevVal]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.val + (n - 1) + 1 = j.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  refine ⟨?_, hmod_succ.symm⟩
  intro heq
  have hval : prevVal = j.val := congrArg Fin.val heq
  rw [hval] at hmod_succ
  have hj_lt : j.val < n := j.isLt
  by_cases hj1 : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hj1] at hmod_succ
    omega
  · have hjeq : j.val + 1 = n := by omega
    rw [hjeq, Nat.mod_self] at hmod_succ
    omega

/-- Joint non-vacuity and intended-domain instantiation on `directedCycle n` (`2 ≤ n`):
`directedCycle n` simultaneously satisfies all hypotheses of `main_large`, `main_reduction`
(with `largeQuasiKernelBoundFn`), and `main_small`. -/
theorem directedCycle_exists_small_and_large_quasiKernel {n : ℕ} (hn : 2 ≤ n) :
    (∃ Q_large : Set (Fin n), (directedCycle n).IsStepKernel 2 Q_large ∧
      (2917 / 10000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
        (((directedCycle n).closedOutImage Q_large).ncard : ℝ)) ∧
    (∃ Q_red : Set (Fin n), (directedCycle n).IsStepKernel 2 Q_red ∧
      (Q_red.ncard : ℝ) ≤ (n : ℝ) -
        (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) *
          largeQuasiKernelBoundFn ⌈(2 - Real.sqrt 2) * (n : ℝ)⌉₊) ∧
    (∃ Q_small : Set (Fin n), (directedCycle n).IsStepKernel 2 Q_small ∧
      (Q_small.ncard : ℝ) ≤ (n : ℝ) -
        (n : ℝ) ^ ((2 : ℝ) / 3) / (51 * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3))) := by
  have hcard : Nat.card (Fin n) = n := Nat.card_fin n
  have hn' : 2 ≤ Nat.card (Fin n) := by rwa [hcard]
  have hloop := directedCycle_isLoopless n
  have hsrc := directedCycle_not_isSource hn
  obtain ⟨Q₁, hQ₁, h1⟩ := main_large hloop hn'
  obtain ⟨Q₂, hQ₂, h2⟩ :=
    main_reduction largeQuasiKernelBoundFn_mono exists_isStepKernel_two_largeQuasiKernelBoundFn
      hloop hsrc
  obtain ⟨Q₃, hQ₃, h3⟩ := main_small hloop hsrc
  rw [hcard] at h1 h2 h3
  exact ⟨⟨Q₁, hQ₁, h1⟩, ⟨Q₂, hQ₂, h2⟩, ⟨Q₃, hQ₃, h3⟩⟩

end ConcreteBenchmarks

end Papers.arxiv_2610_29659
