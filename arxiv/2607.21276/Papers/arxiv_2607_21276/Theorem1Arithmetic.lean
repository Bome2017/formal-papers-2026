module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mihajlin, "If
   Edge Coloring is Hard under SETH, then SETH is False", arXiv:2607.21276,
   https://arxiv.org/abs/2607.21276, DOI: https://doi.org/10.1137/1.9781611977936.12. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21276.EdgeColoring
public import Papers.arxiv_2607_21276.BruteForceSAT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Square Root and Quantitative Bounds for Theorem 1

Provides the 5-instruction Word-RAM integer square root subroutine `natSqrtCode` together with the
standalone real and natural-number inequalities used by `Theorem1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_21276

open Cslib.WordRAM

/-! ### Integer Square Root on the Word RAM (`natSqrtCode`) -/

/-- Compute `Nat.sqrt (x.regs 0)` into register `1` in `≤ 5 * v + 12` steps, leaving memory
unchanged. -/
def natSqrtCode : Code .standard 6 :=
  let r0 : Fin 6 := 0; let r1 : Fin 6 := 1; let r2 : Fin 6 := 2
  let r3 : Fin 6 := 3; let r4 : Fin 6 := 4; let r5 : Fin 6 := 5
  .seq (ram[ r1 ← #0; r2 ← #1; r3 ← #1; r4 ← #1; r5 ← r0 + r4 ])
    (.loop (.lt r3 r5) (ram[ r1 ← r1 + r4; r2 ← r2 + r4; r3 ← r2 * r2 ]))

theorem isRandFree_natSqrtCode : natSqrtCode.IsRandFree := by
  simp [natSqrtCode, Code.IsRandFree]

theorem natSqrtCode_exec {W : ℕ} {x : Data 6} (hv : Fits W (2 * x.regs 0 + 10)) :
    ∃ y : Data 6, ExecWithin W natSqrtCode x y (5 * x.regs 0 + 12) ∧
      y.regs 1 = Nat.sqrt (x.regs 0) ∧ y.mem = x.mem := by
  set v := x.regs 0
  have h1_f : Fits W 1 := Fits.of_le hv (by omega)
  have hv1_f : Fits W (v + 1) := Fits.of_le hv (by omega)
  let x1 := x.set 1 0; let x2 := x1.set 2 1; let x3 := x2.set 3 1
  let x4 := x3.set 4 1; let x5 := x4.set 5 (v + 1)
  have hpre : ExecWithin W (.seq (.op (.const 1 0)) (.seq (.op (.const 2 1))
      (.seq (.op (.const 3 1)) (.seq (.op (.const 4 1)) (.op (.bin .add 5 0 4)))))) x x5 5 := by
    have e5 : ExecWithin W (.op (.bin .add 5 0 4)) x4 x5 1 := by
      simpa [x5, x4, x3, x2, x1, v] using ExecWithin.bin (w := W) (x := x4) (f := .add) (d :=
        5) (i := 0) (j := 4) (by simpa [x4, x3, x2, x1, v] using hv1_f)
    exact (ExecWithin.const (fits_zero W)).seq ((ExecWithin.const h1_f).seq
      ((ExecWithin.const h1_f).seq ((ExecWithin.const h1_f).seq e5)))
  let I (u : Data 6) : Prop :=
    u.regs 4 = 1 ∧ u.regs 5 = v + 1 ∧ u.mem = x.mem ∧
      u.regs 2 = u.regs 1 + 1 ∧ u.regs 3 = u.regs 2 * u.regs 2 ∧ u.regs 1 * u.regs 1 ≤ v
  have hI5 : I x5 := ⟨by simp [x5, x4], by simp [x5], rfl, by simp [x5, x4, x3, x2, x1],
    by simp [x5, x4, x3, x2], by simp [x5, x4, x3, x2, x1]⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_invariant (w := W) (cond := .lt 3 5)
    (body := .seq (.op (.bin .add 1 1 4)) (.seq (.op (.bin .add 2 2 4)) (.op (.bin .mul 3 2 2))))
    I (fun u => v + 1 - u.regs 1)
    (fun u hu hc => by
      obtain ⟨hu4, hu5, humem, hu2, hu3, husq⟩ := hu
      have hsq_le : u.regs 2 * u.regs 2 ≤ v := by simp [Cond.Holds, hu5, hu3] at hc; omega
      have hu1_lt : u.regs 1 < v + 1 := by nlinarith
      have h2_f : Fits W (u.regs 2 + 1) := Fits.of_le hv (by nlinarith)
      have hsq_f : Fits W ((u.regs 2 + 1) * (u.regs 2 + 1)) := Fits.of_le hv (by nlinarith)
      let u1 := u.set 1 (u.regs 1 + 1)
      let u2 := u1.set 2 (u.regs 2 + 1)
      let u3 := u2.set 3 ((u.regs 2 + 1) * (u.regs 2 + 1))
      have he1 : ExecWithin W (.op (.bin .add 1 1 4)) u u1 1 := by
        simpa [u1, hu4] using ExecWithin.bin (w := W) (x := u) (f := .add) (d := 1) (i := 1) (j :=
          4) (by simpa [hu4] using Fits.of_le hv (by omega))
      have he2 : ExecWithin W (.op (.bin .add 2 2 4)) u1 u2 1 := by
        simpa [u2, u1, hu4] using ExecWithin.bin (w := W) (x := u1) (f := .add) (d := 2) (i :=
          2) (j := 4) (by simpa [u1, hu4] using h2_f)
      have he3 : ExecWithin W (.op (.bin .mul 3 2 2)) u2 u3 1 := by
        simpa [u3, u2, u1] using ExecWithin.bin (w := W) (x := u2) (f := .mul) (d := 3) (i :=
          2) (j := 2) (by simpa [u2, u1] using hsq_f)
      exact ⟨u3, he1.seq (he2.seq he3),
        ⟨by simp [u3, u2, u1, hu4], by simp [u3, u2, u1, hu5], humem,
          by simp [u3, u2, u1, hu2], by simp [u3, u2], by simpa [u3, u2, u1, hu2] using hsq_le⟩,
        by simp [u3, u2, u1]; omega⟩) hI5
  obtain ⟨_, hy5, hymem, hy2, hy3, hysq⟩ := hIy
  have hlt : v < (y.regs 1 + 1) * (y.regs 1 + 1) := by
    simp [Cond.Holds, hy5, hy3, hy2] at hstop; omega
  have hsqrt : y.regs 1 = Nat.sqrt v := by
    apply le_antisymm
    · exact Nat.le_sqrt.mpr hysq
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by simpa [sq] using hlt))
  have ht : 5 + ((v + 1 - x5.regs 1) * (1 + (1 + 1) + 2) + 2) ≤ 5 * v + 12 := by
    simp [x5, x4, x3, x2, x1]; omega
  exact ⟨y, (hpre.seq hy).mono ht, hsqrt, hymem⟩

/-! ### Elementary Real and Natural-Number Bounds for Theorem 1 -/

theorem th1_linear_sq_le_exp_half {α : ℝ} (hα : 1 < α) (t : ℕ) :
    (18 * (t.choose 2 + 2) + 55 + 5 : ℝ) ≤
      (36 / Real.log α + 96) * (α ^ (t ^ 2)) ^ (1 / 2 : ℝ) := by
  have hlog : 0 < Real.log α := Real.log_pos hα
  have hα0 : 0 ≤ α := by linarith
  have ht_le : (t.choose 2 : ℝ) ≤ (t ^ 2 : ℝ) := by
    have h1 : t.choose 2 ≤ t ^ 2 := by
      have := Nat.choose_two_right t
      have : t * (t - 1) ≤ t ^ 2 := by
        calc t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
          _ = t ^ 2 := (sq t).symm
      omega
    exact_mod_cast h1
  have hrpow : (α ^ (t ^ 2)) ^ (1 / 2 : ℝ) = Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2)) := by
    rw [← Real.rpow_natCast α (t ^ 2), ← Real.rpow_mul hα0, Real.rpow_def_of_pos (by linarith)]
    push_cast; congr 1; ring
  rw [hrpow]
  have hexp := Real.add_one_le_exp ((t ^ 2 : ℝ) * (Real.log α / 2))
  have h1 : 1 ≤ Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2)) := by
    have : 0 ≤ (t ^ 2 : ℝ) * (Real.log α / 2) := by positivity
    linarith
  have hm : (t ^ 2 : ℝ) ≤ (2 / Real.log α) * Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2)) := by
    have hmul : (t ^ 2 : ℝ) * (Real.log α / 2) * (2 / Real.log α) ≤
        Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2)) * (2 / Real.log α) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlhs : (t ^ 2 : ℝ) * (Real.log α / 2) * (2 / Real.log α) = (t ^ 2 : ℝ) := by
      field_simp [hlog.ne']
    linarith
  have h18 : (18 : ℝ) * (t.choose 2 : ℝ) ≤
      (36 / Real.log α) * Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2)) := by
    calc (18 : ℝ) * (t.choose 2 : ℝ) ≤ 18 * (t ^ 2 : ℝ) := by linarith
      _ ≤ 18 * ((2 / Real.log α) * Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2))) := by linarith
      _ = (36 / Real.log α) * Real.exp ((t ^ 2 : ℝ) * (Real.log α / 2)) := by ring
  linarith

theorem th1_six_pow_div_six_le_two_pow_half (n : ℕ) : (6 : ℕ) ^ (n / 6) ≤ 2 ^ (n / 2) := by
  have h1 : (6 : ℕ) ^ (n / 6) ≤ (2 ^ 3) ^ (n / 6) := Nat.pow_le_pow_left (by omega) _
  rw [← pow_mul] at h1
  exact h1.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

theorem th1_add_three_lt_two_pow {k : ℕ} (hk : 4 ≤ k) : k + 3 < 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl | hgt
    · decide
    · have := ih hgt; rw [pow_succ]; omega

theorem th1_k_choose_le (n t₀ : ℕ) : (Nat.sqrt (n / 6) + t₀).choose 2 ≤ n / 6 + t₀ ^ 2 := by
  set k_th := Nat.sqrt (n / 6) + t₀
  have h1 : k_th.choose 2 ≤ k_th ^ 2 / 2 := by
    have := Nat.choose_two_right k_th
    have : k_th * (k_th - 1) ≤ k_th ^ 2 := by
      calc k_th * (k_th - 1) ≤ k_th * k_th := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        _ = k_th ^ 2 := (sq k_th).symm
    omega
  have hsq : Nat.sqrt (n / 6) ^ 2 ≤ n / 6 := by rw [sq]; exact Nat.sqrt_le (n / 6)
  have h2ab : 2 * Nat.sqrt (n / 6) * t₀ ≤ Nat.sqrt (n / 6) ^ 2 + t₀ ^ 2 :=
    two_mul_le_add_sq _ _
  have hsum : k_th ^ 2 = Nat.sqrt (n / 6) ^ 2 + 2 * Nat.sqrt (n / 6) * t₀ + t₀ ^ 2 := by
    dsimp only [k_th]; ring
  omega

theorem th1_build_time_le (n t₀ : ℕ) :
    let k_th := Nat.sqrt (n / 6) + t₀
    2 ^ (k_th.choose 2 + 1) * (420 * (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2) + 420) + 25 ≤
      (6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2) + 900) + 100) * (n + 1) * 2 ^ (n / 2) := by
  set k_th := Nat.sqrt (n / 6) + t₀
  have hk_sq_le : k_th.choose 2 ≤ n / 6 + t₀ ^ 2 := th1_k_choose_le n t₀
  have h23 : 2 ^ (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2) = 2 * 6 ^ (k_th.choose 2) := by
    rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, ← mul_pow]; ring
  have h6_le : 6 ^ (k_th.choose 2) ≤ 6 ^ (t₀ ^ 2) * 2 ^ (n / 2) := by
    calc 6 ^ (k_th.choose 2) ≤ 6 ^ (n / 6 + t₀ ^ 2) := Nat.pow_le_pow_right (by omega) hk_sq_le
      _ = 6 ^ (t₀ ^ 2) * 6 ^ (n / 6) := by rw [pow_add, mul_comm]
      _ ≤ 6 ^ (t₀ ^ 2) * 2 ^ (n / 2) :=
        Nat.mul_le_mul_left _ (th1_six_pow_div_six_le_two_pow_half n)
  have hk1 : k_th.choose 2 + 1 ≤ (t₀ ^ 2 + 2) * (n + 1) := by
    have hdiv : n / 6 ≤ n := Nat.div_le_self n 6
    have hle_sum : n / 6 + t₀ ^ 2 + 1 ≤ (t₀ ^ 2 + 2) * (n + 1) := by
      calc n / 6 + t₀ ^ 2 + 1 ≤ n + 1 + t₀ ^ 2 := by omega
        _ ≤ n + 1 + t₀ ^ 2 * (n + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
        _ ≤ (t₀ ^ 2 + 2) * (n + 1) := by rw [add_mul]; omega
    omega
  have h2pow_le : 2 ^ (k_th.choose 2 + 1) ≤ 2 * 6 ^ (t₀ ^ 2) * 2 ^ (n / 2) := by
    have h1 : 1 ≤ 3 ^ (k_th.choose 2) := Nat.one_le_pow _ 3 (by omega)
    calc 2 ^ (k_th.choose 2 + 1) = 2 ^ (k_th.choose 2 + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * 6 ^ (k_th.choose 2) := h23
      _ ≤ 2 * (6 ^ (t₀ ^ 2) * 2 ^ (n / 2)) := Nat.mul_le_mul_left 2 h6_le
      _ = 2 * 6 ^ (t₀ ^ 2) * 2 ^ (n / 2) := (Nat.mul_assoc _ _ _).symm
  have hterm1 : 2 ^ (k_th.choose 2 + 1) * (420 * (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2)) ≤
      6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2)) * (n + 1) * 2 ^ (n / 2) := by
    calc 2 ^ (k_th.choose 2 + 1) * (420 * (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2))
        = 420 * (k_th.choose 2 + 1) * (2 ^ (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2)) := by ring
      _ = 840 * (k_th.choose 2 + 1) * 6 ^ (k_th.choose 2) := by rw [h23]; ring
      _ ≤ 840 * ((t₀ ^ 2 + 2) * (n + 1)) * (6 ^ (t₀ ^ 2) * 2 ^ (n / 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 840 hk1) h6_le
      _ ≤ 6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2)) * (n + 1) * 2 ^ (n / 2) := by
          have h840 : 840 * ((t₀ ^ 2 + 2) * (n + 1)) * (6 ^ (t₀ ^ 2) * 2 ^ (n / 2)) =
              840 * (6 ^ (t₀ ^ 2) * (t₀ ^ 2 + 2) * (n + 1) * 2 ^ (n / 2)) := by ring
          have h900 : 6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2)) * (n + 1) * 2 ^ (n / 2) =
              900 * (6 ^ (t₀ ^ 2) * (t₀ ^ 2 + 2) * (n + 1) * 2 ^ (n / 2)) := by ring
          rw [h840, h900]; exact Nat.mul_le_mul_right _ (by omega)
  have hterm2 : 2 ^ (k_th.choose 2 + 1) * 420 ≤ 6 ^ (t₀ ^ 2) * 900 * (n + 1) * 2 ^ (n / 2) := by
    calc 2 ^ (k_th.choose 2 + 1) * 420
        ≤ (2 * 6 ^ (t₀ ^ 2) * 2 ^ (n / 2)) * 420 := Nat.mul_le_mul_right 420 h2pow_le
      _ = 840 * (6 ^ (t₀ ^ 2) * 2 ^ (n / 2)) := by ring
      _ ≤ 900 * (6 ^ (t₀ ^ 2) * (n + 1) * 2 ^ (n / 2)) := by
          have : 6 ^ (t₀ ^ 2) * 2 ^ (n / 2) ≤ 6 ^ (t₀ ^ 2) * (n + 1) * 2 ^ (n / 2) := by
            rw [mul_assoc, mul_comm (n + 1), ← mul_assoc]
            exact Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) this
      _ = 6 ^ (t₀ ^ 2) * 900 * (n + 1) * 2 ^ (n / 2) := by ring
  have h25 : 25 ≤ 100 * (n + 1) * 2 ^ (n / 2) := by
    have h1 : 1 ≤ (n + 1) * 2 ^ (n / 2) := Nat.mul_pos (by omega) Nat.one_le_two_pow
    have h2 : 100 * 1 ≤ 100 * ((n + 1) * 2 ^ (n / 2)) := Nat.mul_le_mul_left 100 h1
    linarith only [h2]
  have hsum : 6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2)) * (n + 1) * 2 ^ (n / 2) +
      6 ^ (t₀ ^ 2) * 900 * (n + 1) * 2 ^ (n / 2) + 100 * (n + 1) * 2 ^ (n / 2) =
      (6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2) + 900) + 100) * (n + 1) * 2 ^ (n / 2) := by ring
  rw [Nat.mul_add]; linarith only [hterm1, hterm2, h25, hsum]

theorem th1_query_numVertices_le {α : ℝ} {C_A e_A B_L b t₀ n L t : ℕ}
    (hα : 1 < α) (hCA : 0 < C_A) (hBL_pos : 0 < B_L) (hb_pos : 0 < b) (ht0_ge2 : 2 ≤ t₀)
    (hsmall : B_L * Nat.log 2 (L + 1) < n)
    (hBL_ge : 48 * ((e_A : ℝ) + 1) * Real.log 2 / Real.log α ≤ (B_L : ℝ))
    (hb_ge : 48 * Real.log 2 / Real.log α ≤ (b : ℝ))
    (ht0_ge : Real.sqrt (2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) /
      Real.log α + 2) ≤ ((t₀ - 2 : ℕ) : ℝ))
    (h1 : (α ^ (t ^ 2)) ^ (1 / 2 : ℝ) ≤
      3 * (C_A : ℝ) * (((L + 1 : ℕ) : ℝ) ^ e_A) * (2 : ℝ) ^ (n / b)) :
    t ≤ Nat.sqrt (n / 6) + t₀ := by
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_t : (t ^ 2 : ℝ) * (Real.log α / 2) ≤
      Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) +
        ((n / b : ℕ) : ℝ) * Real.log 2 := by
    have hlhs : Real.log ((α ^ (t ^ 2)) ^ (1 / 2 : ℝ)) = (t ^ 2 : ℝ) * (Real.log α / 2) := by
      rw [Real.log_rpow (by positivity), Real.log_pow]; push_cast; ring
    have hll := Real.log_le_log (by positivity) h1
    rw [hlhs, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hll
    exact hll
  have hlogL : Real.log ((L + 1 : ℕ) : ℝ) ≤ (((n : ℝ) / (B_L : ℝ)) + 1) * Real.log 2 := by
    have hlt : ((L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (L + 1) + 1) := by
      exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (L + 1))
    have hll := Real.log_le_log (by exact_mod_cast Nat.succ_pos L) hlt
    rw [Real.log_pow] at hll
    have hdiv : (Nat.log 2 (L + 1) : ℝ) ≤ (n : ℝ) / (B_L : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast le_of_lt (by rw [mul_comm]; exact hsmall)
    push_cast at hll ⊢; nlinarith
  have hm_div : ((n / b : ℕ) : ℝ) ≤ (n : ℝ) / (b : ℝ) := Nat.cast_div_le
  have htsq_real : (t ^ 2 : ℝ) ≤ (n : ℝ) / 12 + ((t₀ - 2 : ℕ) : ℝ) ^ 2 := by
    have hmul : (t ^ 2 : ℝ) * (Real.log α / 2) * (2 / Real.log α) ≤
        (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * ((((n : ℝ) / (B_L : ℝ)) + 1) * Real.log 2) +
          ((n : ℝ) / (b : ℝ)) * Real.log 2) * (2 / Real.log α) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hlhs : (t ^ 2 : ℝ) * (Real.log α / 2) * (2 / Real.log α) = (t ^ 2 : ℝ) := by
      field_simp [hlogα.ne']
    rw [hlhs] at hmul
    have hBL_c : (e_A : ℝ) * Real.log 2 * (2 / Real.log α) / (B_L : ℝ) ≤ 1 / 24 := by
      rw [div_le_iff₀ (by positivity)]
      have h1' := (div_le_iff₀ hlogα).mp hBL_ge
      have h2' : (e_A : ℝ) * Real.log 2 * (2 / Real.log α) =
        2 * (e_A : ℝ) * Real.log 2 / Real.log α := by ring
      rw [h2', div_le_iff₀ hlogα]; nlinarith
    have hb_c : Real.log 2 * (2 / Real.log α) / (b : ℝ) ≤ 1 / 24 := by
      rw [div_le_iff₀ (by positivity)]
      have h1' := (div_le_iff₀ hlogα).mp hb_ge
      have h2' : Real.log 2 * (2 / Real.log α) = 2 * Real.log 2 / Real.log α := by ring
      rw [h2', div_le_iff₀ hlogα]; linarith
    have ht0_sq : 2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) / Real.log α + 2 ≤
        ((t₀ - 2 : ℕ) : ℝ) ^ 2 := by
      set A := 2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) / Real.log α + 2
      have hA_nn : 0 ≤ A := by
        have h3C : (1 : ℝ) ≤ 3 * (C_A : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * C_A)
        have := Real.log_nonneg h3C; positivity
      have := mul_self_le_mul_self (Real.sqrt_nonneg A) ht0_ge
      rwa [Real.mul_self_sqrt hA_nn, ← sq] at this
    have hcoeff : (Real.log (3 * (C_A : ℝ)) +
        (e_A : ℝ) * ((((n : ℝ) / (B_L : ℝ)) + 1) * Real.log 2) +
        ((n : ℝ) / (b : ℝ)) * Real.log 2) * (2 / Real.log α) =
        2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) / Real.log α +
        (n : ℝ) * ((e_A : ℝ) * Real.log 2 * (2 / Real.log α) / (B_L : ℝ) +
          Real.log 2 * (2 / Real.log α) / (b : ℝ)) := by ring
    rw [hcoeff] at hmul
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  by_contra hgt; push Not at hgt
  have h1' : Nat.sqrt (n / 6) + 1 + (t₀ - 2) + 1 ≤ t := by omega
  have h2' : n / 6 < (Nat.sqrt (n / 6) + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n / 6)
  have h3' : (n : ℝ) / 12 + ((t₀ - 2 : ℕ) : ℝ) ^ 2 <
      ((Nat.sqrt (n / 6) + 1 + (t₀ - 2) : ℕ) : ℝ) ^ 2 := by
    have h2r : (n : ℝ) / 12 < (((Nat.sqrt (n / 6) + 1) ^ 2 : ℕ) : ℝ) := by
      have h6 : (n : ℝ) / 6 < ((n / 6 : ℕ) : ℝ) + 1 := by
        have := Nat.lt_div_mul_add (by omega : 0 < 6) (a := n)
        have hr : (n : ℝ) < ((n / 6 : ℕ) : ℝ) * 6 + 6 := by exact_mod_cast this
        linarith
      have h2r' : ((n / 6 : ℕ) : ℝ) + 1 ≤ (((Nat.sqrt (n / 6) + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h2'
      nlinarith
    push_cast at h2r ⊢
    have hexp : (((Nat.sqrt (n / 6) : ℝ) + 1 + ((t₀ - 2 : ℕ) : ℝ)) ^ 2) =
        ((Nat.sqrt (n / 6) : ℝ) + 1) ^ 2 +
          2 * ((Nat.sqrt (n / 6) : ℝ) + 1) * ((t₀ - 2 : ℕ) : ℝ) +
          ((t₀ - 2 : ℕ) : ℝ) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ ((Nat.sqrt (n / 6) : ℝ) + 1) * ((t₀ - 2 : ℕ) : ℝ) := by positivity
    linarith
  have h4' : (((Nat.sqrt (n / 6) + 1 + (t₀ - 2) : ℕ) : ℝ) ^ 2) ≤ (t ^ 2 : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : Nat.sqrt (n / 6) + 1 + (t₀ - 2) ≤ t) 2
  linarith

theorem th1_step_time_le {α : ℝ} {C_A e_A r_A K_α K_step m L L' t_A : ℕ} {d_A ε_B : ℝ}
    {qs_A : List (List ℕ)}
    (hα : 1 < α)
    (hK_α_ge : (36 / Real.log α + 96 : ℝ) ≤ (K_α : ℝ))
    (hK_step : K_step = (7 + K_α) * (2 * C_A) + r_A + 60)
    (hε_le_d : ε_B ≤ d_A) (hL'_le : L' ≤ L)
    (ht_A : (t_A : ℝ) ≤ (C_A : ℝ) * ((L' + 1 : ℕ) : ℝ) ^ e_A * ((2 : ℝ) ^ m) ^ (1 - d_A) +
      (C_A : ℝ) * ((L' + 1 : ℕ) : ℝ) ^ e_A)
    (hsum_A : ((qs_A.map fun qi =>
        (α ^ ((querySize encEdgeColoring (·.graph.numVertices) qi) ^ 2)) ^ (1 - (1 / 2 : ℝ))).sum :
        ℝ) ≤
      (C_A : ℝ) * ((L' + 1 : ℕ) : ℝ) ^ e_A * ((2 : ℝ) ^ m) ^ (1 - d_A) +
        (C_A : ℝ) * ((L' + 1 : ℕ) : ℝ) ^ e_A)
    (hvalid : ∀ qi ∈ qs_A, qi ∈ Set.range encEdgeColoring) :
    7 * t_A + (qs_A.map fun qi => (18 * qi.length + 55) + 5).sum + r_A + 20 ≤
      K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ + K_step * (L + 1) ^ e_A := by
  have hpow_m_clamp : ((2 : ℝ) ^ m) ^ (1 - d_A) ≤ ((2 : ℝ) ^ m) ^ (1 - ε_B) + 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (show 1 - d_A ≤ 1 - ε_B by linarith)
    linarith
  have hL'r : ((L' + 1 : ℕ) : ℝ) ^ e_A ≤ ((L + 1 : ℕ) : ℝ) ^ e_A :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hL'_le 1) e_A
  set S_lin := (qs_A.map fun qi => (18 * qi.length + 55) + 5).sum
  have hsum_lin : (S_lin : ℝ) ≤
      (K_α : ℝ) * (2 * (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1)) := by
    have hlist : (S_lin : ℝ) ≤
        (K_α : ℝ) * (qs_A.map fun r =>
          (α ^ ((querySize encEdgeColoring (·.graph.numVertices) r) ^ 2)) ^
            (1 - (1 / 2 : ℝ))).sum := by
      have hgen : ∀ (qs : List (List ℕ)), (∀ qi ∈ qs, qi ∈ Set.range encEdgeColoring) →
          (((qs.map fun qi => (18 * qi.length + 55) + 5).sum : ℕ) : ℝ) ≤
            (K_α : ℝ) * (qs.map fun r =>
              (α ^ ((querySize encEdgeColoring (·.graph.numVertices) r) ^ 2)) ^
                (1 - (1 / 2 : ℝ))).sum := by
        intro qs
        induction qs with
        | nil => intro _; simp
        | cons qi tl ih =>
          intro hv
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
          obtain ⟨inst, rfl⟩ := hv qi List.mem_cons_self
          simp only [encEdgeColoring_length, querySize_enc]
          have hlin := th1_linear_sq_le_exp_half hα inst.graph.numVertices
          have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          have hnn : 0 ≤ (α ^ (inst.graph.numVertices ^ 2)) ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg (by positivity) _
          have hterm : ((18 * (inst.graph.numVertices.choose 2 + 2) + 55 + 5 : ℕ) : ℝ) ≤
              (K_α : ℝ) * (α ^ (inst.graph.numVertices ^ 2)) ^ (1 - (1 / 2 : ℝ)) := by
            rw [hsub]; push_cast at hlin ⊢
            nlinarith [mul_le_mul_of_nonneg_right hK_α_ge hnn]
          have htl := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
          push_cast at hterm htl ⊢; linarith
      exact hgen qs_A hvalid
    have hsum_A' : (qs_A.map fun r =>
        (α ^ ((querySize encEdgeColoring (·.graph.numVertices) r) ^ 2)) ^ (1 - (1 / 2 : ℝ))).sum ≤
        2 * (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) := by
      have hCA_L := mul_le_mul_of_nonneg_left hL'r (show 0 ≤ (C_A : ℝ) by positivity)
      have h2 : (C_A : ℝ) * ((L' + 1 : ℕ) : ℝ) ^ e_A * ((2 : ℝ) ^ m) ^ (1 - d_A) ≤
          (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) :=
        mul_le_mul hCA_L hpow_m_clamp (Real.rpow_nonneg (by positivity) _) (by positivity)
      have hrpow_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (1 - ε_B) := Real.rpow_nonneg (by positivity) _
      have h3 : (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A ≤
          (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    exact hlist.trans (mul_le_mul_of_nonneg_left hsum_A' (by positivity))
  have htime_r : ((7 * t_A + S_lin + r_A + 20 : ℕ) : ℝ) ≤
      ((K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ + K_step * (L + 1) ^ e_A : ℕ) :
        ℝ) := by
    have hceil_m := Nat.le_ceil (((2 : ℝ) ^ m) ^ (1 - ε_B))
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ e_A :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos L)
    have hK_eq : (K_step : ℝ) = (7 + (K_α : ℝ)) * (2 * (C_A : ℝ)) + (r_A : ℝ) + 60 := by
      rw [hK_step]; push_cast; ring
    have ht_A' : (t_A : ℝ) ≤
        2 * (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) := by
      have hCA_L := mul_le_mul_of_nonneg_left hL'r (show 0 ≤ (C_A : ℝ) by positivity)
      have h2 := mul_le_mul hCA_L hpow_m_clamp (Real.rpow_nonneg (by positivity) _) (by positivity)
      have hrpow_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (1 - ε_B) := Real.rpow_nonneg (by positivity) _
      have h3 : (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A ≤
          (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have hnn_ceil : (0 : ℝ) ≤ (⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) := by positivity
    have hprod_le : (7 + (K_α : ℝ)) * (2 * (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A *
        (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1)) ≤
        (7 + (K_α : ℝ)) * (2 * (C_A : ℝ)) * ((L + 1 : ℕ) : ℝ) ^ e_A *
          ((⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left (show (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) ≤
        (⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + 1 by linarith)
        (show 0 ≤ (7 + (K_α : ℝ)) * (2 * (C_A : ℝ)) * ((L + 1 : ℕ) : ℝ) ^ e_A by positivity)
      linarith
    have hrA_le : (r_A : ℝ) + 20 ≤
        ((r_A : ℝ) + 60) * ((L + 1 : ℕ) : ℝ) ^ e_A *
          ((⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ e_A * ((⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + 1) := by
        nlinarith
      nlinarith
    have hrhs : (K_step : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) +
        (K_step : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A =
        (7 + (K_α : ℝ)) * (2 * (C_A : ℝ)) * ((L + 1 : ℕ) : ℝ) ^ e_A *
          ((⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + 1) +
        ((r_A : ℝ) + 60) * ((L + 1 : ℕ) : ℝ) ^ e_A *
          ((⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + 1) := by
      rw [hK_eq]; ring
    have hlhs : ((7 * t_A + S_lin + r_A + 20 : ℕ) : ℝ) =
        7 * (t_A : ℝ) + (S_lin : ℝ) + (r_A : ℝ) + 20 := by push_cast; ring
    have hrhs_c : ((K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
        K_step * (L + 1) ^ e_A : ℕ) : ℝ) =
        (K_step : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) +
        (K_step : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [hlhs, hrhs_c, hrhs]
    linarith [ht_A', hsum_lin, hprod_le, hrA_le]
  exact_mod_cast htime_r

theorem th1_branch_time_le {b e_A e_fin K_step n L : ℕ} {ε_B σ : ℝ}
    (hb_pos : 0 < b) (hε_nn : 0 ≤ ε_B) (hε_le_half : ε_B ≤ 1 / 2)
    (hσ_le : σ ≤ ε_B / (2 * (b : ℝ))) (he_fin : e_A + 1 ≤ e_fin) (hK_step : 2 ≤ K_step) :
    2 ^ (n - n / b) * (20 * L + 25 + (11 * L + K_step * (L + 1) ^ e_A *
        ⌈((2 : ℝ) ^ (n / b)) ^ (1 - ε_B)⌉₊ + K_step * (L + 1) ^ e_A + 3)) ≤
      40 * K_step * 2 ^ b * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ := by
  set m := n / b
  have hdiv_ge : (n : ℝ) / (b : ℝ) - 1 ≤ (m : ℝ) := by
    have hlt := Nat.lt_div_mul_add hb_pos (a := n)
    have hr : (n : ℝ) < (m : ℝ) * (b : ℝ) + (b : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))).mpr (by linarith :
      (n : ℝ) < ((m : ℝ) + 1) * (b : ℝ))
    linarith
  have hexp1 : ((2 : ℝ) ^ (n - m)) * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) ≤
      2 * (2 : ℝ) ^ b * (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) := by
    have hA' : ((2 : ℝ) ^ (n - m)) * ((2 : ℝ) ^ m) ^ (1 - ε_B) ≤
        (2 : ℝ) ^ b * (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast 2 (n - m), ← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast 2 b, ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [show (n - m : ℕ) = n - n / b from rfl, Nat.cast_sub (Nat.div_le_self n b),
        show ((n / b : ℕ) : ℝ) = (m : ℝ) from rfl]
      have hmul := mul_le_mul_of_nonneg_left hσ_le (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have h1 : (n : ℝ) * (ε_B / (2 * (b : ℝ))) = ε_B * ((n : ℝ) / (b : ℝ)) / 2 := by ring
      have h2 : ε_B ≤ 1 := hε_le_half.trans (by norm_num)
      have h3 : (b : ℝ) ≥ 1 := by exact_mod_cast hb_pos
      have h4 : ε_B * ((n : ℝ) / (b : ℝ) - 1) ≤ ε_B * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv_ge hε_nn
      have h5 : (0 : ℝ) ≤ ε_B * ((n : ℝ) / (b : ℝ)) := by positivity
      linarith
    have hB' : ((2 : ℝ) ^ (n - m)) ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (1 - ε_B) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (n - m) := by positivity
      nlinarith
    linarith
  have hreal : ((2 ^ (n - m) * (20 * L + 25 + (11 * L + K_step * (L + 1) ^ e_A *
      ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ + K_step * (L + 1) ^ e_A + 3)) : ℕ) : ℝ) ≤
      ((40 * K_step * 2 ^ b * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ : ℕ) : ℝ) := by
    have hceil_m := le_of_lt (Nat.ceil_lt_add_one
      (Real.rpow_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity) (1 - ε_B)))
    have hceil_fin := Nat.le_ceil ((2 : ℝ) ^ ((1 - σ) * (n : ℝ)))
    have hLe : ((L : ℝ) + 1) ^ e_A * ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ e_fin := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) he_fin
    have hL1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ e_A :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hL1' : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hK2 : (2 : ℝ) ≤ (K_step : ℝ) := by exact_mod_cast hK_step
    have h2b1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    push_cast
    have hstep_le : (20 * (L : ℝ) + 25 + (11 * (L : ℝ) + (K_step : ℝ) * ((L : ℝ) + 1) ^ e_A *
        (⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) + (K_step : ℝ) * ((L : ℝ) + 1) ^ e_A + 3)) ≤
        20 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) := by
      have hLA : ((L : ℝ) + 1) ^ e_A ≤ ((L : ℝ) + 1) ^ e_fin := by nlinarith
      have h1 : (K_step : ℝ) * ((L : ℝ) + 1) ^ e_A * (⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ : ℝ) ≤
          (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLA (by positivity))
          hceil_m (by positivity) (by positivity)
      have h2 : 31 * ((L : ℝ) + 1) ≤ 18 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin := by
        have : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ e_fin := by nlinarith
        nlinarith
      have h3 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (1 - ε_B) + 1 := by
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity) (1 - ε_B); linarith
      have h4 : 19 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin ≤
          19 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1) :=
        le_mul_of_one_le_right (by positivity) h3
      have h5 : (K_step : ℝ) * ((L : ℝ) + 1) ^ e_A ≤ (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin :=
        mul_le_mul_of_nonneg_left hLA (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep_le (show (0 : ℝ) ≤ (2 : ℝ) ^ (n - m) by positivity)
    have hmul2 : (2 : ℝ) ^ (n - m) * (20 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin *
        (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1)) =
        20 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin *
          ((2 : ℝ) ^ (n - m) * (((2 : ℝ) ^ m) ^ (1 - ε_B) + 1)) := by ring
    rw [hmul2] at hmul
    have hmul3 := mul_le_mul_of_nonneg_left hexp1
      (show (0 : ℝ) ≤ 20 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin by positivity)
    have hmul4 := mul_le_mul_of_nonneg_left hceil_fin
      (show (0 : ℝ) ≤ 40 * (K_step : ℝ) * (2 : ℝ) ^ b * ((L : ℝ) + 1) ^ e_fin by positivity)
    have hring : 20 * (K_step : ℝ) * ((L : ℝ) + 1) ^ e_fin *
        (2 * (2 : ℝ) ^ b * (2 : ℝ) ^ ((1 - σ) * (n : ℝ))) =
        40 * (K_step : ℝ) * (2 : ℝ) ^ b * ((L : ℝ) + 1) ^ e_fin *
          (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) := by ring
    linarith
  exact_mod_cast hreal

theorem th1_tab_fin_le {e_fin n L : ℕ} {σ : ℝ}
    (hσ_le : σ ≤ 1 / 4) (hL_pos : 1 ≤ L) (he_fin : 2 ≤ e_fin) :
    (n + 1) * 2 ^ (n / 2) ≤ (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ := by
  have hnat : (n + 1) * 2 ^ (n / 2) ≤ 4 * 2 ^ (n / 4 + n / 2) := by
    have hn4 : n + 1 ≤ 4 * (n / 4 + 1) := by omega
    have hpow : n / 4 + 1 ≤ 2 ^ (n / 4) := Nat.lt_two_pow_self
    calc (n + 1) * 2 ^ (n / 2) ≤ 4 * (n / 4 + 1) * 2 ^ (n / 2) :=
          Nat.mul_le_mul_right _ hn4
      _ ≤ 4 * 2 ^ (n / 4) * 2 ^ (n / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpow)
      _ = 4 * 2 ^ (n / 4 + n / 2) := by rw [pow_add, mul_assoc]
  have hreal : (2 : ℝ) ^ (n / 4 + n / 2) ≤ (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hd4 : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := Nat.cast_div_le
    have hd2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    push_cast; nlinarith
  have hceil_r := Nat.le_ceil ((2 : ℝ) ^ ((1 - σ) * (n : ℝ)))
  have hpow_le : 2 ^ (n / 4 + n / 2) ≤ ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ := by
    have hr : ((2 ^ (n / 4 + n / 2) : ℕ) : ℝ) ≤ (⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  have h4_le : (n + 1) * 2 ^ (n / 2) ≤ 4 * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ :=
    hnat.trans (Nat.mul_le_mul_left 4 hpow_le)
  have hL4 : 4 ≤ (L + 1) ^ e_fin := by
    have h2 : 2 ≤ L + 1 := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e_fin := Nat.pow_le_pow_right Nat.two_pos he_fin
      _ ≤ (L + 1) ^ e_fin := Nat.pow_le_pow_left h2 e_fin
  exact h4_le.trans (Nat.mul_le_mul_right _ hL4)

theorem th1_width_bounds {C_fin e_fin kw_fin n L W : ℕ} {σ : ℝ}
    (hC_pos : 0 < C_fin) (hL_pos : 1 ≤ L) (hσ_le : σ ≤ 1 / 4) (hkw : 20 ≤ kw_fin)
    (hW_ge : kw_fin * (Nat.log 2 ((C_fin * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ +
      C_fin) + L) + 1) ≤ W) :
    let T_fin := C_fin * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ + C_fin
    let w_log := W - 3
    let H := 2 ^ w_log
    1 ≤ ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ ∧
    T_fin + L < H ∧
    6 * H < 2 ^ W ∧
    2 ^ n ≤ (T_fin + L) ^ 2 ∧
    Nat.log 2 (⌈(2 : ℝ) ^ n⌉₊ + L) + 1 ≤ 2 * (Nat.log 2 (T_fin + L) + 1) ∧
    n ≤ 2 * (Nat.log 2 (T_fin + L) + 1) ∧
    n + 10 ≤ w_log ∧
    W < H := by
  intro T_fin w_log H
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have hceil_pos : 1 ≤ ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; have := Nat.ceil_eq_zero.mp h; linarith)
  have hW_ge_kw : kw_fin ≤ W := (Nat.le_mul_of_pos_right kw_fin (Nat.succ_pos _)).trans hW_ge
  have hH_gt : T_fin + L < H := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (T_fin + L)
    have hle : Nat.log 2 (T_fin + L) + 1 ≤ w_log := by
      have : 4 * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
        (Nat.mul_le_mul_right _ (by omega : 4 ≤ kw_fin)).trans hW_ge
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right Nat.two_pos hle)
  have h6H : 6 * H < 2 ^ W := by
    have h8 : 2 ^ W = 8 * H := by rw [show W = w_log + 3 by omega, pow_add]; simp [H]; ring
    have : 1 ≤ H := Nat.one_le_two_pow; omega
  have h2pow_n : 2 ^ n ≤ (T_fin + L) ^ 2 := by
    have h1 : (2 : ℝ) ^ (n : ℝ) ≤ ((2 : ℝ) ^ ((1 - σ) * (n : ℝ))) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : (2 : ℝ) ^ ((1 - σ) * (n : ℝ)) ≤ (T_fin : ℝ) := by
      have hc := Nat.le_ceil ((2 : ℝ) ^ ((1 - σ) * (n : ℝ)))
      have hC1 : (1 : ℝ) ≤ (C_fin * (L + 1) ^ e_fin : ℕ) := by
        have : 1 ≤ C_fin * (L + 1) ^ e_fin := Nat.mul_pos hC_pos (Nat.pow_pos (Nat.succ_pos L))
        exact_mod_cast this
      have hT : (T_fin : ℝ) = ((C_fin * (L + 1) ^ e_fin : ℕ) : ℝ) *
          (⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ : ℝ) + (C_fin : ℝ) := by
        push_cast [T_fin]; ring
      nlinarith
    have hr : ((2 ^ n : ℕ) : ℝ) ≤ ((T_fin + L : ℕ) : ℝ) ^ 2 := by
      push_cast; rw [← Real.rpow_natCast 2 n]
      have hTle : (T_fin : ℝ) ≤ (T_fin : ℝ) + (L : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg L)
      nlinarith
    exact_mod_cast hr
  have hlog_2n : Nat.log 2 (⌈(2 : ℝ) ^ n⌉₊ + L) + 1 ≤ 2 * (Nat.log 2 (T_fin + L) + 1) := by
    have hceil_2n : ⌈(2 : ℝ) ^ n⌉₊ = 2 ^ n := by exact_mod_cast Nat.ceil_natCast (2 ^ n)
    rw [hceil_2n]
    have hlt : T_fin + L + 1 ≤ 2 ^ (Nat.log 2 (T_fin + L) + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two (T_fin + L)
    have hsum : 2 ^ n + L < 2 ^ (2 * (Nat.log 2 (T_fin + L) + 1)) := by
      have : (T_fin + L) ^ 2 + (T_fin + L) < (2 ^ (Nat.log 2 (T_fin + L) + 1)) ^ 2 := by
        nlinarith [hlt]
      rw [← pow_mul, mul_comm] at this; omega
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hsum)
  have hlog_ge_n : n ≤ 2 * (Nat.log 2 (T_fin + L) + 1) := by
    have h1 : n ≤ Nat.log 2 (⌈(2 : ℝ) ^ n⌉₊ + L) := by
      have hc : 2 ^ n ≤ ⌈(2 : ℝ) ^ n⌉₊ + L := by
        have : ⌈(2 : ℝ) ^ n⌉₊ = 2 ^ n := by exact_mod_cast Nat.ceil_natCast (2 ^ n)
        omega
      exact Nat.le_log_of_pow_le Nat.one_lt_two hc
    omega
  have hw_ge_n : n + 10 ≤ w_log := by
    have : 20 * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
      (Nat.mul_le_mul_right _ (by omega : 20 ≤ kw_fin)).trans hW_ge
    omega
  have hW_lt_H : W < H := by have := th1_add_three_lt_two_pow (by omega : 4 ≤ w_log); omega
  exact ⟨hceil_pos, hH_gt, h6H, h2pow_n, hlog_2n, hlog_ge_n, hw_ge_n, hW_lt_H⟩

theorem th1_bf_total_le {B_L e_fin C_bf C_fin n L ceil_pow : ℕ}
    (hL_pos : 1 ≤ L) (he_fin : B_L + 2 ≤ e_fin) (hceil_pos : 1 ≤ ceil_pow)
    (hC_bf : C_bf = 30 * 2 ^ B_L + 40) (hC_bf_le : C_bf + 200 ≤ C_fin)
    (hn_le_log : n ≤ B_L * Nat.log 2 (L + 1)) :
    9 + (1 + (4 * Nat.log 2 (L + 1) + 6) + 2) + 2 + ((2 ^ n * (14 * L + 16) + 15) + 1) ≤
      C_fin * (L + 1) ^ e_fin * ceil_pow + C_fin := by
  have h2n_le_L : 2 ^ n ≤ 2 ^ B_L * (L + 1) ^ B_L := by
    have h1 : 2 ^ n ≤ (2 ^ (Nat.log 2 (L + 1) + 1)) ^ B_L := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right Nat.two_pos (by
        calc n ≤ B_L * Nat.log 2 (L + 1) := hn_le_log
          _ = Nat.log 2 (L + 1) * B_L := Nat.mul_comm _ _
          _ ≤ (Nat.log 2 (L + 1) + 1) * B_L := Nat.mul_le_mul_right _ (Nat.le_succ _))
    have h2 : 2 ^ (Nat.log 2 (L + 1) + 1) ≤ 2 * (L + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero L))
    calc 2 ^ n ≤ (2 ^ (Nat.log 2 (L + 1) + 1)) ^ B_L := h1
      _ ≤ (2 * (L + 1)) ^ B_L := Nat.pow_le_pow_left h2 B_L
      _ = 2 ^ B_L * (L + 1) ^ B_L := by rw [mul_pow]
  have hlogL_le : Nat.log 2 (L + 1) ≤ L + 1 := Nat.log_le_self 2 _
  have h2 : (L + 1) ^ B_L * (L + 1) ≤ (L + 1) ^ e_fin := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by omega) (by omega)
  have h3 : L + 1 ≤ (L + 1) ^ e_fin := le_self_pow₀ (by omega) (by omega)
  have h1 : 2 ^ n * (14 * L + 16) ≤ 16 * 2 ^ B_L * (L + 1) ^ e_fin := by
    calc 2 ^ n * (14 * L + 16) ≤ (2 ^ B_L * (L + 1) ^ B_L) * (16 * (L + 1)) :=
          Nat.mul_le_mul h2n_le_L (by omega)
      _ = 16 * 2 ^ B_L * ((L + 1) ^ B_L * (L + 1)) := by ring
      _ ≤ 16 * 2 ^ B_L * (L + 1) ^ e_fin := Nat.mul_le_mul_left _ h2
  have h4 : 4 * Nat.log 2 (L + 1) ≤ 4 * (L + 1) ^ e_fin :=
    Nat.mul_le_mul_left 4 (hlogL_le.trans h3)
  have h5 : (16 * 2 ^ B_L + 4) * (L + 1) ^ e_fin ≤ C_bf * (L + 1) ^ e_fin :=
    Nat.mul_le_mul_right _ (by omega)
  have h6 : C_bf * (L + 1) ^ e_fin ≤ C_fin * (L + 1) ^ e_fin * ceil_pow := by
    calc C_bf * (L + 1) ^ e_fin ≤ C_fin * (L + 1) ^ e_fin :=
          Nat.mul_le_mul_right _ (by omega)
      _ = C_fin * (L + 1) ^ e_fin * 1 := (Nat.mul_one _).symm
      _ ≤ C_fin * (L + 1) ^ e_fin * ceil_pow := Nat.mul_le_mul_left _ hceil_pos
  have hsum : (16 * 2 ^ B_L + 4) * (L + 1) ^ e_fin =
      16 * 2 ^ B_L * (L + 1) ^ e_fin + 4 * (L + 1) ^ e_fin := by ring
  linarith only [h1, h4, h5, h6, hsum, hC_bf, hC_bf_le]

theorem th1_branchB_total_le {C_tab C_fin K_step b e_fin n L t_B qsum ceil_pow build_t : ℕ}
    (hL_pos : 1 ≤ L) (he_fin : 2 ≤ e_fin) (hceil_pos : 1 ≤ ceil_pow)
    (hC_fin : C_tab + 40 * K_step * 2 ^ b + 200 ≤ C_fin)
    (hbuild : build_t ≤ C_tab * (n + 1) * 2 ^ (n / 2))
    (htab : (n + 1) * 2 ^ (n / 2) ≤ (L + 1) ^ e_fin * ceil_pow)
    (hB_plus : t_B + qsum ≤ 40 * K_step * 2 ^ b * (L + 1) ^ e_fin * ceil_pow + 20) :
    9 + (1 + (4 * Nat.log 2 (L + 1) + 6) + 2) + 1 +
        (2 + 1 + (5 * (n / 6) + 12) + 2 + 4 + 3 + build_t + 3 + (t_B + qsum) + 1) ≤
      C_fin * (L + 1) ^ e_fin * ceil_pow + C_fin := by
  have hlogL_le : Nat.log 2 (L + 1) ≤ L + 1 := Nat.log_le_self 2 _
  have hL_le : L + 1 ≤ (L + 1) ^ e_fin := le_self_pow₀ (by omega) (by omega)
  have h1 : 1 ≤ (L + 1) ^ e_fin * ceil_pow := Nat.mul_pos (Nat.pow_pos (by omega)) hceil_pos
  have hlog4 : 4 * Nat.log 2 (L + 1) ≤ 4 * ((L + 1) ^ e_fin * ceil_pow) := by
    calc 4 * Nat.log 2 (L + 1) ≤ 4 * (L + 1) ^ e_fin := Nat.mul_le_mul_left 4 (hlogL_le.trans hL_le)
      _ = 4 * ((L + 1) ^ e_fin * 1) := by rw [Nat.mul_one]
      _ ≤ 4 * ((L + 1) ^ e_fin * ceil_pow) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hceil_pos)
  have hn_le : 5 * (n / 6) ≤ (L + 1) ^ e_fin * ceil_pow := by
    have h1' : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
    calc 5 * (n / 6) ≤ n + 1 := by omega
      _ = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * 2 ^ (n / 2) := Nat.mul_le_mul_left _ h1'
      _ ≤ (L + 1) ^ e_fin * ceil_pow := htab
  have hbuild' : build_t ≤ C_tab * ((L + 1) ^ e_fin * ceil_pow) := by
    calc build_t ≤ C_tab * (n + 1) * 2 ^ (n / 2) := hbuild
      _ = C_tab * ((n + 1) * 2 ^ (n / 2)) := Nat.mul_assoc _ _ _
      _ ≤ C_tab * ((L + 1) ^ e_fin * ceil_pow) := Nat.mul_le_mul_left _ htab
  have hsum_le : (C_tab + 40 * K_step * 2 ^ b + 5) * ((L + 1) ^ e_fin * ceil_pow) ≤
      C_fin * ((L + 1) ^ e_fin * ceil_pow) := Nat.mul_le_mul_right _ (by omega)
  have h70 : 70 ≤ C_fin := by omega
  have hdist : (C_tab + 40 * K_step * 2 ^ b + 5) * ((L + 1) ^ e_fin * ceil_pow) =
      C_tab * ((L + 1) ^ e_fin * ceil_pow) +
      40 * K_step * 2 ^ b * (L + 1) ^ e_fin * ceil_pow +
      5 * ((L + 1) ^ e_fin * ceil_pow) := by ring
  have hdist2 : C_fin * ((L + 1) ^ e_fin * ceil_pow) =
      C_fin * (L + 1) ^ e_fin * ceil_pow := (Nat.mul_assoc _ _ _).symm
  linarith only [hlog4, hn_le, hbuild', hB_plus, hsum_le, h70, hdist, hdist2]

end Papers.arxiv_2607_21276
