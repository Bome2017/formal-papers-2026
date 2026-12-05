module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.CarryFreeLift
public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense FFT Cyclic Convolution, Additive Linear Hashing, and Singleton Test

First half of Section 4 (`sec:isolated_terms`) of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `finToZMod`, `zmodToFin`: index bridges between `Fin p` and `ZMod p`.
- `denseCyclicConvM`: `TimeM ℕ`-tracked dense cyclic convolution of length `p` via
  `Cslib.Query.fftMul`.
- `linearHash`: additive linear hash
  $h(\mathbf{u}) = \langle \boldsymbol{\alpha}, \mathbf{u} \rangle \bmod p$ on $\mathbb{F}_p^d$.
- `sqNorm`, `bucketX`, `bucketY`, `bucketZ`: bucket moment statistics.

## Main results

- `denseCyclicConvM_ret`, `denseCyclicConvM_time_le`: exact cyclic convolution in
  $\le 94 p \lfloor \log_2(p + 2) \rfloor$ operations via `Cslib.Query.fftMul`.
- `linearHash_collision_prob`: exact pairwise collision probability $1/p$ for distinct
  lifted indices when $p > 2\beta$ is prime.
- `singleton_test` (`lem:singleton_test`) and `singleton_test_scalar`: variance-based
  singleton characterization and exact coordinate recovery.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### `Fin p` / `ZMod p` index bridges -/

/-- Map `Fin p` into `ZMod p` via natural-number cast. -/
def finToZMod {p : ℕ} (r : Fin p) : ZMod p :=
  (r.val : ZMod p)

/-- Map `ZMod p` into `Fin p` using `ZMod.val`. -/
def zmodToFin {p : ℕ} [NeZero p] (z : ZMod p) : Fin p :=
  ⟨z.val, ZMod.val_lt z⟩

/-- `finToZMod` is left-inverse to `zmodToFin`. -/
@[simp]
theorem finToZMod_zmodToFin {p : ℕ} [NeZero p] (z : ZMod p) :
    finToZMod (zmodToFin z) = z := by
  simp [finToZMod, zmodToFin]

/-- `zmodToFin` is left-inverse to `finToZMod`. -/
@[simp]
theorem zmodToFin_finToZMod {p : ℕ} [NeZero p] (r : Fin p) :
    zmodToFin (finToZMod r) = r := by
  apply Fin.ext
  simp [finToZMod, zmodToFin, ZMod.val_natCast_of_lt r.isLt]

/-- `finToZMod` preserves addition. -/
theorem finToZMod_add {p : ℕ} (r₁ r₂ : Fin p) :
    finToZMod (r₁ + r₂) = finToZMod r₁ + finToZMod r₂ := by
  unfold finToZMod
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

/-- `zmodToFin` preserves addition. -/
theorem zmodToFin_add {p : ℕ} [NeZero p] (z₁ z₂ : ZMod p) :
    zmodToFin (z₁ + z₂) = zmodToFin z₁ + zmodToFin z₂ := by
  apply Fin.ext
  simp [zmodToFin, ZMod.val_add, Fin.val_add]

/-- `finToZMod` is injective. -/
theorem finToZMod_injective {p : ℕ} [NeZero p] : Function.Injective (@finToZMod p) :=
  Function.LeftInverse.injective zmodToFin_finToZMod

/-! ### Dense FFT cyclic convolution via `Cslib.Query.fftMul` -/

/-- Zero-pad a length-`p` nonnegative vector to length `2 ^ (k + 1)` over `ℂ`. -/
private def padToPow2 (p k : ℕ) (a : Fin p → ℕ) (i : Fin (2 ^ (k + 1))) : ℂ :=
  if h : i.val < p then (a ⟨i.val, h⟩ : ℂ) else 0

private theorem two_mul_le_pow_clog_succ {p : ℕ} : 2 * p ≤ 2 ^ (Nat.clog 2 p + 1) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) p
  rw [pow_succ']
  omega

private theorem pow_clog_succ_le_four_mul {p : ℕ} (hp : 0 < p) :
    2 ^ (Nat.clog 2 p + 1) ≤ 4 * p := by
  by_cases hp1 : p = 1
  · subst hp1; norm_num
  · have hpos : 1 ≤ Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 p - 1) < p :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hpow : 2 ^ (Nat.clog 2 p + 1) = 4 * 2 ^ (Nat.clog 2 p - 1) := by
      have hidx : Nat.clog 2 p + 1 = (Nat.clog 2 p - 1) + 2 := by omega
      rw [hidx, pow_add]; ring
    omega

/-- `TimeM ℕ`-tracked dense cyclic convolution of length `p > 0`, computed by zero-padding to
`2 ^ (⌈log₂ p⌉ + 1)`, invoking `Cslib.Query.fftMul` over `ℂ`, and folding indices modulo `p`. -/
noncomputable def denseCyclicConvM (p : ℕ) (hp : 0 < p) (a b : Fin p → ℕ) :
    TimeM ℕ (Fin p → ℕ) :=
  let k := Nat.clog 2 p
  let ω : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / ((2 ^ k : ℕ) : ℂ))
  let nInv : ℂ := ((2 ^ (k + 1) : ℕ) : ℂ)⁻¹
  let prog := Cslib.Query.fftMul k ω nInv (padToPow2 p k a) (padToPow2 p k b)
  let res := prog.eval Cslib.Query.ArithQuery.honest
  have hp2 : 2 * p ≤ 2 ^ (k + 1) := two_mul_le_pow_clog_succ
  { ret := fun r : Fin p ↦
      Nat.floor ((res ⟨r.val, by omega⟩ + res ⟨r.val + p, by omega⟩).re)
    time := 2 * 2 ^ (k + 1) + prog.countQueries Cslib.Query.ArithQuery.honest + 2 * p }

/-- `denseCyclicConvM` computes the exact cyclic convolution `cyclicConvNat a b`. -/
theorem denseCyclicConvM_ret {p : ℕ} (hp : 0 < p) (a b : Fin p → ℕ) :
    (denseCyclicConvM p hp a b).ret = cyclicConvNat a b := by
  unfold denseCyclicConvM
  dsimp only
  set k := Nat.clog 2 p
  set N := 2 ^ (k + 1)
  have hp2 : 2 * p ≤ N := two_mul_le_pow_clog_succ
  let ω : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / ((2 ^ k : ℕ) : ℂ))
  let nInv : ℂ := ((2 ^ (k + 1) : ℕ) : ℂ)⁻¹
  have hω : ω ^ (2 ^ k) = -1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have h2k : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    rw [mul_div_cancel₀ _ h2k, Complex.exp_pi_mul_I]
  have hnInv : nInv * (2 ^ (k + 1) : ℂ) = 1 := by
    dsimp [nInv]
    have hpos : ((2 ^ (k + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    have hcast : ((2 ^ (k + 1) : ℕ) : ℂ) = (2 ^ (k + 1) : ℂ) := by push_cast; rfl
    rw [← hcast, inv_mul_cancel₀ hpos]
  have heval : (Cslib.Query.fftMul k ω nInv (padToPow2 p k a) (padToPow2 p k b)).eval
      Cslib.Query.ArithQuery.honest =
      Cslib.cyclicConv (padToPow2 p k a) (padToPow2 p k b) :=
    Cslib.Query.eval_fftMul hω hnInv (padToPow2 p k a) (padToPow2 p k b)
  ext r
  rw [heval]
  have hsum : Cslib.cyclicConv (padToPow2 p k a) (padToPow2 p k b) ⟨r.val, by omega⟩ +
      Cslib.cyclicConv (padToPow2 p k a) (padToPow2 p k b) ⟨r.val + p, by omega⟩ =
      ((cyclicConvNat a b r : ℕ) : ℂ) := by
    unfold Cslib.cyclicConv
    rw [← Finset.sum_add_distrib]
    have hsplit : (∑ x : Fin N,
        (padToPow2 p k a x * padToPow2 p k b (⟨r.val, by omega⟩ - x) +
         padToPow2 p k a x * padToPow2 p k b (⟨r.val + p, by omega⟩ - x))) =
        ∑ i : Fin p,
          ((a i : ℂ) * padToPow2 p k b (⟨r.val, by omega⟩ - ⟨i.val, by omega⟩) +
           (a i : ℂ) * padToPow2 p k b (⟨r.val + p, by omega⟩ - ⟨i.val, by omega⟩)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N ↦ x.val < p)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬x.val < p),
          (padToPow2 p k a x * padToPow2 p k b (⟨r.val, by omega⟩ - x) +
           padToPow2 p k a x * padToPow2 p k b (⟨r.val + p, by omega⟩ - x)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hge : ¬x.val < p := (Finset.mem_filter.mp hx).2
        simp [padToPow2, hge]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ _ x₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        fun x hx ↦ ?_
      have hxp : x.val < p := (Finset.mem_filter.mp hx).2
      simp [padToPow2, hxp]
    rw [hsplit]
    rw [natCast_cyclicConvNat (R := ℂ)]
    unfold Cslib.cyclicConv
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add]
    congr 1
    by_cases hir : i.val ≤ r.val
    · have hd1_val : ((⟨r.val, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) = r.val - i.val := by
        rw [Fin.sub_def]
        dsimp only
        have h1 : N - i.val + r.val = N + (r.val - i.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hd2_val : ((⟨r.val + p, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) =
          r.val + p - i.val := by
        rw [Fin.sub_def]
        dsimp only
        have h1 : N - i.val + (r.val + p) = N + (r.val + p - i.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hri_val : ((r - i : Fin p) : ℕ) = r.val - i.val := by
        rw [Fin.sub_def]
        dsimp only
        have h1 : p - i.val + r.val = p + (r.val - i.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hlt1 : ((⟨r.val, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) < p := by omega
      have hge2 : ¬((⟨r.val + p, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) < p := by omega
      simp only [padToPow2, hlt1, ↓reduceDIte, hge2, add_zero]
      congr 2
      exact Fin.ext (by rw [hd1_val, hri_val])
    · push Not at hir
      have hd1_val : ((⟨r.val, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) =
          N - i.val + r.val := by
        rw [Fin.sub_def]
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
      have hd2_val : ((⟨r.val + p, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) =
          r.val + p - i.val := by
        rw [Fin.sub_def]
        dsimp only
        have h1 : N - i.val + (r.val + p) = N + (r.val + p - i.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hri_val : ((r - i : Fin p) : ℕ) = r.val + p - i.val := by
        rw [Fin.sub_def]
        dsimp only
        have h1 : p - i.val + r.val = r.val + p - i.val := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hge1 : ¬((⟨r.val, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) < p := by omega
      have hlt2 : ((⟨r.val + p, by omega⟩ - ⟨i.val, by omega⟩ : Fin N) : ℕ) < p := by omega
      simp only [padToPow2, hge1, ↓reduceDIte, hlt2, zero_add]
      congr 2
      exact Fin.ext (by rw [hd2_val, hri_val])
  rw [hsum]
  simp

/-- Operation count of `denseCyclicConvM`: at most `94 * p * Nat.log 2 (p + 2)`. -/
theorem denseCyclicConvM_time_le {p : ℕ} (hp : 0 < p) (a b : Fin p → ℕ) :
    (denseCyclicConvM p hp a b).time ≤ 94 * p * Nat.log 2 (p + 2) := by
  unfold denseCyclicConvM
  dsimp only
  set k := Nat.clog 2 p
  have hN : 2 ^ (k + 1) ≤ 4 * p := pow_clog_succ_le_four_mul hp
  have hq := Cslib.Query.countQueries_fftMul_le (oracle := Cslib.Query.ArithQuery.honest)
    k (Complex.exp ((Real.pi : ℂ) * Complex.I / ((2 ^ k : ℕ) : ℂ)))
    (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹) (padToPow2 p k a) (padToPow2 p k b)
  rw [Nat.log_pow (by norm_num : 1 < 2)] at hq
  have hk_le : k + 1 ≤ Nat.log 2 (p + 2) + 2 := by
    by_cases hp1 : p = 1
    · subst hp1
      have : Nat.log 2 3 = 1 := by decide
      simp [k, this]
    · have hpos : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (k - 1) < p :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
      have hle : k - 1 ≤ Nat.log 2 (p + 2) :=
        Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
      omega
  have hlog_pos : 1 ≤ Nat.log 2 (p + 2) :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have hmul : 2 ^ (k + 1) * (k + 1) ≤ (4 * p) * (Nat.log 2 (p + 2) + 2) :=
    Nat.mul_le_mul hN hk_le
  nlinarith

/-! ### Additive linear hash and pairwise collision probability `1 / p` -/

/-- Additive linear hash $h_{\boldsymbol{\alpha}}(\mathbf{u}) = \sum_{j=0}^{d-1} \alpha_j u_j
\in \mathbb{F}_p$. -/
def linearHash {d p : ℕ} (α : Fin d → ZMod p) (u : Fin d → ℕ) : ZMod p :=
  ∑ j : Fin d, α j * (u j : ZMod p)

/-- The linear hash is additive: `h(u + v) = h(u) + h(v)`. -/
theorem linearHash_add {d p : ℕ} (α : Fin d → ZMod p) (u v : Fin d → ℕ) :
    linearHash α (fun j ↦ u j + v j) = linearHash α u + linearHash α v := by
  simp [linearHash, mul_add, Finset.sum_add_distrib]

/-- Pairwise collision probability (`main.tex:288-299`): for prime `p > 2 * β` and distinct
lifted indices `u, v : LiftedBox β d`, a uniformly random `α ∈ (Fin d → ZMod p)` causes
`h(u) = h(v)` with probability exactly `1 / p`. -/
theorem linearHash_collision_prob {β d p : ℕ} [Fact p.Prime] (hp : 2 * β < p)
    {u v : LiftedBox β d} (huv : u ≠ v) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)).toOuterMeasure
      {α | linearHash α (liftedBoxVal u) = linearHash α (liftedBoxVal v)} = (p : ℝ≥0∞)⁻¹ := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hne : ∃ j₀ : Fin d, u j₀ ≠ v j₀ := by
    by_contra hall
    push Not at hall
    exact huv (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne
  have hdiff_ne : ((u j₀).val : ZMod p) - ((v j₀).val : ZMod p) ≠ 0 := by
    intro h0
    have heq : ((u j₀).val : ZMod p) = ((v j₀).val : ZMod p) := sub_eq_zero.mp h0
    have hu_lt : (u j₀).val < p := by have := (u j₀).isLt; omega
    have hv_lt : (v j₀).val < p := by have := (v j₀).isLt; omega
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hv_lt] at hval
    exact hj₀ (Fin.ext hval)
  let c : ZMod p := ((u j₀).val : ZMod p) - ((v j₀).val : ZMod p)
  let S := Finset.univ.filter fun α : Fin d → ZMod p ↦
    linearHash α (liftedBoxVal u) = linearHash α (liftedBoxVal v)
  let restEquiv : {α : Fin d → ZMod p // α ∈ S} ≃ ({j : Fin d // j ≠ j₀} → ZMod p) :=
    { toFun := fun α j ↦ α.1 j.1
      invFun := fun β ↦
        ⟨fun j ↦ if h : j = j₀ then
            c⁻¹ * (- ∑ i ∈ Finset.univ.erase j₀,
              (if hi : i = j₀ then (0 : ZMod p) else β ⟨i, hi⟩) *
                (((u i).val : ZMod p) - ((v i).val : ZMod p)))
          else β ⟨j, h⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← sub_eq_zero]
          unfold linearHash
          simp_rw [liftedBoxVal_apply]
          rw [← Finset.sum_sub_distrib]
          simp_rw [← mul_sub]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [↓reduceDIte]
          have hsum_eq : ∑ i ∈ Finset.univ.erase j₀,
              (if h : i = j₀ then
                c⁻¹ * (-∑ i ∈ Finset.univ.erase j₀,
                  (if hi : i = j₀ then (0 : ZMod p) else β ⟨i, hi⟩) *
                    (((u i).val : ZMod p) - ((v i).val : ZMod p)))
              else β ⟨i, h⟩) * (((u i).val : ZMod p) - ((v i).val : ZMod p)) =
              ∑ i ∈ Finset.univ.erase j₀,
                (if hi : i = j₀ then (0 : ZMod p) else β ⟨i, hi⟩) *
                  (((u i).val : ZMod p) - ((v i).val : ZMod p)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hine : i ≠ j₀ := (Finset.mem_erase.mp hi).1
            simp [hine]
          rw [hsum_eq]
          change c⁻¹ * (-_) * c + _ = 0
          rw [mul_assoc, mul_comm (-_) c, ← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
          ring⟩
      left_inv := fun ⟨α, hα⟩ ↦ by
        apply Subtype.ext
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceDIte]
          have heq : linearHash α (liftedBoxVal u) = linearHash α (liftedBoxVal v) :=
            (Finset.mem_filter.mp hα).2
          have hsub : ∑ i : Fin d, α i * (((u i).val : ZMod p) - ((v i).val : ZMod p)) = 0 := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            unfold linearHash at heq
            simp_rw [liftedBoxVal_apply] at heq
            exact sub_eq_zero.mpr heq
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsub
          have hrest : ∑ i ∈ Finset.univ.erase j,
              (if hi : i = j then (0 : ZMod p) else α i) *
                (((u i).val : ZMod p) - ((v i).val : ZMod p)) =
              ∑ i ∈ Finset.univ.erase j,
                α i * (((u i).val : ZMod p) - ((v i).val : ZMod p)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hine : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [hine]
          rw [hrest]
          have hαj : α j * c = - ∑ i ∈ Finset.univ.erase j,
              α i * (((u i).val : ZMod p) - ((v i).val : ZMod p)) :=
            eq_neg_of_add_eq_zero_left hsub
          rw [← hαj, mul_comm (α j) c, ← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
        · simp [hj]
      right_inv := fun β ↦ by
        funext ⟨j, hj⟩
        simp [hj] }
  have hcardS : S.card = p ^ (d - 1) := by
    have h1 : S.card = Fintype.card {α : Fin d → ZMod p // α ∈ S} := (Fintype.card_coe S).symm
    rw [h1, Fintype.card_congr restEquiv, Fintype.card_fun, ZMod.card]
    have hsub_card : Fintype.card {j : Fin d // j ≠ j₀} = d - 1 := by
      have hcard_ne : Fintype.card {j : Fin d // j ≠ j₀} = (Finset.univ.erase j₀).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
          fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcard_ne, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    rw [hsub_card]
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ j₀).elim0
  have hcardU : Fintype.card (Fin d → ZMod p) = p ^ d := by simp [ZMod.card]
  have hp_pos : (0 : ℝ≥0∞) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hS_eq : Finset.univ.filter (· ∈ {α : Fin d → ZMod p |
      linearHash α (liftedBoxVal u) = linearHash α (liftedBoxVal v)}) = S := rfl
  rw [hS_eq, hcardS, hcardU]
  have hd_split : p ^ d = p * p ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rw [hd_split, Nat.cast_mul, ENNReal.mul_inv (Or.inl hp_pos.ne') (Or.inl hp_ne_top)]
  have hpow_ne0 : ((p ^ (d - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hpow_ne_top : ((p ^ (d - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm (p : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hpow_ne0 hpow_ne_top, one_mul]

/-! ### Variance-based singleton test (`lem:singleton_test` and scalar analog) -/

/-- Squared $\ell_2$-norm $\|\mathbf{u}\|_2^2 = \sum_{j=0}^{d-1} u_j^2$. -/
def sqNorm {d : ℕ} (u : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, (u j) ^ 2

/-- Sum characterization of `sqNorm`. -/
theorem sqNorm_eq_sum {d : ℕ} (u : Fin d → ℕ) : sqNorm u = ∑ j : Fin d, (u j) ^ 2 := by
  rfl

/-- Lagrange variance identity on any finite index set `ι`, coordinate map `f : ι → Fin d → ℕ`,
and weights `W : ι → ℕ`. -/
theorem variance_identity_general {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → Fin d → ℕ) (W : ι → ℕ) :
    2 * (((∑ i : ι, W i : ℕ) : ℤ) * ((∑ i : ι, sqNorm (f i) * W i : ℕ) : ℤ) -
      ∑ j : Fin d, (((∑ i : ι, f i j * W i : ℕ) : ℤ) ^ 2)) =
    ∑ i : ι, ∑ i' : ι, (W i : ℤ) * (W i' : ℤ) *
      ∑ j : Fin d, ((f i j : ℤ) - (f i' j : ℤ)) ^ 2 := by
  have hcoord : ∀ j : Fin d,
      2 * (((∑ i : ι, W i : ℕ) : ℤ) * ((∑ i : ι, (f i j) ^ 2 * W i : ℕ) : ℤ) -
        ((∑ i : ι, f i j * W i : ℕ) : ℤ) ^ 2) =
      ∑ i : ι, ∑ i' : ι, (W i : ℤ) * (W i' : ℤ) * ((f i j : ℤ) - (f i' j : ℤ)) ^ 2 := by
    intro j
    push_cast
    have hexp : ∀ i i' : ι,
        (W i : ℤ) * (W i' : ℤ) * ((f i j : ℤ) - (f i' j : ℤ)) ^ 2 =
        (W i : ℤ) * ((f i' j : ℤ) ^ 2 * (W i' : ℤ)) +
        ((f i j : ℤ) ^ 2 * (W i : ℤ)) * (W i' : ℤ) -
        2 * (((f i j : ℤ) * (W i : ℤ)) * ((f i' j : ℤ) * (W i' : ℤ))) := fun i i' ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hZ : ((∑ i : ι, sqNorm (f i) * W i : ℕ) : ℤ) =
      ∑ j : Fin d, ((∑ i : ι, (f i j) ^ 2 * W i : ℕ) : ℤ) := by
    unfold sqNorm
    push_cast
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hZ, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  trans ∑ j : Fin d, ∑ i : ι, ∑ i' : ι,
      (W i : ℤ) * (W i' : ℤ) * ((f i j : ℤ) - (f i' j : ℤ)) ^ 2
  · exact Finset.sum_congr rfl fun j _ ↦ hcoord j
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]

/-- General singleton test: for an injective coordinate map `f : ι → Fin d → ℕ` and nonnegative
weights `W : ι → ℕ`, the support `{i | W i ≠ 0}` has cardinality `1` iff `X ≠ 0` and
`X * Z = ∑ j, Y_j ^ 2`. -/
theorem singleton_test_general_iff {ι : Type*} [Fintype ι] {d : ℕ}
    {f : ι → Fin d → ℕ} (hf : Function.Injective f) (W : ι → ℕ) :
    (Finset.univ.filter fun i ↦ W i ≠ 0).card = 1 ↔
      (∑ i : ι, W i) ≠ 0 ∧
        (∑ i : ι, W i) * (∑ i : ι, sqNorm (f i) * W i) =
          ∑ j : Fin d, (∑ i : ι, f i j * W i) ^ 2 := by
  classical
  set S := Finset.univ.filter fun i ↦ W i ≠ 0
  set X := ∑ i : ι, W i
  set Y : Fin d → ℕ := fun j ↦ ∑ i : ι, f i j * W i
  set Z := ∑ i : ι, sqNorm (f i) * W i
  have hX_ne : X ≠ 0 ↔ S.Nonempty := by
    simp only [X, S, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
      Finset.nonempty_iff_ne_empty, Finset.filter_eq_empty_iff, not_forall, not_not]
  have hid := variance_identity_general f W
  have hEq_iff : X * Z = ∑ j : Fin d, (Y j) ^ 2 ↔
      ∀ i ∈ S, ∀ i' ∈ S, i = i' := by
    have hZ_eq : X * Z = ∑ j : Fin d, (Y j) ^ 2 ↔
        2 * ((X : ℤ) * (Z : ℤ) - ∑ j : Fin d, ((Y j : ℤ) ^ 2)) = 0 := by
      constructor
      · intro h
        have h' : (X : ℤ) * (Z : ℤ) = ∑ j : Fin d, ((Y j : ℤ) ^ 2) := by exact_mod_cast h
        omega
      · intro h
        have h' : (X : ℤ) * (Z : ℤ) = ∑ j : Fin d, ((Y j : ℤ) ^ 2) := by omega
        exact_mod_cast h'
    rw [hZ_eq, hid]
    have hnonneg : ∀ i : ι, 0 ≤ ∑ i' : ι, (W i : ℤ) * (W i' : ℤ) *
        ∑ j : Fin d, ((f i j : ℤ) - (f i' j : ℤ)) ^ 2 := fun i ↦
      Finset.sum_nonneg fun i' _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg i)]
    constructor
    · intro hall i hi i' hi'
      have h1 := hall i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))] at h1
      have h2 := h1 i' (Finset.mem_univ i')
      have hWi : (W i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Finset.mem_filter.mp hi).2
      have hWi' : (W i' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Finset.mem_filter.mp hi').2
      have hsq0 : ∑ j : Fin d, ((f i j : ℤ) - (f i' j : ℤ)) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with hprod | hsum
        · exfalso; exact mul_ne_zero hWi hWi' hprod
        · exact hsum
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsq0
      apply hf
      funext j
      have hj := hsq0 j (Finset.mem_univ j)
      have hsub0 : (f i j : ℤ) - (f i' j : ℤ) = 0 := sq_eq_zero_iff.mp hj
      exact Int.ofNat.inj (sub_eq_zero.mp hsub0)
    · intro huniq i _
      apply Finset.sum_eq_zero
      intro i' _
      by_cases hi : W i = 0
      · simp [hi]
      · by_cases hi' : W i' = 0
        · simp [hi']
        · have heq : i = i' := huniq i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
            i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
          subst heq
          simp
  rw [hX_ne, hEq_iff, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨a, by rw [ha]; simp⟩, fun i hi i' hi' ↦ ?_⟩
    rw [ha, Finset.mem_singleton] at hi hi'
    exact hi.trans hi'.symm
  · rintro ⟨⟨a, ha⟩, huniq⟩
    refine ⟨a, ?_⟩
    ext i
    simp only [Finset.mem_singleton]
    exact ⟨fun hi ↦ huniq i hi a ha, fun hi ↦ hi ▸ ha⟩

/-- Zeroth bucket moment $X_z = \sum_{h(\mathbf{u}) = z} R_{\mathbf{u}}$. -/
def bucketX {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p) (z : ZMod p) : ℕ :=
  ∑ u : LiftedBox β d, if h u = z then R u else 0

/-- Sum characterization of `bucketX`. -/
theorem bucketX_eq_sum {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p)
    (z : ZMod p) :
    bucketX R h z = ∑ u : LiftedBox β d, if h u = z then R u else 0 := by
  rfl

/-- First bucket moment $Y_{j,z} = \sum_{h(\mathbf{u}) = z} u_j R_{\mathbf{u}}$. -/
def bucketY {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p)
    (j : Fin d) (z : ZMod p) : ℕ :=
  ∑ u : LiftedBox β d, if h u = z then (u j).val * R u else 0

/-- Sum characterization of `bucketY`. -/
theorem bucketY_eq_sum {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p)
    (j : Fin d) (z : ZMod p) :
    bucketY R h j z = ∑ u : LiftedBox β d, if h u = z then (u j).val * R u else 0 := by
  rfl

/-- Second ($\ell_2^2$) bucket moment
$Z_z = \sum_{h(\mathbf{u}) = z} \|\mathbf{u}\|_2^2 R_{\mathbf{u}}$. -/
def bucketZ {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p) (z : ZMod p) : ℕ :=
  ∑ u : LiftedBox β d, if h u = z then sqNorm (liftedBoxVal u) * R u else 0

/-- Sum characterization of `bucketZ`. -/
theorem bucketZ_eq_sum {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p)
    (z : ZMod p) :
    bucketZ R h z = ∑ u : LiftedBox β d, if h u = z then sqNorm (liftedBoxVal u) * R u else 0 := by
  rfl

/-- **Lemma `lem:singleton_test` (Singleton test, Vaughn `main.tex:311-320`)**:
A bucket at `z` contains exactly one point of `supp(R)` iff `X_z ≠ 0` and
`X_z * Z_z = ∑ j, Y_{j,z}^2`. In that case, its unique point `u` satisfies
`R u = X_z` and `u_j = Y_{j,z} / X_z` (with exact division) for every `j`. -/
theorem singleton_test {β d p : ℕ} (R : LiftedBox β d → ℕ) (h : LiftedBox β d → ZMod p)
    (z : ZMod p) :
    ((liftedSupp R).filter fun u ↦ h u = z).card = 1 ↔
      bucketX R h z ≠ 0 ∧
        bucketX R h z * bucketZ R h z = ∑ j : Fin d, (bucketY R h j z) ^ 2 := by
  let W : LiftedBox β d → ℕ := fun u ↦ if h u = z then R u else 0
  have hinj : Function.Injective (liftedBoxVal (β := β) (d := d)) := by
    intro u v heq
    funext j
    have h := congrFun heq j
    rw [liftedBoxVal_apply, liftedBoxVal_apply] at h
    exact Fin.ext h
  have hfilt : (liftedSupp R).filter (fun u ↦ h u = z) =
      Finset.univ.filter (fun u ↦ W u ≠ 0) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_liftedSupp_iff, W]
    split_ifs with hz
    · simp [hz]
    · simp [hz]
  have hX : bucketX R h z = ∑ u, W u := rfl
  have hY : ∀ j, bucketY R h j z = ∑ u, liftedBoxVal u j * W u := fun j ↦ by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [W, liftedBoxVal_apply]; split_ifs <;> simp
  have hZ : bucketZ R h z = ∑ u, sqNorm (liftedBoxVal u) * W u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [W]; split_ifs <;> simp
  rw [hfilt, hX, hZ]
  simp_rw [hY]
  exact singleton_test_general_iff hinj W

/-- Exact recovery formulas of Lemma `lem:singleton_test`: when `{u ∈ supp(R) | h(u) = z} = {u₀}`,
we have `R u₀ = X_z`, `Y_{j,z} = u₀_j * X_z`, `Y_{j,z} / X_z = u₀_j`, and `Y_{j,z} % X_z = 0`. -/
theorem singleton_test_recovery {β d p : ℕ} {R : LiftedBox β d → ℕ} {h : LiftedBox β d → ZMod p}
    {z : ZMod p} {u₀ : LiftedBox β d}
    (huniq : (liftedSupp R).filter (fun u ↦ h u = z) = {u₀}) :
    R u₀ = bucketX R h z ∧ 0 < R u₀ ∧ h u₀ = z ∧
      ∀ j : Fin d, bucketY R h j z = (u₀ j).val * bucketX R h z ∧
        bucketY R h j z / bucketX R h z = (u₀ j).val ∧
        bucketY R h j z % bucketX R h z = 0 := by
  have hu₀_mem : u₀ ∈ (liftedSupp R).filter (fun u ↦ h u = z) := by rw [huniq]; simp
  have hu₀_supp : R u₀ ≠ 0 := mem_liftedSupp_iff.mp (Finset.mem_filter.mp hu₀_mem).1
  have hu₀_h : h u₀ = z := (Finset.mem_filter.mp hu₀_mem).2
  have hother : ∀ u : LiftedBox β d, u ≠ u₀ → h u = z → R u = 0 := by
    intro u hne hhu
    by_contra hR
    have : u ∈ (liftedSupp R).filter (fun v ↦ h v = z) :=
      Finset.mem_filter.mpr ⟨mem_liftedSupp_iff.mpr hR, hhu⟩
    rw [huniq, Finset.mem_singleton] at this
    exact hne this
  have hX : bucketX R h z = R u₀ := by
    unfold bucketX
    rw [Finset.sum_eq_single u₀]
    · simp [hu₀_h]
    · intro u _ hne
      split_ifs with hhu
      · exact hother u hne hhu
      · rfl
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hpos : 0 < R u₀ := Nat.pos_of_ne_zero hu₀_supp
  refine ⟨hX.symm, hpos, hu₀_h, fun j ↦ ?_⟩
  have hY : bucketY R h j z = (u₀ j).val * R u₀ := by
    unfold bucketY
    rw [Finset.sum_eq_single u₀]
    · simp [hu₀_h]
    · intro u _ hne
      split_ifs with hhu
      · simp [hother u hne hhu]
      · rfl
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hX, hY]
  exact ⟨rfl, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left _ _⟩

/-- Scalar (1-dimensional) singleton test used in Section 6 (`main.tex:733-736`). -/
theorem singleton_test_scalar {m : ℕ} (W : Fin m → ℕ) :
    (supp W).card = 1 ↔
      (∑ z : Fin m, W z) ≠ 0 ∧
        (∑ z : Fin m, W z) * (∑ z : Fin m, z.val ^ 2 * W z) =
          (∑ z : Fin m, z.val * W z) ^ 2 := by
  let f : Fin m → Fin 1 → ℕ := fun z _ ↦ z.val
  have hinj : Function.Injective f := fun z₁ z₂ h ↦ Fin.ext (congrFun h 0)
  have h := singleton_test_general_iff hinj W
  rw [supp_eq_filter]
  simpa [sqNorm, f] using h

/-- Scalar singleton recovery formulas (`main.tex:733-736`). -/
theorem singleton_test_scalar_recovery {m : ℕ} {W : Fin m → ℕ} {z₀ : Fin m}
    (huniq : supp W = {z₀}) :
    W z₀ = (∑ z : Fin m, W z) ∧ 0 < W z₀ ∧
      (∑ z : Fin m, z.val * W z) = z₀.val * (∑ z : Fin m, W z) ∧
      (∑ z : Fin m, z.val * W z) / (∑ z : Fin m, W z) = z₀.val ∧
      (∑ z : Fin m, z.val * W z) % (∑ z : Fin m, W z) = 0 := by
  have hz₀_mem : z₀ ∈ supp W := by rw [huniq]; simp
  have hpos : 0 < W z₀ := mem_supp_iff_pos.mp hz₀_mem
  have hother : ∀ z : Fin m, z ≠ z₀ → W z = 0 := by
    intro z hne
    by_contra h0
    have : z ∈ supp W := mem_supp_iff.mpr h0
    rw [huniq, Finset.mem_singleton] at this
    exact hne this
  have hX : ∑ z : Fin m, W z = W z₀ := by
    rw [Finset.sum_eq_single z₀]
    · intro z _ hne; exact hother z hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY : ∑ z : Fin m, z.val * W z = z₀.val * W z₀ := by
    rw [Finset.sum_eq_single z₀]
    · intro z _ hne; simp [hother z hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hX, hY]
  exact ⟨rfl, hpos, rfl, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left _ _⟩


end Papers.arxiv_2608_16123
