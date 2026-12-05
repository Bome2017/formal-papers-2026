module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.OrbitClass
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# $p$-Adic Analysis Preliminaries, Operator Norms, and Dynamical Systems

Formalization of Sections 2.4, 3, and 4 of Maxwell C. Siegel, *The Hydra Map and Numen Formalisms
for Collatz-Type Problems* (`arXiv:2601.17030v4`), together with counterexamples and sharp
repaired statements for four statement discrepancies in those sections. All proofs rely only on
standard Lean axioms.

## Main declarations

- **Section 2.4 ($p$-adic analysis)**: `padic_norm_add_le_max`, `padic_norm_add_eq_max_of_ne`,
  `padic_ultrametric_iff_false`, `padic_ultrametric_iff_false_forall`,
  `nonarchimedean_summable_iff_tendsto_norm_zero`,
  `nonarchimedean_partialSum_converges_iff_tendsto_norm_zero`, `EventuallyPeriodic`,
  `padicInt_mem_range_ratCast_iff_eventuallyPeriodic`, and
  `padic_mem_range_ratCast_iff_eventuallyPeriodic`.
- **Section 3 (operator norms and $\mu u$-factorization)**: `opNorm`, `IsBoundedLinear`,
  `IsAbsoluteValueIsometry`, `quadSqrt2Conj_not_isBoundedLinear`, `na_mu_u_factorization_false`,
  `mu_u_factorization_of_scalar`, `exists_valuation_eq_of_finset`, and
  `mu_u_factorization_of_similitude`.
- **Section 4 (discrete dynamical systems and orbit classification)**: `IsStrictlyPreperiodic`,
  `IsDivergentPoint`, `IsDivergentPointOn`, `IsBackwardOrbit`, `IsPeriodicOrbitClass`,
  `IsDivergentOrbitClass`, `IsDivergentOrbitClassOn`,
  `irreducibleOrbitClasses_partition_and_eq_rel`,
  `isPeriodicOrbitClass_iff_forall_mem_singlePreperiodicSet`,
  `orbitClass_classification_false_without_proper`,
  `orbitClass_classification_of_finite_sublevel`,
  `orbitClass_classification_of_properSpace`, and `orbitClass_classification_of_rat`.

## Source correspondence

- **Section 2.4** (`Hydra_Map_Formalism.tex`): ultrametric inequality on $\mathbb{Q}_p$,
  non-archimedean series convergence, and eventual periodicity of $p$-adic rational digits.
- **Section 3** (`Hydra_Map_Formalism.tex`): operator norms, isometries, and non-archimedean
  $\mu u$-factorization over Dedekind domains.
- **Section 4** (`Hydra_Map_Formalism.tex`, including `prop:Classification of T_3's dynamics`):
  periodic points (`Function.periodicPts`), pre-periodic points (`Dynamics.singlePreperiodicSet`),
  forward orbits (`Dynamics.forwardOrbit`), cycles (`Dynamics.IsCycle`), nonempty orbit classes
  (`Dynamics.IsOrbitClass` with `Set.Nonempty`), irreducible orbit classes
  (`Dynamics.IsIrreducibleOrbitClass`), grand-orbit equivalence (`Dynamics.orbitRel`,
  `Dynamics.orbitSetoid`, `Dynamics.irreducibleOrbitClass`), partition into countably many
  irreducible orbit classes (`Dynamics.isIrreducibleOrbitClass_iff_exists_eq`,
  `Dynamics.irreducibleOrbitClasses_partition`), and orbit classification under finite sublevel
  sets and proper normed fields.

## Formalization notes

Four statement discrepancies in Sections 2.4, 3, and 4 of `arXiv:2601.17030v4` are addressed with
counterexamples and sharp repaired statements: the strict ultrametric equality biconditional
(`padic_ultrametric_iff_false`), unboundedness of $\mathbb{Q}$-linear maps over
$\mathbb{Q}(\sqrt{2})$ (`quadSqrt2Conj_not_isBoundedLinear`), failure of non-archimedean
$\mu u$-factorization for general non-similitude $\mathbb{Q}$-linear maps
(`na_mu_u_factorization_false`), and failure of the periodic-or-divergent orbit-class dichotomy on
uniformly discrete subsets of non-proper valued fields
(`orbitClass_classification_false_without_proper`).
-/

public section

namespace Papers.arxiv_2601_17030

open Filter Topology
open scoped NNReal

/-! ### Part 1: Preliminaries from $p$-Adic Analysis -/

section PadicAnalysis

variable {p : ℕ} [Fact p.Prime]

/-- The $p$-adic norm on `ℚ_[p]` satisfies the ultrametric inequality. -/
theorem padic_norm_add_le_max (a b : ℚ_[p]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  IsUltrametricDist.norm_add_le_max a b

/-- The ultrametric inequality is an equality whenever `‖a‖ ≠ ‖b‖`. -/
theorem padic_norm_add_eq_max_of_ne {a b : ℚ_[p]} (h : ‖a‖ ≠ ‖b‖) : ‖a + b‖ = max ‖a‖ ‖b‖ :=
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

/-- Counterexample in `ℚ_[3]` showing `‖a + b‖ = max ‖a‖ ‖b‖` does not imply `‖a‖ ≠ ‖b‖`. -/
theorem padic_ultrametric_iff_false :
    ¬ ∀ a b : ℚ_[3], (‖a + b‖ = max ‖a‖ ‖b‖ ↔ ‖a‖ ≠ ‖b‖) := by
  intro h
  have h2norm : ‖(1 : ℚ_[3]) + 1‖ = 1 := by
    rw [show (1 : ℚ_[3]) + 1 = ((2 : ℚ) : ℚ_[3]) by norm_num, Padic.eq_padicNorm,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      (padicNorm.nat_eq_one_iff (p := 3) 2).mpr (by decide)]
    norm_num
  exact ((h 1 1).mp (by simp [h2norm])) rfl

/-- Counterexample for every prime `p`: `a = 0, b = 0` give equality with `‖0‖ = ‖0‖`. -/
theorem padic_ultrametric_iff_false_forall :
    ¬ ∀ a b : ℚ_[p], (‖a + b‖ = max ‖a‖ ‖b‖ ↔ ‖a‖ ≠ ‖b‖) :=
  fun h ↦ ((h 0 0).mp (by simp)) rfl

/-- In a complete ultrametric normed field, a series `∑' n, a n` is summable iff `‖a n‖ → 0`. -/
theorem nonarchimedean_summable_iff_tendsto_norm_zero {𝕂 : Type*} [NormedField 𝕂]
    [CompleteSpace 𝕂] [IsUltrametricDist 𝕂] (a : ℕ → 𝕂) :
    Summable a ↔ Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]

/-- Partial sums `∑ n ∈ Finset.range N, a n` converge in a complete ultrametric field iff
`‖a n‖ → 0`. -/
theorem nonarchimedean_partialSum_converges_iff_tendsto_norm_zero {𝕂 : Type*} [NormedField 𝕂]
    [CompleteSpace 𝕂] [IsUltrametricDist 𝕂] (a : ℕ → 𝕂) :
    (∃ s : 𝕂, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 s)) ↔
      Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h0 ↦ ⟨∑' n, a n,
    ((nonarchimedean_summable_iff_tendsto_norm_zero a).mpr h0).hasSum.tendsto_sum_nat⟩⟩
  have hsub : Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), a k) -
      ∑ k ∈ Finset.range n, a k) atTop (𝓝 (s - s)) :=
    (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  simp only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] at hsub
  exact tendsto_zero_iff_norm_tendsto_zero.mp hsub

/-- A sequence `d : ℕ → α` is eventually periodic if `∃ N T, 0 < T ∧ ∀ n ≥ N, d (n + T) = d n`. -/
def EventuallyPeriodic {α : Type*} (d : ℕ → α) : Prop :=
  ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, d (n + T) = d n

theorem eventuallyPeriodic_def {α : Type*} (d : ℕ → α) :
    EventuallyPeriodic d ↔ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, d (n + T) = d n := Iff.rfl

private lemma padicInt_p_dvd_sub_zmodRepr (z : ℤ_[p]) :
    (p : ℤ_[p]) ∣ z - (PadicInt.zmodRepr z : ℤ_[p]) := by
  simpa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] using
    PadicInt.sub_zmodRepr_mem z

/-- The $p$-adic right-shift map on `ℤ_[p]`, satisfying `z = zmodRepr z + p * padicIntShift z`. -/
noncomputable def padicIntShift (z : ℤ_[p]) : ℤ_[p] :=
  Classical.choose (padicInt_p_dvd_sub_zmodRepr z)

/-- Defining recurrence `z = zmodRepr z + p * padicIntShift z`. -/
theorem padicIntShift_spec (z : ℤ_[p]) :
    z = (PadicInt.zmodRepr z : ℤ_[p]) + (p : ℤ_[p]) * padicIntShift z :=
  eq_add_of_sub_eq' (Classical.choose_spec (padicInt_p_dvd_sub_zmodRepr z))

/-- The `n`-th $p$-adic digit of `z : ℤ_[p]`, taking values in `Fin p`. -/
noncomputable def padicIntDigit (z : ℤ_[p]) (n : ℕ) : Fin p :=
  ⟨PadicInt.zmodRepr (padicIntShift^[n] z), PadicInt.zmodRepr_lt_p _⟩

@[simp]
theorem padicIntDigit_val (z : ℤ_[p]) (n : ℕ) :
    (padicIntDigit z n).val = PadicInt.zmodRepr (padicIntShift^[n] z) := by rfl

/-- Partial $p$-adic digit expansion `z = ∑_{k < n} d_k p^k + p^n * shift^[n] z`. -/
theorem padicInt_eq_sum_add_pow_mul_shift (z : ℤ_[p]) (n : ℕ) :
    z = (∑ k ∈ Finset.range n, ((padicIntDigit z k).val : ℤ_[p]) * (p : ℤ_[p]) ^ k) +
      (p : ℤ_[p]) ^ n * padicIntShift^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := padicIntShift_spec (padicIntShift^[n] z)
    rw [← Function.iterate_succ_apply' padicIntShift n z] at hstep
    rw [Finset.sum_range_succ, padicIntDigit_val]
    nth_rw 1 [ih]
    nth_rw 1 [hstep]
    ring

/-- Two $p$-adic integers with identical $p$-adic digits are equal. -/
theorem padicInt_ext_digits {u v : ℤ_[p]} (h : ∀ k : ℕ, padicIntDigit u k = padicIntDigit v k) :
    u = v := by
  have hle : ∀ n : ℕ, ‖u - v‖ ≤ ((p : ℝ)⁻¹) ^ n := fun n ↦ by
    have hsum : (∑ k ∈ Finset.range n, ((padicIntDigit u k).val : ℤ_[p]) * (p : ℤ_[p]) ^ k) =
        ∑ k ∈ Finset.range n, ((padicIntDigit v k).val : ℤ_[p]) * (p : ℤ_[p]) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [h k]
    have hsub : u - v = (p : ℤ_[p]) ^ n * (padicIntShift^[n] u - padicIntShift^[n] v) := by
      have hu := padicInt_eq_sum_add_pow_mul_shift u n
      have hv := padicInt_eq_sum_add_pow_mul_shift v n
      rw [hsum] at hu; linear_combination hu - hv
    rw [hsub, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have hzero : Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' hzero hle))

/-- A $p$-adic integer `z : ℤ_[p]` is rational iff its $p$-adic digit sequence is eventually
periodic. -/
theorem padicInt_mem_range_ratCast_iff_eventuallyPeriodic (z : ℤ_[p]) :
    (z : ℚ_[p]) ∈ Set.range ((↑) : ℚ → ℚ_[p]) ↔ EventuallyPeriodic (padicIntDigit z) := by
  constructor
  · rintro ⟨q, hq⟩
    have hb_ne : (q.den : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hq_mul : (q.den : ℤ_[p]) * z = (q.num : ℤ_[p]) := by
      apply PadicInt.ext; push_cast
      rw [← hq, mul_comm, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num,
        Rat.cast_intCast]
    let step : ℕ → ℤ → ℤ := fun k a ↦ (a - ((padicIntDigit z k).val : ℤ) * (q.den : ℤ)) / (p : ℤ)
    let aseq : ℕ → ℤ := fun k ↦ Nat.rec (motive := fun _ ↦ ℤ) q.num step k
    let M : ℤ := max |q.num| (q.den : ℤ)
    have hinv_bd : ∀ k : ℕ,
        (q.den : ℤ_[p]) * padicIntShift^[k] z = (aseq k : ℤ_[p]) ∧ |aseq k| ≤ M := fun k ↦ by
      induction k with
      | zero => exact ⟨by simpa [aseq] using hq_mul, le_max_left _ _⟩
      | succ k ih =>
        have hspec := padicIntShift_spec (padicIntShift^[k] z)
        rw [← Function.iterate_succ_apply' padicIntShift k z] at hspec
        have hmul : (aseq k : ℤ_[p]) = ((padicIntDigit z k).val : ℤ_[p]) * (q.den : ℤ_[p]) +
            (p : ℤ_[p]) * ((q.den : ℤ_[p]) * padicIntShift^[k + 1] z) := by
          rw [← ih.1, padicIntDigit_val]; nth_rw 1 [hspec]; ring
        have hdvd : (p : ℤ) ∣ aseq k - ((padicIntDigit z k).val : ℤ) * (q.den : ℤ) := by
          have h1 : (p : ℤ_[p]) ^ 1 ∣
              ((aseq k - ((padicIntDigit z k).val : ℤ) * (q.den : ℤ) : ℤ) : ℤ_[p]) :=
            ⟨(q.den : ℤ_[p]) * padicIntShift^[k + 1] z, by push_cast; linear_combination hmul⟩
          simpa using (PadicInt.pow_p_dvd_int_iff 1 _).mp h1
        have hdiv : (p : ℤ) * aseq (k + 1) =
            aseq k - ((padicIntDigit z k).val : ℤ) * (q.den : ℤ) :=
          Int.mul_ediv_cancel' hdvd
        have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        refine ⟨mul_left_cancel₀ hp_ne ?_, ?_⟩
        · have hcast := congr_arg (Int.cast (R := ℤ_[p])) hdiv
          push_cast at hcast; linear_combination -hmul - hcast
        · have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
          have hd_le : ((padicIntDigit z k).val : ℤ) ≤ (p : ℤ) - 1 := by
            have := (padicIntDigit z k).isLt; omega
          have hqden_le : (q.den : ℤ) ≤ M := le_max_right _ _
          have hdq : 0 ≤ ((padicIntDigit z k).val : ℤ) * (q.den : ℤ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have habs : (p : ℤ) * |aseq (k + 1)| ≤ (p : ℤ) * M := by
            calc (p : ℤ) * |aseq (k + 1)|
                = |aseq k - ((padicIntDigit z k).val : ℤ) * (q.den : ℤ)| := by
                  rw [← abs_of_pos hp_pos, ← abs_mul, hdiv]
              _ ≤ |aseq k| + ((padicIntDigit z k).val : ℤ) * (q.den : ℤ) := by
                  simpa [abs_of_nonneg hdq] using
                    abs_sub (aseq k) (((padicIntDigit z k).val : ℤ) * (q.den : ℤ))
              _ ≤ M + ((p : ℤ) - 1) * M := by nlinarith [ih.2]
              _ = (p : ℤ) * M := by ring
          exact le_of_mul_le_mul_left habs hp_pos
    have : Finite (Set.Icc (-M) M) := (Set.finite_Icc (-M) M).to_subtype
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ ↦ (⟨aseq k, abs_le.mp (hinv_bd k).2⟩ : Set.Icc (-M) M))
    have hshift : padicIntShift^[i] z = padicIntShift^[j] z :=
      mul_left_cancel₀ hb_ne (by
        rw [(hinv_bd i).1, (hinv_bd j).1, show aseq i = aseq j from congr_arg Subtype.val heq])
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm hshift.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨i, j - i, Nat.sub_pos_of_lt hlt, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    apply Fin.ext; simp only [padicIntDigit_val]
    rw [show i + m + (j - i) = m + j by omega, add_comm i m,
      Function.iterate_add_apply, Function.iterate_add_apply, hshift]
  · rintro ⟨N, T, hT, hper⟩
    let w : ℤ_[p] := padicIntShift^[N] z
    have hw_fix : padicIntShift^[T] w = w := padicInt_ext_digits fun k ↦ Fin.ext <| by
      simp only [padicIntDigit_val, w, ← Function.iterate_add_apply]
      rw [show k + (T + N) = (k + N) + T by omega]
      simpa [padicIntDigit, ← Function.iterate_add_apply] using
        congr_arg Fin.val (hper (k + N) (Nat.le_add_left N k))
    let C : ℕ := ∑ k ∈ Finset.range T, (padicIntDigit w k).val * p ^ k
    have hw_eq : w = (C : ℤ_[p]) + (p : ℤ_[p]) ^ T * w := by
      have h := padicInt_eq_sum_add_pow_mul_shift w T; rw [hw_fix] at h; simpa [C] using h
    have hden_ne : (1 : ℚ) - (p : ℚ) ^ T ≠ 0 := by
      have := one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℚ) < p) hT.ne'
      linarith
    have hw_rat : (w : ℚ_[p]) = (((C : ℚ) / (1 - (p : ℚ) ^ T) : ℚ) : ℚ_[p]) := by
      have hqp : (1 - (p : ℚ_[p]) ^ T) * (w : ℚ_[p]) = (C : ℚ_[p]) := by
        have h := congr_arg ((↑) : ℤ_[p] → ℚ_[p]) hw_eq; push_cast at h; linear_combination h
      have hden_qp : (1 : ℚ_[p]) - (p : ℚ_[p]) ^ T ≠ 0 := by
        simpa using Rat.cast_ne_zero (α := ℚ_[p]).mpr hden_ne
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
        Rat.cast_natCast]
      exact (eq_div_iff_mul_eq hden_qp).mpr (by rw [mul_comm]; exact hqp)
    let A : ℕ := ∑ k ∈ Finset.range N, (padicIntDigit z k).val * p ^ k
    have hz_eq : z = (A : ℤ_[p]) + (p : ℤ_[p]) ^ N * w := by
      simpa [A, w] using padicInt_eq_sum_add_pow_mul_shift z N
    refine ⟨(A : ℚ) + (p : ℚ) ^ N * ((C : ℚ) / (1 - (p : ℚ) ^ T)), ?_⟩
    have h := congr_arg ((↑) : ℤ_[p] → ℚ_[p]) hz_eq
    push_cast at h ⊢; rw [h, hw_rat]; push_cast; rfl

/-- Normalize `y : ℚ_[p]` into `ℤ_[p]` by scaling by `p ^ (-y.valuation)` when `y ≠ 0`. -/
noncomputable def padicNormalize (y : ℚ_[p]) : ℤ_[p] := by
  classical
  exact if hy : y = 0 then 0 else
    ⟨(p : ℚ_[p]) ^ (-y.valuation) * y, show ‖(p : ℚ_[p]) ^ (-y.valuation) * y‖ ≤ 1 by
      rw [norm_mul, Padic.norm_p_zpow, neg_neg, Padic.norm_eq_zpow_neg_valuation hy,
        ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), add_neg_cancel, zpow_zero]⟩

/-- The $p$-adic digit sequence of `y : ℚ_[p]`, indexed from its leading nonzero valuation. -/
noncomputable def padicDigits (y : ℚ_[p]) (n : ℕ) : Fin p :=
  padicIntDigit (padicNormalize y) n

/-- A $p$-adic number `y : ℚ_[p]` is rational iff its $p$-adic digit sequence is eventually
periodic. -/
theorem padic_mem_range_ratCast_iff_eventuallyPeriodic (y : ℚ_[p]) :
    y ∈ Set.range ((↑) : ℚ → ℚ_[p]) ↔ EventuallyPeriodic (padicDigits y) := by
  rw [show padicDigits y = padicIntDigit (padicNormalize y) from rfl,
    ← padicInt_mem_range_ratCast_iff_eventuallyPeriodic]
  by_cases hy : y = 0
  · subst hy; simp [padicNormalize]
  · have hnorm : (padicNormalize y : ℚ_[p]) = (p : ℚ_[p]) ^ (-y.valuation) * y := by
      simp [padicNormalize, hy]
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨(p : ℚ) ^ (-y.valuation) * q, by rw [hnorm, ← hq]; push_cast; rfl⟩,
      fun ⟨q, hq⟩ ↦ ⟨(p : ℚ) ^ y.valuation * q, ?_⟩⟩
    push_cast
    rw [hq, hnorm, ← mul_assoc, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, one_mul]

end PadicAnalysis

/-! ### Part 2: Operator Norms, Isometries, and $\mu u$-Factorization -/

section OperatorNormAndFactorization

/-- Operator norm of an `F`-linear map `r : K →ₗ[F] K` with respect to an absolute value `v`. -/
noncomputable def opNorm {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    (v : AbsoluteValue K ℝ) (r : K →ₗ[F] K) : ℝ :=
  sSup {x : ℝ | ∃ z : K, z ≠ 0 ∧ v z ≤ 1 ∧ x = v (r z) / v z}

/-- Boundedness of an `F`-linear map `r : K →ₗ[F] K` with respect to an absolute value `v`. -/
def IsBoundedLinear {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    (v : AbsoluteValue K ℝ) (r : K →ₗ[F] K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : K, v (r z) ≤ C * v z

/-- An invertible `F`-linear map `u : K ≃ₗ[F] K` is a `v`-isometry if `∀ z, v (u z) = v z`. -/
def IsAbsoluteValueIsometry {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    (v : AbsoluteValue K ℝ) (u : K ≃ₗ[F] K) : Prop :=
  ∀ z : K, v (u z) = v z

/-- The quotient set defining `opNorm v r` is bounded above whenever `r` is bounded. -/
theorem bddAbove_opNorm_set {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    {v : AbsoluteValue K ℝ} {r : K →ₗ[F] K} (hr : IsBoundedLinear v r) :
    BddAbove {x : ℝ | ∃ z : K, z ≠ 0 ∧ v z ≤ 1 ∧ x = v (r z) / v z} := by
  obtain ⟨C, _, hC⟩ := hr
  exact ⟨C, fun _ ⟨z, hz, _, h⟩ ↦ h ▸ (div_le_iff₀ (v.pos hz)).mpr (hC z)⟩

/-- The operator norm of a bounded `F`-linear map is nonnegative. -/
theorem opNorm_nonneg {F K : Type*} [CommSemiring F] [Ring K] [Nontrivial K] [Algebra F K]
    {v : AbsoluteValue K ℝ} {r : K →ₗ[F] K} (hr : IsBoundedLinear v r) : 0 ≤ opNorm v r :=
  le_trans (div_nonneg (v.nonneg _) (v.nonneg _))
    (le_csSup (bddAbove_opNorm_set hr) ⟨1, one_ne_zero, by simp, rfl⟩)

/-- Boundedness inequality `v (r z) ≤ opNorm v r * v z` on the unit ball `v z ≤ 1`. -/
theorem le_opNorm_mul_of_le_one {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    {v : AbsoluteValue K ℝ} {r : K →ₗ[F] K} (hr : IsBoundedLinear v r) {z : K} (hz : v z ≤ 1) :
    v (r z) ≤ opNorm v r * v z := by
  by_cases h0 : z = 0
  · simp [h0]
  · exact (div_le_iff₀ (v.pos h0)).mp (le_csSup (bddAbove_opNorm_set hr) ⟨z, h0, hz, rfl⟩)

/-- When `v` is nontrivial on `F`, any bounded `F`-linear map satisfies
`v (r z) ≤ opNorm v r * v z`. -/
theorem le_opNorm_mul {F K : Type*} [Field F] [Ring K] [Nontrivial K] [Algebra F K]
    {v : AbsoluteValue K ℝ} {r : K →ₗ[F] K} (hr : IsBoundedLinear v r)
    (hF : ∃ a : F, a ≠ 0 ∧ v (algebraMap F K a) < 1) (z : K) :
    v (r z) ≤ opNorm v r * v z := by
  by_cases h0 : z = 0
  · simp [h0]
  · obtain ⟨a, ha0, ha1⟩ := hF
    have hpow : Tendsto (fun n : ℕ ↦ (v (algebraMap F K a)) ^ n * v z) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) ha1).mul_const (v z)
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hpow) 1 zero_lt_one
    have hle1 : v (algebraMap F K (a ^ n) * z) ≤ 1 := by
      have hn' := hn n le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg (v.nonneg _) _) (v.nonneg _))] at hn'
      rw [map_mul, map_pow, map_pow]; exact hn'.le
    have hscale := le_opNorm_mul_of_le_one hr hle1
    have hrsmul : r (algebraMap F K (a ^ n) * z) = algebraMap F K (a ^ n) * r z := by
      simpa [Algebra.smul_def] using r.map_smul (a ^ n) z
    rw [hrsmul, map_mul, map_mul, ← mul_assoc, mul_comm (opNorm v r), mul_assoc] at hscale
    exact le_of_mul_le_mul_left hscale
      (v.pos ((map_ne_zero (algebraMap F K)).mpr (pow_ne_zero n ha0)))

/-- The identity map is a `v`-isometry. -/
theorem IsAbsoluteValueIsometry.refl {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    (v : AbsoluteValue K ℝ) : IsAbsoluteValueIsometry v (LinearEquiv.refl F K) := fun _ ↦ rfl

/-- The inverse of a `v`-isometry is a `v`-isometry. -/
theorem IsAbsoluteValueIsometry.symm {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    {v : AbsoluteValue K ℝ} {u : K ≃ₗ[F] K} (hu : IsAbsoluteValueIsometry v u) :
    IsAbsoluteValueIsometry v u.symm := fun z ↦ by simpa using (hu (u.symm z)).symm

/-- The composition of two `v`-isometries is a `v`-isometry. -/
theorem IsAbsoluteValueIsometry.trans {F K : Type*} [CommSemiring F] [Ring K] [Algebra F K]
    {v : AbsoluteValue K ℝ} {u₁ u₂ : K ≃ₗ[F] K} (hu₁ : IsAbsoluteValueIsometry v u₁)
    (hu₂ : IsAbsoluteValueIsometry v u₂) : IsAbsoluteValueIsometry v (u₁.trans u₂) :=
  fun z ↦ by simp [hu₂ (u₁ z), hu₁ z]

/-- Every `v`-isometry has operator norm `1`. -/
theorem IsAbsoluteValueIsometry.opNorm_eq_one {F K : Type*} [CommSemiring F] [Ring K]
    [Nontrivial K] [Algebra F K] {v : AbsoluteValue K ℝ} {u : K ≃ₗ[F] K}
    (hu : IsAbsoluteValueIsometry v u) : opNorm v u.toLinearMap = 1 := by
  refine le_antisymm
    (csSup_le ⟨1, ⟨1, one_ne_zero, by simp, by simp [hu 1]⟩⟩ fun _ ⟨z, hz, _, h⟩ ↦ by
      simp [h, hu z, div_self (v.ne_zero hz)])
    (le_csSup (bddAbove_opNorm_set ⟨1, zero_le_one, fun z ↦ by simp [hu z]⟩)
      ⟨1, one_ne_zero, by simp, by simp [hu 1]⟩)

/-! #### Counterexamples on $\mathbb{Q}(\sqrt{2})$ -/

/-- `2` is not a square in `ℚ`. -/
theorem not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have hsq : (|q| : ℝ) ^ 2 = 2 := by
    have : (q : ℝ) ^ 2 = 2 := by
      have := congr_arg (Rat.cast (K := ℝ)) hq; push_cast at this; linarith [sq (q : ℝ)]
    rw [sq_abs, this]
  exact irrational_sqrt_two ⟨|q|, by
    have hsqrt : Real.sqrt 2 = (|q| : ℝ) := by
      rw [← hsq, Real.sqrt_sq (by exact_mod_cast abs_nonneg q)]
    exact_mod_cast hsqrt.symm⟩

/-- `QuadraticAlgebra ℚ 2 0` ($\mathbb{Q}(\sqrt{2})$) is a field. -/
theorem isField_quadSqrt2 : IsField (QuadraticAlgebra ℚ 2 0) := by
  let _ : Fact (¬ IsSquare (2 : ℚ)) := ⟨not_isSquare_two_rat⟩
  exact Field.toIsField (QuadraticAlgebra ℚ 2 0)

/-- Real embedding $\mathbb{Q}(\sqrt{2}) \hookrightarrow \mathbb{R}$ sending
$a + b\sqrt{2} \mapsto a + b\sqrt{2}$. -/
noncomputable def quadSqrt2RealEmb : QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 2, by simp⟩

@[simp]
theorem quadSqrt2RealEmb_apply (z : QuadraticAlgebra ℚ 2 0) :
    quadSqrt2RealEmb z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  simp [quadSqrt2RealEmb, Algebra.smul_def]

/-- Archimedean absolute value on $\mathbb{Q}(\sqrt{2})$ induced by `quadSqrt2RealEmb`. -/
noncomputable def quadSqrt2ArchAbv : AbsoluteValue (QuadraticAlgebra ℚ 2 0) ℝ where
  toFun z := |quadSqrt2RealEmb z|
  map_mul' x y := by simp [map_mul, abs_mul]
  nonneg' _ := abs_nonneg _
  eq_zero' z := by
    let _ : Fact (¬ IsSquare (2 : ℚ)) := ⟨not_isSquare_two_rat⟩
    rw [abs_eq_zero, map_eq_zero]
  add_le' x y := by simpa [map_add] using abs_add_le (quadSqrt2RealEmb x) (quadSqrt2RealEmb y)

@[simp]
theorem quadSqrt2ArchAbv_apply (z : QuadraticAlgebra ℚ 2 0) :
    quadSqrt2ArchAbv z = |(z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2| := by simp [quadSqrt2ArchAbv]

/-- Galois conjugation `a + b√2 ↦ a - b√2` as an invertible `ℚ`-linear map on `ℚ(√2)`. -/
def quadSqrt2Conj : QuadraticAlgebra ℚ 2 0 ≃ₗ[ℚ] QuadraticAlgebra ℚ 2 0 where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' q z := by ext <;> simp

@[simp]
theorem quadSqrt2Conj_apply (z : QuadraticAlgebra ℚ 2 0) :
    quadSqrt2Conj z = ⟨z.re, -z.im⟩ := by rfl

/-- Counterexample showing an invertible `ℚ`-linear map on `ℚ(√2)` need not be bounded at `∞`. -/
theorem quadSqrt2Conj_not_isBoundedLinear :
    ¬ IsBoundedLinear quadSqrt2ArchAbv quadSqrt2Conj.toLinearMap := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (lt_add_of_pos_right (Real.sqrt 2) (by positivity : 0 < 1 / (C + 1)))
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hspec := hbd ⟨q, -1⟩
  simp only [LinearEquiv.coe_toLinearMap, quadSqrt2Conj_apply, quadSqrt2ArchAbv_apply, neg_neg,
    Rat.cast_one, one_mul, Rat.cast_neg, neg_mul] at hspec
  rw [abs_of_pos (by linarith), show (q : ℝ) + -(Real.sqrt 2) = (q : ℝ) - Real.sqrt 2 by ring,
    abs_of_pos (by linarith)] at hspec
  have hlt1 : C * ((q : ℝ) - Real.sqrt 2) < 1 := calc
    C * ((q : ℝ) - Real.sqrt 2) ≤ C * (1 / (C + 1)) := by gcongr; linarith
    _ = C / (C + 1) := by ring
    _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma padicNorm_three_sq_sub_two_eq_one {q : ℚ} (hq : padicNorm 3 q = 1) :
    padicNorm 3 (q ^ 2 - 2) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_not_dvd : ¬ (3 : ℕ) ∣ q.den := fun hdvd ↦ by
    have hnum_not_dvd : ¬ (3 : ℤ) ∣ q.num := fun hndvd ↦
      absurd (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hndvd) hdvd) (by decide)
    have hden_pos : 0 < padicNorm 3 (q.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _)
      (Ne.symm (padicNorm.ne_zero (Nat.cast_ne_zero.mpr q.den_pos.ne')))
    rw [hqeq, padicNorm.div, (padicNorm.int_eq_one_iff q.num).mpr hnum_not_dvd, one_div] at hq
    linarith [(one_lt_inv₀ hden_pos).mpr ((padicNorm.nat_lt_one_iff (p := 3) q.den).mpr hdvd)]
  have hnum_not_dvd : ¬ (3 : ℤ) ∣ q.num := by
    rw [hqeq, padicNorm.div, (padicNorm.nat_eq_one_iff q.den).mpr hden_not_dvd, div_one] at hq
    exact (padicNorm.int_eq_one_iff q.num).mp hq
  have hnot_dvd : ¬ (3 : ℤ) ∣ q.num ^ 2 - 2 * (q.den : ℤ) ^ 2 := fun hd ↦ by
    have hu : q.num % 3 = 1 ∨ q.num % 3 = 2 := by
      have : q.num % 3 ≠ 0 := fun h0 ↦ hnum_not_dvd (Int.dvd_of_emod_eq_zero h0); omega
    have hv : (q.den : ℤ) % 3 = 1 ∨ (q.den : ℤ) % 3 = 2 := by
      have h3 : ¬ (3 : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hden_not_dvd
      have : (q.den : ℤ) % 3 ≠ 0 := fun h0 ↦ h3 (Int.dvd_of_emod_eq_zero h0); omega
    have hmod : ((q.num % 3) ^ 2 - 2 * ((q.den : ℤ) % 3) ^ 2) % 3 = 0 := by
      simpa [Int.sub_emod, Int.mul_emod, pow_two] using Int.emod_eq_zero_of_dvd hd
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hmod <;> omega
  have hfrac : q ^ 2 - 2 = ((q.num ^ 2 - 2 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) / ((q.den : ℚ) ^ 2) := by
    have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    nth_rw 1 [hqeq]; field_simp; push_cast; ring
  rw [hfrac, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr hnot_dvd,
    sq (q.den : ℚ), padicNorm.mul, (padicNorm.nat_eq_one_iff q.den).mpr hden_not_dvd]; norm_num

private lemma padicNorm_three_quadNorm (z : QuadraticAlgebra ℚ 2 0) :
    padicNorm 3 (QuadraticAlgebra.norm z) = (max (padicNorm 3 z.re) (padicNorm 3 z.im)) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : padicNorm 3 (2 : ℚ) = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (p := 3) 2).mpr (by decide)
  have ht1 : padicNorm 3 (z.re ^ 2) = (padicNorm 3 z.re) ^ 2 := by rw [sq, sq, padicNorm.mul]
  have ht2 : padicNorm 3 (-(2 * z.im ^ 2)) = (padicNorm 3 z.im) ^ 2 := by
    rw [padicNorm.neg, padicNorm.mul, h2, one_mul, sq, sq, padicNorm.mul]
  have hnorm : QuadraticAlgebra.norm z = z.re ^ 2 + (-(2 * z.im ^ 2)) := by
    simp [QuadraticAlgebra.norm_def]; ring
  rw [hnorm]
  by_cases heq : padicNorm 3 z.re = padicNorm 3 z.im
  · by_cases him : z.im = 0
    · simp [padicNorm.zero_of_padicNorm_eq_zero (by simpa [him] using heq), him]
    · have hq : padicNorm 3 (z.re / z.im) = 1 := by
        rw [padicNorm.div, heq, div_self (padicNorm.ne_zero him)]
      have hfac : z.re ^ 2 + -(2 * z.im ^ 2) = z.im ^ 2 * ((z.re / z.im) ^ 2 - 2) := by
        field_simp; ring
      rw [hfac, padicNorm.mul, sq, padicNorm.mul, ← sq, padicNorm_three_sq_sub_two_eq_one hq,
        mul_one, heq, max_self]
  · have hne : padicNorm 3 (z.re ^ 2) ≠ padicNorm 3 (-(2 * z.im ^ 2)) := by
      rw [ht1, ht2]
      exact fun h ↦ heq ((sq_eq_sq₀ (padicNorm.nonneg _) (padicNorm.nonneg _)).mp h)
    rw [padicNorm.add_eq_max_of_ne hne, ht1, ht2]
    rcases le_total (padicNorm 3 z.re) (padicNorm 3 z.im) with hle | hle
    · rw [max_eq_right hle,
        max_eq_right (sq_le_sq' (by linarith [padicNorm.nonneg (p := 3) z.re]) hle)]
    · rw [max_eq_left hle,
        max_eq_left (sq_le_sq' (by linarith [padicNorm.nonneg (p := 3) z.im]) hle)]

/-- The unique $3$-adic non-archimedean absolute value on $\mathbb{Q}(\sqrt{2})$ extending
`padicNorm 3` on $\mathbb{Q}$ (corresponding to the inert prime ideal $(3)$). -/
noncomputable def quadSqrt2ThreeAbv : AbsoluteValue (QuadraticAlgebra ℚ 2 0) ℝ where
  toFun z := max (padicNorm 3 z.re : ℝ) (padicNorm 3 z.im : ℝ)
  map_mul' x y := by
    have hsq : ∀ z : QuadraticAlgebra ℚ 2 0,
        (max (padicNorm 3 z.re : ℝ) (padicNorm 3 z.im : ℝ)) ^ 2 =
          (padicNorm 3 (QuadraticAlgebra.norm z) : ℝ) := fun z ↦ by
      simpa using (congr_arg (Rat.cast (K := ℝ)) (padicNorm_three_quadNorm z)).symm
    have hnn : ∀ z : QuadraticAlgebra ℚ 2 0,
        0 ≤ max (padicNorm 3 z.re : ℝ) (padicNorm 3 z.im : ℝ) :=
      fun z ↦ le_max_of_le_left (by exact_mod_cast padicNorm.nonneg z.re)
    refine (sq_eq_sq₀ (hnn (x * y)) (mul_nonneg (hnn x) (hnn y))).mp ?_
    rw [mul_pow, hsq (x * y), hsq x, hsq y, map_mul, padicNorm.mul, Rat.cast_mul]
  nonneg' z := le_max_of_le_left (by exact_mod_cast padicNorm.nonneg z.re)
  eq_zero' z := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, padicNorm.zero]⟩
    have h1 : z.re = 0 := padicNorm.zero_of_padicNorm_eq_zero (by
      exact_mod_cast le_antisymm (le_trans (le_max_left _ _) h.le)
        (by exact_mod_cast padicNorm.nonneg z.re))
    have h2 : z.im = 0 := padicNorm.zero_of_padicNorm_eq_zero (by
      exact_mod_cast le_antisymm (le_trans (le_max_right _ _) h.le)
        (by exact_mod_cast padicNorm.nonneg z.im))
    ext <;> simp [h1, h2]
  add_le' x y := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hre : (padicNorm 3 (x.re + y.re) : ℝ) ≤
        max (padicNorm 3 x.re : ℝ) (padicNorm 3 y.re : ℝ) := by
      exact_mod_cast padicNorm.nonarchimedean (p := 3) (q := x.re) (r := y.re)
    have him : (padicNorm 3 (x.im + y.im) : ℝ) ≤
        max (padicNorm 3 x.im : ℝ) (padicNorm 3 y.im : ℝ) := by
      exact_mod_cast padicNorm.nonarchimedean (p := 3) (q := x.im) (r := y.im)
    have hna : max (padicNorm 3 (x + y).re : ℝ) (padicNorm 3 (x + y).im : ℝ) ≤
        max (max (padicNorm 3 x.re : ℝ) (padicNorm 3 x.im : ℝ))
          (max (padicNorm 3 y.re : ℝ) (padicNorm 3 y.im : ℝ)) := by
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
      exact max_le (hre.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
        (him.trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
    exact hna.trans (max_le
      (le_add_of_nonneg_right (le_max_of_le_left (by exact_mod_cast padicNorm.nonneg y.re)))
      (le_add_of_nonneg_left (le_max_of_le_left (by exact_mod_cast padicNorm.nonneg x.re))))

@[simp]
theorem quadSqrt2ThreeAbv_apply (z : QuadraticAlgebra ℚ 2 0) :
    quadSqrt2ThreeAbv z = max (padicNorm 3 z.re : ℝ) (padicNorm 3 z.im : ℝ) := by rfl

/-- `quadSqrt2ThreeAbv` extends `padicNorm 3` on `ℚ`. -/
theorem quadSqrt2ThreeAbv_C (q : ℚ) :
    quadSqrt2ThreeAbv (QuadraticAlgebra.C q) = (padicNorm 3 q : ℝ) := by
  simp [quadSqrt2ThreeAbv_apply, padicNorm.zero,
    show (0 : ℝ) ≤ (padicNorm 3 q : ℝ) by exact_mod_cast padicNorm.nonneg q]

/-- The invertible `ℚ`-linear map `a + b√2 ↦ a + 3 b√2` on `ℚ(√2)`. -/
def quadSqrt2ScaleIm : QuadraticAlgebra ℚ 2 0 ≃ₗ[ℚ] QuadraticAlgebra ℚ 2 0 where
  toFun z := ⟨z.re, 3 * z.im⟩
  invFun z := ⟨z.re, z.im / 3⟩
  left_inv z := by cases z; ext <;> simp
  right_inv z := by cases z; ext <;> simp; ring
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' q z := by ext <;> simp [mul_left_comm]

@[simp]
theorem quadSqrt2ScaleIm_apply (z : QuadraticAlgebra ℚ 2 0) :
    quadSqrt2ScaleIm z = ⟨z.re, 3 * z.im⟩ := by rfl

/-- Counterexample showing an arbitrary invertible `ℚ`-linear map on `ℚ(√2)` need not admit a
scalar-times-isometry factorization `r = ϖ * u` at the inert prime `(3)`. -/
theorem na_mu_u_factorization_false :
    ¬ ∃ (ϖ : (QuadraticAlgebra ℚ 2 0)ˣ)
        (u : QuadraticAlgebra ℚ 2 0 ≃ₗ[ℚ] QuadraticAlgebra ℚ 2 0),
        IsAbsoluteValueIsometry quadSqrt2ThreeAbv u ∧
          ∀ z, quadSqrt2ScaleIm z = (ϖ : QuadraticAlgebra ℚ 2 0) * u z := by
  rintro ⟨ϖ, u, hu, hfac⟩
  have h1 : quadSqrt2ThreeAbv (ϖ : QuadraticAlgebra ℚ 2 0) = 1 := by
    have h := congr_arg quadSqrt2ThreeAbv (hfac 1)
    rw [map_mul, hu 1, quadSqrt2ThreeAbv.map_one, mul_one,
      show quadSqrt2ScaleIm 1 = 1 by ext <;> simp [QuadraticAlgebra.im_one],
      quadSqrt2ThreeAbv.map_one] at h
    exact h.symm
  have hω : quadSqrt2ThreeAbv (⟨0, 1⟩ : QuadraticAlgebra ℚ 2 0) = 1 := by
    simp [quadSqrt2ThreeAbv_apply, padicNorm.zero]
  have hrω : quadSqrt2ThreeAbv (quadSqrt2ScaleIm ⟨0, 1⟩) = (3 : ℝ)⁻¹ := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h3 : padicNorm 3 (3 : ℚ) = (3 : ℚ)⁻¹ := by
      simpa using padicNorm.padicNorm_p_of_prime (p := 3)
    simp only [quadSqrt2ScaleIm_apply, mul_one, quadSqrt2ThreeAbv_apply, padicNorm.zero,
      Rat.cast_zero, h3, Rat.cast_inv, Rat.cast_ofNat]
    exact max_eq_right (by positivity)
  have h2 := congr_arg quadSqrt2ThreeAbv (hfac ⟨0, 1⟩)
  rw [hrω, map_mul, h1, one_mul, hu ⟨0, 1⟩, hω] at h2
  norm_num at h2

/-! #### Repaired $\mu u$-Factorization -/

/-- Repaired $\mu u$-factorization for invertible scalar (`K`-linear) maps `z ↦ a * z`. -/
theorem mu_u_factorization_of_scalar {F K : Type*} [Field F] [Field K] [Algebra F K] (a : Kˣ) :
    ∃ (ϖ : Kˣ) (u : K ≃ₗ[F] K),
      (∀ z : K, (Units.mulLeftLinearEquiv F K a) z = (ϖ : K) * u z) ∧
      (∀ v : AbsoluteValue K ℝ, IsAbsoluteValueIsometry v u) ∧
      (∀ (v : AbsoluteValue K ℝ) (z : K),
        v ((Units.mulLeftLinearEquiv F K a) z) = v ((ϖ : K) * z)) :=
  ⟨a, LinearEquiv.refl F K, fun _ ↦ rfl, fun v ↦ IsAbsoluteValueIsometry.refl v, fun _ _ ↦ rfl⟩

/-- Weak approximation for finitely many valuations on the fraction field `K` of a Dedekind
domain `R`. -/
theorem exists_valuation_eq_of_finset {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (P : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (x : ∀ v ∈ P, K) (hx : ∀ v (hv : v ∈ P), x v hv ≠ 0) :
    ∃ ϖ : Kˣ, ∀ v (hv : v ∈ P), v.valuation K (ϖ : K) = v.valuation K (x v hv) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨1, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩
  have hrep : ∀ v : P, ∃ (a : R) (d : nonZeroDivisors R),
      algebraMap R K (d : R) * x v.1 v.2 = algebraMap R K a := fun v ↦ by
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (nonZeroDivisors R) (x v.1 v.2)
    exact ⟨a, d, by rw [mul_comm]; exact had⟩
  choose a d had using hrep
  let D : R := ∏ v ∈ P.attach, (d v : R)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ nonZeroDivisors.ne_zero (d v).2
  have hD_map : algebraMap R K D ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hD_ne
  let y : P → R := fun v ↦ a v * ∏ u ∈ P.attach.erase v, (d u : R)
  have hy_eq : ∀ v : P, algebraMap R K (y v) = algebraMap R K D * x v.1 v.2 := fun v ↦ by
    have hprod : D = (d v : R) * ∏ u ∈ P.attach.erase v, (d u : R) := by
      simpa [D] using
        (Finset.mul_prod_erase P.attach (fun u ↦ (d u : R)) (Finset.mem_attach P v)).symm
    rw [hprod, map_mul, map_mul, mul_assoc,
      mul_comm (algebraMap R K (∏ u ∈ P.attach.erase v, (d u : R))),
      ← mul_assoc, had v, ← map_mul]
  have hy_ne : ∀ v : P, y v ≠ 0 := fun v h0 ↦ by
    have hmap := hy_eq v
    rw [h0, map_zero] at hmap
    exact (mul_ne_zero hD_map (hx v.1 v.2)) hmap.symm
  have hexp : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      ∃ e : ℕ, ∀ hv : v ∈ P, v.intValuation (y ⟨v, hv⟩) = WithZero.exp (-(e : ℤ)) := fun v ↦ by
    by_cases hv : v ∈ P
    · exact ⟨(Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {y ⟨v, hv⟩})).factors,
        fun hv' ↦ v.intValuation_if_neg (hy_ne ⟨v, hv'⟩)⟩
    · exact ⟨0, fun hv' ↦ (hv hv').elim⟩
  choose e he using hexp
  obtain ⟨w, hw⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (fun v : IsDedekindDomain.HeightOneSpectrum R ↦ v.asIdeal) (fun v ↦ e v + 1)
    (fun v _ ↦ v.prime)
    (fun v _ u _ hvu hEq ↦ hvu (IsDedekindDomain.HeightOneSpectrum.ext hEq)) y
  have hw_val : ∀ v (hv : v ∈ P), v.intValuation w = v.intValuation (y ⟨v, hv⟩) := fun v hv ↦ by
    have hlt : v.intValuation (w - y ⟨v, hv⟩) < v.intValuation (y ⟨v, hv⟩) := by
      have hle := (v.intValuation_le_pow_iff_mem (w - y ⟨v, hv⟩) (e v + 1)).mpr (hw v hv)
      rw [he v hv]; exact lt_of_le_of_lt hle (WithZero.exp_lt_exp.mpr (by omega))
    rw [← sub_add_cancel w (y ⟨v, hv⟩), Valuation.map_add_of_distinct_val v.intValuation hlt.ne,
      max_eq_right hlt.le]
  obtain ⟨v₀, hv₀⟩ := hPne
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h := hw_val v₀ hv₀
    rw [h0, map_zero, he v₀ hv₀] at h
    exact WithZero.exp_ne_zero h.symm
  have hϖ_ne : algebraMap R K w / algebraMap R K D ≠ 0 :=
    div_ne_zero
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hw_ne) hD_map
  refine ⟨Units.mk0 (algebraMap R K w / algebraMap R K D) hϖ_ne, fun v hv ↦ ?_⟩
  rw [Units.val_mk0, map_div₀, v.valuation_of_algebraMap, hw_val v hv,
    ← v.valuation_of_algebraMap (K := K)]
  change v.valuation K (algebraMap R K (y ⟨v, hv⟩)) / v.valuation K (algebraMap R K D) = _
  rw [hy_eq ⟨v, hv⟩, map_mul]
  exact mul_div_cancel_left₀ _ ((Valuation.ne_zero_iff _).mpr hD_map)

/-- Repaired non-archimedean $\mu u$-factorization for `F`-linear similitudes at finitely many
primes `P` of a Dedekind domain `R` with fraction field `K`. -/
theorem mu_u_factorization_of_similitude {F R K : Type*} [Field F] [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra F K] [Algebra R K] [IsFractionRing R K]
    (P : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (b : IsDedekindDomain.HeightOneSpectrum R → ℝ≥0) (hb : ∀ v ∈ P, 1 < b v) (r : K ≃ₗ[F] K)
    (hsim : ∀ v (hv : v ∈ P), ∃ c ∈ Set.range (v.adicAbv (K := K) (hb v hv)), 0 < c ∧
      ∀ z : K, v.adicAbv (K := K) (hb v hv) (r z) = c * v.adicAbv (K := K) (hb v hv) z) :
    ∃ (ϖ : Kˣ) (u : K ≃ₗ[F] K),
      (∀ z : K, r z = (ϖ : K) * u z) ∧
      (∀ v (hv : v ∈ P), IsAbsoluteValueIsometry (v.adicAbv (K := K) (hb v hv)) u) ∧
      (∀ v (hv : v ∈ P), ∀ z : K,
        v.adicAbv (K := K) (hb v hv) (r z) = v.adicAbv (K := K) (hb v hv) ((ϖ : K) * z)) := by
  have hpick : ∀ v (hv : v ∈ P), ∃ x : K, x ≠ 0 ∧
      ∀ z : K, v.adicAbv (K := K) (hb v hv) (r z) =
        v.adicAbv (K := K) (hb v hv) x * v.adicAbv (K := K) (hb v hv) z := fun v hv ↦ by
    obtain ⟨c, ⟨x, rfl⟩, hcpos, hcz⟩ := hsim v hv
    exact ⟨x, fun hx0 ↦ by rw [hx0, map_zero] at hcpos; exact lt_irrefl 0 hcpos, hcz⟩
  choose x hx_ne hx_scale using hpick
  obtain ⟨ϖ, hϖ⟩ := exists_valuation_eq_of_finset P x hx_ne
  let u : K ≃ₗ[F] K := r.trans (Units.mulLeftLinearEquiv F K ϖ⁻¹)
  have hϖ_abv : ∀ v (hv : v ∈ P),
      v.adicAbv (K := K) (hb v hv) (ϖ : K) = v.adicAbv (K := K) (hb v hv) (x v hv) :=
    fun v hv ↦ by
      simp [IsDedekindDomain.HeightOneSpectrum.adicAbv,
        IsDedekindDomain.HeightOneSpectrum.adicAbvDef, hϖ v hv]
  refine ⟨ϖ, u, fun z ↦ ?_, fun v hv z ↦ ?_, fun v hv z ↦ ?_⟩
  · change r z = (ϖ : K) * ((ϖ⁻¹ : Kˣ) * r z); rw [← mul_assoc, Units.mul_inv, one_mul]
  · change v.adicAbv (K := K) (hb v hv) ((ϖ⁻¹ : Kˣ) * r z) = v.adicAbv (K := K) (hb v hv) z
    rw [map_mul, hx_scale v hv z, ← hϖ_abv v hv, ← mul_assoc, ← map_mul, Units.inv_mul,
      map_one, one_mul]
  · rw [hx_scale v hv z, ← hϖ_abv v hv, map_mul]

end OperatorNormAndFactorization

/-! ### Part 3: Dynamical Systems and Orbit Classification -/

section DynamicalSystems

/-- A point `x` is strictly pre-periodic under `T` if it is pre-periodic and not periodic. -/
def IsStrictlyPreperiodic {X : Type*} (T : X → X) (x : X) : Prop :=
  x ∈ Dynamics.singlePreperiodicSet T ∧ x ∉ Function.periodicPts T

/-- A point `x` in `(X, v)` is divergent under `T` if `v (T^[k] x) → +∞`. -/
def IsDivergentPoint {X : Type*} [Semiring X] (v : AbsoluteValue X ℝ) (T : X → X)
    (x : X) : Prop :=
  Tendsto (fun k : ℕ ↦ v (T^[k] x)) atTop atTop

/-- A point `x : Y` in `Y ⊆ X` is divergent under `T : Y → Y` if `v (T^[k] x : X) → +∞`. -/
def IsDivergentPointOn {X : Type*} [Semiring X] (v : AbsoluteValue X ℝ) {Y : Set X}
    (T : Y → Y) (x : Y) : Prop :=
  Tendsto (fun k : ℕ ↦ v (T^[k] x).1) atTop atTop

/-- A sequence `seq : ℕ → X` is a backward orbit of `T` if `T (seq (n + 1)) = seq n` for all
`n`. -/
def IsBackwardOrbit {X : Type*} (T : X → X) (seq : ℕ → X) : Prop :=
  ∀ n : ℕ, T (seq (n + 1)) = seq n

/-- An orbit class is periodic if it is irreducible and contains a cycle. -/
def IsPeriodicOrbitClass {X : Type*} (T : X → X) (V : Set X) : Prop :=
  Dynamics.IsIrreducibleOrbitClass T V ∧ ∃ Ω : Set X, Dynamics.IsCycle T Ω ∧ Ω ⊆ V

/-- An orbit class in `(X, v)` is divergent if it is irreducible and contains a divergent
point. -/
def IsDivergentOrbitClass {X : Type*} [Semiring X] (v : AbsoluteValue X ℝ)
    (T : X → X) (V : Set X) : Prop :=
  Dynamics.IsIrreducibleOrbitClass T V ∧ ∃ x ∈ V, IsDivergentPoint v T x

/-- An orbit class in `Y ⊆ X` is divergent under `T : Y → Y` if it is irreducible and contains a
divergent point. -/
def IsDivergentOrbitClassOn {X : Type*} [Semiring X] (v : AbsoluteValue X ℝ) {Y : Set X}
    (T : Y → Y) (V : Set Y) : Prop :=
  Dynamics.IsIrreducibleOrbitClass T V ∧ ∃ x ∈ V, IsDivergentPointOn v T x

/-- Proposition (`Hydra_Map_Formalism.tex:659-669`): for any map `T : X → X`, the irreducible
orbit classes partition `X`, coincide with the equivalence classes of
`x ~ y ↔ ∃ m n : ℕ, T^[m] x = T^[n] y`, and form a countable collection whenever `X` is
countable. -/
theorem irreducibleOrbitClasses_partition_and_eq_rel {X : Type*} (T : X → X) :
    Setoid.IsPartition {V : Set X | Dynamics.IsIrreducibleOrbitClass T V} ∧
      (∀ V : Set X, Dynamics.IsIrreducibleOrbitClass T V ↔
        ∃ x : X, V = {y : X | ∃ m n : ℕ, T^[m] x = T^[n] y}) ∧
      (Countable X → {V : Set X | Dynamics.IsIrreducibleOrbitClass T V}.Countable) := by
  refine ⟨(Dynamics.irreducibleOrbitClasses_partition T).1, fun V ↦ ?_,
    (Dynamics.irreducibleOrbitClasses_partition T).2⟩
  rw [Dynamics.isIrreducibleOrbitClass_iff_exists_eq]
  exact exists_congr fun x ↦ by
    simp [Set.ext_iff, Dynamics.mem_irreducibleOrbitClass_iff, Dynamics.orbitRel_iff]

/-- An irreducible orbit class is periodic iff every element in it is pre-periodic. -/
theorem isPeriodicOrbitClass_iff_forall_mem_singlePreperiodicSet {X : Type*} {T : X → X}
    {V : Set X} (hV : Dynamics.IsIrreducibleOrbitClass T V) :
    IsPeriodicOrbitClass T V ↔ ∀ x ∈ V, x ∈ Dynamics.singlePreperiodicSet T := by
  obtain ⟨x₀, rfl⟩ := (Dynamics.isIrreducibleOrbitClass_iff_exists_eq T V).mp hV
  constructor
  · rintro ⟨_, Ω, hΩ, hΩV⟩ x hx
    obtain ⟨ω, hωΩ⟩ := hΩ.nonempty
    have hωV : ω ∈ Dynamics.irreducibleOrbitClass T x₀ := hΩV hωΩ
    have hrel : Dynamics.orbitRel T x ω :=
      Dynamics.orbitRel_trans
        (Dynamics.orbitRel_symm ((Dynamics.mem_irreducibleOrbitClass_iff T x₀ x).mp hx))
        ((Dynamics.mem_irreducibleOrbitClass_iff T x₀ ω).mp hωV)
    obtain ⟨m, n, hmn⟩ := (Dynamics.orbitRel_iff T x ω).mp hrel
    rw [Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts]
    refine ⟨m, ?_⟩
    rw [hmn]
    exact hΩ.mem_periodicPts (hΩ.iterate_mem_of_mem hωΩ n)
  · intro hall
    have hx₀ : x₀ ∈ Dynamics.singlePreperiodicSet T :=
      hall x₀ (Dynamics.self_mem_irreducibleOrbitClass T x₀)
    obtain ⟨k, hk⟩ :=
      (Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts T x₀).mp hx₀
    refine ⟨hV, Dynamics.forwardOrbit T (T^[k] x₀),
      Dynamics.isCycle_forwardOrbit_of_mem_periodicPts hk, ?_⟩
    rintro y hy
    obtain ⟨n, rfl⟩ := Dynamics.mem_forwardOrbit_iff.mp hy
    rw [Dynamics.mem_irreducibleOrbitClass_iff, ← Function.iterate_add_apply]
    exact Dynamics.orbitRel_iterate_self T x₀ (n + k)

private lemma exists_divergent_iff_forall {X : Type*} {φ : X → ℝ} {T : X → X} {V : Set X}
    (hV : Dynamics.IsIrreducibleOrbitClass T V) :
    (∃ x ∈ V, Tendsto (fun k ↦ φ (T^[k] x)) atTop atTop) ↔
      ∀ x ∈ V, Tendsto (fun k ↦ φ (T^[k] x)) atTop atTop := by
  obtain ⟨x₀, rfl⟩ := (Dynamics.isIrreducibleOrbitClass_iff_exists_eq T V).mp hV
  refine ⟨fun ⟨x, hx, hdiv⟩ y hy ↦ ?_,
    fun hall ↦ ⟨x₀, Dynamics.self_mem_irreducibleOrbitClass T x₀,
      hall x₀ (Dynamics.self_mem_irreducibleOrbitClass T x₀)⟩⟩
  have hrel : Dynamics.orbitRel T x y :=
    Dynamics.orbitRel_trans
      (Dynamics.orbitRel_symm ((Dynamics.mem_irreducibleOrbitClass_iff T x₀ x).mp hx))
      ((Dynamics.mem_irreducibleOrbitClass_iff T x₀ y).mp hy)
  obtain ⟨m, n, hmn⟩ := (Dynamics.orbitRel_iff T x y).mp hrel
  have hshift : (fun k ↦ φ (T^[k + n] y)) = (fun k ↦ φ (T^[k + m] x)) := funext fun k ↦ by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hmn]
  exact (tendsto_add_atTop_iff_nat n).mp (hshift ▸ hdiv.comp (tendsto_add_atTop_nat m))

private lemma not_preperiodic_and_divergent {X : Type*} {φ : X → ℝ} {T : X → X} {x : X}
    (hpre : x ∈ Dynamics.singlePreperiodicSet T)
    (hdiv : Tendsto (fun k ↦ φ (T^[k] x)) atTop atTop) : False := by
  obtain ⟨m, p, hp, hper⟩ := (Dynamics.mem_singlePreperiodicSet_iff_exists_pos_add T x).mp hpre
  have hper' : ∀ q : ℕ, T^[m + q * p] x = T^[m] x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.add_mul, one_mul, ← add_assoc, add_comm (m + q * p) p,
        Function.iterate_add_apply, ih, ← Function.iterate_add_apply, hper]
  have hsub := hdiv.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ by nlinarith⟩ :
    Tendsto (fun q : ℕ ↦ m + q * p) atTop atTop)
  simp only [Function.comp_def, hper'] at hsub
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hsub) (φ (T^[m] x) + 1)
  linarith [hN N le_rfl]

/-! #### Counterexample on `RatFunc ℚ` Without Properness -/

/-- The non-archimedean infinity (degree) absolute value `f ↦ 2 ^ intDegree f` on `RatFunc ℚ`. -/
noncomputable def ratFuncInftyAbv : AbsoluteValue (RatFunc ℚ) ℝ where
  toFun f := by classical exact if f = 0 then 0 else (2 : ℝ) ^ f.intDegree
  map_mul' f g := by
    classical
    by_cases hf : f = 0
    · simp [hf]
    · by_cases hg : g = 0
      · simp [hg]
      · simp [hf, hg, mul_ne_zero hf hg, RatFunc.intDegree_mul hf hg,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  nonneg' f := by classical split_ifs <;> [exact le_rfl; exact zpow_nonneg (by norm_num) _]
  eq_zero' f := by
    classical
    split_ifs with hf
    · simp [hf]
    · exact ⟨fun h ↦ (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0) h).elim, fun h ↦ (hf h).elim⟩
  add_le' f g := by
    classical
    by_cases hf : f = 0
    · simp [hf]
    · by_cases hg : g = 0
      · simp [hg]
      · by_cases hfg : f + g = 0
        · simp only [hfg, hf, hg, ↓reduceIte]
          exact add_nonneg (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)
        · simp only [hfg, hf, hg, ↓reduceIte]
          have hle : (2 : ℝ) ^ (f + g).intDegree ≤
              max ((2 : ℝ) ^ f.intDegree) ((2 : ℝ) ^ g.intDegree) := by
            rcases le_max_iff.mp (RatFunc.intDegree_add_le hfg) with h1 | h2
            · exact le_max_of_le_left (zpow_le_zpow_right₀ (by norm_num) h1)
            · exact le_max_of_le_right (zpow_le_zpow_right₀ (by norm_num) h2)
          exact hle.trans (max_le
            (le_add_of_nonneg_right (zpow_nonneg (by norm_num) _))
            (le_add_of_nonneg_left (zpow_nonneg (by norm_num) _)))

/-- Every nonzero constant rational function has infinity absolute value `1`. -/
theorem ratFuncInftyAbv_C {q : ℚ} (hq : q ≠ 0) : ratFuncInftyAbv (RatFunc.C q) = 1 := by
  classical
  have hC : RatFunc.C q ≠ 0 := by simpa using hq
  change (if RatFunc.C q = 0 then 0 else (2 : ℝ) ^ (RatFunc.C q).intDegree) = 1
  split_ifs with h
  · exact (hC h).elim
  · rw [RatFunc.intDegree_C, zpow_zero]

/-- The set of constant rational functions `ℚ ⊆ RatFunc ℚ`. -/
noncomputable def ratFuncConstSet : Set (RatFunc ℚ) := Set.range (RatFunc.C : ℚ → RatFunc ℚ)

/-- `ratFuncConstSet` is uniformly discrete in `RatFunc ℚ` with separation `δ = 1`. -/
theorem ratFuncConstSet_uniformlyDiscrete :
    ∀ x ∈ ratFuncConstSet, ∀ y ∈ ratFuncConstSet, x ≠ y → 1 ≤ ratFuncInftyAbv (x - y) := by
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
  rw [← map_sub, ratFuncInftyAbv_C (sub_ne_zero.mpr fun h ↦ hne (congr_arg RatFunc.C h))]

/-- Translation `C q ↦ C (q + 1)` on `ratFuncConstSet`. -/
noncomputable def ratFuncShiftMap (y : ratFuncConstSet) : ratFuncConstSet :=
  ⟨y.1 + 1, by obtain ⟨q, hq⟩ := y.2; exact ⟨q + 1, by rw [map_add, map_one, hq]⟩⟩

/-- Counterexample showing uniform discreteness in an arbitrary valued field does not force every
irreducible orbit class to be periodic or divergent. -/
theorem orbitClass_classification_false_without_proper :
    (∀ x ∈ ratFuncConstSet, ∀ y ∈ ratFuncConstSet, x ≠ y → 1 ≤ ratFuncInftyAbv (x - y)) ∧
    ∃ (x₀ : ratFuncConstSet) (V : Set ratFuncConstSet),
      Dynamics.IsIrreducibleOrbitClass ratFuncShiftMap V ∧
      ¬ IsPeriodicOrbitClass ratFuncShiftMap V ∧
      ¬ IsDivergentOrbitClassOn ratFuncInftyAbv ratFuncShiftMap V ∧
      x₀ ∉ Dynamics.singlePreperiodicSet ratFuncShiftMap ∧
      ¬ IsDivergentPointOn ratFuncInftyAbv ratFuncShiftMap x₀ := by
  refine ⟨ratFuncConstSet_uniformlyDiscrete, ?_⟩
  let x₀ : ratFuncConstSet := ⟨0, ⟨0, map_zero _⟩⟩
  let V : Set ratFuncConstSet := Dynamics.irreducibleOrbitClass ratFuncShiftMap x₀
  refine ⟨x₀, V, ?_⟩
  have hiter : ∀ k : ℕ, (ratFuncShiftMap^[k] x₀).1 = RatFunc.C (k : ℚ) := fun k ↦ by
    induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (ratFuncShiftMap^[k] x₀).1 + 1 = RatFunc.C ((k + 1 : ℕ) : ℚ)
      rw [ih, Nat.cast_add, Nat.cast_one, map_add, map_one]
  have hnot_pre : x₀ ∉ Dynamics.singlePreperiodicSet ratFuncShiftMap := by
    rw [Dynamics.mem_singlePreperiodicSet_iff]
    rintro ⟨m, n, hlt, heq⟩
    have hval := congr_arg Subtype.val heq
    rw [hiter m, hiter n] at hval
    exact hlt.ne (Nat.cast_injective (RatFunc.C_injective hval))
  have hnot_div : ¬ IsDivergentPointOn ratFuncInftyAbv ratFuncShiftMap x₀ := fun hdiv ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hdiv) 2
    have h1 := hN (N + 1) (Nat.le_succ N)
    simp only [hiter (N + 1)] at h1
    rw [ratFuncInftyAbv_C (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))] at h1
    norm_num at h1
  have hV_irr : Dynamics.IsIrreducibleOrbitClass ratFuncShiftMap V :=
    (Dynamics.isIrreducibleOrbitClass_iff_exists_eq ratFuncShiftMap V).mpr ⟨x₀, rfl⟩
  have hx₀V : x₀ ∈ V := Dynamics.self_mem_irreducibleOrbitClass ratFuncShiftMap x₀
  exact ⟨hV_irr,
    fun hper ↦ hnot_pre
      ((isPeriodicOrbitClass_iff_forall_mem_singlePreperiodicSet hV_irr).mp hper x₀ hx₀V),
    fun ⟨_, h⟩ ↦ hnot_div
      ((exists_divergent_iff_forall (φ := fun y : ratFuncConstSet ↦ ratFuncInftyAbv y.1)
        hV_irr).mp h x₀ hx₀V),
    hnot_pre, hnot_div⟩

/-! #### Repaired Classification of Dynamics -/

/-- Sharp repaired classification on `Y ⊆ X` for a valued field `(X, v)`: if every bounded subset
`{y ∈ Y | v y ≤ R}` is finite, then for any `T : Y → Y`, every irreducible orbit class is periodic
or divergent (and not both), and every point is pre-periodic or divergent. -/
theorem orbitClass_classification_of_finite_sublevel {X : Type*} [Field X]
    (v : AbsoluteValue X ℝ) (Y : Set X)
    (hfin : ∀ R : ℝ, {y ∈ Y | v y ≤ R}.Finite) (T : Y → Y) :
    (∀ x : Y, x ∈ Dynamics.singlePreperiodicSet T ∨ IsDivergentPointOn v T x) ∧
    (∀ V : Set Y, Dynamics.IsIrreducibleOrbitClass T V →
      (IsPeriodicOrbitClass T V ∨ IsDivergentOrbitClassOn v T V) ∧
        ¬ (IsPeriodicOrbitClass T V ∧ IsDivergentOrbitClassOn v T V)) := by
  have hfin' : ∀ R : ℝ, {y : Y | v y.1 ≤ R}.Finite :=
    fun R ↦ ((hfin R).preimage Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.2, hy⟩
  have hpt : ∀ x : Y, x ∈ Dynamics.singlePreperiodicSet T ∨ IsDivergentPointOn v T x := fun x ↦ by
    by_cases hpre : x ∈ Dynamics.singlePreperiodicSet T
    · exact Or.inl hpre
    · right
      have hinj : Function.Injective (fun k : ℕ ↦ T^[k] x) := fun m n hmn ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpre ((Dynamics.mem_singlePreperiodicSet_iff T x).mpr ⟨m, n, hlt, hmn⟩)
        · exact hpre ((Dynamics.mem_singlePreperiodicSet_iff T x).mpr ⟨n, m, hgt, hmn.symm⟩)
      change Tendsto (fun k : ℕ ↦ v (T^[k] x).1) atTop atTop
      rw [tendsto_atTop_atTop]
      intro R
      have hSfin : {k : ℕ | v (T^[k] x).1 ≤ R}.Finite := (hfin' R).preimage hinj.injOn
      refine ⟨hSfin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
      by_contra hlt
      have hle : k ≤ hSfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hSfin.mem_toFinset.mpr (le_of_not_ge hlt))
      omega
  refine ⟨hpt, fun V hV ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := (Dynamics.isIrreducibleOrbitClass_iff_exists_eq T V).mp hV
  have hx₀ : x₀ ∈ Dynamics.irreducibleOrbitClass T x₀ :=
    Dynamics.self_mem_irreducibleOrbitClass T x₀
  refine ⟨?_, fun ⟨hper, _, hdiv⟩ ↦ not_preperiodic_and_divergent (φ := fun y : Y ↦ v y.1)
    ((isPeriodicOrbitClass_iff_forall_mem_singlePreperiodicSet hV).mp hper x₀ hx₀)
    ((exists_divergent_iff_forall (φ := fun y : Y ↦ v y.1) hV).mp hdiv x₀ hx₀)⟩
  rcases hpt x₀ with hpre | hdiv
  · left
    rw [isPeriodicOrbitClass_iff_forall_mem_singlePreperiodicSet hV]
    intro y hy
    have hrel : Dynamics.orbitRel T y x₀ :=
      Dynamics.orbitRel_symm ((Dynamics.mem_irreducibleOrbitClass_iff T x₀ y).mp hy)
    obtain ⟨m, n, hmn⟩ := (Dynamics.orbitRel_iff T y x₀).mp hrel
    have hiter_pre : ∀ k : ℕ, ∀ z : Y,
        T^[k] z ∈ Dynamics.singlePreperiodicSet T ↔ z ∈ Dynamics.singlePreperiodicSet T :=
      fun k ↦ by
        induction k with
        | zero => intro z; simp
        | succ k ih =>
          intro z
          rw [Function.iterate_succ_apply, ih, Dynamics.mem_singlePreperiodicSet_apply_iff]
    exact (hiter_pre m y).mp (hmn ▸ (hiter_pre n x₀).mpr hpre)
  · exact Or.inr ⟨hV, x₀, hx₀, hdiv⟩

/-- In a proper normed field (covering `ℝ`, `ℂ`, `ℚ_[p]`, and all local fields), every uniformly
discrete subset has finite intersection with every closed ball `{y | ‖y‖ ≤ R}`. -/
theorem finite_sublevel_of_uniformlyDiscrete_properSpace {X : Type*} [NormedField X]
    [ProperSpace X] {Y : Set X}
    (hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ ‖x - y‖) (R : ℝ) :
    {y ∈ Y | ‖y‖ ≤ R}.Finite := by
  obtain ⟨δ, hδ, hsep⟩ := hdisc
  by_contra hinf
  have : Infinite {y ∈ Y | ‖y‖ ≤ R} := Set.Infinite.to_subtype hinf
  let f : ℕ → X := fun n ↦ (Infinite.natEmbedding {y ∈ Y | ‖y‖ ≤ R} n).1
  have hf_mem : ∀ n, f n ∈ {y ∈ Y | ‖y‖ ≤ R} :=
    fun n ↦ (Infinite.natEmbedding {y ∈ Y | ‖y‖ ≤ R} n).2
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (Infinite.natEmbedding {y ∈ Y | ‖y‖ ≤ R}).injective
  obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : X) R).tendsto_subseq
    (fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using (hf_mem n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq δ hδ
  have hlt : dist (f (φ N)) (f (φ (N + 1))) < δ := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge : δ ≤ dist (f (φ N)) (f (φ (N + 1))) := by
    rw [dist_eq_norm]
    exact hsep _ (hf_mem (φ N)).1 _ (hf_mem (φ (N + 1))).1
      (hf_inj.ne (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))))
  linarith

/-- Repaired classification on uniformly discrete subsets of proper normed fields (`ℝ`, `ℂ`,
`ℚ_[p]`, and all local fields). -/
theorem orbitClass_classification_of_properSpace {X : Type*} [NormedField X] [ProperSpace X]
    (Y : Set X) (hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ ‖x - y‖) (T : Y → Y) :
    (∀ x : Y, x ∈ Dynamics.singlePreperiodicSet T ∨
      IsDivergentPointOn (NormedField.toAbsoluteValue X) T x) ∧
    (∀ V : Set Y, Dynamics.IsIrreducibleOrbitClass T V →
      (IsPeriodicOrbitClass T V ∨
        IsDivergentOrbitClassOn (NormedField.toAbsoluteValue X) T V) ∧
        ¬ (IsPeriodicOrbitClass T V ∧
          IsDivergentOrbitClassOn (NormedField.toAbsoluteValue X) T V)) :=
  orbitClass_classification_of_finite_sublevel (NormedField.toAbsoluteValue X) Y
    (finite_sublevel_of_uniformlyDiscrete_properSpace hdisc) T

/-- The standard archimedean absolute value `q ↦ |(q : ℝ)|` on `ℚ`. -/
def ratArchAbv : AbsoluteValue ℚ ℝ where
  toFun q := |(q : ℝ)|
  map_mul' p q := by simp [abs_mul]
  nonneg' _ := abs_nonneg _
  eq_zero' _ := by simp
  add_le' p q := by simpa using abs_add_le (p : ℝ) (q : ℝ)

/-- Every uniformly discrete subset of `ℚ` has finite bounded subsets. -/
theorem finite_sublevel_of_uniformlyDiscrete_rat {Y : Set ℚ}
    (hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ ratArchAbv (x - y)) (R : ℝ) :
    {y ∈ Y | ratArchAbv y ≤ R}.Finite := by
  obtain ⟨δ, hδ, hsep⟩ := hdisc
  have hdiscR : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ((↑) : ℚ → ℝ) '' Y, ∀ y ∈ ((↑) : ℚ → ℝ) '' Y,
      x ≠ y → δ ≤ ‖x - y‖ := ⟨δ, hδ, by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    simpa [Real.norm_eq_abs, ratArchAbv] using
      hsep x hx y hy fun h ↦ hne (congr_arg (Rat.cast (K := ℝ)) h)⟩
  have hsub : ((↑) : ℚ → ℝ) '' {y ∈ Y | ratArchAbv y ≤ R} ⊆
      {z ∈ ((↑) : ℚ → ℝ) '' Y | ‖z‖ ≤ R} := by
    rintro _ ⟨y, ⟨hy, hle⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rw [Real.norm_eq_abs]; exact hle⟩
  exact Set.Finite.of_finite_image
    ((finite_sublevel_of_uniformlyDiscrete_properSpace (X := ℝ) hdiscR R).subset hsub)
    Rat.cast_injective.injOn

/-- Repaired classification on uniformly discrete subsets of `ℚ` with the standard archimedean
absolute value. -/
theorem orbitClass_classification_of_rat (Y : Set ℚ)
    (hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ ratArchAbv (x - y)) (T : Y → Y) :
    (∀ x : Y, x ∈ Dynamics.singlePreperiodicSet T ∨ IsDivergentPointOn ratArchAbv T x) ∧
    (∀ V : Set Y, Dynamics.IsIrreducibleOrbitClass T V →
      (IsPeriodicOrbitClass T V ∨ IsDivergentOrbitClassOn ratArchAbv T V) ∧
        ¬ (IsPeriodicOrbitClass T V ∧ IsDivergentOrbitClassOn ratArchAbv T V)) :=
  orbitClass_classification_of_finite_sublevel ratArchAbv Y
    (finite_sublevel_of_uniformlyDiscrete_rat hdisc) T

end DynamicalSystems

end Papers.arxiv_2601_17030
