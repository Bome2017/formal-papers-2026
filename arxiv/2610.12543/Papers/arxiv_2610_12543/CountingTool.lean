module

/-
Source paper attribution (adapted work):
  Title: "On m-fullness in number fields"
  Authors: Michiel Horikx, Marta Pieropan
  Source: arXiv:2610.12543v1, https://arxiv.org/abs/2610.12543v1
  Copyright © 2026 Michiel Horikx, Marta Pieropan.
  License: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
    no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.BatemanGrosswald
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial

/-!
# Ideal-Level Bateman–Grosswald Counting Tool over Number Fields

For a number field $K$ with ring of integers $\mathcal{O}_K$, an arithmetic function
$a : (\mathrm{Ideal}(\mathcal{O}_K))^0 \to \mathbb{C}$ on the nonzero integral ideals defines a
convergent Dirichlet series when $\sum_{I \ne 0} a(I) N(I)^{-s}$ converges on some closed right
half-plane $\mathrm{Re}(s) \ge C$ ($C > 0$). Regrouping ideals by their absolute norm
$n = N(I)$ reduces ideal Dirichlet series and summatory functions over $N(I) \le x$ to classical
arithmetic functions on $\mathbb{N}$ via `TauCeti.normCoeff`, transferring the Bateman–Grosswald
power-log convolution asymptotic to multiplicative decompositions of ideal Dirichlet series. All
results are proved under standard Lean axioms.

## Main declarations

- `NumberField.DefinesConvergentDirichletSeries`: existence of $C > 0$ such that
  $\sum_{I \ne 0} a(I) N(I)^{-s}$ is summable for all $\mathrm{Re}(s) \ge C$, with API lemmas
  `definesConvergentDirichletSeries_def`, `definesConvergentDirichletSeries_iff`,
  `definesConvergentDirichletSeries_iff_idealTerm`, `definesConvergentDirichletSeries_of_summable`,
  algebraic closure (`definesConvergentDirichletSeries_zero`,
  `definesConvergentDirichletSeries_add`, `definesConvergentDirichletSeries_neg`,
  `definesConvergentDirichletSeries_sub`, `definesConvergentDirichletSeries_smul`,
  `definesConvergentDirichletSeries_sum`), boundedness criterion
  `definesConvergentDirichletSeries_of_bounded`, and summatory-bound criterion
  `definesConvergentDirichletSeries_of_sum_idealsLE_norm_isBigO`.
- `NumberField.sum_idealsLE_eq_sum_Icc_normCoeff`,
  `NumberField.sum_Icc_norm_normCoeff_le_sum_idealsLE`,
  `NumberField.LSeriesSummable_normCoeff_of_summable`,
  `NumberField.tsum_ideal_div_cpow_eq_LSeries_normCoeff`: finite and infinite norm-regrouping
  identities and fibrewise norm inequality.
- `NumberField.idealBatemanGrosswaldCoeff`: ideal-level leading coefficient $\gamma_i$, guarded
  against totalized infinite sums by `summable_ideal_div_cpow_of_sum_idealsLE_norm_isBigO` and
  identified with `ArithmeticFunction.batemanGrosswaldCoeff (TauCeti.normCoeff K b)` in
  `idealBatemanGrosswaldCoeff_eq_batemanGrosswaldCoeff`.
- `NumberField.isBigO_sum_idealsLE_sub_batemanGrosswald_fintype`,
  `NumberField.isBigO_sum_idealsLE_sub_batemanGrosswald`: general finite-index and `Fin (r + 1)`
  ideal-level Bateman–Grosswald transfer theorems.
- `NumberField.summable_ideal_real_div_rpow_of_sum_idealsLE_isBigO`,
  `NumberField.isBigO_sum_idealsLE_real_sub_batemanGrosswald`,
  `NumberField.isBigO_sum_idealsLE_real_sub_of_lt`: single-main-term real-valued corollaries for
  nonnegative multipliers $b$.
- `NumberField.idealBatemanGrosswaldCoeff_indicator_one`,
  `NumberField.isBigO_sum_idealsLE_rat_one_sub`: concrete non-vacuity check on $K = \mathbb{Q}$.

## Source correspondence

Formalizes Section 2 (`\label{sec:counting_tool}`) of Michiel Horikx and Marta Pieropan,
*On `m`-fullness in number fields*, `arXiv:2610.12543v1`:
- Section 2, opening definition: `DefinesConvergentDirichletSeries`,
  `definesConvergentDirichletSeries_def`, `definesConvergentDirichletSeries_iff`,
  `definesConvergentDirichletSeries_iff_idealTerm`, `definesConvergentDirichletSeries_of_bounded`,
  `definesConvergentDirichletSeries_of_sum_idealsLE_norm_isBigO`.
- `\label{prop:bateman-grosswald}` and `\label{eq:product}`: `sum_idealsLE_eq_sum_Icc_normCoeff`,
  `sum_Icc_norm_normCoeff_le_sum_idealsLE`, `LSeriesSummable_normCoeff_of_summable`,
  `tsum_ideal_div_cpow_eq_LSeries_normCoeff`, `idealBatemanGrosswaldCoeff`,
  `summable_ideal_div_cpow_of_sum_idealsLE_norm_isBigO`,
  `idealBatemanGrosswaldCoeff_eq_batemanGrosswaldCoeff`,
  `isBigO_sum_idealsLE_sub_batemanGrosswald_fintype`, `isBigO_sum_idealsLE_sub_batemanGrosswald`,
  `isBigO_sum_idealsLE_real_sub_batemanGrosswald`, `isBigO_sum_idealsLE_real_sub_of_lt`.
-/

@[expose] public section

open Asymptotics Filter NumberField
open scoped nonZeroDivisors NumberField Topology

namespace Papers.arxiv_2610_12543

/-! ### 1. Convergent Ideal Dirichlet Series and Norm Regrouping -/

/-- An ideal arithmetic function $a : (\mathrm{Ideal}(\mathcal{O}_K))^0 \to \mathbb{C}$ defines a
convergent Dirichlet series when there exists a constant $C > 0$ such that
$\sum_{I \ne 0} a(I) N(I)^{-s}$ is summable for all $s \in \mathbb{C}$ with
$\mathrm{Re}(s) \ge C$. -/
def DefinesConvergentDirichletSeries (K : Type*) [Field K] [NumberField K]
    (a : (Ideal (𝓞 K))⁰ → ℂ) : Prop :=
  ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
    Summable (fun I : (Ideal (𝓞 K))⁰ ↦ a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)

/-- Definitional unfolding of `NumberField.DefinesConvergentDirichletSeries`. -/
theorem definesConvergentDirichletSeries_def (K : Type*) [Field K] [NumberField K]
    (a : (Ideal (𝓞 K))⁰ → ℂ) :
    DefinesConvergentDirichletSeries K a ↔
      ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
        Summable (fun I : (Ideal (𝓞 K))⁰ ↦ a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) :=
  Iff.rfl

@[simp, grind =]
theorem definesConvergentDirichletSeries_iff {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} :
    DefinesConvergentDirichletSeries K a ↔
      ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
        Summable (fun I : (Ideal (𝓞 K))⁰ ↦ a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) :=
  Iff.rfl

/-- Summability of $I \mapsto a(I) / N(I)^s$ is equivalent to summability of
`TauCeti.idealTerm K a s`. -/
theorem summable_ideal_div_cpow_iff_idealTerm {K : Type*} [Field K] [NumberField K]
    (a : (Ideal (𝓞 K))⁰ → ℂ) (s : ℂ) :
    (Summable fun I : (Ideal (𝓞 K))⁰ ↦
        a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) ↔
      Summable (TauCeti.idealTerm K a s) :=
  (congrArg Summable (funext fun I ↦ (TauCeti.idealTerm_def K a s I).symm)).to_iff

/-- Characterization of `DefinesConvergentDirichletSeries` in terms of `TauCeti.idealTerm`. -/
theorem definesConvergentDirichletSeries_iff_idealTerm {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} :
    DefinesConvergentDirichletSeries K a ↔
      ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re → Summable (TauCeti.idealTerm K a s) := by
  simp only [definesConvergentDirichletSeries_iff, summable_ideal_div_cpow_iff_idealTerm]

/-- If $\sum_{I \ne 0} a(I) N(I)^{-s_0}$ is summable at a single point $s_0 \in \mathbb{C}$, then
$a$ defines a convergent Dirichlet series on $\mathrm{Re}(s) \ge \max(\mathrm{Re}(s_0), 1)$. -/
theorem definesConvergentDirichletSeries_of_summable {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} {s₀ : ℂ}
    (h : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s₀) :
    DefinesConvergentDirichletSeries K a := by
  rw [definesConvergentDirichletSeries_iff_idealTerm]
  rw [summable_ideal_div_cpow_iff_idealTerm] at h
  refine ⟨max s₀.re 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
  exact TauCeti.summable_idealTerm_of_re_le_re K ((le_max_left _ _).trans hs) h

/-- The identically zero ideal arithmetic function defines a convergent Dirichlet series. -/
theorem definesConvergentDirichletSeries_zero (K : Type*) [Field K] [NumberField K] :
    DefinesConvergentDirichletSeries K 0 := by
  refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
  simp

/-- Pointwise sums of functions defining convergent ideal Dirichlet series define convergent ideal
Dirichlet series. -/
theorem definesConvergentDirichletSeries_add {K : Type*} [Field K] [NumberField K]
    {a b : (Ideal (𝓞 K))⁰ → ℂ}
    (ha : DefinesConvergentDirichletSeries K a)
    (hb : DefinesConvergentDirichletSeries K b) :
    DefinesConvergentDirichletSeries K (a + b) := by
  obtain ⟨C₁, hC₁, ha₁⟩ := ha
  obtain ⟨C₂, hC₂, hb₂⟩ := hb
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun s hs ↦ ?_⟩
  refine ((ha₁ s ((le_max_left _ _).trans hs)).add
    (hb₂ s ((le_max_right _ _).trans hs))).congr fun I ↦ ?_
  rw [Pi.add_apply, add_div]

/-- Pointwise negation preserves `DefinesConvergentDirichletSeries`. -/
theorem definesConvergentDirichletSeries_neg {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} (ha : DefinesConvergentDirichletSeries K a) :
    DefinesConvergentDirichletSeries K (-a) := by
  obtain ⟨C, hC, haC⟩ := ha
  refine ⟨C, hC, fun s hs ↦ (haC s hs).neg.congr fun I ↦ ?_⟩
  rw [Pi.neg_apply, neg_div]

/-- Pointwise differences of functions defining convergent ideal Dirichlet series define convergent
ideal Dirichlet series. -/
theorem definesConvergentDirichletSeries_sub {K : Type*} [Field K] [NumberField K]
    {a b : (Ideal (𝓞 K))⁰ → ℂ}
    (ha : DefinesConvergentDirichletSeries K a)
    (hb : DefinesConvergentDirichletSeries K b) :
    DefinesConvergentDirichletSeries K (a - b) := by
  rw [sub_eq_add_neg]
  exact definesConvergentDirichletSeries_add ha (definesConvergentDirichletSeries_neg hb)

/-- Scalar multiplication by $c \in \mathbb{C}$ preserves `DefinesConvergentDirichletSeries`. -/
theorem definesConvergentDirichletSeries_smul {K : Type*} [Field K] [NumberField K]
    (c : ℂ) {a : (Ideal (𝓞 K))⁰ → ℂ} (ha : DefinesConvergentDirichletSeries K a) :
    DefinesConvergentDirichletSeries K (c • a) := by
  obtain ⟨C, hC, haC⟩ := ha
  refine ⟨C, hC, fun s hs ↦ ((haC s hs).mul_left c).congr fun I ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- Finite sums of functions defining convergent ideal Dirichlet series define convergent ideal
Dirichlet series. -/
theorem definesConvergentDirichletSeries_sum {K : Type*} [Field K] [NumberField K]
    {ι : Type*} (S : Finset ι) {f : ι → (Ideal (𝓞 K))⁰ → ℂ}
    (hf : ∀ i ∈ S, DefinesConvergentDirichletSeries K (f i)) :
    DefinesConvergentDirichletSeries K (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact definesConvergentDirichletSeries_zero K
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact definesConvergentDirichletSeries_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every uniformly bounded ideal arithmetic function ($\lVert a(I) \rVert \le M$ for all nonzero
ideals $I$) defines a convergent Dirichlet series (summable on $\mathrm{Re}(s) \ge 2$). -/
theorem definesConvergentDirichletSeries_of_bounded {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} {M : ℝ} (ha : ∀ I : (Ideal (𝓞 K))⁰, ‖a I‖ ≤ M) :
    DefinesConvergentDirichletSeries K a := by
  rw [definesConvergentDirichletSeries_iff_idealTerm]
  refine ⟨2, zero_lt_two, fun s hs ↦ ?_⟩
  exact TauCeti.summable_idealTerm_of_bounded_of_one_lt_re ha (by linarith)

/-- Regrouping a finite ideal sum by absolute norm: for every real cutoff $x$,
$\sum_{N(I) \le x} a(I) = \sum_{1 \le n \le \lfloor x \rfloor_+} a_n$, where
$a_n = \sum_{N(I) = n} a(I)$ is `TauCeti.normCoeff K a n`. -/
theorem sum_idealsLE_eq_sum_Icc_normCoeff {K : Type*} [Field K] [NumberField K]
    (a : (Ideal (𝓞 K))⁰ → ℂ) (x : ℝ) :
    ∑ I ∈ TauCeti.idealsLE K x, a I = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, TauCeti.normCoeff K a n := by
  rw [← TauCeti.idealSummatory_apply, TauCeti.idealSummatory_eq_sum_Icc_normCoeff]

/-- Triangle inequality across absolute-norm fibres: for every real cutoff $x$,
$\sum_{1 \le n \le \lfloor x \rfloor_+} \lVert b_n \rVert \le
\sum_{N(I) \le x} \lVert b(I) \rVert$, where $b_n$ is `TauCeti.normCoeff K b n`. -/
theorem sum_Icc_norm_normCoeff_le_sum_idealsLE {K : Type*} [Field K] [NumberField K]
    (b : (Ideal (𝓞 K))⁰ → ℂ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖TauCeti.normCoeff K b n‖ ≤
      ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖ := by
  rw [← TauCeti.idealSummatory_apply, TauCeti.idealSummatory_eq_sum_range_normFiber,
    Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
    Finset.sum_insert (by simp), TauCeti.normFiber_zero, Finset.sum_empty, zero_add, zero_add]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [TauCeti.normCoeff_eq_sum_normFiber]
  exact norm_sum_le _ _

/-- If $\sum_{I \ne 0} a(I) N(I)^{-s}$ is summable, then the regrouped `LSeries` of
`TauCeti.normCoeff K a` is summable at $s$. -/
theorem LSeriesSummable_normCoeff_of_summable {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} {s : ℂ}
    (h : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) :
    LSeriesSummable (TauCeti.normCoeff K a) s :=
  TauCeti.LSeriesSummable_normCoeff K ((summable_ideal_div_cpow_iff_idealTerm a s).mp h)

/-- Where $\sum_{I \ne 0} a(I) N(I)^{-s}$ is summable, its value agrees with
`LSeries (TauCeti.normCoeff K a) s`. -/
theorem tsum_ideal_div_cpow_eq_LSeries_normCoeff {K : Type*} [Field K] [NumberField K]
    {a : (Ideal (𝓞 K))⁰ → ℂ} {s : ℂ}
    (h : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) :
    (∑' I : (Ideal (𝓞 K))⁰, a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) =
      LSeries (TauCeti.normCoeff K a) s := by
  have h' : Summable (TauCeti.idealTerm K a s) := (summable_ideal_div_cpow_iff_idealTerm a s).mp h
  rw [TauCeti.LSeries_normCoeff K h']
  exact tsum_congr fun I ↦ (TauCeti.idealTerm_def K a s I).symm

/-! ### 2. Ideal Bateman–Grosswald Leading Coefficient and Convergence Guard -/

/-- The ideal-level Bateman–Grosswald leading coefficient $\gamma_i$: equals
$\alpha_i \sum_{I \ne 0} b(I) N(I)^{-\lambda_i}$ when $\nu < \mathrm{Re}(\lambda_i)$ and $0$
otherwise. -/
noncomputable def idealBatemanGrosswaldCoeff (K : Type*) [Field K] [NumberField K]
    (b : (Ideal (𝓞 K))⁰ → ℂ) (ν : ℝ) (αᵢ lamᵢ : ℂ) : ℂ :=
  if ν < lamᵢ.re then
    αᵢ * ∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ lamᵢ
  else 0

/-- Definitional unfolding of `NumberField.idealBatemanGrosswaldCoeff`. -/
theorem idealBatemanGrosswaldCoeff_def (K : Type*) [Field K] [NumberField K]
    (b : (Ideal (𝓞 K))⁰ → ℂ) (ν : ℝ) (αᵢ lamᵢ : ℂ) :
    idealBatemanGrosswaldCoeff K b ν αᵢ lamᵢ =
      if ν < lamᵢ.re then
        αᵢ * ∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ lamᵢ
      else 0 := rfl

@[simp, grind =]
theorem idealBatemanGrosswaldCoeff_of_lt {K : Type*} [Field K] [NumberField K]
    (b : (Ideal (𝓞 K))⁰ → ℂ) {ν : ℝ} (αᵢ : ℂ) {lamᵢ : ℂ} (h : ν < lamᵢ.re) :
    idealBatemanGrosswaldCoeff K b ν αᵢ lamᵢ =
      αᵢ * ∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ lamᵢ :=
  ite_eq_left h

@[simp, grind =]
theorem idealBatemanGrosswaldCoeff_of_le {K : Type*} [Field K] [NumberField K]
    (b : (Ideal (𝓞 K))⁰ → ℂ) {ν : ℝ} (αᵢ : ℂ) {lamᵢ : ℂ} (h : lamᵢ.re ≤ ν) :
    idealBatemanGrosswaldCoeff K b ν αᵢ lamᵢ = 0 :=
  ite_eq_right (not_lt.mpr h)

@[simp]
theorem idealBatemanGrosswaldCoeff_zero_left {K : Type*} [Field K] [NumberField K]
    (b : (Ideal (𝓞 K))⁰ → ℂ) (ν : ℝ) (lamᵢ : ℂ) :
    idealBatemanGrosswaldCoeff K b ν 0 lamᵢ = 0 := by
  simp [idealBatemanGrosswaldCoeff_def]

/-- **Convergence guard for ideal Dirichlet series from summatory norm bounds**: if
$\sum_{N(I) \le x} \lVert b(I) \rVert = O(x^\nu)$ as $x \to +\infty$ with $\nu \ge 0$, then
$\sum_{I \ne 0} b(I) N(I)^{-s}$ is summable at every $s \in \mathbb{C}$ with
$\nu < \mathrm{Re}(s)$. -/
theorem summable_ideal_div_cpow_of_sum_idealsLE_norm_isBigO
    {K : Type*} [Field K] [NumberField K] {b : (Ideal (𝓞 K))⁰ → ℂ} {ν : ℝ} {s : ℂ}
    (hν : 0 ≤ ν)
    (hb : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖) =O[Filter.atTop] fun x : ℝ ↦ x ^ ν)
    (hs : ν < s.re) :
    Summable fun I : (Ideal (𝓞 K))⁰ ↦ b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s := by
  open scoped ComplexOrder in
  let bAbs : (Ideal (𝓞 K))⁰ → ℂ := fun I ↦ (‖b I‖ : ℂ)
  have hbAbs_nn : ∀ I : (Ideal (𝓞 K))⁰, 0 ≤ bAbs I := fun I ↦ by
    dsimp only [bAbs]
    exact_mod_cast norm_nonneg (b I)
  have hsum_eq (x : ℝ) :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖TauCeti.normCoeff K bAbs n‖ =
        ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖ := by
    rw [← TauCeti.idealSummatory_apply, TauCeti.idealSummatory_eq_sum_range_normFiber,
      Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
      Finset.sum_insert (by simp), TauCeti.normFiber_zero, Finset.sum_empty, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.norm_normCoeff_eq_sum_norm_of_nonneg K bAbs hbAbs_nn n]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp [bAbs]
  have hbAbs_O :
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖TauCeti.normCoeff K bAbs n‖) =O[Filter.atTop]
        fun x : ℝ ↦ x ^ ν :=
    hb.congr' (Eventually.of_forall fun x ↦ (hsum_eq x).symm) EventuallyEq.rfl
  have hL : LSeriesSummable (TauCeti.normCoeff K bAbs) s :=
    LSeriesSummable_of_sum_Icc_norm_isBigO hbAbs_O hν hs
  have hTermAbs : Summable (TauCeti.idealTerm K bAbs s) :=
    TauCeti.summable_idealTerm_of_nonneg K bAbs hbAbs_nn hL
  rw [summable_ideal_div_cpow_iff_idealTerm, ← summable_norm_iff]
  refine hTermAbs.norm.congr fun I ↦ ?_
  simp [TauCeti.norm_idealTerm, bAbs]

/-- Any ideal arithmetic function satisfying a power bound
$\sum_{N(I) \le x} \lVert a(I) \rVert = O(x^\nu)$ as $x \to +\infty$ defines a convergent
Dirichlet series. -/
theorem definesConvergentDirichletSeries_of_sum_idealsLE_norm_isBigO
    {K : Type*} [Field K] [NumberField K] {a : (Ideal (𝓞 K))⁰ → ℂ} {ν : ℝ}
    (ha : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖a I‖) =O[Filter.atTop] fun x : ℝ ↦ x ^ ν) :
    DefinesConvergentDirichletSeries K a := by
  have hrpow : (fun x : ℝ ↦ x ^ ν) =O[Filter.atTop] fun x : ℝ ↦ x ^ max ν 0 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_exponent_le hx (le_max_left ν 0)
  have hs : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (((max ν 0 + 1 : ℝ) : ℂ)) :=
    summable_ideal_div_cpow_of_sum_idealsLE_norm_isBigO (le_max_right ν 0) (ha.trans hrpow)
      (by simp)
  exact definesConvergentDirichletSeries_of_summable hs

/-- Under $\sum_{N(I) \le x} \lVert b(I) \rVert = O(x^\nu)$ with $\nu \ge 0$, the ideal-level
Bateman–Grosswald leading coefficient agrees at every exponent $s \in \mathbb{C}$ with the
arithmetic-function Bateman–Grosswald coefficient of `TauCeti.normCoeff K b`. -/
theorem idealBatemanGrosswaldCoeff_eq_batemanGrosswaldCoeff
    {K : Type*} [Field K] [NumberField K] {b : (Ideal (𝓞 K))⁰ → ℂ} {ν : ℝ}
    (hν : 0 ≤ ν)
    (hb : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖) =O[Filter.atTop] fun x : ℝ ↦ x ^ ν)
    (αᵢ s : ℂ) :
    idealBatemanGrosswaldCoeff K b ν αᵢ s =
      ArithmeticFunction.batemanGrosswaldCoeff (TauCeti.normCoeff K b) ν αᵢ s := by
  rcases lt_or_ge ν s.re with hlt | hle
  · rw [idealBatemanGrosswaldCoeff_of_lt _ _ hlt,
      ArithmeticFunction.batemanGrosswaldCoeff_of_lt _ _ hlt,
      tsum_ideal_div_cpow_eq_LSeries_normCoeff
        (summable_ideal_div_cpow_of_sum_idealsLE_norm_isBigO hν hb hlt)]
  · rw [idealBatemanGrosswaldCoeff_of_le _ _ hle,
      ArithmeticFunction.batemanGrosswaldCoeff_of_le _ _ hle]

/-! ### 3. Ideal-Level Bateman–Grosswald Asymptotic Transfer -/

/-- **Ideal-level Bateman–Grosswald convolution transfer (general finite index set)**: if
$a, b, c : (\mathrm{Ideal}(\mathcal{O}_K))^0 \to \mathbb{C}$ define convergent ideal Dirichlet
series whose product satisfies $(\sum a(I) N(I)^{-s})(\sum b(I) N(I)^{-s}) = \sum c(I) N(I)^{-s}$
for $\mathrm{Re}(s) \ge C$, and if
$\sum_{N(I) \le x} a(I) - \sum_{i \in \iota} \alpha_i x^{\lambda_i} =
O\bigl(x^{\lambda_{\mathrm{err}}} (\log(x + 1))^\mu\bigr)$ and
$\sum_{N(I) \le x} \lVert b(I) \rVert = O(x^\nu)$ with $\lambda_{\mathrm{err}}, \mu, \nu \ge 0$,
then $\sum_{N(I) \le x} c(I) - \sum_{i \in \iota} \gamma_i x^{\lambda_i} =
O\bigl(x^{\max(\lambda_{\mathrm{err}}, \nu)} (\log(x + 1))^{\mu'}\bigr)$. -/
theorem isBigO_sum_idealsLE_sub_batemanGrosswald_fintype
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    {a b c : (Ideal (𝓞 K))⁰ → ℂ}
    (ha : DefinesConvergentDirichletSeries K a)
    (hb : DefinesConvergentDirichletSeries K b)
    (hc : DefinesConvergentDirichletSeries K c)
    (hmul : ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
      (∑' I : (Ideal (𝓞 K))⁰, a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
        (∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) =
      ∑' I : (Ideal (𝓞 K))⁰, c I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
    (α lam : ι → ℂ) {lamErr μ ν : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (ha_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, a I) -
        ∑ i : ι, α i * (x : ℂ) ^ (lam i)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ))
    (hb_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ν)) :
    (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, c I) -
        ∑ i : ι,
          idealBatemanGrosswaldCoeff K b ν (α i) (lam i) * (x : ℂ) ^ (lam i)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ max lamErr ν *
        Real.log (x + 1) ^ ArithmeticFunction.batemanGrosswaldLogExp lam lamErr μ ν) := by
  obtain ⟨Ca, -, haC⟩ := ha
  obtain ⟨Cb, -, hbC⟩ := hb
  obtain ⟨Cc, -, hcC⟩ := hc
  obtain ⟨Cm, -, hmC⟩ := hmul
  have hmul_L : ∃ C : ℝ, ∀ s : ℂ, C ≤ s.re →
      LSeriesSummable ⇑(TauCeti.normCoeff K a) s ∧
        LSeriesSummable ⇑(TauCeti.normCoeff K b) s ∧
        LSeriesSummable ⇑(TauCeti.normCoeff K c) s ∧
        LSeries ⇑(TauCeti.normCoeff K a) s * LSeries ⇑(TauCeti.normCoeff K b) s =
          LSeries ⇑(TauCeti.normCoeff K c) s := by
    refine ⟨max (max Ca Cb) (max Cc Cm), fun s hs ↦ ?_⟩
    have hsa : Summable fun I : (Ideal (𝓞 K))⁰ ↦
        a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
      haC s (((le_max_left Ca Cb).trans (le_max_left _ _)).trans hs)
    have hsb : Summable fun I : (Ideal (𝓞 K))⁰ ↦
        b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
      hbC s (((le_max_right Ca Cb).trans (le_max_left _ _)).trans hs)
    have hsc : Summable fun I : (Ideal (𝓞 K))⁰ ↦
        c I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
      hcC s (((le_max_left Cc Cm).trans (le_max_right _ _)).trans hs)
    refine ⟨LSeriesSummable_normCoeff_of_summable hsa,
      LSeriesSummable_normCoeff_of_summable hsb,
      LSeriesSummable_normCoeff_of_summable hsc, ?_⟩
    rw [← tsum_ideal_div_cpow_eq_LSeries_normCoeff hsa,
      ← tsum_ideal_div_cpow_eq_LSeries_normCoeff hsb,
      ← tsum_ideal_div_cpow_eq_LSeries_normCoeff hsc]
    exact hmC s (((le_max_right Cc Cm).trans (le_max_right _ _)).trans hs)
  have ha_L : (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, TauCeti.normCoeff K a n) -
      ∑ i : ι, α i * (x : ℂ) ^ (lam i)) =O[Filter.atTop]
        fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ :=
    ha_sum.congr' (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [sum_idealsLE_eq_sum_Icc_normCoeff a x]) EventuallyEq.rfl
  have hb_le : (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖TauCeti.normCoeff K b n‖) =O[Filter.atTop]
      fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖ := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact sum_Icc_norm_normCoeff_le_sum_idealsLE b x
  have hmain := LSeries.isBigO_sum_Icc_sub_batemanGrosswald_of_LSeries_mul
    (a := ⇑(TauCeti.normCoeff K a)) (b := ⇑(TauCeti.normCoeff K b))
    (c := ⇑(TauCeti.normCoeff K c)) α lam hlam hμ hν hmul_L ha_L (hb_le.trans hb_sum)
  refine hmain.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [← sum_idealsLE_eq_sum_Icc_normCoeff c x]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [idealBatemanGrosswaldCoeff_eq_batemanGrosswaldCoeff hν hb_sum (α i) (lam i)]

/-- **Ideal-level Bateman–Grosswald convolution transfer (`Fin (r + 1)` formulation)**: if
$a, b, c : (\mathrm{Ideal}(\mathcal{O}_K))^0 \to \mathbb{C}$ define convergent ideal Dirichlet
series satisfying $(\sum a(I) N(I)^{-s})(\sum b(I) N(I)^{-s}) = \sum c(I) N(I)^{-s}$ for
$\mathrm{Re}(s) \ge C$, and if
$\sum_{N(I) \le x} a(I) = \sum_{i = 0}^r \alpha_i x^{\lambda_i} +
O\bigl(x^{\lambda_{\mathrm{err}}} (\log(x + 1))^\mu\bigr)$ and
$\sum_{N(I) \le x} \lVert b(I) \rVert = O(x^\nu)$ with $\lambda_{\mathrm{err}}, \mu, \nu \ge 0$,
then $\sum_{N(I) \le x} c(I) = \sum_{i = 0}^r \gamma_i x^{\lambda_i} +
O\bigl(x^{\max(\lambda_{\mathrm{err}}, \nu)} (\log(x + 1))^{\mu'}\bigr)$. -/
theorem isBigO_sum_idealsLE_sub_batemanGrosswald
    {K : Type*} [Field K] [NumberField K] {r : ℕ}
    {a b c : (Ideal (𝓞 K))⁰ → ℂ}
    (ha : DefinesConvergentDirichletSeries K a)
    (hb : DefinesConvergentDirichletSeries K b)
    (hc : DefinesConvergentDirichletSeries K c)
    (hmul : ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
      (∑' I : (Ideal (𝓞 K))⁰, a I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
        (∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) =
      ∑' I : (Ideal (𝓞 K))⁰, c I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
    (α lam : Fin (r + 1) → ℂ) {lamErr μ ν : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (ha_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, a I) -
        ∑ i : Fin (r + 1), α i * (x : ℂ) ^ (lam i)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ))
    (hb_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖b I‖) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ν)) :
    (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, c I) -
        ∑ i : Fin (r + 1),
          idealBatemanGrosswaldCoeff K b ν (α i) (lam i) * (x : ℂ) ^ (lam i)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ max lamErr ν *
        Real.log (x + 1) ^ ArithmeticFunction.batemanGrosswaldLogExp lam lamErr μ ν) :=
  isBigO_sum_idealsLE_sub_batemanGrosswald_fintype ha hb hc hmul α lam hlam hμ hν ha_sum hb_sum

/-! ### 4. Single-Term Real-Valued Specializations -/

/-- If $b : (\mathrm{Ideal}(\mathcal{O}_K))^0 \to \mathbb{R}$ is nonnegative and satisfies
$\sum_{N(I) \le x} b(I) = O(x^\nu)$ as $x \to +\infty$ with $\nu \ge 0$, then the real series
$\sum_{I \ne 0} b(I) N(I)^{-\sigma}$ is summable for every $\sigma > \nu$. -/
theorem summable_ideal_real_div_rpow_of_sum_idealsLE_isBigO
    {K : Type*} [Field K] [NumberField K] {b : (Ideal (𝓞 K))⁰ → ℝ} {ν σ : ℝ}
    (hb_nn : ∀ I : (Ideal (𝓞 K))⁰, 0 ≤ b I) (hν : 0 ≤ ν)
    (hb_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, b I) =O[Filter.atTop] fun x : ℝ ↦ x ^ ν)
    (hσ : ν < σ) :
    Summable fun I : (Ideal (𝓞 K))⁰ ↦ b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ σ := by
  have hbC_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖(b I : ℂ)‖) =O[Filter.atTop]
      fun x : ℝ ↦ x ^ ν :=
    hb_sum.congr' (Eventually.of_forall fun x ↦ Finset.sum_congr rfl fun I _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hb_nn I)]) EventuallyEq.rfl
  have hC := summable_ideal_div_cpow_of_sum_idealsLE_norm_isBigO hν hbC_sum
    (s := (σ : ℂ)) (by simpa using hσ)
  refine hC.norm.congr fun I ↦ ?_
  have hN : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) := Ideal.absNorm_pos_of_nonZeroDivisors I
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hb_nn I),
    Complex.norm_natCast_cpow_of_pos hN, Complex.ofReal_re]

/-- **Single-term real-valued ideal Bateman–Grosswald transfer**: for real-valued functions
$a, b, c : (\mathrm{Ideal}(\mathcal{O}_K))^0 \to \mathbb{R}$ with $b \ge 0$, if the complexified
ideal Dirichlet series of $a$ and $c$ converge and satisfy
$(\sum a(I) N(I)^{-s})(\sum b(I) N(I)^{-s}) = \sum c(I) N(I)^{-s}$ for $\mathrm{Re}(s) \ge C$,
and if $\sum_{N(I) \le x} a(I) - \alpha_0 x^{\lambda_0} =
O\bigl(x^{\lambda_{\mathrm{err}}} (\log(x + 1))^\mu\bigr)$ and
$\sum_{N(I) \le x} b(I) = O(x^\nu)$ ($\lambda_{\mathrm{err}}, \mu, \nu \ge 0$), then
$\sum_{N(I) \le x} c(I)$ inherits the real Bateman–Grosswald main term and error bound without
complex casts. -/
theorem isBigO_sum_idealsLE_real_sub_batemanGrosswald
    {K : Type*} [Field K] [NumberField K]
    {a b c : (Ideal (𝓞 K))⁰ → ℝ}
    (hb_nn : ∀ I : (Ideal (𝓞 K))⁰, 0 ≤ b I)
    (ha : DefinesConvergentDirichletSeries K fun I ↦ (a I : ℂ))
    (hc : DefinesConvergentDirichletSeries K fun I ↦ (c I : ℂ))
    (hmul : ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
      (∑' I : (Ideal (𝓞 K))⁰, (a I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
        (∑' I : (Ideal (𝓞 K))⁰, (b I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) =
      ∑' I : (Ideal (𝓞 K))⁰, (c I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
    (α₀ lam₀ : ℝ) {lamErr μ ν : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (ha_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, a I) - α₀ * x ^ lam₀) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ))
    (hb_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, b I) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ν)) :
    (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, c I) -
        (if ν < lam₀ then
          α₀ * ∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ lam₀
        else 0) * x ^ lam₀) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ max lamErr ν *
        Real.log (x + 1) ^
          ArithmeticFunction.batemanGrosswaldLogExp (fun _ : Fin 1 ↦ (lam₀ : ℂ)) lamErr μ ν) := by
  let aC : (Ideal (𝓞 K))⁰ → ℂ := fun I ↦ (a I : ℂ)
  let bC : (Ideal (𝓞 K))⁰ → ℂ := fun I ↦ (b I : ℂ)
  have hbC_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, ‖bC I‖) =O[Filter.atTop]
      fun x : ℝ ↦ x ^ ν :=
    hb_sum.congr' (Eventually.of_forall fun x ↦ Finset.sum_congr rfl fun I _ ↦ by
      dsimp only [bC]; rw [Complex.norm_real, Real.norm_of_nonneg (hb_nn I)]) EventuallyEq.rfl
  have hbC : DefinesConvergentDirichletSeries K bC :=
    definesConvergentDirichletSeries_of_sum_idealsLE_norm_isBigO hbC_sum
  have haC_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, aC I) -
      ∑ _i : Fin 1, (α₀ : ℂ) * (x : ℂ) ^ (lam₀ : ℂ)) =O[Filter.atTop]
        fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ := by
    refine (Complex.isBigO_ofReal_left.mpr ha_sum).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [aC, Finset.univ_unique, Finset.sum_singleton,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ x) lam₀]
    push_cast
    rfl
  have hmain := isBigO_sum_idealsLE_sub_batemanGrosswald (r := 0) ha hbC hc hmul
    (fun _ ↦ (α₀ : ℂ)) (fun _ ↦ (lam₀ : ℂ)) hlam hμ hν haC_sum hbC_sum
  have hcoeff : idealBatemanGrosswaldCoeff K bC ν (α₀ : ℂ) (lam₀ : ℂ) =
      (((if ν < lam₀ then
          α₀ * ∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ lam₀
        else 0 : ℝ) : ℂ)) := by
    rcases lt_or_ge ν lam₀ with hlt | hle
    · rw [idealBatemanGrosswaldCoeff_of_lt _ _ (by simpa using hlt), ite_eq_left hlt,
        Complex.ofReal_mul, Complex.ofReal_tsum]
      congr 1
      refine tsum_congr fun I ↦ ?_
      dsimp only [bC]
      rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _) lam₀,
        Complex.ofReal_natCast]
    · rw [idealBatemanGrosswaldCoeff_of_le _ _ (by simpa using hle),
        ite_eq_right (not_lt.mpr hle), Complex.ofReal_zero]
  refine Complex.isBigO_ofReal_left.mp (hmain.congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Fin.sum_univ_one, hcoeff, ← Complex.ofReal_cpow (by linarith : 0 ≤ x) lam₀]
  push_cast
  rfl

/-- Specialization of `isBigO_sum_idealsLE_real_sub_batemanGrosswald` when $\nu < \lambda_0$: the
leading term survives as $\alpha_0 \bigl(\sum_{I \ne 0} b(I) N(I)^{-\lambda_0}\bigr) x^{\lambda_0}$
and the resonant logarithmic branch $\mathrm{Re}(\lambda_0) = \nu$ is excluded. -/
theorem isBigO_sum_idealsLE_real_sub_of_lt
    {K : Type*} [Field K] [NumberField K]
    {a b c : (Ideal (𝓞 K))⁰ → ℝ}
    (hb_nn : ∀ I : (Ideal (𝓞 K))⁰, 0 ≤ b I)
    (ha : DefinesConvergentDirichletSeries K fun I ↦ (a I : ℂ))
    (hc : DefinesConvergentDirichletSeries K fun I ↦ (c I : ℂ))
    (hmul : ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
      (∑' I : (Ideal (𝓞 K))⁰, (a I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
        (∑' I : (Ideal (𝓞 K))⁰, (b I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) =
      ∑' I : (Ideal (𝓞 K))⁰, (c I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
    (α₀ : ℝ) {lam₀ lamErr μ ν : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hlt : ν < lam₀)
    (ha_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, a I) - α₀ * x ^ lam₀) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ))
    (hb_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE K x, b I) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ν)) :
    (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, c I) -
        α₀ * (∑' I : (Ideal (𝓞 K))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ lam₀) *
          x ^ lam₀) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ max lamErr ν *
        Real.log (x + 1) ^ (if ν < lamErr then μ else if lamErr = ν then μ + 1 else 0)) := by
  have hlog : ArithmeticFunction.batemanGrosswaldLogExp (fun _ : Fin 1 ↦ (lam₀ : ℂ)) lamErr μ ν =
      if ν < lamErr then μ else if lamErr = ν then μ + 1 else 0 := by
    rcases lt_trichotomy ν lamErr with h1 | rfl | h2
    · rw [ArithmeticFunction.batemanGrosswaldLogExp_of_gt _ _ h1, ite_eq_left h1]
    · rw [ArithmeticFunction.batemanGrosswaldLogExp_of_eq _ _ rfl,
        ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    · rw [ArithmeticFunction.batemanGrosswaldLogExp_of_lt_of_forall_ne μ h2
        (fun _ ↦ by simpa using hlt.ne'), ite_eq_right (by linarith), ite_eq_right h2.ne]
  simpa only [ite_eq_left hlt, hlog] using
    isBigO_sum_idealsLE_real_sub_batemanGrosswald hb_nn ha hc hmul α₀ lam₀ hlam hμ hν ha_sum hb_sum

/-! ### 5. Concrete Non-Vacuity Evaluation on `ℚ` -/

/-- For the indicator of the unit ideal scaled by $w \in \mathbb{C}$, the ideal Bateman–Grosswald
leading coefficient evaluates to $\alpha_i w$ whenever $\nu < \mathrm{Re}(\lambda_i)$. -/
theorem idealBatemanGrosswaldCoeff_indicator_one
    (K : Type*) [Field K] [NumberField K] (w : ℂ) {ν : ℝ} (αᵢ : ℂ) {lamᵢ : ℂ}
    (h : ν < lamᵢ.re) :
    idealBatemanGrosswaldCoeff K (Set.indicator {1} fun _ ↦ w) ν αᵢ lamᵢ = αᵢ * w := by
  rw [idealBatemanGrosswaldCoeff_of_lt _ _ h, tsum_eq_single (1 : (Ideal (𝓞 K))⁰)]
  · simp
  · intro I hI1
    rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hI1), zero_div]

/-- Concrete non-vacuity check on $K = \mathbb{Q}$: applying
`isBigO_sum_idealsLE_sub_batemanGrosswald` at $r = 0$ with $a = c = 1$ and
$b = \mathbf{1}_{\{(1)\}}$ ($\lambda_0 = 1$, $\lambda_{\mathrm{err}} = \mu = \nu = 0$) recovers
$\sum_{N(I) \le x} 1 - x = O(\log(x + 1))$. -/
theorem isBigO_sum_idealsLE_rat_one_sub :
    (fun x : ℝ ↦ (∑ _I ∈ TauCeti.idealsLE ℚ x, (1 : ℂ)) - (x : ℂ)) =O[Filter.atTop]
      fun x : ℝ ↦ Real.log (x + 1) := by
  let a : (Ideal (𝓞 ℚ))⁰ → ℂ := 1
  let b : (Ideal (𝓞 ℚ))⁰ → ℂ := Set.indicator {1} fun _ ↦ 1
  have ha : DefinesConvergentDirichletSeries ℚ a :=
    definesConvergentDirichletSeries_of_bounded (M := 1) fun _ ↦ by simp [a]
  have hb : DefinesConvergentDirichletSeries ℚ b :=
    definesConvergentDirichletSeries_of_bounded (M := 1) fun I ↦ by
      by_cases hI : I = 1 <;> simp [b, hI]
  have hmul : ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
      (∑' I : (Ideal (𝓞 ℚ))⁰, a I / (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ℂ) ^ s) *
        (∑' I : (Ideal (𝓞 ℚ))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ℂ) ^ s) =
      ∑' I : (Ideal (𝓞 ℚ))⁰, a I / (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ℂ) ^ s := by
    refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
    have hb_tsum : (∑' I : (Ideal (𝓞 ℚ))⁰, b I / (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ℂ) ^ s) =
        1 := by
      rw [tsum_eq_single (1 : (Ideal (𝓞 ℚ))⁰)]
      · simp [b]
      · intro I hI
        dsimp only [b]
        rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hI), zero_div]
    rw [hb_tsum, mul_one]
  have ha_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE ℚ x, a I) -
      ∑ _i : Fin 1, (1 : ℂ) * (x : ℂ) ^ (1 : ℂ)) =O[Filter.atTop]
        fun x : ℝ ↦ x ^ (0 : ℝ) * Real.log (x + 1) ^ (0 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hcount : ∑ I ∈ TauCeti.idealsLE ℚ x, a I = (⌊x⌋₊ : ℂ) := by
      rw [sum_idealsLE_eq_sum_Icc_normCoeff, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℂ))
        fun n hn ↦ TauCeti.normCoeff_one_rat_apply (Finset.mem_Icc.mp hn).1]
      simp
    rw [hcount]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Complex.cpow_one,
      Real.rpow_zero, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_one]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one x]
  have hb_sum : (fun x : ℝ ↦ ∑ I ∈ TauCeti.idealsLE ℚ x, ‖b I‖) =O[Filter.atTop]
      fun x : ℝ ↦ x ^ (0 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : (1 : (Ideal (𝓞 ℚ))⁰) ∈ TauCeti.idealsLE ℚ x := by simp [TauCeti.mem_normLE, hx]
    have hsum : ∑ I ∈ TauCeti.idealsLE ℚ x, ‖b I‖ = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [b]
      · intro I _ hI1
        dsimp only [b]
        rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hI1), norm_zero]
      · exact fun h ↦ (h h1).elim
    rw [hsum, Real.rpow_zero, norm_one, mul_one]
  have hmain := isBigO_sum_idealsLE_sub_batemanGrosswald (r := 0) ha hb ha hmul
    (fun _ ↦ 1) (fun _ ↦ 1) le_rfl le_rfl le_rfl ha_sum hb_sum
  refine hmain.congr' (Eventually.of_forall fun x ↦ ?_) ?_
  · dsimp only [a, b, Pi.one_apply]
    rw [Fin.sum_univ_one,
      idealBatemanGrosswaldCoeff_indicator_one ℚ 1 1 (by norm_num : (0 : ℝ) < (1 : ℂ).re),
      Complex.cpow_one, mul_one, one_mul]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    rw [max_self, ArithmeticFunction.batemanGrosswaldLogExp_of_eq _ 0 rfl, zero_add,
      Real.rpow_zero, Real.rpow_one, one_mul]

end Papers.arxiv_2610_12543
