module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.BlockSpace
public import Papers.arxiv_2602_00322.Structural

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.MeanInequalities

/-!
# Dyadic Synthesis Operator and Sharp Bounds for Bourgain–Morrey Sequence Spaces

This module formalizes the dyadic synthesis operator
$x(n) = \sum_{(j, k) \in \mathbb{N} \times \mathbb{Z}} \lambda_{j, k} |I(j, k)|^{1/q - 1/p}
u_{j, k}(n)$ for unit-normalized dyadic $\ell^p$-families $\{u_{j, k}\}$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_00322.dyadicSynthesis`: the dyadic synthesis sequence.
* `Papers.arxiv_2602_00322.IsUnitDyadicFamily`: unit-normalized dyadic $\ell^p$-families.
* `Papers.arxiv_2602_00322.summable_dyadicSynthesis_term`: pointwise absolute convergence
  for all $1 \le p < q \le \infty$ and $1 \le r \le \infty$.
* `Papers.arxiv_2602_00322.exists_const_dyadicSynthesis_le`: sharp boundedness of dyadic
  synthesis from $\ell^r(\mathcal{D})$ into $\ell^p_{q, r}(\mathbb{Z})$ when $1 < p < q < \infty$,
  $1 < r < q$, and $1/r + 1/q < 2/p$.
* `Papers.arxiv_2602_00322.exists_const_dyadicSynthesis_le_of_le`: specialization to the
  regime $1 < p \le r < q < \infty$.

Sharp counterexamples outside the regime $r < q$ and $1/r + 1/q < 2/p$ are formalized in
`Papers.arxiv_2602_00322.BlockSynthesisCounterexamples`.

## Source correspondence

* Section 6.2 & Appendix (Lemma 6.5): dyadic synthesis boundedness (`dyadicSynthesis`,
  `IsUnitDyadicFamily`, `exists_const_dyadicSynthesis_le`).
-/

public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 1: Dyadic synthesis definitions and basic API -/

/-- Dyadic synthesis sequence
$x(n) = \sum_{(j, k) \in \mathbb{N} \times \mathbb{Z}} \lambda_{j, k} |I(j, k)|^{1/q - 1/p}
u_{j, k}(n)$ associated with a coefficient array $\lambda$ and dyadic pieces $u$. -/
@[expose] def dyadicSynthesis (p q : ℝ≥0∞) (lam : ℕ × ℤ → ℝ) (u : ℕ × ℤ → ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑' jk : ℕ × ℤ, lam jk * dyadicWeight p q jk.1 * u jk n

/-- Function-level unfolding of `dyadicSynthesis`. -/
theorem dyadicSynthesis_def (p q : ℝ≥0∞) (lam : ℕ × ℤ → ℝ) (u : ℕ × ℤ → ℤ → ℝ) :
    dyadicSynthesis p q lam u =
      fun n ↦ ∑' jk : ℕ × ℤ, lam jk * dyadicWeight p q jk.1 * u jk n := rfl

/-- Pointwise evaluation of `dyadicSynthesis`. -/
@[simp, grind =]
theorem dyadicSynthesis_apply (p q : ℝ≥0∞) (lam : ℕ × ℤ → ℝ) (u : ℕ × ℤ → ℤ → ℝ) (n : ℤ) :
    dyadicSynthesis p q lam u n =
      ∑' jk : ℕ × ℤ, lam jk * dyadicWeight p q jk.1 * u jk n := rfl

/-- A family $\{u_{j, k}\}$ of integer sequences is a unit-normalized dyadic $\ell^p$-family if
every $u_{j, k}$ is supported in $I(j, k)$ and satisfies $\|u_{j, k}\|_{\ell^p(I(j, k))} \le 1$. -/
def IsUnitDyadicFamily (p : ℝ≥0∞) (u : ℕ × ℤ → ℤ → ℝ) : Prop :=
  ∀ jk : ℕ × ℤ, (∀ m ∉ dyadicInterval jk.1 jk.2, u jk m = 0) ∧
    ‖localLpSlice p jk.1 jk.2 (u jk)‖ ≤ 1

/-- Characterization of `IsUnitDyadicFamily`. -/
@[simp]
theorem isUnitDyadicFamily_iff (p : ℝ≥0∞) (u : ℕ × ℤ → ℤ → ℝ) :
    IsUnitDyadicFamily p u ↔
      ∀ jk : ℕ × ℤ, (∀ m ∉ dyadicInterval jk.1 jk.2, u jk m = 0) ∧
        ‖localLpSlice p jk.1 jk.2 (u jk)‖ ≤ 1 := Iff.rfl

/-- A piece of a unit-normalized dyadic family vanishes outside its dyadic interval. -/
theorem IsUnitDyadicFamily.eq_zero_of_not_mem {p : ℝ≥0∞} {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (jk : ℕ × ℤ) {m : ℤ} (hm : m ∉ dyadicInterval jk.1 jk.2) :
    u jk m = 0 :=
  ((isUnitDyadicFamily_iff p u).mp hu jk).1 m hm

/-- Each piece of a unit-normalized dyadic family has local $\ell^p$-norm at most $1$. -/
theorem IsUnitDyadicFamily.norm_localLpSlice_le {p : ℝ≥0∞} {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (jk : ℕ × ℤ) :
    ‖localLpSlice p jk.1 jk.2 (u jk)‖ ≤ 1 :=
  ((isUnitDyadicFamily_iff p u).mp hu jk).2

/-- Every coordinate of every piece in a unit-normalized dyadic $\ell^p$-family has absolute
value at most $1$. -/
theorem IsUnitDyadicFamily.abs_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (jk : ℕ × ℤ) (m : ℤ) : |u jk m| ≤ 1 := by
  by_cases hm : m ∈ dyadicInterval jk.1 jk.2
  · exact (abs_le_norm_localLpSlice jk.1 jk.2 (u jk) hm).trans (hu.norm_localLpSlice_le jk)
  · rw [hu.eq_zero_of_not_mem jk hm, abs_zero]
    exact zero_le_one

/-! ### Section 2: Dyadic nesting combinatorics and local slice helpers -/

section DyadicNesting

private theorem dyadicIndex_add_of_mem {j d : ℕ} {k n : ℤ} (hn : n ∈ dyadicInterval j k) :
    dyadicIndex (j + d) n = dyadicIndex d k := by
  rw [mem_dyadicInterval] at hn
  rw [← mem_dyadicInterval_iff_dyadicIndex, mem_dyadicInterval]
  have hk : k ∈ dyadicInterval d (dyadicIndex d k) := mem_dyadicInterval_dyadicIndex d k
  rw [mem_dyadicInterval] at hk
  have h2j : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  have hpow : (2 : ℤ) ^ (j + d) = (2 : ℤ) ^ j * (2 : ℤ) ^ d := by rw [pow_add]
  constructor
  · calc (2 : ℤ) ^ (j + d) * dyadicIndex d k
        = (2 : ℤ) ^ j * ((2 : ℤ) ^ d * dyadicIndex d k) := by rw [hpow]; ring
      _ ≤ (2 : ℤ) ^ j * k := Int.mul_le_mul_of_nonneg_left hk.1 h2j.le
      _ ≤ n := hn.1
  · have hk1 : k + 1 ≤ (2 : ℤ) ^ d * (dyadicIndex d k + 1) := Int.add_one_le_iff.mpr hk.2
    calc n < (2 : ℤ) ^ j * (k + 1) := hn.2
      _ ≤ (2 : ℤ) ^ j * ((2 : ℤ) ^ d * (dyadicIndex d k + 1)) :=
          Int.mul_le_mul_of_nonneg_left hk1 h2j.le
      _ = (2 : ℤ) ^ (j + d) * (dyadicIndex d k + 1) := by rw [hpow]; ring

private theorem dyadicInterval_subset_of_mem {j d : ℕ} {k l : ℤ}
    (hk : k ∈ dyadicInterval d l) :
    dyadicInterval j k ⊆ dyadicInterval (j + d) l := by
  intro n hn
  rw [mem_dyadicInterval_iff_dyadicIndex, dyadicIndex_add_of_mem hn]
  exact mem_dyadicInterval_iff_dyadicIndex.mp hk

private theorem dyadicInterval_eq_biUnion (j d : ℕ) (l : ℤ) :
    dyadicInterval (j + d) l = (dyadicInterval d l).biUnion (fun k ↦ dyadicInterval j k) := by
  ext n
  simp only [Finset.mem_biUnion]
  constructor
  · intro hn
    refine ⟨dyadicIndex j n, ?_, mem_dyadicInterval_dyadicIndex j n⟩
    rw [mem_dyadicInterval_iff_dyadicIndex]
    have hidx := dyadicIndex_add_of_mem (d := d) (mem_dyadicInterval_dyadicIndex j n)
    rw [← hidx]
    exact mem_dyadicInterval_iff_dyadicIndex.mp hn
  · rintro ⟨k, hk, hn⟩
    exact dyadicInterval_subset_of_mem hk hn

private theorem sum_dyadicInterval_add {α : Type*} [AddCommMonoid α] (j d : ℕ) (l : ℤ)
    (f : ℤ → α) :
    ∑ n ∈ dyadicInterval (j + d) l, f n =
      ∑ k ∈ dyadicInterval d l, ∑ n ∈ dyadicInterval j k, f n := by
  rw [dyadicInterval_eq_biUnion j d l, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hne
  exact disjoint_dyadicInterval hne

private theorem dyadicSlice_eq_smul_localLpSlice (p q : ℝ≥0∞) (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    dyadicSlice p q x jk = dyadicWeight p q jk.1 • localLpSlice p jk.1 jk.2 x := by
  ext l
  simp [dyadicSlice_apply, localLpSlice_apply]

private theorem norm_dyadicSlice_eq_weight_mul_localLpSlice {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    ‖dyadicSlice p q x jk‖ = dyadicWeight p q jk.1 * ‖localLpSlice p jk.1 jk.2 x‖ := by
  rw [dyadicSlice_eq_smul_localLpSlice, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (dyadicWeight_nonneg p q jk.1)]

private theorem localLpSlice_sum {ι : Type*} (p : ℝ≥0∞) (j : ℕ) (k : ℤ) (s : Finset ι)
    (f : ι → ℤ → ℝ) :
    localLpSlice p j k (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, localLpSlice p j k (f i) := by
  ext l
  rw [localLpSlice_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localLpSlice_apply]

private theorem norm_localLpSlice_le_of_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j d : ℕ) (k : ℤ) (a : ℤ → ℝ) :
    ‖localLpSlice p j k a‖ ≤ ‖localLpSlice p (j + d) (dyadicIndex d k) a‖ := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [norm_localLpSlice_eq hp, norm_localLpSlice_eq hp]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (dyadicInterval_subset_of_mem (mem_dyadicInterval_dyadicIndex d k))
    (fun _ _ _ ↦ by positivity)

private theorem sum_norm_localLpSlice_rpow_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j d : ℕ) (l : ℤ) (a : ℤ → ℝ) :
    ∑ k ∈ dyadicInterval d l, (ENNReal.ofReal ‖localLpSlice p j k a‖) ^ p.toReal =
      (ENNReal.ofReal ‖localLpSlice p (j + d) l a‖) ^ p.toReal := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hpiece : ∀ m k, (ENNReal.ofReal ‖localLpSlice p m k a‖) ^ p.toReal =
      ∑ n ∈ dyadicInterval m k, ENNReal.ofReal (|a n| ^ p.toReal) := by
    intro m k
    rw [norm_localLpSlice_eq hp,
      ENNReal.ofReal_rpow_of_nonneg
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hp_pos.le,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp_rw [hpiece]
  exact (sum_dyadicInterval_add j d l (fun n ↦ ENNReal.ofReal (|a n| ^ p.toReal))).symm

end DyadicNesting

/-! ### Section 3: Pointwise absolute convergence -/

section PointwiseConvergence

/-- Pointwise absolute convergence of the dyadic synthesis series for every
$1 \le p < q \le \infty$, $1 \le r \le \infty$, $\lambda \in \ell^r(\mathcal{D})$,
unit-normalized dyadic $\ell^p$-family $u$, and integer $n \in \mathbb{Z}$. -/
theorem summable_dyadicSynthesis_term {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (n : ℤ) :
    Summable fun jk : ℕ × ℤ ↦ |lam jk * dyadicWeight p q jk.1 * u jk n| := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  set rho : ℝ := (2 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)
  have hrho_nonneg : 0 ≤ rho := by positivity
  have hrho_lt : rho < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (inv_toReal_sub_inv_toReal_neg hpq)
  let g : ℕ → ℕ × ℤ := fun m ↦ (m, dyadicIndex m n)
  have hg_inj : Function.Injective g := fun _ _ h ↦ congr_arg Prod.fst h
  have hvanish : ∀ jk : ℕ × ℤ, jk ∉ Set.range g →
      |lam jk * dyadicWeight p q jk.1 * u jk n| = 0 := by
    rintro ⟨m, k⟩ hnot
    have hk : k ≠ dyadicIndex m n := fun h ↦ hnot ⟨m, Prod.ext rfl h.symm⟩
    have hn : n ∉ dyadicInterval m k := by
      rw [mem_dyadicInterval_iff_dyadicIndex]; exact hk.symm
    rw [hu.eq_zero_of_not_mem (m, k) hn, mul_zero, abs_zero]
  have hterm : ∀ m : ℕ, |lam (g m) * dyadicWeight p q (g m).1 * u (g m) n| ≤ ‖lam‖ * rho ^ m := by
    intro m
    have hlam : |lam (g m)| ≤ ‖lam‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm hr0 lam (g m)
    have hu1 : |u (g m) n| ≤ 1 := hu.abs_le_one (g m) n
    rw [abs_mul, abs_mul, abs_of_nonneg (dyadicWeight_nonneg p q m), dyadicWeight_eq_rpow_pow]
    calc |lam (g m)| * rho ^ m * |u (g m) n|
        ≤ ‖lam‖ * rho ^ m * 1 := by
          gcongr
      _ = ‖lam‖ * rho ^ m := mul_one _
  have hdom : Summable fun m : ℕ ↦ ‖lam‖ * rho ^ m :=
    (summable_geometric_of_lt_one hrho_nonneg hrho_lt).mul_left ‖lam‖
  have hsum_g : Summable fun m : ℕ ↦ |lam (g m) * dyadicWeight p q (g m).1 * u (g m) n| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hdom
  exact (hg_inj.summable_iff hvanish).mp hsum_g

private theorem dyadicSynthesis_eq_tsum_scale {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (n : ℤ) :
    dyadicSynthesis p q (⇑lam) u n =
      ∑' m : ℕ, lam (m, dyadicIndex m n) * dyadicWeight p q m * u (m, dyadicIndex m n) n ∧
      Summable fun m : ℕ ↦
        lam (m, dyadicIndex m n) * dyadicWeight p q m * u (m, dyadicIndex m n) n := by
  let g : ℕ → ℕ × ℤ := fun m ↦ (m, dyadicIndex m n)
  have hg_inj : Function.Injective g := fun _ _ h ↦ congr_arg Prod.fst h
  have hvanish : ∀ jk : ℕ × ℤ, jk ∉ Set.range g →
      lam jk * dyadicWeight p q jk.1 * u jk n = 0 := by
    rintro ⟨m, k⟩ hnot
    have hk : k ≠ dyadicIndex m n := fun h ↦ hnot ⟨m, Prod.ext rfl h.symm⟩
    have hn : n ∉ dyadicInterval m k := by
      rw [mem_dyadicInterval_iff_dyadicIndex]; exact hk.symm
    rw [hu.eq_zero_of_not_mem (m, k) hn, mul_zero]
  have hsupp : Function.support (fun jk : ℕ × ℤ ↦ lam jk * dyadicWeight p q jk.1 * u jk n) ⊆
      Set.range g := by
    intro jk hjk
    by_contra hnot
    exact hjk (hvanish jk hnot)
  have hsum_all : Summable fun jk : ℕ × ℤ ↦ lam jk * dyadicWeight p q jk.1 * u jk n :=
    (summable_dyadicSynthesis_term hpq lam hu n).of_abs
  refine ⟨?_, (hg_inj.summable_iff hvanish).mpr hsum_all⟩
  rw [dyadicSynthesis_apply, ← hg_inj.tsum_eq hsupp]

end PointwiseConvergence

/-! ### Section 4: `ℝ≥0∞` damping, finite-sum inequalities, and reindexing -/

section ENNRealHelpers

private def dampConst (rR γ : ℝ) : ℝ≥0∞ :=
  (1 - (2 : ℝ≥0∞) ^ (-(γ / (rR - 1))))⁻¹ ^ (rR - 1)

private theorem two_rpow_lt_one_of_neg {β : ℝ} (hβ : β < 0) : (2 : ℝ≥0∞) ^ β < 1 := by
  have hreal : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβ
  have heq : (2 : ℝ≥0∞) ^ β = ENNReal.ofReal ((2 : ℝ) ^ β) := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (p := β) zero_lt_two]
  rw [heq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hreal

private theorem dampConst_ne_top {rR γ : ℝ} (hr₁ : 1 < rR) (hγ : 0 < γ) :
    dampConst rR γ ≠ ⊤ := by
  unfold dampConst
  have hneg : -(γ / (rR - 1)) < 0 := neg_lt_zero.mpr (div_pos hγ (sub_pos.mpr hr₁))
  have hlt : (2 : ℝ≥0∞) ^ (-(γ / (rR - 1))) < 1 := two_rpow_lt_one_of_neg hneg
  have hsub_ne : (1 : ℝ≥0∞) - (2 : ℝ≥0∞) ^ (-(γ / (rR - 1))) ≠ 0 :=
    (tsub_pos_of_lt hlt).ne'
  exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr₁.le) (ENNReal.inv_ne_top.mpr hsub_ne)

private theorem tsum_rpow_le_dampConst {rR γ : ℝ} (hr₁ : 1 < rR) (hγ : 0 < γ) (f : ℕ → ℝ≥0∞) :
    (∑' d : ℕ, f d) ^ rR ≤
      dampConst rR γ * ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) * (f d) ^ rR := by
  have hr_pos : 0 < rR := zero_lt_one.trans hr₁
  have hr1_pos : 0 < rR - 1 := sub_pos.mpr hr₁
  let r' : ℝ := rR / (rR - 1)
  have hr'_pos : 0 < r' := div_pos hr_pos hr1_pos
  have hconj : rR.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr₁, ?_⟩
    dsimp only [r']
    field_simp [hr_pos.ne', hr1_pos.ne']
    ring
  have hrew : ∀ d : ℕ, f d =
      ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) * (2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR)) := by
    intro d
    rw [mul_assoc, mul_comm (f d), ← mul_assoc,
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    have hzero : (d : ℝ) * (γ / rR) + -(d : ℝ) * (γ / rR) = 0 := by ring
    rw [hzero, ENNReal.rpow_zero, one_mul]
  have hhold : ∑' d : ℕ, f d ≤
      (∑' d : ℕ, ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) ^ rR) ^ (1 / rR) *
        (∑' d : ℕ, ((2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) ^ r') ^ (1 / r') := by
    simpa only [← hrew] using
      ENNReal.inner_le_Lp_mul_Lq_tsum
        (fun d : ℕ ↦ (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d)
        (fun d : ℕ ↦ (2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) hconj
  have hpow : (∑' d : ℕ, f d) ^ rR ≤
      (∑' d : ℕ, ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) ^ rR) *
        (∑' d : ℕ, ((2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) ^ r') ^ (rR / r') := by
    calc (∑' d : ℕ, f d) ^ rR
        ≤ ((∑' d : ℕ, ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) ^ rR) ^ (1 / rR) *
            (∑' d : ℕ, ((2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) ^ r') ^ (1 / r')) ^ rR :=
          ENNReal.rpow_le_rpow hhold hr_pos.le
      _ = ((∑' d : ℕ, ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) ^ rR) ^ (1 / rR)) ^ rR *
            ((∑' d : ℕ, ((2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) ^ r') ^ (1 / r')) ^ rR :=
          ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le
      _ = (∑' d : ℕ, ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) ^ rR) *
            (∑' d : ℕ, ((2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) ^ r') ^ (rR / r') := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hfirst : ∀ d : ℕ, ((2 : ℝ≥0∞) ^ ((d : ℝ) * (γ / rR)) * f d) ^ rR =
      (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) * (f d) ^ rR := by
    intro d
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul]
    have hexp : (d : ℝ) * (γ / rR) * rR = (d : ℝ) * γ := by field_simp [hr_pos.ne']
    rw [hexp]
  have hsecond : ∀ d : ℕ, ((2 : ℝ≥0∞) ^ (-(d : ℝ) * (γ / rR))) ^ r' =
      ((2 : ℝ≥0∞) ^ (-(γ / (rR - 1)))) ^ d := by
    intro d
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    dsimp only [r']
    field_simp [hr_pos.ne', hr1_pos.ne']
  have hratio : rR / r' = rR - 1 := by
    dsimp only [r']
    field_simp [hr_pos.ne', hr1_pos.ne']
  simp_rw [hfirst, hsecond] at hpow
  rw [ENNReal.tsum_geometric, hratio, mul_comm] at hpow
  exact hpow

private theorem finset_range_rpow_le_dampConst {rR γ : ℝ} (hr₁ : 1 < rR) (hγ : 0 < γ)
    (j : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ m ∈ Finset.range j, f m) ^ rR ≤
      dampConst rR γ *
        ∑ m ∈ Finset.range j, (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) * (f m) ^ rR := by
  let g : ℕ → ℝ≥0∞ := fun d ↦ if 1 ≤ d ∧ d ≤ j then f (j - d) else 0
  have hr_pos : 0 < rR := zero_lt_one.trans hr₁
  have hsum1 : ∑' d : ℕ, g d = ∑ m ∈ Finset.range j, f m := by
    rw [tsum_eq_sum (s := Finset.Icc 1 j) fun d hd ↦ by
      simp only [Finset.mem_Icc] at hd
      simp [g, hd]]
    refine Finset.sum_bij (fun d _ ↦ j - d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      exact Finset.mem_range.mpr (by omega)
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [Finset.mem_Icc] at hd₁ hd₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      exact ⟨j - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      simp [g, hd]
  have hsum2 : ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) * (g d) ^ rR =
      ∑ m ∈ Finset.range j, (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) * (f m) ^ rR := by
    rw [tsum_eq_sum (s := Finset.Icc 1 j) fun d hd ↦ by
      simp only [Finset.mem_Icc] at hd
      simp [g, hd, ENNReal.zero_rpow_of_pos hr_pos]]
    refine Finset.sum_bij (fun d _ ↦ j - d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      exact Finset.mem_range.mpr (by omega)
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [Finset.mem_Icc] at hd₁ hd₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      exact ⟨j - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      have hsub : j - (j - d) = d := by omega
      simp [g, hd, hsub]
  rw [← hsum1, ← hsum2]
  exact tsum_rpow_le_dampConst hr₁ hγ g

private theorem sum_rpow_le_one_of_one_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {t : ℝ} (ht : 1 ≤ t) (hsum : ∑ i ∈ s, a i ≤ 1) :
    ∑ i ∈ s, a i ^ t ≤ 1 := by
  calc ∑ i ∈ s, a i ^ t
      ≤ ∑ i ∈ s, a i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hai : a i ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ bot_le) hi).trans hsum
        simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hai ht
    _ ≤ 1 := hsum

private theorem sum_rpow_le_card_rpow_of_lt_one {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hsum : ∑ i ∈ s, a i ≤ 1) :
    ∑ i ∈ s, a i ^ t ≤ (s.card : ℝ≥0∞) ^ (1 - t) := by
  have hθ : 1 ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1.le
  have h1 : (∑ i ∈ s, a i ^ t) ^ t⁻¹ ≤
      (s.card : ℝ≥0∞) ^ (t⁻¹ - 1) * ∑ i ∈ s, (a i ^ t) ^ t⁻¹ :=
    ENNReal.rpow_sum_le_const_mul_sum_rpow s (fun i ↦ a i ^ t) hθ
  have h2 : ∑ i ∈ s, (a i ^ t) ^ t⁻¹ ≤ 1 := by
    simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ ht0.ne', ENNReal.rpow_one] using hsum
  have h3 : (∑ i ∈ s, a i ^ t) ^ t⁻¹ ≤ (s.card : ℝ≥0∞) ^ (t⁻¹ - 1) := by
    calc (∑ i ∈ s, a i ^ t) ^ t⁻¹
        ≤ (s.card : ℝ≥0∞) ^ (t⁻¹ - 1) * ∑ i ∈ s, (a i ^ t) ^ t⁻¹ := h1
      _ ≤ (s.card : ℝ≥0∞) ^ (t⁻¹ - 1) * 1 := mul_le_mul_of_nonneg_left h2 bot_le
      _ = (s.card : ℝ≥0∞) ^ (t⁻¹ - 1) := mul_one _
  have h4 := ENNReal.rpow_le_rpow h3 ht0.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ ht0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul] at h4
  have hexp : (t⁻¹ - 1) * t = 1 - t := by field_simp [ht0.ne']
  simpa only [hexp] using h4

private theorem rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ i ∈ s, a i) ^ t ≤ ∑ i ∈ s, a i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ENNReal.zero_rpow_of_pos ht0]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ENNReal.rpow_add_le_add_rpow (a x) (∑ i ∈ s, a i) ht0.le ht1).trans
      (add_le_add_right ih _)

private def addRangeEquiv : (Σ m : ℕ, Finset.range (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun jd := ⟨jd.1 + jd.2, ⟨jd.1, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv := by
    rintro ⟨m, j, hj⟩
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Sigma.ext (Nat.add_sub_of_le hjm)
      (Subtype.heq_iff_coe_eq (fun x ↦ by simp [Nat.add_sub_of_le hjm]) |>.mpr rfl)
  right_inv := by
    rintro ⟨j, d⟩
    ext <;> simp

private theorem tsum_add_reindex (F : ℕ → ℕ → ℝ≥0∞) :
    (∑' j : ℕ, ∑' d : ℕ, F j d) =
      ∑' m : ℕ, ∑ j ∈ Finset.range (m + 1), F j (m - j) := by
  rw [← tsum_prod' (f := fun p : ℕ × ℕ ↦ F p.1 p.2),
    ← addRangeEquiv.tsum_eq (fun p : ℕ × ℕ ↦ F p.1 p.2)]
  change (∑' p : Σ m : ℕ, Finset.range (m + 1), F p.2.1 (p.1 - p.2.1)) = _
  rw [tsum_sigma (fun m (j : Finset.range (m + 1)) ↦ F j.1 (m - j.1))]
  congr 1 with m
  rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (f := fun j ↦ F j (m - j))]

private def strictRangeEquiv : (Σ j : ℕ, Finset.range j) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1 - 1)
  invFun md := ⟨md.1 + md.2 + 1, ⟨md.1, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv := by
    rintro ⟨j, m, hm⟩
    have hmj : m < j := Finset.mem_range.mp hm
    have heq : m + (j - m - 1) + 1 = j := by omega
    exact Sigma.ext heq (Subtype.heq_iff_coe_eq (fun x ↦ by simp [heq]) |>.mpr rfl)
  right_inv := by
    rintro ⟨m, d⟩
    ext
    · simp
    · dsimp; omega

private theorem tsum_range_reindex (F : ℕ → ℕ → ℝ≥0∞) :
    (∑' j : ℕ, ∑ m ∈ Finset.range j, F j m) =
      ∑' m : ℕ, ∑' d : ℕ, F (m + d + 1) m := by
  have h1 : (∑' j : ℕ, ∑ m ∈ Finset.range j, F j m) =
      ∑' p : Σ j : ℕ, Finset.range j, F p.1 p.2.1 := by
    have hrow : ∀ j : ℕ, ∑ m ∈ Finset.range j, F j m = ∑' m : Finset.range j, F j m.1 := by
      intro j
      rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (f := fun m ↦ F j m)]
    simp_rw [hrow]
    exact (tsum_sigma (fun j (m : Finset.range j) ↦ F j m.1)).symm
  rw [h1, ← strictRangeEquiv.symm.tsum_eq (fun p : Σ j : ℕ, Finset.range j ↦ F p.1 p.2.1),
    tsum_prod']
  rfl

private theorem tsum_two_rpow_neg_ne_top {β : ℝ} (hβ : β < 0) :
    (∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * β)) ≠ ⊤ := by
  have hrew : ∀ d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * β) = ((2 : ℝ≥0∞) ^ β) ^ d := by
    intro d
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]
  simp_rw [hrew, ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (two_rpow_lt_one_of_neg hβ)).ne'

private theorem ofReal_dyadicWeight_rpow (p q : ℝ≥0∞) (j : ℕ) (rR : ℝ) :
    (ENNReal.ofReal (dyadicWeight p q j)) ^ rR =
      (2 : ℝ≥0∞) ^ ((j : ℝ) * (rR * (q⁻¹.toReal - p⁻¹.toReal))) := by
  rw [dyadicWeight_def, ← ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 1; ring

private theorem tsum_lp_abs_rpow_ennreal {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) :
    (∑' m : ℕ, ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal) =
      (ENNReal.ofReal ‖lam‖) ^ r.toReal := by
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  rw [← tsum_prod' (f := fun jk : ℕ × ℤ ↦ (ENNReal.ofReal |lam jk|) ^ r.toReal)]
  have hsum : Summable fun jk : ℕ × ℤ ↦ |lam jk| ^ r.toReal := by
    simpa only [Real.norm_eq_abs] using (memℓp_gen_iff hr_pos).mp lam.prop
  have hnorm : ‖lam‖ ^ r.toReal = ∑' jk : ℕ × ℤ, |lam jk| ^ r.toReal := by
    simpa only [Real.norm_eq_abs] using lp.norm_rpow_eq_tsum hr_pos lam
  rw [ENNReal.ofReal_rpow_of_nonneg (x := ‖lam‖) (norm_nonneg lam) hr_pos.le, hnorm,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  congr 1 with jk
  exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le

private theorem ennreal_tsum_mul_left {ι : Type*} (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    (∑' i : ι, c * f i) = c * ∑' i : ι, f i :=
  ENNReal.tsum_mul_left

private theorem ennreal_tsum_mul_right {ι : Type*} (f : ι → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑' i : ι, f i * c) = (∑' i : ι, f i) * c :=
  ENNReal.tsum_mul_right

private theorem ennreal_tsum_add {ι : Type*} (f g : ι → ℝ≥0∞) :
    (∑' i : ι, (f i + g i)) = (∑' i : ι, f i) + ∑' i : ι, g i :=
  tsum_add

private theorem ennreal_tsum_finset_sum {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    (∑' i : ι, ∑ m ∈ s, f m i) = ∑ m ∈ s, ∑' i : ι, f m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ennreal_tsum_add, ih]

end ENNRealHelpers

/-! ### Section 5: Sharp positive synthesis theorem (`r < q` and `1/r + 1/q < 2/p`) -/

section PositiveTheorem

private theorem norm_localLpSlice_hi_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hpq : p < q) (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (j : ℕ) (k : ℤ) :
    ‖localLpSlice p j k
        (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
          dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖ ≤
      ∑' d : ℕ, |lam (j + d, dyadicIndex d k)| * dyadicWeight p q (j + d) *
        ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set rho : ℝ := (2 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)
  have hrho_nonneg : 0 ≤ rho := by positivity
  have hrho_lt : rho < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (inv_toReal_sub_inv_toReal_neg hpq)
  let v : ℕ → lp (fun _ : dyadicInterval j k ↦ ℝ) p := fun d ↦
    (lam (j + d, dyadicIndex d k) * dyadicWeight p q (j + d)) •
      localLpSlice p j k (u (j + d, dyadicIndex d k))
  have hv_norm : ∀ d : ℕ, ‖v d‖ =
      |lam (j + d, dyadicIndex d k)| * dyadicWeight p q (j + d) *
        ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ := by
    intro d
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg p q (j + d))]
  have hv_le : ∀ d : ℕ, ‖v d‖ ≤ (‖lam‖ * rho ^ j) * rho ^ d := by
    intro d
    rw [hv_norm d, dyadicWeight_eq_rpow_pow, pow_add]
    have hlam : |lam (j + d, dyadicIndex d k)| ≤ ‖lam‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm hr0 lam (j + d, dyadicIndex d k)
    have hu_le : ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ ≤ 1 :=
      (norm_localLpSlice_le_of_add hp j d k (u (j + d, dyadicIndex d k))).trans
        (hu.norm_localLpSlice_le (j + d, dyadicIndex d k))
    calc |lam (j + d, dyadicIndex d k)| * (rho ^ j * rho ^ d) *
          ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖
        ≤ ‖lam‖ * (rho ^ j * rho ^ d) * 1 := by gcongr
      _ = (‖lam‖ * rho ^ j) * rho ^ d := by ring
  have hsum_norm : Summable fun d : ℕ ↦ ‖v d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hv_le
      ((summable_geometric_of_lt_one hrho_nonneg hrho_lt).mul_left _)
  have hsum_v : Summable v := hsum_norm.of_norm
  have heq : localLpSlice p j k
      (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
        dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n) = ∑' d : ℕ, v d := by
    ext l
    let evalL : lp (fun _ : dyadicInterval j k ↦ ℝ) p →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f l
          map_add' := fun f g ↦ rfl
          map_smul' := fun c f ↦ rfl }
        1 (fun f ↦ by
          change ‖f l‖ ≤ 1 * ‖f‖
          rw [one_mul]
          exact lp.norm_apply_le_norm hp0 f l)
    have hmap : evalL (∑' d : ℕ, v d) = ∑' d : ℕ, evalL (v d) := evalL.map_tsum hsum_v
    change (∑' d : ℕ, lam (j + d, dyadicIndex (j + d) l.1) *
      dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) l.1) l.1) = evalL (∑' d : ℕ, v d)
    rw [hmap]
    congr 1 with d
    have hidx : dyadicIndex (j + d) l.1 = dyadicIndex d k := dyadicIndex_add_of_mem l.2
    rw [hidx]
    rfl
  rw [heq]
  simpa only [hv_norm] using norm_tsum_le_tsum_norm hsum_norm

private theorem ofReal_norm_localLpSlice_hi_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hpq : p < q) (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (j : ℕ) (k : ℤ) :
    ENNReal.ofReal ‖localLpSlice p j k
        (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
          dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖ ≤
      ∑' d : ℕ, ENNReal.ofReal |lam (j + d, dyadicIndex d k)| *
        ENNReal.ofReal (dyadicWeight p q (j + d)) *
        ENNReal.ofReal ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ := by
  have h1 := norm_localLpSlice_hi_le hp hpq lam hu j k
  have h2 := ENNReal.ofReal_le_ofReal h1
  refine h2.trans ?_
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  set rho : ℝ := (2 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)
  have hrho_nonneg : 0 ≤ rho := by positivity
  have hrho_lt : rho < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (inv_toReal_sub_inv_toReal_neg hpq)
  have hnonneg : ∀ d : ℕ,
      0 ≤ |lam (j + d, dyadicIndex d k)| * dyadicWeight p q (j + d) *
        ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ := fun d ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (dyadicWeight_nonneg p q (j + d))) (norm_nonneg _)
  have hsum : Summable fun d : ℕ ↦
      |lam (j + d, dyadicIndex d k)| * dyadicWeight p q (j + d) *
        ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ := by
    refine Summable.of_nonneg_of_le hnonneg (fun d ↦ ?_)
      ((summable_geometric_of_lt_one hrho_nonneg hrho_lt).mul_left (‖lam‖ * rho ^ j))
    rw [dyadicWeight_eq_rpow_pow, pow_add]
    have hlam : |lam (j + d, dyadicIndex d k)| ≤ ‖lam‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm hr0 lam (j + d, dyadicIndex d k)
    have hu_le : ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖ ≤ 1 :=
      (norm_localLpSlice_le_of_add hp j d k (u (j + d, dyadicIndex d k))).trans
        (hu.norm_localLpSlice_le (j + d, dyadicIndex d k))
    calc |lam (j + d, dyadicIndex d k)| * (rho ^ j * rho ^ d) *
          ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖
        ≤ ‖lam‖ * (rho ^ j * rho ^ d) * 1 := by gcongr
      _ = ‖lam‖ * rho ^ j * rho ^ d := by ring
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  refine le_of_eq ?_
  congr 1 with d
  rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (dyadicWeight_nonneg p q (j + d))),
    ENNReal.ofReal_mul (abs_nonneg _)]

private theorem ofReal_norm_localLpSlice_lo_le {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (a : ℕ × ℤ → ℝ) {u : ℕ × ℤ → ℤ → ℝ}
    (hu : IsUnitDyadicFamily p u) (j : ℕ) (k : ℤ) :
    ENNReal.ofReal ‖localLpSlice p j k
        (fun n ↦ ∑ m ∈ Finset.range j, a (m, dyadicIndex m n) *
          dyadicWeight p q m * u (m, dyadicIndex m n) n)‖ ≤
      ∑ m ∈ Finset.range j, ENNReal.ofReal (dyadicWeight p q m) *
        (∑ l ∈ dyadicInterval (j - m) k, (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^
          (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [localLpSlice_sum]
  calc ENNReal.ofReal ‖∑ m ∈ Finset.range j,
          localLpSlice p j k (fun n ↦ a (m, dyadicIndex m n) *
            dyadicWeight p q m * u (m, dyadicIndex m n) n)‖
      ≤ ENNReal.ofReal (∑ m ∈ Finset.range j,
          ‖localLpSlice p j k (fun n ↦ a (m, dyadicIndex m n) *
            dyadicWeight p q m * u (m, dyadicIndex m n) n)‖) :=
        ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = ∑ m ∈ Finset.range j,
          ENNReal.ofReal ‖localLpSlice p j k (fun n ↦ a (m, dyadicIndex m n) *
            dyadicWeight p q m * u (m, dyadicIndex m n) n)‖ :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ m ∈ Finset.range j, ENNReal.ofReal (dyadicWeight p q m) *
          (∑ l ∈ dyadicInterval (j - m) k, (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^
            (1 / p.toReal) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmj : m ≤ j := (Finset.mem_range.mp hm).le
        have hadd : m + (j - m) = j := Nat.add_sub_of_le hmj
        rw [norm_localLpSlice_eq hp,
          ← ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
        have hpart : ∑ n ∈ dyadicInterval j k,
            ENNReal.ofReal (|a (m, dyadicIndex m n) * dyadicWeight p q m *
              u (m, dyadicIndex m n) n| ^ p.toReal) =
            (ENNReal.ofReal (dyadicWeight p q m)) ^ p.toReal *
              ∑ l ∈ dyadicInterval (j - m) k,
                (ENNReal.ofReal |a (m, l)|) ^ p.toReal *
                  (ENNReal.ofReal ‖localLpSlice p m l (u (m, l))‖) ^ p.toReal := by
          conv_lhs => rw [← hadd]
          rw [sum_dyadicInterval_add m (j - m) k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hinner : ∑ n ∈ dyadicInterval m l,
              ENNReal.ofReal (|a (m, dyadicIndex m n) * dyadicWeight p q m *
                u (m, dyadicIndex m n) n| ^ p.toReal) =
              ((ENNReal.ofReal (dyadicWeight p q m)) ^ p.toReal *
                (ENNReal.ofReal |a (m, l)|) ^ p.toReal) *
                ∑ n ∈ dyadicInterval m l, ENNReal.ofReal (|u (m, l) n| ^ p.toReal) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hidx : dyadicIndex m n = l := mem_dyadicInterval_iff_dyadicIndex.mp hn
            rw [hidx, abs_mul, abs_mul, abs_of_nonneg (dyadicWeight_nonneg p q m),
              Real.mul_rpow (mul_nonneg (abs_nonneg _) (dyadicWeight_nonneg p q m)) (abs_nonneg _),
              Real.mul_rpow (abs_nonneg _) (dyadicWeight_nonneg p q m),
              ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (dyadicWeight_nonneg p q m) _)),
              ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (dyadicWeight_nonneg p q m) hp_pos.le]
            ring
          rw [hinner, mul_assoc]
          congr 2
          rw [norm_localLpSlice_eq hp,
            ENNReal.ofReal_rpow_of_nonneg
              (x := (∑ n ∈ dyadicInterval m l, |u (m, l) n| ^ p.toReal) ^ (1 / p.toReal))
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hp_pos.le,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one,
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        rw [hpart, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        gcongr with l _
        have hu1 : (ENNReal.ofReal ‖localLpSlice p m l (u (m, l))‖) ^ p.toReal ≤ 1 := by
          calc (ENNReal.ofReal ‖localLpSlice p m l (u (m, l))‖) ^ p.toReal
              ≤ (ENNReal.ofReal 1) ^ p.toReal :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hu.norm_localLpSlice_le (m, l)))
                  hp_pos.le
            _ = 1 := by simp
        calc (ENNReal.ofReal |a (m, l)|) ^ p.toReal *
              (ENNReal.ofReal ‖localLpSlice p m l (u (m, l))‖) ^ p.toReal
            ≤ (ENNReal.ofReal |a (m, l)|) ^ p.toReal * 1 :=
              mul_le_mul_of_nonneg_left hu1 bot_le
          _ = (ENNReal.ofReal |a (m, l)|) ^ p.toReal := mul_one _

private theorem tsum_hi_bound {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp₁ : 1 < p) (hpq : p < q) (hq : q ≠ ∞) (hr₁ : 1 < r) (hrq : r < q)
    (hdual : r⁻¹.toReal + q⁻¹.toReal < 2 * p⁻¹.toReal) :
    ∃ C_hi : ℝ≥0∞, C_hi ≠ ⊤ ∧
      ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ), IsUnitDyadicFamily p u →
        (∑' j : ℕ, ∑' k : ℤ,
          (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
                dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖) ^ r.toReal) ≤
          C_hi * (ENNReal.ofReal ‖lam‖) ^ r.toReal := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hr : r ≠ ∞ := (hrq.trans hq.lt_top).ne
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (hp₁.trans hpq)).ne' hq
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hr₁).ne' hr
  have hrR₁ : 1 < r.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr).mpr hr₁
  have hrR_lt_qR : r.toReal < q.toReal := (ENNReal.toReal_lt_toReal hr hq).mpr hrq
  have hα_neg : q⁻¹.toReal - p⁻¹.toReal < 0 := inv_toReal_sub_inv_toReal_neg hpq
  have hstep : ∀ (γ : ℝ), 0 < γ →
      ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ), IsUnitDyadicFamily p u →
        (∑' j : ℕ, ∑' k : ℤ,
          (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
                dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖) ^ r.toReal) ≤
          dampConst r.toReal γ *
            ∑' j : ℕ, ∑' d : ℕ,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
                (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
                ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
                  ∑ k ∈ dyadicInterval d l,
                    (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal := by
    intro γ hγ lam u hu
    have hhi_k : ∀ j k,
        (ENNReal.ofReal ‖localLpSlice p j k
          (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
            dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖) ^ r.toReal ≤
        dampConst r.toReal γ *
          ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
            (ENNReal.ofReal |lam (j + d, dyadicIndex d k)| *
              ENNReal.ofReal (dyadicWeight p q (j + d)) *
              ENNReal.ofReal ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖) ^ r.toReal :=
      fun j k ↦
        (ENNReal.rpow_le_rpow (ofReal_norm_localLpSlice_hi_le hp hpq lam hu j k) hr_pos.le).trans
          (tsum_rpow_le_dampConst hrR₁ hγ _)
    set a : ℕ × ℤ → ℝ := ⇑lam
    calc ∑' j : ℕ, ∑' k : ℤ,
            (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
              (ENNReal.ofReal ‖localLpSlice p j k _‖) ^ r.toReal
        ≤ ∑' j : ℕ, ∑' k : ℤ,
            (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
              (dampConst r.toReal γ *
                ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
                  (ENNReal.ofReal |a (j + d, dyadicIndex d k)| *
                    ENNReal.ofReal (dyadicWeight p q (j + d)) *
                    ENNReal.ofReal ‖localLpSlice p j k (u (j + d, dyadicIndex d k))‖) ^ r.toReal) :=
          tsum_le_tsum fun j ↦ tsum_le_tsum fun k ↦
            mul_le_mul_of_nonneg_left (hhi_k j k) bot_le
      _ = dampConst r.toReal γ *
            ∑' j : ℕ, ∑' d : ℕ,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
                (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
                ∑' l : ℤ, (ENNReal.ofReal |a (j + d, l)|) ^ r.toReal *
                  ∑ k ∈ dyadicInterval d l,
                    (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal := by
          simp_rw [mul_left_comm _ (dampConst r.toReal γ)]
          rw [← ennreal_tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [ennreal_tsum_mul_left]
          congr 1
          have hswap : (∑' k : ℤ,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
                  (ENNReal.ofReal |a (j + d, dyadicIndex d k)| *
                    ENNReal.ofReal (dyadicWeight p q (j + d)) *
                    ENNReal.ofReal ‖localLpSlice p j k
                      (u (j + d, dyadicIndex d k))‖) ^ r.toReal) =
              ∑' k : ℤ, ∑' d : ℕ,
                (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                  (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
                  (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
                  ((ENNReal.ofReal |a (j + d, dyadicIndex d k)|) ^ r.toReal *
                    (ENNReal.ofReal ‖localLpSlice p j k
                      (u (j + d, dyadicIndex d k))‖) ^ r.toReal) := by
            refine tsum_congr fun k ↦ ?_
            rw [← ennreal_tsum_mul_left]
            refine tsum_congr fun d ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
            ring
          rw [hswap, tsum_comm]
          refine tsum_congr fun d ↦ ?_
          rw [ennreal_tsum_mul_left]
          congr 1
          rw [← tsum_sum_dyadicInterval_ennreal _ d]
          refine tsum_congr fun l ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [mem_dyadicInterval_iff_dyadicIndex.mp hk]
  by_cases hpr : p.toReal ≤ r.toReal
  · set γ : ℝ := -(r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) / 2
    have hγ : 0 < γ := by
      have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
      dsimp only [γ]; linarith
    have hβ : γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := by
      have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
      dsimp only [γ]; linarith
    refine ⟨dampConst r.toReal γ * ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ + r.toReal *
        (q⁻¹.toReal - p⁻¹.toReal))),
      ENNReal.mul_ne_top (dampConst_ne_top hrR₁ hγ) (tsum_two_rpow_neg_ne_top hβ), ?_⟩
    intro lam u hu
    refine (hstep γ hγ lam u hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hinner : ∀ j d : ℕ, ∀ l : ℤ,
        ∑ k ∈ dyadicInterval d l,
          (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal ≤ 1 := by
      intro j d l
      have ht : 1 ≤ r.toReal / p.toReal := (one_le_div hp_pos).mpr hpr
      have hsum_p : ∑ k ∈ dyadicInterval d l,
          (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ p.toReal ≤ 1 := by
        rw [sum_norm_localLpSlice_rpow_eq hp j d l]
        calc (ENNReal.ofReal ‖localLpSlice p (j + d) l (u (j + d, l))‖) ^ p.toReal
            ≤ (ENNReal.ofReal 1) ^ p.toReal :=
              ENNReal.rpow_le_rpow
                (ENNReal.ofReal_le_ofReal (hu.norm_localLpSlice_le (j + d, l))) hp_pos.le
          _ = 1 := by simp
      simpa only [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne'] using
        sum_rpow_le_one_of_one_le (dyadicInterval d l)
          (fun k ↦ (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ p.toReal) ht hsum_p
    have hbd1 : (∑' j : ℕ, ∑' d : ℕ,
        (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal * (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
          (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
          ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
            ∑ k ∈ dyadicInterval d l,
              (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal) ≤
        ∑' j : ℕ, ∑' d : ℕ,
          (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal := by
      refine tsum_le_tsum fun j ↦ tsum_le_tsum fun d ↦ ?_
      have htsum_l : (∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
            ∑ k ∈ dyadicInterval d l,
              (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal) ≤
          ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal :=
        tsum_le_tsum fun l ↦ by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hinner j d l) bot_le
      have hw : (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal * (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
            (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal ≤
          (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) := by
        rw [ofReal_dyadicWeight_rpow, ofReal_dyadicWeight_rpow,
          ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        have hjnonpos : 2 * (j : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) ≤ 0 := by
          have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
      exact mul_le_mul' hw htsum_l
    refine hbd1.trans ?_
    rw [tsum_add_reindex, ← tsum_lp_abs_rpow_ennreal hr lam]
    refine (tsum_le_tsum fun m ↦ ?_).trans_eq
      (ENNReal.tsum_mul_left
        (a := ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal))))
        (f := fun m : ℕ ↦ ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal))
    have hrew : ∀ j ∈ Finset.range (m + 1), j + (m - j) = m := fun j hj ↦
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    calc ∑ j ∈ Finset.range (m + 1),
            (2 : ℝ≥0∞) ^ (((m - j : ℕ) : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) *
              ∑' l : ℤ, (ENNReal.ofReal |lam (j + (m - j), l)|) ^ r.toReal
        = (∑ j ∈ Finset.range (m + 1),
            (2 : ℝ≥0∞) ^ (((m - j : ℕ) : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ by rw [hrew j hj]
      _ = (∑ d ∈ Finset.range (m + 1),
            (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal := by
          congr 1
          refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := Finset.mem_range.mp hj₁
            have h2 := Finset.mem_range.mp hj₂
            omega
          · intro d hd
            have hd' := Finset.mem_range.mp hd
            exact ⟨m - d, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _; rfl
      _ ≤ (∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) * (γ + r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal :=
          mul_le_mul_of_nonneg_right (sum_le_tsum _) bot_le
  · push Not at hpr
    have hdual_mul : 1 + r.toReal * q⁻¹.toReal - 2 * r.toReal * p⁻¹.toReal < 0 := by
      have h1 : r.toReal * (r⁻¹.toReal + q⁻¹.toReal) < r.toReal * (2 * p⁻¹.toReal) :=
        mul_lt_mul_of_pos_left hdual hr_pos
      have hrr : r.toReal * r⁻¹.toReal = 1 := by
        rw [ENNReal.toReal_inv, mul_inv_cancel₀ hr_pos.ne']
      linarith
    set γ : ℝ := -(1 + r.toReal * q⁻¹.toReal - 2 * r.toReal * p⁻¹.toReal) / 2
    have hγ : 0 < γ := by dsimp only [γ]; linarith
    have hm_neg : 1 + r.toReal * q⁻¹.toReal - 2 * r.toReal * p⁻¹.toReal + γ < 0 := by
      dsimp only [γ]; linarith
    have hj_neg : r.toReal * q⁻¹.toReal - 1 - γ < 0 := by
      have hlt : r.toReal * q⁻¹.toReal < 1 := by
        rw [ENNReal.toReal_inv, ← div_eq_mul_inv, div_lt_one hq_pos]
        exact hrR_lt_qR
      linarith
    refine ⟨dampConst r.toReal γ * ∑' j : ℕ, (2 : ℝ≥0∞) ^ ((j : ℝ) *
        (r.toReal * q⁻¹.toReal - 1 - γ)),
      ENNReal.mul_ne_top (dampConst_ne_top hrR₁ hγ) (tsum_two_rpow_neg_ne_top hj_neg), ?_⟩
    intro lam u hu
    refine (hstep γ hγ lam u hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hinner : ∀ j d : ℕ, ∀ l : ℤ,
        ∑ k ∈ dyadicInterval d l,
          (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal ≤
          (2 : ℝ≥0∞) ^ ((d : ℝ) * (1 - r.toReal * p⁻¹.toReal)) := by
      intro j d l
      have ht0 : 0 < r.toReal / p.toReal := div_pos hr_pos hp_pos
      have ht1 : r.toReal / p.toReal < 1 := (div_lt_one hp_pos).mpr hpr
      have hsum_p : ∑ k ∈ dyadicInterval d l,
          (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ p.toReal ≤ 1 := by
        rw [sum_norm_localLpSlice_rpow_eq hp j d l]
        calc (ENNReal.ofReal ‖localLpSlice p (j + d) l (u (j + d, l))‖) ^ p.toReal
            ≤ (ENNReal.ofReal 1) ^ p.toReal :=
              ENNReal.rpow_le_rpow
                (ENNReal.ofReal_le_ofReal (hu.norm_localLpSlice_le (j + d, l))) hp_pos.le
          _ = 1 := by simp
      have hcard := sum_rpow_le_card_rpow_of_lt_one (dyadicInterval d l)
        (fun k ↦ (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ p.toReal) ht0 ht1 hsum_p
      simp only [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne', card_dyadicInterval] at hcard
      refine hcard.trans (le_of_eq ?_)
      rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ENNReal.toReal_inv, div_eq_mul_inv]
    have hbd1 : (∑' j : ℕ, ∑' d : ℕ,
        (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal * (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
          (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
          ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
            ∑ k ∈ dyadicInterval d l,
              (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal) ≤
        ∑' j : ℕ, ∑' d : ℕ,
          (2 : ℝ≥0∞) ^ ((j : ℝ) * (r.toReal * q⁻¹.toReal - 1 - γ)) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal := by
      refine tsum_le_tsum fun j ↦ tsum_le_tsum fun d ↦ ?_
      have htsum_l : (∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
            ∑ k ∈ dyadicInterval d l,
              (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal) ≤
          (2 : ℝ≥0∞) ^ ((d : ℝ) * (1 - r.toReal * p⁻¹.toReal)) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal := by
        calc ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
              ∑ k ∈ dyadicInterval d l,
                (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal
            ≤ ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
                (2 : ℝ≥0∞) ^ ((d : ℝ) * (1 - r.toReal * p⁻¹.toReal)) :=
              tsum_le_tsum fun l ↦ mul_le_mul_of_nonneg_left (hinner j d l) bot_le
          _ = (2 : ℝ≥0∞) ^ ((d : ℝ) * (1 - r.toReal * p⁻¹.toReal)) *
                ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal :=
              (ennreal_tsum_mul_right _ _).trans (mul_comm _ _)
      calc (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal * (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
              (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
              ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal *
                ∑ k ∈ dyadicInterval d l,
                  (ENNReal.ofReal ‖localLpSlice p j k (u (j + d, l))‖) ^ r.toReal
          ≤ ((ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal * (2 : ℝ≥0∞) ^ ((d : ℝ) * γ) *
              (ENNReal.ofReal (dyadicWeight p q (j + d))) ^ r.toReal *
              (2 : ℝ≥0∞) ^ ((d : ℝ) * (1 - r.toReal * p⁻¹.toReal))) *
              ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal := by
            conv_rhs => rw [mul_assoc, mul_assoc, mul_assoc]
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htsum_l bot_le) bot_le) bot_le
        _ ≤ (2 : ℝ≥0∞) ^ ((j : ℝ) * (r.toReal * q⁻¹.toReal - 1 - γ)) *
              ∑' l : ℤ, (ENNReal.ofReal |lam (j + d, l)|) ^ r.toReal := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [ofReal_dyadicWeight_rpow, ofReal_dyadicWeight_rpow,
              ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
              ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
              ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            have hmnonpos : ((j : ℝ) + (d : ℝ)) *
                (1 + r.toReal * q⁻¹.toReal - 2 * r.toReal * p⁻¹.toReal + γ) ≤ 0 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) d]
            linarith
    refine hbd1.trans ?_
    rw [tsum_add_reindex, ← tsum_lp_abs_rpow_ennreal hr lam, ← ennreal_tsum_mul_left]
    refine tsum_le_tsum fun m ↦ ?_
    have hrew : ∀ j ∈ Finset.range (m + 1), j + (m - j) = m := fun j hj ↦
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    calc ∑ j ∈ Finset.range (m + 1),
            (2 : ℝ≥0∞) ^ ((j : ℝ) * (r.toReal * q⁻¹.toReal - 1 - γ)) *
              ∑' l : ℤ, (ENNReal.ofReal |lam (j + (m - j), l)|) ^ r.toReal
        = (∑ j ∈ Finset.range (m + 1),
            (2 : ℝ≥0∞) ^ ((j : ℝ) * (r.toReal * q⁻¹.toReal - 1 - γ))) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ by rw [hrew j hj]
      _ ≤ (∑' j : ℕ, (2 : ℝ≥0∞) ^ ((j : ℝ) * (r.toReal * q⁻¹.toReal - 1 - γ))) *
            ∑' l : ℤ, (ENNReal.ofReal |lam (m, l)|) ^ r.toReal :=
          mul_le_mul_of_nonneg_right (sum_le_tsum _) bot_le

private theorem tsum_lo_bound {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp₁ : 1 < p) (hpq : p < q) (hq : q ≠ ∞) (hr₁ : 1 < r) (hrq : r < q) :
    ∃ C_lo : ℝ≥0∞, C_lo ≠ ⊤ ∧
      ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ), IsUnitDyadicFamily p u →
        (∑' j : ℕ, ∑' k : ℤ,
          (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑ m ∈ Finset.range j, lam (m, dyadicIndex m n) *
                dyadicWeight p q m * u (m, dyadicIndex m n) n)‖) ^ r.toReal) ≤
          C_lo * (ENNReal.ofReal ‖lam‖) ^ r.toReal := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hr : r ≠ ∞ := (hrq.trans hq.lt_top).ne
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (hp₁.trans hpq)).ne' hq
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hr₁).ne' hr
  have hrR₁ : 1 < r.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr).mpr hr₁
  have hrR_lt_qR : r.toReal < q.toReal := (ENNReal.toReal_lt_toReal hr hq).mpr hrq
  have hα_neg : q⁻¹.toReal - p⁻¹.toReal < 0 := inv_toReal_sub_inv_toReal_neg hpq
  have hstep : ∀ (γ : ℝ), 0 < γ →
      ∀ (a : ℕ × ℤ → ℝ) (u : ℕ × ℤ → ℤ → ℝ), IsUnitDyadicFamily p u →
        (∑' j : ℕ, ∑' k : ℤ,
          (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑ m ∈ Finset.range j, a (m, dyadicIndex m n) *
                dyadicWeight p q m * u (m, dyadicIndex m n) n)‖) ^ r.toReal) ≤
          dampConst r.toReal γ *
            ∑' j : ℕ, ∑ m ∈ Finset.range j,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
                (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
                ∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
                  (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal) := by
    intro γ hγ a u hu
    calc ∑' j : ℕ, ∑' k : ℤ,
            (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
              (ENNReal.ofReal ‖localLpSlice p j k _‖) ^ r.toReal
        ≤ ∑' j : ℕ, ∑' k : ℤ,
            (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
              (dampConst r.toReal γ *
                ∑ m ∈ Finset.range j, (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
                  (ENNReal.ofReal (dyadicWeight p q m) *
                    (∑ l ∈ dyadicInterval (j - m) k,
                      (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (1 / p.toReal)) ^ r.toReal) := by
          refine tsum_le_tsum fun j ↦ tsum_le_tsum fun k ↦
            mul_le_mul_of_nonneg_left ?_ bot_le
          exact (ENNReal.rpow_le_rpow (ofReal_norm_localLpSlice_lo_le hp a hu j k) hr_pos.le).trans
            (finset_range_rpow_le_dampConst hrR₁ hγ j _)
      _ = dampConst r.toReal γ *
            ∑' j : ℕ, ∑ m ∈ Finset.range j,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
                (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
                ∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
                  (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal) := by
          simp_rw [mul_left_comm _ (dampConst r.toReal γ)]
          rw [← ennreal_tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [ennreal_tsum_mul_left]
          congr 1
          have hpull : ∀ k : ℤ,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                ∑ m ∈ Finset.range j, (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
                  (ENNReal.ofReal (dyadicWeight p q m) *
                    (∑ l ∈ dyadicInterval (j - m) k,
                      (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (1 / p.toReal)) ^ r.toReal =
              ∑ m ∈ Finset.range j,
                ((ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                  (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
                  (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ)) *
                  (∑ l ∈ dyadicInterval (j - m) k,
                    (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal) := by
            intro k
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div]
            ring
          simp_rw [hpull]
          rw [ennreal_tsum_finset_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← ennreal_tsum_mul_left]
  by_cases hrp : r.toReal ≤ p.toReal
  · set γ : ℝ := -(r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) / 2
    have hγ : 0 < γ := by
      have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
      dsimp only [γ]; linarith
    have hβ : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) + γ < 0 := by
      have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
      dsimp only [γ]; linarith
    refine ⟨dampConst r.toReal γ * ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) *
        (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) + γ)),
      ENNReal.mul_ne_top (dampConst_ne_top hrR₁ hγ) (tsum_two_rpow_neg_ne_top hβ), ?_⟩
    intro lam u hu
    set a : ℕ × ℤ → ℝ := ⇑lam
    refine (hstep γ hγ a u hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have ht0 : 0 < r.toReal / p.toReal := div_pos hr_pos hp_pos
    have ht1 : r.toReal / p.toReal ≤ 1 := (div_le_one hp_pos).mpr hrp
    have hbd1 : (∑' j : ℕ, ∑ m ∈ Finset.range j,
        (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
          (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
          (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
          ∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
            (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
        ∑' j : ℕ, ∑ m ∈ Finset.range j,
          (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
            (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
            ∑' l : ℤ, (ENNReal.ofReal |a (m, l)|) ^ r.toReal := by
      refine tsum_le_tsum fun j ↦ Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left ?_ bot_le
      calc ∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
              (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal)
          ≤ ∑' k : ℤ, ∑ l ∈ dyadicInterval (j - m) k,
              ((ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal) :=
            tsum_le_tsum fun k ↦ rpow_sum_le_sum_rpow_of_le_one _ _ ht0 ht1
        _ = ∑' k : ℤ, ∑ l ∈ dyadicInterval (j - m) k,
              (ENNReal.ofReal |a (m, l)|) ^ r.toReal := by
            simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']
        _ = ∑' l : ℤ, (ENNReal.ofReal |a (m, l)|) ^ r.toReal :=
            tsum_sum_dyadicInterval_ennreal _ (j - m)
    refine hbd1.trans ?_
    rw [tsum_range_reindex, ← tsum_lp_abs_rpow_ennreal hr lam, ← ennreal_tsum_mul_left]
    refine tsum_le_tsum fun m ↦ ?_
    rw [ennreal_tsum_mul_right]
    refine mul_le_mul_of_nonneg_right (tsum_le_tsum fun d ↦ ?_) bot_le
    have hsub : m + d + 1 - m = d + 1 := by omega
    rw [hsub, ofReal_dyadicWeight_rpow, ofReal_dyadicWeight_rpow,
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have hm_nonpos : 2 * (m : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) ≤ 0 := by
      have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  · push Not at hrp
    have hrq_neg : r.toReal * q⁻¹.toReal - 1 < 0 := by
      rw [ENNReal.toReal_inv, ← div_eq_mul_inv, sub_neg, div_lt_one hq_pos]
      exact hrR_lt_qR
    set γ : ℝ := -(r.toReal * q⁻¹.toReal - 1) / 2
    have hγ : 0 < γ := by dsimp only [γ]; linarith
    have hβ : r.toReal * q⁻¹.toReal - 1 + γ < 0 := by dsimp only [γ]; linarith
    refine ⟨dampConst r.toReal γ * ∑' d : ℕ, (2 : ℝ≥0∞) ^ ((d : ℝ) *
        (r.toReal * q⁻¹.toReal - 1 + γ)),
      ENNReal.mul_ne_top (dampConst_ne_top hrR₁ hγ) (tsum_two_rpow_neg_ne_top hβ), ?_⟩
    intro lam u hu
    set a : ℕ × ℤ → ℝ := ⇑lam
    refine (hstep γ hγ a u hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hθ : 1 ≤ r.toReal / p.toReal := (one_le_div hp_pos).mpr hrp.le
    have hbd1 : (∑' j : ℕ, ∑ m ∈ Finset.range j,
        (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
          (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
          (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
          ∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
            (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
        ∑' j : ℕ, ∑ m ∈ Finset.range j,
          ((ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal (dyadicWeight p q m)) ^ r.toReal *
            (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * γ) *
            (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * (r.toReal * p⁻¹.toReal - 1))) *
            ∑' l : ℤ, (ENNReal.ofReal |a (m, l)|) ^ r.toReal := by
      refine tsum_le_tsum fun j ↦ Finset.sum_le_sum fun m _ ↦ ?_
      have hk_bd : (∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
              (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
            (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * (r.toReal * p⁻¹.toReal - 1)) *
              ∑' l : ℤ, (ENNReal.ofReal |a (m, l)|) ^ r.toReal := by
        calc ∑' k : ℤ, (∑ l ∈ dyadicInterval (j - m) k,
                (ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal)
            ≤ ∑' k : ℤ, ((dyadicInterval (j - m) k).card : ℝ≥0∞) ^ (r.toReal / p.toReal - 1) *
                ∑ l ∈ dyadicInterval (j - m) k,
                  ((ENNReal.ofReal |a (m, l)|) ^ p.toReal) ^ (r.toReal / p.toReal) :=
              tsum_le_tsum fun k ↦
                ENNReal.rpow_sum_le_const_mul_sum_rpow (dyadicInterval (j - m) k) _ hθ
          _ = (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * (r.toReal * p⁻¹.toReal - 1)) *
                ∑' k : ℤ, ∑ l ∈ dyadicInterval (j - m) k,
                  (ENNReal.ofReal |a (m, l)|) ^ r.toReal := by
              simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne', card_dyadicInterval]
              rw [ennreal_tsum_mul_left]
              congr 1
              rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
                ENNReal.toReal_inv, div_eq_mul_inv]
          _ = (2 : ℝ≥0∞) ^ (((j - m : ℕ) : ℝ) * (r.toReal * p⁻¹.toReal - 1)) *
                ∑' l : ℤ, (ENNReal.ofReal |a (m, l)|) ^ r.toReal := by
              rw [tsum_sum_dyadicInterval_ennreal]
      conv_rhs => rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hk_bd bot_le
    refine hbd1.trans ?_
    rw [tsum_range_reindex, ← tsum_lp_abs_rpow_ennreal hr lam, ← ennreal_tsum_mul_left]
    refine tsum_le_tsum fun m ↦ ?_
    rw [ennreal_tsum_mul_right]
    refine mul_le_mul_of_nonneg_right (tsum_le_tsum fun d ↦ ?_) bot_le
    have hsub : m + d + 1 - m = d + 1 := by omega
    rw [hsub, ofReal_dyadicWeight_rpow, ofReal_dyadicWeight_rpow,
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have hm_nonpos : 2 * (m : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) ≤ 0 := by
      have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) < 0 := mul_neg_of_pos_of_neg hr_pos hα_neg
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith

/-- Sharp boundedness of dyadic synthesis: if $1 < p < q < \infty$, $1 < r < q$, and
$1/r + 1/q < 2/p$, then there exists $C > 0$ depending only on $(p, q, r)$ such that for every
$\lambda \in \ell^r(\mathcal{D})$ and every unit-normalized dyadic $\ell^p$-family $u$, the
synthesized sequence belongs to $\ell^p_{q, r}(\mathbb{Z})$ with norm at most $C \|\lambda\|$. -/
theorem exists_const_dyadicSynthesis_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp₁ : 1 < p) (hpq : p < q) (hq : q ≠ ∞) (hr₁ : 1 < r) (hrq : r < q)
    (hdual : r⁻¹.toReal + q⁻¹.toReal < 2 * p⁻¹.toReal) :
    ∃ C > (0 : ℝ), ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily p u →
      ∃ hx : MemBourgainMorrey p q r (dyadicSynthesis p q (⇑lam) u),
        ‖(⟨dyadicSynthesis p q (⇑lam) u, hx⟩ : BourgainMorreySeq p q r)‖ ≤ C * ‖lam‖ := by
  have hr : r ≠ ∞ := (hrq.trans hq.lt_top).ne
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hr₁).ne' hr
  have hrR₁ : 1 ≤ r.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hr).mpr hr₁.le
  obtain ⟨C_hi, hC_hi_top, hhi⟩ := tsum_hi_bound hp₁ hpq hq hr₁ hrq hdual
  obtain ⟨C_lo, hC_lo_top, hlo⟩ := tsum_lo_bound hp₁ hpq hq hr₁ hrq
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (r.toReal - 1) * (C_hi + C_lo)
  have hK_ne_top : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hrR₁) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hC_hi_top, hC_lo_top⟩)
  set C : ℝ := (K.toReal + 1) ^ (1 / r.toReal)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hK_le : K ≤ ENNReal.ofReal (C ^ r.toReal) := by
    have hCr : C ^ r.toReal = K.toReal + 1 := by
      dsimp only [C]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK_ne_top).symm
      _ ≤ ENNReal.ofReal (C ^ r.toReal) := ENNReal.ofReal_le_ofReal (by rw [hCr]; linarith)
  refine ⟨C, hC_pos, fun lam u hu ↦ ?_⟩
  set x : ℤ → ℝ := dyadicSynthesis p q (⇑lam) u
  have hsplit : ∀ (j : ℕ) (k : ℤ),
      (ENNReal.ofReal ‖dyadicSlice p q x (j, k)‖) ^ r.toReal ≤
        (2 : ℝ≥0∞) ^ (r.toReal - 1) *
          ((ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑ m ∈ Finset.range j, lam (m, dyadicIndex m n) *
                dyadicWeight p q m * u (m, dyadicIndex m n) n)‖) ^ r.toReal +
          (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
            (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
                dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖) ^ r.toReal) := by
    intro j k
    have hx_split : x = (fun n ↦ ∑ m ∈ Finset.range j, lam (m, dyadicIndex m n) *
        dyadicWeight p q m * u (m, dyadicIndex m n) n) +
      (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
        dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n) := by
      ext n
      obtain ⟨hval, hsum⟩ := dyadicSynthesis_eq_tsum_scale hpq lam hu n
      dsimp only [x]
      rw [hval, ← hsum.sum_add_tsum_nat_add j]
      simp only [Pi.add_apply, Nat.add_comm _ j]
    have htri : ‖localLpSlice p j k x‖ ≤
        ‖localLpSlice p j k (fun n ↦ ∑ m ∈ Finset.range j, lam (m, dyadicIndex m n) *
          dyadicWeight p q m * u (m, dyadicIndex m n) n)‖ +
        ‖localLpSlice p j k (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
          dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖ := by
      conv_lhs => rw [hx_split, localLpSlice_add]
      exact norm_add_le _ _
    rw [norm_dyadicSlice_eq_weight_mul_localLpSlice,
      ENNReal.ofReal_mul (dyadicWeight_nonneg p q j),
      ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    have hrpow_tri : (ENNReal.ofReal ‖localLpSlice p j k x‖) ^ r.toReal ≤
        (2 : ℝ≥0∞) ^ (r.toReal - 1) *
          ((ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑ m ∈ Finset.range j, lam (m, dyadicIndex m n) *
                dyadicWeight p q m * u (m, dyadicIndex m n) n)‖) ^ r.toReal +
          (ENNReal.ofReal ‖localLpSlice p j k
              (fun n ↦ ∑' d : ℕ, lam (j + d, dyadicIndex (j + d) n) *
                dyadicWeight p q (j + d) * u (j + d, dyadicIndex (j + d) n) n)‖) ^ r.toReal) := by
      calc (ENNReal.ofReal ‖localLpSlice p j k x‖) ^ r.toReal
          ≤ (ENNReal.ofReal ‖localLpSlice p j k _‖ + ENNReal.ofReal ‖localLpSlice p j k _‖) ^
              r.toReal := by
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htri) hr_pos.le
        _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hrR₁
    calc (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
          (ENNReal.ofReal ‖localLpSlice p j k x‖) ^ r.toReal
        ≤ (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal * _ :=
          mul_le_mul_of_nonneg_left hrpow_tri bot_le
      _ = _ := by ring
  have htsum_enn : ∑' jk : ℕ × ℤ, ENNReal.ofReal (‖dyadicSlice p q x jk‖ ^ r.toReal) ≤
      ENNReal.ofReal ((C * ‖lam‖) ^ r.toReal) := by
    calc ∑' jk : ℕ × ℤ, ENNReal.ofReal (‖dyadicSlice p q x jk‖ ^ r.toReal)
        = ∑' j : ℕ, ∑' k : ℤ, (ENNReal.ofReal ‖dyadicSlice p q x (j, k)‖) ^ r.toReal := by
          rw [tsum_prod']
          refine tsum_congr fun j ↦ tsum_congr fun k ↦ ?_
          exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le).symm
      _ ≤ ∑' j : ℕ, ∑' k : ℤ, (2 : ℝ≥0∞) ^ (r.toReal - 1) *
            ((ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
              (ENNReal.ofReal ‖localLpSlice p j k _‖) ^ r.toReal +
            (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
              (ENNReal.ofReal ‖localLpSlice p j k _‖) ^ r.toReal) :=
          tsum_le_tsum fun j ↦ tsum_le_tsum fun k ↦ hsplit j k
      _ = (2 : ℝ≥0∞) ^ (r.toReal - 1) *
            ((∑' j : ℕ, ∑' k : ℤ,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                (ENNReal.ofReal ‖localLpSlice p j k _‖) ^ r.toReal) +
            (∑' j : ℕ, ∑' k : ℤ,
              (ENNReal.ofReal (dyadicWeight p q j)) ^ r.toReal *
                (ENNReal.ofReal ‖localLpSlice p j k _‖) ^ r.toReal)) := by
          rw [← ennreal_tsum_add, ← ennreal_tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [← ennreal_tsum_add, ← ennreal_tsum_mul_left]
      _ ≤ (2 : ℝ≥0∞) ^ (r.toReal - 1) *
            (C_lo * (ENNReal.ofReal ‖lam‖) ^ r.toReal +
              C_hi * (ENNReal.ofReal ‖lam‖) ^ r.toReal) :=
          mul_le_mul_of_nonneg_left (add_le_add (hlo lam u hu) (hhi lam u hu)) bot_le
      _ = K * (ENNReal.ofReal ‖lam‖) ^ r.toReal := by
          dsimp only [K]; ring
      _ ≤ ENNReal.ofReal (C ^ r.toReal) * (ENNReal.ofReal ‖lam‖) ^ r.toReal :=
          mul_le_mul_of_nonneg_right hK_le bot_le
      _ = ENNReal.ofReal ((C * ‖lam‖) ^ r.toReal) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg lam) hr_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          exact (Real.mul_rpow hC_pos.le (norm_nonneg lam)).symm
  have hfin : ∀ s : Finset (ℕ × ℤ),
      ∑ jk ∈ s, ‖dyadicSlice p q x jk‖ ^ r.toReal ≤ (C * ‖lam‖) ^ r.toReal := by
    intro s
    have h1 : ENNReal.ofReal (∑ jk ∈ s, ‖dyadicSlice p q x jk‖ ^ r.toReal) ≤
        ENNReal.ofReal ((C * ‖lam‖) ^ r.toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact (sum_le_tsum s).trans htsum_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hsum : Summable fun jk : ℕ × ℤ ↦ ‖dyadicSlice p q x jk‖ ^ r.toReal :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin
  have hx : MemBourgainMorrey p q r x := by
    rw [memBourgainMorrey_def]
    exact (memℓp_gen_iff hr_pos).mpr hsum
  refine ⟨hx, ?_⟩
  have htsum_le : ∑' jk : ℕ × ℤ, ‖dyadicSlice p q x jk‖ ^ r.toReal ≤ (C * ‖lam‖) ^ r.toReal :=
    hsum.tsum_le_of_sum_le hfin
  have hnorm_eq : ‖(⟨x, hx⟩ : BourgainMorreySeq p q r)‖ =
      (∑' jk : ℕ × ℤ, ‖dyadicSlice p q x jk‖ ^ r.toReal) ^ (1 / r.toReal) := by
    rw [← BourgainMorreySeq.norm_toDyadicLp, lp.norm_eq_tsum_rpow hr_pos]
    rfl
  rw [hnorm_eq]
  calc (∑' jk : ℕ × ℤ, ‖dyadicSlice p q x jk‖ ^ r.toReal) ^ (1 / r.toReal)
      ≤ ((C * ‖lam‖) ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le (by positivity)
    _ = C * ‖lam‖ := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]

/-- Specialization of `exists_const_dyadicSynthesis_le` to the regime $1 < p \le r < q < \infty$,
where the dual condition $1/r + 1/q < 2/p$ holds automatically. -/
theorem exists_const_dyadicSynthesis_le_of_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp₁ : 1 < p) (hpr : p ≤ r) (hrq : r < q) (hq : q ≠ ∞) :
    ∃ C > (0 : ℝ), ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily p u →
      ∃ hx : MemBourgainMorrey p q r (dyadicSynthesis p q (⇑lam) u),
        ‖(⟨dyadicSynthesis p q (⇑lam) u, hx⟩ : BourgainMorreySeq p q r)‖ ≤ C * ‖lam‖ := by
  have hpq : p < q := hpr.trans_lt hrq
  have hr₁ : 1 < r := hp₁.trans_le hpr
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hle : r⁻¹.toReal ≤ p⁻¹.toReal :=
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_le_inv.mpr hpr)
  have hlt : q⁻¹.toReal < p⁻¹.toReal := sub_neg.mp (inv_toReal_sub_inv_toReal_neg hpq)
  exact exists_const_dyadicSynthesis_le hp₁ hpq hq hr₁ hrq (by linarith)

end PositiveTheorem

end Papers.arxiv_2602_00322
