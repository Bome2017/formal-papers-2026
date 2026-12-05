module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Positivity

/-!
# Extremal Power-Avoiding Sets, $d$-Free Kernels, and Two-Height Polytopes

Formalization of Sections 1–2 and two-height polytope definitions of Quan-Hui Yang and Lilu Zhao,
*Products of Two Integers Avoiding Perfect Powers* (`arXiv:2608.11921`).

## Main declarations
- **Extremal sets**: `isTrivialPowerSolution`, `isTrivialPowerSolution_iff_forall_dvd`,
  `not_isTrivialPowerSolution_of_lt`, `NoDistinctPowerProd`, `NoNontrivialPowerProd`,
  `noDistinctPowerProd_of_noNontrivialPowerProd`, `powerAvoidMaxDistinct`, `powerAvoidMaxRepeat`,
  `powerAvoidMaxDistinct_le`, `powerAvoidMaxRepeat_le`, `card_le_powerAvoidMaxDistinct`,
  `card_le_powerAvoidMaxRepeat`, `exists_card_eq_powerAvoidMaxDistinct`,
  `exists_card_eq_powerAvoidMaxRepeat`, `powerAvoidMaxRepeat_le_powerAvoidMaxDistinct`,
  `noDistinctPowerProd_two_iff`, `noNontrivialPowerProd_two_iff`, `fjkpsProblem35`,
  `fjkpsProblem34`.
- **$d$-free kernels & formulas**: `IsDFree`, `dfreeKernel`, `compKernel`, `kernelCriterion`,
  `kernelOrbit`, `card_kernelOrbit`, `boundedPairKernelCount`, `selfCompKernelCount`,
  `selfCompKernelCount_odd`, `selfCompKernelCount_even`, `sub_powerAvoidMaxRepeat_eq`,
  `sub_powerAvoidMaxRepeat_eq_real`, `sub_powerAvoidMaxDistinct_eq`,
  `sub_powerAvoidMaxDistinct_eq_real`, `powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat`,
  `powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_odd`,
  `powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_even`.
- **Two-height polytope**: `twoHeightPolytope`, `twoHeightJacobian`, `alphaConst`,
  `twoHeightRegion`, `twoHeightJacobian_pos`, `twoHeightPolytope_nonempty`,
  `euclideanHausdorffMeasure_twoHeightPolytope_pos`,
  `euclideanHausdorffMeasure_twoHeightPolytope_ne_top`, `alphaConst_pos`.

## Source correspondence & errata
- Section 1 (`lines 110–195`) & Section 4 (`lines 482–489`): `isTrivialPowerSolution`,
  `NoDistinctPowerProd`, `NoNontrivialPowerProd`, `powerAvoidMaxDistinct`,
  `powerAvoidMaxRepeat`, `\eqref{eq:polytope}`, `\eqref{eq:alpha}`, `\eqref{eq:defineRd}`,
  `\eqref{eq:exactdifference}`.
- Section 2 (`lines 237–355`): `IsDFree`, `dfreeKernel`, `compKernel`, `\eqref{eq:classes}`,
  `\eqref{eq:Kddef}`, `\eqref{eq:Eddef}`,
  `\label{prop:exact}`. Source discrepancies: none. -/

@[expose] public section

namespace Papers.arxiv_2608_11921

open Filter MeasureTheory
open scoped ArithmeticFunction.Moebius Topology

section ExtremalFunctions

/-- A multiset `m` is a trivial $d$-th-power solution if `m = d • B` for some multiset `B`. -/
def isTrivialPowerSolution (d : ℕ) (m : Multiset ℕ) : Prop := ∃ B : Multiset ℕ, m = d • B

theorem isTrivialPowerSolution_iff_forall_dvd (d : ℕ) (m : Multiset ℕ) :
    isTrivialPowerSolution d m ↔ ∀ a ∈ m, d ∣ m.count a := by
  classical constructor
  · rintro ⟨B, rfl⟩ a _; simp [Multiset.count_nsmul]
  · intro h; refine ⟨∑ a ∈ m.toFinset, (m.count a / d) • ({a} : Multiset ℕ), ?_⟩
    ext x; rw [Multiset.count_nsmul, Multiset.count_sum']
    simp only [Multiset.count_nsmul, Multiset.count_singleton]
    by_cases hx : x ∈ m
    · rw [Finset.sum_eq_single x (fun _ _ hbx ↦ by simp [Ne.symm hbx])
        (fun hnx ↦ absurd (Multiset.mem_toFinset.mpr hx) hnx)]
      simp only [↓reduceIte, mul_one]; exact (Nat.mul_div_cancel' (h x hx)).symm
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Eq.symm (mul_eq_zero_of_right d (Finset.sum_eq_zero fun b hb ↦ by
        simp [show x ≠ b from fun hEq ↦ hx (Multiset.mem_toFinset.mp (hEq ▸ hb))]))
/-- Any nonempty multiset of cardinality strictly less than `d` is not trivial. -/
theorem not_isTrivialPowerSolution_of_lt {d : ℕ} {m : Multiset ℕ} (hm1 : 1 ≤ m.card)
    (hmd : m.card < d) : ¬ isTrivialPowerSolution d m := by
  rintro ⟨B, rfl⟩; rw [Multiset.card_nsmul] at hm1 hmd
  rcases Nat.eq_zero_or_pos B.card with h0 | _
  · simp [h0] at hm1
  · nlinarith
/-- A finite set `A` has no distinct $k$-tuple whose product is a positive $d$-th power. -/
def NoDistinctPowerProd (k d : ℕ) (A : Finset ℕ) : Prop :=
  ¬ ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, a i ∈ A) ∧ ∃ x : ℕ, 0 < x ∧ ∏ i, a i = x ^ d
/-- A finite set `A` has no nontrivial $k$-tuple whose product is a positive $d$-th power. -/
def NoNontrivialPowerProd (k d : ℕ) (A : Finset ℕ) : Prop :=
  ¬ ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ ¬ isTrivialPowerSolution d (Finset.univ.val.map a) ∧
    ∃ x : ℕ, 0 < x ∧ ∏ i, a i = x ^ d
/-- For `1 ≤ k` and `2 ≤ d`, `NoNontrivialPowerProd k d A` implies `NoDistinctPowerProd k d A`. -/
theorem noDistinctPowerProd_of_noNontrivialPowerProd {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    {A : Finset ℕ} (hA : NoNontrivialPowerProd k d A) : NoDistinctPowerProd k d A := by
  rintro ⟨a, hmono, ha, x, hx, hprod⟩; refine hA ⟨a, ha, ?_, x, hx, hprod⟩
  rw [isTrivialPowerSolution_iff_forall_dvd]; intro hfor; let i0 : Fin k := ⟨0, hk⟩
  have hdvd := hfor (a i0) (Multiset.mem_map.mpr ⟨i0, Finset.mem_univ i0, rfl⟩)
  have hcnt : (Finset.univ.val.map a).count (a i0) = 1 := by
    classical rw [Multiset.count_map_eq_count' a _ hmono.injective]; simp
  rw [hcnt] at hdvd; exact absurd (Nat.le_of_dvd zero_lt_one hdvd) (by omega)
/-- The extremal size $F_{k,d}(n)$: largest `A ⊆ {1, ..., n}` with `NoDistinctPowerProd k d A`. -/
noncomputable def powerAvoidMaxDistinct (k d n : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 n).powerset.filter (NoDistinctPowerProd k d)).sup Finset.card
/-- The extremal size $f_{k,d}(n)$: largest `A ⊆ {1, ..., n}` with `NoNontrivialPowerProd k d A`. -/
noncomputable def powerAvoidMaxRepeat (k d n : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 n).powerset.filter (NoNontrivialPowerProd k d)).sup Finset.card
/-- Upper bound `powerAvoidMaxDistinct k d n ≤ n`. -/
theorem powerAvoidMaxDistinct_le (k d n : ℕ) : powerAvoidMaxDistinct k d n ≤ n := by
  classical
  exact Finset.sup_le fun _ hA ↦ by
    simpa using Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
/-- Upper bound `powerAvoidMaxRepeat k d n ≤ n`. -/
theorem powerAvoidMaxRepeat_le (k d n : ℕ) : powerAvoidMaxRepeat k d n ≤ n := by
  classical
  exact Finset.sup_le fun _ hA ↦ by
    simpa using Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
/-- Any `A ⊆ {1, ..., n}` with `NoDistinctPowerProd k d A` has `A.card ≤ F_{k,d}(n)`. -/
theorem card_le_powerAvoidMaxDistinct {k d n : ℕ} {A : Finset ℕ} (hAn : A ⊆ Finset.Icc 1 n)
    (hA : NoDistinctPowerProd k d A) : A.card ≤ powerAvoidMaxDistinct k d n := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAn, hA⟩)
/-- Any `A ⊆ {1, ..., n}` with `NoNontrivialPowerProd k d A` has `A.card ≤ f_{k,d}(n)`. -/
theorem card_le_powerAvoidMaxRepeat {k d n : ℕ} {A : Finset ℕ} (hAn : A ⊆ Finset.Icc 1 n)
    (hA : NoNontrivialPowerProd k d A) : A.card ≤ powerAvoidMaxRepeat k d n := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAn, hA⟩)
private lemma exists_sup_card_Icc (n : ℕ) (P : Finset ℕ → Prop) [DecidablePred P] (h0 : P ∅) :
    ∃ A ⊆ Finset.Icc 1 n, P A ∧
      A.card = ((Finset.Icc 1 n).powerset.filter P).sup Finset.card := by
  obtain ⟨A, hAm, hAx⟩ := Finset.exists_mem_eq_sup ((Finset.Icc 1 n).powerset.filter P)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), h0⟩⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hAm; exact ⟨A, hAm.1, hAm.2, hAx.symm⟩
/-- For `1 ≤ k`, `powerAvoidMaxDistinct k d n` is attained by a subset `A ⊆ {1, ..., n}`. -/
theorem exists_card_eq_powerAvoidMaxDistinct {k : ℕ} (hk : 1 ≤ k) (d n : ℕ) :
    ∃ A ⊆ Finset.Icc 1 n, NoDistinctPowerProd k d A ∧ A.card = powerAvoidMaxDistinct k d n := by
  classical
  exact exists_sup_card_Icc n (NoDistinctPowerProd k d) fun ⟨a, _, ha, _⟩ ↦
    Finset.notMem_empty _ (ha ⟨0, hk⟩)
/-- `powerAvoidMaxRepeat k d n` is attained by a subset `A ⊆ {1, ..., n}`. -/
theorem exists_card_eq_powerAvoidMaxRepeat (k d n : ℕ) :
    ∃ A ⊆ Finset.Icc 1 n, NoNontrivialPowerProd k d A ∧ A.card = powerAvoidMaxRepeat k d n := by
  classical
  exact exists_sup_card_Icc n (NoNontrivialPowerProd k d) fun ⟨a, ha, htriv, _⟩ ↦ by
    cases k with | zero => exact htriv ⟨0, by simp⟩ | succ => exact Finset.notMem_empty _ (ha 0)
/-- For `2 ≤ k` and `2 ≤ d`, `powerAvoidMaxRepeat k d n ≤ powerAvoidMaxDistinct k d n`. -/
theorem powerAvoidMaxRepeat_le_powerAvoidMaxDistinct {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (n : ℕ) : powerAvoidMaxRepeat k d n ≤ powerAvoidMaxDistinct k d n := by
  obtain ⟨A, hAn, hA, hcard⟩ := exists_card_eq_powerAvoidMaxRepeat k d n
  rw [← hcard]; exact card_le_powerAvoidMaxDistinct hAn
    (noDistinctPowerProd_of_noNontrivialPowerProd (by omega) hd hA)
theorem noDistinctPowerProd_two_iff (d : ℕ) (A : Finset ℕ) :
    NoDistinctPowerProd 2 d A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ ∃ x : ℕ, 0 < x ∧ a * b = x ^ d := by
  refine ⟨fun hA a ha b hb hab ⟨x, hx, hmul⟩ ↦ ?_, fun h ⟨f, hm, hf, x, hx, hp⟩ ↦ ?_⟩
  · have go : ∀ u v, u ∈ A → v ∈ A → u < v → u * v = x ^ d → False := fun u v hu hv huv hm ↦
      hA ⟨![u, v], fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        fun i ↦ by fin_cases i <;> assumption, x, hx, by simp [Fin.prod_univ_two, hm]⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact go a b ha hb h hmul
    · exact go b a hb ha h (mul_comm a b ▸ hmul)
  · rw [Fin.prod_univ_two] at hp
    exact h (f 0) (hf 0) (f 1) (hf 1) (hm (by decide : (0 : Fin 2) < 1)).ne ⟨x, hx, hp⟩
theorem noNontrivialPowerProd_two_iff {d : ℕ} (hd : 3 ≤ d) (A : Finset ℕ) :
    NoNontrivialPowerProd 2 d A ↔ ∀ a ∈ A, ∀ b ∈ A, ¬ ∃ x : ℕ, 0 < x ∧ a * b = x ^ d :=
  ⟨fun hA a ha b hb ⟨x, hx, hmul⟩ ↦ hA ⟨![a, b], fun i ↦ by fin_cases i <;> assumption,
      not_isTrivialPowerSolution_of_lt (by simp) (by simp; omega), x, hx,
      by simp [Fin.prod_univ_two, hmul]⟩,
    fun h ⟨f, hf, _, x, hx, hp⟩ ↦ by
      rw [Fin.prod_univ_two] at hp; exact h (f 0) (hf 0) (f 1) (hf 1) ⟨x, hx, hp⟩⟩
/-- Problem 35 of Fleiner–Juhász–Kövér–Pach–Sándor. -/
def fjkpsProblem35 : Prop :=
  ∃ c : ℝ, Tendsto
    (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 3 n) / (n : ℝ) ^ ((2 : ℝ) / 3)) atTop (𝓝 c)
/-- Problem 34 of Fleiner–Juhász–Kövér–Pach–Sándor for parameters `(k, d)`. -/
def fjkpsProblem34 (k d : ℕ) : Prop :=
  (∃ c₁ : ℝ, c₁ > 0 ∧ ∀ᶠ n : ℕ in atTop,
    c₁ * (n : ℝ) ^ ((k : ℝ) / d) ≤ (n : ℝ) - powerAvoidMaxDistinct k d n) ∧
  (∃ c₂ : ℝ, c₂ > 0 ∧ ∀ᶠ n : ℕ in atTop,
    (n : ℝ) - powerAvoidMaxRepeat k d n ≤ c₂ * (n : ℝ) ^ ((k : ℝ) / d))

end ExtremalFunctions

section DFreesAndKernels

/-- A positive integer `r` is $d$-free if `0 < r` and `r.factorization p < d` for all primes `p`. -/
def IsDFree (d r : ℕ) : Prop := 0 < r ∧ ∀ p : ℕ, p.Prime → r.factorization p < d
theorem isDFree_iff_primeFactors {d r : ℕ} :
    IsDFree d r ↔ 0 < d ∧ 0 < r ∧ ∀ p ∈ r.primeFactors, r.factorization p < d := by
  refine ⟨fun ⟨hr, hp⟩ ↦ ⟨lt_of_le_of_lt (Nat.zero_le _) (hp 2 Nat.prime_two), hr,
    fun p hpf ↦ hp p (Nat.prime_of_mem_primeFactors hpf)⟩, fun ⟨hd, hr, hpf⟩ ↦ ⟨hr, fun p _ ↦ ?_⟩⟩
  by_cases hmem : p ∈ r.primeFactors
  · exact hpf p hmem
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem; push Not at hmem
    simpa [hmem] using hd
/-- Decidability of `IsDFree d r`. -/
instance instDecidableIsDFree (d r : ℕ) : Decidable (IsDFree d r) :=
  decidable_of_iff' _ isDFree_iff_primeFactors
theorem IsDFree.pos {d r : ℕ} (hr : IsDFree d r) : 0 < r := hr.1
theorem IsDFree.ne_zero {d r : ℕ} (hr : IsDFree d r) : r ≠ 0 := hr.1.ne'
theorem IsDFree.d_pos {d r : ℕ} (hr : IsDFree d r) : 0 < d := (isDFree_iff_primeFactors.mp hr).1
theorem IsDFree.factorization_lt {d r p : ℕ} (hr : IsDFree d r) (hp : p.Prime) :
    r.factorization p < d := hr.2 p hp
theorem isDFree_one {d : ℕ} (hd : 0 < d) : IsDFree d 1 := ⟨one_pos, fun _ _ ↦ by simpa using hd⟩
theorem isDFree_two_iff_squarefree {r : ℕ} : IsDFree 2 r ↔ Squarefree r := by
  refine ⟨fun hr ↦ Nat.squarefree_of_factorization_le_one hr.ne_zero fun p ↦ ?_,
    fun hr ↦ ⟨Nat.pos_of_ne_zero hr.ne_zero, fun p _ ↦
      Nat.lt_succ_iff.mpr ((Nat.squarefree_iff_factorization_le_one hr.ne_zero).mp hr p)⟩⟩
  by_cases hp : p.Prime
  · exact Nat.lt_succ_iff.mp (hr.factorization_lt hp)
  · simp [Nat.factorization_eq_zero_of_not_prime r hp]
private lemma not_mem_pf_fac {a p : ℕ} (hp : p ∉ a.primeFactors) : a.factorization p = 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp; push Not at hp; exact hp

/-- The $d$-free kernel $\kappa_d(a) = \prod_p p^{v_p(a) \bmod d}$ (guarded on `0 < a`). -/
def dfreeKernel (d a : ℕ) : ℕ := ∏ p ∈ a.primeFactors, p ^ (a.factorization p % d)
theorem dfreeKernel_pos (d a : ℕ) : 0 < dfreeKernel d a :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
theorem dfreeKernel_ne_zero (d a : ℕ) : dfreeKernel d a ≠ 0 := (dfreeKernel_pos d a).ne'
private lemma factorization_prod_primeFactors_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (e : ℕ → ℕ) (p : ℕ) : (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  rw [Nat.factorization_prod_apply fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero,
    Finset.sum_congr rfl fun q hq ↦ by rw [(hS q hq).factorization_pow, Finsupp.single_apply]]
  split_ifs with hp
  · rw [Finset.sum_eq_single p (fun _ _ hqp ↦ by simp [hqp]) (fun h ↦ absurd hp h)]; simp
  · exact Finset.sum_eq_zero fun q hq ↦ by simp [show q ≠ p from fun hEq ↦ hp (hEq ▸ hq)]
@[simp] theorem factorization_dfreeKernel (d a p : ℕ) :
    (dfreeKernel d a).factorization p = a.factorization p % d := by
  rw [dfreeKernel, factorization_prod_primeFactors_pow (fun _ h ↦ Nat.prime_of_mem_primeFactors h)]
  split_ifs with hp
  · rfl
  · rw [not_mem_pf_fac hp, Nat.zero_mod]
/-- For `0 < d`, `dfreeKernel d a` is $d$-free. -/
theorem isDFree_dfreeKernel {d : ℕ} (hd : 0 < d) (a : ℕ) : IsDFree d (dfreeKernel d a) :=
  ⟨dfreeKernel_pos d a, fun p _ ↦ by simpa using Nat.mod_lt _ hd⟩
/-- A $d$-free integer equals its own $d$-free kernel. -/
theorem dfreeKernel_eq_self_of_isDFree {d r : ℕ} (hr : IsDFree d r) : dfreeKernel d r = r := by
  refine Nat.eq_of_factorization_eq (dfreeKernel_ne_zero d r) hr.ne_zero fun p ↦ ?_
  rw [factorization_dfreeKernel]; by_cases hp : p.Prime
  · exact Nat.mod_eq_of_lt (hr.factorization_lt hp)
  · simp [Nat.factorization_eq_zero_of_not_prime r hp]
/-- The complementary kernel $r^* = \prod_{p \mid r} p^{d - v_p(r)}$ of a $d$-free integer `r`. -/
def compKernel (d r : ℕ) : ℕ := ∏ p ∈ r.primeFactors, p ^ (d - r.factorization p)
theorem compKernel_pos (d r : ℕ) : 0 < compKernel d r :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
theorem compKernel_ne_zero (d r : ℕ) : compKernel d r ≠ 0 := (compKernel_pos d r).ne'
@[simp] theorem compKernel_one (d : ℕ) : compKernel d 1 = 1 := by simp [compKernel]
theorem factorization_compKernel {d r p : ℕ} :
    (compKernel d r).factorization p = if p ∈ r.primeFactors then d - r.factorization p else 0 :=
  factorization_prod_primeFactors_pow (fun _ h ↦ Nat.prime_of_mem_primeFactors h) _ p
theorem primeFactors_compKernel {d r : ℕ} (hr : IsDFree d r) :
    (compKernel d r).primeFactors = r.primeFactors := by
  ext p; rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_compKernel]
  split_ifs with hp
  · have := hr.factorization_lt (Nat.prime_of_mem_primeFactors hp); exact iff_of_true (by omega) hp
  · exact iff_of_false (by simp) hp
/-- The complementary kernel of a $d$-free integer is $d$-free. -/
theorem isDFree_compKernel {d r : ℕ} (hr : IsDFree d r) : IsDFree d (compKernel d r) := by
  refine ⟨compKernel_pos d r, fun p hp ↦ ?_⟩; rw [factorization_compKernel]
  split_ifs with hmem
  · have := hp.dvd_iff_one_le_factorization hr.ne_zero |>.mp (Nat.dvd_of_mem_primeFactors hmem)
    have := hr.factorization_lt hp; omega
  · exact hr.d_pos
/-- Complementary kernel is an involution on $d$-free integers: `(r^*)^* = r`. -/
theorem compKernel_compKernel {d r : ℕ} (hr : IsDFree d r) :
    compKernel d (compKernel d r) = r := by
  refine Nat.eq_of_factorization_eq (compKernel_ne_zero d _) hr.ne_zero fun p ↦ ?_
  rw [factorization_compKernel, primeFactors_compKernel hr, factorization_compKernel]
  split_ifs with hp
  · have := hr.factorization_lt (Nat.prime_of_mem_primeFactors hp); omega
  · exact (not_mem_pf_fac hp).symm
/-- Every positive integer `a` factors as `dfreeKernel d a * Nat.floorRoot d a ^ d`. -/
theorem eq_dfreeKernel_mul_floorRoot {d a : ℕ} (hd : 0 < d) (ha : 0 < a) :
    a = dfreeKernel d a * Nat.floorRoot d a ^ d := by
  have hrt := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hd.ne', ha.ne'⟩)
  refine Nat.eq_of_factorization_eq ha.ne'
    (mul_ne_zero (dfreeKernel_ne_zero d a) (pow_ne_zero d hrt.ne')) fun p ↦ ?_
  rw [Nat.factorization_mul (dfreeKernel_ne_zero d a) (pow_ne_zero d hrt.ne'), Finsupp.coe_add,
    Pi.add_apply, factorization_dfreeKernel, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
  exact (Nat.mod_add_div (a.factorization p) d).symm
/-- Every positive integer `a` decomposes as `dfreeKernel d a * t ^ d` for some `t > 0`. -/
theorem eq_dfreeKernel_mul_pow {d a : ℕ} (hd : 0 < d) (ha : 0 < a) :
    ∃ t : ℕ, 0 < t ∧ a = dfreeKernel d a * t ^ d :=
  ⟨Nat.floorRoot d a, Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hd.ne', ha.ne'⟩),
    eq_dfreeKernel_mul_floorRoot hd ha⟩
theorem dfreeKernel_mul_pow_eq {d r t : ℕ} (hr : IsDFree d r) (ht : 0 < t) :
    dfreeKernel d (r * t ^ d) = r := by
  refine Nat.eq_of_factorization_eq (dfreeKernel_ne_zero d _) hr.ne_zero fun p ↦ ?_
  rw [factorization_dfreeKernel, Nat.factorization_mul hr.ne_zero (pow_ne_zero d ht.ne'),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm d]
  by_cases hp : p.Prime
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hr.factorization_lt hp)]
  · simp [Nat.factorization_eq_zero_of_not_prime r hp]
/-- Uniqueness of the `r * t ^ d` decomposition when `r` is $d$-free. -/
theorem eq_of_isDFree_mul_pow_eq {d r₁ r₂ t₁ t₂ : ℕ} (hr₁ : IsDFree d r₁) (hr₂ : IsDFree d r₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (h : r₁ * t₁ ^ d = r₂ * t₂ ^ d) : r₁ = r₂ ∧ t₁ = t₂ := by
  have hr : r₁ = r₂ :=
    (dfreeKernel_mul_pow_eq hr₁ ht₁).symm.trans (h ▸ dfreeKernel_mul_pow_eq hr₂ ht₂)
  refine ⟨hr, ?_⟩; subst hr
  exact Nat.pow_left_injective hr₁.d_pos.ne' (mul_left_cancel₀ hr₁.ne_zero h)
/-- For positive `a, b` and `2 ≤ d`, `ab` is a positive $d$-th power iff
`dfreeKernel d b = compKernel d (dfreeKernel d a)`. -/
theorem kernelCriterion {d a b : ℕ} (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b) :
    (∃ x : ℕ, 0 < x ∧ a * b = x ^ d) ↔ dfreeKernel d b = compKernel d (dfreeKernel d a) := by
  have hd0 : 0 < d := by omega
  constructor
  · rintro ⟨x, _, hmul⟩
    refine Nat.eq_of_factorization_eq (dfreeKernel_ne_zero d b) (compKernel_ne_zero d _) fun p ↦ ?_
    rw [factorization_dfreeKernel, factorization_compKernel]
    have hmod : (a.factorization p + b.factorization p) % d = 0 := by
      have h' := congrArg (fun n ↦ Nat.factorization n p) hmul
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h'
      rw [h', Nat.mul_mod_right]
    split_ifs with hmem
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_dfreeKernel] at hmem
      have ha_lt := Nat.mod_lt (a.factorization p) hd0
      have hb_lt := Nat.mod_lt (b.factorization p) hd0
      rcases Nat.dvd_of_mod_eq_zero (by rwa [Nat.add_mod] at hmod) with ⟨_ | _ | k, hk⟩
      · simp at hk; omega
      · simp only [zero_add, mul_one] at hk; rw [factorization_dfreeKernel]; omega
      · have := Nat.mul_le_mul_left d (show 2 ≤ k + 2 by omega); nlinarith
    · have hm0 := not_mem_pf_fac hmem; rw [factorization_dfreeKernel] at hm0
      rwa [Nat.add_mod, hm0, zero_add, Nat.mod_mod] at hmod
  · intro hker
    have hdvd : ∀ p : ℕ, d ∣ (a * b).factorization p := fun p ↦ by
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.coe_add, Pi.add_apply]
      have hfac := congrArg (fun n ↦ n.factorization p) hker
      rw [factorization_dfreeKernel, factorization_compKernel] at hfac
      split_ifs at hfac with hmem
      · rw [factorization_dfreeKernel] at hfac
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hfac,
          Nat.add_sub_cancel' (Nat.mod_lt (a.factorization p) hd0).le, Nat.mod_self])
      · have hm0 := not_mem_pf_fac hmem; rw [factorization_dfreeKernel] at hm0
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hm0, hfac, Nat.zero_mod])
    have hab0 := mul_ne_zero ha.ne' hb.ne'
    have hrt0 := Nat.floorRoot_ne_zero.mpr ⟨hd0.ne', hab0⟩
    refine ⟨Nat.floorRoot d (a * b), Nat.pos_of_ne_zero hrt0,
      Nat.eq_of_factorization_eq hab0 (pow_ne_zero d hrt0) fun p ↦ ?_⟩
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
    exact (Nat.mul_div_cancel' (hdvd p)).symm
/-- The kernel orbit $\mathcal{C}_r(n) = \{r t^d : t \in \mathbb{N}_+,\, r t^d \le n\}$. -/
noncomputable def kernelOrbit (d r n : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 n).filter (fun a ↦ ∃ t : ℕ, 0 < t ∧ a = r * t ^ d)
theorem mem_kernelOrbit_iff {d r n a : ℕ} :
    a ∈ kernelOrbit d r n ↔ 1 ≤ a ∧ a ≤ n ∧ ∃ t : ℕ, 0 < t ∧ a = r * t ^ d := by
  classical simp [kernelOrbit, and_assoc]
theorem mem_kernelOrbit_iff_dfreeKernel {d r n a : ℕ} (hr : IsDFree d r) :
    a ∈ kernelOrbit d r n ↔ 1 ≤ a ∧ a ≤ n ∧ dfreeKernel d a = r := by
  rw [mem_kernelOrbit_iff]; refine and_congr_right fun ha1 ↦ and_congr_right fun _ ↦
    ⟨fun ⟨t, ht, h⟩ ↦ h ▸ dfreeKernel_mul_pow_eq hr ht, fun hker ↦ ?_⟩
  obtain ⟨t, ht, ha⟩ := eq_dfreeKernel_mul_pow hr.d_pos ha1; exact ⟨t, ht, by rwa [hker] at ha⟩
private lemma le_rpow_div_iff {n r t d : ℕ} (hd : 1 ≤ d) (hr : 0 < r) :
    (t : ℝ) ≤ ((n : ℝ) / r) ^ ((1 : ℝ) / d) ↔ r * t ^ d ≤ n := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg t) (by positivity)
    (Nat.cast_pos.mpr hd), Real.rpow_natCast, le_div_iff₀ (Nat.cast_pos.mpr hr),
    mul_comm, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
/-- Exact cardinality of the kernel orbit: $|\mathcal{C}_r(n)| = \lfloor (n/r)^{1/d} \rfloor$. -/
theorem card_kernelOrbit {d r : ℕ} (hd : 1 ≤ d) (hr : IsDFree d r) (n : ℕ) :
    (kernelOrbit d r n).card = ⌊((n : ℝ) / r) ^ ((1 : ℝ) / d)⌋₊ := by
  let M : ℕ := ⌊((n : ℝ) / r) ^ ((1 : ℝ) / d)⌋₊
  have hM : ∀ t : ℕ, t ≤ M ↔ r * t ^ d ≤ n := fun t ↦
    (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).trans (le_rpow_div_iff hd hr.pos)
  have himg : kernelOrbit d r n = (Finset.Icc 1 M).image (fun t ↦ r * t ^ d) :=
    Finset.ext fun a ↦ by
      rw [mem_kernelOrbit_iff, Finset.mem_image]
      exact ⟨fun ⟨_, han, t, ht, h⟩ ↦ ⟨t, Finset.mem_Icc.mpr ⟨ht, (hM t).mpr (h ▸ han)⟩, h.symm⟩,
        fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Nat.mul_pos hr.pos (pow_pos (Finset.mem_Icc.mp ht).1 d),
          (hM t).mp (Finset.mem_Icc.mp ht).2, t, (Finset.mem_Icc.mp ht).1, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦
    Nat.pow_left_injective (by omega : d ≠ 0) (mul_left_cancel₀ hr.ne_zero h)]
  simp [M]
/-- $K_d(X)$: number of $d$-free integers `r ≥ 1` with `r ≤ X` and `compKernel d r ≤ X`. -/
noncomputable def boundedPairKernelCount (d : ℕ) (X : ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 ⌊X⌋₊).filter fun r ↦ IsDFree d r ∧ (compKernel d r : ℝ) ≤ X).card
/-- $E_d(X)$: number of self-complementary $d$-free integers `r ≥ 1` with `r ≤ X`. -/
noncomputable def selfCompKernelCount (d : ℕ) (X : ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 ⌊X⌋₊).filter fun r ↦ IsDFree d r ∧ compKernel d r = r).card
/-- For odd `d ≥ 3` and `X ≥ 1`, `selfCompKernelCount d X = 1`. -/
theorem selfCompKernelCount_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {X : ℝ} (hX : 1 ≤ X) :
    selfCompKernelCount d X = 1 := by
  classical
  have heq : (Finset.Icc 1 ⌊X⌋₊).filter (fun r ↦ IsDFree d r ∧ compKernel d r = r) = {1} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨_, hr, hself⟩ ↦ ?_, fun h ↦ by
      subst h; exact ⟨⟨le_rfl, Nat.le_floor (by simpa using hX)⟩, isDFree_one (by omega),
        compKernel_one d⟩⟩
    by_contra hr1
    obtain ⟨p, hp⟩ : r.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [Nat.primeFactors_eq_empty] at hemp
      rcases hemp with rfl | rfl
      · exact hr.ne_zero rfl
      · exact hr1 rfl
    have hfac := congrArg (fun n ↦ n.factorization p) hself
    rw [factorization_compKernel, ite_eq_left hp] at hfac
    have := hr.factorization_lt (Nat.prime_of_mem_primeFactors hp)
    exact absurd ⟨r.factorization p, by omega⟩ (Nat.not_even_iff_odd.mpr hodd)
  rw [selfCompKernelCount, heq, Finset.card_singleton]
/-- For even `d ≥ 2` and `0 ≤ X`, `selfCompKernelCount d X` counts squarefree `s ≤ X^{2/d}`. -/
theorem selfCompKernelCount_even_ite {d : ℕ} (hd : 2 ≤ d) (heven : Even d) {X : ℝ} (hX : 0 ≤ X) :
    selfCompKernelCount d X =
      ∑ s ∈ Finset.Icc 1 ⌊X ^ ((2 : ℝ) / d)⌋₊, if Squarefree s then 1 else 0 := by
  classical
  obtain ⟨m, rfl⟩ := heven; have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : (2 : ℝ) / ((m + m : ℕ) : ℝ) = (m : ℝ)⁻¹ := by
    push_cast; field_simp [hm_pos.ne']; norm_num
  have hpow_le : ∀ s : ℕ, ((s ^ m : ℕ) : ℝ) ≤ X ↔
      (s : ℝ) ≤ X ^ ((2 : ℝ) / ((m + m : ℕ) : ℝ)) := fun s ↦ by
    rw [hdiv, Nat.cast_pow, ← Real.rpow_natCast,
      Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg s) hX hm_pos]
  have himg : (Finset.Icc 1 ⌊X⌋₊).filter
      (fun r ↦ IsDFree (m + m) r ∧ compKernel (m + m) r = r) =
      ((Finset.Icc 1 ⌊X ^ ((2 : ℝ) / ((m + m : ℕ) : ℝ))⌋₊).filter Squarefree).image (· ^ m) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.le_floor_iff hX,
      Nat.le_floor_iff (Real.rpow_nonneg hX _)]
    constructor
    · rintro ⟨⟨_, hrX⟩, hr, hself⟩; let s := ∏ p ∈ r.primeFactors, p
      have hs_sq := Nat.squarefree_prod_primeFactors r
      have hs_fac : ∀ p, s.factorization p = if p ∈ r.primeFactors then 1 else 0 := by
        simpa using factorization_prod_primeFactors_pow
          (fun _ h ↦ Nat.prime_of_mem_primeFactors h) (fun _ ↦ 1)
      have hrs : r = s ^ m := Nat.eq_of_factorization_eq hr.ne_zero (pow_ne_zero m hs_sq.ne_zero)
        fun p ↦ by
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hs_fac p]
          split_ifs with hp
          · have hf := congrArg (fun n ↦ n.factorization p) hself
            rw [factorization_compKernel, ite_eq_left hp] at hf
            have := hr.factorization_lt (Nat.prime_of_mem_primeFactors hp); omega
          · simp [not_mem_pf_fac hp]
      exact ⟨s, ⟨⟨Nat.pos_of_ne_zero hs_sq.ne_zero, (hpow_le s).mp (by simpa [hrs] using hrX)⟩,
        hs_sq⟩, hrs.symm⟩
    · rintro ⟨s, ⟨⟨hs1, hsX⟩, hs_sq⟩, rfl⟩; have hsm_pos : 0 < s ^ m := pow_pos hs1 m
      have hsm_df : IsDFree (m + m) (s ^ m) := ⟨hsm_pos, fun p _ ↦ by
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact (Nat.mul_le_mul_left m ((Nat.squarefree_iff_factorization_le_one hs_sq.ne_zero).mp
          hs_sq p)).trans_lt (by omega)⟩
      refine ⟨⟨hsm_pos, (hpow_le s).mpr hsX⟩, hsm_df, Nat.eq_of_factorization_eq
        (compKernel_ne_zero _ _) hsm_pos.ne' fun p ↦ ?_⟩
      rw [factorization_compKernel, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      split_ifs with hp
      · have hpp := Nat.prime_of_mem_primeFactors hp
        rw [Nat.le_antisymm ((Nat.squarefree_iff_factorization_le_one hs_sq.ne_zero).mp hs_sq p)
          (hpp.dvd_iff_one_le_factorization hs_sq.ne_zero |>.mp
            (hpp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)))]; omega
      · have hm0 := not_mem_pf_fac hp
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hm0
        exact hm0.symm
  rw [selfCompKernelCount, himg,
    Finset.card_image_of_injective _ (Nat.pow_left_injective (by omega)), Finset.card_filter]
/-- For even `d ≥ 2` and `0 ≤ X`, `selfCompKernelCount d X = ∑ s ≤ X^{2/d}, (μ s).natAbs ^ 2`. -/
theorem selfCompKernelCount_even {d : ℕ} (hd : 2 ≤ d) (heven : Even d) {X : ℝ} (hX : 0 ≤ X) :
    selfCompKernelCount d X =
      ∑ s ∈ Finset.Icc 1 ⌊X ^ ((2 : ℝ) / d)⌋₊, (μ s).natAbs ^ 2 := by
  rw [selfCompKernelCount_even_ite hd heven hX]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hμ : (μ s).natAbs = if Squarefree s then 1 else 0 := by
    zify; simp [ArithmeticFunction.abs_moebius]
  rw [hμ]; split_ifs <;> simp
/-- Real-valued version of `selfCompKernelCount_even`. -/
theorem selfCompKernelCount_even_real {d : ℕ} (hd : 2 ≤ d) (heven : Even d) {X : ℝ} (hX : 0 ≤ X) :
    (selfCompKernelCount d X : ℝ) =
      ∑ s ∈ Finset.Icc 1 ⌊X ^ ((2 : ℝ) / d)⌋₊, (μ s : ℝ) ^ 2 := by
  rw [selfCompKernelCount_even hd heven hX, Nat.cast_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
private lemma card_kernelOrbit_antitone {d r s : ℕ} (hd : 1 ≤ d) (hr : IsDFree d r)
    (hs : IsDFree d s) (hrs : r ≤ s) (n : ℕ) :
    (kernelOrbit d s n).card ≤ (kernelOrbit d r n).card := by
  rw [card_kernelOrbit hd hr n, card_kernelOrbit hd hs n]
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (Nat.cast_pos.mpr hr.pos)
      (Nat.cast_le.mpr hrs)) (by positivity))
private lemma mem_filter_dfreeKernel_le {d n a : ℕ} (hd : 1 ≤ d) (ha : a ∈ Finset.Icc 1 n) :
    dfreeKernel d a ∈ (Finset.Icc 1 n).filter (IsDFree d) := by
  obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha; obtain ⟨t, ht, ha_eq⟩ := eq_dfreeKernel_mul_pow hd ha1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(isDFree_dfreeKernel hd a).pos,
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos ht d)) (ha_eq ▸ han)⟩, isDFree_dfreeKernel hd a⟩
private lemma card_biUnion_inter_kernelOrbit {d n : ℕ} (hd : 1 ≤ d) {A : Finset ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) (R' : Finset ℕ) (hR' : ∀ r ∈ R', IsDFree d r)
    (hcover : ∀ a ∈ A, dfreeKernel d a ∈ R') : A.card = ∑ r ∈ R', (A ∩ kernelOrbit d r n).card := by
  classical
  have hdisj : (R' : Set ℕ).PairwiseDisjoint (fun r ↦ A ∩ kernelOrbit d r n) := by
    intro r₁ hr₁ r₂ hr₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a ha₁ ha₂
    have ha₁' := (mem_kernelOrbit_iff_dfreeKernel (hR' r₁ hr₁)).mp (Finset.mem_inter.mp ha₁).2
    have ha₂' := (mem_kernelOrbit_iff_dfreeKernel (hR' r₂ hr₂)).mp (Finset.mem_inter.mp ha₂).2
    exact hne (ha₁'.2.2.symm.trans ha₂'.2.2)
  have hbi : R'.biUnion (fun r ↦ A ∩ kernelOrbit d r n) = A := Finset.ext fun a ↦ by
    rw [Finset.mem_biUnion]; refine ⟨fun ⟨_, _, ha⟩ ↦ (Finset.mem_inter.mp ha).1, fun ha ↦ ?_⟩
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hAn ha)
    exact ⟨dfreeKernel d a, hcover a ha, Finset.mem_inter.mpr
      ⟨ha, (mem_kernelOrbit_iff_dfreeKernel (isDFree_dfreeKernel hd a)).mpr ⟨ha1, han, rfl⟩⟩⟩
  conv_lhs => rw [← hbi, Finset.card_biUnion hdisj]
private lemma sum_card_kernelOrbit_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ IsDFree d r ∧ P r), (kernelOrbit d r n).card) =
      ((Finset.Icc 1 n).filter fun a ↦ P (dfreeKernel d a)).card := by
  classical
  have h := card_biUnion_inter_kernelOrbit
    (A := (Finset.Icc 1 n).filter fun a ↦ P (dfreeKernel d a))
    hd (Finset.filter_subset _ _) ((Finset.Icc 1 n).filter fun r ↦ IsDFree d r ∧ P r)
    (fun _ hr ↦ (Finset.mem_filter.mp hr).2.1) fun a ha ↦ by
      have hf := mem_filter_dfreeKernel_le hd (Finset.mem_filter.mp ha).1
      rw [Finset.mem_filter] at hf ⊢; exact ⟨hf.1, hf.2, (Finset.mem_filter.mp ha).2⟩
  rw [h]; refine Finset.sum_congr rfl fun r hr ↦ ?_; congr 1; symm; rw [Finset.inter_eq_right]
  intro a ha; rw [mem_kernelOrbit_iff_dfreeKernel (Finset.mem_filter.mp hr).2.1] at ha
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha.1, ha.2.1⟩, ha.2.2 ▸ (Finset.mem_filter.mp hr).2.2⟩
private lemma card_eq_sum_inter_kernelOrbit {d n : ℕ} (hd : 1 ≤ d) {A : Finset ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) :
    A.card = ∑ r ∈ (Finset.Icc 1 n).filter (IsDFree d), (A ∩ kernelOrbit d r n).card :=
  card_biUnion_inter_kernelOrbit hd hAn _ (fun _ hr ↦ (Finset.mem_filter.mp hr).2)
    fun _ ha ↦ mem_filter_dfreeKernel_le hd (hAn ha)
private lemma sum_card_inter_kernelOrbit_le {d : ℕ} (n : ℕ) (hd : 2 ≤ d) {A : Finset ℕ}
    (hAn : A ⊆ Finset.Icc 1 n)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ ∃ x : ℕ, 0 < x ∧ a * b = x ^ d) :
    let R := (Finset.Icc 1 n).filter (IsDFree d)
    A.card ≤ (∑ r ∈ R.filter (fun r ↦ r < compKernel d r), (kernelOrbit d r n).card) +
      ∑ r ∈ R.filter (fun r ↦ compKernel d r = r), (A ∩ kernelOrbit d r n).card := by
  classical
  have hd1 : 1 ≤ d := by omega
  let R := (Finset.Icc 1 n).filter (IsDFree d)
  let R_lt := R.filter (fun r ↦ r < compKernel d r)
  let R_gt := R.filter (fun r ↦ compKernel d r < r)
  let R_in := R_lt.filter (fun r ↦ compKernel d r ≤ n)
  have hpart : A.card = (∑ r ∈ R_lt, (A ∩ kernelOrbit d r n).card) +
      (∑ r ∈ R_gt, (A ∩ kernelOrbit d r n).card) +
      ∑ r ∈ R.filter (fun r ↦ compKernel d r = r), (A ∩ kernelOrbit d r n).card := by
    have h1 := Finset.sum_filter_add_sum_filter_not R (fun r ↦ compKernel d r = r)
      (fun r ↦ (A ∩ kernelOrbit d r n).card)
    have h2 := Finset.sum_filter_add_sum_filter_not (R.filter fun r ↦ ¬ compKernel d r = r)
      (fun r ↦ r < compKernel d r) (fun r ↦ (A ∩ kernelOrbit d r n).card)
    have hf1 : (R.filter fun r ↦ ¬ compKernel d r = r).filter (fun r ↦ r < compKernel d r) =
        R_lt := Finset.ext fun r ↦ by
      simp only [R_lt, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.ne'⟩, h.2⟩⟩
    have hf2 : (R.filter fun r ↦ ¬ compKernel d r = r).filter (fun r ↦ ¬ r < compKernel d r) =
        R_gt := Finset.ext fun r ↦ by
      simp only [R_gt, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, lt_of_le_of_ne (Nat.le_of_not_lt h.2) h.1.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.ne⟩, h.2.not_gt⟩⟩
    rw [card_eq_sum_inter_kernelOrbit hd1 hAn, ← h1, ← h2, hf1, hf2]; omega
  have hbij : ∑ r ∈ R_gt, (A ∩ kernelOrbit d r n).card =
      ∑ r ∈ R_in, (A ∩ kernelOrbit d (compKernel d r) n).card := by
    refine Finset.sum_bij (fun r _ ↦ compKernel d r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_)
      (fun r hr ↦ ?_) fun r hr ↦ ?_
    · simp only [R_in, R_lt, R_gt, R, Finset.mem_filter, Finset.mem_Icc, and_assoc] at hr ⊢
      have hs := compKernel_compKernel hr.2.2.1
      exact ⟨(isDFree_compKernel hr.2.2.1).pos, hr.2.2.2.le.trans hr.2.1,
        isDFree_compKernel hr.2.2.1, by rw [hs]; exact hr.2.2.2, by rw [hs]; exact hr.2.1⟩
    · have h := congrArg (compKernel d) hEq
      rwa [compKernel_compKernel (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2,
        compKernel_compKernel (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2] at h
    · simp only [R_in, R_lt, R_gt, R, Finset.mem_filter, Finset.mem_Icc, and_assoc] at hr ⊢
      exact ⟨compKernel d r, ⟨(isDFree_compKernel hr.2.2.1).pos, hr.2.2.2.2,
        isDFree_compKernel hr.2.2.1, by rw [compKernel_compKernel hr.2.2.1]; exact hr.2.2.2.1⟩,
        compKernel_compKernel hr.2.2.1⟩
    · rw [compKernel_compKernel (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2]
  have hs1 := (Finset.sum_filter_add_sum_filter_not R_lt (fun r ↦ compKernel d r ≤ n)
    (fun r ↦ (A ∩ kernelOrbit d r n).card)).symm
  have hs2 := (Finset.sum_filter_add_sum_filter_not R_lt (fun r ↦ compKernel d r ≤ n)
    (fun r ↦ (kernelOrbit d r n).card)).symm
  have hpair : ∑ r ∈ R_in, ((A ∩ kernelOrbit d r n).card +
      (A ∩ kernelOrbit d (compKernel d r) n).card) ≤ ∑ r ∈ R_in, (kernelOrbit d r n).card := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_df := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).2
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    by_cases hne : (A ∩ kernelOrbit d r n).Nonempty
    · have hemp : A ∩ kernelOrbit d (compKernel d r) n = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          obtain ⟨a, ha⟩ := hne
          obtain ⟨haA, haO⟩ := Finset.mem_inter.mp ha; obtain ⟨hbA, hbO⟩ := Finset.mem_inter.mp hb
          rw [mem_kernelOrbit_iff_dfreeKernel hr_df] at haO
          rw [mem_kernelOrbit_iff_dfreeKernel (isDFree_compKernel hr_df)] at hbO
          exact hA a haA b hbA (fun hEq ↦ by
            have := haO.2.2.symm.trans (congrArg (dfreeKernel d) hEq |>.trans hbO.2.2); omega)
            ((kernelCriterion hd haO.1 hbO.1).mpr (by rw [hbO.2.2, haO.2.2]))
      rw [hemp, Finset.card_empty, add_zero]; exact Finset.card_le_card Finset.inter_subset_right
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_add]
      exact (Finset.card_le_card Finset.inter_subset_right).trans
        (card_kernelOrbit_antitone hd1 hr_df (isDFree_compKernel hr_df) hlt.le n)
  have hout : ∑ r ∈ R_lt.filter (fun r ↦ ¬ compKernel d r ≤ n), (A ∩ kernelOrbit d r n).card ≤
      ∑ r ∈ R_lt.filter (fun r ↦ ¬ compKernel d r ≤ n), (kernelOrbit d r n).card :=
    Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right
  rw [Finset.sum_add_distrib] at hpair; rw [hbij, hs1] at hpart
  change A.card ≤ ∑ r ∈ R_lt, (kernelOrbit d r n).card +
    ∑ r ∈ R.filter (fun r ↦ compKernel d r = r), (A ∩ kernelOrbit d r n).card
  rw [hs2]; dsimp only [R_in, R_lt, R] at hpart hpair hout ⊢; omega
private lemma powerAvoidMaxRepeat_exact_aux {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    powerAvoidMaxRepeat 2 d n =
      ∑ r ∈ ((Finset.Icc 1 n).filter (IsDFree d)).filter (fun r ↦ r < compKernel d r),
        (kernelOrbit d r n).card := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let R := (Finset.Icc 1 n).filter (IsDFree d)
  let A₀ := (Finset.Icc 1 n).filter (fun a ↦ dfreeKernel d a < compKernel d (dfreeKernel d a))
  have hA₀_ok : NoNontrivialPowerProd 2 d A₀ := by
    rw [noNontrivialPowerProd_two_iff hd]; intro a ha b hb ⟨x, hx, hmul⟩
    have hb' := (Finset.mem_filter.mp hb).2
    rw [(kernelCriterion hd2 (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1).mp ⟨x, hx, hmul⟩,
      compKernel_compKernel (isDFree_dfreeKernel hd1 a)] at hb'
    have ha' := (Finset.mem_filter.mp ha).2; omega
  have hA₀_card : A₀.card =
      ∑ r ∈ R.filter (fun r ↦ r < compKernel d r), (kernelOrbit d r n).card := by
    simpa [A₀, R, Finset.filter_filter] using
      (sum_card_kernelOrbit_eq hd1 n (fun r ↦ r < compKernel d r)).symm
  refine le_antisymm ?_ (hA₀_card ▸ card_le_powerAvoidMaxRepeat (Finset.filter_subset _ _) hA₀_ok)
  obtain ⟨A, hAn, hA, hcard⟩ := exists_card_eq_powerAvoidMaxRepeat 2 d n
  rw [noNontrivialPowerProd_two_iff hd] at hA
  have hle := sum_card_inter_kernelOrbit_le n hd2 hAn fun a ha b hb _ ↦ hA a ha b hb
  have hEq0 : ∑ r ∈ R.filter (fun r ↦ compKernel d r = r), (A ∩ kernelOrbit d r n).card = 0 :=
    Finset.sum_eq_zero fun r hr ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun a ha ↦ by
        obtain ⟨haA, haO⟩ := Finset.mem_inter.mp ha; obtain ⟨hrR, hreq⟩ := Finset.mem_filter.mp hr
        rw [mem_kernelOrbit_iff_dfreeKernel (Finset.mem_filter.mp hrR).2] at haO
        exact hA a haA a haA ((kernelCriterion hd2 haO.1 haO.1).mpr (by rw [haO.2.2, hreq])))
  dsimp only [R] at hle hEq0; rw [hcard, hEq0, add_zero] at hle; exact hle
private lemma two_mul_self_ge_kernel_count {d : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    2 * ((Finset.Icc 1 ⌊X⌋₊).filter fun r ↦ IsDFree d r ∧ compKernel d r ≤ r).card =
      boundedPairKernelCount d X + selfCompKernelCount d X := by
  classical
  let U := Finset.Icc 1 ⌊X⌋₊
  let S_ge := U.filter (fun r ↦ IsDFree d r ∧ compKernel d r ≤ r)
  let S_le := U.filter (fun r ↦ IsDFree d r ∧ r ≤ compKernel d r ∧ (compKernel d r : ℝ) ≤ X)
  let S_eq := U.filter (fun r ↦ IsDFree d r ∧ compKernel d r = r)
  let S_all := U.filter (fun r ↦ IsDFree d r ∧ (compKernel d r : ℝ) ≤ X)
  have hbij : S_ge.card = S_le.card := by
    refine Finset.card_bij (fun r _ ↦ compKernel d r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_)
      (fun s hs ↦ ?_)
    · obtain ⟨hrU, hr_df, hcle⟩ := Finset.mem_filter.mp hr
      have hc := isDFree_compKernel hr_df
      have hrX : (r : ℝ) ≤ X := (Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hrU).2
      simp only [S_le, U, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hX, and_assoc]
      exact ⟨hc.pos, (Nat.cast_le.mpr hcle).trans hrX, hc,
        by rwa [compKernel_compKernel hr_df], by rwa [compKernel_compKernel hr_df]⟩
    · have h := congrArg (compKernel d) hEq
      rwa [compKernel_compKernel (Finset.mem_filter.mp hr₁).2.1,
        compKernel_compKernel (Finset.mem_filter.mp hr₂).2.1] at h
    · obtain ⟨_, hs_df, _, hsX⟩ := Finset.mem_filter.mp hs
      have hc := isDFree_compKernel hs_df
      exact ⟨compKernel d s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.pos,
        (Nat.le_floor_iff hX).mpr hsX⟩, hc, by
          rw [compKernel_compKernel hs_df]; exact (Finset.mem_filter.mp hs).2.2.1⟩,
        compKernel_compKernel hs_df⟩
  have hunion : S_ge ∪ S_le = S_all := Finset.ext fun r ↦ by
    simp only [S_ge, S_le, S_all, U, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hX]
    exact ⟨fun h ↦ h.elim (fun ⟨⟨h1, hX⟩, hd, hc⟩ ↦ ⟨⟨h1, hX⟩, hd, (Nat.cast_le.mpr hc).trans hX⟩)
      (fun ⟨h1, hd, _, hcX⟩ ↦ ⟨h1, hd, hcX⟩), fun ⟨h1, hd, hcX⟩ ↦
      (le_or_gt (compKernel d r) r).elim (fun h ↦ Or.inl ⟨h1, hd, h⟩)
        (fun h ↦ Or.inr ⟨h1, hd, h.le, hcX⟩)⟩
  have hinter : S_ge ∩ S_le = S_eq := Finset.ext fun r ↦ by
    simp only [S_ge, S_le, S_eq, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hrU, hr_df, hle⟩, ⟨_, _, hge, _⟩⟩ ↦ ⟨hrU, hr_df, le_antisymm hle hge⟩,
      fun ⟨hrU, hr_df, heq⟩ ↦ ⟨⟨hrU, hr_df, heq.le⟩,
        ⟨hrU, hr_df, heq.ge, by rw [heq]; exact (Nat.le_floor_iff hX).mp hrU.2⟩⟩⟩
  have hcard := Finset.card_union_add_card_inter S_ge S_le; rw [hunion, hinter] at hcard
  change S_all.card + S_eq.card = S_ge.card + S_le.card at hcard
  dsimp only [S_all, S_eq, S_ge, U, boundedPairKernelCount, selfCompKernelCount] at hbij hcard ⊢
  omega
/-- Exact identity `(2.6)` in $\mathbb{N}$ for `3 ≤ d`. -/
theorem sub_powerAvoidMaxRepeat_eq {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    2 * (n - powerAvoidMaxRepeat 2 d n) =
      ∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
        (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) +
          selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let R := (Finset.Icc 1 n).filter (IsDFree d)
  have hsub : n - powerAvoidMaxRepeat 2 d n =
      ∑ r ∈ R.filter (fun r ↦ compKernel d r ≤ r), (kernelOrbit d r n).card := by
    have hrep : powerAvoidMaxRepeat 2 d n =
        ∑ r ∈ R.filter (fun r ↦ r < compKernel d r), (kernelOrbit d r n).card := by
      convert powerAvoidMaxRepeat_exact_aux hd n
    have h_all : n = ∑ r ∈ R, (kernelOrbit d r n).card := by
      have hs := sum_card_kernelOrbit_eq hd1 n (fun _ ↦ True)
      simp only [and_true, Finset.filter_true] at hs; simpa [R] using hs.symm
    have hsp := Finset.sum_filter_add_sum_filter_not R (fun r ↦ r < compKernel d r)
      (fun r ↦ (kernelOrbit d r n).card)
    rw [Finset.filter_congr (s := R) fun _ _ ↦ Nat.not_lt] at hsp; omega
  let T : Finset ℕ := Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊
  have hcard_rt : ∀ r ∈ R.filter (fun r ↦ compKernel d r ≤ r), (kernelOrbit d r n).card =
        (T.filter fun t : ℕ ↦ (r : ℝ) ≤ (n : ℝ) / (t : ℝ) ^ d).card := fun r hr ↦ by
    have hr_df := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    rw [card_kernelOrbit hd1 hr_df n]
    have hset : (T.filter fun t : ℕ ↦ (r : ℝ) ≤ (n : ℝ) / (t : ℝ) ^ d) =
        Finset.Icc 1 ⌊((n : ℝ) / r) ^ ((1 : ℝ) / d)⌋₊ := Finset.ext fun t ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_Icc]
      rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _), Nat.le_floor_iff
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg r)) _),
        show (t : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / d) ↔ 1 * t ^ d ≤ n from by
          simpa using le_rpow_div_iff (n := n) (r := 1) (t := t) hd1 one_pos,
        le_rpow_div_iff hd1 hr_df.pos]
      refine ⟨fun ⟨⟨ht1, _⟩, hrt⟩ ↦ ⟨ht1, ?_⟩, fun ⟨ht1, hrt⟩ ↦ ⟨⟨ht1, le_trans
        (by simpa using Nat.mul_le_mul_right (t ^ d) hr_df.pos) hrt⟩,
        (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr ht1) d)).mpr (by exact_mod_cast hrt)⟩⟩
      have hp : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
      rwa [le_div_iff₀ (pow_pos hp d), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at hrt
    rw [hset, Nat.card_Icc]; omega
  rw [hsub, Finset.sum_congr rfl hcard_rt]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun t ht ↦ ?_, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ two_mul_self_ge_kernel_count (by positivity)
  · have hpow_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ d :=
      one_le_pow₀ (Nat.one_le_cast.mpr (Finset.mem_Icc.mp ht).1)
    have hX_nn : 0 ≤ (n : ℝ) / (t : ℝ) ^ d := by positivity
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (Finset.ext fun r ↦ by
      simp only [R, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hX_nn, and_assoc]
      exact ⟨fun ⟨_, _, hd, hle, hX⟩ ↦ ⟨hd.pos, hX, hd, hle⟩, fun ⟨h1, hX, hd, hle⟩ ↦
        ⟨h1, Nat.cast_le.mp (hX.trans (div_le_self (Nat.cast_nonneg n) hpow_ge1)), hd, hle, hX⟩⟩)
/-- Real-number form of `(2.6)` for `3 ≤ d`. -/
theorem sub_powerAvoidMaxRepeat_eq_real {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (n : ℝ) - powerAvoidMaxRepeat 2 d n =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
        ((boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ) +
          selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d)) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (sub_powerAvoidMaxRepeat_eq hd n)
  push_cast [powerAvoidMaxRepeat_le 2 d n] at hnat; linarith
/-- Exact difference `F_{2,d}(n) - f_{2,d}(n) = E_d(n)` for `3 ≤ d`. -/
theorem powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    powerAvoidMaxDistinct 2 d n - powerAvoidMaxRepeat 2 d n = selfCompKernelCount d n := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let R := (Finset.Icc 1 n).filter (IsDFree d)
  let R_eq := R.filter (fun r ↦ compKernel d r = r)
  have hrep : powerAvoidMaxRepeat 2 d n =
      ∑ r ∈ R.filter (fun r ↦ r < compKernel d r), (kernelOrbit d r n).card := by
    convert powerAvoidMaxRepeat_exact_aux hd n
  have hE : R_eq.card = selfCompKernelCount d n := by
    simp only [R_eq, R, selfCompKernelCount]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]; tauto
  let A_lt := (Finset.Icc 1 n).filter (fun a ↦ dfreeKernel d a < compKernel d (dfreeKernel d a))
  let A_dist := A_lt ∪ R_eq
  have hA_sub : A_dist ⊆ Finset.Icc 1 n := Finset.union_subset
    (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hA_ok : NoDistinctPowerProd 2 d A_dist := by
    rw [noDistinctPowerProd_two_iff]; intro a ha b hb hab ⟨x, hx, hmul⟩
    have hc := (kernelCriterion hd2 (Finset.mem_Icc.mp (hA_sub ha)).1
      (Finset.mem_Icc.mp (hA_sub hb)).1).mp ⟨x, hx, hmul⟩
    have hc' : dfreeKernel d a = compKernel d (dfreeKernel d b) := by
      rw [hc, compKernel_compKernel (isDFree_dfreeKernel hd1 a)]
    have hle : ∀ z ∈ A_dist, dfreeKernel d z ≤ compKernel d (dfreeKernel d z) := fun z hz ↦
      (Finset.mem_union.mp hz).elim (fun h ↦ (Finset.mem_filter.mp h).2.le) fun h ↦ by
        rw [dfreeKernel_eq_self_of_isDFree (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,
          (Finset.mem_filter.mp h).2]
    have heq := le_antisymm (hc ▸ hle a ha) (hc' ▸ hle b hb)
    have hR : ∀ z ∈ A_dist, dfreeKernel d z = compKernel d (dfreeKernel d z) → z ∈ R_eq :=
      fun z hz hze ↦ (Finset.mem_union.mp hz).elim
        (fun h ↦ absurd hze (Finset.mem_filter.mp h).2.ne) id
    have haR := hR a ha (heq.trans hc)
    have hbR := hR b hb (heq.symm.trans hc')
    rw [dfreeKernel_eq_self_of_isDFree (Finset.mem_filter.mp (Finset.mem_filter.mp haR).1).2,
      dfreeKernel_eq_self_of_isDFree
        (Finset.mem_filter.mp (Finset.mem_filter.mp hbR).1).2] at heq
    exact hab heq
  have hdisj : Disjoint A_lt R_eq := Finset.disjoint_left.mpr fun r hL hR ↦ by
    have h := (Finset.mem_filter.mp hL).2
    rw [dfreeKernel_eq_self_of_isDFree (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2,
      (Finset.mem_filter.mp hR).2] at h; exact (lt_irrefl r) h
  have hA_card : A_dist.card = powerAvoidMaxRepeat 2 d n + selfCompKernelCount d n := by
    rw [Finset.card_union_of_disjoint hdisj, hrep, hE]
    simpa [A_lt, R, Finset.filter_filter] using
      congrArg (· + R_eq.card) (sum_card_kernelOrbit_eq hd1 n (fun r ↦ r < compKernel d r)).symm
  have hF_eq : powerAvoidMaxDistinct 2 d n =
      powerAvoidMaxRepeat 2 d n + selfCompKernelCount d n := by
    refine le_antisymm ?_ (hA_card ▸ card_le_powerAvoidMaxDistinct hA_sub hA_ok)
    obtain ⟨A, hAn, hA, hcard⟩ := exists_card_eq_powerAvoidMaxDistinct (by omega : 1 ≤ 2) d n
    rw [noDistinctPowerProd_two_iff] at hA
    have hle := sum_card_inter_kernelOrbit_le n hd2 hAn hA
    have hEq_le : ∑ r ∈ R_eq, (A ∩ kernelOrbit d r n).card ≤ R_eq.card := by
      simpa using Finset.sum_le_sum fun r hr ↦ Finset.card_le_one.mpr fun a ha b hb ↦
        by_contra fun hab ↦ by
          obtain ⟨haA, haO⟩ := Finset.mem_inter.mp ha; obtain ⟨hbA, hbO⟩ := Finset.mem_inter.mp hb
          rw [mem_kernelOrbit_iff_dfreeKernel
            (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2] at haO hbO
          exact hA a haA b hbA hab ((kernelCriterion hd2 haO.1 hbO.1).mpr
            (by rw [haO.2.2, hbO.2.2, (Finset.mem_filter.mp hr).2]))
    have h1' : (∑ r ∈ R.filter (fun r ↦ r < compKernel d r), (kernelOrbit d r n).card) =
        powerAvoidMaxRepeat 2 d n := by convert hrep.symm
    have h2' : (∑ r ∈ R.filter (fun r ↦ compKernel d r = r), (A ∩ kernelOrbit d r n).card) ≤
        selfCompKernelCount d n := by convert hEq_le.trans hE.le
    dsimp only [R] at hle h1' h2'; rw [hcard] at hle; omega
  rw [hF_eq, Nat.add_sub_cancel_left]
/-- Exact identity `(2.7)` in $\mathbb{N}$ for `3 ≤ d`. -/
theorem sub_powerAvoidMaxDistinct_eq {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    2 * (n - powerAvoidMaxDistinct 2 d n) =
      (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
        (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) +
          selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d))) -
        2 * selfCompKernelCount d n := by
  have hdiff := powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat hd n
  have hle_rep := powerAvoidMaxRepeat_le_powerAvoidMaxDistinct (k := 2) (d := d)
    (by omega) (by omega) n
  have hle_n := powerAvoidMaxDistinct_le 2 d n
  have hrep := sub_powerAvoidMaxRepeat_eq hd n; omega
/-- Real-number form of `(2.7)` for `3 ≤ d`. -/
theorem sub_powerAvoidMaxDistinct_eq_real {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (n : ℝ) - powerAvoidMaxDistinct 2 d n =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
        ((boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ) +
          selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d)) -
        selfCompKernelCount d n := by
  have hdiff := powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat hd n
  have hle_rep := powerAvoidMaxRepeat_le_powerAvoidMaxDistinct (k := 2) (d := d)
    (by omega) (by omega) n
  have hrep := sub_powerAvoidMaxRepeat_eq_real hd n
  have hdiffR := congrArg (Nat.cast (R := ℝ)) (by omega :
    powerAvoidMaxDistinct 2 d n = powerAvoidMaxRepeat 2 d n + selfCompKernelCount d n)
  push_cast at hdiffR; linarith
/-- Odd-$d$ exact difference `(1.8)`: for odd `d ≥ 3` and `n ≥ 1`, `F_{2,d}(n) - f_{2,d}(n) = 1`. -/
theorem powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {n : ℕ} (hn : 1 ≤ n) : powerAvoidMaxDistinct 2 d n - powerAvoidMaxRepeat 2 d n = 1 :=
  (powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat hd n).trans
    (selfCompKernelCount_odd hd hodd (Nat.one_le_cast.mpr hn))
/-- Even-$d$ exact difference `(1.8)` in `ℕ`. -/
theorem powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_even {d : ℕ} (hd : 3 ≤ d) (heven : Even d)
    (n : ℕ) : powerAvoidMaxDistinct 2 d n - powerAvoidMaxRepeat 2 d n =
      ∑ s ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((2 : ℝ) / d)⌋₊, (μ s).natAbs ^ 2 :=
  (powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat hd n).trans
    (selfCompKernelCount_even (by omega) heven (Nat.cast_nonneg n))
/-- Real-valued even-$d$ exact difference `(1.8)`. -/
theorem powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_even_real {d : ℕ} (hd : 3 ≤ d)
    (heven : Even d) (n : ℕ) :
    (powerAvoidMaxDistinct 2 d n : ℝ) - powerAvoidMaxRepeat 2 d n =
      ∑ s ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((2 : ℝ) / d)⌋₊, (μ s : ℝ) ^ 2 := by
  have hle := powerAvoidMaxRepeat_le_powerAvoidMaxDistinct (k := 2) (d := d)
    (by omega) (by omega) n
  have hnat := congrArg (Nat.cast (R := ℝ))
    (powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_even hd heven n)
  rw [Nat.cast_sub hle, Nat.cast_sum] at hnat; rw [hnat]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

end DFreesAndKernels

section TwoHeightPolytope

/-- The two-height polytope $\mathcal{P}_d \subset \mathbb{R}^{d-1}$. -/
def twoHeightPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {y | (∀ j, 0 ≤ y j) ∧ (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j = 1) ∧
    (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j = 1)}
/-- The Jacobian factor $J_d = d^{3/2} (d - 1) \sqrt{(d - 2)/12}$. -/
noncomputable def twoHeightJacobian (d : ℕ) : ℝ :=
  (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) - 1) * √(((d : ℝ) - 2) / 12)
/-- The geometric constant $\alpha_d = J_d^{-1} d^2 \mathcal{H}^{d-3}(\mathcal{P}_d)$. -/
noncomputable def alphaConst (d : ℕ) : ℝ :=
  (twoHeightJacobian d)⁻¹ * (d : ℝ) ^ 2 *
    (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 3) (twoHeightPolytope d)).toReal
/-- The two-height multiplicative region $\mathcal{R}_d(X) \subset [1, \infty)^{d-1}$. -/
def twoHeightRegion (d : ℕ) (X : ℝ) : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {x | (∀ j, 1 ≤ x j) ∧ (∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) ≤ X) ∧
    (∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) ≤ X)}
/-- For `3 ≤ d`, `twoHeightJacobian d > 0`. -/
theorem twoHeightJacobian_pos {d : ℕ} (hd : 3 ≤ d) : 0 < twoHeightJacobian d := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))
    (Real.sqrt_pos.mpr (by linarith))
private noncomputable def twoHeightCenter (d : ℕ) : EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 (fun _ : Fin (d - 1) ↦ 2 / ((d : ℝ) * ((d : ℝ) - 1)))
private lemma mem_twoHeightPolytope_center {d : ℕ} (hd : 3 ≤ d) :
    twoHeightCenter d ∈ twoHeightPolytope d := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hnat : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (i + 1)) = m * (m + 1) := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hs1 := hnat (d - 1)
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ k + 1), Nat.sub_add_cancel hd1] at hs1
  have hsum1 : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hc := congrArg (Nat.cast (R := ℝ)) hs1; push_cast [Nat.cast_sub hd1] at hc; linarith
  have hsum2 : (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ))) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hc : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ)) + (∑ j : Fin (d - 1),
        ((d : ℝ) - (j.1 + 1 : ℝ))) = (d : ℝ) * ((d : ℝ) - 1) := by
      rw [← Finset.sum_add_distrib]; simp [Nat.cast_sub hd1]; ring
    linarith
  refine ⟨fun _ ↦ div_nonneg zero_le_two (by nlinarith), ?_, ?_⟩
  · change (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * (2 / ((d : ℝ) * ((d : ℝ) - 1)))) = 1
    rw [← Finset.sum_mul, hsum1]; field_simp [show (d : ℝ) ≠ 0 by linarith,
      show (d : ℝ) - 1 ≠ 0 by linarith]
  · change (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * (2 / ((d : ℝ) * ((d : ℝ) - 1)))) = 1
    rw [← Finset.sum_mul, hsum2]; field_simp [show (d : ℝ) ≠ 0 by linarith,
      show (d : ℝ) - 1 ≠ 0 by linarith]
/-- For `3 ≤ d`, `twoHeightPolytope d` is nonempty, witnessed by `y_j = 2 / (d * (d - 1))`. -/
theorem twoHeightPolytope_nonempty {d : ℕ} (hd : 3 ≤ d) : (twoHeightPolytope d).Nonempty :=
  ⟨twoHeightCenter d, mem_twoHeightPolytope_center hd⟩
private noncomputable def twoHeightLinearMap (d : ℕ) :
    EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ] ℝ × ℝ where
  toFun y := (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j,
    ∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j)
  map_add' _ _ := by ext <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext <;> simp [Finset.mul_sum, mul_left_comm]
private lemma finrank_ker_twoHeightLinearMap {d : ℕ} (hd : 3 ≤ d) :
    Module.finrank ℝ (LinearMap.ker (twoHeightLinearMap d)) = d - 3 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsurj : LinearMap.range (twoHeightLinearMap d) = ⊤ := by
    rw [LinearMap.range_eq_top]; rintro ⟨u, v⟩
    let e0 : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
    let e1 : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)
    have he0 : twoHeightLinearMap d e0 = (1, (d : ℝ) - 1) := by
      ext <;> simp [twoHeightLinearMap, e0]
    have he1 : twoHeightLinearMap d e1 = (2, (d : ℝ) - 2) := by
      ext <;> simp [twoHeightLinearMap, e1] <;> ring
    refine ⟨((2 * v - ((d : ℝ) - 2) * u) / d) • e0 + ((((d : ℝ) - 1) * u - v) / d) • e1, ?_⟩
    rw [map_add, map_smul, map_smul, he0, he1]; ext <;> simp <;> field_simp [hd_pos.ne'] <;> ring
  have hrn := (twoHeightLinearMap d).finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin] at hrn; omega
private noncomputable def twoHeightSubspaceIso {d : ℕ} (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin (d - 3)) ≃ₗᵢ[ℝ] LinearMap.ker (twoHeightLinearMap d) :=
  ((stdOrthonormalBasis ℝ (LinearMap.ker (twoHeightLinearMap d))).reindex
    (finCongr (finrank_ker_twoHeightLinearMap hd))).repr.symm
private noncomputable def twoHeightParam {d : ℕ} (hd : 3 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 3))) : EuclideanSpace ℝ (Fin (d - 1)) :=
  twoHeightCenter d + (twoHeightSubspaceIso hd v : EuclideanSpace ℝ (Fin (d - 1)))
private lemma isometry_twoHeightParam {d : ℕ} (hd : 3 ≤ d) : Isometry (twoHeightParam hd) :=
  (isometry_add_left _).comp (isometry_subtype_coe.comp (twoHeightSubspaceIso hd).isometry)
/-- For `3 ≤ d`, `μHE[d - 3] (twoHeightPolytope d) > 0`. -/
theorem euclideanHausdorffMeasure_twoHeightPolytope_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < MeasureTheory.Measure.euclideanHausdorffMeasure (d - 3) (twoHeightPolytope d) := by
  let r₀ : ℝ := 2 / ((d : ℝ) * ((d : ℝ) - 1))
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr₀ : 0 < r₀ := div_pos zero_lt_two (by nlinarith)
  have hc := mem_twoHeightPolytope_center hd
  have hsub : twoHeightParam hd '' Metric.closedBall 0 r₀ ⊆ twoHeightPolytope d := by
    rintro _ ⟨v, hv, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hvn : ‖(twoHeightSubspaceIso hd v : EuclideanSpace ℝ (Fin (d - 1)))‖ ≤ r₀ := by
      change ‖twoHeightSubspaceIso hd v‖ ≤ r₀; rwa [(twoHeightSubspaceIso hd).norm_map]
    have hk := (twoHeightSubspaceIso hd v).2
    have hk1 : ∑ j : Fin (d - 1), (j.1 + 1 : ℝ) *
        (twoHeightSubspaceIso hd v : EuclideanSpace ℝ (Fin (d - 1))) j = 0 := congrArg Prod.fst hk
    have hk2 : ∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) *
        (twoHeightSubspaceIso hd v : EuclideanSpace ℝ (Fin (d - 1))) j = 0 := congrArg Prod.snd hk
    refine ⟨fun j ↦ ?_, by simp [twoHeightParam, mul_add, Finset.sum_add_distrib, hc.2.1, hk1],
      by simp [twoHeightParam, mul_add, Finset.sum_add_distrib, hc.2.2, hk2]⟩
    have hj := (PiLp.norm_apply_le (twoHeightSubspaceIso hd v :
      EuclideanSpace ℝ (Fin (d - 1))) j).trans hvn
    rw [Real.norm_eq_abs] at hj
    change 0 ≤ twoHeightCenter d j + (twoHeightSubspaceIso hd v : EuclideanSpace ℝ (Fin (d - 1))) j
    dsimp [twoHeightCenter, r₀] at *; linarith [(abs_le.mp hj).1]
  have hbpos := lt_of_lt_of_le (Metric.measure_ball_pos (volume : Measure
    (EuclideanSpace ℝ (Fin (d - 3)))) 0 hr₀) (measure_mono Metric.ball_subset_closedBall)
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 3),
    ← (isometry_twoHeightParam hd).euclideanHausdorffMeasure_image] at hbpos
  exact hbpos.trans_le (measure_mono hsub)
/-- For `3 ≤ d`, `μHE[d - 3] (twoHeightPolytope d) ≠ ⊤`. -/
theorem euclideanHausdorffMeasure_twoHeightPolytope_ne_top {d : ℕ} (hd : 3 ≤ d) :
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 3) (twoHeightPolytope d) ≠ ⊤ := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := mem_twoHeightPolytope_center hd
  have hsub : twoHeightPolytope d ⊆ twoHeightParam hd '' Metric.closedBall 0 2 := fun y hy ↦ by
    have hy0 : y - twoHeightCenter d ∈ LinearMap.ker (twoHeightLinearMap d) := by
      change twoHeightLinearMap d (y - twoHeightCenter d) = 0; rw [map_sub, sub_eq_zero]
      ext <;> [exact hy.2.1.trans hc.2.1.symm; exact hy.2.2.trans hc.2.2.symm]
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin (d - 1)), (∀ j, 0 ≤ x j) → (∑ j, x j ≤ 1) →
        ‖x‖ ≤ 1 := fun x hx _ ↦ by
      rw [← sq_le_one_iff₀ (norm_nonneg x), EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hx j).trans
        (by nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hx j])
    have hy_sum : ∑ j : Fin (d - 1), y j ≤ 1 := by
      have hcomb : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j) + (∑ j : Fin (d - 1),
          ((d : ℝ) - (j.1 + 1 : ℝ)) * y j) = 2 := by linarith [hy.2.1, hy.2.2]
      rw [← Finset.sum_add_distrib] at hcomb
      have h2 : ∑ j : Fin (d - 1), (d : ℝ) * y j = 2 :=
        Eq.trans (Finset.sum_congr rfl fun _ _ ↦ by ring) hcomb
      rw [← Finset.mul_sum] at h2; nlinarith
    have hc_sum : ∑ j : Fin (d - 1), twoHeightCenter d j ≤ 1 := by
      have hden : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
      change (∑ _ : Fin (d - 1), 2 / ((d : ℝ) * ((d : ℝ) - 1))) ≤ 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hd1]; rw [mul_div_assoc', div_le_one hden]; nlinarith
    refine ⟨(twoHeightSubspaceIso hd).symm ⟨y - twoHeightCenter d, hy0⟩, ?_,
      by simp [twoHeightParam]⟩
    rw [Metric.mem_closedBall, dist_zero_right, (twoHeightSubspaceIso hd).symm.norm_map]
    exact (norm_sub_le y (twoHeightCenter d)).trans
      (by linarith [hnorm y hy.1 hy_sum, hnorm (twoHeightCenter d) hc.1 hc_sum])
  have hfin : MeasureTheory.Measure.euclideanHausdorffMeasure (d - 3)
      (twoHeightParam hd '' Metric.closedBall 0 2) ≠ ⊤ := by
    rw [(isometry_twoHeightParam hd).euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 3)]
    exact measure_closedBall_lt_top.ne
  exact ne_top_of_le_ne_top hfin (measure_mono hsub)
/-- For `3 ≤ d`, `alphaConst d > 0`. -/
theorem alphaConst_pos {d : ℕ} (hd : 3 ≤ d) : 0 < alphaConst d :=
  mul_pos (mul_pos (inv_pos.mpr (twoHeightJacobian_pos hd)) (by positivity))
    (ENNReal.toReal_pos (euclideanHausdorffMeasure_twoHeightPolytope_pos hd).ne'
      (euclideanHausdorffMeasure_twoHeightPolytope_ne_top hd))

end TwoHeightPolytope

end Papers.arxiv_2608_11921
