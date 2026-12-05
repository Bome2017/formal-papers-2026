module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.Semidihedral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_27846.MainTheorem
import Papers.arxiv_2610_27846.Preliminaries
import Papers.arxiv_2610_27846.Tables
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Accumulation Points of $\Psi'$ and Corollary 2 (`arXiv:2610.27846`)

Determines the set of accumulation points of $\Psi'$ at and above $1/3$ (Corollary 2,
`Largesum.tex:229-236`), proves the membership and non-membership remarks for $1/3$, $4/7$, $1/2$,
and $3/7$ (`Largesum.tex:238-240`), and proves that $1/3$ is the greatest element of
$\mathrm{acc}(\mathrm{acc}(\Psi'))$ (`Largesum.tex:91-95`).

## Main declarations

* `Papers.arxiv_2610_27846.psiPrimeSet_subset_Ioc`: $\Psi' \subseteq (0, 1]$ (`Largesum.tex:56`).
* `Papers.arxiv_2610_27846.accTarget`, `Papers.arxiv_2610_27846.accTarget_def`,
  `Papers.arxiv_2610_27846.mem_accTarget_iff`,
  `Papers.arxiv_2610_27846.accTarget_chain_decreasing`: the target set of Corollary 2 in
  strictly decreasing order converging to $1/3$.
* `Papers.arxiv_2610_27846.totient_sq_ge_of_odd`: $m \le \varphi(m)^2$ for odd $m \ge 1$.
* `Papers.arxiv_2610_27846.accPt_range_eq_singleton_of_tendsto`: a convergent sequence not
  eventually constant in a $T_2$ space has derived set equal to its singleton limit.
* `Papers.arxiv_2610_27846.acc_psiPrimeSet_ge_one_div_three_eq`,
  `Papers.arxiv_2610_27846.acc_psiPrimeSet_and_ge_one_div_three_eq`: Corollary 2
  (`Largesum.tex:229-236`).
* `Papers.arxiv_2610_27846.not_mem_psiPrimeSet_one_div_three`,
  `Papers.arxiv_2610_27846.not_mem_psiPrimeSet_four_div_seven`,
  `Papers.arxiv_2610_27846.not_mem_psiPrimeSet_one_div_two`,
  `Papers.arxiv_2610_27846.mem_and_accPt_three_div_seven`: membership and non-membership
  remarks (`Largesum.tex:238-240`).
* `Papers.arxiv_2610_27846.isGreatest_acc_acc_psiPrime`: $1/3$ is the greatest element of
  $\mathrm{acc}(\mathrm{acc}(\Psi'))$ (`Largesum.tex:91-95`).

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Line 56 (`0 < \psi'(G) \le 1`): `psiPrimeSet_subset_Ioc`.
* Lines 91--95 (`1/3 = max acc(acc(\Psi'))`): `isGreatest_acc_acc_psiPrime`.
* Lines 229--236 (`Corollary 2`): `accTarget`, `accTarget_chain_decreasing`,
  `acc_psiPrimeSet_ge_one_div_three_eq`, `acc_psiPrimeSet_and_ge_one_div_three_eq`.
* Lines 238--240: `not_mem_psiPrimeSet_one_div_three`, `not_mem_psiPrimeSet_four_div_seven`,
  `not_mem_psiPrimeSet_one_div_two`, `mem_and_accPt_three_div_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27846

open Filter Topology

/-! ### Value Range $\Psi' \subseteq (0, 1]$ and Target Set of Corollary 2 -/

section TargetSet

/-- $\Psi' \subseteq (0, 1]$: every finite group $G$ satisfies $0 < \psi'(G) \le 1$
(`Largesum.tex:56`). -/
theorem psiPrimeSet_subset_Ioc : psiPrimeSet ⊆ Set.Ioc (0 : ℝ) 1 := by
  rintro r hr
  rw [mem_psiPrimeSet_iff] at hr
  rcases hr with ⟨G, _, _, rfl⟩
  let _ := Fintype.ofFinite G
  have hsum_pos : 0 < Monoid.elementOrderSum G := by
    rw [Monoid.elementOrderSum_eq_sum]
    have h1 := Finset.single_le_sum (f := fun g : G ↦ orderOf g)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : G))
    rw [orderOf_one] at h1
    omega
  have hcyc_pos : 0 < Nat.cyclicElementOrderSum (Nat.card G) :=
    Nat.cyclicElementOrderSum_pos Nat.card_pos
  have hposQ : (0 : ℚ) < Group.normalizedElementOrderSum G := by
    rw [Group.normalizedElementOrderSum_def]
    exact div_pos (Nat.cast_pos.mpr hsum_pos) (Nat.cast_pos.mpr hcyc_pos)
  have hleQ : Group.normalizedElementOrderSum G ≤ 1 := Group.normalizedElementOrderSum_le_one G
  exact ⟨by exact_mod_cast hposQ, by exact_mod_cast hleQ⟩

/-- The target set of Corollary 2 (`Largesum.tex:233`):
$\{4/7, 1/2, 3/7, 13/33, 16/43, 22/61, 5/14, 1/3\} \cup
\{1/3 + \frac{5}{3\psi(3^b)} : b \ge 3\}$. -/
noncomputable def accTarget : Set ℝ :=
  {4 / 7, 1 / 2, 3 / 7, 13 / 33, 16 / 43, 22 / 61, 5 / 14, 1 / 3} ∪
    {x : ℝ | ∃ b : ℕ, 3 ≤ b ∧
      x = 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))}

/-- Definitional unfolding for `accTarget`. -/
theorem accTarget_def :
    accTarget =
      ({4 / 7, 1 / 2, 3 / 7, 13 / 33, 16 / 43, 22 / 61, 5 / 14, 1 / 3} ∪
        {x : ℝ | ∃ b : ℕ, 3 ≤ b ∧
          x = 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))}) := by
  rw [accTarget]

/-- Membership characterization for `accTarget`. -/
@[simp] theorem mem_accTarget_iff (x : ℝ) :
    x ∈ accTarget ↔
      x = 4 / 7 ∨ x = 1 / 2 ∨ x = 3 / 7 ∨ x = 13 / 33 ∨ x = 16 / 43 ∨ x = 22 / 61 ∨
        x = 5 / 14 ∨ x = 1 / 3 ∨
        ∃ b : ℕ, 3 ≤ b ∧
          x = 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)) := by
  simp [accTarget_def, or_assoc]

private lemma cyclicElementOrderSum_pow_pos (p k : ℕ) (hp : p.Prime) :
    0 < Nat.cyclicElementOrderSum (p ^ k) :=
  Nat.cyclicElementOrderSum_pos (pow_pos hp.pos k)

private lemma pow_le_cyclicElementOrderSum (p k : ℕ) (hp : p.Prime) :
    p ^ k ≤ Nat.cyclicElementOrderSum (p ^ k) := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have hmul := mul_totient_le_cyclicElementOrderSum hpos
  have htot : 1 ≤ (p ^ k).totient := Nat.totient_pos.mpr hpos
  calc p ^ k = p ^ k * 1 := (mul_one _).symm
    _ ≤ p ^ k * (p ^ k).totient := Nat.mul_le_mul_left _ htot
    _ ≤ Nat.cyclicElementOrderSum (p ^ k) := hmul

private lemma cyclicElementOrderSum_three_pow_strictMono {b c : ℕ} (hbc : b < c) :
    Nat.cyclicElementOrderSum (3 ^ b) < Nat.cyclicElementOrderSum (3 ^ c) := by
  have hb := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow b
  have hc := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow c
  have hpow : 3 ^ (2 * b + 1) < 3 ^ (2 * c + 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)
  omega

/-- The elements of `accTarget` appear in strictly decreasing order (`Largesum.tex:230-234`)
and the infinite tail $1/3 + \frac{5}{3\psi(3^b)}$ ($b \ge 3$) converges strictly from above
to $1/3$. -/
theorem accTarget_chain_decreasing :
    (1 / 2 : ℝ) < 4 / 7 ∧
    (3 / 7 : ℝ) < 1 / 2 ∧
    (13 / 33 : ℝ) < 3 / 7 ∧
    (16 / 43 : ℝ) < 13 / 33 ∧
    (22 / 61 : ℝ) < 16 / 43 ∧
    (5 / 14 : ℝ) < 22 / 61 ∧
    1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ 3) : ℝ)) < 5 / 14 ∧
    (∀ b c : ℕ, 3 ≤ b → b < c →
      1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ c) : ℝ)) <
        1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))) ∧
    (∀ b : ℕ, 3 ≤ b →
      (1 / 3 : ℝ) < 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))) ∧
    Tendsto (fun b : ℕ ↦
      (1 / 3 : ℝ) + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)))
      atTop (𝓝 (1 / 3)) := by
  have h33_nat : Nat.cyclicElementOrderSum (3 ^ 3) = 547 := by
    have h := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow 3
    omega
  have h33 : (Nat.cyclicElementOrderSum (3 ^ 3) : ℝ) = 547 := by exact_mod_cast h33_nat
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · rw [h33]; norm_num
  · intro b c _ hbc
    have hlt := cyclicElementOrderSum_three_pow_strictMono hbc
    have hpos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ b) :=
      Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 b Nat.prime_three)
    have hdiv := one_div_lt_one_div_of_lt hpos (Nat.cast_lt.mpr hlt)
    linarith
  · intro b _
    have hpos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ b) :=
      Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 b Nat.prime_three)
    have h1 : (0 : ℝ) < 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) := by positivity
    linarith
  · have hpow : Tendsto (fun b : ℕ ↦ (1 / 3 : ℝ) ^ b) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto (fun b : ℕ ↦ 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun b ↦ by positivity) (fun b ↦ ?_) (by simpa [one_div] using hpow)
      have hp : (0 : ℝ) < (3 ^ b : ℕ) := Nat.cast_pos.mpr (pow_pos (by decide) b)
      have hle := one_div_le_one_div_of_le hp
        (Nat.cast_le.mpr (pow_le_cyclicElementOrderSum 3 b Nat.prime_three))
      simpa [one_div, inv_pow] using hle
    simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add
      ((tendsto_const_nhds (x := (5 / 3 : ℝ))).mul hlim)

end TargetSet

/-! ### Totient Bound and General Topological Accumulation Helpers -/

section Helpers

/-- For every odd $m \ge 1$, $m \le \varphi(m)^2$. -/
theorem totient_sq_ge_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) : m ≤ m.totient ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have hprime_sq : ∀ p k : ℕ, p.Prime → 3 ≤ p → 1 ≤ k →
      p ^ k ≤ (p ^ (k - 1) * (p - 1)) ^ 2 := fun p k hp hp3 hk ↦ by
    rw [mul_pow]
    have hpk : p ^ k = p ^ (k - 1) * p := by
      rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hk]
    have hsq1 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by decide) _
    have hsq2 : p ≤ (p - 1) ^ 2 := by
      zify [show 1 ≤ p by omega]
      nlinarith
    rw [hpk]
    exact Nat.mul_le_mul hsq1 hsq2
  have htot : m.totient ^ 2 =
      ∏ p ∈ m.primeFactors, (p ^ (m.factorization p - 1) * (p - 1)) ^ 2 := by
    rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization,
      Finset.prod_pow]
  have hmprod : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hm0
  rw [htot]
  conv_lhs => rw [hmprod]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hdvd))
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hk1 : 1 ≤ m.factorization p :=
    hp_prime.factorization_pos_of_dvd hm0 hdvd
  exact hprime_sq p (m.factorization p) hp_prime hp3 hk1

/-- In a $T_2$ space, if $f : \mathbb{N} \to X$ converges to $L$ and avoids $L$, then the set of
accumulation points of $\mathrm{range}(f)$ equals $\{L\}$. -/
theorem accPt_range_eq_singleton_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X} {L : X} (ht : Tendsto f atTop (𝓝 L)) (hne : ∀ n : ℕ, f n ≠ L) :
    {x : X | AccPt x (𝓟 (Set.range f))} = {L} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne_L
    obtain ⟨U, V, hUo, hVo, hxU, hLV, hUV⟩ := t2_separation hne_L
    have hVmem : V ∈ 𝓝 L := hVo.mem_nhds hLV
    have hUmem : U ∈ 𝓝 x := hUo.mem_nhds hxU
    have hev : ∀ᶠ n in atTop, f n ∈ V := ht hVmem
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hsub : U ∩ Set.range f ⊆ f '' (Finset.range N : Set ℕ) := by
      rintro y ⟨hyU, n, rfl⟩
      refine ⟨n, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hn : N ≤ n := by omega
      exact (Set.disjoint_left.mp hUV hyU) (hN n hn)
    have hfin : (U ∩ Set.range f).Finite :=
      ((Finset.range N).finite_toSet.image f).subset hsub
    have hacc : AccPt x (𝓟 (U ∩ Set.range f)) := hx.nhds_inter hUmem
    exact hfin.not_infinite (Set.Infinite.of_accPt hacc)
  · subst hx
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht hU)
    exact ⟨f N, ⟨hN N le_rfl, ⟨N, rfl⟩⟩, hne N⟩

private lemma derivedSet_finite_eq_empty {S : Set ℝ} (hS : S.Finite) : derivedSet S = ∅ := by
  ext x
  simp only [mem_derivedSet, Set.mem_empty_iff_false, iff_false]
  exact fun hx ↦ hS.not_infinite (Set.Infinite.of_accPt hx)

private lemma derivedSet_biUnion_finset {ι : Type*} (s : Finset ι) (F : ι → Set ℝ) :
    derivedSet (⋃ i ∈ s, F i) = ⋃ i ∈ s, derivedSet (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [derivedSet_finite_eq_empty Set.finite_empty]
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, derivedSet_union, ih, Finset.set_biUnion_insert]

private lemma derivedSet_linear_prime_pow {p : ℕ} (hp : p.Prime) {c d : ℝ} (hd : d ≠ 0)
    (k₀ : ℕ) :
    derivedSet {x : ℝ | ∃ k : ℕ, k₀ ≤ k ∧
      x = c + d * (1 / (Nat.cyclicElementOrderSum (p ^ k) : ℝ))} = {c} := by
  let f : ℕ → ℝ := fun n ↦ c + d * (1 / (Nat.cyclicElementOrderSum (p ^ (n + k₀)) : ℝ))
  have hset : {x : ℝ | ∃ k : ℕ, k₀ ≤ k ∧
      x = c + d * (1 / (Nat.cyclicElementOrderSum (p ^ k) : ℝ))} = Set.range f := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k - k₀, ?_⟩
      simp [f, Nat.sub_add_cancel hk]
    · rintro ⟨n, rfl⟩
      exact ⟨n + k₀, Nat.le_add_left k₀ n, rfl⟩
  rw [hset]
  have hne : ∀ n : ℕ, f n ≠ c := fun n h ↦ by
    have hmul : d * (1 / (Nat.cyclicElementOrderSum (p ^ (n + k₀)) : ℝ)) = 0 := by linarith
    have hpos : (0 : ℝ) < Nat.cyclicElementOrderSum (p ^ (n + k₀)) :=
      Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos p (n + k₀) hp)
    have hdiv0 : (1 / (Nat.cyclicElementOrderSum (p ^ (n + k₀)) : ℝ)) ≠ 0 := by positivity
    exact hd ((mul_eq_zero.mp hmul).resolve_right hdiv0)
  have ht : Tendsto f atTop (𝓝 c) := by
    have hr : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr1 : (1 / (p : ℝ)) < 1 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      rw [div_lt_one (by linarith)]
      linarith
    have hpow : Tendsto (fun n : ℕ ↦ (1 / (p : ℝ)) ^ (n + k₀)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp (tendsto_add_atTop_nat k₀)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (Nat.cyclicElementOrderSum (p ^ (n + k₀)) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hpow
      have hpos : (0 : ℝ) < (p ^ (n + k₀) : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
      have hle := one_div_le_one_div_of_le hpos
        (Nat.cast_le.mpr (pow_le_cyclicElementOrderSum p (n + k₀) hp))
      simpa [one_div, inv_pow] using hle
    simpa [f] using (tendsto_const_nhds (x := c)).add ((tendsto_const_nhds (x := d)).mul hinv)
  exact accPt_range_eq_singleton_of_tendsto ht hne

private lemma derivedSet_subset_ge_of_forall_ge {S : Set ℝ} {a : ℝ}
    (hS : ∀ r ∈ S, a ≤ r) : ∀ x ∈ derivedSet S, a ≤ x := by
  intro x hx
  by_contra hlt
  have hxlt : x < a := not_le.mp hlt
  have hmem : Set.Iio a ∈ 𝓝 x := isOpen_Iio.mem_nhds hxlt
  rw [mem_derivedSet, accPt_iff_nhds] at hx
  obtain ⟨y, ⟨hyIio, hyS⟩, _⟩ := hx (Set.Iio a) hmem
  exact (not_lt.mpr (hS y hyS)) hyIio

end Helpers

/-! ### Corollary 2, Omitted/Attained Values, and $\max(\mathrm{acc}(\mathrm{acc}(\Psi')))$ -/

section CorollaryTwoAndMaxAcc

private noncomputable def row1Val (a b : ℕ) : ℝ :=
  1 / 3 + (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ)) *
    (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))

private noncomputable def row1Slice (b : ℕ) : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 1 ≤ a ∧ x = row1Val a b}

private noncomputable def row1Set : Set ℝ :=
  {x : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ x = row1Val a b}

private noncomputable def row2Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 2 ≤ a ∧ x = 1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row3Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 4 ≤ a ∧ x = 1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row4Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 1 ≤ a ∧ x = 3 / 7 + (4 / 21) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row5Set : Set ℝ :=
  {x : ℝ | ∃ b : ℕ, 1 ≤ b ∧
    x = 13 / 33 + (2 / 33) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))}

private noncomputable def row6Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 1 ≤ a ∧
    x = 16 / 43 + (9 / 43) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row7Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 1 ≤ a ∧
    x = 22 / 61 + (13 / 61) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row8Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 2 ≤ a ∧
    x = 5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row9Set : Set ℝ :=
  {x : ℝ | ∃ a : ℕ, 4 ≤ a ∧
    x = 5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))}

private noncomputable def row10Set : Set ℝ :=
  {x : ℝ | ∃ b : ℕ, 2 ≤ b ∧
    x = 1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))}

private noncomputable def row11Set : Set ℝ :=
  {x : ℝ | ∃ b : ℕ, 3 ≤ b ∧
    x = 1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))}

private noncomputable def row12Val (m : ℕ) : ℝ :=
  1 / 3 + (2 / 3) * ((m : ℝ) / (Nat.cyclicElementOrderSum m : ℝ))

private noncomputable def row12Set : Set ℝ :=
  {x : ℝ | ∃ m : ℕ, 11 ≤ m ∧ Odd m ∧ x = row12Val m}

private noncomputable def table2FinVals : Set ℝ :=
  {(27 / 43 : ℝ), 19 / 43, 25 / 57, 125 / 301, 67 / 171, 83 / 231, 15 / 43, 17 / 49, 59 / 171,
    421 / 1221, 311 / 903, 235 / 683, 101 / 301}

private lemma table2FinVals_finite : table2FinVals.Finite := by
  unfold table2FinVals
  exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
      (Set.finite_singleton _))))))))))))

private lemma derivedSet_row1Slice (b : ℕ) :
    derivedSet (row1Slice b) =
      {1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))} := by
  have heq : row1Slice b = {x : ℝ | ∃ a : ℕ, 1 ≤ a ∧
      x = (1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))) +
        (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)) *
          (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ))} := by
    ext x
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;> simp only [row1Val] <;> ring
  rw [heq]
  have hpos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ b) :=
    Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 b Nat.prime_three)
  exact derivedSet_linear_prime_pow Nat.prime_two (by positivity) 1

private lemma derivedSet_row1Set :
    derivedSet row1Set =
      ({4 / 7, 22 / 61, 1 / 3} ∪
        {x : ℝ | ∃ b : ℕ, 3 ≤ b ∧
          x = 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ))}) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hge : 1 / 3 ≤ x := derivedSet_subset_ge_of_forall_ge (fun r hr ↦ by
      rcases hr with ⟨a, b, _, _, rfl⟩
      have h2pos : (0 : ℝ) < Nat.cyclicElementOrderSum (2 ^ a) :=
        Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 2 a Nat.prime_two)
      have h3pos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ b) :=
        Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 b Nat.prime_three)
      have hpos : (0 : ℝ) < (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ)) *
          (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)) := by positivity
      dsimp only [row1Val]; linarith) x hx
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact Or.inl (Or.inr (Or.inr rfl))
    · let δ : ℝ := x - 1 / 3
      have hδ : 0 < δ := sub_pos.mpr hgt
      let U : Set ℝ := Set.Ioo (x - δ / 2) (x + δ / 2)
      have hU : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have haccU : AccPt x (𝓟 (U ∩ row1Set)) := hx.nhds_inter hU
      obtain ⟨B, hB⟩ := exists_nat_gt (4 / δ)
      have hsub : U ∩ row1Set ⊆ ⋃ b ∈ Finset.Icc 1 B, row1Slice b := by
        rintro r ⟨⟨hrl, _⟩, a, b, ha, hb, rfl⟩
        refine Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨?_, ⟨a, ha, rfl⟩⟩⟩
        rw [Finset.mem_Icc]
        refine ⟨hb, ?_⟩
        by_contra hgtB
        have hbgt : B < b := Nat.lt_of_not_le hgtB
        have h2a : (Nat.cyclicElementOrderSum (2 ^ 1) : ℕ) ≤
            Nat.cyclicElementOrderSum (2 ^ a) :=
          Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow 2 ha) (pow_pos two_pos a)
        have h2a_ge : (3 : ℝ) ≤ Nat.cyclicElementOrderSum (2 ^ a) := by
          have h21 : (Nat.cyclicElementOrderSum (2 ^ 1) : ℝ) = 3 := by norm_num
          rw [← h21]; exact Nat.cast_le.mpr h2a
        have h2a_inv : 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) h2a_ge
        have h3b_ge : (b : ℝ) ≤ Nat.cyclicElementOrderSum (3 ^ b) := by
          have hb3 : b ≤ 3 ^ b := (Nat.lt_pow_self (by decide : 1 < 3)).le
          exact Nat.cast_le.mpr (hb3.trans (pow_le_cyclicElementOrderSum 3 b Nat.prime_three))
        have h3b_gt : 4 / δ < (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) :=
          lt_of_lt_of_le hB (le_trans (Nat.cast_le.mpr hbgt.le) h3b_ge)
        have h3b_pos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ b) := by
          linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ]
        have hdiff : row1Val a b - 1 / 3 ≤ 2 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) := by
          have hinvpos : (0 : ℝ) ≤ 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) := by positivity
          have hcoef : 5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ) ≤ 2 := by linarith
          calc row1Val a b - 1 / 3
              = (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℝ)) *
                  (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)) := by dsimp only [row1Val]; ring
            _ ≤ 2 * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoef hinvpos
            _ = 2 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) := by ring
        have hlt2 : 2 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) < δ / 2 := by
          rw [div_lt_iff₀ h3b_pos]
          have h1 : 4 < δ * (Nat.cyclicElementOrderSum (3 ^ b) : ℝ) :=
            (div_lt_iff₀ hδ).mp h3b_gt |>.trans_eq (by ring)
          linarith
        have : row1Val a b < x - δ / 2 := by dsimp only [δ] at *; linarith
        linarith
      have hx' : x ∈ derivedSet (⋃ b ∈ Finset.Icc 1 B, row1Slice b) :=
        derivedSet_mono _ _ hsub haccU
      rw [derivedSet_biUnion_finset] at hx'
      simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hx'
      obtain ⟨b, ⟨hb1, _⟩, hxb⟩ := hx'
      rw [derivedSet_row1Slice b, Set.mem_singleton_iff] at hxb
      rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
      · have h31 : (Nat.cyclicElementOrderSum (3 ^ 1) : ℝ) = 7 := by norm_num
        rw [h31] at hxb; left; left; linarith
      · have h32_nat : Nat.cyclicElementOrderSum (3 ^ 2) = 61 := by
          have h := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow 2
          omega
        have h32 : (Nat.cyclicElementOrderSum (3 ^ 2) : ℝ) = 61 := by exact_mod_cast h32_nat
        rw [h32] at hxb; left; right; left; linarith
      · right; exact ⟨b, hb3, hxb⟩
  · have hslice_sub : ∀ b : ℕ, 1 ≤ b → row1Slice b ⊆ row1Set := fun b hb r ⟨a, ha, hr⟩ ↦
      ⟨a, b, ha, hb, hr⟩
    rcases hx with (rfl | rfl | rfl) | ⟨b, hb, rfl⟩
    · have hmem : 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ 1) : ℝ)) ∈
          derivedSet (row1Slice 1) := by rw [derivedSet_row1Slice]; exact rfl
      have h31 : (Nat.cyclicElementOrderSum (3 ^ 1) : ℝ) = 7 := by norm_num
      have h47 : (4 / 7 : ℝ) =
          1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ 1) : ℝ)) := by
        rw [h31]; norm_num
      rw [h47]
      exact derivedSet_mono _ _ (hslice_sub 1 le_rfl) hmem
    · have hmem : 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ 2) : ℝ)) ∈
          derivedSet (row1Slice 2) := by rw [derivedSet_row1Slice]; exact rfl
      have h32_nat : Nat.cyclicElementOrderSum (3 ^ 2) = 61 := by
        have h := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow 2
        omega
      have h32 : (Nat.cyclicElementOrderSum (3 ^ 2) : ℝ) = 61 := by exact_mod_cast h32_nat
      have h22 : (22 / 61 : ℝ) =
          1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ 2) : ℝ)) := by
        rw [h32]; norm_num
      rw [h22]
      exact derivedSet_mono _ _ (hslice_sub 2 (by decide)) hmem
    · let g : ℕ → ℝ := fun n ↦ row1Val 1 (n + 1)
      have hgsub : Set.range g ⊆ row1Set := fun _ ⟨n, hn⟩ ↦ ⟨1, n + 1, le_rfl, by omega, hn.symm⟩
      have hne : ∀ n : ℕ, g n ≠ 1 / 3 := fun n h ↦ by
        have h3pos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ (n + 1)) :=
          Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 (n + 1) Nat.prime_three)
        have h21 : (Nat.cyclicElementOrderSum (2 ^ 1) : ℝ) = 3 := by norm_num
        dsimp only [g, row1Val] at h
        rw [h21] at h
        have hpos : (0 : ℝ) < 2 * (1 / (Nat.cyclicElementOrderSum (3 ^ (n + 1)) : ℝ)) := by
          positivity
        linarith
      have ht : Tendsto g atTop (𝓝 (1 / 3)) := by
        have h21 : (Nat.cyclicElementOrderSum (2 ^ 1) : ℝ) = 3 := by norm_num
        have hgeq :
            g = fun n ↦ 1 / 3 + 2 * (1 / (Nat.cyclicElementOrderSum (3 ^ (n + 1)) : ℝ)) := by
          ext n; dsimp only [g, row1Val]; rw [h21]; ring
        have hinv : Tendsto (fun n : ℕ ↦ 1 / (Nat.cyclicElementOrderSum (3 ^ (n + 1)) : ℝ))
            atTop (𝓝 0) := by
          refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
              (by norm_num)).comp (tendsto_add_atTop_nat 1))
          have hp : (0 : ℝ) < (3 ^ (n + 1) : ℕ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
          have hle := one_div_le_one_div_of_le hp
            (Nat.cast_le.mpr (pow_le_cyclicElementOrderSum 3 (n + 1) Nat.prime_three))
          simpa [one_div, inv_pow] using hle
        rw [hgeq]
        simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
      have hacc : (1 / 3 : ℝ) ∈ derivedSet (Set.range g) := by
        rw [mem_derivedSet]
        change (1 / 3 : ℝ) ∈ {y : ℝ | AccPt y (𝓟 (Set.range g))}
        rw [accPt_range_eq_singleton_of_tendsto ht hne]; rfl
      exact derivedSet_mono _ _ hgsub hacc
    · have hmem : 1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℝ)) ∈
          derivedSet (row1Slice b) := by rw [derivedSet_row1Slice]; exact rfl
      exact derivedSet_mono _ _ (hslice_sub b (by omega)) hmem

private lemma derivedSet_row12Set : derivedSet row12Set = {1 / 3} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hge : 1 / 3 ≤ x := derivedSet_subset_ge_of_forall_ge (fun r hr ↦ by
      dsimp only [row12Set] at hr
      rcases hr with ⟨m, hm, _, hr⟩
      rw [hr]
      have hpos : (0 : ℝ) < Nat.cyclicElementOrderSum m :=
        Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (by omega))
      have hmpos : (0 : ℝ) ≤ m := by positivity
      dsimp only [row12Val]
      have hterm : (0 : ℝ) ≤ (2 / 3) * ((m : ℝ) / (Nat.cyclicElementOrderSum m : ℝ)) := by
        positivity
      linarith) x hx
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rfl
    · exfalso
      let δ : ℝ := x - 1 / 3
      have hδ : 0 < δ := sub_pos.mpr hgt
      let U : Set ℝ := Set.Ioo (x - δ / 2) (x + δ / 2)
      have hU : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have haccU : AccPt x (𝓟 (U ∩ row12Set)) := hx.nhds_inter hU
      obtain ⟨M, hM⟩ := exists_nat_gt ((4 / (3 * δ)) ^ 2)
      have hsub : U ∩ row12Set ⊆ row12Val '' (Finset.range M : Set ℕ) := by
        rintro r ⟨⟨hrl, _⟩, m, hm, hodd, rfl⟩
        refine ⟨m, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_range]
        have hmul : m * m.totient ≤ Nat.cyclicElementOrderSum m :=
          mul_totient_le_cyclicElementOrderSum (by omega)
        have hm_pos : (0 : ℝ) < m := by positivity
        have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        have hpsi_pos : (0 : ℝ) < Nat.cyclicElementOrderSum m :=
          Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (by omega))
        have hratio : (m : ℝ) / (Nat.cyclicElementOrderSum m : ℝ) ≤ 1 / (m.totient : ℝ) := by
          rw [div_le_div_iff₀ hpsi_pos htot_pos, one_mul]
          exact_mod_cast hmul
        have hdiff : δ / 2 < (2 / 3) * (1 / (m.totient : ℝ)) := by
          have : row12Val m - 1 / 3 = (2 / 3) * ((m : ℝ) / (Nat.cyclicElementOrderSum m : ℝ)) := by
            dsimp only [row12Val]; ring
          have hlt1 : δ / 2 < row12Val m - 1 / 3 := by dsimp only [δ] at *; linarith
          linarith [mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        have htot_lt : (m.totient : ℝ) < 4 / (3 * δ) := by
          rw [lt_div_iff₀ (by positivity)]
          have h1 : δ / 2 * (m.totient : ℝ) < 2 / 3 := by
            calc δ / 2 * (m.totient : ℝ)
                < ((2 / 3) * (1 / (m.totient : ℝ))) * (m.totient : ℝ) :=
                  mul_lt_mul_of_pos_right hdiff htot_pos
              _ = 2 / 3 := by field_simp [htot_pos.ne']
          linarith
        have htot_sq : (m : ℝ) ≤ (m.totient : ℝ) ^ 2 := by
          exact_mod_cast totient_sq_ge_of_odd (by omega) hodd
        have hsq_lt : (m.totient : ℝ) ^ 2 < (4 / (3 * δ)) ^ 2 :=
          sq_lt_sq' (by linarith) htot_lt
        have hm_lt : (m : ℝ) < M := lt_of_le_of_lt (le_trans htot_sq hsq_lt.le) hM
        exact_mod_cast hm_lt
      have hfin : (U ∩ row12Set).Finite :=
        ((Finset.range M).finite_toSet.image row12Val).subset hsub
      exact hfin.not_infinite (Set.Infinite.of_accPt haccU)
  · rw [Set.mem_singleton_iff] at hx; subst hx
    let g : ℕ → ℝ := fun k ↦ row12Val (3 ^ (k + 3))
    have hgsub : Set.range g ⊆ row12Set := by
      rintro _ ⟨k, rfl⟩
      have h11 : 11 ≤ 3 ^ (k + 3) := by
        have h27 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 3 ≤ k + 3)
        omega
      exact ⟨3 ^ (k + 3), h11, Odd.pow (by decide), rfl⟩
    have hne : ∀ k : ℕ, g k ≠ 1 / 3 := fun k h ↦ by
      have hpos : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ (k + 3)) :=
        Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 (k + 3) Nat.prime_three)
      have hmpos : (0 : ℝ) < (3 ^ (k + 3) : ℕ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
      dsimp only [g, row12Val] at h
      have hpos' : (0 : ℝ) < (2 / 3) * ((3 ^ (k + 3) : ℕ) /
          (Nat.cyclicElementOrderSum (3 ^ (k + 3)) : ℝ)) := by positivity
      linarith
    have ht : Tendsto g atTop (𝓝 (1 / 3)) := by
      have hlim : Tendsto (fun k : ℕ ↦ ((3 ^ (k + 3) : ℕ) : ℝ) /
          (Nat.cyclicElementOrderSum (3 ^ (k + 3)) : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
            (by norm_num)).comp (tendsto_add_atTop_nat 2))
        have htot : (3 ^ (k + 3)).totient = 3 ^ (k + 2) * 2 := by
          rw [Nat.totient_prime_pow Nat.prime_three (by omega)]; norm_num
        have hmul := mul_totient_le_cyclicElementOrderSum (n := 3 ^ (k + 3))
          (pow_pos (by decide) _)
        rw [htot] at hmul
        have hpos_m : (0 : ℝ) < (3 ^ (k + 3) : ℕ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
        have hpos_psi : (0 : ℝ) < Nat.cyclicElementOrderSum (3 ^ (k + 3)) :=
          Nat.cast_pos.mpr (cyclicElementOrderSum_pow_pos 3 (k + 3) Nat.prime_three)
        have h1 : ((3 ^ (k + 3) : ℕ) : ℝ) / (Nat.cyclicElementOrderSum (3 ^ (k + 3)) : ℝ) ≤
            1 / (3 ^ (k + 2) : ℝ) := by
          rw [div_le_div_iff₀ hpos_psi (by positivity), one_mul]
          have hmulR : ((3 ^ (k + 3) : ℕ) : ℝ) * (3 ^ (k + 2) * 2 : ℝ) ≤
              Nat.cyclicElementOrderSum (3 ^ (k + 3)) := by exact_mod_cast hmul
          have hpowR : (3 ^ (k + 2) : ℝ) ≤ (3 ^ (k + 2) * 2 : ℝ) := by
            linarith [pow_pos (by norm_num : (0 : ℝ) < 3) (k + 2)]
          nlinarith
        simpa [one_div, inv_pow] using h1
      simpa [g, row12Val] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add
        ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul hlim)
    have hacc : (1 / 3 : ℝ) ∈ derivedSet (Set.range g) := by
      rw [mem_derivedSet]
      change (1 / 3 : ℝ) ∈ {y : ℝ | AccPt y (𝓟 (Set.range g))}
      rw [accPt_range_eq_singleton_of_tendsto ht hne]; rfl
    exact derivedSet_mono _ _ hgsub hacc

private lemma psiPrimeSet_ge_one_div_three_decomp :
    {r ∈ psiPrimeSet | 1 / 3 ≤ r} =
      {1} ∪ table2FinVals ∪ row1Set ∪ row2Set ∪ row3Set ∪ row4Set ∪ row5Set ∪
        row6Set ∪ row7Set ∪ row8Set ∪ row9Set ∪ row10Set ∪ row11Set ∪ row12Set := by
  ext r
  refine ⟨fun ⟨hr, hge⟩ ↦ ?_, fun hr ↦ ?_⟩
  · rw [mem_psiPrimeSet_iff] at hr
    rcases hr with ⟨G, _, _, hGr⟩
    have hleQ : (1 / 3 : ℚ) ≤ Group.normalizedElementOrderSum G := by
      rw [← hGr] at hge
      exact (Rat.cast_le (K := ℝ)).mp (by simpa using hge)
    rcases exists_table_of_ge_one_div_three.{0} G hleQ with
      hcyc | ⟨G₀, _, _, m, _, _, _, _, htab, _, hpsi⟩
    · left; left; left; left; left; left; left; left; left; left; left; left; left
      have h1 : Group.normalizedElementOrderSum G = 1 :=
        @IsCyclic.normalizedElementOrderSum_eq_one G _ _ hcyc
      rw [← hGr, h1]; norm_num
    · have hpsiG₀ : (Group.normalizedElementOrderSum G₀ : ℝ) = r := by
        rw [← hGr, hpsi]
      rcases htab with h1 | h2
      · rw [inTable1_iff] at h1
        rcases h1 with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
          ⟨b, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
          ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨m', hm', hodd, ⟨e⟩⟩
        · have p := (table1_row1_props ha hb).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; left; left; left; left; left; left; right
          exact ⟨a, b, ha, hb, rfl⟩
        · have p := (table1_row2_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; left; left; left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row3_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; left; left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row4_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row5_props hb).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; left; left; right
          exact ⟨b, hb, rfl⟩
        · have p := (table1_row6_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row7_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row8_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row9_props ha).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; left; right
          exact ⟨a, ha, rfl⟩
        · have p := (table1_row10_props hb).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; left; right
          exact ⟨b, hb, rfl⟩
        · have p := (table1_row11_props hb).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          left; right
          exact ⟨b, hb, rfl⟩
        · have p := (table1_row12_props hm' hodd).2.2.1
          rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e, p]
          push_cast
          right
          exact ⟨m', hm', hodd, rfl⟩
      · left; left; left; left; left; left; left; left; left; left; left; left; right
        rw [inTable2_iff] at h2
        rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row1_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row2_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row3_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row4_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row5_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row6_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row7_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row8_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row9_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row10_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row11_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row12_props.2.2.1]; push_cast; simp [table2FinVals]
        · obtain ⟨e⟩ := h; rw [← hpsiG₀, Group.normalizedElementOrderSum_congr e,
            table2_row13_props.2.2.1]; push_cast; simp [table2FinVals]
  · have of_val : ∀ {G : Type} [Group G] [Finite G],
        1 / 3 ≤ Group.normalizedElementOrderSum G →
        (Group.normalizedElementOrderSum G : ℝ) = r → r ∈ psiPrimeSet ∧ 1 / 3 ≤ r :=
      fun {G} _ _ hle hEq ↦
        ⟨(mem_psiPrimeSet_iff r).mpr ⟨G, inferInstance, inferInstance, hEq⟩,
          hEq ▸ by simpa using (Rat.cast_le (K := ℝ)).mpr hle⟩
    rcases hr with ((((((((((((rfl | hT2) | ⟨a, b, ha, hb, rfl⟩) | ⟨a, ha, rfl⟩) |
        ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) |
        ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) |
        ⟨m', hm', hodd, rfl⟩
    · refine ⟨(mem_psiPrimeSet_iff _).mpr ⟨Unit, inferInstance, inferInstance, ?_⟩, by norm_num⟩
      have h1 : Group.normalizedElementOrderSum Unit = 1 :=
        IsCyclic.normalizedElementOrderSum_eq_one Unit
      rw [h1]; norm_num
    · rcases hT2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact of_val table2_row1_props.2.2.2.le (by rw [table2_row1_props.2.2.1]; norm_num)
      · exact of_val table2_row2_props.2.2.2.le (by rw [table2_row2_props.2.2.1]; norm_num)
      · exact of_val table2_row3_props.2.2.2.le (by rw [table2_row3_props.2.2.1]; norm_num)
      · have : Finite (ZModSemidirectQuaternion 3 2) :=
          Finite.of_equiv _ SemidirectProduct.equivProd.symm
        exact of_val table2_row4_props.2.2.2.le (by rw [table2_row4_props.2.2.1]; norm_num)
      · have : Finite (SemidihedralGroup 0) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
        exact of_val table2_row5_props.2.2.2.le (by rw [table2_row5_props.2.2.1]; norm_num)
      · exact of_val table2_row6_props.2.2.2.le (by rw [table2_row6_props.2.2.1]; norm_num)
      · exact of_val table2_row7_props.2.2.2.le (by rw [table2_row7_props.2.2.1]; norm_num)
      · have : Finite (SplitMetacyclicGroup 15 4 (invUnit 15)
            (invUnit_pow_two_pow 15 (a := 2) (by omega))) :=
          Finite.of_equiv _ SemidirectProduct.equivProd.symm
        exact of_val table2_row8_props.2.2.2.le (by rw [table2_row8_props.2.2.1]; norm_num)
      · exact of_val table2_row9_props.2.2.2.le (by rw [table2_row9_props.2.2.1]; norm_num)
      · have : Finite (SplitMetacyclicGroup 11 4 (invUnit 11)
            (invUnit_pow_two_pow 11 (a := 2) (by omega))) :=
          Finite.of_equiv _ SemidirectProduct.equivProd.symm
        exact of_val table2_row10_props.2.2.2.le (by rw [table2_row10_props.2.2.1]; norm_num)
      · have : Finite (ZModSemidirectQuaternion 5 2) :=
          Finite.of_equiv _ SemidirectProduct.equivProd.symm
        exact of_val table2_row11_props.2.2.2.le (by rw [table2_row11_props.2.2.1]; norm_num)
      · exact of_val table2_row12_props.2.2.2.le (by rw [table2_row12_props.2.2.1]; norm_num)
      · exact of_val table2_row13_props.2.2.2.le (by rw [table2_row13_props.2.2.1]; norm_num)
    · have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩
      have : Finite (SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row1_props ha hb).2.2.2.1.le
        (by rw [(table1_row1_props ha hb).2.2.1]; push_cast; rfl)
    · have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
      exact of_val (table1_row2_props ha).2.2.2.2.2.le
        (by rw [(table1_row2_props ha).2.2.1]; push_cast; rfl)
    · have : Finite (ModularMaximalCyclicGroup 2 (a - 3)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row3_props ha).2.2.2.2.2.le
        (by rw [(table1_row3_props ha).2.2.1]; push_cast; rfl)
    · have : Finite (SplitMetacyclicGroup 5 (2 ^ a) (invUnit 5) (invUnit_pow_two_pow 5 ha)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row4_props ha).2.2.2.2.2.le
        (by rw [(table1_row4_props ha).2.2.1]; push_cast; rfl)
    · have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
      have : Finite (V4SemidirectCyclic b hb) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row5_props hb).2.2.2.2.2.le
        (by rw [(table1_row5_props hb).2.2.1]; push_cast; rfl)
    · have : Finite (SplitMetacyclicGroup 7 (2 ^ a) (invUnit 7) (invUnit_pow_two_pow 7 ha)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row6_props ha).2.2.2.2.2.le
        (by rw [(table1_row6_props ha).2.2.1]; push_cast; rfl)
    · have : Finite (SplitMetacyclicGroup 9 (2 ^ a) (invUnit 9) (invUnit_pow_two_pow 9 ha)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row7_props ha).2.2.2.2.2.le
        (by rw [(table1_row7_props ha).2.2.1]; push_cast; rfl)
    · have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
      exact of_val (table1_row8_props ha).2.2.2.2.2.le
        (by rw [(table1_row8_props ha).2.2.1]; push_cast; rfl)
    · have : Finite (C3SemidirectMod2 (a - 3)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row9_props ha).2.2.2.2.2.le
        (by rw [(table1_row9_props ha).2.2.1]; push_cast; rfl)
    · have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩
      exact of_val (table1_row10_props hb).2.2.2.1.le
        (by rw [(table1_row10_props hb).2.2.1]; push_cast; rfl)
    · have : Finite (ModularMaximalCyclicGroup 3 (b - 3)) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      exact of_val (table1_row11_props hb).2.2.2.1.le
        (by rw [(table1_row11_props hb).2.2.1]; push_cast; rfl)
    · have : NeZero m' := ⟨by omega⟩
      exact of_val (table1_row12_props hm' hodd).2.2.2.1.le
        (by rw [(table1_row12_props hm' hodd).2.2.1]; push_cast; rfl)

/-- **Corollary 2** (`Largesum.tex:229-236`): the set of accumulation points of
$\{\psi'(G) \ge 1/3 : G \text{ finite}\}$ equals `accTarget`. -/
theorem acc_psiPrimeSet_ge_one_div_three_eq :
    {x : ℝ | AccPt x (𝓟 {r ∈ psiPrimeSet | 1 / 3 ≤ r})} = accTarget := by
  change derivedSet {r ∈ psiPrimeSet | 1 / 3 ≤ r} = accTarget
  rw [psiPrimeSet_ge_one_div_three_decomp]
  simp only [derivedSet_union, derivedSet_finite_eq_empty (Set.finite_singleton _),
    derivedSet_finite_eq_empty table2FinVals_finite, derivedSet_row1Set, derivedSet_row12Set]
  rw [row2Set, row3Set, row4Set, row5Set, row6Set, row7Set, row8Set, row9Set, row10Set, row11Set,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (3 / 2 : ℝ) ≠ 0) 2,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (3 / 2 : ℝ) ≠ 0) 4,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (4 / 21 : ℝ) ≠ 0) 1,
    derivedSet_linear_prime_pow Nat.prime_three (by norm_num : (2 / 33 : ℝ) ≠ 0) 1,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (9 / 43 : ℝ) ≠ 0) 1,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (13 / 61 : ℝ) ≠ 0) 1,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (11 / 14 : ℝ) ≠ 0) 2,
    derivedSet_linear_prime_pow Nat.prime_two (by norm_num : (11 / 14 : ℝ) ≠ 0) 4,
    derivedSet_linear_prime_pow Nat.prime_three (by norm_num : (14 / 3 : ℝ) ≠ 0) 2,
    derivedSet_linear_prime_pow Nat.prime_three (by norm_num : (14 / 3 : ℝ) ≠ 0) 3]
  ext x
  simp only [Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    mem_accTarget_iff, Set.mem_insert_iff, false_or, or_assoc]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp
    · right; right; right; right; right; right; right; right; exact h
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h)
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · right; right; right; left; exact h

/-- **Corollary 2 (equivalent ambient form)** (`Largesum.tex:229-236`): the accumulation points of
$\Psi'$ that are at least $1/3$ are precisely `accTarget`. -/
theorem acc_psiPrimeSet_and_ge_one_div_three_eq :
    {x : ℝ | AccPt x (𝓟 psiPrimeSet) ∧ 1 / 3 ≤ x} = accTarget := by
  ext x
  refine ⟨fun ⟨hx, hge⟩ ↦ ?_, fun hx ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · simp
    · have hIoi : Set.Ioi (1 / 3 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hgt
      have hacc : AccPt x (𝓟 (Set.Ioi (1 / 3 : ℝ) ∩ psiPrimeSet)) := hx.nhds_inter hIoi
      have hsub : Set.Ioi (1 / 3 : ℝ) ∩ psiPrimeSet ⊆ {r ∈ psiPrimeSet | 1 / 3 ≤ r} :=
        fun r ⟨hgt', hr⟩ ↦ ⟨hr, hgt'.le⟩
      have hx' : x ∈ {y : ℝ | AccPt y (𝓟 {r ∈ psiPrimeSet | 1 / 3 ≤ r})} :=
        AccPt.mono hacc (principal_mono.mpr hsub)
      rwa [acc_psiPrimeSet_ge_one_div_three_eq] at hx'
  · rw [← acc_psiPrimeSet_ge_one_div_three_eq] at hx
    exact AccPt.mono hx (principal_mono.mpr fun _ hr ↦ hr.1)
  · rw [mem_accTarget_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨b, _, rfl⟩
    all_goals norm_num

/-- $1/3 \notin \Psi'$ (`Largesum.tex:238`). -/
theorem not_mem_psiPrimeSet_one_div_three : (1 / 3 : ℝ) ∉ psiPrimeSet := by
  intro h
  rw [mem_psiPrimeSet_iff] at h
  rcases h with ⟨G, _, _, hG⟩
  exact normalizedElementOrderSum_ne_one_div_three G
    (Rat.cast_injective (show ((Group.normalizedElementOrderSum G : ℚ) : ℝ) = ((1 / 3 : ℚ) : ℝ) by
      push_cast; exact hG))

/-- $4/7 \notin \Psi'$ (`Largesum.tex:239`). -/
theorem not_mem_psiPrimeSet_four_div_seven : (4 / 7 : ℝ) ∉ psiPrimeSet := by
  intro h
  rw [mem_psiPrimeSet_iff] at h
  rcases h with ⟨G, _, _, hG⟩
  exact normalizedElementOrderSum_ne_four_div_seven G
    (Rat.cast_injective (show ((Group.normalizedElementOrderSum G : ℚ) : ℝ) = ((4 / 7 : ℚ) : ℝ) by
      push_cast; exact hG))

/-- $1/2 \notin \Psi'$ (`Largesum.tex:239`). -/
theorem not_mem_psiPrimeSet_one_div_two : (1 / 2 : ℝ) ∉ psiPrimeSet := by
  intro h
  rw [mem_psiPrimeSet_iff] at h
  rcases h with ⟨G, _, _, hG⟩
  exact normalizedElementOrderSum_ne_one_div_two G
    (Rat.cast_injective (show ((Group.normalizedElementOrderSum G : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) by
      push_cast; exact hG))

/-- $3/7 = \psi'(D_{12}) = \lim_{a \to \infty} \psi'(C_5 \rtimes C_{2^a})$ is both an element
of $\Psi'$ and an accumulation point of $\Psi'$ (`Largesum.tex:240`). -/
theorem mem_and_accPt_three_div_seven :
    (3 / 7 : ℝ) ∈ psiPrimeSet ∧
    AccPt (3 / 7 : ℝ) (𝓟 psiPrimeSet) ∧
    Tendsto
      (fun a : ℕ ↦ (Group.normalizedElementOrderSum (SplitMetacyclicGroup 5 (2 ^ (a + 1))
        (invUnit 5) (invUnit_pow_two_pow 5 (Nat.succ_pos a))) : ℝ))
      atTop (𝓝 (3 / 7)) := by
  have hmem : (3 / 7 : ℝ) ∈ psiPrimeSet := by
    refine (mem_psiPrimeSet_iff _).mpr ⟨DihedralGroup 6, inferInstance, inferInstance, ?_⟩
    rw [normalizedElementOrderSum_dihedral_twelve_eq]
    norm_num
  have hacc : AccPt (3 / 7 : ℝ) (𝓟 psiPrimeSet) := by
    have h : (3 / 7 : ℝ) ∈ accTarget := by simp
    rw [← acc_psiPrimeSet_and_ge_one_div_three_eq] at h
    exact h.1
  have hlim : Tendsto
      (fun a : ℕ ↦ (Group.normalizedElementOrderSum (SplitMetacyclicGroup 5 (2 ^ (a + 1))
        (invUnit 5) (invUnit_pow_two_pow 5 (Nat.succ_pos a))) : ℝ))
      atTop (𝓝 (3 / 7)) := by
    have heq : (fun a : ℕ ↦ (Group.normalizedElementOrderSum (SplitMetacyclicGroup 5 (2 ^ (a + 1))
        (invUnit 5) (invUnit_pow_two_pow 5 (Nat.succ_pos a))) : ℝ)) =
        fun a : ℕ ↦ 3 / 7 + (4 / 21) * (1 / (Nat.cyclicElementOrderSum (2 ^ (a + 1)) : ℝ)) := by
      ext a
      have : Finite (SplitMetacyclicGroup 5 (2 ^ (a + 1)) (invUnit 5)
          (invUnit_pow_two_pow 5 (Nat.succ_pos a))) :=
        Finite.of_equiv _ SemidirectProduct.equivProd.symm
      rw [(table1_row4_props (Nat.succ_pos a)).2.2.1]
      push_cast; rfl
    rw [heq]
    have hinv : Tendsto (fun a : ℕ ↦ 1 / (Nat.cyclicElementOrderSum (2 ^ (a + 1)) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun a ↦ by positivity) (fun a ↦ ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).comp (tendsto_add_atTop_nat 1))
      have hp : (0 : ℝ) < (2 ^ (a + 1) : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos _)
      have hle := one_div_le_one_div_of_le hp
        (Nat.cast_le.mpr (pow_le_cyclicElementOrderSum 2 (a + 1) Nat.prime_two))
      simpa [one_div, inv_pow] using hle
    simpa using (tendsto_const_nhds (x := (3 / 7 : ℝ))).add
      ((tendsto_const_nhds (x := (4 / 21 : ℝ))).mul hinv)
  exact ⟨hmem, hacc, hlim⟩

/-- **Introduction accumulation remark** (`Largesum.tex:91-95`): $1/3$ is the greatest element of
$\mathrm{acc}(\mathrm{acc}(\Psi'))$. -/
theorem isGreatest_acc_acc_psiPrime :
    IsGreatest {x : ℝ | AccPt x (𝓟 {y : ℝ | AccPt y (𝓟 psiPrimeSet)})} (1 / 3) := by
  let seq : ℕ → ℝ := fun k ↦
    1 / 3 + (5 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ (k + 3)) : ℝ))
  have hchain := accTarget_chain_decreasing
  have hmem_acc : AccPt (1 / 3 : ℝ) (𝓟 {y : ℝ | AccPt y (𝓟 psiPrimeSet)}) := by
    have hsub : Set.range seq ⊆ {y : ℝ | AccPt y (𝓟 psiPrimeSet)} := by
      rintro _ ⟨k, rfl⟩
      have hmemT : seq k ∈ accTarget := (mem_accTarget_iff (seq k)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨k + 3, by omega, rfl⟩))))))))
      rw [← acc_psiPrimeSet_and_ge_one_div_three_eq] at hmemT
      exact hmemT.1
    have hne : ∀ k : ℕ, seq k ≠ 1 / 3 := fun k h ↦
      (hchain.2.2.2.2.2.2.2.2.1 (k + 3) (by omega)).ne' h
    have ht : Tendsto seq atTop (𝓝 (1 / 3)) :=
      hchain.2.2.2.2.2.2.2.2.2.comp (tendsto_add_atTop_nat 3)
    have hpt : (1 / 3 : ℝ) ∈ {x : ℝ | AccPt x (𝓟 (Set.range seq))} := by
      rw [accPt_range_eq_singleton_of_tendsto ht hne]; rfl
    exact AccPt.mono hpt (principal_mono.mpr hsub)
  refine ⟨hmem_acc, fun x hx ↦ ?_⟩
  by_contra hgt
  have hxgt : 1 / 3 < x := not_le.mp hgt
  have haccIoi : AccPt x (𝓟 (Set.Ioi (1 / 3 : ℝ) ∩ {y : ℝ | AccPt y (𝓟 psiPrimeSet)})) :=
    hx.nhds_inter (isOpen_Ioi.mem_nhds hxgt)
  have hsubT : Set.Ioi (1 / 3 : ℝ) ∩ {y : ℝ | AccPt y (𝓟 psiPrimeSet)} ⊆ accTarget := by
    rintro y ⟨hygt, hyacc⟩
    rw [← acc_psiPrimeSet_and_ge_one_div_three_eq]
    exact ⟨hyacc, hygt.le⟩
  have hxT : x ∈ derivedSet accTarget := AccPt.mono haccIoi (principal_mono.mpr hsubT)
  have haccT_eq : accTarget =
      {4 / 7, 1 / 2, 3 / 7, 13 / 33, 16 / 43, 22 / 61, 5 / 14, 1 / 3} ∪ Set.range seq := by
    ext y
    simp only [accTarget_def, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
    refine or_congr_right ⟨fun ⟨b, hb, hy⟩ ↦ ⟨b - 3, by simp [seq, Nat.sub_add_cancel hb, hy]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + 3, by omega, hk.symm⟩⟩
  have hfin : ({4 / 7, 1 / 2, 3 / 7, 13 / 33, 16 / 43, 22 / 61, 5 / 14, 1 / 3} : Set ℝ).Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
      (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))))))
  have hne : ∀ k : ℕ, seq k ≠ 1 / 3 := fun k h ↦
    (hchain.2.2.2.2.2.2.2.2.1 (k + 3) (by omega)).ne' h
  have ht : Tendsto seq atTop (𝓝 (1 / 3)) :=
    hchain.2.2.2.2.2.2.2.2.2.comp (tendsto_add_atTop_nat 3)
  rw [haccT_eq, derivedSet_union, derivedSet_finite_eq_empty hfin, Set.empty_union] at hxT
  change x ∈ {z : ℝ | AccPt z (𝓟 (Set.range seq))} at hxT
  rw [accPt_range_eq_singleton_of_tendsto ht hne, Set.mem_singleton_iff] at hxT
  linarith

end CorollaryTwoAndMaxAcc

end Papers.arxiv_2610_27846
