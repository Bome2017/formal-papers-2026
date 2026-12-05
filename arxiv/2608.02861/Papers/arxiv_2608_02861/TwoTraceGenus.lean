module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02861.CombinatoricsGenus
public import Papers.arxiv_2608_02861.GUEGenusMoments

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Positivity

/-!
# Higher-Genus Schwinger--Dyson Hierarchy, Exponential Growth Bounds, and Two-Trace Factorization

This module formalizes the higher-genus one-trace Schwinger--Dyson recursion, uniform exponential
growth bounds on fixed-genus moments and connected two-trace correlators, the connected
three-trace large-$N$ factorization, and the planar connected two-trace Schwinger--Dyson recursion
for `arXiv:2608.02861v1` under standard Lean axioms:

- Factorial bound $\#\mathrm{Pair}(2n) \le 2^n n!$ (`card_perfectMatching_fin_two_mul_le`).
- Polynomial-in-$N^{-2}$ coefficient uniqueness (`eq_of_sum_pow_one_div_nat_eq`) and the exact
  genus-$g$ one-trace Schwinger--Dyson recursion (`genusMoment_sd`).
- Exponential growth bounds for fixed-genus pair partitions (`exists_exp_bound_pairGenus`),
  genus-$g$ moments (`exists_norm_genusMoment_bound`), and connected genus-$h$ two-trace moments
  (`exists_norm_connGenusMoment_bound`).
- Split connected three-trace expectation (`gueTwoTraceSplitConnExp`), its $O(N^{-1})$ large-$N$
  factorization (`exists_norm_gueTwoTraceSplitConnExp_sub_le`,
  `tendsto_one_div_mul_gueTwoTraceSplitConnExp_sub`), planar connected two-trace moments
  (`planarConnMoment`), and the planar connected two-trace Schwinger--Dyson recursion
  (`planarConnMoment_sd`).

## Main declarations

- `Papers.«arxiv-2608.02861».card_perfectMatching_fin_two_mul_le`
- `Papers.«arxiv-2608.02861».eq_of_sum_pow_one_div_nat_eq`,
  `Papers.«arxiv-2608.02861».genusMoment_sd`
- `Papers.«arxiv-2608.02861».exists_exp_bound_pairGenus`,
  `Papers.«arxiv-2608.02861».exists_norm_genusMoment_bound`,
  `Papers.«arxiv-2608.02861».exists_norm_connGenusMoment_bound`
- `Papers.«arxiv-2608.02861».gueTwoTraceSplitConnExp`,
  `Papers.«arxiv-2608.02861».tendsto_one_div_mul_gueTwoTraceSplitConnExp_sub`,
  `Papers.«arxiv-2608.02861».planarConnMoment`, `Papers.«arxiv-2608.02861».planarConnMoment_sd`

## Source correspondence

- `arXiv:2608.02861v1`, `eq:SD-full`, `eq:genus-exp-W-Delta`, `thm:genus-g-loop`
- `arXiv:2608.02861v1`, Appendix A (`app:closed`): `eq:two-trace-conn`,
  `eq:three-trace-factorisation`, `eq:planar-connected-moments`, `eq:two-trace-planar-recursion`

## Formalization notes

None.
-/

public section

open Complex Equiv Equiv.Perm Filter Finset Function MeasureTheory Matrix ProbabilityTheory
open TauCeti Topology
open scoped BigOperators Matrix Nat

namespace Papers.arxiv_2608_02861

noncomputable section

/-! ### 1. Total Matching Factorial Bound -/

private lemma doubleFactorial_two_mul_sub_one_le :
    ∀ n : ℕ, (2 * n - 1)‼ ≤ 2 ^ n * n.factorial
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [show 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]
    calc ((2 * (n + 1) - 1) + 2) * (2 * (n + 1) - 1)‼
        ≤ (2 * (n + 2)) * (2 ^ (n + 1) * (n + 1).factorial) :=
          Nat.mul_le_mul (by omega) (doubleFactorial_two_mul_sub_one_le (n + 1))
      _ = 2 ^ (n + 2) * (n + 2).factorial := by
          rw [pow_succ 2 (n + 1), Nat.factorial_succ (n + 1)]; ring

/-- The total number of pair partitions of $2n$ elements is at most $2^n n!$. -/
theorem card_perfectMatching_fin_two_mul_le (n : ℕ) :
    Fintype.card (PerfectMatching (Fin (2 * n))) ≤ 2 ^ n * n.factorial := by
  rw [TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))]
  exact doubleFactorial_two_mul_sub_one_le n

/-! ### 2. Polynomial-in-$N^{-2}$ Uniqueness and Genus-$g$ Schwinger--Dyson Recursion -/

private lemma tendsto_sum_finset' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_pow_one_div_nat' (m : ℕ) (c : ℕ → ℂ) :
    Tendsto (fun N : ℕ ↦ ∑ g ∈ Finset.range (m + 1), ((1 / (N : ℂ)) ^ (2 * g)) * c g)
      atTop (𝓝 (c 0)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 / (N : ℂ))) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hsum : (fun N : ℕ ↦ ∑ g ∈ Finset.range (m + 1), ((1 / (N : ℂ)) ^ (2 * g)) * c g) =
      fun N : ℕ ↦ c 0 + ∑ g ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * (g + 1))) * c (g + 1) := by
    ext N; rw [Finset.sum_range_succ']; simp [add_comm]
  rw [hsum]
  have htail : Tendsto
      (fun N : ℕ ↦ ∑ g ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * (g + 1))) * c (g + 1))
      atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _g ∈ Finset.range m, (0 : ℂ) by simp]
    refine tendsto_sum_finset' (Finset.range m) fun g _ ↦ ?_
    simpa [zero_pow (by omega : 2 * (g + 1) ≠ 0)] using
      (h1.pow (2 * (g + 1))).mul_const (c (g + 1))
  simpa only [add_zero] using (tendsto_const_nhds (x := c 0)).add htail

/-- Coefficient uniqueness for finite polynomials in $N^{-2}$: if two expansions in powers of
$N^{-2}$ agree for every integer $N \ge 1$, then all their coefficients agree. -/
theorem eq_of_sum_pow_one_div_nat_eq :
    ∀ {M : ℕ} {a b : ℕ → ℂ},
      (∀ N : ℕ, 1 ≤ N →
        ∑ g ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * g)) * a g =
          ∑ g ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * g)) * b g) →
      ∀ g < M, a g = b g
  | 0, _, _, _, g, hg => by omega
  | m + 1, a, b, h, g, hg => by
    have hev : (fun N : ℕ ↦ ∑ k ∈ Finset.range (m + 1), ((1 / (N : ℂ)) ^ (2 * k)) * a k) =ᶠ[atTop]
        fun N : ℕ ↦ ∑ k ∈ Finset.range (m + 1), ((1 / (N : ℂ)) ^ (2 * k)) * b k :=
      Filter.eventually_ge_atTop 1 |>.mono fun N hN ↦ h N hN
    have h0 : a 0 = b 0 :=
      tendsto_nhds_unique (tendsto_sum_pow_one_div_nat' m a)
        ((tendsto_sum_pow_one_div_nat' m b).congr' hev.symm)
    rcases Nat.eq_zero_or_pos g with rfl | hgpos
    · exact h0
    · have hshift : ∀ N : ℕ, 1 ≤ N →
          ∑ k ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * k)) * a (k + 1) =
            ∑ k ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * k)) * b (k + 1) := by
        intro N hN
        have hinv0 : ((1 / (N : ℂ)) ^ 2) ≠ 0 :=
          pow_ne_zero 2 (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        have hN_eq := h N hN
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hN_eq
        simp only [mul_zero, pow_zero, one_mul, h0] at hN_eq
        have hfac : ∀ c : ℕ → ℂ,
            (∑ k ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * (k + 1))) * c (k + 1)) =
              ((1 / (N : ℂ)) ^ 2) *
                ∑ k ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * k)) * c (k + 1) := fun c ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, mul_assoc]
        have htail := add_right_cancel hN_eq; rw [hfac a, hfac b] at htail
        exact mul_left_cancel₀ hinv0 htail
      simpa [Nat.sub_add_cancel hgpos] using eq_of_sum_pow_one_div_nat_eq hshift (g - 1) (by omega)

/-- `genusMoment d g I` vanishes whenever $\lfloor |I| / 2 \rfloor < g$. -/
theorem genusMoment_eq_zero_of_gt (d : ℕ) {g : ℕ} (I : List (Fin d)) (hg : I.length / 2 < g) :
    genusMoment d g I = 0 := by
  rcases Nat.even_or_odd I.length with heven | hodd
  · let n := I.length / 2
    have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := heven; omega
    rw [genusMoment_even I hI]
    have hemp : Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
        pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro π _ ⟨hpg, _⟩
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · have hzero : ∀ m : ℕ, m = 0 → ∀ q : PerfectMatching (Fin (2 * m)), pairGenus q = 0 := by
          rintro m rfl q; exact pairGenus_zero_size q
        have := hzero n hn0 π; omega
      · have : NeZero n := ⟨hn.ne'⟩; have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
        have hpos : 0 < orbitCount (finRotate (2 * n) * π.val) := Equiv.Perm.orbitCount_pos _
        have hgen := two_mul_pairGenus_add π; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
  · exact genusMoment_odd hodd

/-- `connGenusMoment d h K L` vanishes whenever $|K| + |L| < 4h + 2$. -/
theorem connGenusMoment_eq_zero_of_lt (d : ℕ) {h : ℕ} (K L : List (Fin d))
    (hh : K.length + L.length < 4 * h + 2) : connGenusMoment d h K L = 0 := by
  rw [connGenusMoment_def]
  have hemp : Finset.univ.filter (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
      IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
        IsColorMatched (Sum.elim K.get L.get) π) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro π _ ⟨hconn, hbg, _⟩
    obtain ⟨i₀, _, _⟩ := (isConnectedBipartite_iff π).mp hconn
    have : Nonempty (Fin K.length ⊕ Fin L.length) := ⟨Sum.inl i₀⟩
    have hpos : 0 < orbitCount (bipartiteCycle K.length L.length * π.val) :=
      Equiv.Perm.orbitCount_pos _
    have hgen := two_mul_bipartiteGenus_add hconn; omega
  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- `connGenusMoment d h K L` vanishes whenever $\lfloor (|K| + |L|) / 4 \rfloor < h$. -/
theorem connGenusMoment_eq_zero_of_gt (d : ℕ) {h : ℕ} (K L : List (Fin d))
    (hh : (K.length + L.length) / 4 < h) : connGenusMoment d h K L = 0 :=
  connGenusMoment_eq_zero_of_lt d K L (by omega)

private lemma gueMomentFinN_eq_sum_range_of_lt {d N M : ℕ} [NeZero N] (I : List (Fin d))
    (hM : I.length / 2 < M) :
    gueMomentFinN d N I = ∑ g ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * g)) * genusMoment d g I := by
  rw [gueMomentFinN_eq_sum_genusMoment]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun g _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot; rw [genusMoment_eq_zero_of_gt d I (by omega), mul_zero]

private lemma gueConnMomentFinN_eq_sum_range_of_lt {d N M : ℕ} [NeZero N] (K L : List (Fin d))
    (hM : (K.length + L.length) / 4 < M) :
    gueConnMomentFinN d N K L =
      ∑ h ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * h)) * connGenusMoment d h K L := by
  rw [gueConnMomentFinN_eq_sum_connGenusMoment]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun h _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [connGenusMoment_eq_zero_of_gt d K L (by omega), mul_zero]

private lemma mul_gueMomentFinN_eq_sum_antidiagonal {d N M : ℕ} [NeZero N] (K L : List (Fin d))
    (hM : K.length / 2 + L.length / 2 < M) :
    gueMomentFinN d N K * gueMomentFinN d N L =
      ∑ r ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * r)) *
          ∑ p ∈ Finset.antidiagonal r, genusMoment d p.1 K * genusMoment d p.2 L := by
  rw [gueMomentFinN_eq_sum_genusMoment K, gueMomentFinN_eq_sum_genusMoment L,
    Finset.sum_mul_sum, ← Finset.sum_product']
  let S := Finset.range (K.length / 2 + 1) ×ˢ Finset.range (L.length / 2 + 1)
  have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ Finset.range M := by
    rintro ⟨p₁, p₂⟩ hp; simp only [S, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  have hsub : S.filter (fun p ↦ p.1 + p.2 = r) ⊆ Finset.antidiagonal r := fun p hp ↦
    Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl fun p hp ↦ by
    have hpr : p.1 + p.2 = r := (Finset.mem_filter.mp hp).2
    have hexp : 2 * p.1 + 2 * p.2 = 2 * r := by omega
    calc (((1 / (N : ℂ)) ^ (2 * p.1)) * genusMoment d p.1 K) *
            (((1 / (N : ℂ)) ^ (2 * p.2)) * genusMoment d p.2 L)
        = ((1 / (N : ℂ)) ^ (2 * p.1) * (1 / (N : ℂ)) ^ (2 * p.2)) *
            (genusMoment d p.1 K * genusMoment d p.2 L) := by ring
      _ = ((1 / (N : ℂ)) ^ (2 * r)) * (genusMoment d p.1 K * genusMoment d p.2 L) := by
          rw [← pow_add, hexp]]
  refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
  have hnotS : p ∉ S := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hs, Finset.mem_antidiagonal.mp hp⟩)
  simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnotS
  rcases hnotS with h1 | h2
  · rw [genusMoment_eq_zero_of_gt d K (by omega), zero_mul, mul_zero]
  · rw [genusMoment_eq_zero_of_gt d L (by omega), mul_zero, mul_zero]

/-- Exact genus-$g$ one-trace Schwinger--Dyson recursion ($g \ge 1$):
$M_{I\mu; g} = -\sum_{I = K \mu L} \bigl(\sum_{g_1 + g_2 = g} M_{K; g_1} M_{L; g_2} +
M^{\mathrm{conn}}_{K; L; g - 1}\bigr)$. -/
theorem genusMoment_sd (d : ℕ) {g : ℕ} (hg : 1 ≤ g) (I : List (Fin d)) (μ : Fin d) :
    genusMoment d g (I ++ [μ]) =
      -∑ k : Fin I.length,
        if I.get k = μ then
          (∑ p ∈ Finset.antidiagonal g,
            genusMoment d p.1 (I.take k.1) * genusMoment d p.2 (I.drop (k.1 + 1))) +
            connGenusMoment d (g - 1) (I.take k.1) (I.drop (k.1 + 1))
        else 0 := by
  let M := max (g + 1) (I.length + 2)
  have hgM : g < M := by omega
  have hpoly : ∀ N : ℕ, 1 ≤ N →
      ∑ r ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * r)) * genusMoment d r (I ++ [μ]) =
        ∑ r ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * r)) *
          (-∑ k : Fin I.length,
            if I.get k = μ then
              (∑ p ∈ Finset.antidiagonal r,
                genusMoment d p.1 (I.take k.1) * genusMoment d p.2 (I.drop (k.1 + 1))) +
                (if r = 0 then 0 else connGenusMoment d (r - 1) (I.take k.1) (I.drop (k.1 + 1)))
            else 0) := by
    intro N hN; have : NeZero N := ⟨by omega⟩
    have hlhs := gueMomentFinN_eq_sum_range_of_lt (d := d) (N := N) (M := M) (I ++ [μ])
      (by simp [M]; omega)
    rw [← hlhs, gueMomentFinN_sd]; simp_rw [mul_neg, Finset.sum_neg_distrib]; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : I.get k = μ
    · simp only [hk, ↓reduceIte]; let K := I.take k.1; let L := I.drop (k.1 + 1)
      have hKL : K.length + L.length + 1 = I.length := by
        have hklt : k.1 < I.length := k.2; simp [K, L, List.length_take, List.length_drop]; omega
      have hprod := mul_gueMomentFinN_eq_sum_antidiagonal (d := d) (N := N) (M := M) K L (by omega)
      have hconn : (1 / (N : ℂ) ^ 2) * gueConnMomentFinN d N K L =
          ∑ r ∈ Finset.range M, ((1 / (N : ℂ)) ^ (2 * r)) *
            (if r = 0 then 0 else connGenusMoment d (r - 1) K L) := by
        have hM1 : M = (M - 1) + 1 := by omega
        rw [gueConnMomentFinN_eq_sum_range_of_lt (M := M - 1) K L (by omega), Finset.mul_sum, hM1,
          Finset.sum_range_succ']
        simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [← _root_.one_div_pow, show 2 * (h + 1) = 2 + 2 * h by omega, pow_add, mul_assoc]
      rw [hprod, hconn, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (mul_add _ _ _).symm
    · simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h), mul_zero, Finset.sum_const_zero]
  have hcoeff := eq_of_sum_pow_one_div_nat_eq hpoly g hgM
  have hg0 : g ≠ 0 := by omega
  simpa [hg0] using hcoeff

/-! ### 3. Exponential Growth of Fixed-Genus Pairings and Moments -/

private def pairGenusCard (g n : ℕ) : ℝ :=
  (Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = g} : ℝ)

private lemma pairGenusCard_nonneg (g n : ℕ) : 0 ≤ pairGenusCard g n := by
  dsimp [pairGenusCard]; positivity

private lemma isColorMatched_fin_one {V : Type*} (w : V → Fin 1) (π : PerfectMatching V) :
    IsColorMatched w π := by rw [isColorMatched_iff]; intro v; exact Subsingleton.elim _ _

private lemma norm_genusMoment_one_replicate (g n : ℕ) :
    ‖genusMoment 1 g (List.replicate (2 * n) 0)‖ = pairGenusCard g n := by
  have hlen : (List.replicate (2 * n) (0 : Fin 1)).length = 2 * n := List.length_replicate
  rw [genusMoment_even _ hlen, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  have hfilt : (Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
      pairGenus π = g ∧ IsColorMatched (fun i ↦ (List.replicate (2 * n) (0 : Fin 1)).get
        (finCongr hlen.symm i)) π)).card =
      Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = g} := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun π ↦ by simp [isColorMatched_fin_one])
  rw [hfilt]; rfl

private lemma pairGenusCard_zero_of_pos {g : ℕ} (hg : 1 ≤ g) : pairGenusCard g 0 = 0 := by
  rw [← norm_genusMoment_one_replicate g 0]
  have h0 : List.replicate (2 * 0) (0 : Fin 1) = [] := rfl
  have hg0 : g ≠ 0 := by omega
  rw [h0, genusMoment_nil, ite_eq_right hg0, norm_zero]

private lemma nat_sq_le_four_pow : ∀ m : ℕ, m * m ≤ 4 ^ m
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have hpow : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
      induction k with | zero => simp | succ k ih => omega
    have hm : m + 2 ≤ 2 ^ (m + 2) := (Nat.le_succ (m + 2)).trans (hpow (m + 2))
    calc (m + 2) * (m + 2) ≤ 2 ^ (m + 2) * 2 ^ (m + 2) := Nat.mul_le_mul hm hm
      _ = 4 ^ (m + 2) := by rw [← mul_pow]; norm_num

private lemma norm_connGenusMoment_le_of_pairGenusCard (d h : ℕ) {C R : ℝ}
    (hC : 1 ≤ C) (hR : 4 ≤ R) (hb : ∀ n : ℕ, pairGenusCard h n ≤ C * R ^ n)
    (K L : List (Fin d)) :
    ‖connGenusMoment d h K L‖ ≤ (4 * C) * (4 * R) ^ ((K.length + L.length) / 2) := by
  rcases Nat.even_or_odd (K.length + L.length) with heven | hodd
  · let m := (K.length + L.length) / 2
    have hm_eq : K.length + L.length = 2 * m := by obtain ⟨k, hk⟩ := heven; omega
    rw [connGenusMoment_def, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_natCast]
    rcases lt_or_ge (K.length + L.length) 4 with hlt4 | hge4
    · have hcard_le : (Finset.univ.filter
          (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
            IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
              IsColorMatched (Sum.elim K.get L.get) π)).card ≤ 1 := by
        calc _ ≤ Fintype.card (PerfectMatching (Fin K.length ⊕ Fin L.length)) :=
              Finset.card_le_univ _
          _ = (2 * m - 1)‼ :=
              TauCeti.card_perfectMatching (Fin K.length ⊕ Fin L.length) (by simp [hm_eq])
          _ ≤ 1 := by rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
                      · rw [hm0]; decide
                      · rw [hm1]; decide
      have h1_le : ((1 : ℕ) : ℝ) ≤ (4 * C) * (4 * R) ^ m := by
        have hpow : (1 : ℝ) ≤ (4 * R) ^ m := one_le_pow₀ (by linarith); push_cast; nlinarith
      exact (Nat.cast_le.mpr hcard_le).trans h1_le
    · have hsub : (Finset.univ.filter
          (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
            IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
              IsColorMatched (Sum.elim K.get L.get) π)).card ≤
          Fintype.card {π : PerfectMatching (Fin K.length ⊕ Fin L.length) //
            IsConnectedBipartite π ∧ bipartiteGenus π = h} := by
        rw [Fintype.card_subtype]
        exact Finset.card_le_card fun π hπ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ π, (Finset.mem_filter.mp hπ).2.1,
            (Finset.mem_filter.mp hπ).2.2.1⟩
      have hm_sub : (K.length + L.length - 2) / 2 = m - 1 := by omega
      have hcutR : ((Finset.univ.filter
          (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
            IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
              IsColorMatched (Sum.elim K.get L.get) π)).card : ℝ) ≤
          (K.length : ℝ) * (L.length : ℝ) * pairGenusCard h (m - 1) := by
        have hcast : ((K.length * L.length * Fintype.card
            {π' : PerfectMatching (Fin (2 * ((K.length + L.length - 2) / 2))) //
              pairGenus π' = h} : ℕ) : ℝ) =
            (K.length : ℝ) * (L.length : ℝ) * pairGenusCard h (m - 1) := by
          rw [hm_sub]; dsimp [pairGenusCard]; push_cast; ring
        have hcb := card_bipartiteGenus_le h K.length L.length hge4
        exact (Nat.cast_le.mpr (hsub.trans hcb)).trans_eq hcast
      have hsq : (K.length + L.length) * (K.length + L.length) = 4 * (m * m) := by
        rw [hm_eq]; ring
      have hKL_mul : K.length * L.length ≤ 4 * 4 ^ m :=
        (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans
          (hsq.le.trans (Nat.mul_le_mul_left 4 (nat_sq_le_four_pow m)))
      have hKL_real : (K.length : ℝ) * (L.length : ℝ) ≤ 4 * (4 : ℝ) ^ m := by exact_mod_cast hKL_mul
      have hpg : pairGenusCard h (m - 1) ≤ C * R ^ m :=
        (hb (m - 1)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.sub_le m 1)) (by linarith))
      calc _ ≤ (K.length : ℝ) * (L.length : ℝ) * pairGenusCard h (m - 1) := hcutR
        _ ≤ (4 * (4 : ℝ) ^ m) * (C * R ^ m) :=
            mul_le_mul hKL_real hpg (pairGenusCard_nonneg h (m - 1)) (by positivity)
        _ = (4 * C) * (4 * R) ^ m := by rw [mul_pow]; ring
  · rw [connGenusMoment_def]
    have hemp : IsEmpty (PerfectMatching (Fin K.length ⊕ Fin L.length)) :=
      TauCeti.isEmpty_perfectMatching_of_not_even
        (by simpa [Fintype.card_sum] using Nat.not_even_iff_odd.mpr hodd)
    rw [Finset.univ_eq_empty]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, norm_zero]
    positivity

private lemma three_mul_sum_four_pow (n : ℕ) :
    3 * (∑ j ∈ Finset.range n, (4 : ℝ) ^ j) + 1 = (4 : ℝ) ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma conv_gronwall_bound {a : ℕ → ℝ} {B M : ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (hB : 0 ≤ B) (hM : 1 ≤ M) (ha0 : a 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      a n ≤ 2 * (∑ j ∈ Finset.range n, M ^ (n - 1 - j) * a j) + B * M ^ (n - 1)) :
    ∀ n : ℕ, a n ≤ B * (4 * M) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha0, pow_zero, mul_one]; exact hB
    · have hsum_le : ∑ j ∈ Finset.range n, M ^ (n - 1 - j) * a j ≤
          B * M ^ (n - 1) * ∑ j ∈ Finset.range n, (4 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hpowM : M ^ (n - 1 - j) * (4 * M) ^ j = M ^ (n - 1) * (4 : ℝ) ^ j := by
          rw [mul_pow, show M ^ (n - 1 - j) * ((4 : ℝ) ^ j * M ^ j) =
            (M ^ (n - 1 - j) * M ^ j) * (4 : ℝ) ^ j by ring, ← pow_add,
            show n - 1 - j + j = n - 1 by have := Finset.mem_range.mp hj; omega]
        calc M ^ (n - 1 - j) * a j ≤ M ^ (n - 1 - j) * (B * (4 * M) ^ j) :=
              mul_le_mul_of_nonneg_left (ih j (Finset.mem_range.mp hj)) (by positivity)
          _ = B * (M ^ (n - 1 - j) * (4 * M) ^ j) := by ring
          _ = B * M ^ (n - 1) * (4 : ℝ) ^ j := by rw [hpowM]; ring
      have hS_eq := three_mul_sum_four_pow n
      have h2S : 2 * (∑ j ∈ Finset.range n, (4 : ℝ) ^ j) + 1 ≤ (4 : ℝ) ^ n := by
        have : 0 ≤ ∑ j ∈ Finset.range n, (4 : ℝ) ^ j := Finset.sum_nonneg fun j _ ↦ by positivity
        linarith
      have hMn : M ^ (n - 1) ≤ M ^ n := pow_le_pow_right₀ hM (Nat.sub_le n 1)
      have _ := ha_nonneg n
      calc a n ≤ 2 * (∑ j ∈ Finset.range n, M ^ (n - 1 - j) * a j) + B * M ^ (n - 1) := hrec n hn
        _ ≤ 2 * (B * M ^ (n - 1) * ∑ j ∈ Finset.range n, (4 : ℝ) ^ j) + B * M ^ (n - 1) := by
            linarith
        _ = B * M ^ (n - 1) * (2 * (∑ j ∈ Finset.range n, (4 : ℝ) ^ j) + 1) := by ring
        _ ≤ B * M ^ (n - 1) * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2S (by positivity)
        _ ≤ B * M ^ n * (4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMn hB) (by positivity)
        _ = B * (4 * M) ^ n := by rw [mul_pow]; ring

private lemma two_mul_sub_one_le_two_pow : ∀ n : ℕ, 1 ≤ n → 2 * n - 1 ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := two_mul_sub_one_le_two_pow (n + 1) (by omega); rw [pow_succ]; omega

private lemma exists_exp_bound_pairGenus_ge_four (g : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ R ≥ (4 : ℝ), ∀ n : ℕ, pairGenusCard g n ≤ C * R ^ n := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · refine ⟨1, le_rfl, 4, le_rfl, fun n ↦ ?_⟩
      dsimp [pairGenusCard]; rw [one_mul]; exact_mod_cast card_pairGenus_zero_le n
    · let cFun : {h : ℕ // h < g} → ℝ := fun h ↦ Classical.choose (ih h.1 h.2)
      have hcFun : ∀ h : {h : ℕ // h < g},
          1 ≤ cFun h ∧ ∃ R ≥ (4 : ℝ), ∀ n : ℕ, pairGenusCard h.1 n ≤ cFun h * R ^ n :=
        fun h ↦ Classical.choose_spec (ih h.1 h.2)
      let rFun : {h : ℕ // h < g} → ℝ := fun h ↦ Classical.choose (hcFun h).2
      have hrFun : ∀ h : {h : ℕ // h < g},
          4 ≤ rFun h ∧ ∀ n : ℕ, pairGenusCard h.1 n ≤ cFun h * (rFun h) ^ n :=
        fun h ↦ Classical.choose_spec (hcFun h).2
      let sSub : Finset {h : ℕ // h < g} :=
        (Finset.range g).attach.map
          ⟨fun x ↦ ⟨x.1, Finset.mem_range.mp x.2⟩,
            fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hs_ne : sSub.Nonempty := ⟨⟨0, hg⟩, Finset.mem_map.mpr
        ⟨⟨0, Finset.mem_range.mpr hg⟩, Finset.mem_attach _ _, rfl⟩⟩
      let C₀ : ℝ := sSub.sup' hs_ne cFun; let R₀ : ℝ := sSub.sup' hs_ne rFun
      have hmem : ∀ {h : ℕ} (hh : h < g), (⟨h, hh⟩ : {h : ℕ // h < g}) ∈ sSub := fun hh ↦
        Finset.mem_map.mpr ⟨⟨_, Finset.mem_range.mpr hh⟩, Finset.mem_attach _ _, rfl⟩
      have hC₀ : 1 ≤ C₀ := (hcFun ⟨0, hg⟩).1.trans (Finset.le_sup' cFun (hmem hg))
      have hR₀ : 4 ≤ R₀ := (hrFun ⟨0, hg⟩).1.trans (Finset.le_sup' rFun (hmem hg))
      have hIH : ∀ {h : ℕ}, h < g → ∀ n : ℕ, pairGenusCard h n ≤ C₀ * R₀ ^ n := fun {h} hh n ↦ by
        exact ((hrFun ⟨_, hh⟩).2 n).trans (mul_le_mul (Finset.le_sup' cFun (hmem hh))
          (pow_le_pow_left₀ (by linarith [(hrFun ⟨_, hh⟩).1]) (Finset.le_sup' rFun (hmem hh)) n)
          (pow_nonneg (by linarith [(hrFun ⟨_, hh⟩).1]) n) (by linarith))
      let M : ℝ := 8 * R₀; let B : ℝ := max 1 (2 * ((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀))
      refine ⟨B, le_max_left _ _, 4 * M, by dsimp [M]; linarith, ?_⟩
      refine conv_gronwall_bound (pairGenusCard_nonneg g) (by positivity) (by dsimp [M]; linarith)
        (pairGenusCard_zero_of_pos hg) fun n hn ↦ ?_
      rw [← norm_genusMoment_one_replicate g n, show List.replicate (2 * n) (0 : Fin 1) =
          List.replicate (2 * n - 1) 0 ++ [0] by
          rw [← List.replicate_succ', show 2 * n - 1 + 1 = 2 * n by omega],
        genusMoment_sd 1 hg (List.replicate (2 * n - 1) 0) 0, norm_neg]
      let I0 := List.replicate (2 * n - 1) (0 : Fin 1)
      have hI0_len : I0.length = 2 * n - 1 := List.length_replicate
      have h0_le : ∀ m : ℕ, pairGenusCard 0 m ≤ M ^ m := fun m ↦
        (by dsimp [pairGenusCard]; exact_mod_cast card_pairGenus_zero_le m :
            pairGenusCard 0 m ≤ (4 : ℝ) ^ m).trans
          (pow_le_pow_left₀ (by positivity) (by dsimp [M]; linarith) m)
      have htri : ‖∑ k : Fin I0.length,
          if I0.get k = 0 then
            (∑ p ∈ Finset.antidiagonal g,
              genusMoment 1 p.1 (I0.take k.1) * genusMoment 1 p.2 (I0.drop (k.1 + 1))) +
              connGenusMoment 1 (g - 1) (I0.take k.1) (I0.drop (k.1 + 1))
          else 0‖ ≤
          ∑ k : Fin I0.length,
            ((if Even k.1 then
                M ^ (k.1 / 2) * pairGenusCard g (n - 1 - k.1 / 2) +
                  M ^ (n - 1 - k.1 / 2) * pairGenusCard g (k.1 / 2)
              else 0) + ((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀) * (4 * R₀) ^ (n - 1)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        have hk0 : I0.get k = 0 := Subsingleton.elim _ _; simp only [hk0, ↓reduceIte]
        have hklt : k.1 < 2 * n - 1 := hI0_len ▸ k.2
        have htake_eq : I0.take k.1 = List.replicate k.1 (0 : Fin 1) := by
          simp [I0, List.take_replicate, Nat.min_eq_left hklt.le]
        have hdrop_eq : I0.drop (k.1 + 1) = List.replicate (2 * n - 2 - k.1) (0 : Fin 1) := by
          simp only [I0, List.drop_replicate]; congr 1; omega
        have hconn_le : ‖connGenusMoment 1 (g - 1) (I0.take k.1) (I0.drop (k.1 + 1))‖ ≤
            (4 * C₀) * (4 * R₀) ^ (n - 1) := by
          have hb := norm_connGenusMoment_le_of_pairGenusCard 1 (g - 1) hC₀ hR₀ (hIH (by omega))
            (I0.take k.1) (I0.drop (k.1 + 1))
          have h1 : (I0.take k.1).length = k.1 := by rw [htake_eq, List.length_replicate]
          have h2 : (I0.drop (k.1 + 1)).length = 2 * n - 2 - k.1 := by
            rw [hdrop_eq, List.length_replicate]
          have hdiv : ((I0.take k.1).length + (I0.drop (k.1 + 1)).length) / 2 = n - 1 := by
            rw [h1, h2]; omega
          rwa [hdiv] at hb
        rcases Nat.even_or_odd k.1 with hevk | hoddk
        · rw [ite_eq_left_iff.mpr fun hn' ↦ False.elim (hn' hevk)]
          let j := k.1 / 2; have hj_eq : k.1 = 2 * j := by obtain ⟨q, hq⟩ := hevk; omega
          have htake_j : I0.take k.1 = List.replicate (2 * j) 0 := htake_eq.trans (by rw [hj_eq])
          have hdrop_j : I0.drop (k.1 + 1) = List.replicate (2 * (n - 1 - j)) 0 :=
            hdrop_eq.trans (by congr 1; omega)
          have hterm_le : ∀ p ∈ Finset.antidiagonal g,
              ‖genusMoment 1 p.1 (I0.take k.1) * genusMoment 1 p.2 (I0.drop (k.1 + 1))‖ ≤
                (if p = (0, g) then M ^ j * pairGenusCard g (n - 1 - j) else 0) +
                (if p = (g, 0) then M ^ (n - 1 - j) * pairGenusCard g j else 0) +
                C₀ ^ 2 * (4 * R₀) ^ (n - 1) := by
            intro p hp; have hsum_p : p.1 + p.2 = g := Finset.mem_antidiagonal.mp hp
            rw [htake_j, hdrop_j, norm_mul, norm_genusMoment_one_replicate,
              norm_genusMoment_one_replicate]
            have hpos_tail : 0 ≤ C₀ ^ 2 * (4 * R₀) ^ (n - 1) := by positivity
            by_cases hp0 : p.1 = 0
            · have hpeq : p = (0, g) := Prod.ext hp0 (by omega)
              have hpne : (0, g) ≠ (g, 0) := fun h ↦ by have := congrArg Prod.fst h; omega
              rw [hpeq, ite_eq_left rfl, ite_eq_right (fun h ↦ False.elim (hpne h)), add_zero]
              have := mul_le_mul_of_nonneg_right (h0_le j) (pairGenusCard_nonneg g (n - 1 - j))
              linarith
            · by_cases hp20 : p.2 = 0
              · have hpeq : p = (g, 0) := Prod.ext (by omega) hp20
                have hpne : (g, 0) ≠ (0, g) := fun h ↦ by have := congrArg Prod.fst h; omega
                rw [hpeq, ite_eq_right (fun h ↦ False.elim (hpne h)), ite_eq_left rfl, zero_add]
                have := mul_le_mul_of_nonneg_right (h0_le (n - 1 - j)) (pairGenusCard_nonneg g j)
                linarith [mul_comm (M ^ (n - 1 - j)) (pairGenusCard g j)]
              · rw [ite_eq_right (fun h ↦ False.elim (hp0 (congrArg Prod.fst h))),
                  ite_eq_right (fun h ↦ False.elim (hp20 (congrArg Prod.snd h))),
                  zero_add, zero_add]
                calc pairGenusCard p.1 j * pairGenusCard p.2 (n - 1 - j)
                    ≤ (C₀ * R₀ ^ j) * (C₀ * R₀ ^ (n - 1 - j)) :=
                      mul_le_mul (hIH (by omega) j) (hIH (by omega) _)
                        (pairGenusCard_nonneg _ _) (by positivity)
                  _ = C₀ ^ 2 * R₀ ^ (n - 1) := by
                      rw [show C₀ * R₀ ^ j * (C₀ * R₀ ^ (n - 1 - j)) =
                        C₀ ^ 2 * (R₀ ^ j * R₀ ^ (n - 1 - j)) by ring, ← pow_add,
                        show j + (n - 1 - j) = n - 1 by omega]
                  _ ≤ C₀ ^ 2 * (4 * R₀) ^ (n - 1) :=
                      mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
          have hsum_anti := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_antidiagonal,
            zero_add, add_zero, ↓reduceIte, Finset.sum_const, Finset.Nat.card_antidiagonal,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum_anti
          have hnorm_add := norm_add_le
            (∑ p ∈ Finset.antidiagonal g,
              genusMoment 1 p.1 (I0.take k.1) * genusMoment 1 p.2 (I0.drop (k.1 + 1)))
            (connGenusMoment 1 (g - 1) (I0.take k.1) (I0.drop (k.1 + 1)))
          dsimp only [j] at hsum_anti; linarith
        · rw [ite_eq_right_iff.mpr fun hev ↦ False.elim ((Nat.not_even_iff_odd.mpr hoddk) hev)]
          have hanti_zero : (∑ p ∈ Finset.antidiagonal g,
              genusMoment 1 p.1 (I0.take k.1) * genusMoment 1 p.2 (I0.drop (k.1 + 1))) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [genusMoment_odd (by rw [htake_eq, List.length_replicate]; exact hoddk), zero_mul]
          rw [hanti_zero, zero_add]
          have hpos_extra : 0 ≤ (g + 1 : ℝ) * C₀ ^ 2 * (4 * R₀) ^ (n - 1) := by positivity
          linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at htri
      have hlen_cast : (I0.length : ℝ) = ((2 * n - 1 : ℕ) : ℝ) := congrArg Nat.cast hI0_len
      have heven_sum : (∑ k : Fin I0.length,
          if Even k.1 then
            M ^ (k.1 / 2) * pairGenusCard g (n - 1 - k.1 / 2) +
              M ^ (n - 1 - k.1 / 2) * pairGenusCard g (k.1 / 2)
          else 0) =
          2 * ∑ j ∈ Finset.range n, M ^ (n - 1 - j) * pairGenusCard g j := by
        let embEven : Fin n ↪ Fin I0.length :=
          ⟨fun j ↦ ⟨2 * j.1, by rw [hI0_len]; omega⟩,
            fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsup : Finset.univ.filter (fun k : Fin I0.length ↦ Even k.1) =
            Finset.univ.map embEven := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rintro ⟨j, hj⟩
            have hk_lt : k.1 < 2 * n - 1 := hI0_len ▸ k.2; have hjlt : j < n := by omega
            refine ⟨⟨j, hjlt⟩, Fin.ext ?_⟩; change 2 * j = k.1; omega
          · rintro ⟨j, hj⟩
            have hv : (embEven j).1 = k.1 := congrArg Fin.val hj
            change 2 * j.1 = k.1 at hv; exact ⟨j.1, by omega⟩
        rw [← Finset.sum_filter, hsup, Finset.sum_map,
          show (∑ j : Fin n,
              (M ^ ((embEven j).1 / 2) * pairGenusCard g (n - 1 - (embEven j).1 / 2) +
                M ^ (n - 1 - (embEven j).1 / 2) * pairGenusCard g ((embEven j).1 / 2))) =
            ∑ j ∈ Finset.range n,
              (M ^ j * pairGenusCard g (n - 1 - j) + M ^ (n - 1 - j) * pairGenusCard g j) by
            rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show (embEven j).1 / 2 = j.1 from Nat.mul_div_right j.1 (by omega)],
          Finset.sum_add_distrib]
        have hrefl := Finset.sum_range_reflect (fun j ↦ M ^ j * pairGenusCard g (n - 1 - j)) n
        have hrefl' : (∑ j ∈ Finset.range n, M ^ j * pairGenusCard g (n - 1 - j)) =
            ∑ j ∈ Finset.range n, M ^ (n - 1 - j) * pairGenusCard g j := by
          rw [← hrefl]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [show n - 1 - (n - 1 - j) = j by have := Finset.mem_range.mp hj; omega]
        rw [hrefl', two_mul]
      have hinhom_le : ((2 * n - 1 : ℕ) : ℝ) *
          (((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀) * (4 * R₀) ^ (n - 1)) ≤ B * M ^ (n - 1) := by
        have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (n - 1) := by
          have hnat := two_mul_sub_one_le_two_pow n hn
          rw [show (2 ^ n : ℕ) = 2 * 2 ^ (n - 1) by
            rw [← pow_succ', show n - 1 + 1 = n by omega]] at hnat
          exact_mod_cast hnat
        have hB_ge : 2 * ((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀) ≤ B := le_max_right _ _
        have hM_pow : (2 : ℝ) ^ (n - 1) * (4 * R₀) ^ (n - 1) = M ^ (n - 1) := by
          rw [← mul_pow]; dsimp [M]; ring_nf
        calc ((2 * n - 1 : ℕ) : ℝ) * (((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀) * (4 * R₀) ^ (n - 1))
            ≤ (2 * (2 : ℝ) ^ (n - 1)) *
                (((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀) * (4 * R₀) ^ (n - 1)) :=
              mul_le_mul_of_nonneg_right h2n (by positivity)
          _ = (2 * ((g + 1 : ℝ) * C₀ ^ 2 + 4 * C₀)) * M ^ (n - 1) := by rw [← hM_pow]; ring
          _ ≤ B * M ^ (n - 1) := mul_le_mul_of_nonneg_right hB_ge (by positivity)
      rw [heven_sum, hlen_cast] at htri; linarith

/-- Uniform exponential growth bound on the number of pair partitions of fixed genus $g$:
there exist $C, R > 0$ such that $\#\mathrm{Pair}_g(2n) \le C R^n$ for every $n \ge 0$. -/
theorem exists_exp_bound_pairGenus (g : ℕ) :
    ∃ C > 0, ∃ R > 0, ∀ n : ℕ,
      (Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = g} : ℝ) ≤ C * R ^ n := by
  obtain ⟨C, hC, R, hR, hb⟩ := exists_exp_bound_pairGenus_ge_four g
  exact ⟨C, by linarith, R, by linarith, hb⟩

/-- Uniform exponential growth bound on genus-$g$ GUE moments $M_{I; g}$ across all words $I$. -/
theorem exists_norm_genusMoment_bound (d g : ℕ) :
    ∃ C > 0, ∃ r > 0, ∀ I : List (Fin d), ‖genusMoment d g I‖ ≤ C * r ^ I.length := by
  obtain ⟨C, hC, R, hR, hb⟩ := exists_exp_bound_pairGenus_ge_four g
  refine ⟨C, by linarith, R, by linarith, fun I ↦ ?_⟩
  rcases Nat.even_or_odd I.length with heven | hodd
  · let n := I.length / 2; have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := heven; omega
    rw [genusMoment_even I hI, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hsub : (Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
        pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card ≤
        Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = g} := by
      rw [Fintype.card_subtype]
      exact Finset.card_le_card fun π hπ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, (Finset.mem_filter.mp hπ).2.1⟩
    calc ((Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
            pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card : ℝ)
        ≤ pairGenusCard g n := Nat.cast_le.mpr hsub
      _ ≤ C * R ^ n := hb n
      _ ≤ C * R ^ I.length :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith)
  · rw [genusMoment_odd hodd, norm_zero]; positivity

/-- Uniform exponential growth bound on connected genus-$h$ two-trace moments
$M^{\mathrm{conn}}_{K; L; h}$ across all word pairs $(K, L)$. -/
theorem exists_norm_connGenusMoment_bound (d h : ℕ) :
    ∃ C > 0, ∃ r > 0, ∀ K L : List (Fin d),
      ‖connGenusMoment d h K L‖ ≤ C * r ^ (K.length + L.length) := by
  obtain ⟨C, hC, R, hR, hb⟩ := exists_exp_bound_pairGenus_ge_four h
  refine ⟨4 * C, by linarith, 4 * R, by linarith, fun K L ↦ ?_⟩
  exact (norm_connGenusMoment_le_of_pairGenusCard d h hC hR hb K L).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.div_le_self _ 2))
      (by linarith))

/-! ### 4. Connected Three-Trace Factorization and Planar Two-Trace Schwinger--Dyson -/

/-- Split connected three-trace GUE expectation
$\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L ; \mathrm{tr}\, A_J \rangle_{\mathrm{c}} =
\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \, \mathrm{tr}\, A_J \rangle -
\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \rangle \langle \mathrm{tr}\, A_J \rangle$. -/
def gueTwoTraceSplitConnExp (d N : ℕ) (K L J : List (Fin d)) : ℂ :=
  gueThreeTraceExp d N K L J - gueTwoTraceExp d N K L * gueTraceExp d N J

theorem gueTwoTraceSplitConnExp_def (d N : ℕ) (K L J : List (Fin d)) :
    gueTwoTraceSplitConnExp d N K L J =
      gueThreeTraceExp d N K L J - gueTwoTraceExp d N K L * gueTraceExp d N J := by
  unfold gueTwoTraceSplitConnExp; rfl

private def HasSumChord {α β : Type*} (π : PerfectMatching (α ⊕ β)) : Prop :=
  ∃ a : α, ∃ b : β, π.val (Sum.inl a) = Sum.inr b

private instance instDecidableHasSumChord {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (π : PerfectMatching (α ⊕ β)) : Decidable (HasSumChord π) := by
  dsimp [HasSumChord]; infer_instance

private def sumCongrPMGen {α β : Type*} (p : PerfectMatching α × PerfectMatching β) :
    PerfectMatching (α ⊕ β) :=
  PerfectMatching.ofInvolutive (f := Perm.sumCongr p.1.val p.2.val)
    (by rintro (a | b) <;> simp [p.1.apply_apply, p.2.apply_apply])
    (by rintro (a | b) <;> simp [p.1.apply_ne, p.2.apply_ne])

private lemma sumCongrPMGen_val {α β : Type*} (p : PerfectMatching α × PerfectMatching β) :
    (sumCongrPMGen p).val = Perm.sumCongr p.1.val p.2.val :=
  Equiv.ext fun z ↦ PerfectMatching.ofInvolutive_apply _ _ z

private lemma hR_not_hasSumChord {α β : Type*}
    (π : {π : PerfectMatching (α ⊕ β) // ¬ HasSumChord π}) (b : β) :
    (π.1.val (Sum.inr b)).isRight := by
  rcases h : π.1.val (Sum.inr b) with a | _
  · exact False.elim (π.2 ⟨a, b, π.1.apply_eq_of_apply_eq h⟩)
  · rfl

private lemma hR'_not_hasSumChord {α β : Type*}
    (π : {π : PerfectMatching (α ⊕ β) // ¬ HasSumChord π}) (a : α) :
    ((PerfectMatching.congr (Equiv.sumComm α β) π.1).val (Sum.inr a)).isRight := by
  have hL := π.1.isLeft_apply_inl (hR_not_hasSumChord π) a
  rcases h : π.1.val (Sum.inl a) with _ | _ <;> simp_all

private def disconnectedSumEquiv (α β : Type*) :
    (PerfectMatching α × PerfectMatching β) ≃
      {π : PerfectMatching (α ⊕ β) // ¬ HasSumChord π} where
  toFun p := ⟨sumCongrPMGen p, by rintro ⟨a, b, h⟩; rw [sumCongrPMGen_val] at h; simp at h⟩
  invFun π :=
    (π.1.restrictInl (hR_not_hasSumChord π),
      (PerfectMatching.congr (Equiv.sumComm α β) π.1).restrictInl (hR'_not_hasSumChord π))
  left_inv p := Prod.ext
    (Subtype.ext (Equiv.ext fun a ↦ @Sum.inl_injective α β _ _
      (by rw [TauCeti.PerfectMatching.inl_restrictInl_val, sumCongrPMGen_val]; rfl)))
    (Subtype.ext (Equiv.ext fun b ↦ @Sum.inl_injective β α _ _
      (by rw [TauCeti.PerfectMatching.inl_restrictInl_val]; simp [sumCongrPMGen_val])))
  right_inv π := Subtype.ext (Subtype.ext (Equiv.ext fun z ↦ by
    rw [sumCongrPMGen_val]
    rcases z with a | b
    · exact TauCeti.PerfectMatching.inl_restrictInl_val _ _ a
    · have h := TauCeti.PerfectMatching.inl_restrictInl_val
        (PerfectMatching.congr (Equiv.sumComm α β) π.1) (hR'_not_hasSumChord π) b
      simp only [PerfectMatching.congr_val_apply, Equiv.sumComm_symm, Equiv.sumComm_apply] at h
      exact (Equiv.sumComm α β).injective h))

private def wickTerm {V : Type*} [Fintype V] {d : ℕ} (N : ℕ)
    (τ : Perm V) (w : V → Fin d) (π : PerfectMatching V) : ℂ :=
  if IsColorMatched w π then
    (1 / (N : ℂ)) ^ (Fintype.card V / 2) * (N : ℂ) ^ orbitCount (τ * π.val)
  else 0

private lemma wickTerm_sumCongr {α β : Type*} [Fintype α] [Fintype β] {d : ℕ} (N : ℕ)
    (τ₁ : Perm α) (τ₂ : Perm β) (w₁ : α → Fin d) (w₂ : β → Fin d)
    (p : PerfectMatching α × PerfectMatching β) :
    wickTerm N (Perm.sumCongr τ₁ τ₂) (Sum.elim w₁ w₂) (disconnectedSumEquiv α β p).1 =
      wickTerm N τ₁ w₁ p.1 * wickTerm N τ₂ w₂ p.2 := by
  classical
  have hval : ((disconnectedSumEquiv α β p).1).val = Perm.sumCongr p.1.val p.2.val :=
    sumCongrPMGen_val p
  have hcm : IsColorMatched (Sum.elim w₁ w₂) (disconnectedSumEquiv α β p).1 ↔
      IsColorMatched w₁ p.1 ∧ IsColorMatched w₂ p.2 := by
    simp only [isColorMatched_iff, Sum.forall, hval, Perm.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  have he₁ := TauCeti.even_card_of_nonempty_perfectMatching α ⟨p.1⟩
  have he₂ := TauCeti.even_card_of_nonempty_perfectMatching β ⟨p.2⟩
  have hdiv : Fintype.card (α ⊕ β) / 2 = Fintype.card α / 2 + Fintype.card β / 2 := by
    simp only [Fintype.card_sum]; obtain ⟨k₁, hk₁⟩ := he₁; obtain ⟨k₂, hk₂⟩ := he₂; omega
  have hmul : Perm.sumCongr τ₁ τ₂ * Perm.sumCongr p.1.val p.2.val =
      Perm.sumCongr (τ₁ * p.1.val) (τ₂ * p.2.val) := by ext (a | b) <;> simp
  have horb : orbitCount (Perm.sumCongr τ₁ τ₂ * ((disconnectedSumEquiv α β p).1).val) =
      orbitCount (τ₁ * p.1.val) + orbitCount (τ₂ * p.2.val) := by
    rw [hval, hmul, Perm.orbitCount_sumCongr]
  dsimp only [wickTerm]
  by_cases hc : IsColorMatched w₁ p.1 ∧ IsColorMatched w₂ p.2
  · simp only [hc.1, hc.2, hcm.mpr hc, ↓reduceIte, hdiv, horb, pow_add]; ring
  · simp only [hcm.not.mpr hc, ↓reduceIte]
    rcases not_and_or.mp hc with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma sum_wickTerm_not_hasSumChord {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {d : ℕ} (N : ℕ) (τ₁ : Perm α) (τ₂ : Perm β)
    (w₁ : α → Fin d) (w₂ : β → Fin d) :
    (∑ π : PerfectMatching (α ⊕ β),
      if ¬ HasSumChord π then
        wickTerm N (Perm.sumCongr τ₁ τ₂) (Sum.elim w₁ w₂) π
      else 0) =
      (∑ π₁ : PerfectMatching α, wickTerm N τ₁ w₁ π₁) *
        (∑ π₂ : PerfectMatching β, wickTerm N τ₂ w₂ π₂) := by
  rw [← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun π : PerfectMatching (α ⊕ β) ↦ ¬ HasSumChord π)
      (p := fun π ↦ ¬ HasSumChord π) (fun _ ↦ by simp)
      (fun π ↦ wickTerm N (Perm.sumCongr τ₁ τ₂) (Sum.elim w₁ w₂) π),
    ← (disconnectedSumEquiv α β).sum_comp, Finset.sum_mul_sum,
    ← (Fintype.sum_prod_type fun p : PerfectMatching α × PerfectMatching β ↦
      wickTerm N τ₁ w₁ p.1 * wickTerm N τ₂ w₂ p.2)]
  exact Finset.sum_congr rfl fun p _ ↦ wickTerm_sumCongr N τ₁ τ₂ w₁ w₂ p

private lemma wickTerm_congr_apply {V W : Type*} [Fintype V] [Fintype W] {d : ℕ}
    (N : ℕ) (e : V ≃ W) (τ : Perm W) (w : W → Fin d) (π : PerfectMatching V) :
    wickTerm N (e.symm.permCongr τ) (w ∘ e) π =
      wickTerm N τ w (PerfectMatching.congr e π) := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  have hcm : IsColorMatched (w ∘ e) π ↔ IsColorMatched w (PerfectMatching.congr e π) := by
    rw [isColorMatched_iff, isColorMatched_iff]
    exact ⟨fun h u ↦ by
        simpa [Function.comp_def, PerfectMatching.congr_val_apply] using h (e.symm u),
      fun h v ↦ by simpa [Function.comp_def, PerfectMatching.congr_val_apply] using h (e v)⟩
  have hconj : e.permCongr (e.symm.permCongr τ * π.val) = τ * (PerfectMatching.congr e π).val := by
    ext u; simp [permCongr_apply]
  have horb : orbitCount (e.symm.permCongr τ * π.val) =
      orbitCount (τ * (PerfectMatching.congr e π).val) := by
    rw [← hconj, Equiv.orbitCount_permCongr]
  dsimp only [wickTerm]; rw [hcard, horb]; exact if_congr hcm rfl rfl

private def triEquiv1 (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ≃ Fin m₁ ⊕ (Fin m₂ ⊕ Fin m₃) :=
  Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin m₃)

private def triEquiv2 (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ≃ Fin m₂ ⊕ (Fin m₁ ⊕ Fin m₃) :=
  (Equiv.sumCongr (Equiv.sumComm (Fin m₁) (Fin m₂)) (Equiv.refl (Fin m₃))).trans
    (Equiv.sumAssoc (Fin m₂) (Fin m₁) (Fin m₃))

private def tripartiteCycle (m₁ m₂ m₃ : ℕ) : Perm ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) :=
  Perm.sumCongr (bipartiteCycle m₁ m₂) (finRotate m₃)

private lemma quotient_mk_eq_of_finRotate_zpow {V : Type*} (H : Subgroup (Perm V)) (τ : Perm V)
    (hτ : τ ∈ H) {m : ℕ} (emb : Fin m → V) (hm : 0 < m)
    (hpow : ∀ r : ℤ, ∀ i : Fin m, (τ ^ r) (emb i) = emb ((finRotate m ^ r) i)) :
    ∀ i : Fin m, (⟦emb i⟧ : MulAction.orbitRel.Quotient H V) = ⟦emb ⟨0, hm⟩⟧ := by
  intro i
  have hle : orbitCount (finRotate m) ≤ 1 := by
    rw [TauCeti.orbitCount_finRotate]; split_ifs <;> omega
  obtain ⟨r, hr⟩ := (TauCeti.orbitCount_le_one_iff.mp hle) ⟨0, hm⟩ i
  refine Quotient.sound (s := MulAction.orbitRel H V) ⟨⟨τ ^ r, zpow_mem hτ r⟩, ?_⟩
  change (τ ^ r) (emb ⟨0, hm⟩) = emb i; rw [hpow r ⟨0, hm⟩, hr]

private lemma orbitCount_tripartite_connected_le {m₁ m₂ m₃ : ℕ}
    (π : PerfectMatching ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃))
    (hc1 : HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π))
    (hc2 : HasSumChord (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃) π))
    (hc3 : HasSumChord π) :
    orbitCount (tripartiteCycle m₁ m₂ m₃ * π.val) + 1 ≤ (m₁ + m₂ + m₃) / 2 := by
  obtain ⟨i₁, b₁, hb₁⟩ := hc1; obtain ⟨j₂, b₂, hb₂⟩ := hc2; obtain ⟨x₃, k₃, hk₃⟩ := hc3
  have hm1 : 0 < m₁ := Fin.pos i₁; have hm2 : 0 < m₂ := Fin.pos j₂; have hm3 : 0 < m₃ := Fin.pos k₃
  let V := (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃; let τ := tripartiteCycle m₁ m₂ m₃
  have heven : Even (m₁ + m₂ + m₃) := by
    simpa [V, Fintype.card_sum] using TauCeti.even_card_of_nonempty_perfectMatching V ⟨π⟩
  have horb_pi : 2 * orbitCount π.val = m₁ + m₂ + m₃ := by
    simpa [V, Nat.card_sum, Nat.card_fin] using π.prop.two_mul_orbitCount
  have horb_τ : orbitCount τ = 3 := by
    dsimp [τ, tripartiteCycle]
    rw [bipartiteCycle_def, Perm.orbitCount_sumCongr, Perm.orbitCount_sumCongr,
      TauCeti.orbitCount_finRotate, TauCeti.orbitCount_finRotate, TauCeti.orbitCount_finRotate,
      ite_eq_right (fun h ↦ False.elim (hm1.ne' h)),
      ite_eq_right (fun h ↦ False.elim (hm2.ne' h)),
      ite_eq_right (fun h ↦ False.elim (hm3.ne' h))]
  let H := Subgroup.closure ({π.val, τ} : Set (Perm V))
  have hpiH : π.val ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hτH : τ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let q₁ : MulAction.orbitRel.Quotient H V := ⟦Sum.inl (Sum.inl ⟨0, hm1⟩)⟧
  let q₂ : MulAction.orbitRel.Quotient H V := ⟦Sum.inl (Sum.inr ⟨0, hm2⟩)⟧
  let q₃ : MulAction.orbitRel.Quotient H V := ⟦Sum.inr ⟨0, hm3⟩⟧
  have hq₁ : ∀ i : Fin m₁, (⟦Sum.inl (Sum.inl i)⟧ : MulAction.orbitRel.Quotient H V) = q₁ :=
    quotient_mk_eq_of_finRotate_zpow H τ hτH (fun i ↦ Sum.inl (Sum.inl i)) hm1 fun r i ↦ by
      dsimp [τ, tripartiteCycle]
      rw [bipartiteCycle_def, Perm.sumCongr_zpow, Perm.sumCongr_zpow]; rfl
  have hq₂ : ∀ j : Fin m₂, (⟦Sum.inl (Sum.inr j)⟧ : MulAction.orbitRel.Quotient H V) = q₂ :=
    quotient_mk_eq_of_finRotate_zpow H τ hτH (fun j ↦ Sum.inl (Sum.inr j)) hm2 fun r j ↦ by
      dsimp [τ, tripartiteCycle]
      rw [bipartiteCycle_def, Perm.sumCongr_zpow, Perm.sumCongr_zpow]; rfl
  have hq₃ : ∀ k : Fin m₃, (⟦Sum.inr k⟧ : MulAction.orbitRel.Quotient H V) = q₃ :=
    quotient_mk_eq_of_finRotate_zpow H τ hτH Sum.inr hm3 fun r k ↦ by
      dsimp [τ, tripartiteCycle]; rw [Perm.sumCongr_zpow]; rfl
  have hq_pi : ∀ z : V, (⟦π.val z⟧ : MulAction.orbitRel.Quotient H V) = ⟦z⟧ := fun z ↦
    Quotient.sound (s := MulAction.orbitRel H V) ⟨⟨π.val, hpiH⟩, rfl⟩
  have hrel3 : q₃ = q₁ ∨ q₃ = q₂ := by
    have h := hq_pi (Sum.inl x₃); rw [hk₃, hq₃ k₃] at h
    rcases x₃ with i | j; · exact Or.inl (h.trans (hq₁ i))
    · exact Or.inr (h.trans (hq₂ j))
  have hrel1 : q₁ = q₂ ∨ q₁ = q₃ := by
    have hb₁' : triEquiv1 m₁ m₂ m₃ (π.val (Sum.inl (Sum.inl i₁))) = Sum.inr b₁ := by
      simpa [PerfectMatching.congr_val_apply, triEquiv1] using hb₁
    have h := (hq_pi (Sum.inl (Sum.inl i₁))).trans (hq₁ i₁)
    rcases b₁ with j | k
    · have hv : π.val (Sum.inl (Sum.inl i₁)) = Sum.inl (Sum.inr j) :=
        (triEquiv1 m₁ m₂ m₃).injective (hb₁'.trans (by simp [triEquiv1]))
      exact Or.inl (h.symm.trans ((congrArg Quotient.mk'' hv).trans (hq₂ j)))
    · have hv : π.val (Sum.inl (Sum.inl i₁)) = Sum.inr k :=
        (triEquiv1 m₁ m₂ m₃).injective (hb₁'.trans (by simp [triEquiv1]))
      exact Or.inr (h.symm.trans ((congrArg Quotient.mk'' hv).trans (hq₃ k)))
  have hrel2 : q₂ = q₁ ∨ q₂ = q₃ := by
    have hb₂' : triEquiv2 m₁ m₂ m₃ (π.val (Sum.inl (Sum.inr j₂))) = Sum.inr b₂ := by
      simpa [PerfectMatching.congr_val_apply, triEquiv2] using hb₂
    have h := (hq_pi (Sum.inl (Sum.inr j₂))).trans (hq₂ j₂)
    rcases b₂ with i | k
    · have hv : π.val (Sum.inl (Sum.inr j₂)) = Sum.inl (Sum.inl i) :=
        (triEquiv2 m₁ m₂ m₃).injective (hb₂'.trans (by simp [triEquiv2]))
      exact Or.inl (h.symm.trans ((congrArg Quotient.mk'' hv).trans (hq₁ i)))
    · have hv : π.val (Sum.inl (Sum.inr j₂)) = Sum.inr k :=
        (triEquiv2 m₁ m₂ m₃).injective (hb₂'.trans (by simp [triEquiv2]))
      exact Or.inr (h.symm.trans ((congrArg Quotient.mk'' hv).trans (hq₃ k)))
  have hq21 : q₂ = q₁ := by
    rcases hrel3 with h3 | h3 <;> rcases hrel2 with h2 | h2
    · exact h2
    · exact h2.trans h3
    · exact h2
    · rcases hrel1 with h1 | h1
      · exact h1.symm
      · exact (h1.trans h3).symm
  have hq31 : q₃ = q₁ := by
    rcases hrel3 with h3 | h3
    · exact h3
    · exact h3.trans hq21
  have hall : ∀ z : V, (⟦z⟧ : MulAction.orbitRel.Quotient H V) = q₁ := by
    rintro ((i | j) | k)
    · exact hq₁ i
    · exact (hq₂ j).trans hq21
    · exact (hq₃ k).trans hq31
  have hcard_q : Nat.card (MulAction.orbitRel.Quotient H V) = 1 :=
    @Nat.card_unique _ ⟨q₁⟩
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ (hall x).trans (hall y).symm⟩
  have hineq := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le π.val τ
  simp only [Nat.card_sum, Nat.card_fin] at hineq
  have hcomm : orbitCount (τ * π.val) = orbitCount (tripartiteCycle m₁ m₂ m₃ * π.val) := rfl
  rw [hcard_q, horb_τ] at hineq; obtain ⟨m, hm⟩ := heven
  have horb_le : orbitCount (τ * π.val) + 1 ≤ m := by omega
  rw [show (m₁ + m₂ + m₃) / 2 = m by omega, ← hcomm]; exact horb_le

private lemma gueTwoTraceExp_eq_sum_wickTerm {d N : ℕ} [NeZero N] {A B : List (Fin d)}
    (hA : 0 < A.length) (hB : 0 < B.length) :
    gueTwoTraceExp d N A B =
      ∑ π : PerfectMatching (Fin A.length ⊕ Fin B.length),
        wickTerm N (bipartiteCycle A.length B.length) (Sum.elim A.get B.get) π := by
  rw [gueTwoTraceExp_def]
  have hae : ∀ ω, (matWord (gueTuple d N ω) A).trace * (matWord (gueTuple d N ω) B).trace =
      ∑ α : Fin A.length ⊕ Fin B.length → Fin N, ∏ v : Fin A.length ⊕ Fin B.length,
        gueTuple d N ω (Sum.elim A.get B.get v) (α v)
          (α (bipartiteCycle A.length B.length v)) := fun ω ↦ by
    rw [trace_matWord_eq_sum_finRotate (gueTuple d N ω) hA,
      trace_matWord_eq_sum_finRotate (gueTuple d N ω) hB, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type (f := fun p : (Fin A.length → Fin N) × (Fin B.length → Fin N) ↦
        (∏ k, gueTuple d N ω (A.get k) (p.1 k) (p.1 (finRotate A.length k))) *
          ∏ k, gueTuple d N ω (B.get k) (p.2 k) (p.2 (finRotate B.length k))),
      ← (Equiv.sumArrowEquivProdArrow (Fin A.length) (Fin B.length) (Fin N)).sum_comp]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [Fintype.prod_sum_type]; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hae), gue_ribbon_wick]; rfl

private lemma gueThreeTraceExp_eq_sum_wickTerm {d N : ℕ} [NeZero N] {K L J : List (Fin d)}
    (hK : 0 < K.length) (hL : 0 < L.length) (hJ : 0 < J.length) :
    gueThreeTraceExp d N K L J =
      ∑ π : PerfectMatching ((Fin K.length ⊕ Fin L.length) ⊕ Fin J.length),
        wickTerm N (tripartiteCycle K.length L.length J.length)
          (Sum.elim (Sum.elim K.get L.get) J.get) π := by
  rw [gueThreeTraceExp_def]
  let V₁₂ := Fin K.length ⊕ Fin L.length; let V := V₁₂ ⊕ Fin J.length
  have hae : ∀ ω,
      (matWord (gueTuple d N ω) K).trace * (matWord (gueTuple d N ω) L).trace *
          (matWord (gueTuple d N ω) J).trace =
        ∑ α : V → Fin N, ∏ v : V, gueTuple d N ω (Sum.elim (Sum.elim K.get L.get) J.get v) (α v)
          (α (tripartiteCycle K.length L.length J.length v)) := fun ω ↦ by
    have h12 : (matWord (gueTuple d N ω) K).trace * (matWord (gueTuple d N ω) L).trace =
        ∑ β : V₁₂ → Fin N, ∏ u : V₁₂, gueTuple d N ω (Sum.elim K.get L.get u) (β u)
          (β (bipartiteCycle K.length L.length u)) := by
      rw [trace_matWord_eq_sum_finRotate (gueTuple d N ω) hK,
        trace_matWord_eq_sum_finRotate (gueTuple d N ω) hL, Finset.sum_mul_sum,
        ← Fintype.sum_prod_type (f := fun p : (Fin K.length → Fin N) × (Fin L.length → Fin N) ↦
          (∏ k, gueTuple d N ω (K.get k) (p.1 k) (p.1 (finRotate K.length k))) *
            ∏ k, gueTuple d N ω (L.get k) (p.2 k) (p.2 (finRotate L.length k))),
        ← (Equiv.sumArrowEquivProdArrow (Fin K.length) (Fin L.length) (Fin N)).sum_comp]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [Fintype.prod_sum_type]; rfl
    rw [h12, trace_matWord_eq_sum_finRotate (gueTuple d N ω) hJ, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type (f := fun p : (V₁₂ → Fin N) × (Fin J.length → Fin N) ↦
        (∏ u, gueTuple d N ω (Sum.elim K.get L.get u) (p.1 u)
            (p.1 (bipartiteCycle K.length L.length u))) *
          ∏ k, gueTuple d N ω (J.get k) (p.2 k) (p.2 (finRotate J.length k))),
      ← (Equiv.sumArrowEquivProdArrow V₁₂ (Fin J.length) (Fin N)).sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.prod_sum_type (f := fun u : V ↦
      gueTuple d N ω (Sum.elim (Sum.elim K.get L.get) J.get u) (α u)
        (α (tripartiteCycle K.length L.length J.length u)))]; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hae), gue_ribbon_wick]; rfl

private lemma gueTraceExp_eq_sum_wickTerm {d N : ℕ} [NeZero N] {A : List (Fin d)}
    (hA : 0 < A.length) :
    gueTraceExp d N A =
      ∑ π : PerfectMatching (Fin A.length), wickTerm N (finRotate A.length) A.get π := by
  rw [gueTraceExp_def, integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    trace_matWord_eq_sum_finRotate (gueTuple d N ω) hA), gue_ribbon_wick]; rfl

private lemma gueTwoTraceSplitConnExp_sub_eq_zero_of_nil {d N : ℕ} (K L J : List (Fin d))
    (h : K = [] ∨ L = [] ∨ J = []) :
    gueTwoTraceSplitConnExp d N K L J -
      gueTraceExp d N K * gueTwoTraceConnExp d N L J -
      gueTwoTraceConnExp d N K J * gueTraceExp d N L = 0 := by
  rw [gueTwoTraceSplitConnExp_def, gueTwoTraceConnExp_def, gueTwoTraceConnExp_def]
  have h2L : ∀ B : List (Fin d), gueTwoTraceExp d N [] B = (N : ℂ) * gueTraceExp d N B := fun B ↦
    by rw [gueTwoTraceExp_def, gueTraceExp_def, ← integral_const_mul]
       exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
  have h2R : ∀ A : List (Fin d), gueTwoTraceExp d N A [] = gueTraceExp d N A * (N : ℂ) := fun A ↦
    by rw [gueTwoTraceExp_def, gueTraceExp_def, ← integral_mul_const]
       exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
  rcases h with rfl | rfl | rfl
  · have h3 : gueThreeTraceExp d N [] L J = (N : ℂ) * gueTwoTraceExp d N L J := by
      rw [gueThreeTraceExp_def, gueTwoTraceExp_def, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [mul_assoc])
    rw [h3, h2L, h2L, gueTraceExp_nil]; ring
  · have h3 : gueThreeTraceExp d N K [] J = gueTwoTraceExp d N K J * (N : ℂ) := by
      rw [gueThreeTraceExp_def, gueTwoTraceExp_def, ← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp; ring)
    rw [h3, h2R, h2L, gueTraceExp_nil]; ring
  · have h3 : gueThreeTraceExp d N K L [] = gueTwoTraceExp d N K L * (N : ℂ) := by
      rw [gueThreeTraceExp_def, gueTwoTraceExp_def, ← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
    rw [h3, h2R, h2R, gueTraceExp_nil]; ring

private lemma tripartite_inclusion_exclusion_pointwise {α : Type*}
    (c1 c2 c3 : Prop) [Decidable c1] [Decidable c2] [Decidable c3] (x : α)
    [AddCommGroup α] (h23 : ¬ c2 → ¬ c3 → ¬ c1) (h13 : ¬ c1 → ¬ c3 → ¬ c2)
    (h12 : ¬ c1 → ¬ c2 → ¬ c3) :
    x - (if ¬ c3 then x else 0) - (if ¬ c1 then x else 0) - (if ¬ c2 then x else 0) +
        (2 • (if ¬ c1 ∧ ¬ c3 then x else 0)) =
      if c1 ∧ c2 ∧ c3 then x else 0 := by
  by_cases hc1 : c1 <;> by_cases hc2 : c2 <;> by_cases hc3 : c3 <;>
    simp only [hc1, hc2, hc3, not_true_eq_false, not_false_eq_true, ↓reduceIte, and_self,
      and_false, false_and, smul_zero, sub_zero, add_zero, sub_self]
  · exact False.elim (h23 hc2 hc3 hc1)
  · exact False.elim (h13 hc1 hc3 hc2)
  · exact False.elim (h12 hc1 hc2 hc3)
  · abel

private lemma sum_wickTerm_tri_not_eq {d N : ℕ} [NeZero N] {K L J : List (Fin d)}
    (hA : 0 < K.length) (hB : 0 < L.length) (hC : 0 < J.length) :
    (gueTraceExp d N K * gueTwoTraceExp d N L J =
      ∑ π : PerfectMatching ((Fin K.length ⊕ Fin L.length) ⊕ Fin J.length),
        if ¬ HasSumChord (PerfectMatching.congr (triEquiv1 K.length L.length J.length) π) then
          wickTerm N (tripartiteCycle K.length L.length J.length)
            (Sum.elim (Sum.elim K.get L.get) J.get) π else 0) ∧
    (gueTraceExp d N L * gueTwoTraceExp d N K J =
      ∑ π : PerfectMatching ((Fin K.length ⊕ Fin L.length) ⊕ Fin J.length),
        if ¬ HasSumChord (PerfectMatching.congr (triEquiv2 K.length L.length J.length) π) then
          wickTerm N (tripartiteCycle K.length L.length J.length)
            (Sum.elim (Sum.elim K.get L.get) J.get) π else 0) := by
  let m₁ := K.length; let m₂ := L.length; let m₃ := J.length
  let τ := tripartiteCycle m₁ m₂ m₃
  let w : (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ → Fin d := Sum.elim (Sum.elim K.get L.get) J.get
  constructor
  · rw [gueTraceExp_eq_sum_wickTerm hA, gueTwoTraceExp_eq_sum_wickTerm hB hC, bipartiteCycle_def,
      ← sum_wickTerm_not_hasSumChord N (finRotate m₁) (Perm.sumCongr (finRotate m₂) (finRotate m₃))
        K.get (Sum.elim L.get J.get), ← (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃)).sum_comp]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hwk := wickTerm_congr_apply N (triEquiv1 m₁ m₂ m₃)
      (Perm.sumCongr (finRotate m₁) (Perm.sumCongr (finRotate m₂) (finRotate m₃)))
      (Sum.elim K.get (Sum.elim L.get J.get)) π
    rw [show (triEquiv1 m₁ m₂ m₃).symm.permCongr
        (Perm.sumCongr (finRotate m₁) (Perm.sumCongr (finRotate m₂) (finRotate m₃))) = τ by
        ext ((i | j) | k) <;> simp [triEquiv1, τ, tripartiteCycle, permCongr_apply],
      show Sum.elim K.get (Sum.elim L.get J.get) ∘ triEquiv1 m₁ m₂ m₃ = w by
        ext ((i | j) | k) <;> rfl] at hwk
    rw [← hwk]
  · rw [gueTraceExp_eq_sum_wickTerm hB, gueTwoTraceExp_eq_sum_wickTerm hA hC, bipartiteCycle_def,
      ← sum_wickTerm_not_hasSumChord N (finRotate m₂) (Perm.sumCongr (finRotate m₁) (finRotate m₃))
        L.get (Sum.elim K.get J.get), ← (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃)).sum_comp]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hwk := wickTerm_congr_apply N (triEquiv2 m₁ m₂ m₃)
      (Perm.sumCongr (finRotate m₂) (Perm.sumCongr (finRotate m₁) (finRotate m₃)))
      (Sum.elim L.get (Sum.elim K.get J.get)) π
    rw [show (triEquiv2 m₁ m₂ m₃).symm.permCongr
        (Perm.sumCongr (finRotate m₂) (Perm.sumCongr (finRotate m₁) (finRotate m₃))) = τ by
        ext ((i | j) | k) <;> simp [triEquiv2, τ, tripartiteCycle, permCongr_apply],
      show Sum.elim L.get (Sum.elim K.get J.get) ∘ triEquiv2 m₁ m₂ m₃ = w by
        ext ((i | j) | k) <;> rfl] at hwk
    rw [← hwk]

private lemma sum_wickTerm_tri_tot_eq {d N : ℕ} [NeZero N] {K L J : List (Fin d)}
    (hK : 0 < K.length) (hL : 0 < L.length) (hJ : 0 < J.length) :
    gueTraceExp d N K * gueTraceExp d N L * gueTraceExp d N J =
      ∑ π : PerfectMatching ((Fin K.length ⊕ Fin L.length) ⊕ Fin J.length),
        if ¬ HasSumChord (PerfectMatching.congr (triEquiv1 K.length L.length J.length) π) ∧
            ¬ HasSumChord π then
          wickTerm N (tripartiteCycle K.length L.length J.length)
            (Sum.elim (Sum.elim K.get L.get) J.get) π else 0 := by
  let m₁ := K.length; let m₂ := L.length; let m₃ := J.length
  let V := (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃
  let τ := tripartiteCycle m₁ m₂ m₃
  let w : V → Fin d := Sum.elim (Sum.elim K.get L.get) J.get
  have hKL_prod : gueTraceExp d N K * gueTraceExp d N L =
      ∑ π₁₂ : PerfectMatching (Fin m₁ ⊕ Fin m₂),
        if ¬ HasSumChord π₁₂ then
          wickTerm N (bipartiteCycle m₁ m₂) (Sum.elim K.get L.get) π₁₂ else 0 := by
    rw [gueTraceExp_eq_sum_wickTerm hK, gueTraceExp_eq_sum_wickTerm hL, bipartiteCycle_def,
      ← sum_wickTerm_not_hasSumChord N (finRotate m₁) (finRotate m₂) K.get L.get]
  symm
  rw [← Finset.sum_filter,
    show Finset.univ.filter (fun π : PerfectMatching V ↦
        ¬ HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧ ¬ HasSumChord π) =
      (Finset.univ.filter fun π : PerfectMatching V ↦ ¬ HasSumChord π).filter
        (fun π ↦ ¬ HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π)) by
      ext π; simp [and_comm],
    Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun π : PerfectMatching V ↦ ¬ HasSumChord π)
      (p := fun π ↦ ¬ HasSumChord π) (fun _ ↦ by simp)
      (fun π ↦ if ¬ HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) then
        wickTerm N τ w π else 0),
    ← (disconnectedSumEquiv (Fin m₁ ⊕ Fin m₂) (Fin m₃)).sum_comp,
    hKL_prod, gueTraceExp_eq_sum_wickTerm hJ, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type (f := fun p : PerfectMatching (Fin m₁ ⊕ Fin m₂) ×
        PerfectMatching (Fin m₃) ↦
      (if ¬ HasSumChord p.1 then
        wickTerm N (bipartiteCycle m₁ m₂) (Sum.elim K.get L.get) p.1 else 0) *
        wickTerm N (finRotate m₃) J.get p.2)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hval : ((disconnectedSumEquiv (Fin m₁ ⊕ Fin m₂) (Fin m₃) p).1).val =
      Perm.sumCongr p.1.val p.2.val := sumCongrPMGen_val p
  have hiff1 : HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃)
        (disconnectedSumEquiv (Fin m₁ ⊕ Fin m₂) (Fin m₃) p).1) ↔ HasSumChord p.1 := by
    constructor
    · rintro ⟨i, (j | k), h⟩
      · refine ⟨i, j, ?_⟩
        have h' : triEquiv1 m₁ m₂ m₃ (Perm.sumCongr p.1.val p.2.val
            (Sum.inl (Sum.inl i))) = Sum.inr (Sum.inl j) := by
          simpa [PerfectMatching.congr_val_apply, triEquiv1, hval] using h
        rcases hp1 : p.1.val (Sum.inl i) with i' | j'
        · simp [triEquiv1, hp1] at h'
        · simp only [Perm.sumCongr_apply, Sum.map_inl, hp1, triEquiv1,
            Equiv.sumAssoc_apply_inl_inr, Sum.inr.injEq, Sum.inl.injEq] at h'; rw [h']
      · have h' : triEquiv1 m₁ m₂ m₃ (Perm.sumCongr p.1.val p.2.val
            (Sum.inl (Sum.inl i))) = Sum.inr (Sum.inr k) := by
          simpa [PerfectMatching.congr_val_apply, triEquiv1, hval] using h
        rcases hp1 : p.1.val (Sum.inl i) with i' | j' <;> simp [triEquiv1, hp1] at h'
    · rintro ⟨i, j, hij⟩; exact ⟨i, Sum.inl j, by simp [triEquiv1, hval, hij]⟩
  by_cases hc1 : HasSumChord p.1
  · simp [hc1, hiff1.mpr hc1]
  · simp only [hc1, hiff1.not.mpr hc1, not_false_eq_true, ↓reduceIte]
    simpa [τ, tripartiteCycle, bipartiteCycle_def, w] using
      wickTerm_sumCongr N (bipartiteCycle m₁ m₂) (finRotate m₃) (Sum.elim K.get L.get) J.get p

/-- Exact $O(N^{-1})$ remainder bound for connected three-trace factorization:
$\bigl|\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L ; \mathrm{tr}\, A_J \rangle_{\mathrm{c}} -
\langle \mathrm{tr}\, A_K \rangle \langle \mathrm{tr}\, A_L ; \mathrm{tr}\, A_J \rangle_{\mathrm{c}}
- \langle \mathrm{tr}\, A_K ; \mathrm{tr}\, A_J \rangle_{\mathrm{c}}
\langle \mathrm{tr}\, A_L \rangle\bigr| \le C / N$ for all $N \ge 1$. -/
theorem exists_norm_gueTwoTraceSplitConnExp_sub_le (d : ℕ) (K L J : List (Fin d)) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖gueTwoTraceSplitConnExp d N K L J -
          gueTraceExp d N K * gueTwoTraceConnExp d N L J -
          gueTwoTraceConnExp d N K J * gueTraceExp d N L‖ ≤ C / N := by
  by_cases hnil : K = [] ∨ L = [] ∨ J = []
  · exact ⟨0, fun N _ ↦ by
      rw [gueTwoTraceSplitConnExp_sub_eq_zero_of_nil K L J hnil, norm_zero, zero_div]⟩
  · push Not at hnil
    have hKp := List.length_pos_of_ne_nil hnil.1
    have hLp := List.length_pos_of_ne_nil hnil.2.1
    have hJp := List.length_pos_of_ne_nil hnil.2.2
    let m₁ := K.length; let m₂ := L.length; let m₃ := J.length
    let V := (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃
    refine ⟨(Fintype.card (PerfectMatching V) : ℝ), fun N hN ↦ ?_⟩
    have : NeZero N := ⟨by omega⟩
    let τ := tripartiteCycle m₁ m₂ m₃
    let w : V → Fin d := Sum.elim (Sum.elim K.get L.get) J.get
    have hsum_all := gueThreeTraceExp_eq_sum_wickTerm (N := N) hKp hLp hJp
    have hsum_not3 : gueTwoTraceExp d N K L * gueTraceExp d N J =
        ∑ π : PerfectMatching V, if ¬ HasSumChord π then wickTerm N τ w π else 0 := by
      rw [gueTwoTraceExp_eq_sum_wickTerm hKp hLp, gueTraceExp_eq_sum_wickTerm hJp,
        ← sum_wickTerm_not_hasSumChord N (bipartiteCycle m₁ m₂) (finRotate m₃)
          (Sum.elim K.get L.get) J.get]; rfl
    obtain ⟨hsum_not1, hsum_not2⟩ := sum_wickTerm_tri_not_eq (N := N) hKp hLp hJp
    have hsum_tot := sum_wickTerm_tri_tot_eq (N := N) hKp hLp hJp
    have hrem_eq : gueTwoTraceSplitConnExp d N K L J -
        gueTraceExp d N K * gueTwoTraceConnExp d N L J -
        gueTwoTraceConnExp d N K J * gueTraceExp d N L =
        ∑ π : PerfectMatching V,
          if HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧
              HasSumChord (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃) π) ∧
              HasSumChord π then wickTerm N τ w π else 0 := by
      have halg : gueTwoTraceSplitConnExp d N K L J -
          gueTraceExp d N K * gueTwoTraceConnExp d N L J -
          gueTwoTraceConnExp d N K J * gueTraceExp d N L =
          gueThreeTraceExp d N K L J - gueTwoTraceExp d N K L * gueTraceExp d N J -
            gueTraceExp d N K * gueTwoTraceExp d N L J -
            gueTraceExp d N L * gueTwoTraceExp d N K J +
            2 * (gueTraceExp d N K * gueTraceExp d N L * gueTraceExp d N J) := by
        rw [gueTwoTraceSplitConnExp_def, gueTwoTraceConnExp_def, gueTwoTraceConnExp_def]; ring
      have htwo : (2 : ℂ) * ∑ π : PerfectMatching V,
          (if ¬ HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧
              ¬ HasSumChord π then wickTerm N τ w π else 0) =
          ∑ π : PerfectMatching V, 2 •
            (if ¬ HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧
                ¬ HasSumChord π then wickTerm N τ w π else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ ↦ by rw [nsmul_eq_mul, Nat.cast_ofNat]
      rw [halg, hsum_all, hsum_not3, hsum_not1, hsum_not2, hsum_tot, htwo,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ ↦
        tripartite_inclusion_exclusion_pointwise
          (HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π))
          (HasSumChord (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃) π))
          (HasSumChord π) (wickTerm N τ w π)
          (by rintro h2 h3 ⟨i, (j | k), h⟩
              · have hv : π.val (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inr j) :=
                  (triEquiv1 m₁ m₂ m₃).injective
                    (by simpa [PerfectMatching.congr_val_apply, triEquiv1] using h)
                exact h2 ⟨j, Sum.inl i, by simp [triEquiv2, π.apply_eq_of_apply_eq hv]⟩
              · have hv : π.val (Sum.inl (Sum.inl i)) = Sum.inr k :=
                  (triEquiv1 m₁ m₂ m₃).injective
                    (by simpa [PerfectMatching.congr_val_apply, triEquiv1] using h)
                exact h3 ⟨Sum.inl i, k, hv⟩)
          (by rintro h1 h3 ⟨j, (i | k), h⟩
              · have hv : π.val (Sum.inl (Sum.inr j)) = Sum.inl (Sum.inl i) :=
                  (triEquiv2 m₁ m₂ m₃).injective
                    (by simpa [PerfectMatching.congr_val_apply, triEquiv2] using h)
                exact h1 ⟨i, Sum.inl j, by simp [triEquiv1, π.apply_eq_of_apply_eq hv]⟩
              · have hv : π.val (Sum.inl (Sum.inr j)) = Sum.inr k :=
                  (triEquiv2 m₁ m₂ m₃).injective
                    (by simpa [PerfectMatching.congr_val_apply, triEquiv2] using h)
                exact h3 ⟨Sum.inr j, k, hv⟩)
          (by rintro h1 h2 ⟨(i | j), k, hx⟩
              · exact h1 ⟨i, Sum.inr k, by simp [triEquiv1, hx]⟩
              · exact h2 ⟨j, Sum.inr k, by simp [triEquiv2, hx]⟩)
    rw [hrem_eq]
    have hterm_norm : ∀ π ∈ (Finset.univ : Finset (PerfectMatching V)),
        ‖if HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧
            HasSumChord (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃) π) ∧
            HasSumChord π then wickTerm N τ w π else 0‖ ≤ 1 / (N : ℝ) := by
      intro π _
      by_cases hc : HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧
          HasSumChord (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃) π) ∧ HasSumChord π
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc))]
        dsimp only [wickTerm]
        by_cases hcm : IsColorMatched w π
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcm))]
          have horb_le : orbitCount (τ * π.val) + 1 ≤ (m₁ + m₂ + m₃) / 2 :=
            orbitCount_tripartite_connected_le π hc.1 hc.2.1 hc.2.2
          have hcardV : Fintype.card V / 2 = (m₁ + m₂ + m₃) / 2 := by
            simp [V, Fintype.card_sum]
          let m := (m₁ + m₂ + m₃) / 2; let c := orbitCount (τ * π.val)
          have h1le : 1 ≤ m - c := Nat.le_sub_of_add_le' horb_le
          have hmc : m = (m - c) + c := (Nat.sub_add_cancel (by omega : c ≤ m)).symm
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpow_eq : (1 / (N : ℂ)) ^ (Fintype.card V / 2) * (N : ℂ) ^ c =
              (1 / (N : ℂ)) ^ (m - c) := by
            rw [hcardV]; change (1 / (N : ℂ)) ^ m * (N : ℂ) ^ c = (1 / (N : ℂ)) ^ (m - c)
            conv_lhs => rw [hmc, pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel hN0,
              one_pow, mul_one]
          rw [hpow_eq, norm_pow, norm_div, norm_one, Complex.norm_natCast]
          have hinv_le1 : 1 / (N : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
          simpa only [pow_one] using
            pow_le_pow_of_le_one (by positivity : 0 ≤ 1 / (N : ℝ)) hinv_le1 h1le
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcm h)), norm_zero]; positivity
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc h)), norm_zero]; positivity
    calc ‖∑ π : PerfectMatching V,
            if HasSumChord (PerfectMatching.congr (triEquiv1 m₁ m₂ m₃) π) ∧
                HasSumChord (PerfectMatching.congr (triEquiv2 m₁ m₂ m₃) π) ∧
                HasSumChord π then wickTerm N τ w π else 0‖
        ≤ ∑ _π ∈ (Finset.univ : Finset (PerfectMatching V)), (1 / (N : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_norm)
      _ = (Fintype.card (PerfectMatching V) : ℝ) / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Large-$N$ vanishing of $N^{-1}$ times the connected three-trace factorization remainder. -/
theorem tendsto_one_div_mul_gueTwoTraceSplitConnExp_sub (d : ℕ) (K L J : List (Fin d)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) *
      (gueTwoTraceSplitConnExp d N K L J -
        gueTraceExp d N K * gueTwoTraceConnExp d N L J -
        gueTwoTraceConnExp d N K J * gueTraceExp d N L))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_gueTwoTraceSplitConnExp_sub_le d K L J
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ))) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hsq : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * (C / (N : ℝ))) atTop (𝓝 0) := by
    simpa using h1.mul (by simpa [div_eq_mul_inv] using h1.const_mul C)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsq
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hC N hN) (by positivity)

/-- Planar (genus-$0$) connected two-trace moment
$M^{(0), \mathrm{c}}_{I; J} = M^{\mathrm{conn}}_{I; J; 0}$. -/
def planarConnMoment (d : ℕ) (I J : List (Fin d)) : ℂ :=
  connGenusMoment d 0 I J

theorem planarConnMoment_def (d : ℕ) (I J : List (Fin d)) :
    planarConnMoment d I J = connGenusMoment d 0 I J := by
  unfold planarConnMoment; rfl

@[simp]
theorem planarConnMoment_nil_left (d : ℕ) (J : List (Fin d)) : planarConnMoment d [] J = 0 := by
  rw [planarConnMoment_def, connGenusMoment_def]
  have hemp : (Finset.univ : Finset (PerfectMatching (Fin ([] : List (Fin d)).length ⊕
      Fin J.length))).filter (fun π ↦ IsConnectedBipartite π ∧ bipartiteGenus π = 0 ∧
        IsColorMatched (Sum.elim ([] : List (Fin d)).get J.get) π) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun π _ ⟨hc, _⟩ ↦ by
      obtain ⟨i, _⟩ := (isConnectedBipartite_iff π).mp hc
      exact Fin.elim0 i
  simp [hemp]

@[simp]
theorem planarConnMoment_nil_right (d : ℕ) (I : List (Fin d)) : planarConnMoment d I [] = 0 := by
  rw [planarConnMoment_def, connGenusMoment_def]
  have hemp : (Finset.univ : Finset (PerfectMatching (Fin I.length ⊕
      Fin ([] : List (Fin d)).length))).filter (fun π ↦ IsConnectedBipartite π ∧
        bipartiteGenus π = 0 ∧ IsColorMatched (Sum.elim I.get ([] : List (Fin d)).get) π) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun π _ ⟨hc, _⟩ ↦ by
      obtain ⟨_, j, _⟩ := (isConnectedBipartite_iff π).mp hc
      exact Fin.elim0 j
  simp [hemp]

/-- Planar connected two-trace Schwinger--Dyson recursion:
$M^{(0), \mathrm{c}}_{I\mu; J} = -\sum_{I = K \mu L} \bigl(M_K M^{(0), \mathrm{c}}_{L; J} +
M^{(0), \mathrm{c}}_{K; J} M_L\bigr) - \sum_{J = P \mu Q} M_{I Q P}$. -/
theorem planarConnMoment_sd (d : ℕ) (I J : List (Fin d)) (μ : Fin d) :
    planarConnMoment d (I ++ [μ]) J =
      -(∑ k : Fin I.length,
          if I.get k = μ then
            planarMoment d (I.take k.1) * planarConnMoment d (I.drop (k.1 + 1)) J +
              planarConnMoment d (I.take k.1) J * planarMoment d (I.drop (k.1 + 1))
          else 0) -
        ∑ m : Fin J.length,
          if J.get m = μ then
            planarMoment d (I ++ J.drop (m.1 + 1) ++ J.take m.1)
          else 0 := by
  have hlhs : Tendsto (fun N : ℕ ↦ gueConnMomentFinN d N (I ++ [μ]) J)
      atTop (𝓝 (planarConnMoment d (I ++ [μ]) J)) := by
    rw [planarConnMoment_def]; exact tendsto_gueConnMomentFinN d (I ++ [μ]) J
  let term1 : Fin I.length → ℕ → ℂ := fun k N ↦
    if I.get k = μ then
      -(gueMomentFinN d N (I.take k.1) * gueConnMomentFinN d N (I.drop (k.1 + 1)) J +
          gueConnMomentFinN d N (I.take k.1) J * gueMomentFinN d N (I.drop (k.1 + 1))) +
        Complex.I ^ ((I ++ [μ]).length + J.length) * ((1 / (N : ℂ)) *
          (gueTwoTraceSplitConnExp d N (I.take k.1) (I.drop (k.1 + 1)) J -
            gueTraceExp d N (I.take k.1) * gueTwoTraceConnExp d N (I.drop (k.1 + 1)) J -
            gueTwoTraceConnExp d N (I.take k.1) J * gueTraceExp d N (I.drop (k.1 + 1))))
    else 0
  let term2 : Fin J.length → ℕ → ℂ := fun m N ↦
    if J.get m = μ then gueMomentFinN d N (I ++ J.drop (m.1 + 1) ++ J.take m.1) else 0
  have hev : (fun N : ℕ ↦ gueConnMomentFinN d N (I ++ [μ]) J) =ᶠ[atTop]
      fun N : ℕ ↦ (∑ k : Fin I.length, term1 k N) - ∑ m : Fin J.length, term2 m N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    rw [gueConnMomentFinN_def, gueTwoTraceConnExp_sd, mul_add]
    have hp1 : Complex.I ^ ((I ++ [μ]).length + J.length) *
          ((1 / (N : ℂ)) * ∑ k : Fin I.length,
            if I.get k = μ then
              gueThreeTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) J -
                gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) * gueTraceExp d N J
            else 0) =
        ∑ k : Fin I.length, term1 k N := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term1]
      by_cases hk : I.get k = μ
      · simp only [hk, ↓reduceIte, ← gueTwoTraceSplitConnExp_def]
        let K := I.take k.1; let L := I.drop (k.1 + 1)
        have hklt : k.1 < I.length := k.2
        have hlen : (I ++ [μ]).length + J.length = K.length + L.length + J.length + 2 := by
          simp [K, L, List.length_take, List.length_drop]; omega
        have hpow1 : Complex.I ^ ((I ++ [μ]).length + J.length) =
            -(Complex.I ^ K.length * Complex.I ^ (L.length + J.length)) := by
          rw [hlen, show K.length + L.length + J.length + 2 =
            K.length + (L.length + J.length) + 2 by omega, pow_add, pow_add, Complex.I_sq]; ring
        have hpow2 : Complex.I ^ ((I ++ [μ]).length + J.length) =
            -(Complex.I ^ (K.length + J.length) * Complex.I ^ L.length) := by
          rw [hlen, show K.length + L.length + J.length + 2 =
            (K.length + J.length) + L.length + 2 by omega, pow_add, pow_add, Complex.I_sq]; ring
        rw [show gueTwoTraceSplitConnExp d N K L J =
            gueTraceExp d N K * gueTwoTraceConnExp d N L J +
              gueTwoTraceConnExp d N K J * gueTraceExp d N L +
              (gueTwoTraceSplitConnExp d N K L J -
                gueTraceExp d N K * gueTwoTraceConnExp d N L J -
                gueTwoTraceConnExp d N K J * gueTraceExp d N L) by ring,
          mul_add, mul_add,
          show Complex.I ^ ((I ++ [μ]).length + J.length) * (1 / (N : ℂ)) *
              (gueTraceExp d N K * gueTwoTraceConnExp d N L J) =
              -(gueMomentFinN d N K * gueConnMomentFinN d N L J) by
            rw [hpow1, gueMomentFinN_eq, gueConnMomentFinN_def]; ring,
          show Complex.I ^ ((I ++ [μ]).length + J.length) * (1 / (N : ℂ)) *
              (gueTwoTraceConnExp d N K J * gueTraceExp d N L) =
              -(gueConnMomentFinN d N K J * gueMomentFinN d N L) by
            rw [hpow2, gueMomentFinN_eq, gueConnMomentFinN_def]; ring]; ring
      · simp only [hk, ↓reduceIte, mul_zero]
    have hp2 : Complex.I ^ ((I ++ [μ]).length + J.length) *
          ((1 / (N : ℂ)) * ∑ m : Fin J.length,
            if J.get m = μ then gueTraceExp d N (I ++ J.drop (m.1 + 1) ++ J.take m.1) else 0) =
        -∑ m : Fin J.length, term2 m N := by
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [term2]
      by_cases hm : J.get m = μ
      · simp only [hm, ↓reduceIte]
        have hWlen : (I ++ [μ]).length + J.length =
            (I ++ J.drop (m.1 + 1) ++ J.take m.1).length + 2 := by
          have hmlt : m.1 < J.length := m.2
          simp [List.length_append, List.length_drop, List.length_take]; omega
        rw [hWlen, pow_add, Complex.I_sq, gueMomentFinN_eq]; ring
      · simp only [hm, ↓reduceIte, mul_zero, neg_zero]
    rw [hp1, hp2, sub_eq_add_neg]
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k : Fin I.length, term1 k N) atTop
      (𝓝 (-∑ k : Fin I.length,
        if I.get k = μ then
          planarMoment d (I.take k.1) * planarConnMoment d (I.drop (k.1 + 1)) J +
            planarConnMoment d (I.take k.1) J * planarMoment d (I.drop (k.1 + 1))
        else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine tendsto_sum_finset' Finset.univ fun k _ ↦ ?_; dsimp only [term1]
    by_cases hk : I.get k = μ
    · simp only [hk, ↓reduceIte]
      let K := I.take k.1; let L := I.drop (k.1 + 1)
      have hterm := ((tendsto_gueMomentFinN d K).mul (tendsto_gueConnMomentFinN d L J)).add
        ((tendsto_gueConnMomentFinN d K J).mul (tendsto_gueMomentFinN d L))
      have hrem : Tendsto (fun N : ℕ ↦ Complex.I ^ ((I ++ [μ]).length + J.length) *
          ((1 / (N : ℂ)) *
            (gueTwoTraceSplitConnExp d N K L J -
              gueTraceExp d N K * gueTwoTraceConnExp d N L J -
              gueTwoTraceConnExp d N K J * gueTraceExp d N L))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_mul_gueTwoTraceSplitConnExp_sub d K L J).const_mul
          (Complex.I ^ ((I ++ [μ]).length + J.length))
      rw [planarConnMoment_def d L J, planarConnMoment_def d K J]
      simpa only [add_zero] using hterm.neg.add hrem
    · simp only [hk, ↓reduceIte, neg_zero]; exact tendsto_const_nhds
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m : Fin J.length, term2 m N) atTop
      (𝓝 (∑ m : Fin J.length,
        if J.get m = μ then planarMoment d (I ++ J.drop (m.1 + 1) ++ J.take m.1) else 0)) := by
    refine tendsto_sum_finset' Finset.univ fun m _ ↦ ?_; dsimp only [term2]
    by_cases hm : J.get m = μ
    · simp only [hm, ↓reduceIte]; exact tendsto_gueMomentFinN d _
    · simp only [hm, ↓reduceIte]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlhs ((hlim1.sub hlim2).congr' hev.symm)

end

end Papers.arxiv_2608_02861
