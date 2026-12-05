module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "Sparse $k$-AP
   Covering Sets and the Arithmetic Kakeya Conjecture", arXiv:2609.02041,
   https://arxiv.org/abs/2609.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_02041.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Chebyshev

/-!
# Arithmetic Construction of Sparse $k$-AP Covering Sets

This module formalizes the arithmetic construction for sparse $k$-AP covering sets from
Saengrungkongka, "Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture"
(`arXiv:2609.02041`).

## Main declarations

- `Papers.arxiv_2609_02041.lemma_arithmetic`: for a constant $c > 0$ and all sufficiently large
  $k$, constructs $Q, N > 0$ and a subset $B \subseteq \{0, \dots, N - 1\}$ of size
  $|B| < N^{1 - c / \log \log k}$ such that every $x < N$ admits $d \ge 0$ with
  $x - j d \in B$ for all $1 \le j < k$.
- `Papers.arxiv_2609_02041.thm_arithmetic`: for a constant $c > 0$ and all sufficiently large
  $k$, constructs a $k$-AP covering set $A \subseteq \mathbb{N}$ satisfying
  $|A \cap \{0, \dots, n\}| < n^{1 - c / \log \log k}$ for all sufficiently large $n$.

## Source correspondence

- `ap_covering_paper.tex`, Lemma:
  `lemma_arithmetic`.
- `ap_covering_paper.tex`, Theorem:
  `thm_arithmetic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02041

open Finset Filter

private def imageMod (p j : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image fun x : ZMod p ↦ x - (j : ZMod p) * x ^ 2

private lemma card_imageMod_le (p j : ℕ) [NeZero p] : (imageMod p j).card ≤ p := by
  simpa [ZMod.card] using (imageMod p j).card_le_univ

private lemma card_sq_image_le (p : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    (Finset.univ.image fun y : ZMod p ↦ (1 : ZMod p) - y ^ 2).card ≤ (p + 1) / 2 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  let S : Finset (ZMod p) :=
    (Finset.range (p / 2 + 1)).image fun n : ℕ ↦ (1 : ZMod p) - (n : ZMod p) ^ 2
  have hsub : Finset.univ.image (fun y : ZMod p ↦ (1 : ZMod p) - y ^ 2) ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
    by_cases hy : y.val ≤ p / 2
    · refine Finset.mem_image.mpr ⟨y.val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
    · have hylt : y.val < p := ZMod.val_lt y
      refine Finset.mem_image.mpr ⟨p - y.val, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : ((p - y.val : ℕ) : ZMod p) = -y := by
        rw [Nat.cast_sub hylt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [hcast, neg_sq]
  calc
    (Finset.univ.image fun y : ZMod p ↦ (1 : ZMod p) - y ^ 2).card ≤ S.card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range (p / 2 + 1)).card := Finset.card_image_le
    _ = (p + 1) / 2 := by rw [Finset.card_range]; omega

private lemma card_imageMod_le_half_succ (p j : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : ¬ p ∣ j) :
    (imageMod p j).card ≤ (p + 1) / 2 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  let f : ZMod p → ZMod p := fun r ↦ (4 : ZMod p) * (j : ZMod p) * r
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h4cast : ((4 : ℕ) : ZMod p) = 0 := by simpa using h
    have hp4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4cast
    have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2' |>.resolve_left hp.ne_one)
  have hj : (j : ZMod p) ≠ 0 := fun h ↦ hdvd ((ZMod.natCast_eq_zero_iff j p).mp h)
  have h4j : (4 : ZMod p) * (j : ZMod p) ≠ 0 := mul_ne_zero h4 hj
  have hinj : Function.Injective f := mul_right_injective₀ h4j
  have hsub : (imageMod p j).image f ⊆
      Finset.univ.image fun y : ZMod p ↦ (1 : ZMod p) - y ^ 2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
    refine Finset.mem_image.mpr ⟨(2 : ZMod p) * (j : ZMod p) * x - 1, Finset.mem_univ _, ?_⟩
    dsimp [f]
    ring
  calc
    (imageMod p j).card = ((imageMod p j).image f).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.image fun y : ZMod p ↦ (1 : ZMod p) - y ^ 2).card :=
      Finset.card_le_card hsub
    _ ≤ (p + 1) / 2 := card_sq_image_le p hp hp2

private noncomputable def oddPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 1)

private lemma oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.prime_nth_prime (i + 1)

private lemma oddPrime_ne_zero (i : ℕ) : oddPrime i ≠ 0 :=
  (oddPrime_prime i).ne_zero

private instance instNeZeroOddPrime (i : ℕ) : NeZero (oddPrime i) := ⟨oddPrime_ne_zero i⟩

private lemma three_le_oddPrime (i : ℕ) : 3 ≤ oddPrime i := by
  have h2 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i)
  rw [Nat.nth_prime_zero_eq_two] at h2
  exact h2

private lemma oddPrime_ne_two (i : ℕ) : oddPrime i ≠ 2 := by
  have := three_le_oddPrime i
  omega

private lemma add_three_le_oddPrime (i : ℕ) : i + 3 ≤ oddPrime i := by
  simpa [oddPrime] using Nat.add_two_le_nth_prime (i + 1)

private lemma pairwise_coprime_oddPrime (m : ℕ) :
    Pairwise (Function.onFun Nat.Coprime fun i : Fin m ↦ oddPrime i) := by
  intro i j hij
  have hne : oddPrime i ≠ oddPrime j := by
    intro heq
    have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
    exact hij (Fin.ext (by omega))
  exact (oddPrime_prime i).coprime_iff_not_dvd.mpr fun h ↦
    hne ((Nat.dvd_prime (oddPrime_prime j)).mp h |>.resolve_left (oddPrime_prime i).ne_one)

private noncomputable def QVal (m : ℕ) : ℕ := ∏ i : Fin m, oddPrime i

private lemma three_pow_le_QVal (m : ℕ) : 3 ^ m ≤ QVal m := by
  calc
    3 ^ m = ∏ _i : Fin m, 3 := by simp
    _ ≤ ∏ i : Fin m, oddPrime i := Finset.prod_le_prod fun i _ ↦ three_le_oddPrime i

private lemma QVal_pos (m : ℕ) : 0 < QVal m :=
  lt_of_lt_of_le (pow_pos (by decide) m) (three_pow_le_QVal m)

private lemma QVal_ne_zero (m : ℕ) : QVal m ≠ 0 :=
  (QVal_pos m).ne'

private instance instNeZeroQVal (m : ℕ) : NeZero (QVal m) := ⟨QVal_ne_zero m⟩

private noncomputable def imageModQ (m j : ℕ) : Finset (ZMod (QVal m)) :=
  Finset.univ.image fun z : ZMod (QVal m) ↦ z - (j : ZMod (QVal m)) * z ^ 2

private lemma card_imageModQ_le_prod (m j : ℕ) :
    (imageModQ m j).card ≤ ∏ i : Fin m, (imageMod (oddPrime i) j).card := by
  let e : ZMod (QVal m) ≃+* (∀ i : Fin m, ZMod (oddPrime i)) :=
    ZMod.prodEquivPi (fun i : Fin m ↦ oddPrime i) (pairwise_coprime_oddPrime m)
  have hsub : (imageModQ m j).image e ⊆
      Fintype.piFinset fun i : Fin m ↦ imageMod (oddPrime i) j := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨z, _, rfl⟩
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    exact Finset.mem_image.mpr ⟨e z i, Finset.mem_univ _, by
      simp [map_sub, map_mul, map_pow, map_natCast]⟩
  calc
    (imageModQ m j).card = ((imageModQ m j).image e).card :=
      (Finset.card_image_of_injective _ e.injective).symm
    _ ≤ (Fintype.piFinset fun i : Fin m ↦ imageMod (oddPrime i) j).card :=
      Finset.card_le_card hsub
    _ = ∏ i : Fin m, (imageMod (oddPrime i) j).card := Fintype.card_piFinset _

private lemma card_filter_range_sq_le (Q : ℕ) (hQ : 0 < Q) (R : Finset (ZMod Q)) :
    ((Finset.range (Q ^ 2)).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card ≤ Q * R.card := by
  have : NeZero Q := ⟨hQ.ne'⟩
  let g : ℕ → ℕ × ZMod Q := fun y ↦ (y / Q, (y : ZMod Q))
  have hinj : Set.InjOn g ((Finset.range (Q ^ 2)).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R) := by
    intro y₁ _ y₂ _ heq
    have hq : y₁ / Q = y₂ / Q := (Prod.ext_iff.mp heq).1
    have hr : (y₁ : ZMod Q) = (y₂ : ZMod Q) := (Prod.ext_iff.mp heq).2
    have hmod : y₁ % Q = y₂ % Q := by
      have := congrArg ZMod.val hr
      simpa [ZMod.val_natCast] using this
    rw [← Nat.div_add_mod y₁ Q, ← Nat.div_add_mod y₂ Q, hq, hmod]
  have hmaps : ∀ y ∈ (Finset.range (Q ^ 2)).filter (fun y : ℕ ↦ (y : ZMod Q) ∈ R),
      g y ∈ Finset.range Q ×ˢ R := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyR, hR⟩
    have hlt : y < Q * Q := by simpa [sq] using Finset.mem_range.mp hyR
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt), hR⟩
  calc
    ((Finset.range (Q ^ 2)).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card
        ≤ (Finset.range Q ×ˢ R).card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = Q * R.card := by rw [Finset.card_product, Finset.card_range]

private lemma card_dividing_primes_pow_lt {m j k : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    2 ^ ((Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦ oddPrime i ∣ j).card < k := by
  let D : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦ oddPrime i ∣ j
  have hmaps : ∀ i ∈ D, oddPrime i ∈ j.primeFactors := by
    intro i hi
    have hdvd : oddPrime i ∣ j := (Finset.mem_filter.mp hi).2
    exact Nat.mem_primeFactors.mpr ⟨oddPrime_prime i, hdvd, hj0.ne'⟩
  have hinj : Set.InjOn (fun i : Fin m ↦ oddPrime i) D := by
    intro i _ i' _ heq
    exact Fin.ext (by
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
      omega)
  have hDcard : D.card ≤ j.primeFactors.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hpow : 2 ^ j.primeFactors.card ≤ j := by
    calc
      2 ^ j.primeFactors.card = ∏ _p ∈ j.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ j.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ j := Nat.le_of_dvd hj0 (Nat.prod_primeFactors_dvd j)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hDcard |>.trans hpow) hjk

private lemma prod_one_add_inv_le (m : ℕ) :
    ∏ i : Fin m, (1 + 1 / (oddPrime i : ℝ)) ≤ ((m : ℝ) + 2) / 2 := by
  have hterm : ∀ i : Fin m,
      1 + 1 / (oddPrime i : ℝ) ≤ ((i : ℝ) + 3) / ((i : ℝ) + 2) := by
    intro i
    have hpi : (i : ℝ) + 2 ≤ (oddPrime i : ℝ) := by
      have := add_three_le_oddPrime i
      exact_mod_cast (show (i : ℕ) + 2 ≤ oddPrime i by omega)
    have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hinv : 1 / (oddPrime i : ℝ) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le hpos hpi
    calc
      1 + 1 / (oddPrime i : ℝ) ≤ 1 + 1 / ((i : ℝ) + 2) := by linarith
      _ = ((i : ℝ) + 3) / ((i : ℝ) + 2) := by field_simp; ring
  have htelescope : ∀ n : ℕ,
      ∏ i : Fin n, (((i : ℝ) + 3) / ((i : ℝ) + 2)) = ((n : ℝ) + 2) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      field_simp
      ring
  calc
    ∏ i : Fin m, (1 + 1 / (oddPrime i : ℝ))
        ≤ ∏ i : Fin m, (((i : ℝ) + 3) / ((i : ℝ) + 2)) :=
      Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hterm i)
    _ = ((m : ℝ) + 2) / 2 := htelescope m

private lemma card_imageModQ_real_le (m j : ℕ) :
    ((imageModQ m j).card : ℝ) ≤
      (1 / 2 : ℝ) ^ (m - ((Finset.univ : Finset (Fin m)).filter
          fun i : Fin m ↦ oddPrime i ∣ j).card) *
        (QVal m : ℝ) * (((m : ℝ) + 2) / 2) := by
  let D : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦ oddPrime i ∣ j
  let w : Fin m → ℝ := fun i ↦ if oddPrime i ∣ j then 1 else 1 / 2
  have hle_nat : ((imageModQ m j).card : ℝ) ≤
      ∏ i : Fin m, ((imageMod (oddPrime i) j).card : ℝ) := by
    exact_mod_cast card_imageModQ_le_prod m j
  have hfactor : ∀ i : Fin m,
      ((imageMod (oddPrime i) j).card : ℝ) ≤
        w i * (oddPrime i : ℝ) * (1 + 1 / (oddPrime i : ℝ)) := by
    intro i
    have hp := oddPrime_prime i
    have hpos : (0 : ℝ) < oddPrime i := by exact_mod_cast hp.pos
    dsimp [w]
    split_ifs with hdvd
    · have h1 : ((imageMod (oddPrime i) j).card : ℝ) ≤ oddPrime i := by
        exact_mod_cast card_imageMod_le (oddPrime i) j
      have h2 : (oddPrime i : ℝ) ≤ (oddPrime i : ℝ) * (1 + 1 / (oddPrime i : ℝ)) :=
        le_mul_of_one_le_right hpos.le (by
          have : 0 ≤ 1 / (oddPrime i : ℝ) := by positivity
          linarith)
      linarith
    · have h1 : (imageMod (oddPrime i) j).card ≤ (oddPrime i + 1) / 2 :=
        card_imageMod_le_half_succ (oddPrime i) j hp (oddPrime_ne_two i) hdvd
      have h2 : ((imageMod (oddPrime i) j).card : ℝ) ≤ ((oddPrime i : ℝ) + 1) / 2 := by
        have hnat : 2 * (imageMod (oddPrime i) j).card ≤ oddPrime i + 1 := by omega
        have hreal : (2 : ℝ) * ((imageMod (oddPrime i) j).card : ℝ) ≤ (oddPrime i : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      have h3 : ((oddPrime i : ℝ) + 1) / 2 =
          (1 / 2 : ℝ) * (oddPrime i : ℝ) * (1 + 1 / (oddPrime i : ℝ)) := by
        field_simp
      linarith
  have hwprod : ∏ i : Fin m, w i = (1 / 2 : ℝ) ^ (m - D.card) := by
    have hpart : ∏ i : Fin m, w i =
        (∏ _i ∈ D, (1 : ℝ)) *
          ∏ _i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m ↦ ¬ oddPrime i ∣ j),
            (1 / 2 : ℝ) := by
      simp only [w, D]
      rw [Finset.prod_ite]
    rw [hpart, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hnot : ((Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦ ¬ oddPrime i ∣ j).card =
        m - D.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m ↦ oddPrime i ∣ j)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      dsimp [D]
      omega
    rw [hnot]
  have hQcast : (QVal m : ℝ) = ∏ i : Fin m, (oddPrime i : ℝ) := by
    unfold QVal
    push_cast
    rfl
  calc
    ((imageModQ m j).card : ℝ)
        ≤ ∏ i : Fin m, ((imageMod (oddPrime i) j).card : ℝ) := hle_nat
    _ ≤ ∏ i : Fin m, (w i * (oddPrime i : ℝ) * (1 + 1 / (oddPrime i : ℝ))) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hfactor i)
    _ = (∏ i : Fin m, w i) * (∏ i : Fin m, (oddPrime i : ℝ)) *
          (∏ i : Fin m, (1 + 1 / (oddPrime i : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = (1 / 2 : ℝ) ^ (m - D.card) * (QVal m : ℝ) *
          (∏ i : Fin m, (1 + 1 / (oddPrime i : ℝ))) := by
      rw [hwprod, hQcast]
    _ ≤ (1 / 2 : ℝ) ^ (m - D.card) * (QVal m : ℝ) * (((m : ℝ) + 2) / 2) := by
      gcongr
      exact prod_one_add_inv_le m

private lemma log_QVal_le (m : ℕ) (hm : 20 ≤ m) :
    Real.log (QVal m : ℝ) ≤ 3 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_gt : (11 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (21 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 21 ≤ m + 1)
    linarith
  have hlogm1_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
  let M : ℕ := Nat.ceil (10 * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))
  have hM_ge_real : 10 * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ≤ (M : ℝ) :=
    Nat.le_ceil _
  have hM_lt_real : (M : ℝ) < 10 * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlog_le : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) + 1 :=
    (Real.log_le_sub_one_of_pos hm1_pos).trans (by linarith)
  have hM_le_cube : (M : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    have h1 : 10 * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) + 1 ≤
        10 * ((m : ℝ) + 1) ^ 2 + 1 := by
      nlinarith
    have h2 : 10 * ((m : ℝ) + 1) ^ 2 + 1 ≤ ((m : ℝ) + 1) ^ 3 := by
      have hx2 : 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hM4 : 4 ≤ M := by
    have hlog21 : 1 ≤ Real.log ((m : ℝ) + 1) := by
      have : Real.exp 1 < (m : ℝ) + 1 :=
        lt_of_lt_of_le Real.exp_one_lt_three (by linarith)
      exact (Real.le_log_iff_exp_le hm1_pos).mpr this.le
    have h4lt : (4 : ℝ) ≤ (M : ℝ) := by nlinarith
    exact_mod_cast h4lt
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM_le : Real.log (M : ℝ) ≤ 3 * Real.log ((m : ℝ) + 1) := by
    calc
      Real.log (M : ℝ) ≤ Real.log (((m : ℝ) + 1) ^ 3) := Real.log_le_log hM_pos hM_le_cube
      _ = 3 * Real.log ((m : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpi_gt : (m : ℝ) + 1 < (Nat.primeCounting M : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le hM4
    have h1 : (m : ℝ) + 1 < (5 / 3 : ℝ) * ((m : ℝ) + 1) := by linarith
    have h2 : (5 / 3 : ℝ) * ((m : ℝ) + 1) =
        (10 * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) * (1 / 2)) /
          (3 * Real.log ((m : ℝ) + 1)) := by
      field_simp
      ring
    have h3 : (10 * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) * (1 / 2)) /
          (3 * Real.log ((m : ℝ) + 1)) ≤
        (M : ℝ) * Real.log 2 / Real.log (M : ℝ) := by
      refine div_le_div₀ (by positivity) ?_ hlogM_pos hlogM_le
      nlinarith
    linarith
  have hpi_nat : m + 1 < Nat.primeCounting M := by exact_mod_cast hpi_gt
  have hnth_le : Nat.nth Nat.Prime (m + 1) ≤ M := by
    have hlt : Nat.nth Nat.Prime (m + 1) < M + 1 :=
      Nat.nth_lt_of_lt_count (by simpa [Nat.primeCounting, Nat.primeCounting'] using hpi_nat)
    omega
  have hprime_le : ∀ i : Fin m, (oddPrime i : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    intro i
    have hle : oddPrime i ≤ M :=
      (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega) |>.trans hnth_le
    exact le_trans (by exact_mod_cast hle) hM_le_cube
  have hlog_Q : Real.log (QVal m : ℝ) = ∑ i : Fin m, Real.log (oddPrime i : ℝ) := by
    unfold QVal
    push_cast
    rw [Real.log_prod]
    intro i _
    exact_mod_cast (oddPrime_prime i).pos.ne'
  rw [hlog_Q]
  calc
    ∑ i : Fin m, Real.log (oddPrime i : ℝ)
        ≤ ∑ _i : Fin m, (3 * Real.log ((m : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos_p : (0 : ℝ) < oddPrime i := by exact_mod_cast (oddPrime_prime i).pos
      calc
        Real.log (oddPrime i : ℝ) ≤ Real.log (((m : ℝ) + 1) ^ 3) :=
          Real.log_le_log hpos_p (hprime_le i)
        _ = 3 * Real.log ((m : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    _ = 3 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

/-- There exists a constant `c > 0` such that for all sufficiently large `k`, there exist
positive integers `Q`, `N` and a subset `B ⊆ Finset.range N` with
`B.card < N ^ (1 - c / Real.log (Real.log k))` such that every `x < N` admits `d ≥ 0` with
`j * d ≤ x` and `x - j * d ∈ B` for all `1 ≤ j < k`. -/
theorem lemma_arithmetic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧
          (B.card : ℝ) < (N : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) ∧
          ∀ x ∈ Finset.range N, ∃ d : ℕ,
            ∀ j ∈ Finset.Ico 1 k, j * d ≤ x ∧ x - j * d ∈ B := by
  refine ⟨(1 / 1000 : ℝ), by norm_num, ?_⟩
  have hloglog : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (Real.log (k : ℝ)) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have hlog102 : ∀ᶠ k : ℕ in Filter.atTop, (102 : ℝ) ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 102
  have hlog_div_k : ∀ᶠ k : ℕ in Filter.atTop, 51 * Real.log (k : ℝ) + 1 ≤ (k : ℝ) := by
    have hlo : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
      isLittleO_log_rpow_atTop zero_lt_one
    have hbound : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (1 / 100 : ℝ) * ‖x ^ (1 : ℝ)‖ :=
      hlo.bound (by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound,
      Filter.eventually_ge_atTop 200] with k hk hk200
    simp only [Real.rpow_one, Real.norm_eq_abs] at hk
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg hk_pos] at hk
    have hk200R : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
    linarith
  filter_upwards [hloglog, hlog102, hlog_div_k, Filter.eventually_ge_atTop 10] with
    k hll hlogk hlin hk10
  let m : ℕ := Nat.ceil (100 * Real.log (k : ℝ))
  let Q : ℕ := QVal m
  let N : ℕ := Q ^ 2
  let dFn : ℕ → ℕ := fun x ↦ x ^ 2 % Q
  let B : Finset ℕ :=
    Finset.range (k * Q) ∪
      (Finset.Ico (k * Q) N).biUnion fun x ↦ (Finset.Ico 1 k).image fun j ↦ x - j * dFn x
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hQ_pos : 0 < Q := QVal_pos m
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have hQR_pos : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hN_pos : 0 < N := pow_pos hQ_pos 2
  have hm_ge_real : 100 * Real.log (k : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_real : (m : ℝ) < 100 * Real.log (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_ge20 : 20 ≤ m := by
    have : (20 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hQ_gt_k4 : (k : ℝ) ^ 4 < (Q : ℝ) := by
    have hpow3 : (3 : ℝ) ^ m ≤ (Q : ℝ) := by exact_mod_cast three_pow_le_QVal m
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      have := Real.exp_one_lt_three
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
    have hk_pow : (k : ℝ) ^ 4 < (k : ℝ) ^ 100 := by
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      exact pow_lt_pow_right₀ hk1 (by norm_num)
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
    have hexp : (k : ℝ) ^ 100 ≤ (3 : ℝ) ^ m := by
      rw [← Real.rpow_natCast (k : ℝ) 100, ← Real.rpow_natCast (3 : ℝ) m,
        Real.rpow_def_of_pos hkR_pos, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have hmul1 : Real.log (k : ℝ) * 100 ≤ (m : ℝ) := by linarith
      have hmul2 : (m : ℝ) ≤ (m : ℝ) * Real.log 3 :=
        le_mul_of_one_le_right (by positivity) hlog3.le
      have hmul3 : Real.log (k : ℝ) * ↑100 ≤ (m : ℝ) * Real.log 3 := by
        simpa using hmul1.trans hmul2
      simpa [mul_comm] using hmul3
    linarith
  have hkQ_le_N : k * Q ≤ N := by
    have hk4_le_Q : k ^ 4 ≤ Q := by
      have : (k : ℝ) ^ 4 ≤ (Q : ℝ) := hQ_gt_k4.le
      exact_mod_cast this
    have hk_le_Q : k ≤ Q := le_trans (Nat.le_self_pow (by omega) k) hk4_le_Q
    calc
      k * Q ≤ Q * Q := Nat.mul_le_mul_right Q hk_le_Q
      _ = N := (sq Q).symm
  have hdFn_lt : ∀ x, dFn x < Q := fun x ↦ Nat.mod_lt _ hQ_pos
  have hsub_le : ∀ x ∈ Finset.Ico (k * Q) N, ∀ j ∈ Finset.Ico 1 k, j * dFn x ≤ x := by
    intro x hx j hj
    have hxkQ : k * Q ≤ x := (Finset.mem_Ico.mp hx).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have hd : dFn x < Q := hdFn_lt x
    calc
      j * dFn x ≤ k * dFn x := Nat.mul_le_mul_right _ hjk.le
      _ ≤ k * (Q - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ k * Q := Nat.mul_le_mul_left _ (Nat.sub_le Q 1)
      _ ≤ x := hxkQ
  have hB_sub : B ⊆ Finset.range N := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hy1) hkQ_le_N)
    · rcases Finset.mem_biUnion.mp hy2 with ⟨x, hx, hyx⟩
      rcases Finset.mem_image.mp hyx with ⟨j, _, rfl⟩
      have hxN : x < N := (Finset.mem_Ico.mp hx).2
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hxN)
  have hB_cov : ∀ x ∈ Finset.range N, ∃ d : ℕ,
      ∀ j ∈ Finset.Ico 1 k, j * d ≤ x ∧ x - j * d ∈ B := by
    intro x hx
    by_cases hxkQ : x < k * Q
    · refine ⟨0, fun j _ ↦ ?_⟩
      simp only [mul_zero, zero_le, Nat.sub_zero, true_and]
      exact Finset.mem_union_left _ (Finset.mem_range.mpr hxkQ)
    · have hxIco : x ∈ Finset.Ico (k * Q) N :=
        Finset.mem_Ico.mpr ⟨not_lt.mp hxkQ, Finset.mem_range.mp hx⟩
      refine ⟨dFn x, fun j hj ↦ ⟨hsub_le x hxIco j hj, ?_⟩⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hxIco, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩)
  let R : Finset (ZMod Q) := (Finset.Ico 1 k).biUnion fun j ↦ imageModQ m j
  have hB_in_filter : B ⊆
      Finset.range (k * Q) ∪ (Finset.range N).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact Finset.mem_union_left _ hy1
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_range.mpr (Finset.mem_range.mp (hB_sub hy))
      · rcases Finset.mem_biUnion.mp hy2 with ⟨x, hx, hyx⟩
        rcases Finset.mem_image.mp hyx with ⟨j, hj, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨(x : ZMod Q),
          Finset.mem_univ _, ?_⟩⟩
        have hle : j * dFn x ≤ x := hsub_le x hx j hj
        rw [Nat.cast_sub hle, Nat.cast_mul]
        have hd_cast : (dFn x : ZMod Q) = (x : ZMod Q) ^ 2 := by
          dsimp [dFn]
          rw [ZMod.natCast_mod]
          push_cast
          rfl
        rw [hd_cast]
  have hm2_le_k : ((m : ℝ) + 2) / 2 ≤ (k : ℝ) := by linarith
  have himage_le : ∀ j ∈ Finset.Ico 1 k, ((imageModQ m j).card : ℝ) ≤ (Q : ℝ) / (k : ℝ) ^ 4 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    let D : Finset (Fin m) :=
      (Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦ oddPrime i ∣ j
    have h2D : (2 : ℝ) ^ D.card ≤ (k : ℝ) := by
      exact_mod_cast (card_dividing_primes_pow_lt (m := m) (by omega) hjk).le
    have hD_log : (D.card : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have hlog2D : (D.card : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
        have := Real.log_le_log (by positivity) h2D
        rwa [Real.log_pow] at this
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hmD_le : D.card ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m))
        fun i : Fin m ↦ oddPrime i ∣ j
    have hmD_real : 98 * Real.log (k : ℝ) ≤ ((m - D.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmD_le]
      linarith
    have hpow2 : (k : ℝ) ^ 5 ≤ (2 : ℝ) ^ (m - D.card) := by
      rw [← Real.rpow_natCast (k : ℝ) 5, ← Real.rpow_natCast (2 : ℝ) (m - D.card),
        Real.rpow_def_of_pos hkR_pos, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : Real.log (k : ℝ) * 5 ≤ 49 * Real.log (k : ℝ) := by linarith
      have h2 : 49 * Real.log (k : ℝ) ≤ ((m - D.card : ℕ) : ℝ) * Real.log 2 := by nlinarith
      simpa [mul_comm] using h1.trans h2
    have hhalf : (1 / 2 : ℝ) ^ (m - D.card) ≤ 1 / (k : ℝ) ^ 5 := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact hpow2
    calc
      ((imageModQ m j).card : ℝ)
          ≤ (1 / 2 : ℝ) ^ (m - D.card) * (Q : ℝ) * (((m : ℝ) + 2) / 2) :=
        card_imageModQ_real_le m j
      _ ≤ (1 / (k : ℝ) ^ 5) * (Q : ℝ) * (k : ℝ) := by
        gcongr
      _ = (Q : ℝ) / (k : ℝ) ^ 4 := by
        field_simp
  have hR_le : (R.card : ℝ) ≤ (Q : ℝ) / (k : ℝ) ^ 3 := by
    have hR_nat : R.card ≤ ∑ j ∈ Finset.Ico 1 k, (imageModQ m j).card :=
      Finset.card_biUnion_le
    have hR_sum : (R.card : ℝ) ≤ ∑ j ∈ Finset.Ico 1 k, ((imageModQ m j).card : ℝ) := by
      exact_mod_cast hR_nat
    calc
      (R.card : ℝ) ≤ ∑ j ∈ Finset.Ico 1 k, ((imageModQ m j).card : ℝ) := hR_sum
      _ ≤ ∑ _j ∈ Finset.Ico 1 k, ((Q : ℝ) / (k : ℝ) ^ 4) :=
        Finset.sum_le_sum fun j hj ↦ himage_le j hj
      _ = ((Finset.Ico 1 k).card : ℝ) * ((Q : ℝ) / (k : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((Q : ℝ) / (k : ℝ) ^ 4) := by
        gcongr
        have : (Finset.Ico 1 k).card ≤ k := by rw [Nat.card_Ico]; omega
        exact_mod_cast this
      _ = (Q : ℝ) / (k : ℝ) ^ 3 := by
        field_simp
  have hB_card_le : (B.card : ℝ) ≤ (k : ℝ) * (Q : ℝ) + (Q : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
    have h1 : B.card ≤
        k * Q + ((Finset.range N).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card := by
      calc
        B.card ≤ (Finset.range (k * Q) ∪
            (Finset.range N).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card :=
          Finset.card_le_card hB_in_filter
        _ ≤ (Finset.range (k * Q)).card +
            ((Finset.range N).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card :=
          Finset.card_union_le _ _
        _ = k * Q + ((Finset.range N).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card := by
          rw [Finset.card_range]
    have h2 : ((Finset.range N).filter fun y : ℕ ↦ (y : ZMod Q) ∈ R).card ≤ Q * R.card :=
      card_filter_range_sq_le Q hQ_pos R
    have h3 : (B.card : ℝ) ≤ (k : ℝ) * (Q : ℝ) + (Q : ℝ) * (R.card : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    calc
      (B.card : ℝ) ≤ (k : ℝ) * (Q : ℝ) + (Q : ℝ) * (R.card : ℝ) := h3
      _ ≤ (k : ℝ) * (Q : ℝ) + (Q : ℝ) * ((Q : ℝ) / (k : ℝ) ^ 3) := by gcongr
      _ = (k : ℝ) * (Q : ℝ) + (Q : ℝ) ^ 2 / (k : ℝ) ^ 3 := by ring
  have hB_lt_div_k2 : (B.card : ℝ) < (Q : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hkQ_le : (k : ℝ) * (Q : ℝ) ≤ (Q : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h2_le : (B.card : ℝ) ≤ 2 * ((Q : ℝ) ^ 2 / (k : ℝ) ^ 3) := by linarith
    have hk2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
    have hstrict : 2 * ((Q : ℝ) ^ 2 / (k : ℝ) ^ 3) < (Q : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have hdiff : (Q : ℝ) ^ 2 / (k : ℝ) ^ 2 - 2 * ((Q : ℝ) ^ 2 / (k : ℝ) ^ 3) =
          (Q : ℝ) ^ 2 * ((k : ℝ) - 2) / (k : ℝ) ^ 3 := by
        field_simp
      rw [← sub_pos, hdiff]
      positivity
    linarith
  have hQ_rpow_le : (Q : ℝ) ^ ((2 : ℝ) * (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) ≤
      (k : ℝ) ^ 2 := by
    have hm1_le : (m : ℝ) + 1 ≤ (Real.log (k : ℝ)) ^ 2 := by
      have h1 : (m : ℝ) + 1 ≤ 102 * Real.log (k : ℝ) := by linarith
      nlinarith
    have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (Real.log (k : ℝ)) := by
      calc
        Real.log ((m : ℝ) + 1) ≤ Real.log ((Real.log (k : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) hm1_le
        _ = 2 * Real.log (Real.log (k : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlogQ : Real.log (Q : ℝ) ≤
        606 * Real.log (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
      have h1 : Real.log (Q : ℝ) ≤ 3 * (m : ℝ) * Real.log ((m : ℝ) + 1) := log_QVal_le m hm_ge20
      have h2 : (m : ℝ) ≤ 101 * Real.log (k : ℝ) := by linarith
      nlinarith
    have hexp_le : (2 * (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) * Real.log (Q : ℝ) ≤
        2 * Real.log (k : ℝ) := by
      have hmul : (2 * (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) * Real.log (Q : ℝ) ≤
          (2 * (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) *
            (606 * Real.log (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
        gcongr
      have hcancel : (2 * (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) *
          (606 * Real.log (k : ℝ) * Real.log (Real.log (k : ℝ))) =
          (1212 / 1000 : ℝ) * Real.log (k : ℝ) := by
        have hne : Real.log (Real.log (k : ℝ)) ≠ 0 := by linarith
        field_simp
        norm_num
      linarith
    rw [Real.rpow_def_of_pos hQR_pos, ← Real.rpow_natCast (k : ℝ) 2, Real.rpow_def_of_pos hkR_pos]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hexp_le)
  have hN_rpow : ((Q : ℝ) ^ 2 / (Q : ℝ) ^ ((2 : ℝ) * (1 / 1000 : ℝ) /
      Real.log (Real.log (k : ℝ)))) =
      (N : ℝ) ^ (1 - (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) := by
    have hNcast : (N : ℝ) = (Q : ℝ) ^ (2 : ℝ) := by
      dsimp [N]
      push_cast
      rw [Real.rpow_two]
    rw [hNcast, ← Real.rpow_mul hQR_pos.le]
    have h2cast : (Q : ℝ) ^ 2 = (Q : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
    rw [h2cast, ← Real.rpow_sub hQR_pos]
    congr 1
    ring
  have hB_final : (B.card : ℝ) < (N : ℝ) ^ (1 - (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) := by
    calc
      (B.card : ℝ) < (Q : ℝ) ^ 2 / (k : ℝ) ^ 2 := hB_lt_div_k2
      _ ≤ (Q : ℝ) ^ 2 / (Q : ℝ) ^ ((2 : ℝ) * (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) := by
        gcongr
      _ = (N : ℝ) ^ (1 - (1 / 1000 : ℝ) / Real.log (Real.log (k : ℝ))) := hN_rpow
  exact ⟨Q, N, hQ_pos, hN_pos, B, hB_sub, hB_final, hB_cov⟩

/-- There exists a constant `c > 0` such that for all sufficiently large `k`, some `k`-AP
covering set `A ⊆ ℕ` satisfies `|A ∩ {0, ..., n}| < n ^ (1 - c / log (log k))` for all
sufficiently large `n`. -/
theorem thm_arithmetic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∃ A : Set ℕ, IsAPCovering k A ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ((A ∩ Set.Icc 0 n).ncard : ℝ) < (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) := by
  obtain ⟨c₀, hc₀, hlem⟩ := lemma_arithmetic
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  have hloglog : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (Real.log (k : ℝ)) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hlem, hloglog, Filter.eventually_ge_atTop 2] with k hk_ex hll hk2
  rcases hk_ex with ⟨_, N, _, hN_pos, B, _, hB_card, hB_cov⟩
  have h0 : 0 ∈ B := zero_mem_of_apCovering_range hk2 hN_pos hB_cov
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hN2 : 2 ≤ N := by
    by_contra hN_lt
    have hN1 : N = 1 := by omega
    rw [hN1] at hB_card
    simp only [Nat.cast_one, Real.one_rpow] at hB_card
    have hB_ge1 : (1 : ℝ) ≤ (B.card : ℝ) := Nat.one_le_cast.mpr hB_pos
    linarith
  obtain ⟨hcov, ε, hε, hev⟩ :=
    exists_eventually_ncard_lt_rpow_baseNDigitSet hk2 hN2 hB_cov hB_card
  refine ⟨baseNDigitSet N B, hcov, ?_⟩
  have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := by linarith
  have hexp_le : (1 - c₀ / Real.log (Real.log (k : ℝ))) - ε ≤
      1 - (c₀ / 2) / Real.log (Real.log (k : ℝ)) := by
    have hc_le : (c₀ / 2) / Real.log (Real.log (k : ℝ)) ≤ c₀ / Real.log (Real.log (k : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hll_pos.le
    linarith
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  exact lt_of_lt_of_le hn (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le)

end Papers.arxiv_2609_02041
