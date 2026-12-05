module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franco Golfieri and Victor N. Schv\"ollner,
   "On the $\Delta$-primitive squares conjecture", arXiv:2611.11574 (v1),
   https://arxiv.org/abs/2611.11574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11574.Preliminaries
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Function
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinitely Many $\Delta$-Primitive Squares

This module formalizes Section 1 (`thm:intro-main`), Section 3 (`lem:S-up` through
`obs:not-identified`), and the relevant part of `rem:why-455` of Franco Golfieri and
Victor N. Schvöllner, *On the $\Delta$-primitive squares conjecture* (`arXiv:2611.11574v1`).

## Main declarations

* `Papers.«arxiv-2611.11574».deltaSquareSet_dvd`: upward divisibility closure of $\mathcal{S}$
  (`lem:S-up`).
* `Papers.«arxiv-2611.11574».isDeltaPrimitive_sq_iff`,
  `Papers.«arxiv-2611.11574».sq_bijOn_minDeltaSquareSet`,
  `Papers.«arxiv-2611.11574».deltaPrimitiveSquaresConjecture_iff_minDeltaSquareSet_infinite`:
  identification of $\Delta$-primitive squares with $\mathrm{Min}(\mathcal{S})$ (`prop:min-S`).
* `Papers.«arxiv-2611.11574».mem_minDeltaSquareSet_iff_prime_dvd`: prime-division minimality
  criterion (`cor:min-test`).
* `Papers.«arxiv-2611.11574».isDeltaSquareBool`,
  `Papers.«arxiv-2611.11574».minDeltaSquareSet_lt_1500`,
  `Papers.«arxiv-2611.11574».smallest_two_deltaPrimitive_squares`,
  `Papers.«arxiv-2611.11574».smallest_square_n1`,
  `Papers.«arxiv-2611.11574».least_odd_squarefree_in_deltaSquareSet`: elements of
  $\mathrm{Min}(\mathcal{S})$ below $1500$ (`ex:min-S` and `rem:why-455`).
* `Papers.«arxiv-2611.11574».exists_minDeltaSquareSet_dvd`,
  `Papers.«arxiv-2611.11574».card_le_minDeltaSquareSet_of_pairwise_gcd_not_mem`,
  `Papers.«arxiv-2611.11574».infinite_minDeltaSquareSet_of_infinite`,
  `Papers.«arxiv-2611.11574».deltaPrimitiveSquaresConjecture_of_criterion`: divisibility criterion
  for infinitely many $\Delta$-primitive squares (`lem:below-min`, `thm:criterion`).
* `Papers.«arxiv-2611.11574».pellN_sq_eq_n1`, `Papers.«arxiv-2611.11574».four_mul_pellN_eq`,
  `Papers.«arxiv-2611.11574».pellN_mem_deltaSquareSet`,
  `Papers.«arxiv-2611.11574».pellN_strictMono_odd`, `Papers.«arxiv-2611.11574».gcd_pellN`,
  `Papers.«arxiv-2611.11574».gcd_pellN_eq_three`, `Papers.«arxiv-2611.11574».pellN_dvd_pellN`:
  properties and strong divisibility of $N_k$ (`lem:Nk`, `lem:gcd-Nk`).
* `Papers.«arxiv-2611.11574».deltaPrimitiveSquaresConjecture_holds`: unconditional proof of the
  $\Delta$-primitive squares conjecture (`thm:main`).
* `Papers.«arxiv-2611.11574».prime_dvd_of_dvd_pellN_prime`,
  `Papers.«arxiv-2611.11574».infinite_deltaPrimitive_squares_avoiding`: prime avoidance and the
  main introduction theorem (`thm:avoid`, `thm:intro-main`).
* `Papers.«arxiv-2611.11574».not_mem_minDeltaSquareSet_pellN_of_dvd`,
  `Papers.«arxiv-2611.11574».pellN_nine_not_minimal`: non-minimality of composite-index $N_k$
  (`obs:not-identified`).
-/

public section

namespace Papers.arxiv_2611_11574

/-! ### Divisibility in $\mathcal{S}$ and $\mathrm{Min}(\mathcal{S})$ -/

/-- `lem:S-up`: If $N \in \mathcal{S}$ and $N \mid M$ with $1 \le M$, then $M \in \mathcal{S}$. -/
theorem deltaSquareSet_dvd {N M : ℕ} (hN : N ∈ deltaSquareSet) (hM : 1 ≤ M)
    (hdvd : N ∣ M) : M ∈ deltaSquareSet := by
  rw [mem_deltaSquareSet_iff] at hN ⊢
  rcases hdvd with ⟨α, rfl⟩
  have hα : 1 ≤ α := by
    by_contra hlt
    have : α = 0 := by omega
    subst this
    omega
  refine ⟨hM, ?_⟩
  rw [show (N * α) ^ 2 = α ^ 2 * N ^ 2 by ring]
  exact HasDeltaProperty.mul_sq hN.2 hα

/-- `prop:min-S` (part 1): For $N \in \mathbb{N}$, $N^2$ is $\Delta$-primitive if and only if
$N \in \mathrm{Min}(\mathcal{S})$. -/
theorem isDeltaPrimitive_sq_iff {N : ℕ} :
    IsDeltaPrimitive (N ^ 2) ↔ N ∈ minDeltaSquareSet := by
  rw [isDeltaPrimitive_def, mem_minDeltaSquareSet_iff, isMinimalInS_def, mem_deltaSquareSet_iff]
  constructor
  · rintro ⟨hN2, hprim⟩
    have hN1 : 1 ≤ N := by
      by_contra hlt
      have hN0 : N = 0 := by omega
      subst hN0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hN2
      exact not_hasDeltaProperty_zero hN2
    refine ⟨⟨hN1, hN2⟩, fun d hdN hd_lt hdS ↦ ?_⟩
    rw [mem_deltaSquareSet_iff] at hdS
    rcases hdS with ⟨hd1, hd2⟩
    have hm2 : 2 ≤ d ^ 2 := by
      by_contra hlt
      have : d ^ 2 = 0 ∨ d ^ 2 = 1 := by omega
      rcases this with h0 | h1
      · exact not_hasDeltaProperty_zero (h0 ▸ hd2)
      · exact not_hasDeltaProperty_one (h1 ▸ hd2)
    let α := N / d
    have hαd : d * α = N := Nat.mul_div_cancel' hdN
    have hα2 : 2 ≤ α := by
      by_contra hlt
      have hα_le : α ≤ 1 := by omega
      nlinarith
    refine hprim ⟨α, d ^ 2, hα2, hm2, ?_, hd2⟩
    rw [← hαd]
    ring
  · rintro ⟨⟨hN1, hN2⟩, hmin⟩
    refine ⟨hN2, ?_⟩
    rintro ⟨α, m, hα2, hm2, heq, hm⟩
    have hαN2 : α ^ 2 ∣ N ^ 2 := ⟨m, heq⟩
    have hαN : α ∣ N := (Nat.pow_dvd_pow_iff two_ne_zero).mp hαN2
    let d := N / α
    have hdN : d ∣ N := ⟨α, (Nat.div_mul_cancel hαN).symm⟩
    have hd_lt : d < N := Nat.div_lt_self (by omega) hα2
    have hα_pos : 0 < α := by omega
    have hdm : d ^ 2 = m := by
      have hmul : α ^ 2 * d ^ 2 = α ^ 2 * m := by
        calc α ^ 2 * d ^ 2 = (α * d) ^ 2 := by ring
          _ = N ^ 2 := by rw [Nat.mul_div_cancel' hαN]
          _ = α ^ 2 * m := heq
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hα_pos 2) hmul
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · exfalso
        rw [hd0] at hdm
        rw [← hdm] at hm2
        omega
      · exact hdpos
    exact hmin d hdN hd_lt (mem_deltaSquareSet_iff.mpr ⟨hd1, hdm ▸ hm⟩)

/-- `prop:min-S` (part 2): The map $N \mapsto N^2$ is a bijection from $\mathrm{Min}(\mathcal{S})$
onto the set of $\Delta$-primitive squares. -/
theorem sq_bijOn_minDeltaSquareSet :
    Set.BijOn (fun N : ℕ ↦ N ^ 2) minDeltaSquareSet
      {n : ℕ | IsSquare n ∧ IsDeltaPrimitive n} := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    exact ⟨⟨N, sq N⟩, isDeltaPrimitive_sq_iff.mpr hN⟩
  · intro x _ y _ hxy
    nlinarith
  · rintro n ⟨⟨k, rfl⟩, hn⟩
    refine ⟨k, ?_, by ring⟩
    rw [← sq] at hn
    exact isDeltaPrimitive_sq_iff.mp hn

/-- `prop:min-S` (part 3): `DeltaPrimitiveSquaresConjecture` holds if and only if
$\mathrm{Min}(\mathcal{S})$ is infinite. -/
theorem deltaPrimitiveSquaresConjecture_iff_minDeltaSquareSet_infinite :
    DeltaPrimitiveSquaresConjecture ↔ minDeltaSquareSet.Infinite := by
  rw [deltaPrimitiveSquaresConjecture_def, ← sq_bijOn_minDeltaSquareSet.image_eq]
  exact Set.infinite_image_iff sq_bijOn_minDeltaSquareSet.injOn

/-- `cor:min-test`: Let $N \in \mathcal{S}$. Then $N \in \mathrm{Min}(\mathcal{S})$ if and only if
$N / q \notin \mathcal{S}$ for every prime divisor $q$ of $N$. -/
theorem mem_minDeltaSquareSet_iff_prime_dvd {N : ℕ} (hN : N ∈ deltaSquareSet) :
    N ∈ minDeltaSquareSet ↔ ∀ q : ℕ, q.Prime → q ∣ N → N / q ∉ deltaSquareSet := by
  have hN1 : 1 ≤ N := (mem_deltaSquareSet_iff.mp hN).1
  rw [mem_minDeltaSquareSet_iff, isMinimalInS_def]
  constructor
  · rintro ⟨_, hmin⟩ q hq hqN
    have hdiv : N / q ∣ N := ⟨q, (Nat.div_mul_cancel hqN).symm⟩
    have hlt : N / q < N := Nat.div_lt_self (by omega) hq.one_lt
    exact hmin (N / q) hdiv hlt
  · intro htest
    refine ⟨hN, fun d hdN hd_lt hdS ↦ ?_⟩
    have hd1 : 1 ≤ d := (mem_deltaSquareSet_iff.mp hdS).1
    have hq_gt1 : 1 < N / d := by
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdN
      by_contra hle
      have : N / d ≤ 1 := by omega
      nlinarith
    let q := (N / d).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_Nd : q ∣ N / d := Nat.minFac_dvd (N / d)
    have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_Nd (Nat.div_dvd_of_dvd hdN)
    have hd_dvd_Nq : d ∣ N / q := by
      rcases hq_dvd_Nd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmul : q * (d * m) = N := by
        calc q * (d * m) = d * (q * m) := by ring
          _ = d * (N / d) := by rw [← hm]
          _ = N := Nat.mul_div_cancel' hdN
      rw [← hmul, Nat.mul_div_cancel_left (d * m) hq_prime.pos]
    have hNq1 : 1 ≤ N / q := by
      have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd_N
      rcases Nat.eq_zero_or_pos (N / q) with h0 | hpos
      · rw [h0, mul_zero] at hmul
        omega
      · exact hpos
    exact htest q hq_prime hq_dvd_N (deltaSquareSet_dvd hdS hNq1 hd_dvd_Nq)

/-- `lem:below-min`: Every $N \in \mathcal{S}$ is divisible by some
$\mu \in \mathrm{Min}(\mathcal{S})$. -/
theorem exists_minDeltaSquareSet_dvd {N : ℕ} (hN : N ∈ deltaSquareSet) :
    ∃ μ ∈ minDeltaSquareSet, μ ∣ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hmin : N ∈ minDeltaSquareSet
    · exact ⟨N, hmin, dvd_rfl⟩
    · rw [mem_minDeltaSquareSet_iff, isMinimalInS_def] at hmin
      have hex : ∃ d, d ∣ N ∧ d < N ∧ d ∈ deltaSquareSet := by
        by_contra hnot
        push Not at hnot
        exact hmin ⟨hN, hnot⟩
      rcases hex with ⟨d, hdN, hd_lt, hdS⟩
      obtain ⟨μ, hμ_min, hμd⟩ := ih d hd_lt hdS
      exact ⟨μ, hμ_min, dvd_trans hμd hdN⟩

/-! ### Checker and elements of $\mathrm{Min}(\mathcal{S})$ below $1500$ (`ex:min-S`) -/

private def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n == 0 then 0 else 1 + bitLenAux fuel (n / 2)

private lemma lt_pow_bitLenAux : ∀ {fuel n : ℕ}, n ≤ fuel → n < 2 ^ bitLenAux fuel n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this
    simp [bitLenAux]
  | fuel + 1, n, hn => by
    simp only [bitLenAux]
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hbeq : (n == 0) = false := beq_false_of_ne hn0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have ih := lt_pow_bitLenAux (fuel := fuel) (n := n / 2) (by omega)
      rw [pow_add, pow_one]
      omega

private def isqrtBits (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc =>
    let cand := acc + 2 ^ b
    if cand * cand ≤ n then isqrtBits n b cand else isqrtBits n b acc

private lemma isqrtBits_spec (n b acc : ℕ) (h1 : acc ^ 2 ≤ n) (h2 : n < (acc + 2 ^ b) ^ 2) :
    (isqrtBits n b acc) ^ 2 ≤ n ∧ n < (isqrtBits n b acc + 1) ^ 2 := by
  induction b generalizing acc with
  | zero =>
    simp only [isqrtBits, pow_zero] at h2 ⊢
    exact ⟨h1, h2⟩
  | succ b ih =>
    simp only [isqrtBits]
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    split_ifs with hle
    · refine ih (acc + 2 ^ b) ?_ ?_
      · rwa [sq]
      · rw [add_assoc, ← hpow]
        exact h2
    · refine ih acc h1 ?_
      have : n < (acc + 2 ^ b) * (acc + 2 ^ b) := by omega
      rwa [← sq] at this

private def isqrt (n : ℕ) : ℕ := isqrtBits n (bitLenAux n n) 0

private lemma isqrt_spec (n : ℕ) : (isqrt n) ^ 2 ≤ n ∧ n < (isqrt n + 1) ^ 2 := by
  refine isqrtBits_spec n (bitLenAux n n) 0 (by simp) ?_
  have hlt : n < 2 ^ bitLenAux n n := lt_pow_bitLenAux le_rfl
  have hle : 2 ^ bitLenAux n n ≤ (0 + 2 ^ bitLenAux n n) ^ 2 := by
    rw [zero_add, sq]
    exact Nat.le_mul_self _
  exact lt_of_lt_of_le hlt hle

private lemma isqrt_sq (m : ℕ) : isqrt (m ^ 2) = m := by
  obtain ⟨h1, h2⟩ := isqrt_spec (m ^ 2)
  have hle : isqrt (m ^ 2) ≤ m := by
    by_contra hlt
    push Not at hlt
    have : m ^ 2 < (isqrt (m ^ 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have hge : m ≤ isqrt (m ^ 2) := by
    by_contra hlt
    push Not at hlt
    have : (isqrt (m ^ 2) + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  omega

private def collectDivs (N : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if N % (k + 1) == 0 then (k + 1) :: (N / (k + 1)) :: collectDivs N k
    else collectDivs N k

private lemma dvd_of_mem_collectDivs {N b d : ℕ} (h : d ∈ collectDivs N b) : d ∣ N := by
  induction b with
  | zero => simp [collectDivs] at h
  | succ k ih =>
    simp only [collectDivs] at h
    split_ifs at h with hk
    · have hk_dvd : k + 1 ∣ N := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hk)
      rcases List.mem_cons.mp h with rfl | h
      · exact hk_dvd
      · rcases List.mem_cons.mp h with rfl | h
        · exact Nat.div_dvd_of_dvd hk_dvd
        · exact ih h
    · exact ih h

private lemma mem_collectDivs_of_le {N b k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ b)
    (hdvd : k ∣ N) : k ∈ collectDivs N b ∧ N / k ∈ collectDivs N b := by
  induction b with
  | zero => omega
  | succ m ih =>
    simp only [collectDivs]
    have hmod : N % (m + 1) == 0 ↔ m + 1 ∣ N := by
      rw [beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
    rcases eq_or_lt_of_le hkb with rfl | hlt
    · have hm : N % (m + 1) == 0 := hmod.mpr hdvd
      simp only [hm, ↓reduceIte]
      simp
    · split_ifs with hm
      · have ih' := ih (by omega)
        simp [ih'.1, ih'.2]
      · exact ih (by omega)

private lemma mem_collectDivs_of_dvd {N d : ℕ} (hN : 1 ≤ N) (hd : d ∣ N) :
    d ∈ collectDivs N (isqrt N) := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hN
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hNd1 : 1 ≤ N / d := by
    rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
    · rw [h0, mul_zero] at hmul
      omega
    · exact hpos
  by_cases hle : d ≤ isqrt N
  · exact (mem_collectDivs_of_le hd1 hle hd).1
  · have hNd_le : N / d ≤ isqrt N := by
      by_contra hlt
      have h1 : isqrt N + 1 ≤ d := by omega
      have h2 : isqrt N + 1 ≤ N / d := by omega
      have h3 : (isqrt N + 1) ^ 2 ≤ d * (N / d) := by
        rw [sq]
        exact Nat.mul_le_mul h1 h2
      have h4 := (isqrt_spec N).2
      omega
    have hdiv : N / (N / d) = d := Nat.div_eq_of_eq_mul_left hNd1 hmul.symm
    have hmem := (mem_collectDivs_of_le hNd1 hNd_le (Nat.div_dvd_of_dvd hd)).2
    rwa [hdiv] at hmem

private lemma exists_mul_dvd_of_dvd_sq {N x : ℕ} (hN : 1 ≤ N) (hx : x ∣ N ^ 2) :
    ∃ a b, a ∣ N ∧ b ∣ N ∧ Nat.gcd b (N / a) = 1 ∧ a * b = x := by
  let a := Nat.gcd x N
  let b := x / a
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right x N) hN
  have haN : a ∣ N := Nat.gcd_dvd_right x N
  have hax : a ∣ x := Nat.gcd_dvd_left x N
  have hxab : a * b = x := Nat.mul_div_cancel' hax
  have haN_mul : a * (N / a) = N := Nat.mul_div_cancel' haN
  have hmul_dvd : a * b ∣ a * ((N / a) * N) := by
    rw [← mul_assoc, haN_mul, hxab]
    simpa [sq] using hx
  have hb_dvd : b ∣ (N / a) * N := (Nat.mul_dvd_mul_iff_left ha_pos).mp hmul_dvd
  have hcop : b.Coprime (N / a) := Nat.coprime_div_gcd_div_gcd ha_pos
  have hbN : b ∣ N := hcop.dvd_of_dvd_mul_left hb_dvd
  exact ⟨a, b, haN, hbN, hcop.gcd_eq_one, hxab⟩

private def coprimeAux : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => a == 1
  | _ + 1, a, 0 => a == 1
  | fuel + 1, a, b + 1 => coprimeAux fuel (b + 1) (a % (b + 1))

private lemma coprimeAux_eq_true_iff (fuel a b : ℕ) (hfuel : b ≤ fuel) :
    coprimeAux fuel a b = true ↔ Nat.gcd a b = 1 := by
  induction fuel generalizing a b with
  | zero =>
    have hb : b = 0 := by omega
    subst hb
    simp [coprimeAux]
  | succ fuel ih =>
    cases b with
    | zero => simp [coprimeAux]
    | succ b =>
      simp only [coprimeAux]
      have hmod : a % (b + 1) ≤ fuel := by
        have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (by omega)
        omega
      rw [ih (b + 1) (a % (b + 1)) hmod]
      have hrec : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hrec]

private def prodRow (N a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs =>
    let x := a * b
    let m := N / a
    if coprimeAux m b m && 1 < x && x < N then x :: prodRow N a bs else prodRow N a bs

private lemma dvd_of_mem_prodRow {N a : ℕ} (ha : a ∣ N) (bs : List ℕ)
    (hbs : ∀ b ∈ bs, b ∣ N) {x : ℕ} (hx : x ∈ prodRow N a bs) :
    1 < x ∧ x < N ∧ x ∣ N ^ 2 := by
  induction bs with
  | nil => simp [prodRow] at hx
  | cons b bs ih =>
    simp only [prodRow] at hx
    have hb : b ∣ N := hbs b (by simp)
    have hbs' : ∀ r ∈ bs, r ∣ N := fun r hr ↦ hbs r (by simp [hr])
    split_ifs at hx with hcond
    · rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hcond.1.2, hcond.2, by rw [sq]; exact mul_dvd_mul ha hb⟩
      · exact ih hbs' hx'
    · exact ih hbs' hx

private lemma mem_prodRow {N a b : ℕ} (bs : List ℕ) (hb : b ∈ bs)
    (hcop : Nat.gcd b (N / a) = 1) (h1 : 1 < a * b) (hN : a * b < N) :
    a * b ∈ prodRow N a bs := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    simp only [prodRow]
    rcases List.mem_cons.mp hb with rfl | hcs
    · have hc : coprimeAux (N / a) b (N / a) = true :=
        (coprimeAux_eq_true_iff (N / a) b (N / a) le_rfl).mpr hcop
      have hcond : (coprimeAux (N / a) b (N / a) && 1 < a * b && a * b < N) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hc, h1⟩, hN⟩
      simp [hcond]
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hcs)
      · exact ih hcs

private def prodAll (N : ℕ) (ds : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    if a < N then prodRow N a ds ++ prodAll N ds as else prodAll N ds as

private lemma dvd_of_mem_prodAll {N : ℕ} (ds as : List ℕ)
    (hds : ∀ b ∈ ds, b ∣ N) (has : ∀ a ∈ as, a ∣ N) {x : ℕ}
    (hx : x ∈ prodAll N ds as) : 1 < x ∧ x < N ∧ x ∣ N ^ 2 := by
  induction as with
  | nil => simp [prodAll] at hx
  | cons a as ih =>
    simp only [prodAll] at hx
    have ha : a ∣ N := has a (by simp)
    have has' : ∀ r ∈ as, r ∣ N := fun r hr ↦ has r (by simp [hr])
    split_ifs at hx
    · rcases List.mem_append.mp hx with hx1 | hx2
      · exact dvd_of_mem_prodRow ha ds hds hx1
      · exact ih has' hx2
    · exact ih has' hx

private lemma mem_prodAll {N a b : ℕ} (ds as : List ℕ) (ha : a ∈ as) (hb : b ∈ ds)
    (haN : a < N) (hcop : Nat.gcd b (N / a) = 1) (h1 : 1 < a * b) (hN : a * b < N) :
    a * b ∈ prodAll N ds as := by
  induction as with
  | nil => simp at ha
  | cons c cs ih =>
    simp only [prodAll]
    rcases List.mem_cons.mp ha with rfl | hcs
    · simp only [haN, ↓reduceIte, List.mem_append]
      exact Or.inl (mem_prodRow ds hb hcop h1 hN)
    · split_ifs
      · exact List.mem_append.mpr (Or.inr (ih hcs))
      · exact ih hcs

private def sqDivs (N : ℕ) : List ℕ :=
  let ds := collectDivs N (isqrt N)
  prodAll N ds ds

private lemma dvd_of_mem_sqDivs {N x : ℕ} (hx : x ∈ sqDivs N) :
    1 < x ∧ x < N ∧ x ∣ N ^ 2 :=
  dvd_of_mem_prodAll _ _ (fun _ h ↦ dvd_of_mem_collectDivs h)
    (fun _ h ↦ dvd_of_mem_collectDivs h) hx

private lemma mem_sqDivs_of_dvd {N x : ℕ} (hN : 1 ≤ N) (hx1 : 1 < x) (hxN : x < N)
    (hx : x ∣ N ^ 2) : x ∈ sqDivs N := by
  obtain ⟨a, b, haN, hbN, hcop, rfl⟩ := exists_mul_dvd_of_dvd_sq hN hx
  have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos hbN hN
  have haN_lt : a < N := by nlinarith
  exact mem_prodAll _ _ (mem_collectDivs_of_dvd hN haN) (mem_collectDivs_of_dvd hN hbN)
    haN_lt hcop hx1 hxN

private lemma sq_mod16 (w : ℕ) :
    w ^ 2 % 16 = 0 ∨ w ^ 2 % 16 = 1 ∨ w ^ 2 % 16 = 4 ∨ w ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have h : w % 16 < 16 := Nat.mod_lt w (by decide)
  interval_cases (w % 16) <;> decide

private lemma sq_mod5 (w : ℕ) :
    w ^ 2 % 5 = 0 ∨ w ^ 2 % 5 = 1 ∨ w ^ 2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have h : w % 5 < 5 := Nat.mod_lt w (by decide)
  interval_cases (w % 5) <;> decide

private lemma sq_mod7 (w : ℕ) :
    w ^ 2 % 7 = 0 ∨ w ^ 2 % 7 = 1 ∨ w ^ 2 % 7 = 2 ∨ w ^ 2 % 7 = 4 := by
  rw [Nat.pow_mod]
  have h : w % 7 < 7 := Nat.mod_lt w (by decide)
  interval_cases (w % 7) <;> decide

private def isSqResidue (disc : ℕ) : Bool :=
  let r16 := disc % 16
  let r5 := disc % 5
  let r7 := disc % 7
  (r16 == 0 || r16 == 1 || r16 == 4 || r16 == 9) &&
    (r5 == 0 || r5 == 1 || r5 == 4) &&
    (r7 == 0 || r7 == 1 || r7 == 2 || r7 == 4)

private lemma isSqResidue_sq (w : ℕ) : isSqResidue (w ^ 2) = true := by
  simp only [isSqResidue, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases sq_mod16 w with h | h | h | h <;> simp [h]
  · rcases sq_mod5 w with h | h | h <;> simp [h]
  · rcases sq_mod7 w with h | h | h | h <;> simp [h]

/-- Sound and complete boolean decision procedure for $N \in \mathcal{S}$. -/
def isDeltaSquareBool (N : ℕ) : Bool :=
  if N ≤ 1 then false
  else
    let n := N ^ 2
    let ds := sqDivs N
    ds.any fun x ↦
      let dx := n / x - x
      ds.any fun y ↦
        if x < y && y < 2 * x then
          let dy := n / y - y
          if dy < dx then
            let h := dx - dy
            let disc := h ^ 2 + 4 * n
            if isSqResidue disc then
              let w := isqrt disc
              w * w == disc && y ≤ (w - h) / 2
            else false
          else false
        else false

/-- Soundness and completeness of `isDeltaSquareBool` for membership in $\mathcal{S}$. -/
theorem isDeltaSquareBool_eq_true_iff {N : ℕ} :
    isDeltaSquareBool N = true ↔ N ∈ deltaSquareSet := by
  rw [mem_deltaSquareSet_iff, hasDeltaProperty_iff_exists_isDeltaTriple]
  unfold isDeltaSquareBool
  split_ifs with hN1
  · constructor
    · intro h; simp at h
    · rintro ⟨h1, x, y, z, hdt⟩
      rw [isDeltaTriple_def] at hdt
      rcases hdt with ⟨hx, hxy, hyz, hz2, _⟩
      have : z < N := by nlinarith
      omega
  · have hN2 : 2 ≤ N := by omega
    have hN1' : 1 ≤ N := by omega
    dsimp only
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx_mem, hx_ok⟩
      obtain ⟨hx1, hxN, hx_dvd⟩ := dvd_of_mem_sqDivs hx_mem
      rw [List.any_eq_true] at hx_ok
      rcases hx_ok with ⟨y, hy_mem, hy_ok⟩
      obtain ⟨hy1, hyN, hy_dvd⟩ := dvd_of_mem_sqDivs hy_mem
      split_ifs at hy_ok with hxy_cond hdy_lt hres
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy_cond
      rcases hxy_cond with ⟨hxy, hy2x⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy_ok
      rcases hy_ok with ⟨hw_sq, hyz⟩
      let dx := N ^ 2 / x - x
      let dy := N ^ 2 / y - y
      let h := dx - dy
      let disc := h ^ 2 + 4 * N ^ 2
      let w := isqrt disc
      have hh1 : 1 ≤ h := Nat.sub_pos_of_lt hdy_lt
      have hwh : h < w := by
        by_contra hle
        push Not at hle
        have : w * w ≤ h * h := Nat.mul_le_mul hle hle
        have : N ^ 2 = 0 := by nlinarith
        nlinarith
      have hw_lt : w < h + 2 * N := by
        by_contra hle
        push Not at hle
        have : (h + 2 * N) * (h + 2 * N) ≤ w * w := Nat.mul_le_mul hle hle
        have hdisc : disc = h ^ 2 + 4 * N ^ 2 := rfl
        nlinarith
      have hw_mod : (w - h) % 2 = 0 ∧ (w + h) % 2 = 0 := by
        have hpar : (w * w) % 2 = (h ^ 2) % 2 := by
          rw [hw_sq]
          change (h ^ 2 + 4 * N ^ 2) % 2 = h ^ 2 % 2
          omega
        have hwh_mod : w % 2 = h % 2 := by
          have hw2 : (w * w) % 2 = (w % 2) ^ 2 % 2 := by
            rw [← sq]
            exact Nat.pow_mod w 2 2
          have hh2 : h ^ 2 % 2 = (h % 2) ^ 2 % 2 := Nat.pow_mod h 2 2
          rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1 <;>
            rcases Nat.mod_two_eq_zero_or_one h with hh0 | hh1 <;>
            simp_all
        omega
      let z := (w - h) / 2
      let c := (w + h) / 2
      have hz2w : 2 * z = w - h := by omega
      have hc2w : 2 * c = w + h := by omega
      have hzc : z * c = N ^ 2 := by
        have h4 : 4 * (z * c) = (2 * z) * (2 * c) := by ring
        rw [hz2w, hc2w, mul_comm (w - h) (w + h), ← Nat.sq_sub_sq, sq, hw_sq] at h4
        change 4 * (z * c) = h ^ 2 + 4 * N ^ 2 - h ^ 2 at h4
        omega
      have hzN : z < N := by omega
      have hz2 : z ^ 2 < N ^ 2 := Nat.pow_lt_pow_left hzN (by decide)
      have hz_dvd : z ∣ N ^ 2 := ⟨c, hzc.symm⟩
      have hz_pos : 0 < z := by omega
      have hnz : N ^ 2 / z = c := by rw [← hzc, Nat.mul_div_cancel_left c hz_pos]
      have hdz : N ^ 2 / z - z = h := by
        rw [hnz]
        omega
      refine ⟨hN1', x, y, z, ?_⟩
      rw [isDeltaTriple_def]
      exact ⟨hx1, hxy, hyz, hz2, hx_dvd, hy_dvd, hz_dvd, by omega⟩
    · rintro ⟨_, x, y, z, hdt⟩
      have h2xy := (lt_and_lt_two_mul_of_isDeltaTriple hdt).2
      rw [isDeltaTriple_def] at hdt
      rcases hdt with ⟨hx, hxy, hyz, hz2, hx_dvd, hy_dvd, hz_dvd, heq⟩
      have hzN : z < N := by
        by_contra hle
        push Not at hle
        have : N ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hle 2
        omega
      have hzq : z * (N ^ 2 / z) = N ^ 2 := Nat.mul_div_cancel' hz_dvd
      have hz_lt : z < N ^ 2 / z := by
        by_contra hle
        push Not at hle
        have hzm : z * (N ^ 2 / z) ≤ z * z := Nat.mul_le_mul_left z hle
        have hzn : z * z < N ^ 2 := by rw [← sq]; exact hz2
        omega
      refine ⟨x, mem_sqDivs_of_dvd hN1' hx (by omega) hx_dvd, ?_⟩
      rw [List.any_eq_true]
      refine ⟨y, mem_sqDivs_of_dvd hN1' (by omega) (by omega) hy_dvd, ?_⟩
      have hcond : (x < y && y < 2 * x) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hxy, h2xy⟩
      have hdy_lt : N ^ 2 / y - y < N ^ 2 / x - x := by omega
      simp only [hcond, hdy_lt, ↓reduceIte]
      let h := N ^ 2 / x - x - (N ^ 2 / y - y)
      let c := N ^ 2 / z
      have hh_eq : h = c - z := by omega
      have hw_eq : h ^ 2 + 4 * N ^ 2 = (z + c) ^ 2 := by
        have hZ : ((h : ℕ) : ℤ) = (c : ℤ) - z := by
          rw [hh_eq]
          exact Int.ofNat_sub hz_lt.le
        have hzcZ : (z : ℤ) * c = (N : ℤ) ^ 2 := by exact_mod_cast hzq
        have hZc : ((h ^ 2 + 4 * N ^ 2 : ℕ) : ℤ) = (((z + c) ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [hZ, ← hzcZ]
          ring
        exact_mod_cast hZc
      have hres : isSqResidue ((N ^ 2 / x - x - (N ^ 2 / y - y)) ^ 2 + 4 * N ^ 2) = true := by
        change isSqResidue (h ^ 2 + 4 * N ^ 2) = true
        rw [hw_eq]
        exact isSqResidue_sq (z + c)
      simp only [hres, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      have hsqrt : isqrt (h ^ 2 + 4 * N ^ 2) = z + c := by
        rw [hw_eq, isqrt_sq]
      refine ⟨?_, ?_⟩
      · rw [hsqrt, hw_eq, sq]
      · rw [hsqrt]
        have : z + c - h = 2 * z := by omega
        rw [this, Nat.mul_div_cancel_left z (by decide)]
        exact hyz

private lemma prime_of_lt_dvd {p : ℕ} (hp2 : 2 ≤ p)
    (hdvd : ∀ m ∈ List.range p, 2 ≤ m → p % m ≠ 0) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hm ↦ ?_⟩
  exact hdvd m (List.mem_range.mpr hmp) hm2 (Nat.mod_eq_zero_of_dvd hm)

private lemma prime_of_small {q : ℕ} (h : q ∈ [2, 3, 5, 7, 11, 13, 17]) : q.Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact prime_of_lt_dvd (by decide) (by decide)

private lemma prime_dvd_list_prod_mem {q : ℕ} (hq : q.Prime) :
    ∀ qs : List ℕ, (∀ r ∈ qs, r.Prime) → q ∣ qs.prod → q ∈ qs
  | [], _, hd => by
    simp only [List.prod_nil] at hd
    have hle := Nat.le_of_dvd (by decide) hd
    have h2 := hq.two_le
    omega
  | a :: as, hprimes, hd => by
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqas
    · have ha : a.Prime := hprimes a (by simp)
      rw [(Nat.prime_dvd_prime_iff_eq hq ha).mp hqa]
      simp
    · exact List.mem_cons_of_mem a
        (prime_dvd_list_prod_mem hq as (fun r hr ↦ hprimes r (by simp [hr])) hqas)

private lemma mem_minDeltaSquareSet_of_list {N : ℕ} (qs : List ℕ)
    (hN : isDeltaSquareBool N = true) (hprod : qs.prod = N)
    (hsmall : ∀ q ∈ qs, q ∈ [2, 3, 5, 7, 11, 13, 17])
    (hchecks : ∀ q ∈ qs, isDeltaSquareBool (N / q) = false) :
    N ∈ minDeltaSquareSet := by
  have hS : N ∈ deltaSquareSet := isDeltaSquareBool_eq_true_iff.mp hN
  refine (mem_minDeltaSquareSet_iff_prime_dvd hS).mpr fun q hq hqN hqS ↦ ?_
  rw [← hprod] at hqN
  have hq_mem : q ∈ qs :=
    prime_dvd_list_prod_mem hq qs (fun r hr ↦ prime_of_small (hsmall r hr)) hqN
  have hfalse := hchecks q hq_mem
  have htrue := isDeltaSquareBool_eq_true_iff.mpr hqS
  rw [htrue] at hfalse
  contradiction

private lemma mem_30 : 30 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [2, 3, 5] (by decide) (by decide) (by decide) (by decide)
private lemma mem_84 : 84 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [2, 2, 3, 7] (by decide) (by decide) (by decide) (by decide)
private lemma mem_140 : 140 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [2, 2, 5, 7] (by decide) (by decide) (by decide) (by decide)
private lemma mem_234 : 234 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [2, 3, 3, 13] (by decide) (by decide) (by decide) (by decide)
private lemma mem_315 : 315 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [3, 3, 5, 7] (by decide) (by decide) (by decide) (by decide)
private lemma mem_440 : 440 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [2, 2, 2, 5, 11] (by decide) (by decide) (by decide) (by decide)
private lemma mem_455 : 455 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [5, 7, 13] (by decide) (by decide) (by decide) (by decide)
private lemma mem_462 : 462 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [2, 3, 7, 11] (by decide) (by decide) (by decide) (by decide)
private lemma mem_585 : 585 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [3, 3, 5, 13] (by decide) (by decide) (by decide) (by decide)
private lemma mem_715 : 715 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [5, 11, 13] (by decide) (by decide) (by decide) (by decide)
private lemma mem_765 : 765 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [3, 3, 5, 17] (by decide) (by decide) (by decide) (by decide)
private lemma mem_819 : 819 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [3, 3, 7, 13] (by decide) (by decide) (by decide) (by decide)
private lemma mem_1155 : 1155 ∈ minDeltaSquareSet :=
  mem_minDeltaSquareSet_of_list [3, 5, 7, 11] (by decide) (by decide) (by decide) (by decide)

private def isListedMin (N : ℕ) : Bool :=
  N == 30 || N == 84 || N == 140 || N == 234 || N == 315 || N == 440 ||
    N == 455 || N == 462 || N == 585 || N == 715 || N == 765 || N == 819 || N == 1155

private def hasProperMinDiv (N : ℕ) : Bool :=
  (N % 30 == 0 && 30 < N) || (N % 84 == 0 && 84 < N) ||
    (N % 140 == 0 && 140 < N) || (N % 234 == 0 && 234 < N) ||
    (N % 315 == 0 && 315 < N) || (N % 440 == 0 && 440 < N) ||
    (N % 455 == 0 && 455 < N) || (N % 462 == 0 && 462 < N) ||
    (N % 585 == 0 && 585 < N) || (N % 715 == 0 && 715 < N) ||
    (N % 765 == 0 && 765 < N) || (N % 819 == 0 && 819 < N) ||
    (N % 1155 == 0 && 1155 < N)

private def checkNonMinPow2 (lo : ℕ) : ℕ → Bool
  | 0 => isListedMin lo || hasProperMinDiv lo || !isDeltaSquareBool lo
  | d + 1 => checkNonMinPow2 lo d && checkNonMinPow2 (lo + 2 ^ d) d

private lemma not_mem_minDeltaSquareSet_of_hasProperMinDiv {N : ℕ}
    (h : hasProperMinDiv N = true) : N ∉ minDeltaSquareSet := by
  intro hN
  rw [mem_minDeltaSquareSet_iff, isMinimalInS_def] at hN
  have hstep : ∀ M : ℕ, M ∈ minDeltaSquareSet → (N % M == 0 && M < N) = true → False := by
    intro M hM hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    have hMd : M ∣ N := Nat.dvd_of_mod_eq_zero hcond.1
    have hMS : M ∈ deltaSquareSet :=
      ((isMinimalInS_def M).mp (mem_minDeltaSquareSet_iff.mp hM)).1
    exact hN.2 M hMd hcond.2 hMS
  simp only [hasProperMinDiv, Bool.or_eq_true] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact hstep 30 mem_30 h
  · exact hstep 84 mem_84 h
  · exact hstep 140 mem_140 h
  · exact hstep 234 mem_234 h
  · exact hstep 315 mem_315 h
  · exact hstep 440 mem_440 h
  · exact hstep 455 mem_455 h
  · exact hstep 462 mem_462 h
  · exact hstep 585 mem_585 h
  · exact hstep 715 mem_715 h
  · exact hstep 765 mem_765 h
  · exact hstep 819 mem_819 h
  · exact hstep 1155 mem_1155 h

private lemma checkNonMinPow2_eq_true_imp {lo d N : ℕ}
    (h : checkNonMinPow2 lo d = true) (hlo : lo ≤ N) (hhi : N < lo + 2 ^ d) :
    isListedMin N = true ∨ N ∉ minDeltaSquareSet := by
  induction d generalizing lo with
  | zero =>
    have hEq : N = lo := by simp at hhi; omega
    subst hEq
    simp only [checkNonMinPow2, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (not_mem_minDeltaSquareSet_of_hasProperMinDiv h2)
    · right
      intro hN
      have hS : N ∈ deltaSquareSet :=
        ((isMinimalInS_def N).mp (mem_minDeltaSquareSet_iff.mp hN)).1
      have htrue := isDeltaSquareBool_eq_true_iff.mpr hS
      rw [htrue] at h3
      contradiction
  | succ d ih =>
    simp only [checkNonMinPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : N < lo + 2 ^ d
    · exact ih h.1 hlo hlt
    · exact ih h.2 (by omega) (by omega)

private lemma chunk_0 : checkNonMinPow2 0 7 = true := by decide
private lemma chunk_1 : checkNonMinPow2 128 6 = true := by decide
private lemma chunk_2 : checkNonMinPow2 192 6 = true := by decide
private lemma chunk_3 : checkNonMinPow2 256 6 = true := by decide
private lemma chunk_4 : checkNonMinPow2 320 6 = true := by decide
private lemma chunk_5 : checkNonMinPow2 384 6 = true := by decide
private lemma chunk_6 : checkNonMinPow2 448 6 = true := by decide
private lemma chunk_7 : checkNonMinPow2 512 6 = true := by decide
private lemma chunk_8 : checkNonMinPow2 576 6 = true := by decide
private lemma chunk_9 : checkNonMinPow2 640 6 = true := by decide
private lemma chunk_10 : checkNonMinPow2 704 6 = true := by decide
private lemma chunk_11 : checkNonMinPow2 768 6 = true := by decide
private lemma chunk_12 : checkNonMinPow2 832 6 = true := by decide
private lemma chunk_13 : checkNonMinPow2 896 6 = true := by decide
private lemma chunk_14 : checkNonMinPow2 960 6 = true := by decide
private lemma chunk_15 : checkNonMinPow2 1024 6 = true := by decide
private lemma chunk_16 : checkNonMinPow2 1088 6 = true := by decide
private lemma chunk_17 : checkNonMinPow2 1152 6 = true := by decide
private lemma chunk_18 : checkNonMinPow2 1216 6 = true := by decide
private lemma chunk_19 : checkNonMinPow2 1280 6 = true := by decide
private lemma chunk_20 : checkNonMinPow2 1344 6 = true := by decide
private lemma chunk_21 : checkNonMinPow2 1408 6 = true := by decide
private lemma chunk_22 : checkNonMinPow2 1472 5 = true := by decide

/-- `ex:min-S` (part 1): The elements of $\mathrm{Min}(\mathcal{S})$ below $1500$ are exactly
$\{30, 84, 140, 234, 315, 440, 455, 462, 585, 715, 765, 819, 1155\}$. -/
theorem minDeltaSquareSet_lt_1500 :
    {N : ℕ | N < 1500 ∧ N ∈ minDeltaSquareSet} =
      {30, 84, 140, 234, 315, 440, 455, 462, 585, 715, 765, 819, 1155} := by
  ext N
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hN_lt, hN_min⟩
    have hdisj : isListedMin N = true ∨ N ∉ minDeltaSquareSet :=
      if h : N < 128 then checkNonMinPow2_eq_true_imp chunk_0 (Nat.zero_le N) h
      else if h : N < 192 then checkNonMinPow2_eq_true_imp chunk_1 (by omega) h
      else if h : N < 256 then checkNonMinPow2_eq_true_imp chunk_2 (by omega) h
      else if h : N < 320 then checkNonMinPow2_eq_true_imp chunk_3 (by omega) h
      else if h : N < 384 then checkNonMinPow2_eq_true_imp chunk_4 (by omega) h
      else if h : N < 448 then checkNonMinPow2_eq_true_imp chunk_5 (by omega) h
      else if h : N < 512 then checkNonMinPow2_eq_true_imp chunk_6 (by omega) h
      else if h : N < 576 then checkNonMinPow2_eq_true_imp chunk_7 (by omega) h
      else if h : N < 640 then checkNonMinPow2_eq_true_imp chunk_8 (by omega) h
      else if h : N < 704 then checkNonMinPow2_eq_true_imp chunk_9 (by omega) h
      else if h : N < 768 then checkNonMinPow2_eq_true_imp chunk_10 (by omega) h
      else if h : N < 832 then checkNonMinPow2_eq_true_imp chunk_11 (by omega) h
      else if h : N < 896 then checkNonMinPow2_eq_true_imp chunk_12 (by omega) h
      else if h : N < 960 then checkNonMinPow2_eq_true_imp chunk_13 (by omega) h
      else if h : N < 1024 then checkNonMinPow2_eq_true_imp chunk_14 (by omega) h
      else if h : N < 1088 then checkNonMinPow2_eq_true_imp chunk_15 (by omega) h
      else if h : N < 1152 then checkNonMinPow2_eq_true_imp chunk_16 (by omega) h
      else if h : N < 1216 then checkNonMinPow2_eq_true_imp chunk_17 (by omega) h
      else if h : N < 1280 then checkNonMinPow2_eq_true_imp chunk_18 (by omega) h
      else if h : N < 1344 then checkNonMinPow2_eq_true_imp chunk_19 (by omega) h
      else if h : N < 1408 then checkNonMinPow2_eq_true_imp chunk_20 (by omega) h
      else if h : N < 1472 then checkNonMinPow2_eq_true_imp chunk_21 (by omega) h
      else checkNonMinPow2_eq_true_imp chunk_22 (by omega) (by omega)
    have hlist : isListedMin N = true := hdisj.resolve_right (fun h ↦ h hN_min)
    simp only [isListedMin, Bool.or_eq_true, beq_iff_eq] at hlist
    tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨by omega, mem_30⟩ | exact ⟨by omega, mem_84⟩ |
        exact ⟨by omega, mem_140⟩ | exact ⟨by omega, mem_234⟩ |
        exact ⟨by omega, mem_315⟩ | exact ⟨by omega, mem_440⟩ |
        exact ⟨by omega, mem_455⟩ | exact ⟨by omega, mem_462⟩ |
        exact ⟨by omega, mem_585⟩ | exact ⟨by omega, mem_715⟩ |
        exact ⟨by omega, mem_765⟩ | exact ⟨by omega, mem_819⟩ |
        exact ⟨by omega, mem_1155⟩

/-- `ex:min-S` (part 2): The two smallest $\Delta$-primitive squares are $30^2$ and $84^2$. -/
theorem smallest_two_deltaPrimitive_squares :
    IsDeltaPrimitive (30 ^ 2) ∧ IsDeltaPrimitive (84 ^ 2) ∧
      ∀ n : ℕ, IsSquare n → IsDeltaPrimitive n → n = 30 ^ 2 ∨ 84 ^ 2 ≤ n := by
  refine ⟨isDeltaPrimitive_sq_iff.mpr mem_30, isDeltaPrimitive_sq_iff.mpr mem_84, ?_⟩
  rintro n ⟨N, rfl⟩ hn
  rw [← sq] at hn ⊢
  have hN : N ∈ minDeltaSquareSet := isDeltaPrimitive_sq_iff.mp hn
  by_cases hlt : N < 84
  · have hmem : N ∈ ({N : ℕ | N < 1500 ∧ N ∈ minDeltaSquareSet} : Set ℕ) :=
      ⟨by omega, hN⟩
    rw [minDeltaSquareSet_lt_1500] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals omega
  · right
    exact Nat.pow_le_pow_left (by omega) 2

/-- `ex:min-S` (part 3): $n_1(13) = 585^2$ is the smallest square value $n_1(t)$ for $t \ge 2$. -/
theorem smallest_square_n1 :
    n1 13 = 585 ^ 2 ∧ IsSquare (n1 13) ∧
      ∀ t : ℕ, 2 ≤ t → IsSquare (n1 t) → 585 ^ 2 ≤ n1 t := by
  have h13 : n1 13 = 585 ^ 2 := by norm_num [n1_apply]
  refine ⟨h13, ⟨585, by rw [h13, sq]⟩, fun t ht hsq ↦ ?_⟩
  obtain ⟨k, hk_odd, hk⟩ := (isSquare_n1_iff ht).mp hsq
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by
      rcases hk_odd with ⟨m, rfl⟩
      omega
    subst hk1
    have hu1 : pellU 1 = 2 := by decide
    omega
  have ht13 : 13 ≤ t := by
    have hu3 : pellU 3 ≤ pellU k := pellU_strictMono.monotone hk3
    have hu3_eq : pellU 3 = 26 := by decide
    omega
  rw [← h13, n1_apply, n1_apply]
  have hle1 : 3 * 13 ^ 2 ≤ 3 * t ^ 2 := by nlinarith
  have hle2 : 4 * 13 ^ 2 - 1 ≤ 4 * t ^ 2 - 1 := by
    have : 4 * 13 ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    omega
  exact Nat.mul_le_mul hle1 hle2

/-- `rem:why-455`: $455$ is the least odd squarefree element of $\mathcal{S}$. -/
theorem least_odd_squarefree_in_deltaSquareSet :
    455 ∈ minDeltaSquareSet ∧ Odd 455 ∧ Squarefree 455 ∧
      ∀ N : ℕ, N ∈ deltaSquareSet → Odd N → Squarefree N → 455 ≤ N := by
  refine ⟨mem_455, ⟨227, by norm_num⟩, ?_, ?_⟩
  · intro x hx
    have h455 : x * x ≤ 455 := Nat.le_of_dvd (by decide) hx
    have hx_le : x ≤ 21 := by nlinarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hx_eq : x = 1 := by
      by_contra hne
      have hx2 : 2 ≤ x := by omega
      interval_cases x <;> exact absurd hx (by decide)
    subst hx_eq
    exact isUnit_one
  · intro N hN hodd hsq
    have hN1 : 1 ≤ N := (mem_deltaSquareSet_iff.mp hN).1
    obtain ⟨μ, hμ_min, hμN⟩ := exists_minDeltaSquareSet_dvd hN
    have hμ_le : μ ≤ N := Nat.le_of_dvd hN1 hμN
    by_contra hlt
    have hμ_lt : μ < 455 := by omega
    have hmem : μ ∈ ({M : ℕ | M < 1500 ∧ M ∈ minDeltaSquareSet} : Set ℕ) :=
      ⟨by omega, hμ_min⟩
    rw [minDeltaSquareSet_lt_1500] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hμ_odd : Odd μ := hodd.of_dvd_nat hμN
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.not_even_iff_odd.mpr hμ_odd ⟨15, by norm_num⟩
    · exact Nat.not_even_iff_odd.mpr hμ_odd ⟨42, by norm_num⟩
    · exact Nat.not_even_iff_odd.mpr hμ_odd ⟨70, by norm_num⟩
    · exact Nat.not_even_iff_odd.mpr hμ_odd ⟨117, by norm_num⟩
    · have h9 : 3 * 3 ∣ N := dvd_trans ⟨35, by norm_num⟩ hμN
      exact absurd (hsq 3 h9) (by decide)
    · exact Nat.not_even_iff_odd.mpr hμ_odd ⟨220, by norm_num⟩
    all_goals omega

/-! ### The infinitude criterion (`thm:criterion`) -/

/-- `thm:criterion` (finite form): If $A$ is a finite subset of $\mathcal{S}$ whose distinct
elements have $\gcd(a, b) \notin \mathcal{S}$, then $\mathrm{Min}(\mathcal{S})$ contains a
subset $B$ with $|A| \le |B|$. -/
theorem card_le_minDeltaSquareSet_of_pairwise_gcd_not_mem {A : Finset ℕ}
    (hA : ↑A ⊆ deltaSquareSet)
    (hgcd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.gcd a b ∉ deltaSquareSet) :
    ∃ B : Finset ℕ, ↑B ⊆ minDeltaSquareSet ∧ A.card ≤ B.card := by
  classical
  let μFn : ℕ → ℕ := fun a ↦
    if ha : a ∈ deltaSquareSet then (exists_minDeltaSquareSet_dvd ha).choose else 0
  refine ⟨A.image μFn, ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_image] at hb
    rcases hb with ⟨a, haA, rfl⟩
    have haS : a ∈ deltaSquareSet := hA haA
    simp only [μFn]
    rw [dite_eq_left haS]
    exact (exists_minDeltaSquareSet_dvd haS).choose_spec.1
  · have hinj : Set.InjOn μFn (↑A : Set ℕ) := by
      intro a ha b hb heq
      by_contra hab
      have haS : a ∈ deltaSquareSet := hA ha
      have hbS : b ∈ deltaSquareSet := hA hb
      have hμa : μFn a ∈ minDeltaSquareSet ∧ μFn a ∣ a := by
        simp only [μFn]
        rw [dite_eq_left haS]
        exact (exists_minDeltaSquareSet_dvd haS).choose_spec
      have hμb : μFn b ∈ minDeltaSquareSet ∧ μFn b ∣ b := by
        simp only [μFn]
        rw [dite_eq_left hbS]
        exact (exists_minDeltaSquareSet_dvd hbS).choose_spec
      have hμS : μFn a ∈ deltaSquareSet :=
        ((isMinimalInS_def _).mp (mem_minDeltaSquareSet_iff.mp hμa.1)).1
      have hμ_dvd : μFn a ∣ Nat.gcd a b := Nat.dvd_gcd hμa.2 (heq ▸ hμb.2)
      have ha1 : 1 ≤ a := (mem_deltaSquareSet_iff.mp haS).1
      have hgcd_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
      exact hgcd a ha b hb hab (deltaSquareSet_dvd hμS hgcd_pos hμ_dvd)
    rw [Finset.card_image_of_injOn hinj]

/-- `thm:criterion` (infinite form): If $A \subseteq \mathcal{S}$ is infinite and
$\gcd(a, b) \notin \mathcal{S}$ for all distinct $a, b \in A$, then $\mathrm{Min}(\mathcal{S})$
is infinite. -/
theorem infinite_minDeltaSquareSet_of_infinite {A : Set ℕ} (hA : A ⊆ deltaSquareSet)
    (hinf : A.Infinite)
    (hgcd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.gcd a b ∉ deltaSquareSet) :
    minDeltaSquareSet.Infinite := by
  classical
  let μFn : ℕ → ℕ := fun a ↦
    if ha : a ∈ deltaSquareSet then (exists_minDeltaSquareSet_dvd ha).choose else 0
  have hsub : μFn '' A ⊆ minDeltaSquareSet := by
    rintro b ⟨a, haA, rfl⟩
    have haS : a ∈ deltaSquareSet := hA haA
    simp only [μFn]
    rw [dite_eq_left haS]
    exact (exists_minDeltaSquareSet_dvd haS).choose_spec.1
  have hinj : Set.InjOn μFn A := by
    intro a ha b hb heq
    by_contra hab
    have haS : a ∈ deltaSquareSet := hA ha
    have hbS : b ∈ deltaSquareSet := hA hb
    have hμa : μFn a ∈ minDeltaSquareSet ∧ μFn a ∣ a := by
      simp only [μFn]
      rw [dite_eq_left haS]
      exact (exists_minDeltaSquareSet_dvd haS).choose_spec
    have hμb : μFn b ∈ minDeltaSquareSet ∧ μFn b ∣ b := by
      simp only [μFn]
      rw [dite_eq_left hbS]
      exact (exists_minDeltaSquareSet_dvd hbS).choose_spec
    have hμS : μFn a ∈ deltaSquareSet :=
      ((isMinimalInS_def _).mp (mem_minDeltaSquareSet_iff.mp hμa.1)).1
    have hμ_dvd : μFn a ∣ Nat.gcd a b := Nat.dvd_gcd hμa.2 (heq ▸ hμb.2)
    have ha1 : 1 ≤ a := (mem_deltaSquareSet_iff.mp haS).1
    have hgcd_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    exact hgcd a ha b hb hab (deltaSquareSet_dvd hμS hgcd_pos hμ_dvd)
  exact (hinf.image hinj).mono hsub

/-- `thm:criterion`: An infinite subset $A \subseteq \mathcal{S}$ with
$\gcd(a, b) \notin \mathcal{S}$ for distinct $a, b \in A$ implies
`DeltaPrimitiveSquaresConjecture`. -/
theorem deltaPrimitiveSquaresConjecture_of_criterion {A : Set ℕ} (hA : A ⊆ deltaSquareSet)
    (hinf : A.Infinite)
    (hgcd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.gcd a b ∉ deltaSquareSet) :
    DeltaPrimitiveSquaresConjecture :=
  deltaPrimitiveSquaresConjecture_iff_minDeltaSquareSet_infinite.mpr
    (infinite_minDeltaSquareSet_of_infinite hA hinf hgcd)

/-! ### The Pell family $N_k$ and its strong divisibility (`lem:Nk`, `lem:gcd-Nk`) -/

/-- $N_1 = 3$ (`sec:proof`, L327). -/
theorem pellN_one : pellN 1 = 3 := by decide

/-- $N_3 = 585$ (`sec:proof`, L327). -/
theorem pellN_three : pellN 3 = 585 := by decide

/-- $N_5 = 113487$ (`sec:proof`, L327). -/
theorem pellN_five : pellN 5 = 113487 := by decide

/-- $N_7 = 22015893$ (`sec:proof`, L327). -/
theorem pellN_seven : pellN 7 = 22015893 := by decide

private lemma two_mul_pellT_eq_pellU {k : ℕ} (hk : Odd k) : 2 * pellT k = pellU k := by
  have heven : Even (pellU k) := (pellU_even_iff_odd k).mpr hk
  rw [pellT_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)

/-- `lem:Nk` (1): For odd $k \ge 1$, $N_k^2 = n_1(t_k)$. -/
theorem pellN_sq_eq_n1 {k : ℕ} (hk : Odd k) : (pellN k) ^ 2 = n1 (pellT k) := by
  rw [pellN_def, n1_eq_sq_of_pellU (two_mul_pellT_eq_pellU hk)]

/-- `lem:Nk` (2): For odd $k \ge 1$, $4 N_k = 3 v_{2k}$. -/
theorem four_mul_pellN_eq {k : ℕ} (hk : Odd k) : 4 * pellN k = 3 * pellV (2 * k) := by
  rw [pellV_two_mul, ← two_mul_pellT_eq_pellU hk, pellN_def]
  ring

/-- `lem:Nk` (3): For odd $k \ge 3$, $N_k \in \mathcal{S}$. -/
theorem pellN_mem_deltaSquareSet {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    pellN k ∈ deltaSquareSet := by
  have hu3 : 26 ≤ pellU k := by
    have : pellU 3 = 26 := by decide
    rw [← this]
    exact pellU_strictMono.monotone hk3
  have ht13 : 13 ≤ pellT k := by
    have h2t := two_mul_pellT_eq_pellU hk
    omega
  have hv1 : 1 ≤ pellV k := pellV_pos (by omega)
  have hN1 : 1 ≤ pellN k := by
    rw [pellN_def]
    nlinarith
  have hdt := isDeltaTriple_n1 (show 2 ≤ pellT k by omega)
  have hdelta : HasDeltaProperty (n1 (pellT k)) := HasDeltaProperty.of_isDeltaTriple hdt
  rw [← pellN_sq_eq_n1 hk] at hdelta
  exact mem_deltaSquareSet_iff.mpr ⟨hN1, hdelta⟩

/-- Monotonicity of $N_k$ on odd indices (`thm:main`). -/
theorem pellN_strictMono_odd {j k : ℕ} (hj : Odd j) (hk : Odd k) (hjk : j < k) :
    pellN j < pellN k := by
  have hv : pellV (2 * j) < pellV (2 * k) := pellV_strictMono (by omega)
  have hj4 := four_mul_pellN_eq hj
  have hk4 := four_mul_pellN_eq hk
  omega

/-- `lem:gcd-Nk` (part 1): For all odd $m, k \ge 1$, $\gcd(N_m, N_k) = N_{\gcd(m, k)}$. -/
theorem gcd_pellN {m k : ℕ} (hm : Odd m) (hk : Odd k) :
    Nat.gcd (pellN m) (pellN k) = pellN (Nat.gcd m k) := by
  have hd : Odd (Nat.gcd m k) := hm.of_dvd_nat (Nat.gcd_dvd_left m k)
  have h4 : 4 * Nat.gcd (pellN m) (pellN k) = 4 * pellN (Nat.gcd m k) := by
    calc 4 * Nat.gcd (pellN m) (pellN k)
      _ = Nat.gcd (4 * pellN m) (4 * pellN k) := (Nat.gcd_mul_left 4 _ _).symm
      _ = Nat.gcd (3 * pellV (2 * m)) (3 * pellV (2 * k)) := by
          rw [four_mul_pellN_eq hm, four_mul_pellN_eq hk]
      _ = 3 * Nat.gcd (pellV (2 * m)) (pellV (2 * k)) := Nat.gcd_mul_left 3 _ _
      _ = 3 * pellV (Nat.gcd (2 * m) (2 * k)) := by rw [gcd_pellV]
      _ = 3 * pellV (2 * Nat.gcd m k) := by rw [Nat.gcd_mul_left]
      _ = 4 * pellN (Nat.gcd m k) := (four_mul_pellN_eq hd).symm
  omega

/-- `lem:gcd-Nk` (part 2): If $m, k \ge 1$ are odd and coprime, then $\gcd(N_m, N_k) = 3$. -/
theorem gcd_pellN_eq_three {m k : ℕ} (hm : Odd m) (hk : Odd k) (hcop : m.Coprime k) :
    Nat.gcd (pellN m) (pellN k) = 3 := by
  rw [gcd_pellN hm hk, hcop, pellN_one]

/-- `lem:gcd-Nk` (part 3): If $a, k \ge 1$ are odd and $a \mid k$, then $N_a \mid N_k$. -/
theorem pellN_dvd_pellN {a k : ℕ} (ha : Odd a) (hk : Odd k) (hdvd : a ∣ k) :
    pellN a ∣ pellN k := by
  have hgcd : Nat.gcd a k = a := Nat.gcd_eq_left hdvd
  rw [← hgcd, ← gcd_pellN ha hk]
  exact Nat.gcd_dvd_right _ _

/-! ### Proof of the conjecture and prime avoidance (`thm:main`, `thm:avoid`, `thm:intro-main`) -/

/-- `thm:main`: There are infinitely many $\Delta$-primitive squares. -/
theorem deltaPrimitiveSquaresConjecture_holds : DeltaPrimitiveSquaresConjecture := by
  let P : Set ℕ := {p : ℕ | p.Prime ∧ Odd p}
  let A : Set ℕ := pellN '' P
  have hP_inf : P.Infinite := by
    have hdiff : ({p : ℕ | p.Prime} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
    refine hdiff.mono fun p hp ↦ ?_
    rcases hp with ⟨hp_prime, hp2⟩
    refine ⟨hp_prime, ?_⟩
    exact hp_prime.odd_of_ne_two (by simpa using hp2)
  have hA_sub : A ⊆ deltaSquareSet := by
    rintro x ⟨p, ⟨hp_prime, hp_odd⟩, rfl⟩
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      by_contra hlt
      have : p = 2 := by omega
      subst this
      exact Nat.not_even_iff_odd.mpr hp_odd ⟨1, rfl⟩
    exact pellN_mem_deltaSquareSet hp_odd hp3
  have hP_inj : Set.InjOn pellN P := by
    intro p hp q hq hpq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pellN_strictMono_odd hp.2 hq.2 hlt).ne hpq
    · exact (pellN_strictMono_odd hq.2 hp.2 hgt).ne hpq.symm
  have hA_inf : A.Infinite := hP_inf.image hP_inj
  have h3 : 3 ∉ deltaSquareSet := by
    intro h
    have h9 : HasDeltaProperty 9 := by
      have := (mem_deltaSquareSet_iff.mp h).2
      simpa using this
    exact not_hasDeltaProperty_nine h9
  have hgcd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.gcd a b ∉ deltaSquareSet := by
    rintro a ⟨p, hp, rfl⟩ b ⟨q, hq, rfl⟩ hab
    have hpq_ne : p ≠ q := fun h ↦ hab (by rw [h])
    have hcop : p.Coprime q := (Nat.coprime_primes hp.1 hq.1).mpr hpq_ne
    rw [gcd_pellN_eq_three hp.2 hq.2 hcop]
    exact h3
  exact deltaPrimitiveSquaresConjecture_of_criterion hA_sub hA_inf hgcd

/-- For every odd $p$, $N_p$ is odd (`thm:avoid`). -/
theorem pellN_odd {p : ℕ} (hp : Odd p) : Odd (pellN p) := by
  have hpell := pellU_sq_sub_three_mul_pellV_sq p
  rw [← two_mul_pellT_eq_pellU hp] at hpell
  have hv_odd : Odd (pellV p) := by
    have hZ : 3 * (pellV p : ℤ) ^ 2 = 4 * (pellT p : ℤ) ^ 2 - 1 := by
      push_cast at hpell
      linarith
    have hmod : (pellV p : ℤ) ^ 2 % 2 = 1 := by omega
    rw [Nat.odd_iff]
    have hN : pellV p ^ 2 % 2 = 1 := by exact_mod_cast hmod
    rcases Nat.mod_two_eq_zero_or_one (pellV p) with hv0 | hv1
    · exfalso
      have : pellV p ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hv0]
      omega
    · exact hv1
  have ht_odd : Odd (pellT p) := by
    rcases hv_odd with ⟨m, hm⟩
    have hmZ : (pellV p : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    have hZ : 4 * (pellT p : ℤ) ^ 2 = 3 * (2 * (m : ℤ) + 1) ^ 2 + 1 := by
      push_cast at hpell
      rw [hmZ] at hpell
      linarith
    have hZ2 : (pellT p : ℤ) ^ 2 = 3 * (m : ℤ) * (m + 1) + 1 := by linarith
    have hm_even : (3 * (m : ℤ) * (m + 1)) % 2 = 0 := by
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h2 : 3 * ((q + q : ℕ) : ℤ) * ((q + q : ℕ) + 1 : ℤ) =
            2 * (3 * (q : ℤ) * (2 * q + 1)) := by
          push_cast
          ring
        rw [h2]
        omega
      · have h2 : 3 * ((2 * q + 1 : ℕ) : ℤ) * ((2 * q + 1 : ℕ) + 1 : ℤ) =
            2 * (3 * (2 * (q : ℤ) + 1) * (q + 1)) := by
          push_cast
          ring
        rw [h2]
        omega
    have ht2_mod : (pellT p : ℤ) ^ 2 % 2 = 1 := by omega
    rw [Nat.odd_iff]
    have hN : pellT p ^ 2 % 2 = 1 := by exact_mod_cast ht2_mod
    rcases Nat.mod_two_eq_zero_or_one (pellT p) with ht0 | ht1
    · exfalso
      have : pellT p ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, ht0]
      omega
    · exact ht1
  rw [pellN_def]
  exact ((show Odd 3 from ⟨1, rfl⟩).mul ht_odd).mul hv_odd

/-- For odd $p$ not divisible by $3$, $3$ divides $N_p$ exactly once (`thm:avoid`). -/
theorem three_dvd_pellN_not_nine {p : ℕ} (hp : Odd p) (hp3 : ¬ 3 ∣ p) :
    3 ∣ pellN p ∧ ¬ 9 ∣ pellN p := by
  refine ⟨⟨pellT p * pellV p, by rw [pellN_def]; ring⟩, ?_⟩
  have ht3 : ¬ 3 ∣ pellT p := by
    intro h3t
    have h3u : 3 ∣ pellU p := by
      rw [← two_mul_pellT_eq_pellU hp]
      exact dvd_mul_of_dvd_right h3t 2
    have hpell := pellU_sq_sub_three_mul_pellV_sq p
    have h3uZ : (3 : ℤ) ∣ pellU p := Int.natCast_dvd_natCast.mpr h3u
    have h3_one : (3 : ℤ) ∣ 1 := by
      rw [← hpell]
      exact dvd_sub (dvd_pow h3uZ two_ne_zero) (dvd_mul_right 3 _)
    omega
  have hv3 : ¬ 3 ∣ pellV p := by
    intro h3v
    have hcop : Nat.gcd p 3 = 1 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hp3 |>.symm
    have hgcd1 : Nat.gcd (pellV p) (pellV 3) = 1 := by
      rw [gcd_pellV, hcop]
      rfl
    have h3v3 : 3 ∣ pellV 3 := by decide
    have h3_dvd_1 : 3 ∣ 1 := by
      rw [← hgcd1]
      exact Nat.dvd_gcd h3v h3v3
    omega
  intro h9
  have h3_tv : 3 ∣ pellT p * pellV p := by
    rcases h9 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [pellN_def] at hq
    have hmul : 3 * (pellT p * pellV p) = 3 * (3 * q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  rcases Nat.prime_three.dvd_mul.mp h3_tv with h | h
  · exact ht3 h
  · exact hv3 h

/-- `thm:avoid` (part 1): If $p \ge 5$ is prime, $\mu \mid N_p$, and $\ell \neq 3$ is a prime
dividing $\mu$, then $\ell \equiv \pm 1 \pmod p$ and $\ell \ge 2p - 1$. -/
theorem prime_dvd_of_dvd_pellN_prime {p μ ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hμ : μ ∣ pellN p) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (hℓμ : ℓ ∣ μ) :
    (ℓ ≡ 1 [MOD p] ∨ ℓ ≡ p - 1 [MOD p]) ∧ 2 * p - 1 ≤ ℓ := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hℓN : ℓ ∣ pellN p := dvd_trans hℓμ hμ
  have hN_odd : Odd (pellN p) := pellN_odd hp_odd
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hN_odd (even_iff_two_dvd.mpr hℓN)
  have hℓ5 : 5 ≤ ℓ := by
    by_contra hlt
    have : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact absurd hℓ (by decide)
    · exact absurd hℓ (by decide)
    · exact hℓ2 rfl
    · exact hℓ3 rfl
    · exact absurd hℓ (by decide)
  have h4N : ℓ ∣ 3 * pellV (2 * p) := by
    rw [← four_mul_pellN_eq hp_odd]
    exact dvd_mul_of_dvd_right hℓN 4
  have hℓv : ℓ ∣ pellV (2 * p) :=
    (hℓ.dvd_mul.mp h4N).resolve_left fun h ↦ by
      have : ℓ ≤ 3 := Nat.le_of_dvd (by decide) h
      omega
  have hr_dvd : lucasRank 4 1 ℓ ∣ 2 * p :=
    (prime_dvd_pellV_iff_lucasRank_dvd hℓ hℓ5 (2 * p)).mp hℓv
  have hfact : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨hr2, hr_leg⟩ := @pellV_rank_dvd_sub_legendreSym ℓ hfact hℓ5
  have hr_ne2 : lucasRank 4 1 ℓ ≠ 2 := by
    intro hr_eq
    have hv2 : ℓ ∣ pellV 2 :=
      (prime_dvd_pellV_iff_lucasRank_dvd hℓ hℓ5 2).mpr (by rw [hr_eq])
    have hv2_eq : pellV 2 = 4 := by decide
    rw [hv2_eq] at hv2
    have : ℓ ≤ 4 := Nat.le_of_dvd (by decide) hv2
    omega
  have hp_dvd_r : p ∣ lucasRank 4 1 ℓ := by
    by_contra hnot
    have hcop : p.Coprime (lucasRank 4 1 ℓ) := hp.coprime_iff_not_dvd.mpr hnot
    have hr_dvd2 : lucasRank 4 1 ℓ ∣ 2 := hcop.symm.dvd_of_dvd_mul_right hr_dvd
    have : lucasRank 4 1 ℓ ≤ 2 := Nat.le_of_dvd (by decide) hr_dvd2
    omega
  have hp_dvd_leg : p ∣ ((ℓ : ℤ) - legendreSym ℓ 3).natAbs := dvd_trans hp_dvd_r hr_leg
  have hpZ_dvd : (p : ℤ) ∣ (ℓ : ℤ) - legendreSym ℓ 3 :=
    Int.natCast_dvd.mpr hp_dvd_leg
  have h3z_ne0 : ((3 : ℤ) : ZMod ℓ) ≠ 0 := by
    intro h3z
    have : (ℓ : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 ℓ).mp h3z
    have : ℓ ∣ 3 := Int.natCast_dvd_natCast.mp this
    have : ℓ ≤ 3 := Nat.le_of_dvd (by decide) this
    omega
  rcases legendreSym.eq_one_or_neg_one ℓ h3z_ne0 with h1 | hm1
  · refine ⟨Or.inl ?_, ?_⟩
    · have hp_dvd_sub : p ∣ ℓ - 1 := by
        have : (p : ℤ) ∣ ((ℓ - 1 : ℕ) : ℤ) := by
          rw [Int.ofNat_sub (by omega : 1 ≤ ℓ)]
          simpa [h1] using hpZ_dvd
        exact Int.natCast_dvd_natCast.mp this
      exact (Nat.modEq_iff_dvd' (by omega)).mpr hp_dvd_sub |>.symm
    · have hp_dvd_sub : p ∣ ℓ - 1 := by
        have : (p : ℤ) ∣ ((ℓ - 1 : ℕ) : ℤ) := by
          rw [Int.ofNat_sub (by omega : 1 ≤ ℓ)]
          simpa [h1] using hpZ_dvd
        exact Int.natCast_dvd_natCast.mp this
      rcases hp_dvd_sub with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        intro h
        rw [h, mul_zero] at hk
        omega
      have hk1 : k ≠ 1 := by
        intro h
        rw [h, mul_one] at hk
        have hℓ_eq : ℓ = p + 1 := by omega
        have heven : Even ℓ := by
          rw [hℓ_eq]
          exact hp_odd.add_one
        exact Nat.not_even_iff_odd.mpr (hℓ.odd_of_ne_two hℓ2) heven
      have hk2 : 2 ≤ k := by omega
      have : 2 * p ≤ ℓ - 1 := by nlinarith
      omega
  · refine ⟨Or.inr ?_, ?_⟩
    · have hp_dvd_add : p ∣ ℓ + 1 := by
        have : (p : ℤ) ∣ ((ℓ + 1 : ℕ) : ℤ) := by
          push_cast
          simpa [hm1, sub_neg_eq_add] using hpZ_dvd
        exact Int.natCast_dvd_natCast.mp this
      rcases hp_dvd_add with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra hlt
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      rw [Nat.ModEq]
      have hℓ_eq : ℓ = (k - 1) * p + (p - 1) := by
        have : p * k = (k - 1) * p + p := by
          calc p * k = k * p := mul_comm p k
            _ = (k - 1 + 1) * p := by rw [Nat.sub_add_cancel hk1]
            _ = (k - 1) * p + p := by ring
        omega
      rw [hℓ_eq, Nat.add_comm, Nat.add_mul_mod_self_right]
    · have hp_dvd_add : p ∣ ℓ + 1 := by
        have : (p : ℤ) ∣ ((ℓ + 1 : ℕ) : ℤ) := by
          push_cast
          simpa [hm1, sub_neg_eq_add] using hpZ_dvd
        exact Int.natCast_dvd_natCast.mp this
      rcases hp_dvd_add with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        intro h
        rw [h, mul_zero] at hk
        omega
      have hk1 : k ≠ 1 := by
        intro h
        rw [h, mul_one] at hk
        have hℓ_eq : ℓ = p - 1 := by omega
        have heven : Even ℓ := by
          rcases hp_odd with ⟨q, hq⟩
          exact ⟨q, by omega⟩
        exact Nat.not_even_iff_odd.mpr (hℓ.odd_of_ne_two hℓ2) heven
      have hk2 : 2 ≤ k := by omega
      have : 2 * p ≤ ℓ + 1 := by nlinarith
      omega

/-- `thm:avoid` (part 2) & `thm:intro-main`: There are infinitely many $\Delta$-primitive squares,
and for every finite set $S$ of primes there are infinitely many $\Delta$-primitive squares
$\mu^2$ such that no prime factor of $\mu$ other than $3$ lies in $S$. -/
theorem infinite_deltaPrimitive_squares_avoiding (S : Finset ℕ) :
    DeltaPrimitiveSquaresConjecture ∧
      Set.Infinite {n : ℕ | ∃ μ : ℕ, IsSquare n ∧ n = μ ^ 2 ∧ IsDeltaPrimitive n ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∣ μ → ℓ ∉ S} := by
  refine ⟨deltaPrimitiveSquaresConjecture_holds, ?_⟩
  classical
  let M := S.sup id + 1
  let B := max 5 M
  let P : Set ℕ := {p : ℕ | p.Prime ∧ B ≤ p}
  have hP_inf : P.Infinite := by
    have hdiff : ({p : ℕ | p.Prime} \ {p : ℕ | p < B}).Infinite :=
      Nat.infinite_setOfPred_prime.sdiff (Set.finite_lt_nat B)
    refine hdiff.mono fun p hp ↦ ?_
    rcases hp with ⟨hp_prime, hnot⟩
    exact ⟨hp_prime, by simpa using hnot⟩
  let μFn : ℕ → ℕ := fun p ↦
    if hp : pellN p ∈ deltaSquareSet then (exists_minDeltaSquareSet_dvd hp).choose else 0
  let sqFn : ℕ → ℕ := fun p ↦ (μFn p) ^ 2
  have hsub : sqFn '' P ⊆
      {n : ℕ | ∃ μ : ℕ, IsSquare n ∧ n = μ ^ 2 ∧ IsDeltaPrimitive n ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∣ μ → ℓ ∉ S} := by
    rintro n ⟨p, ⟨hp_prime, hpB⟩, rfl⟩
    have hp5 : 5 ≤ p := le_trans (le_max_left 5 M) hpB
    have hpM : M ≤ p := le_trans (le_max_right 5 M) hpB
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    have hp_mem : pellN p ∈ deltaSquareSet := pellN_mem_deltaSquareSet hp_odd (by omega)
    have hμ_spec : μFn p ∈ minDeltaSquareSet ∧ μFn p ∣ pellN p := by
      simp only [μFn]
      rw [dite_eq_left hp_mem]
      exact (exists_minDeltaSquareSet_dvd hp_mem).choose_spec
    refine ⟨μFn p, ⟨μFn p, sq _⟩, rfl, isDeltaPrimitive_sq_iff.mpr hμ_spec.1, ?_⟩
    intro ℓ hℓ hℓ3 hℓμ hℓS
    have h2p : 2 * p - 1 ≤ ℓ :=
      (prime_dvd_of_dvd_pellN_prime hp_prime hp5 hμ_spec.2 hℓ hℓ3 hℓμ).2
    have hℓ_le : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓS
    omega
  have hinj : Set.InjOn sqFn P := by
    intro p ⟨hp_prime, hpB⟩ q ⟨hq_prime, hqB⟩ hpq
    by_contra hne
    have hp5 : 5 ≤ p := le_trans (le_max_left 5 M) hpB
    have hq5 : 5 ≤ q := le_trans (le_max_left 5 M) hqB
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
    have hp_mem : pellN p ∈ deltaSquareSet := pellN_mem_deltaSquareSet hp_odd (by omega)
    have hq_mem : pellN q ∈ deltaSquareSet := pellN_mem_deltaSquareSet hq_odd (by omega)
    have hμp : μFn p ∈ minDeltaSquareSet ∧ μFn p ∣ pellN p := by
      simp only [μFn]
      rw [dite_eq_left hp_mem]
      exact (exists_minDeltaSquareSet_dvd hp_mem).choose_spec
    have hμq : μFn q ∈ minDeltaSquareSet ∧ μFn q ∣ pellN q := by
      simp only [μFn]
      rw [dite_eq_left hq_mem]
      exact (exists_minDeltaSquareSet_dvd hq_mem).choose_spec
    have hμ_eq : μFn p = μFn q := by
      change (μFn p) ^ 2 = (μFn q) ^ 2 at hpq
      nlinarith
    have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hne
    have hgcd3 : Nat.gcd (pellN p) (pellN q) = 3 := gcd_pellN_eq_three hp_odd hq_odd hcop
    have hμ_dvd3 : μFn p ∣ 3 := by
      rw [← hgcd3]
      exact Nat.dvd_gcd hμp.2 (hμ_eq ▸ hμq.2)
    have hμS : μFn p ∈ deltaSquareSet :=
      ((isMinimalInS_def _).mp (mem_minDeltaSquareSet_iff.mp hμp.1)).1
    have h3S : 3 ∈ deltaSquareSet := deltaSquareSet_dvd hμS (by decide) hμ_dvd3
    have h9 : HasDeltaProperty 9 := by
      have := (mem_deltaSquareSet_iff.mp h3S).2
      simpa using this
    exact not_hasDeltaProperty_nine h9
  exact (hP_inf.image hinj).mono hsub

/-! ### Composite indices are never minimal (`obs:not-identified`) -/

/-- `obs:not-identified` (part 1): If $a, k$ are odd with $3 \le a < k$ and $a \mid k$, then
$N_k \notin \mathrm{Min}(\mathcal{S})$. -/
theorem not_mem_minDeltaSquareSet_pellN_of_dvd {a k : ℕ} (ha : Odd a) (hk : Odd k)
    (ha3 : 3 ≤ a) (hak : a < k) (hdvd : a ∣ k) : pellN k ∉ minDeltaSquareSet := by
  intro hk_min
  rw [mem_minDeltaSquareSet_iff, isMinimalInS_def] at hk_min
  exact hk_min.2 (pellN a) (pellN_dvd_pellN ha hk hdvd)
    (pellN_strictMono_odd ha hk hak) (pellN_mem_deltaSquareSet ha ha3)

/-- `obs:not-identified` (part 2): $N_3 = 585$ divides $N_9 = 4\,270\,969\,755$, so
$N_9 \notin \mathrm{Min}(\mathcal{S})$. -/
theorem pellN_nine_not_minimal :
    pellN 3 = 585 ∧ pellN 9 = 4270969755 ∧ 585 ∣ 4270969755 ∧
      pellN 9 ∉ minDeltaSquareSet := by
  refine ⟨pellN_three, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact not_mem_minDeltaSquareSet_pellN_of_dvd
      ⟨1, rfl⟩ ⟨4, rfl⟩ le_rfl (by decide) (by decide)

end Papers.arxiv_2611_11574
