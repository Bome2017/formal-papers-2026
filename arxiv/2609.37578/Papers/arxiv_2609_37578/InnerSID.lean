module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.InnerPID
public import Papers.arxiv_2609_37578.SIDCodeBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Inner SID Syndrome

Formalizes Section 4.1 (A Polynomial-Time Inner SID Syndrome) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `sidPrime`, `sidPrime_prime`, `le_sidPrime`, `sidPrime_le_of_prime`, `sidPrime_lt_two_mul`:
  the smallest prime $p \ge n + 1$ and its Bertrand bound $p < 2(n + 1)$.
- `sidIota`, `sidIota_injective`: canonical 1-indexed injection
  $\iota : \mathrm{Fin}\,N \to \mathbb{F}_p$.
- `powerSumSyndrome`, `canonical_hamming_partition`, `card_powerSumSyndrome_codomain`:
  the power-sum Hamming syndrome $J_{N,d}$ (`eq:sid-power-sum-index`) and its Vandermonde
  minimum-Hamming-distance guarantee (`lem:canonical-hamming-partition`).
- `appendSentinel`, `cycShift`, `cyclicSucc`, `cyclicSucc_appendSentinel_injective`,
  `hammingDist_cyclicSucc_onePointTransloc_le_three`,
  `hammingDist_cyclicSucc_le_three_mul_ulamDist`: sentinel extension $\bar\pi$, cyclic-successor
  permutation $f(\bar\pi)$ (`eq:sid-successor-map`), injectivity on sentinel-terminated
  permutations, and Hamming-vs-Ulam distortion bound
  $d_{\mathrm H}(f(\bar\pi), f(\bar\sigma)) \le 3 d_{\mathrm U}(\pi, \sigma)$
  (`eq:sid-successor-distance`).
- `innerSIDSyndrome`, `innerSIDSpaceCard`, `card_innerSIDSyndrome_codomain`,
  `innerSIDSyndrome_fiber_isSIDCode`, `innerSIDSpaceCard_lt`, `card_sidParents_le_pow`,
  `innerSIDDecode`, `innerSIDDecode_eq_some_of_mem_le`, `innerSIDDecode_eq_some`: inner SID
  syndrome $\kappa_{n,t}^{\mathrm{SID}}$ (`eq:inner-sid-syndrome`), ambient space cardinality
  $M_{n,t}^{\mathrm{SID}} < 2^{3t-1}(n+1)^{3t-1}$ (`eq:inner-sid-range`), $t$-SID correction of
  every fiber, parent-list bound, and explicit parent-enumeration decoder
  (`thm:inner-sid-syndrome`).

## Source correspondence

- `main_paper/sid.tex` (`eq:sid-power-sum-index`, `lem:canonical-hamming-partition`,
  `eq:sid-successor-map`, `eq:sid-successor-distance`, `eq:inner-sid-syndrome`,
  `thm:inner-sid-syndrome`, `eq:inner-sid-range`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Prime Field and Canonical Injection -/

/-- Smallest prime $p \ge n + 1$ for the inner SID syndrome over $\mathbb{F}_p$. -/
def sidPrime (n : ℕ) : ℕ :=
  nextPrimeGt n

lemma sidPrime_def (n : ℕ) : sidPrime n = nextPrimeGt n := by rfl

/-- `sidPrime n` is prime. -/
theorem sidPrime_prime (n : ℕ) : (sidPrime n).Prime :=
  nextPrimeGt_prime n

instance instNeZeroSidPrime (n : ℕ) : NeZero (sidPrime n) :=
  ⟨(sidPrime_prime n).ne_zero⟩

/-- `sidPrime n` satisfies $n + 1 \le p$. -/
theorem le_sidPrime (n : ℕ) : n + 1 ≤ sidPrime n :=
  lt_nextPrimeGt n

/-- Minimality of `sidPrime n` among primes $p \ge n + 1$. -/
theorem sidPrime_le_of_prime {n p : ℕ} (hp : p.Prime) (hn : n + 1 ≤ p) : sidPrime n ≤ p :=
  nextPrimeGt_le_of_prime hn hp

/-- Bertrand upper bound: for $n \ge 1$, the smallest prime $p \ge n + 1$ satisfies
$p < 2(n + 1)$. -/
theorem sidPrime_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : sidPrime n < 2 * (n + 1) := by
  by_cases h2 : 2 ≤ n
  · have hlt := nextPrimeGt_lt_two_mul h2
    rw [sidPrime_def]
    omega
  · have hn1 : n = 1 := by omega
    subst hn1
    have hle : sidPrime 1 ≤ 2 := sidPrime_le_of_prime Nat.prime_two (by decide)
    omega

/-- Canonical 1-indexed injection $\iota : \mathrm{Fin}\,N \to \mathbb{F}_p$ given by
$\iota(a) = (a + 1) \bmod p$, sending $N - 1$ to $0$ when $N = p$. -/
def sidIota (N p : ℕ) (a : Fin N) : ZMod p :=
  ((a.val + 1 : ℕ) : ZMod p)

lemma sidIota_def (N p : ℕ) (a : Fin N) : sidIota N p a = ((a.val + 1 : ℕ) : ZMod p) := by rfl

@[simp]
lemma sidIota_apply (N p : ℕ) (a : Fin N) : sidIota N p a = ((a.val + 1 : ℕ) : ZMod p) := by rfl

/-- For $N \le p$, the canonical map $\iota : \mathrm{Fin}\,N \to \mathbb{Z}_p$ is injective
(identifying the element $p$ with $0$ when $N = p$). -/
theorem sidIota_injective {N p : ℕ} (hp : N ≤ p) : Function.Injective (sidIota N p) := by
  intro a b hab
  rw [sidIota_def, sidIota_def, ZMod.natCast_eq_natCast_iff'] at hab
  have ha : a.val + 1 ≤ p := by omega
  have hb : b.val + 1 ≤ p := by omega
  have hmod : ∀ x : ℕ, 1 ≤ x → x ≤ p → (x % p = 0 ↔ x = p) := fun x hx1 hxp ↦ by
    constructor
    · intro h0
      rcases lt_or_eq_of_le hxp with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      · exact heq
    · rintro rfl; exact Nat.mod_self x
  rcases lt_or_eq_of_le ha with ha_lt | ha_eq <;> rcases lt_or_eq_of_le hb with hb_lt | hb_eq
  · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab
    exact Fin.ext (by omega)
  · rw [hb_eq, Nat.mod_self] at hab
    have := (hmod (a.val + 1) (by omega) ha).mp hab
    omega
  · rw [ha_eq, Nat.mod_self] at hab
    have := (hmod (b.val + 1) (by omega) hb).mp hab.symm
    omega
  · exact Fin.ext (by omega)

/-! ### 2. Power-Sum Hamming Syndrome (`eq:sid-power-sum-index`) -/

/-- Power-sum Hamming syndrome with $m$ weighted moments over $\mathbb{F}_p$:
for $m = d - 2$, this is
$J_{N,d}(\rho) = \bigl(\sum_{i=1}^N \iota(i)^k \iota(\rho_i)\bigr)_{k=1}^{d-2}$
in $\mathbb{F}_p^{d-2}$ (`eq:sid-power-sum-index`). -/
def powerSumSyndrome (N p m : ℕ) (ρ : Equiv.Perm (Fin N)) : Fin m → ZMod p :=
  fun k ↦ ∑ i : Fin N, (sidIota N p i) ^ (k.val + 1) * sidIota N p (ρ i)

lemma powerSumSyndrome_def (N p m : ℕ) (ρ : Equiv.Perm (Fin N)) :
    powerSumSyndrome N p m ρ =
      fun k ↦ ∑ i : Fin N, (sidIota N p i) ^ (k.val + 1) * sidIota N p (ρ i) := by rfl

@[simp]
lemma powerSumSyndrome_apply (N p m : ℕ) (ρ : Equiv.Perm (Fin N)) (k : Fin m) :
    powerSumSyndrome N p m ρ k =
      ∑ i : Fin N, (sidIota N p i) ^ (k.val + 1) * sidIota N p (ρ i) := by rfl

/-- Cardinality of the power-sum syndrome codomain $\mathbb{F}_p^m$ is $p^m$. -/
theorem card_powerSumSyndrome_codomain (p m : ℕ) [NeZero p] :
    Fintype.card (Fin m → ZMod p) = p ^ m := by
  simp [ZMod.card]

/-- **Canonical Hamming Partition** (`lem:canonical-hamming-partition`):
if $p$ is prime with $N \le p$, $2 \le d$, and distinct permutations
$\rho, \sigma \in \mathcal{S}_N$ satisfy $J_{N,d}(\rho) = J_{N,d}(\sigma)$, then
$d_{\mathrm H}(\rho, \sigma) \ge d$. -/
theorem canonical_hamming_partition {N p d : ℕ} (hp : p.Prime) (hNp : N ≤ p)
    (hd : 2 ≤ d) {ρ σ : Equiv.Perm (Fin N)} (hne : ρ ≠ σ)
    (hJ : powerSumSyndrome N p (d - 2) ρ = powerSumSyndrome N p (d - 2) σ) :
    d ≤ hammingDist (⇑ρ) (⇑σ) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  push Not at hlt
  let I : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ρ i ≠ σ i
  have hIcard : I.card = hammingDist (⇑ρ) (⇑σ) := rfl
  have hI_pos : 0 < I.card := by
    rw [hIcard, hammingDist_pos]
    exact fun h ↦ hne (Equiv.ext (congrFun h))
  let u : Fin I.card ↪o Fin N := I.orderEmbOfFin rfl
  let f : Fin I.card → ZMod p := fun j ↦ sidIota N p (u j)
  let c : Fin I.card → ZMod p := fun j ↦ sidIota N p (ρ (u j)) - sidIota N p (σ (u j))
  have hf_inj : Function.Injective f := (sidIota_injective hNp).comp u.injective
  have hsum_zero : ∀ k : Fin I.card, (∑ j : Fin I.card, c j * f j ^ (k : ℕ)) = 0 := by
    intro k
    have hbij :
        ∑ j : Fin I.card, c j * f j ^ (k : ℕ) =
          ∑ i ∈ I, (sidIota N p (ρ i) - sidIota N p (σ i)) * (sidIota N p i) ^ k.val :=
      Finset.sum_bij (fun j _ ↦ u j) (fun j _ ↦ Finset.orderEmbOfFin_mem I rfl j)
        (fun _ _ _ _ h ↦ u.injective h)
        (fun i hi ↦ ⟨(I.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _,
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hfull :
        ∑ i : Fin N, (sidIota N p (ρ i) - sidIota N p (σ i)) * (sidIota N p i) ^ k.val =
          ∑ i ∈ I, (sidIota N p (ρ i) - sidIota N p (σ i)) * (sidIota N p i) ^ k.val := by
      have hsp := Finset.sum_add_sum_compl I
        (fun i : Fin N ↦ (sidIota N p (ρ i) - sidIota N p (σ i)) * (sidIota N p i) ^ k.val)
      have hcompl :
          ∑ i ∈ Iᶜ, (sidIota N p (ρ i) - sidIota N p (σ i)) * (sidIota N p i) ^ k.val = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have heq : ρ i = σ i := by
            have := Finset.mem_compl.mp hi
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
          simp [heq]
      rw [hcompl, add_zero] at hsp
      exact hsp.symm
    rw [← hfull]
    cases hk : k.val with
    | zero =>
      simp only [pow_zero, mul_one, Finset.sum_sub_distrib, sub_eq_zero]
      rw [Equiv.sum_comp ρ (sidIota N p), Equiv.sum_comp σ (sidIota N p)]
    | succ m =>
      have hm : m < d - 2 := by
        have hklt := k.isLt
        omega
      have hJk := congrFun hJ ⟨m, hm⟩
      simp only [powerSumSyndrome_apply] at hJk
      calc
        ∑ i : Fin N, (sidIota N p (ρ i) - sidIota N p (σ i)) * (sidIota N p i) ^ (m + 1)
            = ∑ i : Fin N, ((sidIota N p i) ^ (m + 1) * sidIota N p (ρ i) -
                (sidIota N p i) ^ (m + 1) * sidIota N p (σ i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = (∑ i : Fin N, (sidIota N p i) ^ (m + 1) * sidIota N p (ρ i)) -
              (∑ i : Fin N, (sidIota N p i) ^ (m + 1) * sidIota N p (σ i)) :=
              Finset.sum_sub_distrib _ _
        _ = 0 := sub_eq_zero.mpr hJk
  have hc0 : c = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hsum_zero
  let j0 : Fin I.card := ⟨0, hI_pos⟩
  have hcj0 : c j0 = 0 := congrFun hc0 j0
  have hmem : u j0 ∈ I := Finset.orderEmbOfFin_mem I rfl j0
  have hne_u : ρ (u j0) ≠ σ (u j0) := (Finset.mem_filter.mp hmem).2
  exact hne_u (sidIota_injective hNp (sub_eq_zero.mp hcj0))

/-! ### 3. Sentinel Extension and Cyclic-Successor Map (`eq:sid-successor-map`) -/

/-- Append the sentinel symbol $N = n + 1$ (index `Fin.last n`) at the end of a permutation
$\pi \in \mathcal{S}_n$ to form $\bar\pi = (\pi_1, \dots, \pi_n, N) \in \mathcal{S}_{n+1}$. -/
def appendSentinel {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

@[simp]
lemma appendSentinel_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    appendSentinel π i.castSucc = (π i).castSucc := by
  simp [appendSentinel]

@[simp]
lemma appendSentinel_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    appendSentinel π (Fin.last n) = Fin.last n := by
  simp [appendSentinel]

@[simp]
lemma appendSentinel_symm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (appendSentinel π).symm i.castSucc = (π.symm i).castSucc := by
  simp [appendSentinel]

@[simp]
lemma appendSentinel_symm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (appendSentinel π).symm (Fin.last n) = Fin.last n := by
  simp [appendSentinel]

/-- Cyclic shift $i \mapsto i + 1 \pmod{n + 1}$ on `Fin (n + 1)`. -/
def cycShift (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last n) Fin.castSucc
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp

@[simp]
lemma cycShift_castSucc {n : ℕ} (i : Fin n) : cycShift n i.castSucc = i.succ := by
  simp [cycShift]

@[simp]
lemma cycShift_last (n : ℕ) : cycShift n (Fin.last n) = 0 := by
  simp [cycShift]

@[simp]
lemma cycShift_symm_zero (n : ℕ) : (cycShift n).symm 0 = Fin.last n := by
  simp [cycShift]

@[simp]
lemma cycShift_symm_succ {n : ℕ} (i : Fin n) : (cycShift n).symm i.succ = i.castSucc := by
  simp [cycShift]

/-- Cyclic-successor permutation $f(\rho) \in \mathcal{S}_{n+1}$ defined by
$f(\rho)_{\rho_i} = \rho_{i+1}$ with $\rho_{N+1} = \rho_1$ (`eq:sid-successor-map`). -/
def cyclicSucc {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  ρ * cycShift n * ρ.symm

lemma cyclicSucc_def {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) :
    cyclicSucc ρ = ρ * cycShift n * ρ.symm := by rfl

lemma cyclicSucc_apply {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1)) :
    cyclicSucc ρ a = ρ (cycShift n (ρ.symm a)) := by rfl

@[simp]
lemma cyclicSucc_apply_perm {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    cyclicSucc ρ (ρ i) = ρ (cycShift n i) := by
  simp [cyclicSucc_apply]

private lemma iterate_cyclicSucc_appendSentinel {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k < n),
      (cyclicSucc (appendSentinel π))^[k + 1] (Fin.last n) =
        appendSentinel π ⟨k, Nat.lt_succ_of_lt hk⟩
  | 0, hk => by
    change cyclicSucc (appendSentinel π) (Fin.last n) = appendSentinel π ⟨0, Nat.lt_succ_of_lt hk⟩
    have h0 : (⟨0, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, ← cycShift_last n, ← cyclicSucc_apply_perm, appendSentinel_last]
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', iterate_cyclicSucc_appendSentinel π k (by omega)]
    rw [cyclicSucc_apply_perm]
    congr 1
    have hcast : (⟨k, Nat.lt_succ_of_lt (by omega : k < n)⟩ : Fin (n + 1)) =
        (⟨k, by omega⟩ : Fin n).castSucc := rfl
    rw [hcast, cycShift_castSucc]
    rfl

/-- **Injectivity of the cyclic-successor map** (Wang et al. 2025, Claim 1):
the map $\pi \mapsto f(\bar\pi)$ is injective on $\mathcal{S}_n$. -/
theorem cyclicSucc_appendSentinel_injective (n : ℕ) :
    Function.Injective (fun π : Equiv.Perm (Fin n) ↦ cyclicSucc (appendSentinel π)) := by
  intro π σ h
  dsimp only at h
  ext i
  have h1 := iterate_cyclicSucc_appendSentinel π i.val i.isLt
  have h2 := iterate_cyclicSucc_appendSentinel σ i.val i.isLt
  rw [h] at h1
  have heq : appendSentinel π i.castSucc = appendSentinel σ i.castSucc := h1.symm.trans h2
  rw [appendSentinel_castSucc, appendSentinel_castSucc] at heq
  simpa using congrArg Fin.val heq

private lemma insertShift_succ_eq_succ_insertShift {n : ℕ} {u p : Fin n} {j : Fin n}
    (hj_ne_u : j ≠ u) (hj_succ_lt : j.val + 1 < n)
    (hnext_ne_u : (⟨j.val + 1, hj_succ_lt⟩ : Fin n) ≠ u)
    (hnext_ne_p : insertShift u p j ≠ p ∧ (insertShift u p j).val + 1 ≠ p.val) :
    (insertShift u p ⟨j.val + 1, hj_succ_lt⟩).val = (insertShift u p j).val + 1 := by
  cases n with
  | zero => exact u.elim0
  | succ m =>
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj_ne_u
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hnext_ne_u
    have ha_val : (u.succAbove a).val = j.val := congrArg Fin.val ha
    have hb_val : (u.succAbove b).val = j.val + 1 := congrArg Fin.val hb
    have hab : b.val = a.val + 1 := by
      rcases lt_or_ge a.val u.val with h1 | h1 <;> rcases lt_or_ge b.val u.val with h2 | h2
      · rw [Fin.succAbove_of_castSucc_lt u a (Fin.lt_def.mpr h1)] at ha_val
        rw [Fin.succAbove_of_castSucc_lt u b (Fin.lt_def.mpr h2)] at hb_val
        simp only [Fin.val_castSucc] at ha_val hb_val; omega
      · rw [Fin.succAbove_of_castSucc_lt u a (Fin.lt_def.mpr h1)] at ha_val
        rw [Fin.succAbove_of_le_castSucc u b (Fin.le_def.mpr h2)] at hb_val
        simp only [Fin.val_castSucc, Fin.val_succ] at ha_val hb_val; omega
      · rw [Fin.succAbove_of_le_castSucc u a (Fin.le_def.mpr h1)] at ha_val
        rw [Fin.succAbove_of_castSucc_lt u b (Fin.lt_def.mpr h2)] at hb_val
        simp only [Fin.val_castSucc, Fin.val_succ] at ha_val hb_val; omega
      · rw [Fin.succAbove_of_le_castSucc u a (Fin.le_def.mpr h1)] at ha_val
        rw [Fin.succAbove_of_le_castSucc u b (Fin.le_def.mpr h2)] at hb_val
        simp only [Fin.val_succ] at ha_val hb_val; omega
    have hj_ins : insertShift u p j = p.succAbove a := by
      rw [← ha, insertShift_succAbove]
    have hnext_ins : insertShift u p ⟨j.val + 1, hj_succ_lt⟩ = p.succAbove b := by
      rw [← hb, insertShift_succAbove]
    rw [hj_ins, hnext_ins]
    rw [hj_ins] at hnext_ne_p
    rcases lt_or_ge a.val p.val with hpa | hpa
    · have hpa_val : (p.succAbove a).val = a.val := by
        rw [Fin.succAbove_of_castSucc_lt p a (Fin.lt_def.mpr hpa), Fin.val_castSucc]
      have hpb : b.val < p.val := by omega
      have hpb_val : (p.succAbove b).val = b.val := by
        rw [Fin.succAbove_of_castSucc_lt p b (Fin.lt_def.mpr hpb), Fin.val_castSucc]
      omega
    · have hpa_val : (p.succAbove a).val = a.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc p a (Fin.le_def.mpr hpa), Fin.val_succ]
      have hpb : p.val ≤ b.val := by omega
      have hpb_val : (p.succAbove b).val = b.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc p b (Fin.le_def.mpr hpb), Fin.val_succ]
      omega

private lemma insertShift_zero_eq_zero {n : ℕ} {u p : Fin n} (h0_ne_u : (⟨0, u.pos⟩ : Fin n) ≠ u)
    (hp_ne_zero : p.val ≠ 0) :
    insertShift u p ⟨0, u.pos⟩ = ⟨0, u.pos⟩ := by
  cases n with
  | zero => exact u.elim0
  | succ m =>
    cases m with
    | zero =>
      exfalso; apply h0_ne_u; exact Fin.ext (by omega)
    | succ k =>
      have h0a : u.succAbove (0 : Fin (k + 1)) = 0 := by
        have hu0 : (0 : Fin (k + 1)).castSucc < u := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_zero]
          have : u.val ≠ 0 := fun h ↦ h0_ne_u (Fin.ext h.symm)
          omega
        rw [Fin.succAbove_of_castSucc_lt u 0 hu0]; rfl
      have h0b : p.succAbove (0 : Fin (k + 1)) = 0 := by
        have hp0 : (0 : Fin (k + 1)).castSucc < p := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_zero]; omega
        rw [Fin.succAbove_of_castSucc_lt p 0 hp0]; rfl
      have hzero : (⟨0, u.pos⟩ : Fin (k + 1 + 1)) = 0 := rfl
      rw [hzero]
      calc
        insertShift u p 0 = insertShift u p (u.succAbove 0) := by rw [h0a]
        _ = p.succAbove 0 := insertShift_succAbove u p 0
        _ = 0 := h0b

private lemma insertShift_last_eq_last {n : ℕ} {u p : Fin (n + 1)}
    (hlast_ne_u : Fin.last n ≠ u) (hp_ne_last : p ≠ Fin.last n) :
    insertShift u p (Fin.last n) = Fin.last n := by
  cases n with
  | zero =>
    exfalso; apply hlast_ne_u; exact Fin.ext (by omega)
  | succ m =>
    have hlu : u.succAbove (Fin.last m) = Fin.last (m + 1) := by
      have hle : u ≤ (Fin.last m).castSucc := by
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last]
        have : u.val ≠ m + 1 := fun h ↦ hlast_ne_u (Fin.ext h.symm)
        omega
      rw [Fin.succAbove_of_le_castSucc u (Fin.last m) hle]; rfl
    have hlp : p.succAbove (Fin.last m) = Fin.last (m + 1) := by
      have hle : p ≤ (Fin.last m).castSucc := by
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last]
        have : p.val ≠ m + 1 := fun h ↦ hp_ne_last (Fin.ext h)
        omega
      rw [Fin.succAbove_of_le_castSucc p (Fin.last m) hle]; rfl
    calc
      insertShift u p (Fin.last (m + 1)) = insertShift u p (u.succAbove (Fin.last m)) := by rw [hlu]
      _ = p.succAbove (Fin.last m) := insertShift_succAbove u p (Fin.last m)
      _ = Fin.last (m + 1) := hlp

/-- One-point translocation changes the cyclic-successor permutation in at most 3 coordinates. -/
theorem hammingDist_cyclicSucc_onePointTransloc_le_three {n : ℕ} (u p : Fin n)
    (ω : Equiv.Perm (Fin n)) :
    hammingDist (⇑(cyclicSucc (appendSentinel (onePointTransloc u p ω))))
      (⇑(cyclicSucc (appendSentinel ω))) ≤ 3 := by
  let σ : Equiv.Perm (Fin n) := onePointTransloc u p ω
  let y₁ : Fin (n + 1) := (ω u).castSucc
  let y₂ : Fin (n + 1) := appendSentinel ω ((cycShift n).symm u.castSucc)
  let y₃ : Fin (n + 1) := appendSentinel σ ((cycShift n).symm p.castSucc)
  have hsub :
      (Finset.univ.filter fun y : Fin (n + 1) ↦
          cyclicSucc (appendSentinel σ) y ≠ cyclicSucc (appendSentinel ω) y) ⊆
        ({y₁, y₂, y₃} : Finset (Fin (n + 1))) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hne1, hne2, hne3⟩ := hnot
    apply hy
    have hσ_symm_eq : ∀ z : Fin n, σ.symm z = insertShift u p (ω.symm z) :=
      fun z ↦ onePointTransloc_symm_apply u p ω z
    have hσ_apply_insert : ∀ j : Fin n, σ (insertShift u p j) = ω j := fun j ↦ by
      have h := congrArg (⇑σ) (hσ_symm_eq (ω j))
      simpa [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h.symm
    rcases eq_or_ne ((appendSentinel ω).symm y) (Fin.last n) with hq_last | hq_ne
    · have hy_last : y = Fin.last n := by
        have := congrArg (⇑(appendSentinel ω)) hq_last
        simpa using this
      subst hy_last
      have h0_ne_u : (⟨0, u.pos⟩ : Fin n) ≠ u := by
        intro h0u
        apply hne2
        dsimp only [y₂]
        have huc0 : u.castSucc = 0 := Fin.ext (by simpa using congrArg Fin.val h0u.symm)
        rw [huc0, cycShift_symm_zero, appendSentinel_last]
      have hp_ne_zero : p.val ≠ 0 := by
        intro hp0
        apply hne3
        dsimp only [y₃]
        have hpc0 : p.castSucc = 0 := Fin.ext (by simp [hp0])
        rw [hpc0, cycShift_symm_zero, appendSentinel_last]
      have h0_fin : (0 : Fin (n + 1)) = (⟨0, u.pos⟩ : Fin n).castSucc := rfl
      simp only [cyclicSucc_apply, appendSentinel_symm_last, cycShift_last, h0_fin,
        appendSentinel_castSucc]
      have hi0 := insertShift_zero_eq_zero h0_ne_u hp_ne_zero
      have hσ0 : σ ⟨0, u.pos⟩ = ω ⟨0, u.pos⟩ := by
        have h := hσ_apply_insert ⟨0, u.pos⟩
        rwa [hi0] at h
      rw [hσ0]
    · obtain ⟨j, hqj⟩ := Fin.exists_castSucc_eq.mpr hq_ne
      have hy_eq : y = (ω j).castSucc := by
        have := congrArg (⇑(appendSentinel ω)) hqj
        simpa using this.symm
      subst hy_eq
      have hj_ne_u : j ≠ u := fun hju ↦ hne1 (by simp [y₁, hju])
      have hσ_pos : (appendSentinel σ).symm (ω j).castSucc = (insertShift u p j).castSucc := by
        simp [hσ_symm_eq]
      have hω_pos : (appendSentinel ω).symm (ω j).castSucc = j.castSucc := by simp
      simp only [cyclicSucc_apply, hσ_pos, hω_pos, cycShift_castSucc]
      by_cases hj_last : j.val + 1 < n
      · let j' : Fin n := ⟨j.val + 1, hj_last⟩
        have hj_succ : j.succ = j'.castSucc := rfl
        have hj'_ne_u : j' ≠ u := by
          intro hju
          apply hne2
          dsimp only [y₂]
          have huc : u.castSucc = j.succ := Fin.ext (by simpa [j'] using congrArg Fin.val hju.symm)
          rw [huc, cycShift_symm_succ, appendSentinel_castSucc]
        have hins_ne_p : insertShift u p j ≠ p := fun h ↦
          hj_ne_u (by simpa using congrArg (insertShift p u) h)
        have hins_succ_ne_p : (insertShift u p j).val + 1 ≠ p.val := by
          intro hval
          apply hne3
          dsimp only [y₃]
          have hpc : p.castSucc = (insertShift u p j).succ := Fin.ext (by simpa using hval.symm)
          rw [hpc, cycShift_symm_succ, appendSentinel_castSucc, hσ_apply_insert]
        have hstep := insertShift_succ_eq_succ_insertShift hj_ne_u hj_last hj'_ne_u
          ⟨hins_ne_p, hins_succ_ne_p⟩
        have hins_succ : (insertShift u p j).succ = (insertShift u p j').castSucc :=
          Fin.ext (by simpa [j'] using hstep.symm)
        rw [hj_succ, hins_succ, appendSentinel_castSucc, appendSentinel_castSucc, hσ_apply_insert]
      · cases n with
        | zero => exact j.elim0
        | succ m =>
          have hj_eq_last : j = Fin.last m := Fin.ext (by
            have hjlt := j.isLt
            simp only [Fin.val_last]
            omega)
          subst hj_eq_last
          have hp_ne_last : p ≠ Fin.last m := by
            intro hpl
            have hval_m1 : (insertShift u (Fin.last m) (Fin.last m)).val + 1 = m := by
              cases m with
              | zero => exact absurd (Fin.ext (by omega) : Fin.last 0 = u) hj_ne_u
              | succ k =>
                have hlu : u.succAbove (Fin.last k) = Fin.last (k + 1) := by
                  have hle : u ≤ (Fin.last k).castSucc := by
                    rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last]
                    have : u.val ≠ k + 1 := fun h ↦ hj_ne_u (Fin.ext h.symm)
                    omega
                  rw [Fin.succAbove_of_le_castSucc u (Fin.last k) hle]; rfl
                have hstep1 :
                    insertShift u (Fin.last (k + 1)) (Fin.last (k + 1)) =
                      (Fin.last (k + 1)).succAbove (Fin.last k) := by
                  calc
                    insertShift u (Fin.last (k + 1)) (Fin.last (k + 1))
                        = insertShift u (Fin.last (k + 1)) (u.succAbove (Fin.last k)) := by
                          rw [hlu]
                    _ = (Fin.last (k + 1)).succAbove (Fin.last k) :=
                          insertShift_succAbove u (Fin.last (k + 1)) (Fin.last k)
                rw [hstep1, Fin.succAbove_of_castSucc_lt (Fin.last (k + 1)) (Fin.last k)
                  (by rw [Fin.lt_def]; simp)]
                simp
            apply hne3
            dsimp only [y₃]
            have hpc : p.castSucc = (insertShift u p (Fin.last m)).succ :=
              Fin.ext (by simp [hpl, hval_m1])
            rw [hpc, cycShift_symm_succ, appendSentinel_castSucc, hσ_apply_insert]
          have hins_last : insertShift u p (Fin.last m) = Fin.last m :=
            insertShift_last_eq_last hj_ne_u hp_ne_last
          have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [hins_last, hlast_succ, appendSentinel_last, appendSentinel_last]
  have hcard : ({y₁, y₂, y₃} : Finset (Fin (n + 1))).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1
  exact (Finset.card_le_card hsub).trans hcard

/-- **Cyclic-Successor Distortion Bound** (`eq:sid-successor-distance`, Wang et al. 2025,
Theorem 2): for all $\pi, \sigma \in \mathcal{S}_n$,
$d_{\mathrm H}(f(\bar\pi), f(\bar\sigma)) \le 3 d_{\mathrm U}(\pi, \sigma)$. -/
theorem hammingDist_cyclicSucc_le_three_mul_ulamDist {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    hammingDist (⇑(cyclicSucc (appendSentinel π))) (⇑(cyclicSucc (appendSentinel σ))) ≤
      3 * permUlamDist π σ := by
  have hstep : ∀ (S : List (Fin n × Fin n)) (ω : Equiv.Perm (Fin n)),
      hammingDist (⇑(cyclicSucc (appendSentinel (applyTranslocSeq ω S))))
        (⇑(cyclicSucc (appendSentinel ω))) ≤ 3 * S.length := by
    intro S
    induction S with
    | nil =>
      intro ω; simp
    | cons op S ih =>
      intro ω
      rw [applyTranslocSeq_cons, List.length_cons]
      have htri := hammingDist_triangle
        (⇑(cyclicSucc (appendSentinel (applyTranslocSeq (onePointTransloc op.1 op.2 ω) S))))
        (⇑(cyclicSucc (appendSentinel (onePointTransloc op.1 op.2 ω))))
        (⇑(cyclicSucc (appendSentinel ω)))
      have h1 := ih (onePointTransloc op.1 op.2 ω)
      have h2 := hammingDist_cyclicSucc_onePointTransloc_le_three op.1 op.2 ω
      omega
  obtain ⟨S, hSlen, hSeq⟩ := (isLeast_translocSeq_length_eq_permUlamDist π σ).1
  rw [hammingDist_comm, ← hSlen, ← hSeq]
  exact hstep S π

/-! ### 4. Inner SID Syndrome and Decoder (`eq:inner-sid-syndrome`, `thm:inner-sid-syndrome`) -/

/-- Inner SID syndrome $\kappa_{n,t}^{\mathrm{SID}}(\pi) = J_{n+1,3t+1}(f(\bar\pi)) \in
\mathbb{F}_p^{3t-1}$ (`eq:inner-sid-syndrome`). -/
def innerSIDSyndrome (n t : ℕ) (π : Equiv.Perm (Fin n)) : Fin (3 * t - 1) → ZMod (sidPrime n) :=
  powerSumSyndrome (n + 1) (sidPrime n) (3 * t - 1) (cyclicSucc (appendSentinel π))

lemma innerSIDSyndrome_def (n t : ℕ) (π : Equiv.Perm (Fin n)) :
    innerSIDSyndrome n t π =
      powerSumSyndrome (n + 1) (sidPrime n) (3 * t - 1) (cyclicSucc (appendSentinel π)) := by rfl

/-- Cardinality $M_{n,t}^{\mathrm{SID}} = p^{3t-1}$ of the inner SID syndrome space
(`eq:inner-sid-range`). -/
def innerSIDSpaceCard (n t : ℕ) : ℕ :=
  (sidPrime n) ^ (3 * t - 1)

lemma innerSIDSpaceCard_def (n t : ℕ) :
    innerSIDSpaceCard n t = (sidPrime n) ^ (3 * t - 1) := by rfl

/-- Exact cardinality of the inner SID syndrome codomain equals $M_{n,t}^{\mathrm{SID}}$. -/
theorem card_innerSIDSyndrome_codomain (n t : ℕ) :
    Fintype.card (Fin (3 * t - 1) → ZMod (sidPrime n)) = innerSIDSpaceCard n t := by
  rw [card_powerSumSyndrome_codomain, innerSIDSpaceCard_def]

/-- **Inner SID Syndrome Code Property** (`thm:inner-sid-syndrome`):
for $t \ge 1$ and $n \ge 3t$, every syndrome class of $\kappa_{n,t}^{\mathrm{SID}}$ corrects
up to $t$ SIDs. -/
theorem innerSIDSyndrome_fiber_isSIDCode {n t : ℕ} (ht : 1 ≤ t) (hn : 3 * t ≤ n)
    (a : Fin (3 * t - 1) → ZMod (sidPrime n)) :
    IsSIDCode t (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ innerSIDSyndrome n t π = a) := by
  rw [isSIDCode_iff]
  intro π hπ σ hσ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ hσ
  rw [Finset.disjoint_left]
  intro y hyπ hyσ
  have hex : ∃ z, z ∈ sidDescendantsExact t π ∧ z ∈ sidDescendantsExact t σ :=
    (exists_common_sidDescendantLe_iff_exact (by omega : t ≤ n) π σ).mp ⟨y, hyπ, hyσ⟩
  have hulam : permUlamDist π σ ≤ t :=
    (exists_common_sidDescendantExact_iff (by omega : t ≤ n) π σ).mp hex
  have hham_le :
      hammingDist (⇑(cyclicSucc (appendSentinel π))) (⇑(cyclicSucc (appendSentinel σ))) ≤ 3 * t :=
    (hammingDist_cyclicSucc_le_three_mul_ulamDist π σ).trans (Nat.mul_le_mul_left 3 hulam)
  have hf_ne : cyclicSucc (appendSentinel π) ≠ cyclicSucc (appendSentinel σ) :=
    fun h ↦ hne (cyclicSucc_appendSentinel_injective n h)
  have hJ_eq :
      powerSumSyndrome (n + 1) (sidPrime n) (3 * t + 1 - 2) (cyclicSucc (appendSentinel π)) =
        powerSumSyndrome (n + 1) (sidPrime n) (3 * t + 1 - 2) (cyclicSucc (appendSentinel σ)) := by
    have hdim : 3 * t + 1 - 2 = 3 * t - 1 := by omega
    rw [hdim]
    exact hπ.trans hσ.symm
  have hham_ge :
      3 * t + 1 ≤
        hammingDist (⇑(cyclicSucc (appendSentinel π))) (⇑(cyclicSucc (appendSentinel σ))) :=
    canonical_hamming_partition (sidPrime_prime n) (le_sidPrime n) (by omega) hf_ne hJ_eq
  omega

/-- **Inner SID Syndrome Space Bound** (`eq:inner-sid-range`, `thm:inner-sid-syndrome`):
for $t \ge 1$ and $n \ge 1$, $M_{n,t}^{\mathrm{SID}} = p^{3t-1} < 2^{3t-1} (n + 1)^{3t-1}$. -/
theorem innerSIDSpaceCard_lt {n t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    innerSIDSpaceCard n t < 2 ^ (3 * t - 1) * (n + 1) ^ (3 * t - 1) := by
  rw [innerSIDSpaceCard_def, ← mul_pow]
  exact Nat.pow_lt_pow_left (sidPrime_lt_two_mul hn) (by omega)

/-- Parent-list polynomial bound (`thm:inner-sid-syndrome`): for $s \le t \le n$ and $n \ge 1$,
every injective sequence $x \in \mathcal{I}_{n, n - s}$ has at most $n^t$ exact-$s$ SID parents
in $\mathcal{S}_n$. -/
theorem card_sidParents_le_pow {n t s : ℕ} (hs : s ≤ t) (htn : t ≤ n) (hn : 1 ≤ n)
    (x : InjSeq ((n - s) + s) (n - s)) :
    (sidParents (n - s) s x).card ≤ n ^ t := by
  rw [card_sidParents, Nat.sub_add_cancel (le_trans hs htn),
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow n s).trans (Nat.pow_le_pow_right hn hs)

/-- Explicit inner SID decoder (`thm:inner-sid-syndrome`): given a received sequence
$x$ and syndrome $a = \kappa_{n,t}^{\mathrm{SID}}(\pi)$, enumerates candidate permutations in
$\mathcal{S}_n$ having $x \in \mathcal{D}_{\le t}^{\mathrm{SID}}(\sigma)$ and returns the unique
permutation matching syndrome $a$. -/
def innerSIDDecode (n t : ℕ) (x : List (Fin n)) (a : Fin (3 * t - 1) → ZMod (sidPrime n)) :
    Option (Equiv.Perm (Fin n)) :=
  (permList n).find? fun π ↦ decide (x ∈ sidDescendantsLe t π ∧ innerSIDSyndrome n t π = a)

lemma innerSIDDecode_def (n t : ℕ) (x : List (Fin n)) (a : Fin (3 * t - 1) → ZMod (sidPrime n)) :
    innerSIDDecode n t x a =
      (permList n).find? fun π ↦ decide (x ∈ sidDescendantsLe t π ∧ innerSIDSyndrome n t π = a) :=
  by rfl

/-- Correctness of `innerSIDDecode` on up-to-$t$ SID descendants: for $t \ge 1$ and $n \ge 3t$,
decoding any $x \in \mathcal{D}_{\le t}^{\mathrm{SID}}(\pi)$ with syndrome
$\kappa_{n,t}^{\mathrm{SID}}(\pi)$ uniquely recovers $\pi$. -/
theorem innerSIDDecode_eq_some_of_mem_le {n t : ℕ} (ht : 1 ≤ t) (hn : 3 * t ≤ n)
    (π : Equiv.Perm (Fin n)) {x : List (Fin n)} (hx : x ∈ sidDescendantsLe t π) :
    innerSIDDecode n t x (innerSIDSyndrome n t π) = some π := by
  let P : Equiv.Perm (Fin n) → Bool := fun σ ↦
    decide (x ∈ sidDescendantsLe t σ ∧ innerSIDSyndrome n t σ = innerSIDSyndrome n t π)
  have hisSome : ((permList n).find? P).isSome = true :=
    List.find?_isSome.mpr ⟨π, mem_permList n π, by simp [P, hx]⟩
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hisSome
  have hσ_prop :
      x ∈ sidDescendantsLe t σ ∧ innerSIDSyndrome n t σ = innerSIDSyndrome n t π := by
    simpa [P] using List.find?_some hσ
  have hcode := innerSIDSyndrome_fiber_isSIDCode ht hn (innerSIDSyndrome n t π)
  have hσ_eq : σ = π := by
    by_contra hne
    have hdisj := (isSIDCode_iff.mp hcode) σ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_prop.2⟩) π
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne
    exact Finset.disjoint_left.mp hdisj hσ_prop.1 hx
  rw [innerSIDDecode_def]
  simpa [P, hσ_eq] using hσ

/-- Correctness of `innerSIDDecode` (`thm:inner-sid-syndrome`): for $t \ge 1$, $n \ge 3t$, and
$s \le t$, decoding any exact-$s$ SID descendant of $\pi$ with syndrome
$\kappa_{n,t}^{\mathrm{SID}}(\pi)$ uniquely recovers $\pi$. -/
theorem innerSIDDecode_eq_some {n t s : ℕ} (ht : 1 ≤ t) (hn : 3 * t ≤ n) (hs : s ≤ t)
    (π : Equiv.Perm (Fin n)) {x : List (Fin n)} (hx : x ∈ sidDescendantsExact s π) :
    innerSIDDecode n t x (innerSIDSyndrome n t π) = some π := by
  refine innerSIDDecode_eq_some_of_mem_le ht hn π ?_
  rw [mem_sidDescendantsExact_iff] at hx
  obtain ⟨I, hI, rfl⟩ := hx
  exact mem_sidDescendantsLe_iff.mpr ⟨I, by omega, rfl⟩

end Papers.arxiv_2609_37578
