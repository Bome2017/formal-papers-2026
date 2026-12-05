module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakai Guo, Ruichen Qiu, Yichuan Cao, Ruyong
   Feng, Xiao-Shan Gao, "A Greatest Common Divisor Criterion of Certain Binomial Coefficients",
   arXiv:2606.22997, https://arxiv.org/abs/2606.22997. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Digit Boxes and Stabilizer Theorem

This module formalizes base-$p$ digit boxes $\mathcal{D}_c$, the consecutive-gap bound, the
nonexistence of nonzero additive translations modulo $p^L$, and the multiplicative stabilizer
theorem for $\mathcal{D}_c \setminus \{0\}$.

## Main declarations

- `digitBox`: the base-$p$ digit box $\mathcal{D}_c \subseteq [0, p^L)$ of integers whose first $L$
  base-$p$ digits are coordinatewise at most those of $c$.
- `exists_mem_digitBox_Ioo` and `gap_bound`: any open interval inside $[0, c]$ of length strictly
  greater than $p^L / p$ meets $\mathcal{D}_c$, so consecutive elements of $\mathcal{D}_c$ differ
  by at most $p^L / p$.
- `no_nonzero_translation`: for $c < p^L - p^L / p$, no nonzero $S \le c$ satisfies
  $(z + S) \bmod p^L \le c$ for all $z \in \mathcal{D}_c$.
- `digitBox_stabilizer`: for $0 < c < p^L - p^L / p$ and $\gcd(s, p) = 1$, multiplication by $s$
  modulo $p^L$ preserves $\mathcal{D}_c \setminus \{0\}$ if and only if
  $s \equiv 1 \pmod{p^{L - \mathrm{ord}_p(c)}}$.

## Source correspondence

Formalizes Section 2.3 (*Digit boxes*) of `main.tex`
(arXiv:2606.22997):
- `digitBox`: base-$p$ digit box $\mathcal{D}_c$.
- `gap_bound` and `exists_mem_digitBox_Ioo`: consecutive-gap bound for $\mathcal{D}_c$.
- `no_nonzero_translation`: nonexistence of nonzero additive translations modulo $p^L$.
- `digitBox_stabilizer`: multiplicative stabilizer characterization for
  $\mathcal{D}_c \setminus \{0\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22997

/-- The base-`p` digit box of length `L` bounded coordinatewise by `c`: the finset of all
`y < p ^ L` whose base-`p` digit at every position `i < L` is at most the corresponding digit
of `c`. -/
@[expose] def digitBox (p L c : ℕ) : Finset ℕ :=
  (Finset.range (p ^ L)).filter fun y ↦ ∀ i < L, y / p ^ i % p ≤ c / p ^ i % p

/-- Unfolding lemma for `digitBox`. -/
theorem digitBox_def (p L c : ℕ) :
    digitBox p L c =
      (Finset.range (p ^ L)).filter fun y ↦ ∀ i < L, y / p ^ i % p ≤ c / p ^ i % p :=
  rfl

/-- Membership characterization for `digitBox`. -/
@[simp]
theorem mem_digitBox {p L c y : ℕ} :
    y ∈ digitBox p L c ↔ y < p ^ L ∧ ∀ i < L, y / p ^ i % p ≤ c / p ^ i % p := by
  simp [digitBox]

/-- `0` belongs to `digitBox p L c` whenever `0 < p`. -/
theorem zero_mem_digitBox {p L c : ℕ} (hp : 0 < p) : 0 ∈ digitBox p L c := by
  rw [mem_digitBox]
  exact ⟨pow_pos hp L, fun _ _ ↦ by simp⟩

/-- `c` belongs to `digitBox p L c` whenever `c < p ^ L`. -/
theorem self_mem_digitBox {p L c : ℕ} (hc : c < p ^ L) : c ∈ digitBox p L c := by
  rw [mem_digitBox]
  exact ⟨hc, fun _ _ ↦ le_rfl⟩

/-- Characterizes membership in `digitBox p (L + 1) c` in terms of quotient and remainder modulo
`p` when `0 < p`. -/
theorem mem_digitBox_succ {p L c y : ℕ} (hp : 0 < p) :
    y ∈ digitBox p (L + 1) c ↔ y / p ∈ digitBox p L (c / p) ∧ y % p ≤ c % p := by
  simp only [mem_digitBox]
  have hdiv : y < p ^ (L + 1) ↔ y / p < p ^ L := by
    rw [pow_succ, Nat.div_lt_iff_lt_mul hp]
  constructor
  · rintro ⟨hy, hdig⟩
    refine ⟨⟨hdiv.mp hy, fun i hi ↦ ?_⟩, ?_⟩
    · have h := hdig (i + 1) (by omega)
      simpa only [pow_succ', Nat.div_div_eq_div_mul] using h
    · simpa using hdig 0 (by omega)
  · rintro ⟨⟨hy, hdig⟩, hmod⟩
    refine ⟨hdiv.mpr hy, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · simpa using hmod
    · have h := hdig i (by omega)
      simpa only [pow_succ', Nat.div_div_eq_div_mul] using h

/-- Every element of `digitBox p L c` is at most `c`. -/
theorem le_of_mem_digitBox {p L c y : ℕ} (hy : y ∈ digitBox p L c) : y ≤ c := by
  induction L generalizing c y with
  | zero =>
    rw [mem_digitBox, pow_zero] at hy
    omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [mem_digitBox, zero_pow (Nat.succ_ne_zero L)] at hy
      omega
    · rw [mem_digitBox_succ hp] at hy
      have hq := ih hy.1
      have hm := hy.2
      rw [← Nat.div_add_mod y p, ← Nat.div_add_mod c p]
      exact Nat.add_le_add (Nat.mul_le_mul_left p hq) hm

/-- When `0 < p`, `1 ≤ L`, and `¬ p ∣ c`, the element `1` lies in `digitBox p L c`. -/
theorem one_mem_digitBox_of_not_dvd {p L c : ℕ} (hp : 0 < p) (hL : 1 ≤ L) (hpc : ¬ p ∣ c) :
    1 ∈ digitBox p L c := by
  rw [mem_digitBox]
  have hp1 : 1 < p := by
    rcases Nat.lt_trichotomy p 1 with h | rfl | h
    · omega
    · exact absurd (one_dvd c) hpc
    · exact h
  refine ⟨one_lt_pow₀ hp1 (by omega), fun i _ ↦ ?_⟩
  rcases i with _ | i
  · simp only [pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt hp1]
    exact Nat.pos_of_ne_zero fun h ↦ hpc (Nat.dvd_of_mod_eq_zero h)
  · have hpi : 1 < p ^ (i + 1) := one_lt_pow₀ hp1 (by omega)
    simp [Nat.div_eq_of_lt hpi]

/-- If `z ∈ digitBox p L (c / p)`, then `p * z ∈ digitBox p (L + 1) c` for `0 < p`. -/
theorem mul_mem_digitBox_succ {p L c z : ℕ} (hp : 0 < p)
    (hz : z ∈ digitBox p L (c / p)) : p * z ∈ digitBox p (L + 1) c := by
  rw [mem_digitBox_succ hp, Nat.mul_div_right z hp, Nat.mul_mod_right]
  exact ⟨hz, Nat.zero_le _⟩

/-- If `p ∣ c` and `z ∈ digitBox p L (c / p)`, then `p * z ∈ digitBox p (L + 1) c` when `0 < p`. -/
theorem mul_mem_digitBox_of_dvd {p L c z : ℕ} (hp : 0 < p) (hpc : p ∣ c)
    (hz : z ∈ digitBox p L (c / p)) : p * z ∈ digitBox p (L + 1) c := by
  rw [mem_digitBox_succ hp, Nat.mul_div_right z hp, Nat.mul_mod_right,
    Nat.mod_eq_zero_of_dvd hpc]
  exact ⟨hz, le_rfl⟩

private theorem div_mod_pow_eq {p L i w : ℕ} (hp : 0 < p) (hi : i < L) :
    (w % p ^ L) / p ^ i % p = w / p ^ i % p := by
  have hpi : 0 < p ^ i := pow_pos hp i
  have hsplit : p ^ L = p ^ i * p ^ (L - i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
  have hdiv : (w % (p ^ i * p ^ (L - i))) / p ^ i = (w / p ^ i) % p ^ (L - i) := by
    have hmod_lt :
        p ^ i * ((w / p ^ i) % p ^ (L - i)) + w % p ^ i < p ^ i * p ^ (L - i) := by
      have h1 : (w / p ^ i) % p ^ (L - i) + 1 ≤ p ^ (L - i) :=
        Nat.mod_lt _ (pow_pos hp (L - i))
      calc
        p ^ i * ((w / p ^ i) % p ^ (L - i)) + w % p ^ i
            < p ^ i * ((w / p ^ i) % p ^ (L - i)) + p ^ i :=
          Nat.add_lt_add_left (Nat.mod_lt _ hpi) _
        _ = p ^ i * ((w / p ^ i) % p ^ (L - i) + 1) := by ring
        _ ≤ p ^ i * p ^ (L - i) := Nat.mul_le_mul_left _ h1
    have hdecomp :
        w = (p ^ i * p ^ (L - i)) * ((w / p ^ i) / p ^ (L - i)) +
          (p ^ i * ((w / p ^ i) % p ^ (L - i)) + w % p ^ i) := by
      conv_lhs =>
        rw [← Nat.div_add_mod w (p ^ i), ← Nat.div_add_mod (w / p ^ i) (p ^ (L - i))]
      ring
    conv_lhs => rw [hdecomp, Nat.mul_add_mod]
    rw [Nat.mod_eq_of_lt hmod_lt, Nat.mul_add_div hpi, Nat.div_eq_of_lt (Nat.mod_lt _ hpi),
      add_zero]
  rw [hsplit, hdiv]
  have hdvd : p ∣ p ^ (L - i) := dvd_pow_self p (by omega)
  exact Nat.mod_mod_of_dvd (w / p ^ i) hdvd

private theorem mem_digitBox_top_iff {p L c w : ℕ} (hp : 0 < p) (hc : c < p ^ (L + 1)) :
    w ∈ digitBox p (L + 1) c ↔
      w / p ^ L ≤ c / p ^ L ∧ w % p ^ L ∈ digitBox p L (c % p ^ L) := by
  have hH : 0 < p ^ L := pow_pos hp L
  have hcdiv : c / p ^ L < p := by
    rw [Nat.div_lt_iff_lt_mul hH]
    simpa [pow_succ'] using hc
  simp only [mem_digitBox]
  constructor
  · rintro ⟨hw, hdig⟩
    have hwdiv : w / p ^ L < p := by
      rw [Nat.div_lt_iff_lt_mul hH]
      simpa [pow_succ'] using hw
    have htop := hdig L (Nat.lt_succ_self L)
    rw [Nat.mod_eq_of_lt hwdiv, Nat.mod_eq_of_lt hcdiv] at htop
    refine ⟨htop, Nat.mod_lt w hH, fun i hi ↦ ?_⟩
    rw [div_mod_pow_eq hp hi, div_mod_pow_eq hp hi]
    exact hdig i (Nat.lt_succ_of_lt hi)
  · rintro ⟨htop, hmod_lt, hdig⟩
    have hwdiv : w / p ^ L < p := lt_of_le_of_lt htop hcdiv
    have hw : w < p ^ (L + 1) := by
      rw [pow_succ']
      exact (Nat.div_lt_iff_lt_mul hH).mp hwdiv
    refine ⟨hw, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiL | rfl
    · have hw_eq : (w % p ^ L) / p ^ i % p = w / p ^ i % p := div_mod_pow_eq hp hiL
      have hc_eq : (c % p ^ L) / p ^ i % p = c / p ^ i % p := div_mod_pow_eq hp hiL
      rw [← hw_eq, ← hc_eq]
      exact hdig i hiL
    · rw [Nat.mod_eq_of_lt hwdiv, Nat.mod_eq_of_lt hcdiv]
      exact htop

/-- Any open interval `(x, y)` with `x, y ∈ digitBox p L c` and `y - x > p ^ L / p` contains an
element of `digitBox p L c`. -/
theorem exists_mem_digitBox_Ioo (p L c x y : ℕ) (hp : p.Prime) (hL : 1 ≤ L) (hc : c < p ^ L)
    (hx : x ∈ digitBox p L c) (hy : y ∈ digitBox p L c) (hgap : p ^ L / p < y - x) :
    ∃ z ∈ digitBox p L c, x < z ∧ z < y := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hp0 : 0 < p := hp.pos
  have hH : 0 < p ^ L' := pow_pos hp0 L'
  have hgap' : p ^ L' < y - x := by
    rwa [pow_succ, Nat.mul_div_cancel _ hp0] at hgap
  have hxy : x < y := by omega
  rw [mem_digitBox_top_iff hp0 hc] at hx hy
  rcases hx with ⟨hxq, hxr⟩
  rcases hy with ⟨hyq, hyr⟩
  have hq_le : x / p ^ L' ≤ y / p ^ L' := Nat.div_le_div_right (le_of_lt hxy)
  rcases Nat.eq_or_lt_of_le hq_le with hqeq | hqlt
  · exfalso
    have hxdecomp : p ^ L' * (y / p ^ L') + x % p ^ L' = x := by
      rw [← hqeq, Nat.div_add_mod]
    have hydecomp : p ^ L' * (y / p ^ L') + y % p ^ L' = y := Nat.div_add_mod y (p ^ L')
    have hym : y % p ^ L' < p ^ L' := Nat.mod_lt y hH
    have hsub : y - x < p ^ L' := by
      have h1 : x ≤ y % p ^ L' + p ^ L' * (y / p ^ L') := by omega
      calc
        y - x = (p ^ L' * (y / p ^ L') + y % p ^ L') - (p ^ L' * (y / p ^ L') + x % p ^ L') := by
          rw [hxdecomp, hydecomp]
        _ = y % p ^ L' - x % p ^ L' := Nat.add_sub_add_left _ _ _
        _ < p ^ L' := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hym
    omega
  · by_cases hq2 : x / p ^ L' + 1 < y / p ^ L'
    · refine ⟨(x / p ^ L' + 1) * p ^ L', ?_, ?_, ?_⟩
      · rw [mem_digitBox_top_iff hp0 hc, Nat.mul_div_cancel _ hH, Nat.mul_mod_left]
        exact ⟨le_trans (le_of_lt hq2) hyq, zero_mem_digitBox hp0⟩
      · have hxm : x % p ^ L' < p ^ L' := Nat.mod_lt x hH
        have hxdecomp := Nat.div_add_mod x (p ^ L')
        rw [add_mul, one_mul, mul_comm (x / p ^ L') (p ^ L')]
        omega
      · have hlt : (x / p ^ L' + 1) * p ^ L' < (y / p ^ L') * p ^ L' :=
          Nat.mul_lt_mul_of_pos_right hq2 hH
        have hy_ge : (y / p ^ L') * p ^ L' ≤ y := by
          rw [mul_comm]
          exact Nat.mul_div_le y (p ^ L')
        exact lt_of_lt_of_le hlt hy_ge
    · have hq1 : y / p ^ L' = x / p ^ L' + 1 := by omega
      have hy_ge : (x / p ^ L') * p ^ L' + p ^ L' ≤ y := by
        have h1 : (y / p ^ L') * p ^ L' ≤ y := by
          rw [mul_comm]
          exact Nat.mul_div_le y (p ^ L')
        rw [hq1, add_mul, one_mul] at h1
        exact h1
      by_cases hxr_lt : x % p ^ L' < c % p ^ L'
      · refine ⟨(x / p ^ L') * p ^ L' + c % p ^ L', ?_, ?_, ?_⟩
        · have hcm : c % p ^ L' < p ^ L' := Nat.mod_lt c hH
          rw [mem_digitBox_top_iff hp0 hc, mul_comm (x / p ^ L') (p ^ L'),
            Nat.mul_add_div hH, Nat.div_eq_of_lt hcm, add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hcm]
          exact ⟨hxq, self_mem_digitBox hcm⟩
        · have hxdecomp := Nat.div_add_mod x (p ^ L')
          rw [mul_comm (x / p ^ L') (p ^ L')]
          omega
        · have hcm : c % p ^ L' < p ^ L' := Nat.mod_lt c hH
          omega
      · have hxr_eq : x % p ^ L' = c % p ^ L' := le_antisymm (le_of_mem_digitBox hxr) (by omega)
        by_cases hym_pos : 0 < y % p ^ L'
        · refine ⟨(y / p ^ L') * p ^ L', ?_, ?_, ?_⟩
          · rw [mem_digitBox_top_iff hp0 hc, Nat.mul_div_cancel _ hH, Nat.mul_mod_left]
            exact ⟨hyq, zero_mem_digitBox hp0⟩
          · have hxdecomp : (x / p ^ L') * p ^ L' + x % p ^ L' = x := by
              rw [mul_comm]; exact Nat.div_add_mod x (p ^ L')
            have hxm : x % p ^ L' < p ^ L' := Nat.mod_lt x hH
            rw [hq1, add_mul, one_mul]
            omega
          · have hydecomp : (y / p ^ L') * p ^ L' + y % p ^ L' = y := by
              rw [mul_comm]; exact Nat.div_add_mod y (p ^ L')
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hym_pos) hydecomp.le
        · exfalso
          have hym0 : y % p ^ L' = 0 := Nat.eq_zero_of_not_pos hym_pos
          have hxdecomp : (x / p ^ L') * p ^ L' + x % p ^ L' = x := by
            rw [mul_comm]; exact Nat.div_add_mod x (p ^ L')
          have hydecomp : (y / p ^ L') * p ^ L' = y := by
            have h := Nat.div_add_mod y (p ^ L')
            rw [hym0, add_zero, mul_comm] at h
            exact h
          have hy_eq : (x / p ^ L') * p ^ L' + p ^ L' = y := by
            rw [← hydecomp, hq1, add_mul, one_mul]
          have hxy_le : y ≤ p ^ L' + x := by
            calc
              y = (x / p ^ L') * p ^ L' + p ^ L' := hy_eq.symm
              _ ≤ ((x / p ^ L') * p ^ L' + x % p ^ L') + p ^ L' :=
                Nat.add_le_add_right (Nat.le_add_right _ _) _
              _ = p ^ L' + x := by rw [hxdecomp, add_comm]
          have hsub : y - x ≤ p ^ L' := Nat.sub_le_of_le_add hxy_le
          exact absurd (lt_of_lt_of_le hgap' hsub) (lt_irrefl _)

/-- Consecutive elements of `digitBox p L c` in increasing order differ by at most `p ^ L / p`. -/
theorem gap_bound (p L c : ℕ) (hp : p.Prime) (hL : 1 ≤ L) (hc : c < p ^ L) :
    ∀ i (hi : i + 1 < ((digitBox p L c).sort (· ≤ ·)).length),
      ((digitBox p L c).sort (· ≤ ·))[i + 1] - ((digitBox p L c).sort (· ≤ ·))[i] ≤ p ^ L / p := by
  intro i hi
  by_contra hgap
  push Not at hgap
  set l := (digitBox p L c).sort (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := (digitBox p L c).pairwise_sort (· ≤ ·)
  have hi0 : i < l.length := Nat.lt_of_succ_lt hi
  have hxmem : l[i] ∈ digitBox p L c := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi0)
  have hymem : l[i + 1] ∈ digitBox p L c := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  obtain ⟨z, hzmem, hxz, hzy⟩ :=
    exists_mem_digitBox_Ioo p L c l[i] l[i + 1] hp hL hc hxmem hymem hgap
  have hz_in : z ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hzmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz_in
  rcases le_or_gt j i with hji | hij
  · have hle : l[j] ≤ l[i] := by
      rcases eq_or_lt_of_le hji with rfl | hjlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted j i hj hi0 hjlt
    omega
  · have hle : l[i + 1] ≤ l[j] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h_eq | hilt
      · subst h_eq
        exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted (i + 1) j hi hj hilt
    omega

/-- For `c < p ^ L - p ^ L / p`, no nonzero `S ≤ c` maps every `z ∈ digitBox p L c` into `[0, c]`
under addition modulo `p ^ L`. -/
theorem no_nonzero_translation (p L c S : ℕ) (hp : p.Prime) (hL : 1 ≤ L)
    (hc : c < p ^ L - p ^ L / p) (hSc : S ≤ c)
    (h : ∀ z ∈ digitBox p L c, (z + S) % p ^ L ≤ c) : S = 0 := by
  by_contra hS0
  have hPdiv : 0 < p ^ L / p := by
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    exact pow_pos hp.pos L'
  have hc_lt : c < p ^ L := by omega
  by_cases hScase : S < p ^ L - c
  · have hcc := h c (self_mem_digitBox hc_lt)
    rw [Nat.mod_eq_of_lt (by omega)] at hcc
    omega
  · let A : Finset ℕ := (digitBox p L c).filter (· ≤ c - S)
    let B : Finset ℕ := (digitBox p L c).filter (p ^ L - S ≤ ·)
    have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_digitBox hp.pos, Nat.zero_le _⟩⟩
    have hB : B.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨self_mem_digitBox hc_lt, by omega⟩⟩
    let x := A.max' hA
    let y := B.min' hB
    have hxA : x ∈ A := Finset.max'_mem A hA
    have hyB : y ∈ B := Finset.min'_mem B hB
    have hx_mem : x ∈ digitBox p L c := (Finset.mem_filter.mp hxA).1
    have hx_le : x ≤ c - S := (Finset.mem_filter.mp hxA).2
    have hy_mem : y ∈ digitBox p L c := (Finset.mem_filter.mp hyB).1
    have hy_ge : p ^ L - S ≤ y := (Finset.mem_filter.mp hyB).2
    have hgap : p ^ L / p < y - x := by omega
    obtain ⟨z, hz_mem, hxz, hzy⟩ := exists_mem_digitBox_Ioo p L c x y hp hL hc_lt hx_mem hy_mem hgap
    have hz_gt : c - S < z := by
      by_contra hle
      push Not at hle
      have hzA : z ∈ A := Finset.mem_filter.mpr ⟨hz_mem, hle⟩
      have := Finset.le_max' A z hzA
      omega
    have hz_lt : z < p ^ L - S := by
      by_contra hge
      push Not at hge
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hz_mem, hge⟩
      have := Finset.min'_le B z hzB
      omega
    have hz_mod := h z hz_mem
    rw [Nat.mod_eq_of_lt (by omega)] at hz_mod
    omega

private theorem pow_dvd_of_mem_digitBox {p L c y v : ℕ} (hp : p.Prime) (hv : v ≤ L)
    (hvc : p ^ v ∣ c) (hy : y ∈ digitBox p L c) : p ^ v ∣ y := by
  induction v generalizing L c y with
  | zero => simp
  | succ v ih =>
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    have hpc : p ∣ c := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero v)) hvc
    have hvc' : p ^ v ∣ c / p := by
      rw [pow_succ'] at hvc
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [Nat.mul_div_cancel' hpc])
    rw [mem_digitBox_succ hp.pos] at hy
    have hpy : y % p = 0 := by
      have hm := hy.2
      rw [Nat.mod_eq_zero_of_dvd hpc] at hm
      omega
    have hdiv : p ^ v ∣ y / p := ih (Nat.le_of_succ_le_succ hv) hvc' hy.1
    rw [pow_succ', ← Nat.div_add_mod y p, hpy, add_zero]
    exact Nat.mul_dvd_mul_left p hdiv

private theorem mod_eq_self_of_modEq_digitBox {p L c s y : ℕ} (hp : p.Prime) (hc : c < p ^ L)
    (hs : Nat.Coprime s p) (hmod : s ≡ 1 [MOD p ^ (L - c.factorization p)])
    (hy : y ∈ digitBox p L c) : s * y % p ^ L = y := by
  set v := c.factorization p
  have hvc : p ^ v ∣ c := Nat.ordProj_dvd c p
  have hv_le : v ≤ L := by
    by_cases hc0 : c = 0
    · simp [v, hc0]
    · have hle : p ^ v ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hvc
      exact le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle hc))
  have hvy : p ^ v ∣ y := pow_dvd_of_mem_digitBox hp hv_le hvc hy
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp only [Nat.coprime_zero_left] at hs
      exact absurd hs hp.ne_one
    · exact hpos
  have hs1 : p ^ (L - v) ∣ s - 1 := (Nat.modEq_iff_dvd' hs_pos).mp hmod.symm
  have hP_dvd : p ^ L ∣ (s - 1) * y := by
    have hLsplit : p ^ L = p ^ (L - v) * p ^ v := by
      rw [← pow_add, Nat.sub_add_cancel hv_le]
    rw [hLsplit]
    exact Nat.mul_dvd_mul hs1 hvy
  have hsy_sub : (s - 1) * y = s * y - y := by rw [Nat.sub_mul, one_mul]
  rw [hsy_sub] at hP_dvd
  have hy_le_sy : y ≤ s * y := Nat.le_mul_of_pos_left y hs_pos
  have hmodEq : s * y ≡ y [MOD p ^ L] := ((Nat.modEq_iff_dvd' hy_le_sy).mpr hP_dvd).symm
  rw [mem_digitBox] at hy
  change s * y % p ^ L = y
  rw [hmodEq, Nat.mod_eq_of_lt hy.1]

private theorem two_mul_sum_Icc_one (c : ℕ) :
    2 * ∑ y ∈ Finset.Icc 1 c, y = c * (c + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hIcc : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.mul_add, ih]
    ring

private theorem mul_add_mod_mul_eq {p P' r u : ℕ} (hr : r < p) :
    (r + p * u) % (p * P') = r + p * (u % P') := by
  rcases Nat.eq_zero_or_pos P' with rfl | hP'
  · simp
  · have hlt : r + p * (u % P') < p * P' := by
      have hu : u % P' + 1 ≤ P' := Nat.mod_lt u hP'
      calc
        r + p * (u % P') < p + p * (u % P') := Nat.add_lt_add_right hr _
        _ = p * (u % P' + 1) := by ring
        _ ≤ p * P' := Nat.mul_le_mul_left p hu
    have hdecomp : r + p * u = (p * P') * (u / P') + (r + p * (u % P')) := by
      conv_lhs => rw [← Nat.div_add_mod u P']
      ring
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem digitBox_stabilizer_base (p c s : ℕ) (hp : p.Prime) (hc0 : 0 < c)
    (hc : c < p - 1) (hs : Nat.Coprime s p)
    (hstab : ∀ y ∈ digitBox p 1 c, y ≠ 0 → 1 ≤ s * y % p ^ 1 ∧ s * y % p ^ 1 ≤ c) :
    s ≡ 1 [MOD p ^ (1 - c.factorization p)] := by
  have hcp : c < p := by omega
  have hndvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc0 hcp
  have hfac : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  rw [hfac, Nat.sub_zero, pow_one]
  let I : Finset ℕ := Finset.Icc 1 c
  let f : ℕ → ℕ := fun y ↦ s * y % p
  have hmem_box : ∀ y ∈ I, y ∈ digitBox p 1 c ∧ y ≠ 0 := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    refine ⟨?_, by omega⟩
    rw [mem_digitBox, pow_one]
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcp]
    exact hy.2
  have himage_sub : I.image f ⊆ I := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨hybox, hy0⟩ := hmem_box y hy
    have hst := hstab y hybox hy0
    rw [pow_one] at hst
    exact Finset.mem_Icc.mpr hst
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hy₁ hy₂
    have hmod : s * y₁ ≡ s * y₂ [MOD p] := heq
    have hcancel : ∀ a b, a ≤ b → b < p → s * a ≡ s * b [MOD p] → a = b := by
      intro a b hab hbp hcon
      have hdvd : p ∣ s * (b - a) := by
        have hle : s * a ≤ s * b := Nat.mul_le_mul_left s hab
        have hsub : s * b - s * a = s * (b - a) := (Nat.mul_sub_left_distrib s b a).symm
        rw [← hsub]
        exact (Nat.modEq_iff_dvd' hle).mp hcon
      have hdvd' : p ∣ b - a := (hs.symm.dvd_of_dvd_mul_left hdvd)
      have hba : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
    rcases le_total y₁ y₂ with h12 | h21
    · exact hcancel y₁ y₂ h12 (by omega) hmod
    · exact (hcancel y₂ y₁ h21 (by omega) hmod.symm).symm
  have himage_eq : I.image f = I :=
    Finset.eq_of_subset_of_card_le himage_sub (by rw [Finset.card_image_of_injOn hinj])
  have hsum_eq : ∑ y ∈ I, f y = ∑ y ∈ I, y := by
    have h1 : ∑ w ∈ I.image f, w = ∑ y ∈ I, f y :=
      Finset.sum_image fun _ hx _ hy h ↦ hinj hx hy h
    rw [← h1, himage_eq]
  have hsum_mod : (∑ y ∈ I, y) % p = (s * ∑ y ∈ I, y) % p := by
    calc
      (∑ y ∈ I, y) % p = (∑ y ∈ I, s * y % p) % p := by rw [← hsum_eq]
      _ = (∑ y ∈ I, s * y) % p := (Finset.sum_nat_mod I p (fun y ↦ s * y)).symm
      _ = (s * ∑ y ∈ I, y) % p := by rw [Finset.mul_sum]
  have h2_mod : (c * (c + 1)) % p = (s * (c * (c + 1))) % p := by
    have hnat : c * (c + 1) = 2 * ∑ y ∈ I, y := (two_mul_sum_Icc_one c).symm
    have hmul : s * (c * (c + 1)) = 2 * (s * ∑ y ∈ I, y) := by rw [hnat]; ring
    calc
      (c * (c + 1)) % p = (2 * ∑ y ∈ I, y) % p := by rw [hnat]
      _ = (2 % p * ((∑ y ∈ I, y) % p)) % p := Nat.mul_mod _ _ _
      _ = (2 % p * ((s * ∑ y ∈ I, y) % p)) % p := by rw [hsum_mod]
      _ = (2 * (s * ∑ y ∈ I, y)) % p := (Nat.mul_mod _ _ _).symm
      _ = (s * (c * (c + 1))) % p := by rw [← hmul]
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp only [Nat.coprime_zero_left] at hs
      exact absurd hs hp.ne_one
    · exact hpos
  have hdvd : p ∣ (s - 1) * (c * (c + 1)) := by
    have hle : c * (c + 1) ≤ s * (c * (c + 1)) := Nat.le_mul_of_pos_left _ hs_pos
    have hsub : s * (c * (c + 1)) - c * (c + 1) = (s - 1) * (c * (c + 1)) := by
      rw [Nat.sub_mul, one_mul]
    rw [← hsub]
    exact (Nat.modEq_iff_dvd' hle).mp h2_mod
  have hndvd_prod : ¬ p ∣ c * (c + 1) := by
    rw [hp.dvd_mul]
    rintro (h1 | h2)
    · exact hndvd h1
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos c) (by omega) h2
  have hdvd_s1 : p ∣ s - 1 := (hp.dvd_mul.mp hdvd).resolve_right hndvd_prod
  exact ((Nat.modEq_iff_dvd' hs_pos).mpr hdvd_s1).symm

/-- The digit-box stabilizer theorem: for `1 ≤ L`, `0 < c < p ^ L - p ^ L / p`, and
`Nat.Coprime s p`, multiplication by `s` modulo `p ^ L` maps `digitBox p L c \ {0}` into
`{1, ..., c}` if and only if `s ≡ 1 [MOD p ^ (L - c.factorization p)]`. -/
theorem digitBox_stabilizer (p L c s : ℕ) (hp : p.Prime) (hL : 1 ≤ L) (hc0 : 0 < c)
    (hc : c < p ^ L - p ^ L / p) (hs : Nat.Coprime s p) :
    (∀ y ∈ digitBox p L c, y ≠ 0 → 1 ≤ s * y % p ^ L ∧ s * y % p ^ L ≤ c) ↔
      s ≡ 1 [MOD p ^ (L - c.factorization p)] := by
  constructor
  · intro hstab
    induction L, hL using Nat.le_induction generalizing c with
    | base =>
      rw [pow_one, Nat.div_self hp.pos] at hc
      exact digitBox_stabilizer_base p c s hp hc0 hc hs hstab
    | succ L hL ih =>
      set P' := p ^ L
      set P := p ^ (L + 1)
      have hP_eq : P = p * P' := pow_succ' p L
      have hP'pos : 0 < P' := pow_pos hp.pos L
      have hPpos : 0 < P := pow_pos hp.pos (L + 1)
      have hc_lt : c < P := by
        have : 0 < P / p := by
          rw [hP_eq, Nat.mul_div_right P' hp.pos]
          exact hP'pos
        omega
      set c₀ := c % p
      set C := c / p
      have hc_decomp : c = c₀ + p * C := by
        rw [add_comm, Nat.div_add_mod c p]
      have hC_bound : C < P' - P' / p := by
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
        have hP'eq : P' = p * p ^ L' := pow_succ' p L'
        have hPdiv : (p * P') / p = P' := Nat.mul_div_right P' hp.pos
        have hP'div : (p * p ^ L') / p = p ^ L' := Nat.mul_div_right (p ^ L') hp.pos
        have hpC : p * C ≤ c := Nat.mul_div_le c p
        have hbound : p * C < p * (P' - P' / p) := by
          calc
            p * C ≤ c := hpC
            _ < P - P / p := hc
            _ = p * P' - P' := by rw [hP_eq, hPdiv]
            _ = p * (p * p ^ L') - p * p ^ L' := by rw [hP'eq]
            _ = p * (p * p ^ L' - p ^ L') := by rw [Nat.mul_sub_left_distrib]
            _ = p * (P' - P' / p) := by rw [← hP'eq, hP'eq, hP'div]
        exact (Nat.mul_lt_mul_left hp.pos).mp hbound
      have hC_stab : ∀ z ∈ digitBox p L C, z ≠ 0 →
          1 ≤ s * z % P' ∧ s * z % P' ≤ C := by
        intro z hz hz0
        have hpz : p * z ∈ digitBox p (L + 1) c := mul_mem_digitBox_succ hp.pos hz
        have hpz0 : p * z ≠ 0 := mul_ne_zero hp.ne_zero hz0
        have hst := hstab (p * z) hpz hpz0
        have hmul : s * (p * z) % P = p * (s * z % P') := by
          rw [hP_eq, ← mul_assoc, mul_comm s p, mul_assoc, Nat.mul_mod_mul_left]
        rw [hmul] at hst
        refine ⟨?_, ?_⟩
        · exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hst
        · have hc₀_lt : c₀ < p := Nat.mod_lt c hp.pos
          by_contra hgt
          push Not at hgt
          have h1 : p * (C + 1) ≤ p * (s * z % P') := Nat.mul_le_mul_left p hgt
          have h2 : p * (C + 1) = p * C + p := Nat.mul_succ p C
          omega
      by_cases hc₀_zero : c₀ = 0
      · have hC0 : 0 < C := by
          rcases Nat.eq_zero_or_pos C with h0 | hpos
          · exfalso
            rw [h0, mul_zero, hc₀_zero, add_zero] at hc_decomp
            omega
          · exact hpos
        have ihC := ih C hC0 hC_bound hC_stab
        have hfac : c.factorization p = 1 + C.factorization p := by
          have hc_eq : c = p * C := by omega
          rw [hc_eq, Nat.factorization_mul hp.ne_zero hC0.ne']
          simp [hp.factorization_self]
        have hfac_le : c.factorization p ≤ L + 1 := by
          have hvc : p ^ c.factorization p ∣ c := Nat.ordProj_dvd c p
          have hle : p ^ c.factorization p ≤ c := Nat.le_of_dvd hc0 hvc
          exact le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle hc_lt))
        have hexp : L + 1 - c.factorization p = L - C.factorization p := by omega
        rwa [hexp]
      · have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero hc₀_zero
        have hndvd : ¬ p ∣ c := fun h ↦ hc₀_zero (Nat.mod_eq_zero_of_dvd h)
        have hfac : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hfac, Nat.sub_zero]
        let s' := s % P
        have hs'_mod : s ≡ s' [MOD P] := (Nat.mod_modEq s P).symm
        have hs'_lt : s' < P := Nat.mod_lt s hPpos
        have hs'_cop : Nat.Coprime s' p := by
          have hpP : p ∣ P := dvd_pow_self p (Nat.succ_ne_zero L)
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd s hpP,
            ← Nat.gcd_rec, Nat.gcd_comm]
          exact hs
        have hstab' : ∀ y ∈ digitBox p (L + 1) c, y ≠ 0 →
            1 ≤ s' * y % P ∧ s' * y % P ≤ c := by
          intro y hy hy0
          have hcongr : s' * y % P = s * y % P := hs'_mod.symm.mul_right y
          rw [hcongr]
          exact hstab y hy hy0
        have hC_fix : ∀ z ∈ digitBox p L C, s' * z % P' = z := by
          intro z hz
          have hpP' : P' ∣ P := by rw [hP_eq]; exact dvd_mul_left P' p
          have hs'P' : s' ≡ s [MOD P'] := hs'_mod.symm.of_dvd hpP'
          rw [hs'P'.mul_right z]
          rcases Nat.eq_zero_or_pos C with hC0 | hCpos
          · have hz0 : z ≤ 0 := hC0 ▸ le_of_mem_digitBox hz
            have : z = 0 := by omega
            simp [this]
          · have ihC := ih C hCpos hC_bound hC_stab
            have hC_lt : C < P' := by
              have hP'div : 0 < P' / p := by
                obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
                dsimp only [P']
                rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
                exact pow_pos hp.pos L'
              omega
            exact mod_eq_self_of_modEq_digitBox hp hC_lt hs ihC hz
        let s₀ := s' % p
        let S := s' / p
        have hs'_decomp : s' = s₀ + p * S := by rw [add_comm, Nat.div_add_mod s' p]
        have hs₀_lt : s₀ < p := Nat.mod_lt s' hp.pos
        have hs₀_pos : 0 < s₀ := by
          refine Nat.pos_of_ne_zero fun h0 ↦ ?_
          have hp_dvd_s' : p ∣ s' := Nat.dvd_of_mod_eq_zero h0
          exact hp.not_dvd_one (hs'_cop ▸ Nat.dvd_gcd hp_dvd_s' dvd_rfl)
        have hS_lt : S < P' := by
          rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← hP_eq]
          exact hs'_lt
        have hR_zero : ∀ a ∈ Finset.Icc 1 c₀, (S * a + (s₀ * a) / p) % P' = 0 := by
          intro a ha
          rw [Finset.mem_Icc] at ha
          have ha_lt_p : a < p := lt_of_le_of_lt ha.2 (Nat.mod_lt c hp.pos)
          let r_a := (s₀ * a) % p
          let e_a := (s₀ * a) / p
          have hra_lt : r_a < p := Nat.mod_lt _ hp.pos
          have hsa_decomp : s₀ * a = r_a + p * e_a := by rw [add_comm, Nat.div_add_mod _ p]
          have htrans : ∀ z ∈ digitBox p L C, (z + (S * a + e_a)) % P' ≤ C := by
            intro z hz
            have hapz : a + p * z ∈ digitBox p (L + 1) c := by
              rw [mem_digitBox_succ hp.pos, add_comm, Nat.mul_add_div hp.pos,
                Nat.div_eq_of_lt ha_lt_p, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt_p]
              exact ⟨hz, ha.2⟩
            have hapz0 : a + p * z ≠ 0 := by omega
            have hst := (hstab' (a + p * z) hapz hapz0).2
            have hmul_eq : s' * (a + p * z) = r_a + p * (s' * z + S * a + e_a) := by
              calc
                s' * (a + p * z) = (s₀ + p * S) * (a + p * z) := by rw [hs'_decomp]
                _ = s₀ * a + p * ((s₀ + p * S) * z + S * a) := by ring
                _ = (r_a + p * e_a) + p * (s' * z + S * a) := by rw [hsa_decomp, hs'_decomp]
                _ = r_a + p * (s' * z + S * a + e_a) := by ring
            have hmod_P : s' * (a + p * z) % P = r_a + p * ((s' * z + S * a + e_a) % P') := by
              rw [hmul_eq, hP_eq, mul_add_mod_mul_eq hra_lt]
            rw [hmod_P] at hst
            have hdiv_le : (r_a + p * ((s' * z + S * a + e_a) % P')) / p ≤ c / p :=
              Nat.div_le_div_right hst
            rw [add_comm r_a, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hra_lt, add_zero] at hdiv_le
            have hcongr : (s' * z + S * a + e_a) % P' = (z + (S * a + e_a)) % P' := by
              calc
                (s' * z + S * a + e_a) % P'
                    = (s' * z + (S * a + e_a)) % P' := by rw [add_assoc]
                _ = ((s' * z) % P' + (S * a + e_a) % P') % P' := Nat.add_mod _ _ _
                _ = (z % P' + (S * a + e_a) % P') % P' := by
                  rw [hC_fix z hz, Nat.mod_eq_of_lt ((mem_digitBox.mp hz).1)]
                _ = (z + (S * a + e_a)) % P' := (Nat.add_mod _ _ _).symm
            rwa [← hcongr]
          let R_a := (S * a + e_a) % P'
          have hRa_le : R_a ≤ C := by
            have := htrans 0 (zero_mem_digitBox hp.pos)
            simpa [R_a] using this
          have hRa_trans : ∀ z ∈ digitBox p L C, (z + R_a) % P' ≤ C := by
            intro z hz
            have h1 := htrans z hz
            have h2 : (z + R_a) % P' = (z + (S * a + e_a)) % P' :=
              Nat.add_mod_mod z (S * a + e_a) P'
            rwa [h2]
          exact no_nonzero_translation p L C R_a hp hL hC_bound hRa_le hRa_trans
        have hS0 : S = 0 := by
          have h1 := hR_zero 1 (Finset.mem_Icc.mpr ⟨le_rfl, hc₀_pos⟩)
          have he1 : (s₀ * 1) / p = 0 := Nat.div_eq_of_lt (by simpa using hs₀_lt)
          rw [mul_one, he1, add_zero, Nat.mod_eq_of_lt hS_lt] at h1
          exact h1
        have he_zero : ∀ a ∈ Finset.Icc 1 c₀, (s₀ * a) / p = 0 := by
          intro a ha
          have ha_lt_p : a < p := lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 (Nat.mod_lt c hp.pos)
          have hr := hR_zero a ha
          rw [hS0, zero_mul, zero_add] at hr
          have he_lt : (s₀ * a) / p < P' := by
            rw [Nat.div_lt_iff_lt_mul hp.pos]
            have hp_le_P' : p ≤ P' := by
              calc
                p = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ L := Nat.pow_le_pow_right hp.pos hL
            calc
              s₀ * a < p * p := Nat.mul_lt_mul'' hs₀_lt ha_lt_p
              _ ≤ P' * p := Nat.mul_le_mul_right p hp_le_P'
          rwa [Nat.mod_eq_of_lt he_lt] at hr
        have hs₀c₀_lt : s₀ * c₀ < p := by
          have hec₀ := he_zero c₀ (Finset.mem_Icc.mpr ⟨hc₀_pos, le_rfl⟩)
          exact (Nat.div_eq_zero_iff_lt hp.pos).mp hec₀
        have hs'_eq_s₀ : s' = s₀ := by rw [hs'_decomp, hS0, mul_zero, add_zero]
        have hC_lt : C < P' := by
          have hP'div : 0 < P' / p := by
            obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
            dsimp only [P']
            rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
            exact pow_pos hp.pos L'
          omega
        have hC_fix_C : s' * C % P' = C := hC_fix C (self_mem_digitBox hC_lt)
        have hsc_le : s₀ * c₀ + p * C ≤ c := by
          have hst := (hstab' c (self_mem_digitBox hc_lt) hc0.ne').2
          have hmul_c : s' * c = s₀ * c₀ + p * (s' * C) := by
            rw [hc_decomp, hs'_eq_s₀]
            ring
          have hmod_c : s' * c % P = s₀ * c₀ + p * C := by
            rw [hmul_c, hP_eq, mul_add_mod_mul_eq hs₀c₀_lt, hC_fix_C]
          rwa [hmod_c] at hst
        have hs₀c₀_le : s₀ * c₀ ≤ c₀ := by omega
        have hs₀_le_1 : s₀ ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ s₀ := by omega
          have hmul2 : 2 * c₀ ≤ s₀ * c₀ := Nat.mul_le_mul_right c₀ h2
          omega
        have hs₀1 : s₀ = 1 := by omega
        have hs'1 : s' = 1 := by rw [hs'_eq_s₀, hs₀1]
        exact hs'_mod.trans (by rw [hs'1])
  · intro hmod y hy hy0
    have hc_lt : c < p ^ L := by
      have : 0 < p ^ L / p := by
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
        exact pow_pos hp.pos L'
      omega
    rw [mod_eq_self_of_modEq_digitBox hp hc_lt hs hmod hy]
    exact ⟨Nat.pos_of_ne_zero hy0, le_of_mem_digitBox hy⟩

end Papers.arxiv_2606_22997
