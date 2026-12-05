module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Sharp $p$-adic Extrema
   and Least Extremal Rows for Restricted Binomial GCDs", arXiv:2610.01328,
   https://arxiv.org/abs/2610.01328. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2610_01328.UpperBound

import Mathlib.Data.ZMod.Units

/-!
# Restricted Binomial GCDs: Constructive Attainment and Least Extremal Row

This module formalizes Sections 4 and 5 ( and ) of
John Fairfax-Ball, *Sharp $p$-adic Extrema and Least Extremal Rows for Restricted Binomial GCDs*
(`arXiv:2610.01328`), proving constructive attainment of the sharp upper bound
$\mathrm{minPowGt}\,p\,m$ in both regimes $r_p(m) = 1$ and $r_p(m) \ge 2$, combining them into
the sharp maximum theorem, and
defining the extremal row set $\mathcal{E}_{p,m}$ and least extremal row $T_p(m)$.

## Main declarations

* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_mul_prime`: attainment in the
  $r_p(m) = 1$ regime via the row $N = m p$.
* `RestrictedBinomialGcd.leadingBlock_spec`: leading base-$p$ block decomposition $m = A P + c$
  with $P = p^{r-1}$, $1 \le A \le p - 1$, and $1 \le c < P$ when
  $r = \mathrm{minPowGt}\,p\,m \ge 2$ and $p \nmid m$.
* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_pow_add`: admissibility and exact
  valuation $v_p(G(A p^L + c; m)) = r$ for
  $L \equiv r - 1 \pmod{\mathrm{ord}_m(p)}$, $L \ge 2r - 2$, and $L > r - 1$.
* `RestrictedBinomialGcd.exists_extremalRow_constructive`: constructive existence of an admissible
  row attaining $v_p(G(N; m)) = \mathrm{minPowGt}\,p\,m$.
* `RestrictedBinomialGcd.isGreatest_padicValNat_restrictedBinomGcd`: exact maximum
  `IsGreatest` formulation of .
* `RestrictedBinomialGcd.extremalRows`, `RestrictedBinomialGcd.extremalRows_def`,
  `RestrictedBinomialGcd.mem_extremalRows`, `RestrictedBinomialGcd.extremalRows_nonempty`:
  extremal row set $\mathcal{E}_{p,m}$ and its nonemptiness.
* `RestrictedBinomialGcd.leastExtremalRow`, `RestrictedBinomialGcd.leastExtremalRow_def`,
  `RestrictedBinomialGcd.leastExtremalRow_mem`, `RestrictedBinomialGcd.leastExtremalRow_le`,
  `RestrictedBinomialGcd.isLeast_extremalRows`, `RestrictedBinomialGcd.leastExtremalRow_eq_iff`,
  `RestrictedBinomialGcd.isAdmissibleRow_leastExtremalRow`,
  `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_leastExtremalRow`:
  least extremal row $T_p(m) = \min \mathcal{E}_{p,m}$ and its minimality API.

## Source correspondence

* `main.tex`:
  * Proposition: `padicValNat_restrictedBinomGcd_mul_prime`.
  * Proposition: `leadingBlock_spec`,
    `padicValNat_restrictedBinomGcd_pow_add`.
  * Theorem: `exists_extremalRow_constructive`,
    `isGreatest_padicValNat_restrictedBinomGcd`.
  * Definition: `extremalRows`, `extremalRows_def`, `mem_extremalRows`,
    `extremalRows_nonempty`, `leastExtremalRow`, `leastExtremalRow_def`, `leastExtremalRow_mem`,
    `leastExtremalRow_le`, `isLeast_extremalRows`, `leastExtremalRow_eq_iff`,
    `isAdmissibleRow_leastExtremalRow`, `padicValNat_restrictedBinomGcd_leastExtremalRow`.

## Formalization Notes

None.
-/

public section

namespace RestrictedBinomialGcd

open scoped Finset

/-! ### Constructive Attainment in the $r_p(m) = 1$ Regime -/

/-- Attainment when $r_p(m) = 1$: for a prime $p$, $m \ge 2$ with $p \nmid m$, and
$\mathrm{minPowGt}\,p\,m = 1$, the admissible row $N = m p$ satisfies $v_p(G(m p; m)) = 1$. -/
theorem padicValNat_restrictedBinomGcd_mul_prime {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : ¬ p ∣ m) (hr : minPowGt p m = 1) :
    padicValNat p (restrictedBinomGcd (m * p) m) = 1 := by
  have hm1 : 1 ≤ m := by omega
  have hN : IsAdmissibleRow m (m * p) := IsAdmissibleRow.mul (by omega) hp.two_le
  have hupper : padicValNat p (restrictedBinomGcd (m * p) m) ≤ 1 := by
    simpa only [hr] using padicValNat_restrictedBinomGcd_le_minPowGt hp hm hN
  have hm_lt_p : m < p := (minPowGt_eq_one_iff hp.one_lt m).mp hr
  have hlower : 1 ≤ padicValNat p (restrictedBinomGcd (m * p) m) := by
    rw [le_padicValNat_restrictedBinomGcd_iff hp hm1 hN]
    intro k hk0 hkp hmk
    obtain ⟨d, rfl⟩ := hmk
    have hd0 : 0 < d := Nat.pos_of_mul_pos_left hk0
    have hdp : d < p := Nat.lt_of_mul_lt_mul_left hkp
    have hndvd_md : ¬ p ∣ m * d :=
      mt hp.dvd_mul.mp (not_or.mpr ⟨hpm, Nat.not_dvd_of_pos_of_lt hd0 hdp⟩)
    have hndvd_mpd : ¬ p ∣ m * (p - d) :=
      mt hp.dvd_mul.mp
        (not_or.mpr ⟨hpm, Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hdp) (Nat.sub_lt hp.pos hd0)⟩)
    have hsum : m * d + m * (p - d) = m * p := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hdp.le]
    have hsum_lt : m * d + m * (p - d) < p ^ 2 := by
      rw [hsum, sq]
      exact Nat.mul_lt_mul_of_pos_right hm_lt_p hp.pos
    have hmod_md : 0 < (m * d) % p :=
      Nat.pos_of_ne_zero (fun h ↦ hndvd_md (Nat.dvd_of_mod_eq_zero h))
    have hmod_mpd : 0 < (m * (p - d)) % p :=
      Nat.pos_of_ne_zero (fun h ↦ hndvd_mpd (Nat.dvd_of_mod_eq_zero h))
    have hdvd_sum : p ∣ (m * d) % p + (m * (p - d)) % p := by
      have hdiv : p ∣ m * d + m * (p - d) := by
        rw [hsum]
        exact dvd_mul_left p m
      rwa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero] at hdiv
    have hcarry1 : p ^ 1 ≤ (m * d) % p ^ 1 + (m * (p - d)) % p ^ 1 := by
      simpa only [pow_one] using Nat.le_of_dvd (add_pos hmod_md hmod_mpd) hdvd_sum
    have hsub : m * p - m * d = m * (p - d) := (Nat.mul_sub_left_distrib m p d).symm
    rw [padicValNat_choose_eq_radixCarry hp hkp.le, hsub,
      radixCarry_eq_card_Ico_of_add_lt_pow hp.two_le hsum_lt]
    exact Finset.card_pos.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩, hcarry1⟩⟩
  exact le_antisymm hupper hlower

/-! ### Leading-Block Decomposition and Constructive Attainment when $r_p(m) \ge 2$ -/

/-- Leading base-$p$ block decomposition when $p$ is prime, $p \nmid m$, and
$r = \mathrm{minPowGt}\,p\,m \ge 2$: putting $P = p^{r-1}$, $A = m / P$, and $c = m \bmod P$,
one has $m = A P + c$, $1 \le A \le p - 1$, and $1 \le c < P$. -/
theorem leadingBlock_spec {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hr : 2 ≤ minPowGt p m) :
    let P := p ^ (minPowGt p m - 1)
    let A := m / P
    let c := m % P
    m = A * P + c ∧ 1 ≤ A ∧ A ≤ p - 1 ∧ 1 ≤ c ∧ c < P := by
  intro P A c
  have hP_pos : 0 < P := pow_pos hp.pos _
  have hP_le : P ≤ m := pow_pred_minPowGt_le hp.one_lt hr
  have hm_lt : m < p ^ minPowGt p m := lt_pow_minPowGt hp.one_lt m
  have hm_lt' : m < P * p := by
    have hpow : p ^ minPowGt p m = P * p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rwa [hpow] at hm_lt
  have hA1 : 1 ≤ A := Nat.div_pos hP_le hP_pos
  have hAp : A ≤ p - 1 :=
    Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm P p ▸ hm_lt'))
  have hc1 : 1 ≤ c := by
    refine Nat.pos_of_ne_zero fun hc0 ↦ hpm ?_
    have hP_dvd : P ∣ m := Nat.dvd_of_mod_eq_zero hc0
    have hp_dvd_P : p ∣ P := dvd_pow_self p (by omega)
    exact hp_dvd_P.trans hP_dvd
  exact ⟨(Nat.div_add_mod' m P).symm, hA1, hAp, hc1, Nat.mod_lt m hP_pos⟩

private lemma add_div_add_mod_eq {x y S A₀ c : ℕ} (hS : 0 < S) (hc : c < S)
    (huv : x % S + y % S < S) (hsum : x + y = A₀ * S + c) :
    x / S + y / S = A₀ ∧ x % S + y % S = c := by
  have hmod : (x + y) % S = (A₀ * S + c) % S := congrArg (· % S) hsum
  rw [Nat.add_mod_of_add_mod_lt huv, Nat.mul_add_mod', Nat.mod_eq_of_lt hc] at hmod
  have hx := (Nat.div_add_mod' x S).symm
  have hy := (Nat.div_add_mod' y S).symm
  have hmul : (x / S + y / S) * S + (x % S + y % S) = A₀ * S + c := by
    calc
      (x / S + y / S) * S + (x % S + y % S) = (x / S * S + x % S) + (y / S * S + y % S) := by ring
      _ = x + y := by rw [← hx, ← hy]
      _ = A₀ * S + c := hsum
  rw [hmod] at hmul
  exact ⟨Nat.eq_of_mul_eq_mul_right hS (Nat.add_right_cancel hmul), hmod⟩

private lemma not_split_modEq {m S D x y A' B' u v A₀ c : ℕ}
    (hm0 : 0 < m) (hD0 : 0 < D) (hx0 : 0 < x) (hy0 : 0 < y)
    (hmx : m ∣ x) (hS_mod : S ≡ D [MOD m])
    (hx_eq : x = A' * S + u) (hy_eq : y = B' * S + v)
    (hA_sum : A' + B' = A₀) (huv_sum : u + v = c) (hm_eq : A₀ * D + c = m) :
    False := by
  have hcongr : A' * D + u ≡ 0 [MOD m] := by
    have h1 : A' * D + u ≡ A' * S + u [MOD m] := (hS_mod.symm.mul_left A').add_right u
    rw [← hx_eq] at h1
    exact h1.trans hmx.modEq_zero_nat
  have hdvd : m ∣ A' * D + u := Nat.modEq_zero_iff_dvd.mp hcongr
  have htot : (A' * D + u) + (B' * D + v) = m := by
    calc
      (A' * D + u) + (B' * D + v) = (A' + B') * D + (u + v) := by ring
      _ = A₀ * D + c := by rw [hA_sum, huv_sum]
      _ = m := hm_eq
  obtain ⟨t, ht⟩ := hdvd
  have ht_le : t ≤ 1 := by
    by_contra! ht2
    have hge : m * 2 ≤ m * t := Nat.mul_le_mul_left m ht2
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le with rfl | rfl
  · rw [Nat.mul_zero] at ht
    have hA'0 : A' = 0 := by
      rcases Nat.mul_eq_zero.mp (by omega : A' * D = 0) with h | h
      · exact h
      · omega
    have hu0 : u = 0 := by omega
    rw [hx_eq, hA'0, hu0, Nat.zero_mul, Nat.zero_add] at hx0
    exact hx0.false
  · rw [Nat.mul_one] at ht
    have hB'v : B' * D + v = 0 := by omega
    have hB'0 : B' = 0 := by
      rcases Nat.mul_eq_zero.mp (by omega : B' * D = 0) with h | h
      · exact h
      · omega
    have hv0 : v = 0 := by omega
    rw [hy_eq, hB'0, hv0, Nat.zero_mul, Nat.zero_add] at hy0
    exact hy0.false

private lemma radixCarry_ge_minPowGt_of_pow_add {p m L x y : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (hr : 2 ≤ minPowGt p m)
    (hpL_mod : p ^ L ≡ p ^ (minPowGt p m - 1) [MOD m])
    (hL_ge : 2 * minPowGt p m - 2 ≤ L) (hL_gt : minPowGt p m - 1 < L)
    (hx0 : 0 < x) (hy0 : 0 < y) (hmx : m ∣ x)
    (hxy : x + y = (m / p ^ (minPowGt p m - 1)) * p ^ L + m % p ^ (minPowGt p m - 1)) :
    minPowGt p m ≤ Nat.radixCarry p x y := by
  set r := minPowGt p m
  set P := p ^ (r - 1)
  set A := m / P
  set c := m % P
  obtain ⟨hm_eq, _, hAp, _, hcP⟩ :=
    show m = A * P + c ∧ 1 ≤ A ∧ A ≤ p - 1 ∧ 1 ≤ c ∧ c < P from leadingBlock_spec hp hpm hr
  have hm0 : 0 < m := by omega
  have hP_pos : 0 < P := pow_pos hp.pos (r - 1)
  have hpL_pos : 0 < p ^ L := pow_pos hp.pos L
  have hP_lt_pL : P < p ^ L := Nat.pow_lt_pow_right hp.one_lt hL_gt
  have hc_lt_pL : c < p ^ L := hcP.trans hP_lt_pL
  have hcarry_L : p ^ L ≤ x % p ^ L + y % p ^ L := by
    by_contra! hlt_L
    obtain ⟨hdiv, hmod⟩ := add_div_add_mod_eq hpL_pos hc_lt_pL hlt_L hxy
    exact not_split_modEq hm0 hP_pos hx0 hy0 hmx hpL_mod
      (Nat.div_add_mod' x (p ^ L)).symm (Nat.div_add_mod' y (p ^ L)).symm
      hdiv hmod hm_eq.symm
  have hAp1 : A + 1 ≤ p := by
    have hpos : 0 < p := hp.pos
    omega
  have hxy_lt : x + y < p ^ (L + 1) := by
    calc
      x + y = A * p ^ L + c := hxy
      _ < A * p ^ L + p ^ L := Nat.add_lt_add_left hc_lt_pL _
      _ = (A + 1) * p ^ L := by ring
      _ ≤ p * p ^ L := Nat.mul_le_mul_right _ hAp1
      _ = p ^ (L + 1) := (pow_succ' p L).symm
  rw [radixCarry_eq_card_Ico_of_add_lt_pow hp.two_le hxy_lt]
  by_contra! hlt_r
  set S := (Finset.Ico 1 (L + 1)).filter (fun i ↦ p ^ i ≤ x % p ^ i + y % p ^ i)
  have hS_le : S.card ≤ r - 1 := Nat.le_sub_one_of_lt hlt_r
  have hS_lt_L : S.card < L := Nat.lt_of_le_of_lt hS_le hL_gt
  set T := Finset.Ico 1 (L + 1) \ S
  have hS_sub : S ⊆ Finset.Ico 1 (L + 1) := Finset.filter_subset _ _
  have hT_pos : 0 < T.card := by
    rw [Finset.card_sdiff_of_subset hS_sub, Nat.card_Ico, Nat.add_sub_cancel]
    exact Nat.sub_pos_of_lt hS_lt_L
  have hT_ne : T.Nonempty := Finset.card_pos.mp hT_pos
  set s := T.max' hT_ne
  have hs_mem : s ∈ T := Finset.max'_mem T hT_ne
  obtain ⟨hs_ico, hs_not_S⟩ := Finset.mem_sdiff.mp hs_mem
  have hs_le_L : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs_ico).2
  have hL1 : 1 ≤ L := by omega
  have hL_in_S : L ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hL1, Nat.lt_succ_self L⟩, hcarry_L⟩
  have hs_ne_L : s ≠ L := fun h ↦ hs_not_S (h ▸ hL_in_S)
  have hs_lt_L : s < L := lt_of_le_of_ne hs_le_L hs_ne_L
  have h_tail_sub : Finset.Ico (s + 1) (L + 1) ⊆ S := by
    intro i hi
    have hi1 : s + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi2 : i < L + 1 := (Finset.mem_Ico.mp hi).2
    have hi_ico : i ∈ Finset.Ico 1 (L + 1) := Finset.mem_Ico.mpr ⟨by omega, hi2⟩
    by_contra hiS
    have his : i ≤ s := Finset.le_max' T i (Finset.mem_sdiff.mpr ⟨hi_ico, hiS⟩)
    omega
  set l := L - s
  have hsl_eq : s + l = L := Nat.add_sub_of_le hs_lt_L.le
  have hl_le : l ≤ r - 1 := by
    have hcard_le : (Finset.Ico (s + 1) (L + 1)).card ≤ S.card := Finset.card_le_card h_tail_sub
    rw [Nat.card_Ico] at hcard_le
    exact (by omega : l ≤ L + 1 - (s + 1)).trans (hcard_le.trans hS_le)
  have hsum_le_L : (r - 1) + l ≤ L := by
    calc
      (r - 1) + l ≤ (r - 1) + (r - 1) := Nat.add_le_add_left hl_le (r - 1)
      _ = 2 * r - 2 := by omega
      _ ≤ L := hL_ge
  have hs_ge : r - 1 ≤ s := by omega
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  have hc_lt_ps : c < p ^ s := hcP.trans_le (Nat.pow_le_pow_right hp.pos hs_ge)
  have hlt_s : x % p ^ s + y % p ^ s < p ^ s := by
    by_contra! hge_s
    exact hs_not_S (Finset.mem_filter.mpr ⟨hs_ico, hge_s⟩)
  have hxy_s : x + y = (A * p ^ l) * p ^ s + c := by
    calc
      x + y = A * p ^ L + c := hxy
      _ = A * p ^ (l + s) + c := by rw [Nat.add_comm l s, hsl_eq]
      _ = (A * p ^ l) * p ^ s + c := by rw [pow_add]; ring
  obtain ⟨hdiv2, hmod2⟩ := add_div_add_mod_eq hps_pos hc_lt_ps hlt_s hxy_s
  set D := p ^ (r - 1 - l)
  have hD_pos : 0 < D := pow_pos hp.pos (r - 1 - l)
  have hmod_mul : p ^ l * p ^ s ≡ p ^ l * D [MOD m] := by
    calc
      p ^ l * p ^ s = p ^ (l + s) := (pow_add p l s).symm
      _ = p ^ L := by rw [Nat.add_comm l s, hsl_eq]
      _ ≡ P [MOD m] := hpL_mod
      _ = p ^ (l + (r - 1 - l)) := by rw [Nat.add_sub_of_le hl_le]
      _ = p ^ l * D := pow_add p l (r - 1 - l)
  have hcop : m.gcd (p ^ l) = 1 :=
    ((hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right l).gcd_eq_one
  have hps_mod : p ^ s ≡ D [MOD m] := hmod_mul.cancel_left_of_coprime hcop
  have hm_eq2 : (A * p ^ l) * D + c = m := by
    calc
      (A * p ^ l) * D + c = A * (p ^ l * p ^ (r - 1 - l)) + c := by ring
      _ = A * p ^ (l + (r - 1 - l)) + c := by rw [pow_add]
      _ = A * P + c := by rw [Nat.add_sub_of_le hl_le]
      _ = m := hm_eq.symm
  exact not_split_modEq hm0 hD_pos hx0 hy0 hmx hps_mod
    (Nat.div_add_mod' x (p ^ s)).symm (Nat.div_add_mod' y (p ^ s)).symm
    hdiv2 hmod2 hm_eq2

/-- Attainment when $r_p(m) \ge 2$: for a prime $p$, $m \ge 2$ with $p \nmid m$,
$r = \mathrm{minPowGt}\,p\,m \ge 2$, and any exponent $L$ satisfying
$L \equiv r - 1 \pmod{\mathrm{orderOf}(p : \mathrm{ZMod}\,m)}$, $L \ge 2r - 2$, and $L > r - 1$,
setting $P = p^{r-1}$, $A = m / P$, and $c = m \bmod P$, the row $N = A p^L + c$ is admissible
for $m$ and satisfies $v_p(G(N; m)) = r$. -/
theorem padicValNat_restrictedBinomGcd_pow_add {p m L : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : ¬ p ∣ m) (hr : 2 ≤ minPowGt p m)
    (hL_mod : L ≡ minPowGt p m - 1 [MOD orderOf (p : ZMod m)])
    (hL_ge : 2 * minPowGt p m - 2 ≤ L) (hL_gt : minPowGt p m - 1 < L) :
    IsAdmissibleRow m ((m / p ^ (minPowGt p m - 1)) * p ^ L + m % p ^ (minPowGt p m - 1)) ∧
      padicValNat p
          (restrictedBinomGcd
            ((m / p ^ (minPowGt p m - 1)) * p ^ L + m % p ^ (minPowGt p m - 1)) m) =
        minPowGt p m := by
  set r := minPowGt p m
  set P := p ^ (r - 1)
  set A := m / P
  set c := m % P
  set N := A * p ^ L + c
  obtain ⟨hm_eq, hA1, _, _, _⟩ :=
    show m = A * P + c ∧ 1 ≤ A ∧ A ≤ p - 1 ∧ 1 ≤ c ∧ c < P from leadingBlock_spec hp hpm hr
  have hpL_mod : p ^ L ≡ P [MOD m] := by
    have hpow : (p : ZMod m) ^ L = (p : ZMod m) ^ (r - 1) :=
      pow_eq_pow_of_modEq hL_mod (pow_orderOf_eq_one (p : ZMod m))
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at hpow
    exact hpow
  have hP_lt_pL : P < p ^ L := Nat.pow_lt_pow_right hp.one_lt hL_gt
  have hm_lt_N : m < N := by
    have hmul : A * P < A * p ^ L := Nat.mul_lt_mul_of_pos_left hP_lt_pL hA1
    calc
      m = A * P + c := hm_eq
      _ < A * p ^ L + c := Nat.add_lt_add_right hmul c
  have hm_dvd_N : m ∣ N := by
    have hN_mod : N ≡ m [MOD m] := by
      have h1 : A * p ^ L + c ≡ A * P + c [MOD m] := (hpL_mod.mul_left A).add_right c
      rwa [← hm_eq] at h1
    exact Nat.modEq_zero_iff_dvd.mp (hN_mod.trans dvd_rfl.modEq_zero_nat)
  have hN : IsAdmissibleRow m N := isAdmissibleRow_iff.mpr ⟨hm_lt_N, hm_dvd_N⟩
  refine ⟨hN, le_antisymm (padicValNat_restrictedBinomGcd_le_minPowGt hp hm hN) ?_⟩
  rw [le_padicValNat_restrictedBinomGcd_iff hp (by omega) hN]
  intro k hk0 hkN hmk
  rw [padicValNat_choose_eq_radixCarry hp hkN.le]
  exact radixCarry_ge_minPowGt_of_pow_add hp hm hpm hr hpL_mod hL_ge hL_gt
    hk0 (Nat.sub_pos_of_lt hkN) hmk (Nat.add_sub_of_le hkN.le)

/-! ### Sharp Maximum Theorem -/

/-- Constructive attainment: for any prime $p$ and $m \ge 2$ with $p \nmid m$, there exists an
admissible row $N$ for $m$ attaining $v_p(G(N; m)) = \mathrm{minPowGt}\,p\,m$ (explicitly
$N = m p$ when $\mathrm{minPowGt}\,p\,m = 1$, and $(m / p^{r-1}) p^L + m \bmod p^{r-1}$ with
$L = (r - 1) + r \cdot \mathrm{orderOf}(p : \mathrm{ZMod}\,m)$ when
$r = \mathrm{minPowGt}\,p\,m \ge 2$). -/
theorem exists_extremalRow_constructive {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : ¬ p ∣ m) :
    ∃ N, IsAdmissibleRow m N ∧ padicValNat p (restrictedBinomGcd N m) = minPowGt p m := by
  have hr_pos : 0 < minPowGt p m := minPowGt_pos hp.one_lt m
  by_cases hr1 : minPowGt p m = 1
  · refine ⟨m * p, IsAdmissibleRow.mul (by omega) hp.two_le, ?_⟩
    rw [padicValNat_restrictedBinomGcd_mul_prime hp hm hpm hr1, hr1]
  · have hr2 : 2 ≤ minPowGt p m := by omega
    set r := minPowGt p m
    set h := orderOf (p : ZMod m)
    have : NeZero m := ⟨by omega⟩
    have hu : IsUnit (p : ZMod m) := ZMod.isUnit_prime_of_not_dvd hp hpm
    have hh_pos : 0 < h := hu.isOfFinOrder.orderOf_pos
    set L := (r - 1) + r * h
    have hL_mod : L ≡ r - 1 [MOD h] := Nat.add_mul_mod_self_right (r - 1) r h
    have hL_ge : 2 * r - 2 ≤ L := by
      have hrh : r - 1 ≤ r * h := by
        calc
          r - 1 ≤ r := Nat.sub_le r 1
          _ = r * 1 := (Nat.mul_one r).symm
          _ ≤ r * h := Nat.mul_le_mul_left r hh_pos
      dsimp only [L]
      omega
    have hL_gt : r - 1 < L := Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hh_pos)
    exact ⟨_, padicValNat_restrictedBinomGcd_pow_add hp hm hpm hr2 hL_mod hL_ge hL_gt⟩

/-- Sharp maximum valuation: for any prime $p$ and $m \ge 2$ with $p \nmid m$,
$\mathrm{minPowGt}\,p\,m$ is the greatest value of $v_p(G(N; m))$ over all admissible rows $N$
for $m$. -/
theorem isGreatest_padicValNat_restrictedBinomGcd {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hpm : ¬ p ∣ m) :
    IsGreatest
      ((fun N ↦ padicValNat p (restrictedBinomGcd N m)) '' {N | IsAdmissibleRow m N})
      (minPowGt p m) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN, hval⟩ := exists_extremalRow_constructive hp hm hpm
    exact ⟨N, hN, hval⟩
  · rintro _ ⟨N, hN, rfl⟩
    exact padicValNat_restrictedBinomGcd_le_minPowGt hp hm hN

/-! ### Extremal Rows and the Least Extremal Row $T_p(m)$ -/

/-- The set $\mathcal{E}_{p,m}$ of admissible rows $N$ for $m$ attaining the sharp $p$-adic
valuation $v_p(G(N; m)) = \mathrm{minPowGt}\,p\,m$. -/
def extremalRows (p m : ℕ) : Set ℕ :=
  {N : ℕ | IsAdmissibleRow m N ∧ padicValNat p (restrictedBinomGcd N m) = minPowGt p m}

/-- Definitional expansion of `extremalRows`. -/
theorem extremalRows_def (p m : ℕ) :
    extremalRows p m =
      {N : ℕ | IsAdmissibleRow m N ∧ padicValNat p (restrictedBinomGcd N m) = minPowGt p m} := by
  rfl

/-- Membership characterization for `extremalRows`. -/
@[simp, grind =]
theorem mem_extremalRows {p m N : ℕ} :
    N ∈ extremalRows p m ↔
      IsAdmissibleRow m N ∧ padicValNat p (restrictedBinomGcd N m) = minPowGt p m := by
  rfl

/-- For a prime $p$ and $m \ge 2$ with $p \nmid m$, the extremal row set $\mathcal{E}_{p,m}$ is
nonempty. -/
theorem extremalRows_nonempty {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) :
    (extremalRows p m).Nonempty := by
  obtain ⟨N, hN, hval⟩ := exists_extremalRow_constructive hp hm hpm
  exact ⟨N, mem_extremalRows.mpr ⟨hN, hval⟩⟩

/-- The least extremal row $T_p(m) = \min \mathcal{E}_{p,m}$ (defaulting to `0` if the extremal
set is empty). -/
noncomputable def leastExtremalRow (p m : ℕ) : ℕ :=
  sInf (extremalRows p m)

/-- Definitional expansion of `leastExtremalRow`. -/
theorem leastExtremalRow_def (p m : ℕ) :
    leastExtremalRow p m = sInf (extremalRows p m) := by
  rfl

/-- For a prime $p$ and $m \ge 2$ with $p \nmid m$, `leastExtremalRow p m` belongs to
$\mathcal{E}_{p,m}$. -/
theorem leastExtremalRow_mem {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) :
    leastExtremalRow p m ∈ extremalRows p m :=
  Nat.sInf_mem (extremalRows_nonempty hp hm hpm)

/-- Any extremal row $N \in \mathcal{E}_{p,m}$ bounds `leastExtremalRow p m` from above. -/
theorem leastExtremalRow_le {p m N : ℕ} (hN : N ∈ extremalRows p m) :
    leastExtremalRow p m ≤ N :=
  Nat.sInf_le hN

/-- For a prime $p$ and $m \ge 2$ with $p \nmid m$, `leastExtremalRow p m` is the least element of
$\mathcal{E}_{p,m}$. -/
theorem isLeast_extremalRows {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) :
    IsLeast (extremalRows p m) (leastExtremalRow p m) :=
  ⟨leastExtremalRow_mem hp hm hpm, fun _ hN ↦ leastExtremalRow_le hN⟩

/-- Characterization of equality `leastExtremalRow p m = N` for a prime $p$ and $m \ge 2$ with
$p \nmid m$: $N$ belongs to $\mathcal{E}_{p,m}$ and lies below every element of
$\mathcal{E}_{p,m}$. -/
theorem leastExtremalRow_eq_iff {p m N : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) :
    leastExtremalRow p m = N ↔ N ∈ extremalRows p m ∧ ∀ K ∈ extremalRows p m, N ≤ K := by
  constructor
  · rintro rfl
    exact ⟨leastExtremalRow_mem hp hm hpm, fun _ hK ↦ leastExtremalRow_le hK⟩
  · rintro ⟨hN, hmin⟩
    exact le_antisymm (leastExtremalRow_le hN) (hmin _ (leastExtremalRow_mem hp hm hpm))

/-- For a prime $p$ and $m \ge 2$ with $p \nmid m$, `leastExtremalRow p m` is an admissible row
for $m$. -/
theorem isAdmissibleRow_leastExtremalRow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : ¬ p ∣ m) : IsAdmissibleRow m (leastExtremalRow p m) :=
  (mem_extremalRows.mp (leastExtremalRow_mem hp hm hpm)).1

/-- For a prime $p$ and $m \ge 2$ with $p \nmid m$, the least extremal row attains the sharp
valuation $v_p(G(T_p(m); m)) = \mathrm{minPowGt}\,p\,m$. -/
theorem padicValNat_restrictedBinomGcd_leastExtremalRow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : ¬ p ∣ m) :
    padicValNat p (restrictedBinomGcd (leastExtremalRow p m) m) = minPowGt p m :=
  (mem_extremalRows.mp (leastExtremalRow_mem hp hm hpm)).2

end RestrictedBinomialGcd
