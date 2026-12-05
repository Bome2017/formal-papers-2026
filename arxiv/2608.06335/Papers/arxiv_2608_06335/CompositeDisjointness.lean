module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "On number of cyclic $n$-roots
   and disjointness of Fourier supports", arXiv:2608.06335, https://arxiv.org/abs/2608.06335.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06335.CyclicFourier

import PaperLib.Analysis.Fourier.PrimeUncertainty

/-!
# Characterization of Bi-Disjoint Time-Frequency Supports on Composite Cyclic Groups

This module formalizes the composite-order constructions and prime-order uncertainty obstruction
characterizing pairs of non-zero vectors on $\mathbb{Z}/n\mathbb{Z}$ (`ZMod n`) with disjoint time
and frequency supports, from Weiqi Zhou, *On number of cyclic $n$-roots and disjointness of Fourier
supports* (`arXiv:2608.06335`), under standard Lean axioms:

1. **Composite natural numbers and small divisor bounds**: `IsComposite`, multiplicative
   factorization `isComposite_iff_exists_mul`, and `exists_dvd_lt_sqrt_two_mul_of_isComposite`
   producing a divisor $d \mid n$ with $1 < d < \sqrt{2n}$.
2. **Three-factor coprime subgroup-difference construction ($n = pqr$)**: cosets `pqrSetA`
   ($1 + H_p$), `pqrSetB` ($1 + H_q$), subgroup `pqrSetC` ($H_{pq}$), vectors `pqrVecU`
   ($q\mathbf{1}_A - p\mathbf{1}_B$) and `pqrVecV` ($\mathbf{1}_C$), exact time/frequency support
   identities, specialization at $(p, q, r) = (2, 3, 5)$ recovering `example30U` and `example30V`,
   and `exists_biDisjointSupport_mul_three_of_coprime`.
3. **Time-frequency shifted subgroup family for general composite $n$**: `compositeFamily`
   ($u^{(k)} = T^k M^{-k} \mathbf{1}_{H_d}$), its piecewise coordinate formula in powers of
   $\zeta_d$, coset formulas for $\mathrm{supp}(u^{(k)})$, $\mathrm{supp}(\hat u^{(k)})$, and
   $\mathrm{supp}(\check u^{(k)})$, specialization at $(n, d) = (6, 2)$ recovering `example6V` and
   `example6U`, and mutual bi-disjointness of $1 + \lfloor d / 2 \rfloor$ non-zero vectors for any
   divisor $1 < d < \sqrt{2n}$ (`exists_mutually_biDisjointSupport_of_dvd` and
   `exists_finset_mutually_biDisjointSupport_of_dvd`).
4. **Prime-order obstruction and exact composite characterization**: quantitative support-sum upper
   bound `ncard_support_sum_le_two_mul_of_hasBiDisjointSupport`, Tao's additive uncertainty lower
   bound `prime_add_one_le_ncard_support_add_fourierTransform` for `fourierTransform`,
   non-existence for $n = 1$ and prime $n$, and `exists_biDisjointSupport_iff_isComposite`.

## Main declarations

* `Papers.arxiv_2608_06335.IsComposite`,
  `Papers.arxiv_2608_06335.isComposite_iff_exists_mul`,
  `Papers.arxiv_2608_06335.exists_dvd_lt_sqrt_two_mul_of_isComposite`.
* `Papers.arxiv_2608_06335.pqrSetA`, `Papers.arxiv_2608_06335.pqrSetB`,
  `Papers.arxiv_2608_06335.pqrSetC`, `Papers.arxiv_2608_06335.pqrVecU`,
  `Papers.arxiv_2608_06335.pqrVecV`,
  `Papers.arxiv_2608_06335.support_fourierTransform_pqrVecU`,
  `Papers.arxiv_2608_06335.hasBiDisjointSupport_pqrVec`,
  `Papers.arxiv_2608_06335.exists_biDisjointSupport_mul_three_of_coprime`.
* `Papers.arxiv_2608_06335.compositeFamily`,
  `Papers.arxiv_2608_06335.compositeFamily_apply_of_dvd`,
  `Papers.arxiv_2608_06335.support_compositeFamily`,
  `Papers.arxiv_2608_06335.support_fourierTransform_compositeFamily`,
  `Papers.arxiv_2608_06335.support_invFourierTransform_compositeFamily`,
  `Papers.arxiv_2608_06335.hasBiDisjointSupport_compositeFamily`,
  `Papers.arxiv_2608_06335.exists_mutually_biDisjointSupport_of_dvd`,
  `Papers.arxiv_2608_06335.exists_finset_mutually_biDisjointSupport_of_dvd`.
* `Papers.arxiv_2608_06335.ncard_support_sum_le_two_mul_of_hasBiDisjointSupport`,
  `Papers.arxiv_2608_06335.prime_add_one_le_ncard_support_add_fourierTransform`,
  `Papers.arxiv_2608_06335.not_exists_biDisjointSupport_of_prime`,
  `Papers.arxiv_2608_06335.not_exists_biDisjointSupport_one`,
  `Papers.arxiv_2608_06335.exists_biDisjointSupport_iff_isComposite`.

## Source correspondence

* Section 1 (`bspqr.tex`, lines 77–86) and Section 2.2 (`bspqr.tex`, lines 185–242):
  - `\label{ThmMain}`: `IsComposite`, `exists_biDisjointSupport_iff_isComposite`,
    `exists_mutually_biDisjointSupport_of_dvd`,
    `exists_finset_mutually_biDisjointSupport_of_dvd`.
  - `\label{EqSuppU2}`: `compositeFamily_zero`, `support_compositeFamily_zero`.
  - `\label{EqSuppFU2}`: `support_fourierTransform_compositeFamily_zero`,
    `support_invFourierTransform_compositeFamily_zero`.
  - `\label{EqSuppV2}`: `compositeFamily_apply_of_dvd`, `support_compositeFamily`.
  - `\label{EqSuppFV2}`: `fourierTransform_compositeFamily_apply_of_dvd`,
    `support_fourierTransform_compositeFamily`.
  - `\label{EqSuppFV3}`: `support_invFourierTransform_compositeFamily`,
    `support_invFourierTransform_compositeFamily_eq_add_sub`.
  - `\label{EqUpper}`: `ncard_support_sum_le_two_mul_of_hasBiDisjointSupport`.
  - `\label{EqUPp}`: `prime_add_one_le_ncard_support_add_fourierTransform`,
    `not_exists_biDisjointSupport_of_prime`, `not_exists_biDisjointSupport_one`.
  - Specialization to `\label{ExCR2}` (`bspqr.tex`, line 240): `compositeFamily_six_two_zero`,
    `compositeFamily_six_two_one`.
* Section 2.2 (`bspqr.tex`, lines 139–182):
  - `\label{PropPQR}`: `pqrSetA`, `pqrSetB`, `pqrSetC`, `pqrVecU`, `pqrVecV`,
    `pqrSetA_inter_pqrSetB`, `support_pqrVecU`, `hasBiDisjointSupport_pqrVec`,
    `exists_biDisjointSupport_mul_three_of_coprime`.
  - `\label{EqUVDisj}`: `disjoint_support_pqrVecU_pqrVecV`.
  - `\label{EqSuppU}`: `fourierTransform_pqrVecU`, `support_fourierTransform_pqrVecU`,
    `support_fourierTransform_pqrVecU_eq_dvd`.
  - `\label{EqSuppV}`: `invFourierTransform_pqrVecV_eq_fourierTransform`,
    `fourierTransform_pqrVecV`, `support_fourierTransform_pqrVecV`.
  - `\label{EqFUVDisj}`: `disjoint_support_fourierTransform_pqrVecU_invFourierTransform_pqrVecV`.
  - Specialization to `\label{ExCR}` (`bspqr.tex`, line 181): `pqrVecU_two_three_five`,
    `pqrVecV_two_three_five`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ZMod

namespace Papers.arxiv_2608_06335

/-! ### Section 1: Composite Natural Numbers and Minimal-Divisor Bound -/

section CompositeNumbers

/-- A natural number $n$ is composite if $1 < n$ and $n$ is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n

theorem isComposite_def (n : ℕ) : IsComposite n = (1 < n ∧ ¬ Nat.Prime n) := by rfl

@[simp, grind =] theorem isComposite_iff {n : ℕ} :
    IsComposite n ↔ 1 < n ∧ ¬ Nat.Prime n := by rfl

theorem not_isComposite_zero : ¬ IsComposite 0 := by simp

theorem not_isComposite_one : ¬ IsComposite 1 := by simp

/-- Every composite natural number strictly exceeds $1$. -/
theorem IsComposite.one_lt {n : ℕ} (h : IsComposite n) : 1 < n := h.1

/-- No composite natural number is prime. -/
theorem IsComposite.not_prime {n : ℕ} (h : IsComposite n) : ¬ Nat.Prime n := h.2

/-- Product characterization of composite natural numbers: $n$ is composite if and only if
$n = a b$ for some natural numbers $a, b > 1$. -/
theorem isComposite_iff_exists_mul {n : ℕ} :
    IsComposite n ↔ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = n := by
  rw [isComposite_iff]
  constructor
  · rintro ⟨hn1, hnprime⟩
    have hmin_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    set b := n / n.minFac
    have hmul : n.minFac * b = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hb1 : b ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hmul; exact hnprime (hmul ▸ hmin_prime)
    have hb_gt : 1 < b := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hb0, hb1⟩
    exact ⟨n.minFac, b, hmin_prime.one_lt, hb_gt, hmul⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨by nlinarith, fun hp ↦ ?_⟩
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right a b) with ha1 | hab
    · omega
    · nlinarith

/-- Any product of two natural numbers strictly greater than $1$ is composite. -/
theorem isComposite_mul_of_one_lt {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    IsComposite (a * b) :=
  isComposite_iff_exists_mul.mpr ⟨a, b, ha, hb, rfl⟩

/-- For any composite natural number $n$, its minimal prime factor satisfies
`n.minFac * n.minFac ≤ n`. -/
theorem IsComposite.minFac_sq_le {n : ℕ} (hn : IsComposite n) :
    n.minFac * n.minFac ≤ n := by
  rcases hn with ⟨hn1, hnprime⟩
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  set q := n / n.minFac
  have hmul : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hq1 : q ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hmul; exact hnprime (hmul ▸ hmin_prime)
  have hq_gt : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
  have hle : n.minFac ≤ q :=
    Nat.minFac_le_of_dvd hq_gt ⟨n.minFac, by rw [mul_comm]; exact hmul.symm⟩
  exact (Nat.mul_le_mul_left _ hle).trans_eq hmul

/-- For any composite natural number $n$, its minimal factor $d = \mathrm{minFac}(n)$ satisfies
$d < \sqrt{2n}$. -/
theorem IsComposite.minFac_lt_sqrt_two_mul {n : ℕ} (hn : IsComposite n) :
    (n.minFac : ℝ) < Real.sqrt (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.one_lt)
  rw [Real.lt_sqrt (Nat.cast_nonneg n.minFac)]
  have hcast : ((n.minFac : ℝ) ^ 2) ≤ (n : ℝ) := by
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hn.minFac_sq_le
  linarith

/-- Every composite natural number $n$ admits a divisor $d \mid n$ satisfying
$1 < d < \sqrt{2n}$, witnessed by $d = \mathrm{minFac}(n)$. -/
theorem exists_dvd_lt_sqrt_two_mul_of_isComposite {n : ℕ} (hn : IsComposite n) :
    ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ)) :=
  ⟨n.minFac, Nat.minFac_dvd n, (Nat.minFac_prime (by have := hn.one_lt; omega)).one_lt,
    hn.minFac_lt_sqrt_two_mul⟩

end CompositeNumbers

/-! ### Section 2: Three-Factor Coprime Subgroup-Difference Construction ($n = pqr$) -/

section PQRConstruction

private lemma sqrt_natCast_ne_zero_local (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'

private lemma stdAddChar_ne_zero_local {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar x ≠ 0 := by
  intro h0
  have hnorm := (ZMod.stdAddChar (N := n)).norm_apply x
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma div_div_self_of_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) : n / (n / d) = d := by
  have hn_pos : 0 < n := NeZero.pos n
  have hdm : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hm_pos : 0 < n / d := by
    rcases Nat.eq_zero_or_pos (n / d) with hm0 | hmp
    · rw [hm0, mul_zero] at hdm; omega
    · exact hmp
  exact (congrArg (· / (n / d)) hdm).symm.trans (Nat.mul_div_left d hm_pos)

/-- The translated subgroup coset $A = 1 + H_p = 1 + qr\mathbb{Z}_p \subseteq \mathbb{Z}_{pqr}$. -/
def pqrSetA (p q r : ℕ) : Set (ZMod (p * q * r)) :=
  (· + 1) '' (divisorSubgroup (p * q * r) p : Set (ZMod (p * q * r)))

theorem pqrSetA_def (p q r : ℕ) :
    pqrSetA p q r = (· + 1) '' (divisorSubgroup (p * q * r) p : Set (ZMod (p * q * r))) := by rfl

/-- The translated subgroup coset $B = 1 + H_q = 1 + pr\mathbb{Z}_q \subseteq \mathbb{Z}_{pqr}$. -/
def pqrSetB (p q r : ℕ) : Set (ZMod (p * q * r)) :=
  (· + 1) '' (divisorSubgroup (p * q * r) q : Set (ZMod (p * q * r)))

theorem pqrSetB_def (p q r : ℕ) :
    pqrSetB p q r = (· + 1) '' (divisorSubgroup (p * q * r) q : Set (ZMod (p * q * r))) := by rfl

/-- The subgroup $C = H_{pq} = r\mathbb{Z}_{pq} \subseteq \mathbb{Z}_{pqr}$. -/
def pqrSetC (p q r : ℕ) : Set (ZMod (p * q * r)) :=
  (divisorSubgroup (p * q * r) (p * q) : Set (ZMod (p * q * r)))

theorem pqrSetC_def (p q r : ℕ) :
    pqrSetC p q r = (divisorSubgroup (p * q * r) (p * q) : Set (ZMod (p * q * r))) := by rfl

/-- The difference vector $u = q \mathbf{1}_A - p \mathbf{1}_B$ on `ZMod (p * q * r)`. -/
noncomputable def pqrVecU (p q r : ℕ) : ZMod (p * q * r) → ℂ :=
  (q : ℂ) • setIndicator (pqrSetA p q r) - (p : ℂ) • setIndicator (pqrSetB p q r)

theorem pqrVecU_def (p q r : ℕ) :
    pqrVecU p q r =
      (q : ℂ) • setIndicator (pqrSetA p q r) - (p : ℂ) • setIndicator (pqrSetB p q r) := by rfl

/-- The characteristic vector $v = \mathbf{1}_C = \mathbf{1}_{H_{pq}}$ on `ZMod (p * q * r)`. -/
noncomputable def pqrVecV (p q r : ℕ) : ZMod (p * q * r) → ℂ :=
  setIndicator (pqrSetC p q r)

theorem pqrVecV_def (p q r : ℕ) :
    pqrVecV p q r = setIndicator (pqrSetC p q r) := by rfl

private def pqrCRT {p q r : ℕ} (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r)
    (hqr : Nat.Coprime q r) : ZMod (p * q * r) ≃+* (ZMod p × ZMod q) × ZMod r :=
  (ZMod.chineseRemainder (hpr.mul_left hqr)).trans
    (RingEquiv.prodCongr (ZMod.chineseRemainder hpq) (RingEquiv.refl (ZMod r)))

private lemma pqrCRT_mem_divisorSubgroup_p {p q r : ℕ} (hp : 1 < p)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    {a : ZMod (p * q * r)} (ha : a ∈ divisorSubgroup (p * q * r) p) :
    (pqrCRT hpq hpr hqr a).1.2 = 0 ∧ (pqrCRT hpq hpr hqr a).2 = 0 := by
  rw [divisorSubgroup_def, AddSubgroup.mem_zmultiples_iff] at ha
  rcases ha with ⟨k, rfl⟩
  have hdiv : p * q * r / p = q * r := by
    rw [mul_assoc, Nat.mul_div_right (q * r) (Nat.zero_lt_of_lt hp)]
  rw [hdiv, map_zsmul, map_natCast]
  refine ⟨?_, ?_⟩
  · change k • (((q * r : ℕ) : (ZMod p × ZMod q) × ZMod r)).1.2 = 0
    simp
  · change k • (((q * r : ℕ) : (ZMod p × ZMod q) × ZMod r)).2 = 0
    simp

private lemma pqrCRT_mem_divisorSubgroup_q {p q r : ℕ} (hq : 1 < q)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    {b : ZMod (p * q * r)} (hb : b ∈ divisorSubgroup (p * q * r) q) :
    (pqrCRT hpq hpr hqr b).1.1 = 0 ∧ (pqrCRT hpq hpr hqr b).2 = 0 := by
  rw [divisorSubgroup_def, AddSubgroup.mem_zmultiples_iff] at hb
  rcases hb with ⟨k, rfl⟩
  have hdiv : p * q * r / q = p * r := by
    calc
      p * q * r / q = q * (p * r) / q := by ring_nf
      _ = p * r := Nat.mul_div_right (p * r) (Nat.zero_lt_of_lt hq)
  rw [hdiv, map_zsmul, map_natCast]
  refine ⟨?_, ?_⟩
  · change k • (((p * r : ℕ) : (ZMod p × ZMod q) × ZMod r)).1.1 = 0
    simp
  · change k • (((p * r : ℕ) : (ZMod p × ZMod q) × ZMod r)).2 = 0
    simp

private lemma one_mem_pqrSetA (p q r : ℕ) : (1 : ZMod (p * q * r)) ∈ pqrSetA p q r :=
  ⟨0, (divisorSubgroup (p * q * r) p).zero_mem, zero_add 1⟩

private lemma one_mem_pqrSetB (p q r : ℕ) : (1 : ZMod (p * q * r)) ∈ pqrSetB p q r :=
  ⟨0, (divisorSubgroup (p * q * r) q).zero_mem, zero_add 1⟩

/-- For $p, q > 1$ and pairwise coprime $(p, q, r)$, the translated subgroup cosets
$A = 1 + H_p$ and $B = 1 + H_q$ intersect solely at $\{1\}$. -/
theorem pqrSetA_inter_pqrSetB {p q r : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    pqrSetA p q r ∩ pqrSetB p q r = {1} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ hx ▸ ⟨one_mem_pqrSetA p q r, one_mem_pqrSetB p q r⟩⟩
  rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbx⟩⟩
  have ha' := pqrCRT_mem_divisorSubgroup_p hp hpq hpr hqr ha
  have hb' := pqrCRT_mem_divisorSubgroup_q hq hpq hpr hqr hb
  apply (pqrCRT hpq hpr hqr).injective
  have hx1 := congrArg (pqrCRT hpq hpr hqr) hbx.symm
  ext
  · simpa [map_add, map_one, hb'.1] using congrArg (fun z ↦ z.1.1) hx1
  · simp [map_add, map_one, ha'.1]
  · simp [map_add, map_one, ha'.2]

/-- Time support of `pqrVecU`: for $p, q > 1$ and pairwise coprime $(p, q, r)$,
$\mathrm{supp}(u) = A \cup B$. -/
theorem support_pqrVecU {p q r : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Function.support (pqrVecU p q r) = pqrSetA p q r ∪ pqrSetB p q r := by
  have hp_ne_q : p ≠ q := fun h ↦ by
    subst h; have hp1 : p = 1 := (Nat.gcd_self p).symm.trans hpq; omega
  have hqp_ne : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hp_ne_q.symm)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rw [Function.mem_support, pqrVecU_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, Set.mem_union]
  by_cases hx1 : x = 1
  · subst hx1
    rw [setIndicator_of_mem (one_mem_pqrSetA p q r),
      setIndicator_of_mem (one_mem_pqrSetB p q r), mul_one, mul_one]
    exact ⟨fun _ ↦ Or.inl (one_mem_pqrSetA p q r), fun _ ↦ hqp_ne⟩
  · by_cases hA : x ∈ pqrSetA p q r
    · have hnotB : x ∉ pqrSetB p q r := fun hB ↦ hx1 <| Set.mem_singleton_iff.mp <| by
        rw [← pqrSetA_inter_pqrSetB hp hq hpq hpr hqr]; exact ⟨hA, hB⟩
      rw [setIndicator_of_mem hA, setIndicator_of_notMem hnotB, mul_one, mul_zero, sub_zero]
      exact ⟨fun _ ↦ Or.inl hA, fun _ ↦ hq_ne⟩
    · by_cases hB : x ∈ pqrSetB p q r
      · rw [setIndicator_of_notMem hA, setIndicator_of_mem hB, mul_zero, mul_one, zero_sub,
          neg_ne_zero]
        exact ⟨fun _ ↦ Or.inr hB, fun _ ↦ hp_ne⟩
      · rw [setIndicator_of_notMem hA, setIndicator_of_notMem hB, mul_zero, mul_zero, sub_self]
        simp [hA, hB]

@[simp] theorem support_pqrVecV (p q r : ℕ) :
    Function.support (pqrVecV p q r) = pqrSetC p q r := by
  rw [pqrVecV_def, support_setIndicator]

/-- Disjointness of time supports $\mathrm{supp}(u) \cap \mathrm{supp}(v) = \emptyset$ for
`pqrVecU` and `pqrVecV` when $p, q, r > 1$ are pairwise coprime. -/
theorem disjoint_support_pqrVecU_pqrVecV {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Disjoint (Function.support (pqrVecU p q r)) (Function.support (pqrVecV p q r)) := by
  rw [support_pqrVecU hp hq hpq hpr hqr, support_pqrVecV, Set.disjoint_left]
  intro x hxAB hxC
  have h1_ne_0 : (1 : ZMod r) ≠ 0 := by
    let _ : Fact (1 < r) := ⟨hr⟩
    exact one_ne_zero
  have hx_mod_r_zero : (pqrCRT hpq hpr hqr x).2 = 0 := by
    rw [pqrSetC_def, divisorSubgroup_def, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at hxC
    rcases hxC with ⟨k, rfl⟩
    have hdiv : p * q * r / (p * q) = r :=
      Nat.mul_div_right r (Nat.mul_pos (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hq))
    rw [hdiv, map_zsmul, map_natCast]
    change k • (((r : ℕ) : (ZMod p × ZMod q) × ZMod r)).2 = 0
    simp
  have hx_mod_r_one : (pqrCRT hpq hpr hqr x).2 = 1 := by
    rcases hxAB with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · have ha' := pqrCRT_mem_divisorSubgroup_p hp hpq hpr hqr ha
      simp [map_add, map_one, ha'.2]
    · have hb' := pqrCRT_mem_divisorSubgroup_q hq hpq hpr hqr hb
      simp [map_add, map_one, hb'.2]
  exact h1_ne_0 (hx_mod_r_one.symm.trans hx_mod_r_zero)

/-- `setIndicator (pqrSetA p q r)` is the unit circulant shift $T \mathbf{1}_{H_p}$. -/
theorem setIndicator_pqrSetA_eq_circulantShift (p q r : ℕ) :
    setIndicator (pqrSetA p q r) =
      circulantShift (setIndicator (divisorSubgroup (p * q * r) p : Set (ZMod (p * q * r)))) := by
  rw [pqrSetA_def, circulantShift_setIndicator]; congr 1; ext x; simp [add_comm]

/-- `setIndicator (pqrSetB p q r)` is the unit circulant shift $T \mathbf{1}_{H_q}$. -/
theorem setIndicator_pqrSetB_eq_circulantShift (p q r : ℕ) :
    setIndicator (pqrSetB p q r) =
      circulantShift (setIndicator (divisorSubgroup (p * q * r) q : Set (ZMod (p * q * r)))) := by
  rw [pqrSetB_def, circulantShift_setIndicator]; congr 1; ext x; simp [add_comm]

/-- Forward Fourier transform formula for `pqrVecU`:
$\hat u = \frac{pq}{\sqrt{pqr}} M(\mathbf{1}_{H_p^\perp} - \mathbf{1}_{H_q^\perp})$. -/
theorem fourierTransform_pqrVecU (p q r : ℕ) [NeZero (p * q * r)] :
    fourierTransform (pqrVecU p q r) =
      (((p * q : ℕ) : ℂ) / (Real.sqrt (p * q * r : ℕ) : ℂ)) •
        modulationOp
          (setIndicator
              (orthogonalSubgroup (divisorSubgroup (p * q * r) p) : Set (ZMod (p * q * r))) -
            setIndicator
              (orthogonalSubgroup (divisorSubgroup (p * q * r) q) : Set (ZMod (p * q * r)))) := by
  have hdp : p ∣ p * q * r := ⟨q * r, by ring⟩
  have hdq : q ∣ p * q * r := ⟨p * r, by ring⟩
  rw [pqrVecU_def, setIndicator_pqrSetA_eq_circulantShift, setIndicator_pqrSetB_eq_circulantShift,
    fourierTransform_sub, fourierTransform_smul, fourierTransform_smul,
    fourierTransform_circulantShift, fourierTransform_circulantShift,
    fourierTransform_setIndicator_divisorSubgroup hdp,
    fourierTransform_setIndicator_divisorSubgroup hdq]
  ext k; simp only [Pi.sub_apply, Pi.smul_apply, modulationOp_apply, smul_eq_mul]; push_cast; ring

private lemma mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val {n d : ℕ} [NeZero n]
    (hd : d ∣ n) (k : ZMod n) :
    k ∈ orthogonalSubgroup (divisorSubgroup n d) ↔ d ∣ k.val := by
  rw [orthogonalSubgroup_divisorSubgroup hd,
    mem_divisorSubgroup_iff_dvd_val (Nat.div_dvd_of_dvd hd), div_div_self_of_dvd hd]

/-- Orthogonal-subgroup set-difference formula for the frequency support of `pqrVecU`:
$\mathrm{supp}(\hat u) = (H_p^\perp \cup H_q^\perp) \setminus H_{pq}^\perp$. -/
theorem support_fourierTransform_pqrVecU {p q r : ℕ} [NeZero (p * q * r)]
    (hpq : Nat.Coprime p q) :
    Function.support (fourierTransform (pqrVecU p q r)) =
      ((orthogonalSubgroup (divisorSubgroup (p * q * r) p) : Set (ZMod (p * q * r))) ∪
        (orthogonalSubgroup (divisorSubgroup (p * q * r) q) : Set (ZMod (p * q * r)))) \
        (orthogonalSubgroup (divisorSubgroup (p * q * r) (p * q)) : Set (ZMod (p * q * r))) := by
  have hpq_ne : (p * q : ℕ) ≠ 0 := fun h0 ↦ NeZero.ne (p * q * r) (by rw [h0, zero_mul])
  have hscale : (((p * q : ℕ) : ℂ) / (Real.sqrt (p * q * r : ℕ) : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hpq_ne) (sqrt_natCast_ne_zero_local (p * q * r))
  have hdp : p ∣ p * q * r := ⟨q * r, by ring⟩
  have hdq : q ∣ p * q * r := ⟨p * r, by ring⟩
  have hdpq : p * q ∣ p * q * r := ⟨r, rfl⟩
  rw [fourierTransform_pqrVecU]
  ext k
  rw [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff_left hscale,
    ← Function.mem_support, support_modulationOp, Function.mem_support, Pi.sub_apply,
    Set.mem_sdiff, Set.mem_union]
  have hinter :
      (k ∈ (orthogonalSubgroup (divisorSubgroup (p * q * r) p) : Set (ZMod (p * q * r))) ∧
        k ∈ (orthogonalSubgroup (divisorSubgroup (p * q * r) q) : Set (ZMod (p * q * r)))) ↔
      k ∈ (orthogonalSubgroup (divisorSubgroup (p * q * r) (p * q)) : Set (ZMod (p * q * r))) := by
    rw [SetLike.mem_coe, SetLike.mem_coe, SetLike.mem_coe,
      mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val hdp,
      mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val hdq,
      mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val hdpq]
    exact ⟨fun ⟨hp_dvd, hq_dvd⟩ ↦ hpq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd,
      fun hpq_dvd ↦ ⟨dvd_trans (dvd_mul_right p q) hpq_dvd,
        dvd_trans (dvd_mul_left q p) hpq_dvd⟩⟩
  by_cases hp_mem :
      k ∈ (orthogonalSubgroup (divisorSubgroup (p * q * r) p) : Set (ZMod (p * q * r))) <;>
    by_cases hq_mem :
      k ∈ (orthogonalSubgroup (divisorSubgroup (p * q * r) q) : Set (ZMod (p * q * r)))
  · have hpq_mem := hinter.mp ⟨hp_mem, hq_mem⟩
    rw [setIndicator_of_mem hp_mem, setIndicator_of_mem hq_mem, sub_self]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd hpq_mem h.2⟩
  · have hnotpq :
        k ∉ (orthogonalSubgroup (divisorSubgroup (p * q * r) (p * q)) : Set (ZMod (p * q * r))) :=
      fun h ↦ hq_mem (hinter.mpr h).2
    rw [setIndicator_of_mem hp_mem, setIndicator_of_notMem hq_mem, sub_zero]
    exact ⟨fun _ ↦ ⟨Or.inl hp_mem, hnotpq⟩, fun _ ↦ one_ne_zero⟩
  · have hnotpq :
        k ∉ (orthogonalSubgroup (divisorSubgroup (p * q * r) (p * q)) : Set (ZMod (p * q * r))) :=
      fun h ↦ hp_mem (hinter.mpr h).1
    rw [setIndicator_of_notMem hp_mem, setIndicator_of_mem hq_mem, zero_sub]
    exact ⟨fun _ ↦ ⟨Or.inr hq_mem, hnotpq⟩, fun _ ↦ neg_ne_zero.mpr one_ne_zero⟩
  · rw [setIndicator_of_notMem hp_mem, setIndicator_of_notMem hq_mem, sub_self]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ False.elim (h.1.elim hp_mem hq_mem)⟩

/-- Divisibility characterization of $\mathrm{supp}(\hat u)$ for `pqrVecU`: an index $k$ lies in
$\mathrm{supp}(\hat u)$ if and only if $k$ is divisible by $p$ or $q$ (hence precisely one of
$p, q$) and not divisible by $pq$. -/
theorem support_fourierTransform_pqrVecU_eq_dvd {p q r : ℕ} [NeZero (p * q * r)]
    (hpq : Nat.Coprime p q) :
    Function.support (fourierTransform (pqrVecU p q r)) =
      {k : ZMod (p * q * r) | (p ∣ k.val ∨ q ∣ k.val) ∧ ¬ (p * q ∣ k.val)} := by
  have hdp : p ∣ p * q * r := ⟨q * r, by ring⟩
  have hdq : q ∣ p * q * r := ⟨p * r, by ring⟩
  have hdpq : p * q ∣ p * q * r := ⟨r, rfl⟩
  rw [support_fourierTransform_pqrVecU hpq]; ext k
  simp only [Set.mem_sdiff, Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq,
    mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val hdp,
    mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val hdq,
    mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val hdpq]

/-- Forward Fourier transform formula for `pqrVecV`:
$\hat v = \frac{pq}{\sqrt{pqr}} \mathbf{1}_{H_{pq}^\perp}$. -/
theorem fourierTransform_pqrVecV (p q r : ℕ) [NeZero (p * q * r)] :
    fourierTransform (pqrVecV p q r) =
      (((p * q : ℕ) : ℂ) / (Real.sqrt (p * q * r : ℕ) : ℂ)) •
        setIndicator
          (orthogonalSubgroup (divisorSubgroup (p * q * r) (p * q)) : Set (ZMod (p * q * r))) := by
  rw [pqrVecV_def, pqrSetC_def, fourierTransform_setIndicator_divisorSubgroup ⟨r, rfl⟩]

/-- Since `pqrVecV` is the indicator of an additive subgroup, its inverse and forward cyclic
Fourier transforms coincide: $\check v = \hat v$. -/
theorem invFourierTransform_pqrVecV_eq_fourierTransform (p q r : ℕ) [NeZero (p * q * r)] :
    invFourierTransform (pqrVecV p q r) = fourierTransform (pqrVecV p q r) := by
  rw [pqrVecV_def, pqrSetC_def, invFourierTransform_setIndicator_divisorSubgroup ⟨r, rfl⟩,
    fourierTransform_setIndicator_divisorSubgroup ⟨r, rfl⟩]

/-- Orthogonal-subgroup characterization of $\mathrm{supp}(\hat v)$ for `pqrVecV`. -/
theorem support_fourierTransform_pqrVecV_eq_orthogonalSubgroup (p q r : ℕ)
    [NeZero (p * q * r)] :
    Function.support (fourierTransform (pqrVecV p q r)) =
      (orthogonalSubgroup (divisorSubgroup (p * q * r) (p * q)) : Set (ZMod (p * q * r))) := by
  have hpq_ne : (p * q : ℕ) ≠ 0 := fun h0 ↦ NeZero.ne (p * q * r) (by rw [h0, zero_mul])
  have hscale : (((p * q : ℕ) : ℂ) / (Real.sqrt (p * q * r : ℕ) : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hpq_ne) (sqrt_natCast_ne_zero_local (p * q * r))
  rw [fourierTransform_pqrVecV]; ext k
  rw [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff_left hscale,
    setIndicator_apply_ne_zero_iff]

/-- Divisibility characterization of $\mathrm{supp}(\hat v)$ for `pqrVecV`:
$\mathrm{supp}(\hat v) = \{k \in \mathbb{Z}_{pqr} : pq \mid k\}$. -/
theorem support_fourierTransform_pqrVecV (p q r : ℕ) [NeZero (p * q * r)] :
    Function.support (fourierTransform (pqrVecV p q r)) =
      {k : ZMod (p * q * r) | p * q ∣ k.val} := by
  rw [support_fourierTransform_pqrVecV_eq_orthogonalSubgroup]; ext k
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq,
    mem_orthogonalSubgroup_divisorSubgroup_iff_dvd_val (⟨r, rfl⟩ : p * q ∣ p * q * r)]

/-- Disjointness of frequency supports $\mathrm{supp}(\hat u) \cap \mathrm{supp}(\check v) =
\emptyset$ for `pqrVecU` and `pqrVecV` when $p$ and $q$ are coprime. -/
theorem disjoint_support_fourierTransform_pqrVecU_invFourierTransform_pqrVecV {p q r : ℕ}
    [NeZero (p * q * r)] (hpq : Nat.Coprime p q) :
    Disjoint (Function.support (fourierTransform (pqrVecU p q r)))
      (Function.support (invFourierTransform (pqrVecV p q r))) := by
  rw [invFourierTransform_pqrVecV_eq_fourierTransform, support_fourierTransform_pqrVecU hpq,
    support_fourierTransform_pqrVecV_eq_orthogonalSubgroup]
  exact Set.disjoint_sdiff_left

/-- `pqrVecU p q r` is non-zero whenever $1 < p$ and $\gcd(p, q) = 1$, since $u(1) = q - p \neq 0$.
-/
theorem pqrVecU_ne_zero {p q r : ℕ} (hp : 1 < p) (hpq : Nat.Coprime p q) :
    pqrVecU p q r ≠ 0 := by
  have hp_ne_q : p ≠ q := fun h ↦ by
    subst h; have hp1 : p = 1 := (Nat.gcd_self p).symm.trans hpq; omega
  intro h0
  have h1 := congrFun h0 1
  rw [pqrVecU_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.zero_apply,
    setIndicator_of_mem (one_mem_pqrSetA p q r), setIndicator_of_mem (one_mem_pqrSetB p q r),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_eq_zero] at h1
  exact hp_ne_q (Nat.cast_injective h1.symm)

/-- `pqrVecV p q r` is non-zero for all $p, q, r$, since $0 \in H_{pq}$. -/
theorem pqrVecV_ne_zero (p q r : ℕ) : pqrVecV p q r ≠ 0 := by
  rw [pqrVecV_def, setIndicator_ne_zero_iff]
  exact ⟨0, (divisorSubgroup (p * q * r) (p * q)).zero_mem⟩

/-- The explicit pair `(pqrVecU p q r, pqrVecV p q r)` has bi-disjoint time and frequency supports
whenever $p, q, r > 1$ are pairwise coprime. -/
theorem hasBiDisjointSupport_pqrVec {p q r : ℕ} [NeZero (p * q * r)]
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    HasBiDisjointSupport (pqrVecU p q r) (pqrVecV p q r) :=
  hasBiDisjointSupport_iff_disjoint_support.mpr
    ⟨disjoint_support_pqrVecU_pqrVecV hp hq hr hpq hpr hqr,
      disjoint_support_fourierTransform_pqrVecU_invFourierTransform_pqrVecV hpq⟩

/-- For any pairwise coprime natural numbers $p, q, r > 1$, there exist non-zero vectors
$u, v \in \mathbb{C}^{pqr} \setminus \{0\}$ with bi-disjoint time and frequency supports. -/
theorem exists_biDisjointSupport_mul_three_of_coprime {p q r : ℕ} [NeZero (p * q * r)]
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ∃ u v : ZMod (p * q * r) → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ HasBiDisjointSupport u v :=
  ⟨pqrVecU p q r, pqrVecV p q r, pqrVecU_ne_zero hp hpq, pqrVecV_ne_zero p q r,
    hasBiDisjointSupport_pqrVec hp hq hr hpq hpr hqr⟩

/-- Specializing `pqrSetA` at $(p, q, r) = (2, 3, 5)$ recovers `example30SetA`. -/
theorem pqrSetA_two_three_five : pqrSetA 2 3 5 = example30SetA := by
  have hdvd : (2 : ℕ) ∣ 30 := by decide
  ext x; rw [pqrSetA_def, example30SetA_def]
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, ?_⟩
  · subst hax; have hval := (mem_divisorSubgroup_iff_dvd_val hdvd a).mp ha
    have hlt : a.val < 30 := ZMod.val_lt a
    have hcases : a.val = 0 ∨ a.val = 15 := by omega
    rcases hcases with h | h <;> (rw [← ZMod.natCast_zmod_val a, h]; decide)
  · rintro (rfl | rfl)
    · exact ⟨0, (divisorSubgroup 30 2).zero_mem, by decide⟩
    · exact ⟨15, (mem_divisorSubgroup_iff_dvd_val hdvd 15).mpr (by decide), by decide⟩

/-- Specializing `pqrSetB` at $(p, q, r) = (2, 3, 5)$ recovers `example30SetB`. -/
theorem pqrSetB_two_three_five : pqrSetB 2 3 5 = example30SetB := by
  have hdvd : (3 : ℕ) ∣ 30 := by decide
  ext x; rw [pqrSetB_def, example30SetB_def]
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, ?_⟩
  · subst hax; have hval := (mem_divisorSubgroup_iff_dvd_val hdvd a).mp ha
    have hlt : a.val < 30 := ZMod.val_lt a
    have hcases : a.val = 0 ∨ a.val = 10 ∨ a.val = 20 := by omega
    rcases hcases with h | h | h <;> (rw [← ZMod.natCast_zmod_val a, h]; decide)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, (divisorSubgroup 30 3).zero_mem, by decide⟩
    · exact ⟨10, (mem_divisorSubgroup_iff_dvd_val hdvd 10).mpr (by decide), by decide⟩
    · exact ⟨20, (mem_divisorSubgroup_iff_dvd_val hdvd 20).mpr (by decide), by decide⟩

/-- Specializing `pqrSetC` at $(p, q, r) = (2, 3, 5)$ recovers `example30SetC`. -/
theorem pqrSetC_two_three_five : pqrSetC 2 3 5 = example30SetC := by
  have hdvd : (6 : ℕ) ∣ 30 := by decide
  ext x; rw [pqrSetC_def, SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hdvd, example30SetC_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hlt : x.val < 30 := ZMod.val_lt x
    have hcases :
        x.val = 0 ∨ x.val = 5 ∨ x.val = 10 ∨ x.val = 15 ∨ x.val = 20 ∨ x.val = 25 := by omega
    rcases hcases with h | h | h | h | h | h <;> (rw [← ZMod.natCast_zmod_val x, h]; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Specializing `pqrVecU` at $(p, q, r) = (2, 3, 5)$ recovers `example30U` on `ZMod 30`. -/
theorem pqrVecU_two_three_five : example30U = pqrVecU 2 3 5 := by
  rw [example30U_def, pqrVecU_def, pqrSetA_two_three_five, pqrSetB_two_three_five]; norm_num

/-- Specializing `pqrVecV` at $(p, q, r) = (2, 3, 5)$ recovers `example30V` on `ZMod 30`. -/
theorem pqrVecV_two_three_five : example30V = pqrVecV 2 3 5 := by
  rw [example30V_def, pqrVecV_def, pqrSetC_two_three_five]

end PQRConstruction

/-! ### Section 3: Time-Frequency Shifted Subgroup Family for General Composite $n$ -/

section CompositeFamily

/-- The time-frequency shifted subgroup-indicator family
$u^{(k)} = T^k M^{-k} \mathbf{1}_{H_d}$ on `ZMod n` associated to a divisor parameter $d$ and
shift index $k$. -/
noncomputable def compositeFamily {n : ℕ} [NeZero n] (d k : ℕ) : ZMod n → ℂ :=
  circulantShift^[k]
    (modulationPow (-(k : ℤ)) (setIndicator (divisorSubgroup n d : Set (ZMod n))))

theorem compositeFamily_def {n : ℕ} [NeZero n] (d k : ℕ) :
    compositeFamily (n := n) d k =
      circulantShift^[k]
        (modulationPow (-(k : ℤ)) (setIndicator (divisorSubgroup n d : Set (ZMod n)))) := by rfl

/-- At shift index $k = 0$, `compositeFamily d 0` is the subgroup indicator $\mathbf{1}_{H_d}$. -/
@[simp] theorem compositeFamily_zero {n : ℕ} [NeZero n] (d : ℕ) :
    compositeFamily (n := n) d 0 = setIndicator (divisorSubgroup n d : Set (ZMod n)) := by
  ext i
  rw [compositeFamily_def, Function.iterate_zero_apply, Nat.cast_zero, neg_zero,
    modulationPow_apply, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]

private lemma stdAddChar_mul_div_eq_zpow {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) (z : ℤ) :
    ZMod.stdAddChar (((z * ((n / d : ℕ) : ℤ) : ℤ) : ZMod n)) =
      (ZMod.stdAddChar (1 : ZMod d)) ^ z := by
  set m := n / d
  have hmd : m * d = n := Nat.div_mul_cancel hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hm_ne : (m : ℂ) ≠ 0 := fun hm0 ↦ by
    rw [Nat.cast_eq_zero.mp hm0, zero_mul] at hmd; exact NeZero.ne n hmd.symm
  have hmd_cast : (m : ℂ) * (d : ℂ) = (n : ℂ) := by exact_mod_cast hmd
  rw [ZMod.stdAddChar_coe, ← AddChar.map_zsmul_eq_zpow, zsmul_one, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [← hmd_cast]
  field_simp [hm_ne, hd_ne]

private lemma notMem_divisorSubgroup_sub_of_mod_ne {n r k : ℕ} [NeZero n] (hr : r ∣ n)
    (hk : k < n / r) {i : ZMod n} (hmod : i.val % (n / r) ≠ k) :
    i - (k : ZMod n) ∉ (divisorSubgroup n r : Set (ZMod n)) := by
  set s := n / r
  have hs_dvd : s ∣ n := Nat.div_dvd_of_dvd hr
  intro hmem
  rw [SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hr] at hmem
  set v := (i - (k : ZMod n)).val
  have hv_cast : ((v + k : ℕ) : ZMod n) = i := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]
  have hval_eq : (v + k) % n = i.val := by
    rw [← ZMod.val_natCast (n := n) (v + k), hv_cast]
  have hmod_eq : i.val % s = k := by
    rw [← hval_eq, Nat.mod_mod_of_dvd _ hs_dvd, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp hmem, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
  exact hmod hmod_eq

/-- Piecewise coordinate formula for `compositeFamily d k` when $d \mid n$, $m = n / d$, and
$k < m$:
$u_i^{(k)} = \zeta_d^{-((i - k) / m) k}$ if $i \bmod m = k$, and $0$ otherwise. -/
theorem compositeFamily_apply_of_dvd {n d k : ℕ} [NeZero n] [NeZero d]
    (hd : d ∣ n) (hk : k < n / d) (i : ZMod n) :
    compositeFamily d k i =
      if i.val % (n / d) = k then
        (ZMod.stdAddChar (1 : ZMod d)) ^ (- ((((i.val - k) / (n / d)) * k : ℕ) : ℤ))
      else 0 := by
  set m := n / d
  set q := i.val / m
  have hm_pos : 0 < m := Nat.zero_lt_of_lt (lt_of_le_of_lt (Nat.zero_le k) hk)
  rw [compositeFamily_def, circulantShift_iterate_apply, modulationPow_apply]
  split_ifs with hmod
  · have hdiv_mod : q * m + k = i.val := by
      have h := Nat.div_add_mod i.val m
      rwa [hmod, mul_comm m q] at h
    have hq_eq : (i.val - k) / m = q := by
      have hsub : i.val - k = q * m := by omega
      rw [hsub, Nat.mul_div_cancel _ hm_pos]
    have hlt_qm : q * m < n := by have := ZMod.val_lt i; omega
    have hisub : i - (k : ZMod n) = (((q * m : ℕ) : ZMod n)) := by
      have hi_cast : i = ((i.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val i).symm
      conv_lhs => rw [hi_cast, ← hdiv_mod]
      push_cast; ring
    have hmem : i - (k : ZMod n) ∈ (divisorSubgroup n d : Set (ZMod n)) := by
      rw [SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hd, hisub,
        ZMod.val_natCast_of_lt hlt_qm]
      exact dvd_mul_left m q
    rw [setIndicator_of_mem hmem, mul_one, hisub, hq_eq]
    have hexp :
        (((-(k : ℤ) : ℤ) : ZMod n) * (((q * m : ℕ) : ZMod n))) =
          (((- (((q * k : ℕ) : ℤ)) * (m : ℤ) : ℤ) : ZMod n)) := by
      push_cast; ring
    exact (congrArg ZMod.stdAddChar hexp).trans
      (stdAddChar_mul_div_eq_zpow hd (- (((q * k : ℕ) : ℤ))))
  · rw [setIndicator_of_notMem (notMem_divisorSubgroup_sub_of_mod_ne hd hk hmod), mul_zero]

/-- The time support of $u^{(0)} = \mathbf{1}_{H_d}$ is the subgroup $H_d$. -/
theorem support_compositeFamily_zero {n : ℕ} [NeZero n] (d : ℕ) :
    Function.support (compositeFamily (n := n) d 0) =
      (divisorSubgroup n d : Set (ZMod n)) := by
  rw [compositeFamily_zero, support_setIndicator]

/-- The time support of `compositeFamily d k` is the translated subgroup coset $k + H_d$. -/
theorem support_compositeFamily {n : ℕ} [NeZero n] (d k : ℕ) :
    Function.support (compositeFamily (n := n) d k) =
      (· + (k : ZMod n)) '' (divisorSubgroup n d : Set (ZMod n)) := by
  rw [compositeFamily_def, support_circulantShift_iterate, support_modulationPow,
    support_setIndicator]
  ext x; simp [add_comm]

/-- Pointwise forward Fourier transform of `compositeFamily d k` when $d \mid n$:
$\hat u^{(k)}(t) = \zeta_n^{kt} \frac{d}{\sqrt{n}} \mathbf{1}_{H_{n/d}}(t - k)$. -/
theorem fourierTransform_compositeFamily {n d : ℕ} [NeZero n] (hd : d ∣ n) (k : ℕ)
    (t : ZMod n) :
    fourierTransform (compositeFamily (n := n) d k) t =
      ZMod.stdAddChar ((k : ZMod n) * t) *
        (((d : ℂ) / (Real.sqrt n : ℂ)) *
          setIndicator (divisorSubgroup n (n / d) : Set (ZMod n)) (t - (k : ZMod n))) := by
  rw [compositeFamily_def, fourierTransform_circulantShift_iterate, modulationPow_apply,
    fourierTransform_modulationPow, fourierTransform_setIndicator_divisorSubgroup hd,
    orthogonalSubgroup_divisorSubgroup hd, Pi.smul_apply, smul_eq_mul, Int.cast_natCast,
    Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]

/-- Piecewise coordinate formula for `fourierTransform (compositeFamily d k)` when $d \mid n$ and
$k < d$:
$\hat u_i^{(k)} = d \zeta_n^{ik} / \sqrt{n}$ if $i \bmod d = k$, and $0$ otherwise. -/
theorem fourierTransform_compositeFamily_apply_of_dvd {n d k : ℕ} [NeZero n]
    (hd : d ∣ n) (hk : k < d) (i : ZMod n) :
    fourierTransform (compositeFamily (n := n) d k) i =
      if i.val % d = k then
        (d : ℂ) * ZMod.stdAddChar (((i.val * k : ℕ) : ZMod n)) / (Real.sqrt n : ℂ)
      else 0 := by
  have hm_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd
  have hdiv_m : n / (n / d) = d := div_div_self_of_dvd hd
  set q := i.val / d
  rw [fourierTransform_compositeFamily hd]
  split_ifs with hmod
  · have hdiv_mod : q * d + k = i.val := by
      have h := Nat.div_add_mod i.val d
      rwa [hmod, mul_comm d q] at h
    have hlt_qd : q * d < n := by have := ZMod.val_lt i; omega
    have hisub : i - (k : ZMod n) = (((q * d : ℕ) : ZMod n)) := by
      have hi_cast : i = ((i.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val i).symm
      conv_lhs => rw [hi_cast, ← hdiv_mod]
      push_cast; ring
    have hmem : i - (k : ZMod n) ∈ (divisorSubgroup n (n / d) : Set (ZMod n)) := by
      rw [SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hm_dvd, hdiv_m, hisub,
        ZMod.val_natCast_of_lt hlt_qd]
      exact dvd_mul_left d q
    rw [setIndicator_of_mem hmem, mul_one]
    have hchar : ZMod.stdAddChar ((k : ZMod n) * i) =
        ZMod.stdAddChar (((i.val * k : ℕ) : ZMod n)) := by
      congr 1; rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
    rw [hchar]; ring
  · have hnotMem : i - (k : ZMod n) ∉ (divisorSubgroup n (n / d) : Set (ZMod n)) :=
      notMem_divisorSubgroup_sub_of_mod_ne hm_dvd (hdiv_m.symm ▸ hk) (hdiv_m.symm ▸ hmod)
    rw [setIndicator_of_notMem hnotMem, mul_zero, mul_zero]

/-- Pointwise inverse Fourier transform of `compositeFamily d k` when $d \mid n$:
$\check u^{(k)}(t) = \zeta_n^{-kt} \frac{d}{\sqrt{n}} \mathbf{1}_{H_{n/d}}(t + k)$. -/
theorem invFourierTransform_compositeFamily {n d : ℕ} [NeZero n] (hd : d ∣ n) (k : ℕ)
    (t : ZMod n) :
    invFourierTransform (compositeFamily (n := n) d k) t =
      ZMod.stdAddChar (((-(k : ℤ)) : ZMod n) * t) *
        (((d : ℂ) / (Real.sqrt n : ℂ)) *
          setIndicator (divisorSubgroup n (n / d) : Set (ZMod n)) (t + (k : ZMod n))) := by
  rw [compositeFamily_def, invFourierTransform_circulantShift_iterate, modulationPow_apply,
    invFourierTransform_modulationPow, invFourierTransform_setIndicator_divisorSubgroup hd,
    orthogonalSubgroup_divisorSubgroup hd, Pi.smul_apply, smul_eq_mul, Int.cast_neg,
    Int.cast_natCast, sub_neg_eq_add]

/-- Forward frequency support of `compositeFamily d k` when $d \mid n$:
$\mathrm{supp}(\hat u^{(k)}) = k + H_{n/d}$. -/
theorem support_fourierTransform_compositeFamily {n d : ℕ} [NeZero n] (hd : d ∣ n) (k : ℕ) :
    Function.support (fourierTransform (compositeFamily (n := n) d k)) =
      (· + (k : ZMod n)) '' (divisorSubgroup n (n / d) : Set (ZMod n)) := by
  have hd_ne : d ≠ 0 := fun h0 ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
  have hscale : ((d : ℂ) / (Real.sqrt n : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hd_ne) (sqrt_natCast_ne_zero_local n)
  ext t
  rw [Function.mem_support, fourierTransform_compositeFamily hd,
    mul_ne_zero_iff_left (stdAddChar_ne_zero_local ((k : ZMod n) * t)),
    mul_ne_zero_iff_left hscale, setIndicator_apply_ne_zero_iff]
  exact ⟨fun ht ↦ ⟨t - (k : ZMod n), ht, sub_add_cancel t (k : ZMod n)⟩,
    fun ⟨a, ha, hat⟩ ↦ by subst hat; simpa using ha⟩

/-- Forward frequency support of $u^{(0)}$ when $d \mid n$:
$\mathrm{supp}(\hat u^{(0)}) = H_{n/d}$. -/
theorem support_fourierTransform_compositeFamily_zero {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Function.support (fourierTransform (compositeFamily (n := n) d 0)) =
      (divisorSubgroup n (n / d) : Set (ZMod n)) := by
  simpa using support_fourierTransform_compositeFamily (n := n) hd 0

/-- Inverse frequency support of `compositeFamily d k` when $d \mid n$:
$\mathrm{supp}(\check u^{(k)}) = -k + H_{n/d}$. -/
theorem support_invFourierTransform_compositeFamily {n d : ℕ} [NeZero n] (hd : d ∣ n) (k : ℕ) :
    Function.support (invFourierTransform (compositeFamily (n := n) d k)) =
      (· - (k : ZMod n)) '' (divisorSubgroup n (n / d) : Set (ZMod n)) := by
  have hd_ne : d ≠ 0 := fun h0 ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
  have hscale : ((d : ℂ) / (Real.sqrt n : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hd_ne) (sqrt_natCast_ne_zero_local n)
  ext t
  rw [Function.mem_support, invFourierTransform_compositeFamily hd,
    mul_ne_zero_iff_left (stdAddChar_ne_zero_local (((-(k : ℤ)) : ZMod n) * t)),
    mul_ne_zero_iff_left hscale, setIndicator_apply_ne_zero_iff]
  exact ⟨fun ht ↦ ⟨t + (k : ZMod n), ht, add_sub_cancel_right t (k : ZMod n)⟩,
    fun ⟨a, ha, hat⟩ ↦ by subst hat; simpa using ha⟩

/-- Inverse frequency support of $u^{(0)}$ when $d \mid n$:
$\mathrm{supp}(\check u^{(0)}) = H_{n/d}$. -/
theorem support_invFourierTransform_compositeFamily_zero {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Function.support (invFourierTransform (compositeFamily (n := n) d 0)) =
      (divisorSubgroup n (n / d) : Set (ZMod n)) := by
  simpa using support_invFourierTransform_compositeFamily (n := n) hd 0

/-- For $d \mid n$ and $k \le d$, since $d \in H_{n/d}$, the coset $-k + H_{n/d}$ equals
$(d - k) + H_{n/d}$. -/
theorem support_invFourierTransform_compositeFamily_eq_add_sub {n d k : ℕ} [NeZero n]
    (hd : d ∣ n) (hk : k ≤ d) :
    Function.support (invFourierTransform (compositeFamily (n := n) d k)) =
      (· + ((d - k : ℕ) : ZMod n)) '' (divisorSubgroup n (n / d) : Set (ZMod n)) := by
  have hd_mem : (d : ZMod n) ∈ divisorSubgroup n (n / d) := by
    rw [divisorSubgroup_def, div_div_self_of_dvd hd]
    exact AddSubgroup.mem_zmultiples (d : ZMod n)
  rw [support_invFourierTransform_compositeFamily hd]; ext t
  simp only [Set.mem_image, SetLike.mem_coe, Nat.cast_sub hk]
  exact ⟨fun ⟨a, ha, hat⟩ ↦ ⟨a - (d : ZMod n), (divisorSubgroup n (n / d)).sub_mem ha hd_mem,
      by subst hat; ring⟩,
    fun ⟨a, ha, hat⟩ ↦ ⟨a + (d : ZMod n), (divisorSubgroup n (n / d)).add_mem ha hd_mem,
      by subst hat; ring⟩⟩

/-- If $d \mid n$ and $d < \sqrt{2n}$, then $\lfloor d / 2 \rfloor < n / d$. -/
theorem compositeFamily_div_two_lt_div {n d : ℕ} (hd : d ∣ n)
    (hd_lt : (d : ℝ) < Real.sqrt (2 * (n : ℝ))) :
    d / 2 < n / d := by
  have hsq_real : (d : ℝ) ^ 2 < 2 * (n : ℝ) := (Real.lt_sqrt (Nat.cast_nonneg d)).mp hd_lt
  have hsq_nat : d * d < 2 * n := by
    rw [sq] at hsq_real
    exact_mod_cast hsq_real
  have hdm : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rw [zero_mul] at hdm; omega
    · exact hpos
  rw [← hdm] at hsq_nat
  have hlt : d < 2 * (n / d) := by nlinarith
  omega

/-- Every member of `compositeFamily d k` is non-zero when $d \mid n$ and $1 < d$. -/
theorem compositeFamily_ne_zero {n d : ℕ} [NeZero n] (hd_dvd : d ∣ n) (hd_gt : 1 < d)
    (k : ℕ) :
    compositeFamily (n := n) d k ≠ 0 := by
  intro h0
  have hft : fourierTransform (compositeFamily (n := n) d k) (k : ZMod n) = 0 := by
    rw [h0, fourierTransform_zero, Pi.zero_apply]
  rw [fourierTransform_compositeFamily hd_dvd, sub_self,
    setIndicator_of_mem (divisorSubgroup n (n / d)).zero_mem, mul_one] at hft
  have hscale : ((d : ℂ) / (Real.sqrt n : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hd_gt).ne')
      (sqrt_natCast_ne_zero_local n)
  exact mul_ne_zero (stdAddChar_ne_zero_local ((k : ZMod n) * (k : ZMod n))) hscale hft

private lemma disjoint_coset_divisorSubgroup {n r a b : ℕ} [NeZero n] (hr : r ∣ n)
    (ha : a < n / r) (hb : b < n / r) (hab : a ≠ b) :
    Disjoint ((· + (a : ZMod n)) '' (divisorSubgroup n r : Set (ZMod n)))
      ((· + (b : ZMod n)) '' (divisorSubgroup n r : Set (ZMod n))) := by
  set s := n / r
  have hs_dvd : s ∣ n := Nat.div_dvd_of_dvd hr
  rw [Set.disjoint_left]
  rintro x ⟨h₁, hh₁, hxh₁⟩ ⟨h₂, hh₂, hxh₂⟩
  dsimp only at hxh₁ hxh₂
  have hdvd₁ : s ∣ h₁.val := (mem_divisorSubgroup_iff_dvd_val hr h₁).mp hh₁
  have hdvd₂ : s ∣ h₂.val := (mem_divisorSubgroup_iff_dvd_val hr h₂).mp hh₂
  have hval₁ : x.val % s = a := by
    have hx₁ : (((h₁.val + a : ℕ) : ZMod n)) = x := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hxh₁]
    have hv₁ : (h₁.val + a) % n = x.val := by
      rw [← ZMod.val_natCast (n := n) (h₁.val + a), hx₁]
    rw [← hv₁, Nat.mod_mod_of_dvd _ hs_dvd, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp hdvd₁, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have hval₂ : x.val % s = b := by
    have hx₂ : (((h₂.val + b : ℕ) : ZMod n)) = x := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hxh₂]
    have hv₂ : (h₂.val + b) % n = x.val := by
      rw [← ZMod.val_natCast (n := n) (h₂.val + b), hx₂]
    rw [← hv₂, Nat.mod_mod_of_dvd _ hs_dvd, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp hdvd₂, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  exact hab (hval₁.symm.trans hval₂)

/-- Pairwise disjointness of time supports for distinct indices $k, k' \le \lfloor d / 2 \rfloor$
when $d \mid n$ and $d < \sqrt{2n}$. -/
theorem disjoint_support_compositeFamily {n d k k' : ℕ} [NeZero n]
    (hd_dvd : d ∣ n) (hd_lt : (d : ℝ) < Real.sqrt (2 * (n : ℝ)))
    (hk : k ≤ d / 2) (hk' : k' ≤ d / 2) (hne : k ≠ k') :
    Disjoint (Function.support (compositeFamily (n := n) d k))
      (Function.support (compositeFamily (n := n) d k')) := by
  have hdiv_lt : d / 2 < n / d := compositeFamily_div_two_lt_div hd_dvd hd_lt
  rw [support_compositeFamily, support_compositeFamily]
  exact disjoint_coset_divisorSubgroup hd_dvd (lt_of_le_of_lt hk hdiv_lt)
    (lt_of_le_of_lt hk' hdiv_lt) hne

/-- Pairwise disjointness of forward and inverse frequency supports
$\mathrm{supp}(\hat u^{(k)})$ and $\mathrm{supp}(\check u^{(k')})$ for distinct indices
$k, k' \le \lfloor d / 2 \rfloor$ when $d \mid n$ and $1 < d$. -/
theorem disjoint_support_fourierTransform_invFourierTransform_compositeFamily {n d k k' : ℕ}
    [NeZero n] (hd_dvd : d ∣ n) (hd_gt : 1 < d)
    (hk : k ≤ d / 2) (hk' : k' ≤ d / 2) (hne : k ≠ k') :
    Disjoint (Function.support (fourierTransform (compositeFamily (n := n) d k)))
      (Function.support (invFourierTransform (compositeFamily (n := n) d k'))) := by
  have hm_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
  have hdiv_m : n / (n / d) = d := div_div_self_of_dvd hd_dvd
  have hk_lt : k < n / (n / d) := by rw [hdiv_m]; omega
  rw [support_fourierTransform_compositeFamily hd_dvd]
  rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
  · rw [support_invFourierTransform_compositeFamily_zero hd_dvd]
    simpa using disjoint_coset_divisorSubgroup hm_dvd hk_lt
      (by rw [hdiv_m]; exact Nat.zero_lt_of_lt hd_gt) hne
  · rw [support_invFourierTransform_compositeFamily_eq_add_sub hd_dvd (by omega)]
    exact disjoint_coset_divisorSubgroup hm_dvd hk_lt (by rw [hdiv_m]; omega) (by omega)

/-- Any two distinct members $u^{(k)}, u^{(k')}$ of `compositeFamily d` with
$k, k' \le \lfloor d / 2 \rfloor$ have bi-disjoint time and frequency supports whenever $d \mid n$
and $1 < d < \sqrt{2n}$. -/
theorem hasBiDisjointSupport_compositeFamily {n d k k' : ℕ} [NeZero n]
    (hd_dvd : d ∣ n) (hd_gt : 1 < d) (hd_lt : (d : ℝ) < Real.sqrt (2 * (n : ℝ)))
    (hk : k ≤ d / 2) (hk' : k' ≤ d / 2) (hne : k ≠ k') :
    HasBiDisjointSupport (compositeFamily (n := n) d k) (compositeFamily (n := n) d k') :=
  hasBiDisjointSupport_iff_disjoint_support.mpr
    ⟨disjoint_support_compositeFamily hd_dvd hd_lt hk hk' hne,
      disjoint_support_fourierTransform_invFourierTransform_compositeFamily
        hd_dvd hd_gt hk hk' hne⟩

/-- Indexed-family formulation of mutual bi-disjointness: for any divisor $d \mid n$ satisfying
$1 < d < \sqrt{2n}$, there exist $1 + \lfloor d / 2 \rfloor$ distinct non-zero vectors in
$\mathbb{C}^n \setminus \{0\}$ that pairwise have bi-disjoint time and frequency supports. -/
theorem exists_mutually_biDisjointSupport_of_dvd {n d : ℕ} [NeZero n]
    (hd_dvd : d ∣ n) (hd_gt : 1 < d) (hd_lt : (d : ℝ) < Real.sqrt (2 * (n : ℝ))) :
    ∃ u : Fin (1 + d / 2) → (ZMod n → ℂ),
      Function.Injective u ∧ (∀ k, u k ≠ 0) ∧
        Pairwise fun k k' ↦ HasBiDisjointSupport (u k) (u k') := by
  let u : Fin (1 + d / 2) → (ZMod n → ℂ) := fun k ↦ compositeFamily (n := n) d k.val
  have hne : ∀ k : Fin (1 + d / 2), u k ≠ 0 :=
    fun k ↦ compositeFamily_ne_zero hd_dvd hd_gt k.val
  have hpair : Pairwise fun k k' : Fin (1 + d / 2) ↦ HasBiDisjointSupport (u k) (u k') :=
    fun _ _ hkk' ↦ hasBiDisjointSupport_compositeFamily hd_dvd hd_gt hd_lt
      (by omega) (by omega) (Fin.val_ne_of_ne hkk')
  have hinj : Function.Injective u := fun k k' heq ↦ by
    by_contra hkk'
    exact hne k <| funext fun i ↦ mul_self_eq_zero.mp <| by
      have hmul := (hasBiDisjointSupport_iff.mp (hpair hkk') i).1
      rwa [← heq] at hmul
  exact ⟨u, hinj, hne, hpair⟩

/-- Finite-set formulation of mutual bi-disjointness: for any divisor $d \mid n$ satisfying
$1 < d < \sqrt{2n}$, there exists a finite subset $S \subseteq \mathbb{C}^n \setminus \{0\}$ of
cardinality $1 + \lfloor d / 2 \rfloor$ whose elements pairwise satisfy `HasBiDisjointSupport`. -/
theorem exists_finset_mutually_biDisjointSupport_of_dvd {n d : ℕ} [NeZero n]
    (hd_dvd : d ∣ n) (hd_gt : 1 < d) (hd_lt : (d : ℝ) < Real.sqrt (2 * (n : ℝ))) :
    ∃ S : Finset (ZMod n → ℂ),
      S.card = 1 + d / 2 ∧ (∀ u ∈ S, u ≠ 0) ∧
        (S : Set (ZMod n → ℂ)).Pairwise HasBiDisjointSupport := by
  classical
  obtain ⟨u, hinj, hne, hpair⟩ :=
    exists_mutually_biDisjointSupport_of_dvd hd_dvd hd_gt hd_lt
  refine ⟨Finset.univ.image u, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin],
    ?_, ?_⟩
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hne k
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k', _, rfl⟩
    exact hpair fun hkk' ↦ hxy (congrArg u hkk')

private lemma zmod6_cases_local (i : ZMod 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  have hi : i.val < 6 := ZMod.val_lt i
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rw [← ZMod.natCast_zmod_val i]
  rcases hcases with h | h | h | h | h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Specializing `compositeFamily` at $n = 6$, $d = 2$, $k = 0$ recovers
`example6V` $= (1, 0, 0, 1, 0, 0)^T$. -/
theorem compositeFamily_six_two_zero : compositeFamily (n := 6) 2 0 = example6V := by
  have hdvd : (2 : ℕ) ∣ 6 := by decide
  have hnotmem (x : ZMod 6) (hx : ¬ (3 ∣ x.val)) :
      x ∉ (divisorSubgroup 6 2 : Set (ZMod 6)) := by
    rw [SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hdvd]
    exact hx
  have hmem3 : (3 : ZMod 6) ∈ (divisorSubgroup 6 2 : Set (ZMod 6)) := by
    rw [SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hdvd]
    decide
  ext i; rw [compositeFamily_zero, example6V_apply]
  rcases zmod6_cases_local i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [setIndicator_of_mem (divisorSubgroup 6 2).zero_mem]; simp
  · rw [setIndicator_of_notMem (hnotmem 1 (by decide))]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  · rw [setIndicator_of_notMem (hnotmem 2 (by decide))]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  · rw [setIndicator_of_mem hmem3]; simp
  · rw [setIndicator_of_notMem (hnotmem 4 (by decide))]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  · rw [setIndicator_of_notMem (hnotmem 5 (by decide))]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl

/-- Specializing `compositeFamily` at $n = 6$, $d = 2$, $k = 1$ recovers
`example6U` $= (0, 1, 0, 0, -1, 0)^T$. -/
theorem compositeFamily_six_two_one : compositeFamily (n := 6) 2 1 = example6U := by
  have hind : setIndicator (divisorSubgroup 6 2 : Set (ZMod 6)) = example6V := by
    rw [← compositeFamily_zero, compositeFamily_six_two_zero]
  have hhalf : ZMod.stdAddChar (3 : ZMod 6) = -1 := ZMod.stdAddChar_half_period (h := 3) rfl
  have hzero (x : ZMod 6) (hx1 : ¬ (x - 1 = 0 ∨ x - 1 = 3)) (hx2 : x ≠ 1) (hx3 : x ≠ 4) :
      ZMod.stdAddChar (((-(1 : ℕ) : ℤ) : ZMod 6) * (x - 1)) *
        (if x - 1 = 0 ∨ x - 1 = 3 then (1 : ℂ) else 0) =
      if x = 1 then 1 else if x = 4 then -1 else 0 := by
    split_ifs; ring
  ext i
  rw [compositeFamily_def, Function.iterate_one, circulantShift_apply, modulationPow_apply, hind,
    example6V_apply, example6U_apply]
  rcases zmod6_cases_local i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hzero 0 (by decide) (by decide) (by decide)
  · simp
  · exact hzero 2 (by decide) (by decide) (by decide)
  · exact hzero 3 (by decide) (by decide) (by decide)
  · have h3 : (((-(1 : ℕ) : ℤ) : ZMod 6) * ((4 : ZMod 6) - 1)) = (3 : ZMod 6) := by decide
    have h41 : (4 : ZMod 6) - 1 = 0 ∨ (4 : ZMod 6) - 1 = 3 := Or.inr (by decide)
    have h4ne1 : (4 : ZMod 6) ≠ 1 := by decide
    rw [congrArg ZMod.stdAddChar h3, hhalf]
    simp only [h41, h4ne1, ↓reduceIte]; ring
  · exact hzero 5 (by decide) (by decide) (by decide)

end CompositeFamily

/-! ### Section 4: Prime Obstruction and Exact Composite Characterization -/

section PrimeObstructionAndMainEquivalence

/-- Quantitative support-size bound for bi-disjoint pairs on `ZMod n`: if $(u, v)$ satisfies
`HasBiDisjointSupport u v`, then
$|\mathrm{supp}(u)| + |\mathrm{supp}(v)| + |\mathrm{supp}(\hat u)| + |\mathrm{supp}(\check v)|
\le 2n$. -/
theorem ncard_support_sum_le_two_mul_of_hasBiDisjointSupport {n : ℕ} [NeZero n]
    {u v : ZMod n → ℂ} (h : HasBiDisjointSupport u v) :
    (Function.support u).ncard + (Function.support v).ncard +
      (Function.support (fourierTransform u)).ncard +
      (Function.support (invFourierTransform v)).ncard ≤ 2 * n := by
  rcases hasBiDisjointSupport_iff_disjoint_support.mp h with ⟨htime, hfreq⟩
  have hcard_univ : (Set.univ : Set (ZMod n)).ncard = n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have hle_time : (Function.support u).ncard + (Function.support v).ncard ≤ n := by
    rw [← Set.ncard_union_eq htime]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq hcard_univ
  have hle_freq :
      (Function.support (fourierTransform u)).ncard +
        (Function.support (invFourierTransform v)).ncard ≤ n := by
    rw [← Set.ncard_union_eq hfreq]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq hcard_univ
  omega

/-- Tao's prime-order additive uncertainty principle for `fourierTransform`: for every prime $p$
and every non-zero vector $x \colon \mathbb{Z}_p \to \mathbb{C}$,
$p + 1 \le |\mathrm{supp}(x)| + |\mathrm{supp}(\hat x)|$. -/
theorem prime_add_one_le_ncard_support_add_fourierTransform {p : ℕ} [Fact p.Prime]
    {x : ZMod p → ℂ} (hx : x ≠ 0) :
    p + 1 ≤ (Function.support x).ncard + (Function.support (fourierTransform x)).ncard := by
  rw [ncard_support_fourierTransform_eq_dft]
  exact ZMod.tao_uncertainty_prime hx

/-- For prime $p$, no pair of non-zero vectors $u, v \colon \mathbb{Z}_p \to \mathbb{C}$ satisfies
`HasBiDisjointSupport u v`. -/
theorem not_exists_biDisjointSupport_of_prime {p : ℕ} [Fact p.Prime] :
    ¬ ∃ u v : ZMod p → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ HasBiDisjointSupport u v := by
  rintro ⟨u, v, hu, hv, hbi⟩
  have hupper := ncard_support_sum_le_two_mul_of_hasBiDisjointSupport hbi
  rw [ncard_support_invFourierTransform_eq_fourierTransform] at hupper
  have hlu := prime_add_one_le_ncard_support_add_fourierTransform hu
  have hlv := prime_add_one_le_ncard_support_add_fourierTransform hv
  omega

/-- On the trivial group `ZMod 1`, no pair of non-zero vectors satisfies
`HasBiDisjointSupport u v`. -/
theorem not_exists_biDisjointSupport_one :
    ¬ ∃ u v : ZMod 1 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ HasBiDisjointSupport u v := by
  rintro ⟨u, v, hu, hv, hbi⟩
  have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
  exact mul_ne_zero hu0 hv0 (hasBiDisjointSupport_iff.mp hbi 0).1

/-- Main characterization of bi-disjoint time-frequency supports on finite cyclic groups: for every
non-zero modulus $n$, there exist non-zero vectors $u, v \colon \mathbb{Z}_n \to \mathbb{C}$
satisfying $u_i v_i = \hat u_i \check v_i = 0$ for all $i \in \mathbb{Z}_n$ if and only if $n$ is
composite. -/
theorem exists_biDisjointSupport_iff_isComposite (n : ℕ) [NeZero n] :
    (∃ u v : ZMod n → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ HasBiDisjointSupport u v) ↔ IsComposite n := by
  constructor
  · intro hex
    have hn0 : n ≠ 0 := NeZero.ne n
    have hn1 : n ≠ 1 := fun h1 ↦ not_exists_biDisjointSupport_one (h1 ▸ hex)
    exact isComposite_iff.mpr ⟨by omega, fun hp ↦ @not_exists_biDisjointSupport_of_prime n ⟨hp⟩ hex⟩
  · intro hn
    obtain ⟨d, hd_dvd, hd_gt, hd_lt⟩ := exists_dvd_lt_sqrt_two_mul_of_isComposite hn
    obtain ⟨u, _, hne, hpair⟩ := exists_mutually_biDisjointSupport_of_dvd hd_dvd hd_gt hd_lt
    let i₀ : Fin (1 + d / 2) := ⟨0, by omega⟩
    let i₁ : Fin (1 + d / 2) := ⟨1, by omega⟩
    exact ⟨u i₀, u i₁, hne i₀, hne i₁, hpair (Fin.ne_of_val_ne Nat.zero_ne_one)⟩

end PrimeObstructionAndMainEquivalence

end Papers.arxiv_2608_06335
