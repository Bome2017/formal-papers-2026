module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.PrimePowerMod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-Power Arithmetic Setup, Canonical Unit Factors, and Valuation Trichotomies

This module formalizes the prime-power modular arithmetic, canonical unit-part factorizations,
admissible action-parameter characterizations, weighted binomial cocycle sum identities, and
$p$-adic valuation trichotomies from `arXiv:2606.05520v1` for extensions of a finite cyclic
trivial linear cycle set $H = \mathbb{Z}_{p^\eta}$ by $I = \mathbb{Z}_{p^r}$. All declarations are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.lemma_para_ejemplos`,
  `Papers.arxiv_2606_05520.lemma_para_ejemplos_nat`,
  `Papers.arxiv_2606_05520.remark_complemento_para_ejemplos`,
  `Papers.arxiv_2606_05520.remark_complemento_para_ejemplos_nat`,
  `Papers.arxiv_2606_05520.remark_valuacion_de_p_en_combinatorio`: prime-power root-of-unity
  equivalences for odd primes and for $p = 2, 1 \le r \le 2$, together with the prime-power
  binomial-coefficient divisibility bound.
- `Papers.arxiv_2606_05520.zmodUnitPart`,
  `Papers.arxiv_2606_05520.IsAdmissiblePrimePowerPair`,
  `Papers.arxiv_2606_05520.betaParam`, `Papers.arxiv_2606_05520.kPrimeUnit`,
  `Papers.arxiv_2606_05520.remark_1_11_iff`, `Papers.arxiv_2606_05520.one_le_betaParam`,
  `Papers.arxiv_2606_05520.qParam`, `Papers.arxiv_2606_05520.qPrimeParam`,
  `Papers.arxiv_2606_05520.kDoublePrimeUnit`, `Papers.arxiv_2606_05520.kTriplePrimeUnit`,
  `Papers.arxiv_2606_05520.normElem`: canonical unit-part extraction on
  $\mathbb{Z}/p^r\mathbb{Z}$, admissible pairs $(a, b)$, and valuation parameters $\beta, q, q'$
  with unit factors $k', k'', k'''$.
- `Papers.arxiv_2606_05520.one_add_pow_mul_eq_sum`,
  `Papers.arxiv_2606_05520.cocycle_raw_sum_eq`,
  `Papers.arxiv_2606_05520.spivey_cocycle_sum_eq`: binomial action expansion and Spivey's
  identity reduction of the cyclic $2$-cocycle sum.
- `Papers.arxiv_2606_05520.IsSubsec21Regime`, `Papers.arxiv_2606_05520.uParam21`,
  `Papers.arxiv_2606_05520.sUnit21`: regime predicate, shifted valuation parameter $u$, and
  unit factor $s$ when $r \le \eta$ (for odd $p$) or $r \le \min(2, \eta)$ (for $p = 2$).
- `Papers.arxiv_2606_05520.IsSubsec22Regime`, `Papers.arxiv_2606_05520.uParam22`,
  `Papers.arxiv_2606_05520.sUnit22`, `Papers.arxiv_2606_05520.kappaUnit`,
  `Papers.arxiv_2606_05520.remark_cond_si_q_lt_eta`,
  `Papers.arxiv_2606_05520.subsec22_trichotomy_of_not_all_eq`,
  `Papers.arxiv_2606_05520.remark_caso_eta_le_q`,
  `Papers.arxiv_2606_05520.remark_caso_q_lt_eta`: regime predicate, shifted valuation parameter
  $u$, inverse unit $\kappa$, lower bound $r - \eta \le \min(q, q', \beta)$, and valuation
  identities and trichotomies for $\eta \le q$ and $q < \eta$ when $\eta < r$.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Lemma 1.2: `lemma_para_ejemplos`, `lemma_para_ejemplos_nat`.
  - Remark 1.3: `remark_complemento_para_ejemplos`,
    `remark_complemento_para_ejemplos_nat`.
  - Remark 1.4:
    `remark_valuacion_de_p_en_combinatorio`.
  - Section 2 setup (`\label{pep2pr}`, lines 322–325, 608–636), Remark 2.1, and Remark 2.2:
    `zmodUnitPart`,
    `zmodUnitPart_val_pos_and_le`, `zmodUnitPart_val_bounds`, `IsAdmissiblePrimePowerPair`,
    `admissible_endomorphism_eqns_iff_isAdmissiblePrimePowerPair`, `betaParam`, `kPrimeUnit`,
    `b_eq_pow_betaParam_mul_kPrimeUnit`, `remark_1_11_iff`, `one_le_betaParam`, `qParam`,
    `qPrimeParam`, `kDoublePrimeUnit`, `kTriplePrimeUnit`, `ba_add_a_sub_one_eq`,
    `ba_sub_a_add_one_eq`, `normElem`.
  - Subsection 2.1 setup: `IsSubsec21Regime`, `uParam21`, `sUnit21`,
    `one_le_pVal_sub_one_of_subsec21`, `pVal_sub_one_eq_uParam21_add_one`,
    `uParam21_lt_r_sub_one_of_ne_one`, `a_eq_one_add_pow_uParam21_mul_sUnit21`,
    `remark_1_11_subsec21_iff`, `one_add_pow_mul_eq_sum`, `cocycle_raw_sum_eq`,
    `spivey_cocycle_sum_eq`.
  - Subsection 2.2 setup, Remark 2.13, Remark 2.14, and Remark 2.15: `IsSubsec22Regime`,
    `uParam22`, `sUnit22`, `r_sub_eta_le_pVal_sub_one_of_subsec22`,
    `pVal_sub_one_eq_r_sub_eta_add_uParam22`, `uParam22_lt_eta_of_ne_one`,
    `a_eq_one_add_pow_uParam22_mul_sUnit22`, `remark_cond_si_q_lt_eta`,
    `subsec22_trichotomy_of_not_all_eq`, `ba_eq_b_of_eta_le_qParam`, `remark_caso_eta_le_q`,
    `kappaUnit`, `qParam_eq_pVal_b_add_a_sub_one_of_lt_eta`,
    `qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta`, `remark_caso_q_lt_eta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05520

/-! ### Prime-power root-of-unity equivalences and binomial divisibility -/

private lemma ne_two_of_odd {p : ℕ} (hodd : Odd p) : p ≠ 2 := by
  rintro rfl; obtain ⟨k, hk⟩ := hodd; omega

/-- For an odd prime $p$, $r \ge 1$, $\eta \in \mathbb{N}$, and $a \in \mathbb{Z}/p^r\mathbb{Z}$,
$a^{p^\eta} = 1 \iff a^{p^{\min(r - 1, \eta)}} = 1 \iff
(a \bmod p^{r - \min(r - 1, \eta)}) = 1$. -/
theorem lemma_para_ejemplos {p r η : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    (a : ZMod (p ^ r)) :
    (a ^ (p ^ η) = 1 ↔ a ^ (p ^ min (r - 1) η) = 1) ∧
      (a ^ (p ^ min (r - 1) η) = 1 ↔ (a.cast : ZMod (p ^ (r - min (r - 1) η))) = 1) :=
  ⟨ZMod.pow_prime_pow_eq_one_iff_min hp hr a,
    ZMod.pow_prime_pow_min_eq_one_iff_cast_eq_one hp hr (Or.inl (ne_two_of_odd hodd)) a⟩

/-- Natural-number congruence form of the odd-prime root-of-unity criterion for $a < p^r$:
$a^{p^\eta} \equiv 1 \pmod{p^r} \iff a^{p^{\eta_0}} \equiv 1 \pmod{p^r} \iff
a \equiv 1 \pmod{p^{r - \eta_0}}$ with $\eta_0 = \min(r - 1, \eta)$. -/
theorem lemma_para_ejemplos_nat {p r a η : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    (ha : a < p ^ r) :
    (a ^ (p ^ η) ≡ 1 [MOD p ^ r] ↔ a ^ (p ^ min (r - 1) η) ≡ 1 [MOD p ^ r]) ∧
      (a ^ (p ^ min (r - 1) η) ≡ 1 [MOD p ^ r] ↔ a ≡ 1 [MOD p ^ (r - min (r - 1) η)]) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hcast : ((a : ZMod (p ^ r)).cast : ZMod (p ^ (r - min (r - 1) η))) =
      (a : ZMod (p ^ (r - min (r - 1) η))) := by
    rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt ha]
  simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, hcast] using
    lemma_para_ejemplos (η := η) hp hodd hr (a : ZMod (p ^ r))

/-- Dyadic root-of-unity equivalences for $p = 2$ and $1 \le r \le 2$ in
$\mathbb{Z}/2^r\mathbb{Z}$. -/
theorem remark_complemento_para_ejemplos {r η : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (a : ZMod (2 ^ r)) :
    (a ^ (2 ^ η) = 1 ↔ a ^ (2 ^ min (r - 1) η) = 1) ∧
      (a ^ (2 ^ min (r - 1) η) = 1 ↔ (a.cast : ZMod (2 ^ (r - min (r - 1) η))) = 1) :=
  ⟨ZMod.pow_prime_pow_eq_one_iff_min Nat.prime_two hr1 a,
    ZMod.pow_prime_pow_min_eq_one_iff_cast_eq_one Nat.prime_two hr1 (Or.inr hr2) a⟩

/-- Natural-number congruence form of the dyadic root-of-unity equivalences for $1 \le r \le 2$
and $a < 2^r$. -/
theorem remark_complemento_para_ejemplos_nat {r a η : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (ha : a < 2 ^ r) :
    (a ^ (2 ^ η) ≡ 1 [MOD 2 ^ r] ↔ a ^ (2 ^ min (r - 1) η) ≡ 1 [MOD 2 ^ r]) ∧
      (a ^ (2 ^ min (r - 1) η) ≡ 1 [MOD 2 ^ r] ↔ a ≡ 1 [MOD 2 ^ (r - min (r - 1) η)]) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have hcast : ((a : ZMod (2 ^ r)).cast : ZMod (2 ^ (r - min (r - 1) η))) =
      (a : ZMod (2 ^ (r - min (r - 1) η))) := by
    rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt ha]
  simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, hcast] using
    remark_complemento_para_ejemplos (η := η) hr1 hr2 (a : ZMod (2 ^ r))

/-- If $p$ is prime, $w = p^t v$ and $w' = p^{t'} v'$ with $p \nmid v$, $p \nmid v'$, and
$t \le t'$, then $p^{t' - t} \mid \binom{w'}{w}$. -/
theorem remark_valuacion_de_p_en_combinatorio {p w w' t t' v v' : ℕ} (hp : p.Prime)
    (hw : w = p ^ t * v) (hw' : w' = p ^ t' * v') (hv : ¬ p ∣ v) (hv' : ¬ p ∣ v')
    (htt' : t ≤ t') :
    p ^ (t' - t) ∣ Nat.choose w' w := by
  have hv_ne : v ≠ 0 := by rintro rfl; exact hv (dvd_zero p)
  have hv'_ne : v' ≠ 0 := by rintro rfl; exact hv' (dvd_zero p)
  have hw_pos : 1 ≤ w := hw ▸ Nat.mul_pos (pow_pos hp.pos t) (Nat.pos_of_ne_zero hv_ne)
  have hw'_pos : 1 ≤ w' := hw' ▸ Nat.mul_pos (pow_pos hp.pos t') (Nat.pos_of_ne_zero hv'_ne)
  have habs : w * Nat.choose w' w = w' * Nat.choose (w' - 1) (w - 1) := by
    have h := Nat.add_one_mul_choose_eq (w' - 1) (w - 1)
    rw [Nat.sub_add_cancel hw'_pos, Nat.sub_add_cancel hw_pos] at h
    rw [mul_comm, ← h]
  have hsplit : p ^ t' = p ^ t * p ^ (t' - t) := by rw [← pow_add, Nat.add_sub_cancel' htt']
  have hdvd_prod : p ^ t * p ^ (t' - t) ∣ p ^ t * (v * Nat.choose w' w) := by
    rw [← mul_assoc, ← hw, habs, hw', hsplit, mul_assoc]
    exact dvd_mul_right _ _
  have hdvd_rem : p ^ (t' - t) ∣ v * Nat.choose w' w :=
    (mul_dvd_mul_iff_left (pow_ne_zero t hp.ne_zero)).mp hdvd_prod
  exact ((hp.coprime_iff_not_dvd.mpr hv).pow_left (t' - t)).dvd_of_dvd_mul_left hdvd_rem

/-! ### Canonical unit-part extraction and admissible pairs on $\mathbb{Z}/p^r\mathbb{Z}$ -/

private lemma val_ne_zero_of_ne_zero {p r : ℕ} [Fact p.Prime] {x : ZMod (p ^ r)} (hx : x ≠ 0) :
    x.val ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  exact fun h0 ↦ hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])

private lemma coprime_ordCompl_val_pow {p r : ℕ} [Fact p.Prime] {x : ZMod (p ^ r)} (hx : x ≠ 0) :
    Nat.Coprime (ordCompl[p] x.val) (p ^ r) := by
  have hp : p.Prime := Fact.out
  exact ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl hp (val_ne_zero_of_ne_zero hx))).symm).pow_right r

/-- Canonical unit-part factor in $(\mathbb{Z}/p^r\mathbb{Z})^\times$: sends $0$ to $1$ and any
nonzero $x \in \mathbb{Z}/p^r\mathbb{Z}$ to the unit represented by
$\mathrm{ordCompl}_p(x.\mathrm{val}) = x.\mathrm{val} / p^{\mathrm{pVal}_{p, r}(x)}$. -/
noncomputable def zmodUnitPart (p r : ℕ) [Fact p.Prime] (x : ZMod (p ^ r)) : (ZMod (p ^ r))ˣ :=
  if hx : x = 0 then 1 else ZMod.unitOfCoprime (ordCompl[p] x.val) (coprime_ordCompl_val_pow hx)

/-- Unfolding characterization of `zmodUnitPart` via its value in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem zmodUnitPart_def (p r : ℕ) [Fact p.Prime] (x : ZMod (p ^ r)) :
    (zmodUnitPart p r x : ZMod (p ^ r)) =
      if x = 0 then 1 else (ordCompl[p] x.val : ZMod (p ^ r)) := by
  by_cases hx : x = 0 <;> simp [zmodUnitPart, hx]

/-- At $0 \in \mathbb{Z}/p^r\mathbb{Z}$, the canonical unit factor equals $1$. -/
@[simp, grind =]
theorem zmodUnitPart_zero (p r : ℕ) [Fact p.Prime] : zmodUnitPart p r 0 = 1 := by
  simp [zmodUnitPart]

/-- At $1 \in \mathbb{Z}/p^r\mathbb{Z}$, the canonical unit factor equals $1$. -/
@[simp, grind =]
theorem zmodUnitPart_one (p r : ℕ) [Fact p.Prime] : zmodUnitPart p r 1 = 1 := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim (1 : ZMod (p ^ 0)) 0, zmodUnitPart_zero]
  · have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ hp.one_lt hr.ne'⟩
    apply Units.ext
    rw [zmodUnitPart_def, Units.val_one]
    split_ifs <;> simp [ZMod.val_one]

/-- Canonical prime-power times unit factorization
$p^{\mathrm{pVal}_{p, r}(x)} \cdot \mathrm{zmodUnitPart}_{p, r}(x) = x$. -/
theorem mul_zmodUnitPart {p r : ℕ} [Fact p.Prime] (x : ZMod (p ^ r)) :
    (p : ZMod (p ^ r)) ^ ZMod.pVal p r x * (zmodUnitPart p r x : ZMod (p ^ r)) = x := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  by_cases hx : x = 0
  · subst hx; simp [← Nat.cast_pow]
  · rw [zmodUnitPart_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    have hfac : p ^ ZMod.pVal p r x * ordCompl[p] x.val = x.val := by
      rw [ZMod.pVal_of_ne_zero hx, ← Nat.ordProj_eq_pow_padicValNat hp,
        Nat.ordProj_mul_ordCompl_eq_self]
    rw [← Nat.cast_pow, ← Nat.cast_mul, hfac, ZMod.natCast_zmod_val]

private lemma zmodUnitPart_val_of_ne_zero {p r : ℕ} [Fact p.Prime] {x : ZMod (p ^ r)}
    (hx : x ≠ 0) :
    0 < (zmodUnitPart p r x : ZMod (p ^ r)).val ∧
      (zmodUnitPart p r x : ZMod (p ^ r)).val < p ^ (r - ZMod.pVal p r x) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hval_ne : x.val ≠ 0 := val_ne_zero_of_ne_zero hx
  have hv_lt : ZMod.pVal p r x < r := (ZMod.pVal_lt_iff_ne_zero hp).mpr hx
  have hfac : p ^ ZMod.pVal p r x * ordCompl[p] x.val = x.val := by
    rw [ZMod.pVal_of_ne_zero hx, ← Nat.ordProj_eq_pow_padicValNat hp,
      Nat.ordProj_mul_ordCompl_eq_self]
  have hm_pos : 0 < ordCompl[p] x.val :=
    Nat.pos_of_ne_zero fun hm0 ↦ hval_ne (by rw [← hfac, hm0, mul_zero])
  have hm_lt_sub : ordCompl[p] x.val < p ^ (r - ZMod.pVal p r x) := by
    refine (Nat.mul_lt_mul_left (pow_pos hp.pos (ZMod.pVal p r x))).mp ?_
    rw [hfac, ← pow_add, Nat.add_sub_cancel' hv_lt.le]
    exact x.val_lt
  have hm_lt_pr : ordCompl[p] x.val < p ^ r :=
    lt_of_lt_of_le hm_lt_sub (Nat.pow_le_pow_right hp.pos (Nat.sub_le r _))
  rw [zmodUnitPart_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim, ZMod.val_natCast_of_lt hm_lt_pr]
  exact ⟨hm_pos, hm_lt_sub⟩

/-- Representative bounds for `zmodUnitPart` when $r \ge 1$: for every
$x \in \mathbb{Z}/p^r\mathbb{Z}$, its canonical representative lies in
$(0, p^{r - \mathrm{pVal}_{p, r}(x)}]$. -/
theorem zmodUnitPart_val_pos_and_le {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    0 < (zmodUnitPart p r x : ZMod (p ^ r)).val ∧
      (zmodUnitPart p r x : ZMod (p ^ r)).val ≤ p ^ (r - ZMod.pVal p r x) := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  by_cases hx : x = 0
  · subst hx; simp [ZMod.val_one]
  · exact ⟨(zmodUnitPart_val_of_ne_zero hx).1, (zmodUnitPart_val_of_ne_zero hx).2.le⟩

/-- Strict representative bounds for `zmodUnitPart` at nonzero elements when $r \ge 1$:
$0 < \mathrm{zmodUnitPart}_{p, r}(x).\mathrm{val} < p^{r - \mathrm{pVal}_{p, r}(x)}$. -/
theorem zmodUnitPart_val_bounds {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    x ≠ 0 →
      0 < (zmodUnitPart p r x : ZMod (p ^ r)).val ∧
        (zmodUnitPart p r x : ZMod (p ^ r)).val < p ^ (r - ZMod.pVal p r x) :=
  fun hx ↦ ⟨(zmodUnitPart_val_pos_and_le hr x).1, (zmodUnitPart_val_of_ne_zero hx).2⟩

/-- Admissibility condition on $(a, b) \in (\mathbb{Z}/p^r\mathbb{Z})^2$ defining cyclic
prime-power actions of $\mathbb{Z}/p^\eta\mathbb{Z}$ on $\mathbb{Z}/p^r\mathbb{Z}$:
$a^{p^\eta} = 1$, $p^\eta b = 0$, and $b^2 = 0$. -/
def IsAdmissiblePrimePowerPair (p η r : ℕ) (a b : ZMod (p ^ r)) : Prop :=
  a ^ (p ^ η) = 1 ∧ ((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ∧ b ^ 2 = 0

/-- Definitional equality for `IsAdmissiblePrimePowerPair`. -/
theorem isAdmissiblePrimePowerPair_def (p η r : ℕ) (a b : ZMod (p ^ r)) :
    IsAdmissiblePrimePowerPair p η r a b =
      (a ^ (p ^ η) = 1 ∧ ((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ∧ b ^ 2 = 0) := by rfl

/-- Logical equivalence for `IsAdmissiblePrimePowerPair`. -/
@[simp, grind =]
theorem isAdmissiblePrimePowerPair_iff {p η r : ℕ} {a b : ZMod (p ^ r)} :
    IsAdmissiblePrimePowerPair p η r a b ↔
      a ^ (p ^ η) = 1 ∧ ((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ∧ b ^ 2 = 0 := by rfl

private lemma one_sub_pow_eq_of_sq_eq_zero {R : Type*} [CommRing R] {b : R} (hb2 : b ^ 2 = 0)
    (n : ℕ) : (1 - b) ^ n = 1 - (n : R) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    calc (1 - (n : R) * b) * (1 - b) = 1 - ((n : R) + 1) * b + (n : R) * b ^ 2 := by ring
      _ = 1 - ((n + 1 : ℕ) : R) * b := by simp [hb2]

/-- Equivalence between the four-condition cyclic action system on $\mathbb{Z}/p^r\mathbb{Z}$
($a^{p^\eta} = 1$, $(a - ab)^{p^\eta} = 1$, $p^\eta b = 0$, and $ba - ab = bab$) and
`IsAdmissiblePrimePowerPair p η r a b`. -/
theorem admissible_endomorphism_eqns_iff_isAdmissiblePrimePowerPair {p η r : ℕ} (hp : p.Prime)
    (a b : ZMod (p ^ r)) :
    (a ^ (p ^ η) = 1 ∧ (a - a * b) ^ (p ^ η) = 1 ∧
      ((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ∧ b * a - a * b = b * a * b) ↔
      IsAdmissiblePrimePowerPair p η r a b := by
  rw [isAdmissiblePrimePowerPair_iff]
  constructor
  · rintro ⟨ha, _, hpb, hbab⟩
    have hab0 : a * b ^ 2 = 0 := by
      calc a * b ^ 2 = b * a * b := by ring
        _ = b * a - a * b := hbab.symm
        _ = 0 := by ring
    have ha_inv : a ^ (p ^ η - 1) * a = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos η), ha]
    refine ⟨ha, hpb, ?_⟩
    calc b ^ 2 = (a ^ (p ^ η - 1) * a) * b ^ 2 := by rw [ha_inv, one_mul]
      _ = a ^ (p ^ η - 1) * (a * b ^ 2) := by ring
      _ = 0 := by rw [hab0, mul_zero]
  · rintro ⟨ha, hpb, hb2⟩
    refine ⟨ha, ?_, hpb, ?_⟩
    · rw [show a - a * b = a * (1 - b) by ring, mul_pow, ha, one_mul,
        one_sub_pow_eq_of_sq_eq_zero hb2, hpb, sub_zero]
    · calc b * a - a * b = a * 0 := by ring
        _ = a * b ^ 2 := by rw [hb2]
        _ = b * a * b := by ring

/-! ### Valuation parameters $\beta, q, q'$, unit factors $k', k'', k'''$, and norm element -/

/-- Truncated $p$-adic valuation $\beta = \mathrm{pVal}_{p, r}(b)$ of
$b \in \mathbb{Z}/p^r\mathbb{Z}$. -/
def betaParam (p r : ℕ) (b : ZMod (p ^ r)) : ℕ := ZMod.pVal p r b

/-- Definitional unfolding of `betaParam`. -/
theorem betaParam_def (p r : ℕ) (b : ZMod (p ^ r)) : betaParam p r b = ZMod.pVal p r b := by rfl

/-- At $b = 0$, `betaParam p r 0 = r`. -/
@[simp, grind =]
theorem betaParam_zero (p r : ℕ) : betaParam p r 0 = r := ZMod.pVal_zero p r

/-- Upper bound `betaParam p r b ≤ r` for prime $p$. -/
theorem betaParam_le_r {p r : ℕ} (hp : p.Prime) (b : ZMod (p ^ r)) : betaParam p r b ≤ r :=
  ZMod.pVal_le hp b

/-- Characterization `betaParam p r b < r ↔ b ≠ 0` for prime $p$. -/
theorem betaParam_lt_r_iff_ne_zero {p r : ℕ} (hp : p.Prime) {b : ZMod (p ^ r)} :
    betaParam p r b < r ↔ b ≠ 0 := ZMod.pVal_lt_iff_ne_zero hp

/-- Characterization `betaParam p r b = r ↔ b = 0` for prime $p$. -/
theorem betaParam_eq_r_iff {p r : ℕ} (hp : p.Prime) {b : ZMod (p ^ r)} :
    betaParam p r b = r ↔ b = 0 := ZMod.pVal_eq_r_iff hp

/-- Canonical unit factor $k' \in (\mathbb{Z}/p^r\mathbb{Z})^\times$ of
$b \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying $p^\beta k' = b$ and $k' = 1$ when $b = 0$. -/
noncomputable def kPrimeUnit (p r : ℕ) [Fact p.Prime] (b : ZMod (p ^ r)) : (ZMod (p ^ r))ˣ :=
  zmodUnitPart p r b

/-- Definitional unfolding of `kPrimeUnit`. -/
theorem kPrimeUnit_def (p r : ℕ) [Fact p.Prime] (b : ZMod (p ^ r)) :
    kPrimeUnit p r b = zmodUnitPart p r b := by rfl

/-- At $b = 0$, `kPrimeUnit p r 0 = 1`. -/
@[simp, grind =]
theorem kPrimeUnit_zero (p r : ℕ) [Fact p.Prime] : kPrimeUnit p r 0 = 1 := zmodUnitPart_zero p r

/-- Factorization $p^\beta k' = b$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem b_eq_pow_betaParam_mul_kPrimeUnit {p r : ℕ} [Fact p.Prime] (b : ZMod (p ^ r)) :
    (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) = b :=
  mul_zmodUnitPart b

/-- Representative bounds $0 < (k').\mathrm{val} < p^{r - \beta}$ when $r \ge 1$ and $b \ne 0$. -/
theorem kPrimeUnit_val_bounds {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (b : ZMod (p ^ r)) :
    b ≠ 0 →
      0 < (kPrimeUnit p r b : ZMod (p ^ r)).val ∧
        (kPrimeUnit p r b : ZMod (p ^ r)).val < p ^ (r - betaParam p r b) :=
  zmodUnitPart_val_bounds hr b

/-- Valuation characterization of torsion and nilpotency on $b$: $p^\eta b = 0$ and $b^2 = 0$ in
$\mathbb{Z}/p^r\mathbb{Z}$ hold if and only if $r \le \min(2\beta, \beta + \eta)$. -/
theorem remark_1_11_iff {p η r : ℕ} (hp : p.Prime) (b : ZMod (p ^ r)) :
    (((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ∧ b ^ 2 = 0) ↔
      r ≤ min (2 * betaParam p r b) (betaParam p r b + η) := by
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have h1 : ((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ↔ r ≤ betaParam p r b + η := by
    rw [Nat.cast_pow, ← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp,
      ← betaParam_def]; omega
  have h2 : b ^ 2 = 0 ↔ r ≤ 2 * betaParam p r b := by
    rw [sq, ← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ← betaParam_def]; omega
  rw [h1, h2]; omega

/-- Whenever $r \ge 1$ and $b^2 = 0$ in $\mathbb{Z}/p^r\mathbb{Z}$, $1 \le \beta$. -/
theorem one_le_betaParam {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {b : ZMod (p ^ r)}
    (hb2 : b ^ 2 = 0) : 1 ≤ betaParam p r b := by
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hv := (ZMod.pVal_eq_r_iff hp).mpr (sq b ▸ hb2)
  rw [ZMod.pVal_mul_eq_min hp, ← betaParam_def] at hv
  omega

/-- Truncated $p$-adic valuation $q = \mathrm{pVal}_{p, r}(ba + a - 1)$. -/
def qParam (p r : ℕ) (a b : ZMod (p ^ r)) : ℕ := ZMod.pVal p r (b * a + a - 1)

/-- Truncated $p$-adic valuation $q' = \mathrm{pVal}_{p, r}(ba - a + 1)$. -/
def qPrimeParam (p r : ℕ) (a b : ZMod (p ^ r)) : ℕ := ZMod.pVal p r (b * a - a + 1)

/-- Canonical unit factor $k'' \in (\mathbb{Z}/p^r\mathbb{Z})^\times$ satisfying
$ba + a - 1 = p^q k''$. -/
noncomputable def kDoublePrimeUnit (p r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    (ZMod (p ^ r))ˣ := zmodUnitPart p r (b * a + a - 1)

/-- Canonical unit factor $k''' \in (\mathbb{Z}/p^r\mathbb{Z})^\times$ satisfying
$ba - a + 1 = p^{q'} k'''$. -/
noncomputable def kTriplePrimeUnit (p r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    (ZMod (p ^ r))ˣ := zmodUnitPart p r (b * a - a + 1)

/-- Norm element $N(a) = \sum_{i = 0}^{p^\eta - 1} a^i$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
def normElem (p η r : ℕ) (a : ZMod (p ^ r)) : ZMod (p ^ r) := ∑ i ∈ Finset.range (p ^ η), a ^ i

/-- Definitional unfolding of `qParam`. -/
theorem qParam_def (p r : ℕ) (a b : ZMod (p ^ r)) :
    qParam p r a b = ZMod.pVal p r (b * a + a - 1) := by rfl

/-- Definitional unfolding of `qPrimeParam`. -/
theorem qPrimeParam_def (p r : ℕ) (a b : ZMod (p ^ r)) :
    qPrimeParam p r a b = ZMod.pVal p r (b * a - a + 1) := by rfl

/-- Definitional unfolding of `kDoublePrimeUnit`. -/
theorem kDoublePrimeUnit_def (p r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    kDoublePrimeUnit p r a b = zmodUnitPart p r (b * a + a - 1) := by rfl

/-- Definitional unfolding of `kTriplePrimeUnit`. -/
theorem kTriplePrimeUnit_def (p r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    kTriplePrimeUnit p r a b = zmodUnitPart p r (b * a - a + 1) := by rfl

/-- Unapplied definitional equality for `normElem`. -/
theorem normElem_def (p η r : ℕ) :
    normElem p η r = fun a ↦ ∑ i ∈ Finset.range (p ^ η), a ^ i := by rfl

/-- Evaluation formula for `normElem`. -/
@[simp, grind =]
theorem normElem_apply (p η r : ℕ) (a : ZMod (p ^ r)) :
    normElem p η r a = ∑ i ∈ Finset.range (p ^ η), a ^ i := by rfl

/-- Factorization $ba + a - 1 = p^q k''$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem ba_add_a_sub_one_eq {p r : ℕ} [Fact p.Prime] (a b : ZMod (p ^ r)) :
    b * a + a - 1 =
      (p : ZMod (p ^ r)) ^ qParam p r a b * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) :=
  (mul_zmodUnitPart (b * a + a - 1)).symm

/-- Factorization $ba - a + 1 = p^{q'} k'''$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem ba_sub_a_add_one_eq {p r : ℕ} [Fact p.Prime] (a b : ZMod (p ^ r)) :
    b * a - a + 1 =
      (p : ZMod (p ^ r)) ^ qPrimeParam p r a b * (kTriplePrimeUnit p r a b : ZMod (p ^ r)) :=
  (mul_zmodUnitPart (b * a - a + 1)).symm

/-- Upper bound `qParam p r a b ≤ r` for prime $p$. -/
theorem qParam_le_r {p r : ℕ} (hp : p.Prime) (a b : ZMod (p ^ r)) : qParam p r a b ≤ r :=
  ZMod.pVal_le hp (b * a + a - 1)

/-- Upper bound `qPrimeParam p r a b ≤ r` for prime $p$. -/
theorem qPrimeParam_le_r {p r : ℕ} (hp : p.Prime) (a b : ZMod (p ^ r)) :
    qPrimeParam p r a b ≤ r := ZMod.pVal_le hp (b * a - a + 1)

/-- Divisibility characterization of $q$: for $k \le r$, $p^k \mid ba + a - 1$ in
$\mathbb{Z}/p^r\mathbb{Z}$ if and only if $k \le q$. -/
theorem pow_dvd_ba_add_a_sub_one_iff_le_qParam {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (a b : ZMod (p ^ r)) :
    ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ b * a + a - 1 ↔ k ≤ qParam p r a b :=
  ZMod.pow_dvd_iff_le_pVal hp hk (b * a + a - 1)

/-- Divisibility characterization of $q'$: for $k \le r$, $p^k \mid ba - a + 1$ in
$\mathbb{Z}/p^r\mathbb{Z}$ if and only if $k \le q'$. -/
theorem pow_dvd_ba_sub_a_add_one_iff_le_qPrimeParam {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (a b : ZMod (p ^ r)) :
    ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ b * a - a + 1 ↔ k ≤ qPrimeParam p r a b :=
  ZMod.pow_dvd_iff_le_pVal hp hk (b * a - a + 1)

/-- At $a = 1$, `qParam p r 1 b = betaParam p r b`. -/
@[simp, grind =]
theorem qParam_one_left (p r : ℕ) (b : ZMod (p ^ r)) : qParam p r 1 b = betaParam p r b := by
  simp [qParam_def, betaParam_def]

/-- At $a = 1$, `qPrimeParam p r 1 b = betaParam p r b`. -/
@[simp, grind =]
theorem qPrimeParam_one_left (p r : ℕ) (b : ZMod (p ^ r)) :
    qPrimeParam p r 1 b = betaParam p r b := by simp [qPrimeParam_def, betaParam_def]

/-- At $a = 1$, `kDoublePrimeUnit p r 1 b = kPrimeUnit p r b`. -/
@[simp, grind =]
theorem kDoublePrimeUnit_one_left (p r : ℕ) [Fact p.Prime] (b : ZMod (p ^ r)) :
    kDoublePrimeUnit p r 1 b = kPrimeUnit p r b := by simp [kDoublePrimeUnit_def, kPrimeUnit_def]

/-- At $a = 1$, `kTriplePrimeUnit p r 1 b = kPrimeUnit p r b`. -/
@[simp, grind =]
theorem kTriplePrimeUnit_one_left (p r : ℕ) [Fact p.Prime] (b : ZMod (p ^ r)) :
    kTriplePrimeUnit p r 1 b = kPrimeUnit p r b := by simp [kTriplePrimeUnit_def, kPrimeUnit_def]

/-! ### Binomial action formula and Spivey reduction of the $2$-cocycle sum -/

/-- Binomial expansion $(1 + m)^h y = \sum_{i = 0}^h \binom{h}{i} m^i y$ over any commutative
ring. -/
theorem one_add_pow_mul_eq_sum {R : Type*} [CommRing R] (m y : R) (h : ℕ) :
    (1 + m) ^ h * y = ∑ i ∈ Finset.range (h + 1), (Nat.choose h i : R) * m ^ i * y := by
  rw [add_comm 1 m, add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one]; ring

/-- Reindexing of the cyclic $2$-cocycle sum from $j \mapsto h - 1 - j$ and $1 \le j < h$ to
uniform sums over $0 \le j < h$. -/
theorem cocycle_raw_sum_eq {R : Type*} [CommRing R] (a b f₀ : R) (h h' : ℕ) :
    (∑ j ∈ Finset.range h, (h' : R) * (a ^ (h - 1 - j) * f₀)) +
        (∑ j ∈ Finset.Ico 1 h, (j : R) * (h' : R) * (b * (a ^ j * f₀))) =
      (∑ j ∈ Finset.range h, a ^ j * f₀ * (h' : R)) +
        (∑ j ∈ Finset.range h, (j : R) * b * a ^ j * f₀ * (h' : R)) := by
  congr 1
  · rw [← Finset.sum_range_reflect (fun j ↦ a ^ j * f₀ * (h' : R)) h]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico hh,
        Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_range_choose_eq_choose_succ (h l : ℕ) :
    ∑ j ∈ Finset.range h, Nat.choose j l = Nat.choose h (l + 1) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma one_add_pow_eq_sum_range_of_lt {R : Type*} [CommRing R] (m : R) {j h : ℕ}
    (hj : j < h) : (1 + m) ^ j = ∑ l ∈ Finset.range h, (Nat.choose j l : R) * m ^ l := by
  rw [add_comm 1 m, add_pow]
  have hpad : ∑ l ∈ Finset.range (j + 1), m ^ l * 1 ^ (j - l) * (Nat.choose j l : R) =
      ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : R) * m ^ l :=
    Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [hpad]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_
  rw [Finset.mem_range, not_lt] at hl
  rw [Nat.choose_eq_zero_of_lt (by omega : j < l), Nat.cast_zero, zero_mul]

/-- Unweighted hockey-stick sum $\sum_{j = 0}^{h - 1} (1 + m)^j =
\sum_{l = 0}^{h - 1} \binom{h}{l + 1} m^l$ in any commutative ring. -/
theorem sum_one_add_pow_eq {R : Type*} [CommRing R] (m : R) (h : ℕ) :
    ∑ j ∈ Finset.range h, (1 + m) ^ j =
      ∑ l ∈ Finset.range h, (Nat.choose h (l + 1) : R) * m ^ l := by
  calc ∑ j ∈ Finset.range h, (1 + m) ^ j
      = ∑ j ∈ Finset.range h, ∑ l ∈ Finset.range h, (Nat.choose j l : R) * m ^ l :=
        Finset.sum_congr rfl fun j hj ↦ one_add_pow_eq_sum_range_of_lt m (Finset.mem_range.mp hj)
    _ = ∑ l ∈ Finset.range h, ∑ j ∈ Finset.range h, (Nat.choose j l : R) * m ^ l :=
        Finset.sum_comm
    _ = ∑ l ∈ Finset.range h, (Nat.choose h (l + 1) : R) * m ^ l :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [← Finset.sum_mul, ← Nat.cast_sum, sum_range_choose_eq_choose_succ]

/-- Weighted Spivey sum $\sum_{j = 0}^{h - 1} j (1 + m)^j =
\sum_{l = 0}^{h - 1} \bigl((h - 1)\binom{h}{l + 1} - \binom{h}{l + 2}\bigr) m^l$. -/
theorem sum_mul_one_add_pow_eq {R : Type*} [CommRing R] (m : R) (h : ℕ) :
    ∑ j ∈ Finset.range h, (j : R) * (1 + m) ^ j =
      ∑ l ∈ Finset.range h,
        (((h : R) - 1) * (Nat.choose h (l + 1) : R) - (Nat.choose h (l + 2) : R)) * m ^ l := by
  calc ∑ j ∈ Finset.range h, (j : R) * (1 + m) ^ j
      = ∑ j ∈ Finset.range h, ∑ l ∈ Finset.range h, ((j : R) * (Nat.choose j l : R)) * m ^ l :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [one_add_pow_eq_sum_range_of_lt m (Finset.mem_range.mp hj), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ l ∈ Finset.range h, ∑ j ∈ Finset.range h, ((j : R) * (Nat.choose j l : R)) * m ^ l :=
        Finset.sum_comm
    _ = ∑ l ∈ Finset.range h,
          (((h : R) - 1) * (Nat.choose h (l + 1) : R) - (Nat.choose h (l + 2) : R)) * m ^ l :=
        Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, Nat.sum_mul_choose_eq_ring]

/-- Combined Spivey binomial expansion of the cyclic $2$-cocycle sum over any commutative ring
$R$: for $m, b, f_0 \in R$ and $h, h' \in \mathbb{N}$,
$\sum_{j = 0}^{h - 1} (1 + m)^j f_0 h' + \sum_{j = 0}^{h - 1} j b (1 + m)^j f_0 h'
= \sum_{l = 0}^{h - 1} \binom{h}{l + 1} m^l f_0 h'
+ b \sum_{l = 0}^{h - 1} \bigl((h - 1)\binom{h}{l + 1} - \binom{h}{l + 2}\bigr) m^l f_0 h'$. -/
theorem spivey_cocycle_sum_eq {R : Type*} [CommRing R] (m b f₀ : R) (h h' : ℕ) :
    (∑ j ∈ Finset.range h, (1 + m) ^ j * f₀ * (h' : R)) +
        (∑ j ∈ Finset.range h, (j : R) * b * (1 + m) ^ j * f₀ * (h' : R)) =
      (∑ l ∈ Finset.range h, (Nat.choose h (l + 1) : R) * m ^ l * f₀ * (h' : R)) +
        b * ∑ l ∈ Finset.range h,
          (((h : R) - 1) * (Nat.choose h (l + 1) : R) - (Nat.choose h (l + 2) : R)) *
            m ^ l * f₀ * (h' : R) := by
  congr 1
  · calc ∑ j ∈ Finset.range h, (1 + m) ^ j * f₀ * (h' : R)
        = (∑ j ∈ Finset.range h, (1 + m) ^ j) * (f₀ * (h' : R)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ l ∈ Finset.range h, (Nat.choose h (l + 1) : R) * m ^ l * f₀ * (h' : R) := by
          rw [sum_one_add_pow_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · calc ∑ j ∈ Finset.range h, (j : R) * b * (1 + m) ^ j * f₀ * (h' : R)
        = b * ((∑ j ∈ Finset.range h, (j : R) * (1 + m) ^ j) * (f₀ * (h' : R))) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = b * ∑ l ∈ Finset.range h,
            (((h : R) - 1) * (Nat.choose h (l + 1) : R) - (Nat.choose h (l + 2) : R)) *
              m ^ l * f₀ * (h' : R) := by
          congr 1; rw [sum_mul_one_add_pow_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Regime $r \le \eta$ (for odd $p$) or $r \le \min(2, \eta)$ (for $p = 2$) -/

/-- Parameter regime in which $1 \le r$ and either $p$ is odd with $r \le \eta$ or $p = 2$ with
$r \le \min(2, \eta)$. -/
def IsSubsec21Regime (p η r : ℕ) : Prop :=
  1 ≤ r ∧ ((Odd p ∧ r ≤ η) ∨ (p = 2 ∧ r ≤ min 2 η))

/-- Definitional equality for `IsSubsec21Regime`. -/
theorem isSubsec21Regime_def (p η r : ℕ) :
    IsSubsec21Regime p η r = (1 ≤ r ∧ ((Odd p ∧ r ≤ η) ∨ (p = 2 ∧ r ≤ min 2 η))) := by rfl

/-- Logical equivalence for `IsSubsec21Regime`. -/
@[simp, grind =]
theorem isSubsec21Regime_iff {p η r : ℕ} :
    IsSubsec21Regime p η r ↔ 1 ≤ r ∧ ((Odd p ∧ r ≤ η) ∨ (p = 2 ∧ r ≤ min 2 η)) := by rfl

/-- Positivity $1 \le r$ under `IsSubsec21Regime p η r`. -/
theorem IsSubsec21Regime.one_le_r {p η r : ℕ} (hreg : IsSubsec21Regime p η r) : 1 ≤ r := hreg.1

/-- Exponent bound $r \le \eta$ under `IsSubsec21Regime p η r`. -/
theorem IsSubsec21Regime.r_le_eta {p η r : ℕ} (hreg : IsSubsec21Regime p η r) : r ≤ η := by
  rcases hreg.2 with ⟨_, hle⟩ | ⟨_, hle⟩
  · exact hle
  · exact le_trans hle (min_le_right 2 η)

/-- Root-of-unity applicability condition $p \ne 2 \vee r \le 2$ under
`IsSubsec21Regime p η r`. -/
theorem IsSubsec21Regime.ne_two_or_r_le_two {p η r : ℕ} (hreg : IsSubsec21Regime p η r) :
    p ≠ 2 ∨ r ≤ 2 := by
  rcases hreg.2 with ⟨hodd, _⟩ | ⟨_, hle⟩
  · exact Or.inl (ne_two_of_odd hodd)
  · exact Or.inr (le_trans hle (min_le_left 2 η))

/-- Shifted valuation parameter $u = \mathrm{pVal}_{p, r}(a - 1) - 1$ for $r \le \eta$. -/
def uParam21 (p r : ℕ) (a : ZMod (p ^ r)) : ℕ := ZMod.pVal p r (a - 1) - 1

/-- Canonical unit factor $s = \mathrm{zmodUnitPart}_{p, r}(a - 1)$ for $r \le \eta$. -/
noncomputable def sUnit21 (p r : ℕ) [Fact p.Prime] (a : ZMod (p ^ r)) : (ZMod (p ^ r))ˣ :=
  zmodUnitPart p r (a - 1)

/-- Definitional unfolding of `uParam21`. -/
theorem uParam21_def (p r : ℕ) (a : ZMod (p ^ r)) :
    uParam21 p r a = ZMod.pVal p r (a - 1) - 1 := by rfl

/-- Definitional unfolding of `sUnit21`. -/
theorem sUnit21_def (p r : ℕ) [Fact p.Prime] (a : ZMod (p ^ r)) :
    sUnit21 p r a = zmodUnitPart p r (a - 1) := by rfl

/-- At $a = 1$, `uParam21 p r 1 = r - 1`. -/
@[simp, grind =]
theorem uParam21_one (p r : ℕ) : uParam21 p r 1 = r - 1 := by simp [uParam21_def]

/-- At $a = 1$, `sUnit21 p r 1 = 1`. -/
@[simp, grind =]
theorem sUnit21_one (p r : ℕ) [Fact p.Prime] : sUnit21 p r 1 = 1 := by simp [sUnit21_def]

/-- Upper bound `uParam21 p r a ≤ r - 1` for prime $p$. -/
theorem uParam21_le_r_sub_one {p r : ℕ} (hp : p.Prime) (a : ZMod (p ^ r)) :
    uParam21 p r a ≤ r - 1 := by
  have hle := ZMod.pVal_le hp (a - 1); rw [uParam21_def]; omega

/-- Under `IsSubsec21Regime p η r` and $a^{p^\eta} = 1$, $1 \le \mathrm{pVal}_{p, r}(a - 1)$. -/
theorem one_le_pVal_sub_one_of_subsec21 {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec21Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    1 ≤ ZMod.pVal p r (a - 1) := by
  have hle := (ZMod.pow_prime_pow_eq_one_iff_le_pVal_sub_one hp hreg.one_le_r
    hreg.ne_two_or_r_le_two a).mp ha
  have := hreg.one_le_r; have := hreg.r_le_eta; omega

/-- Under `IsSubsec21Regime p η r` and $a^{p^\eta} = 1$,
`ZMod.pVal p r (a - 1) = uParam21 p r a + 1`. -/
theorem pVal_sub_one_eq_uParam21_add_one {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec21Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    ZMod.pVal p r (a - 1) = uParam21 p r a + 1 := by
  have := one_le_pVal_sub_one_of_subsec21 hp hreg ha; rw [uParam21_def]; omega

/-- Under `IsSubsec21Regime p η r`, $a^{p^\eta} = 1$, and $a \ne 1$,
`uParam21 p r a < r - 1`. -/
theorem uParam21_lt_r_sub_one_of_ne_one {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec21Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) (hne : a ≠ 1) :
    uParam21 p r a < r - 1 := by
  have := one_le_pVal_sub_one_of_subsec21 hp hreg ha
  have := (ZMod.pVal_lt_iff_ne_zero hp).mpr (sub_ne_zero.mpr hne)
  rw [uParam21_def]; omega

/-- Canonical representation $a = 1 + p^{u + 1} s$ under `IsSubsec21Regime p η r` and
$a^{p^\eta} = 1$. -/
theorem a_eq_one_add_pow_uParam21_mul_sUnit21 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec21Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    a = 1 + (p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hfac : (p : ZMod (p ^ r)) ^ ZMod.pVal p r (a - 1) * (sUnit21 p r a : ZMod (p ^ r)) =
      a - 1 := mul_zmodUnitPart (a - 1)
  rw [pVal_sub_one_eq_uParam21_add_one hp hreg ha] at hfac
  exact eq_add_of_sub_eq' hfac.symm

/-- In `IsSubsec21Regime p η r`, $p^\eta b = 0$ and $b^2 = 0$ hold if and only if
$r \le 2\beta$. -/
theorem remark_1_11_subsec21_iff {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec21Regime p η r) (b : ZMod (p ^ r)) :
    (((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 ∧ b ^ 2 = 0) ↔ r ≤ 2 * betaParam p r b := by
  rw [remark_1_11_iff hp b]; have := hreg.r_le_eta; omega

/-! ### Regime $\eta < r$ (for odd $p$) or $(\eta, r) = (1, 2)$ (for $p = 2$) -/

/-- Parameter regime in which $1 \le r$ and either $p$ is odd with $\eta < r$ or
$(p, \eta, r) = (2, 1, 2)$. -/
def IsSubsec22Regime (p η r : ℕ) : Prop :=
  1 ≤ r ∧ ((Odd p ∧ η < r) ∨ (p = 2 ∧ η = 1 ∧ r = 2))

/-- Definitional equality for `IsSubsec22Regime`. -/
theorem isSubsec22Regime_def (p η r : ℕ) :
    IsSubsec22Regime p η r = (1 ≤ r ∧ ((Odd p ∧ η < r) ∨ (p = 2 ∧ η = 1 ∧ r = 2))) := by rfl

/-- Logical equivalence for `IsSubsec22Regime`. -/
@[simp, grind =]
theorem isSubsec22Regime_iff {p η r : ℕ} :
    IsSubsec22Regime p η r ↔ 1 ≤ r ∧ ((Odd p ∧ η < r) ∨ (p = 2 ∧ η = 1 ∧ r = 2)) := by rfl

/-- Positivity $1 \le r$ under `IsSubsec22Regime p η r`. -/
theorem IsSubsec22Regime.one_le_r {p η r : ℕ} (hreg : IsSubsec22Regime p η r) : 1 ≤ r := hreg.1

/-- Strict inequality $\eta < r$ under `IsSubsec22Regime p η r`. -/
theorem IsSubsec22Regime.eta_lt_r {p η r : ℕ} (hreg : IsSubsec22Regime p η r) : η < r := by
  rcases hreg.2 with ⟨_, hlt⟩ | ⟨_, rfl, rfl⟩
  · exact hlt
  · omega

/-- Root-of-unity applicability condition $p \ne 2 \vee r \le 2$ under
`IsSubsec22Regime p η r`. -/
theorem IsSubsec22Regime.ne_two_or_r_le_two {p η r : ℕ} (hreg : IsSubsec22Regime p η r) :
    p ≠ 2 ∨ r ≤ 2 := by
  rcases hreg.2 with ⟨hodd, _⟩ | ⟨_, _, rfl⟩
  · exact Or.inl (ne_two_of_odd hodd)
  · exact Or.inr le_rfl

/-- Shifted valuation parameter $u = \mathrm{pVal}_{p, r}(a - 1) - (r - \eta)$ for $\eta < r$. -/
def uParam22 (p η r : ℕ) (a : ZMod (p ^ r)) : ℕ := ZMod.pVal p r (a - 1) - (r - η)

/-- Canonical unit factor $s = \mathrm{zmodUnitPart}_{p, r}(a - 1)$ for $\eta < r$. -/
noncomputable def sUnit22 (p r : ℕ) [Fact p.Prime] (a : ZMod (p ^ r)) : (ZMod (p ^ r))ˣ :=
  zmodUnitPart p r (a - 1)

/-- Definitional unfolding of `uParam22`. -/
theorem uParam22_def (p η r : ℕ) (a : ZMod (p ^ r)) :
    uParam22 p η r a = ZMod.pVal p r (a - 1) - (r - η) := by rfl

/-- Definitional unfolding of `sUnit22`. -/
theorem sUnit22_def (p r : ℕ) [Fact p.Prime] (a : ZMod (p ^ r)) :
    sUnit22 p r a = zmodUnitPart p r (a - 1) := by rfl

/-- At $a = 1$ with $\eta \le r$, `uParam22 p η r 1 = η`. -/
theorem uParam22_one_of_le {p η r : ℕ} (hηr : η ≤ r) : uParam22 p η r 1 = η := by
  simp only [uParam22_def, sub_self, ZMod.pVal_zero]; omega

/-- At $a = 1$ under `IsSubsec22Regime p η r`, `uParam22 p η r 1 = η`. -/
theorem uParam22_one_of_subsec22 {p η r : ℕ} (hreg : IsSubsec22Regime p η r) :
    uParam22 p η r 1 = η := uParam22_one_of_le hreg.eta_lt_r.le

/-- At $a = 1$, `sUnit22 p r 1 = 1`. -/
@[simp, grind =]
theorem sUnit22_one (p r : ℕ) [Fact p.Prime] : sUnit22 p r 1 = 1 := by simp [sUnit22_def]

/-- Upper bound `uParam22 p η r a ≤ η` for prime $p$ and $\eta \le r$. -/
theorem uParam22_le_eta {p η r : ℕ} (hp : p.Prime) (hηr : η ≤ r) (a : ZMod (p ^ r)) :
    uParam22 p η r a ≤ η := by
  have := ZMod.pVal_le hp (a - 1); rw [uParam22_def]; omega

/-- Under `IsSubsec22Regime p η r` and $a^{p^\eta} = 1$,
$r - \eta \le \mathrm{pVal}_{p, r}(a - 1)$. -/
theorem r_sub_eta_le_pVal_sub_one_of_subsec22 {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec22Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    r - η ≤ ZMod.pVal p r (a - 1) := by
  have := (ZMod.pow_prime_pow_eq_one_iff_le_pVal_sub_one hp hreg.one_le_r
    hreg.ne_two_or_r_le_two a).mp ha
  have := hreg.eta_lt_r; omega

/-- Under `IsSubsec22Regime p η r` and $a^{p^\eta} = 1$,
`ZMod.pVal p r (a - 1) = r - η + uParam22 p η r a`. -/
theorem pVal_sub_one_eq_r_sub_eta_add_uParam22 {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec22Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    ZMod.pVal p r (a - 1) = r - η + uParam22 p η r a := by
  have := r_sub_eta_le_pVal_sub_one_of_subsec22 hp hreg ha; rw [uParam22_def]; omega

/-- Under `IsSubsec22Regime p η r`, $a^{p^\eta} = 1$, and $a \ne 1$,
`uParam22 p η r a < η`. -/
theorem uParam22_lt_eta_of_ne_one {p η r : ℕ} (hp : p.Prime) (hreg : IsSubsec22Regime p η r)
    {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) (hne : a ≠ 1) :
    uParam22 p η r a < η := by
  have := r_sub_eta_le_pVal_sub_one_of_subsec22 hp hreg ha
  have := (ZMod.pVal_lt_iff_ne_zero hp).mpr (sub_ne_zero.mpr hne)
  have := hreg.eta_lt_r; rw [uParam22_def]; omega

/-- Canonical representation $a = 1 + p^{r - \eta + u} s$ under `IsSubsec22Regime p η r` and
$a^{p^\eta} = 1$. -/
theorem a_eq_one_add_pow_uParam22_mul_sUnit22 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec22Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    a = 1 + (p : ZMod (p ^ r)) ^ (r - η + uParam22 p η r a) *
      (sUnit22 p r a : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hfac : (p : ZMod (p ^ r)) ^ ZMod.pVal p r (a - 1) * (sUnit22 p r a : ZMod (p ^ r)) =
      a - 1 := mul_zmodUnitPart (a - 1)
  rw [pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg ha] at hfac
  exact eq_add_of_sub_eq' hfac.symm

/-! ### Valuation lower bounds and trichotomies for $\eta < r$ -/

/-- Under `IsSubsec22Regime p η r` and `IsAdmissiblePrimePowerPair p η r a b`,
$r - \eta \le \min(q, \min(q', \beta))$, and if $q < \eta$ then $r < 2\eta$. -/
theorem remark_cond_si_q_lt_eta {p η r : ℕ} (hp : p.Prime) (hreg : IsSubsec22Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    r - η ≤ min (qParam p r a b) (min (qPrimeParam p r a b) (betaParam p r b)) ∧
      (qParam p r a b < η → r < 2 * η) := by
  have hβ_min := (remark_1_11_iff hp b).mp hadm.2
  have hβ_le_r := betaParam_le_r hp b
  have hηr := hreg.eta_lt_r
  have hr_le_a := r_sub_eta_le_pVal_sub_one_of_subsec22 hp hreg hadm.1
  have hβ_le_ba : betaParam p r b ≤ ZMod.pVal p r (b * a) := by
    rw [ZMod.pVal_mul_eq_min hp, ← betaParam_def]; omega
  have hr_le_q : r - η ≤ qParam p r a b := by
    have := ZMod.pVal_add_ge_min hp (b * a) (a - 1)
    rw [qParam_def, show b * a + a - 1 = b * a + (a - 1) by ring]; omega
  have hr_le_q' : r - η ≤ qPrimeParam p r a b := by
    have := ZMod.pVal_sub_ge_min hp (b * a) (a - 1)
    rw [qPrimeParam_def, show b * a - a + 1 = b * a - (a - 1) by ring]; omega
  exact ⟨by omega, fun _ ↦ by omega⟩

private lemma pVal_add_eq_min_of_ne {p r : ℕ} (hp : p.Prime) {x y : ZMod (p ^ r)}
    (hne : ZMod.pVal p r x ≠ ZMod.pVal p r y) :
    ZMod.pVal p r (x + y) = min (ZMod.pVal p r x) (ZMod.pVal p r y) := by
  have hge := ZMod.pVal_add_ge_min hp x y
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : min (ZMod.pVal p r (x + y)) (ZMod.pVal p r y) ≤ ZMod.pVal p r x := by
      simpa [add_sub_cancel_right] using ZMod.pVal_sub_ge_min hp (x + y) y
    omega
  · have : min (ZMod.pVal p r (x + y)) (ZMod.pVal p r x) ≤ ZMod.pVal p r y := by
      simpa [add_sub_cancel_left] using ZMod.pVal_sub_ge_min hp (x + y) x
    omega

private lemma pVal_sub_eq_min_of_ne {p r : ℕ} (hp : p.Prime) {x y : ZMod (p ^ r)}
    (hne : ZMod.pVal p r x ≠ ZMod.pVal p r y) :
    ZMod.pVal p r (x - y) = min (ZMod.pVal p r x) (ZMod.pVal p r y) := by
  have hneg := ZMod.pVal_neg hp y
  rw [sub_eq_add_neg, pVal_add_eq_min_of_ne hp (by rwa [hneg]), hneg]

private lemma isUnit_two_zmod_pow {p r : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsUnit (2 : ZMod (p ^ r)) := by
  have hndvd : ¬ p ∣ 2 := fun hdvd ↦
    ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim hp.ne_one (ne_two_of_odd hodd)
  exact (ZMod.isUnit_iff_coprime 2 (p ^ r)).mpr
    (((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right r)

private lemma isUnit_of_pow_prime_pow_eq_one {p η r : ℕ} (hp : p.Prime) {a : ZMod (p ^ r)}
    (ha : a ^ (p ^ η) = 1) : IsUnit a := by
  have hmul : a * a ^ (p ^ η - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp.pos η), ha]
  exact ⟨⟨a, a ^ (p ^ η - 1), hmul, by rw [mul_comm, hmul]⟩, rfl⟩

/-- General odd-prime valuation trichotomy in `IsSubsec22Regime p η r`: for an admissible pair
$(a, b)$, if $p$ is odd and $q, q', \beta$ are not all equal, then $a \ne 1$, one of
$(q = q' = r - \eta + u < \beta)$, $(q' = \beta = r - \eta + u < q)$, or
$(q = \beta = r - \eta + u < q')$ holds, and $u < \min(q, \min(q', \beta))$. -/
theorem subsec22_trichotomy_of_not_all_eq {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec22Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hodd : Odd p)
    (hne_all : ¬ (qParam p r a b = qPrimeParam p r a b ∧ qParam p r a b = betaParam p r b)) :
    a ≠ 1 ∧
      ((qParam p r a b = qPrimeParam p r a b ∧
          qPrimeParam p r a b = r - η + uParam22 p η r a ∧
          r - η + uParam22 p η r a < betaParam p r b) ∨
        (qPrimeParam p r a b = betaParam p r b ∧
          betaParam p r b = r - η + uParam22 p η r a ∧
          r - η + uParam22 p η r a < qParam p r a b) ∨
        (qParam p r a b = betaParam p r b ∧
          betaParam p r b = r - η + uParam22 p η r a ∧
          r - η + uParam22 p η r a < qPrimeParam p r a b)) ∧
      uParam22 p η r a < min (qParam p r a b) (min (qPrimeParam p r a b) (betaParam p r b)) := by
  have ha_ne_one : a ≠ 1 := by rintro rfl; exact hne_all ⟨by simp, by simp⟩
  set x : ZMod (p ^ r) := b * a + a - 1
  set y : ZMod (p ^ r) := b * a - a + 1
  set q := qParam p r a b; set q' := qPrimeParam p r a b; set β := betaParam p r b
  set u := uParam22 p η r a; set m := r - η + u
  have hx_q : ZMod.pVal p r x = q := (qParam_def p r a b).symm
  have hy_q' : ZMod.pVal p r y = q' := (qPrimeParam_def p r a b).symm
  have hm_eq : ZMod.pVal p r (a - 1) = m :=
    pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg hadm.1
  have hu2 : IsUnit (2 : ZMod (p ^ r)) := isUnit_two_zmod_pow hp hodd
  have hu2a : IsUnit (2 * a) := hu2.mul (isUnit_of_pow_prime_pow_eq_one hp hadm.1)
  have hpVal_sub : ZMod.pVal p r (x - y) = m := by
    have hxy : x - y = (a - 1) * (hu2.unit : ZMod (p ^ r)) := by
      rw [IsUnit.unit_spec]; dsimp [x, y]; ring
    rw [hxy, ZMod.pVal_mul_unit hp, hm_eq]
  have hpVal_add : ZMod.pVal p r (x + y) = β := by
    have hxy : x + y = b * (hu2a.unit : ZMod (p ^ r)) := by
      rw [IsUnit.unit_spec]; dsimp [x, y]; ring
    rw [hxy, ZMod.pVal_mul_unit hp, ← betaParam_def]
  have htri : (q = q' ∧ q' = m ∧ m < β) ∨ (q' = β ∧ β = m ∧ m < q) ∨
      (q = β ∧ β = m ∧ m < q') := by
    rcases lt_trichotomy q q' with hqq' | hqq' | hq'q
    · right; right
      have h1 := pVal_add_eq_min_of_ne hp (x := x) (y := y) (by rw [hx_q, hy_q']; exact hqq'.ne)
      have h2 := pVal_sub_eq_min_of_ne hp (x := x) (y := y) (by rw [hx_q, hy_q']; exact hqq'.ne)
      rw [hx_q, hy_q', hpVal_add] at h1; rw [hx_q, hy_q', hpVal_sub] at h2; omega
    · left
      have hq_ne_β : q ≠ β := fun hqβ ↦ hne_all ⟨hqq', hqβ⟩
      have hq_le_β : q ≤ β := by
        have h := ZMod.pVal_add_ge_min hp x y; rw [hx_q, hy_q', hpVal_add] at h; omega
      have hpVal_2x : ZMod.pVal p r ((x + y) + (x - y)) = q := by
        rw [show (x + y) + (x - y) = x * (hu2.unit : ZMod (p ^ r)) by rw [IsUnit.unit_spec]; ring,
          ZMod.pVal_mul_unit hp, hx_q]
      have hmin_βm : min β m ≤ q := by
        have h := ZMod.pVal_add_ge_min hp (x + y) (x - y)
        rwa [hpVal_add, hpVal_sub, hpVal_2x] at h
      have hqm : q = min β m := by
        have h := pVal_add_eq_min_of_ne hp (x := x + y) (y := x - y)
          (by rw [hpVal_add, hpVal_sub]; omega)
        rwa [hpVal_add, hpVal_sub, hpVal_2x] at h
      exact ⟨hqq', by omega, by omega⟩
    · right; left
      have h1 := pVal_add_eq_min_of_ne hp (x := x) (y := y) (by rw [hx_q, hy_q']; exact hq'q.ne')
      have h2 := pVal_sub_eq_min_of_ne hp (x := x) (y := y) (by rw [hx_q, hy_q']; exact hq'q.ne')
      rw [hx_q, hy_q', hpVal_add] at h1; rw [hx_q, hy_q', hpVal_sub] at h2; omega
  have := hreg.eta_lt_r
  exact ⟨ha_ne_one, htri, by rcases htri with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩

/-! ### Case $\eta \le q$ in the regime $\eta < r$ -/

/-- When $(a, b)$ is admissible and $\eta \le q$, $ba = b$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem ba_eq_b_of_eta_le_qParam {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hηq : η ≤ qParam p r a b) :
    b * a = b := by
  have hid : b * a - b = (b * a + a - 1) * b - b ^ 2 * a := by ring
  have hsplit : (p : ZMod (p ^ r)) ^ qParam p r a b =
      (p : ZMod (p ^ r)) ^ (qParam p r a b - η) * ((p ^ η : ℕ) : ZMod (p ^ r)) := by
    rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hηq]
  have hzero : (b * a + a - 1) * b = 0 := by
    rw [ba_add_a_sub_one_eq, hsplit]
    calc (p : ZMod (p ^ r)) ^ (qParam p r a b - η) * ((p ^ η : ℕ) : ZMod (p ^ r)) *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * b
        = (p : ZMod (p ^ r)) ^ (qParam p r a b - η) *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) *
            (((p ^ η : ℕ) : ZMod (p ^ r)) * b) := by ring
      _ = 0 := by rw [hadm.2.1, mul_zero]
  rw [hzero, hadm.2.2, zero_mul, sub_zero] at hid
  exact sub_eq_zero.mp hid

/-- Complete properties for the case $\eta \le q$ in `IsSubsec22Regime p η r`:
$ba = b$, $ba + a - 1 = b + a - 1$, $ba - a + 1 = b - a + 1 = 2b - p^q k''$, and when $p$ is
odd and $\neg(q = q' \wedge q = \beta)$, $a \ne 1$, the valuation trichotomy holds, and
$u < \min(q, \min(q', \beta))$. -/
theorem remark_caso_eta_le_q {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec22Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) :
    b * a = b ∧ b * a + a - 1 = b + a - 1 ∧ b * a - a + 1 = b - a + 1 ∧
      b * a - a + 1 = 2 * b - (p : ZMod (p ^ r)) ^ qParam p r a b *
        (kDoublePrimeUnit p r a b : ZMod (p ^ r)) ∧
      (Odd p → ¬ (qParam p r a b = qPrimeParam p r a b ∧ qParam p r a b = betaParam p r b) →
        a ≠ 1 ∧
          ((qParam p r a b = qPrimeParam p r a b ∧
              qPrimeParam p r a b = r - η + uParam22 p η r a ∧
              r - η + uParam22 p η r a < betaParam p r b) ∨
            (qPrimeParam p r a b = betaParam p r b ∧
              betaParam p r b = r - η + uParam22 p η r a ∧
              r - η + uParam22 p η r a < qParam p r a b) ∨
            (qParam p r a b = betaParam p r b ∧
              betaParam p r b = r - η + uParam22 p η r a ∧
              r - η + uParam22 p η r a < qPrimeParam p r a b)) ∧
          uParam22 p η r a <
            min (qParam p r a b) (min (qPrimeParam p r a b) (betaParam p r b))) := by
  have hp : p.Prime := Fact.out
  have hba : b * a = b := ba_eq_b_of_eta_le_qParam hadm hηq
  refine ⟨hba, by rw [hba], by rw [hba], by rw [← ba_add_a_sub_one_eq, hba]; ring,
    fun hodd hne ↦ subsec22_trichotomy_of_not_all_eq hp hreg hadm hodd hne⟩

/-! ### Case $q < \eta$ in the regime $\eta < r$ -/

/-- Canonical inverse unit $\kappa = (k'')^{-1} \in (\mathbb{Z}/p^r\mathbb{Z})^\times$. -/
noncomputable def kappaUnit (p r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) : (ZMod (p ^ r))ˣ :=
  (kDoublePrimeUnit p r a b)⁻¹

/-- Definitional unfolding of `kappaUnit`. -/
theorem kappaUnit_def (p r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    kappaUnit p r a b = (kDoublePrimeUnit p r a b)⁻¹ := by rfl

/-- Product $\kappa \cdot k'' = 1$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
@[simp, grind =]
theorem kappaUnit_mul_kDoublePrimeUnit {p r : ℕ} [Fact p.Prime] (a b : ZMod (p ^ r)) :
    (kappaUnit p r a b : ZMod (p ^ r)) * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) = 1 := by
  rw [kappaUnit_def, Units.inv_mul]

/-- Product $k'' \cdot \kappa = 1$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
@[simp, grind =]
theorem kDoublePrimeUnit_mul_kappaUnit {p r : ℕ} [Fact p.Prime] (a b : ZMod (p ^ r)) :
    (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * (kappaUnit p r a b : ZMod (p ^ r)) = 1 := by
  rw [kappaUnit_def, Units.mul_inv]

/-- Canonical `kappaUnit` satisfies $p^\eta \kappa k'' = p^\eta$ in
$\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit {p η r : ℕ} [Fact p.Prime]
    (a b : ZMod (p ^ r)) :
    (p : ZMod (p ^ r)) ^ η * (kappaUnit p r a b : ZMod (p ^ r)) *
      (kDoublePrimeUnit p r a b : ZMod (p ^ r)) = (p : ZMod (p ^ r)) ^ η := by
  rw [mul_assoc, kappaUnit_mul_kDoublePrimeUnit, mul_one]

/-- For any $\kappa \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying $p^\eta \kappa k'' = p^\eta$,
when $(a, b)$ is admissible and $q < \eta$, setting $c = p^{\eta - q} \kappa$ gives
$c(ba + a - 1) = p^\eta$, $cba = cb$, and $c(b + a - 1) = p^\eta$. -/
theorem mul_ba_add_a_sub_one_of_qParam_lt_eta {p η r : ℕ} [Fact p.Prime]
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b * a + a - 1) = (p : ZMod (p ^ r)) ^ η ∧
      ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b * a) =
        ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * b ∧
      ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b + a - 1) = (p : ZMod (p ^ r)) ^ η := by
  set c : ZMod (p ^ r) := (p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ
  have hsplit : (p : ZMod (p ^ r)) ^ (η - qParam p r a b) *
      (p : ZMod (p ^ r)) ^ qParam p r a b = (p : ZMod (p ^ r)) ^ η := by
    rw [← pow_add, Nat.sub_add_cancel hqη.le]
  have hc1 : c * (b * a + a - 1) = (p : ZMod (p ^ r)) ^ η := by
    calc c * (b * a + a - 1)
        = ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * (p : ZMod (p ^ r)) ^ qParam p r a b) * κ *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) := by
          rw [ba_add_a_sub_one_eq]; dsimp [c]; ring
      _ = (p : ZMod (p ^ r)) ^ η := by rw [hsplit, hκ]
  have hcba : c * (b * a - b) = 0 := by
    calc c * (b * a - b) = c * (b * a + a - 1) * b - c * b ^ 2 * a := by ring
      _ = ((p ^ η : ℕ) : ZMod (p ^ r)) * b - c * 0 * a := by rw [hc1, hadm.2.2, Nat.cast_pow]
      _ = 0 := by rw [hadm.2.1]; ring
  exact ⟨hc1, sub_eq_zero.mp (by rw [← mul_sub]; exact hcba), by
    calc c * (b + a - 1) = c * (b * a + a - 1) - c * (b * a - b) := by ring
      _ = (p : ZMod (p ^ r)) ^ η := by rw [hc1, hcba, sub_zero]⟩

/-- For any $\kappa \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying $p^\eta \kappa k'' = p^\eta$,
when $(a, b)$ is admissible and $q < \eta$, setting $c = p^{\eta - q} \kappa$ gives
$c(b - a + 1) = c(ba - a + 1) = p^{\eta - q + q'} \kappa k'''$. -/
theorem mul_b_sub_a_add_one_of_qParam_lt_eta {p η r : ℕ} [Fact p.Prime]
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b - a + 1) =
        ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b * a - a + 1) ∧
      ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b - a + 1) =
        (p : ZMod (p ^ r)) ^ (η - qParam p r a b + qPrimeParam p r a b) * κ *
          (kTriplePrimeUnit p r a b : ZMod (p ^ r)) := by
  obtain ⟨_, hcba, _⟩ := mul_ba_add_a_sub_one_of_qParam_lt_eta hadm hqη hκ
  set c : ZMod (p ^ r) := (p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ
  have h1 : c * (b - a + 1) = c * (b * a - a + 1) := by
    calc c * (b - a + 1) = c * b - c * (a - 1) := by ring
      _ = c * (b * a) - c * (a - 1) := by rw [hcba]
      _ = c * (b * a - a + 1) := by ring
  refine ⟨h1, ?_⟩
  rw [h1, ba_sub_a_add_one_eq]; dsimp [c]; rw [pow_add]; ring

/-- In `IsSubsec22Regime p η r`, if $(a, b)$ is admissible and $q < \eta$, then $p$ is odd. -/
theorem odd_of_qParam_lt_eta_subsec22 {p η r : ℕ} (hp : p.Prime)
    (hreg : IsSubsec22Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η) : Odd p := by
  rcases hreg.2 with ⟨hodd, _⟩ | ⟨_, rfl, rfl⟩
  · exact hodd
  · have := (remark_cond_si_q_lt_eta hp hreg hadm).2 hqη; omega

/-- In `IsSubsec22Regime p η r`, if $(a, b)$ is admissible and $q < \eta$, then
$q = \mathrm{pVal}_{p, r}(b + a - 1)$. -/
theorem qParam_eq_pVal_b_add_a_sub_one_of_lt_eta {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec22Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η) :
    qParam p r a b = ZMod.pVal p r (b + a - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hc3⟩ := mul_ba_add_a_sub_one_of_qParam_lt_eta hadm hqη
    (pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b)
  have hpv := congrArg (ZMod.pVal p r) hc3
  rw [show ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * (kappaUnit p r a b : ZMod (p ^ r))) *
        (b + a - 1) = ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * (b + a - 1)) *
        (kappaUnit p r a b : ZMod (p ^ r)) by ring,
    ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp, ZMod.pVal_pow hp] at hpv
  have := hreg.eta_lt_r; omega

/-- In `IsSubsec22Regime p η r`, if $(a, b)$ is admissible and $q < \eta$, then
$q' = \mathrm{pVal}_{p, r}(b - a + 1)$. -/
theorem qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec22Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η) :
    qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) := by
  have hp : p.Prime := Fact.out
  have hηr : η < r := hreg.eta_lt_r
  rcases lt_or_ge (η - qParam p r a b + qPrimeParam p r a b) r with hlt | hge
  · obtain ⟨_, hc2⟩ := mul_b_sub_a_add_one_of_qParam_lt_eta hadm hqη
      (pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b)
    have hpv := congrArg (ZMod.pVal p r) hc2
    rw [show ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * (kappaUnit p r a b : ZMod (p ^ r))) *
          (b - a + 1) = ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * (b - a + 1)) *
          (kappaUnit p r a b : ZMod (p ^ r)) by ring,
      show (p : ZMod (p ^ r)) ^ (η - qParam p r a b + qPrimeParam p r a b) *
          (kappaUnit p r a b : ZMod (p ^ r)) * (kTriplePrimeUnit p r a b : ZMod (p ^ r)) =
          (p : ZMod (p ^ r)) ^ (η - qParam p r a b + qPrimeParam p r a b) *
          ((kappaUnit p r a b * kTriplePrimeUnit p r a b : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) by
        rw [Units.val_mul]; ring,
      ZMod.pVal_mul_unit hp, ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp,
      ZMod.pVal_pow hp] at hpv
    omega
  · have hq_lt_q' : qParam p r a b < qPrimeParam p r a b := by omega
    obtain ⟨_, htri, _⟩ := subsec22_trichotomy_of_not_all_eq hp hreg hadm
      (odd_of_qParam_lt_eta_subsec22 hp hreg hadm hqη) (by rintro ⟨heq, _⟩; omega)
    have hβ_eq : betaParam p r b = r - η + uParam22 p η r a := by
      rcases htri with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, hβm, _⟩ <;> omega
    have hr_le_2β := le_trans ((remark_1_11_iff hp b).mp hadm.2) (min_le_left _ _)
    have hpv_prod : ZMod.pVal p r (b * (a - 1)) = r := by
      rw [ZMod.pVal_mul_eq_min hp, ← betaParam_def,
        pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg hadm.1, ← hβ_eq]; omega
    have hprod_zero : b * (a - 1) = 0 := (ZMod.pVal_eq_r_iff hp).mp hpv_prod
    have hba_eq : b * a - a + 1 = b - a + 1 := by
      calc b * a - a + 1 = (b - a + 1) + b * (a - 1) := by ring
        _ = b - a + 1 := by rw [hprod_zero, add_zero]
    rw [qPrimeParam_def, hba_eq]

/-- Complete properties for the case $q < \eta$ in `IsSubsec22Regime p η r` with any
$\kappa \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying $p^\eta \kappa k'' = p^\eta$:
for $c = p^{\eta - q} \kappa$, $c(ba + a - 1) = p^\eta$ and $c(b + a - 1) = p^\eta$; moreover
$q = \mathrm{pVal}_{p, r}(b + a - 1)$, $q' = \mathrm{pVal}_{p, r}(b - a + 1)$, and when $p$ is
odd and $\neg(q = q' \wedge q = \beta)$, $a \ne 1$, the valuation trichotomy holds, and
$u < \min(q, \min(q', \beta))$. -/
theorem remark_caso_q_lt_eta {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec22Regime p η r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b * a + a - 1) = (p : ZMod (p ^ r)) ^ η ∧
      ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * (b + a - 1) = (p : ZMod (p ^ r)) ^ η ∧
      qParam p r a b = ZMod.pVal p r (b + a - 1) ∧
      qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) ∧
      (Odd p → ¬ (qParam p r a b = qPrimeParam p r a b ∧ qParam p r a b = betaParam p r b) →
        a ≠ 1 ∧
          ((qParam p r a b = qPrimeParam p r a b ∧
              qPrimeParam p r a b = r - η + uParam22 p η r a ∧
              r - η + uParam22 p η r a < betaParam p r b) ∨
            (qPrimeParam p r a b = betaParam p r b ∧
              betaParam p r b = r - η + uParam22 p η r a ∧
              r - η + uParam22 p η r a < qParam p r a b) ∨
            (qParam p r a b = betaParam p r b ∧
              betaParam p r b = r - η + uParam22 p η r a ∧
              r - η + uParam22 p η r a < qPrimeParam p r a b)) ∧
          uParam22 p η r a <
            min (qParam p r a b) (min (qPrimeParam p r a b) (betaParam p r b))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hc1, _, hc3⟩ := mul_ba_add_a_sub_one_of_qParam_lt_eta hadm hqη hκ
  exact ⟨hc1, hc3, qParam_eq_pVal_b_add_a_sub_one_of_lt_eta hreg hadm hqη,
    qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta hreg hadm hqη,
    fun hodd hne ↦ subsec22_trichotomy_of_not_all_eq hp hreg hadm hodd hne⟩

end Papers.arxiv_2606_05520
