module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962v1, https://arxiv.org/abs/2607.24962v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2607_24962.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Centrality for Metacyclic Central Digraphs

This module proves unconditionally under standard Lean axioms that every metacyclic digraph
$G(k, c, w)$ (`metacyclicCentralDigraph k w`, with $0 < k$ and $c = \mathrm{orderOf}(w) \mid k$)
is a central digraph.

## Main declarations

- `Papers.arxiv_2607_24962.smallestPrimePow_modEq`: if $p$ is the smallest prime divisor of $c$,
  then any integer representative $w_0$ of $w$ satisfies $w_0^{p^{i-1}} \equiv 1 \pmod{p^i}$ for
  all $i \ge 1$.
- `Papers.arxiv_2607_24962.smallestPrimePow_cast_eq_one`: residue-ring formulation of
  `smallestPrimePow_modEq` in `ZMod (p ^ i)` when $p^i \mid k$.
- `Papers.arxiv_2607_24962.divisibility_spf`: if $g(1 - w^d) \equiv d \pmod k$, then
  $p^a \mid d$ for the $p$-part $p^a \parallel c$ of the smallest prime divisor $p$ of $c$.
- `Papers.arxiv_2607_24962.divisibility_full` and
  `Papers.arxiv_2607_24962.divisibility_full_zmod`: if $g(1 - w^d) \equiv d \pmod k$, then
  $k \mid d$.
- `Papers.arxiv_2607_24962.divisibilityFull_reducedOrder_witness`: concrete witness on
  $\mathbb{Z}/42\mathbb{Z}$ illustrating that $w^{p^a}$ reduced modulo $m = c / p^a$ has
  multiplicative order strictly dividing $m$.
- `Papers.arxiv_2607_24962.mul_unitZModPow_add_bijective`: $x \mapsto g w^x + x$ is a bijection
  on $\mathbb{Z}/k\mathbb{Z}$.
- `Papers.arxiv_2607_24962.isCentral_metacyclicCentralDigraph`: $G(k, c, w)$ is a central
  digraph.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962v1`):
  - Lemma 8 (lines 160–181): `smallestPrimePow_modEq`,
    `smallestPrimePow_cast_eq_one`.
  - Lemma 9 (lines 184–201): `divisibility_spf`.
  - Lemma 10 (lines 206–220): `divisibility_full`,
    `divisibility_full_zmod`, `divisibilityFull_reducedOrder_witness`.
  - Lemma 11 (lines 223–233): `mul_unitZModPow_add_bijective`.
  - Theorem 2 (lines 108–111, proof lines 238–246):
    `isCentral_metacyclicCentralDigraph`.
-/

public section

namespace Papers.arxiv_2607_24962

section NumberTheoryLemmas

private lemma unitsMap_coe {a b : ℕ} (h : a ∣ b) (u : (ZMod b)ˣ) :
    ((ZMod.unitsMap h u : (ZMod a)ˣ) : ZMod a) = ZMod.castHom h (ZMod a) (u : ZMod b) :=
  rfl

private lemma unit_cast_eq_one_of_min_prime {k m p : ℕ} {v : (ZMod k)ˣ}
    (hvm : v ^ m = 1) (hmk : m ∣ k) (hp : p.Prime) (hpm : p ∣ m)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) :
    ((ZMod.unitsMap (dvd_trans hpm hmk) v : (ZMod p)ˣ) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := ZMod.unitsMap (dvd_trans hpm hmk) v
  have hum : u ^ m = 1 := by
    rw [← map_pow, hvm, map_one]
  have hup : u ^ (p - 1) = 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    simpa [hcard] using pow_card_eq_one (x := u)
  have hcop : Nat.Coprime m (p - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqm hqp1 ↦ ?_
    have hle1 : p ≤ q := hp_min q hq hqm
    have hp1pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle2 : q ≤ p - 1 := Nat.le_of_dvd hp1pos hqp1
    omega
  have hu1 : u = 1 := by
    have hd1 : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hum
    have hd2 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hup
    have hd : orderOf u ∣ Nat.gcd m (p - 1) := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
    exact orderOf_eq_one_iff.mp hd
  change ((u : (ZMod p)ˣ) : ZMod p) = 1
  rw [hu1, Units.val_one]

private lemma int_pow_prime_pow_modEq_one {p : ℕ} {v₀ : ℤ}
    (hv₀ : v₀ ≡ 1 [ZMOD p]) :
    ∀ {i : ℕ}, 1 ≤ i → v₀ ^ (p ^ (i - 1)) ≡ 1 [ZMOD (p ^ i : ℕ)] := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simpa using hv₀
  | succ i hi ih =>
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ih.symm
    rw [Nat.cast_pow] at hq
    have hu : v₀ ^ (p ^ (i - 1)) = (p : ℤ) ^ i * q + 1 := by linarith
    have hexp : p ^ (i + 1 - 1) = p ^ (i - 1) * p := by
      rw [Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel hi]
    rw [hexp, pow_mul, hu, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    refine Int.modEq_iff_dvd.mpr ?_
    rw [sub_add_cancel_right, dvd_neg]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      refine ⟨q, ?_⟩
      push_cast
      ring
    · rw [mul_pow, ← pow_mul]
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
      rw [Nat.cast_pow]
      refine pow_dvd_pow (p : ℤ) ?_
      have hk2 : 2 ≤ k + 1 := by omega
      calc
        i + 1 ≤ i + i := Nat.add_le_add_left hi i
        _ = i * 2 := (Nat.mul_two i).symm
        _ ≤ i * (k + 1) := Nat.mul_le_mul_left i hk2

private lemma smallestPrimePow_modEq_aux {k m p : ℕ} {v : (ZMod k)ˣ}
    (hvm : v ^ m = 1) (hmk : m ∣ k) (hp : p.Prime) (hpm : p ∣ m)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q)
    {v₀ : ℤ} (hv₀ : (v₀ : ZMod k) = (v : ZMod k)) {i : ℕ} (hi : 1 ≤ i) :
    v₀ ^ (p ^ (i - 1)) ≡ 1 [ZMOD (p ^ i : ℕ)] := by
  have hpk : p ∣ k := dvd_trans hpm hmk
  have hv1 : ((ZMod.unitsMap hpk v : (ZMod p)ˣ) : ZMod p) = 1 :=
    unit_cast_eq_one_of_min_prime hvm hmk hp hpm hp_min
  have hv₀_mod : v₀ ≡ 1 [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]
    calc
      (v₀ : ZMod p) = ZMod.castHom hpk (ZMod p) (v₀ : ZMod k) :=
        (map_intCast (ZMod.castHom hpk (ZMod p)) v₀).symm
      _ = ZMod.castHom hpk (ZMod p) (v : ZMod k) := by rw [hv₀]
      _ = 1 := hv1
  exact int_pow_prime_pow_modEq_one hv₀_mod hi

private lemma smallestPrimePow_cast_eq_one_aux {k m p i : ℕ} {v : (ZMod k)ˣ}
    (hvm : v ^ m = 1) (hmk : m ∣ k) (hp : p.Prime) (hpm : p ∣ m)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) (hi : 1 ≤ i) (hpk : p ^ i ∣ k) :
    ZMod.castHom hpk (ZMod (p ^ i)) (((v ^ (p ^ (i - 1)) : (ZMod k)ˣ) : ZMod k)) = 1 := by
  obtain ⟨v₀, hv₀⟩ := ZMod.intCast_surjective (v : ZMod k)
  have hmod : v₀ ^ (p ^ (i - 1)) ≡ 1 [ZMOD (p ^ i : ℕ)] :=
    smallestPrimePow_modEq_aux hvm hmk hp hpm hp_min hv₀ hi
  have hcast : ((v₀ ^ (p ^ (i - 1)) : ℤ) : ZMod (p ^ i)) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff (v₀ ^ (p ^ (i - 1))) 1 (p ^ i)).mpr hmod
  rw [Units.val_pow_eq_pow_val, ← hv₀, ← Int.cast_pow, map_intCast, hcast]

/-- If a unit `w` in `(ZMod k)ˣ` has multiplicative order `c` dividing `k` and `p` is the smallest
prime divisor of `c`, then any integer lift `w₀` of `w` satisfies
`w₀ ^ (p ^ (i - 1)) ≡ 1 [ZMOD p ^ i]` for every `i ≥ 1`. -/
theorem smallestPrimePow_modEq {k c p : ℕ} {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (hp : p.Prime) (hpc : p ∣ c)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ c → p ≤ q)
    {w₀ : ℤ} (hw₀ : (w₀ : ZMod k) = (w : ZMod k)) {i : ℕ} (hi : 1 ≤ i) :
    w₀ ^ (p ^ (i - 1)) ≡ 1 [ZMOD (p ^ i : ℕ)] :=
  smallestPrimePow_modEq_aux (hc ▸ pow_orderOf_eq_one w) hck hp hpc hp_min hw₀ hi

/-- Residue-ring form of `smallestPrimePow_modEq`: when `p ^ i ∣ k`, the power `w ^ (p ^ (i - 1))`
reduces to `1` in `ZMod (p ^ i)`. -/
theorem smallestPrimePow_cast_eq_one {k c p i : ℕ} {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (hp : p.Prime) (hpc : p ∣ c)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ c → p ≤ q) (hi : 1 ≤ i) (hpk : p ^ i ∣ k) :
    ZMod.castHom hpk (ZMod (p ^ i)) (((w ^ (p ^ (i - 1)) : (ZMod k)ˣ) : ZMod k)) = 1 :=
  smallestPrimePow_cast_eq_one_aux (hc ▸ pow_orderOf_eq_one w) hck hp hpc hp_min hi hpk

private lemma divisibility_spf_step {k p i : ℕ} {v : (ZMod k)ˣ}
    (hpik : p ^ (i + 1) ∣ k)
    (hv_pow : ZMod.castHom hpik (ZMod (p ^ (i + 1))) (((v ^ (p ^ i) : (ZMod k)ˣ) : ZMod k)) = 1)
    (g : ZMod k) {d : ℤ}
    (hd : g * (1 - ((v ^ d : (ZMod k)ˣ) : ZMod k)) = (d : ZMod k))
    (hd_prev : ((p ^ i : ℕ) : ℤ) ∣ d) :
    ((p ^ (i + 1) : ℕ) : ℤ) ∣ d := by
  obtain ⟨q, hq⟩ := hd_prev
  let φ : (ZMod k)ˣ →* (ZMod (p ^ (i + 1)))ˣ := ZMod.unitsMap hpik
  let ψ : ZMod k →+* ZMod (p ^ (i + 1)) := ZMod.castHom hpik (ZMod (p ^ (i + 1)))
  have hφ_pow : φ (v ^ (p ^ i)) = 1 := by
    rw [Units.ext_iff, Units.val_one]
    exact hv_pow
  have hvd : v ^ d = (v ^ (p ^ i)) ^ q := by
    rw [hq, zpow_mul, zpow_natCast]
  have hφ_vd : φ (v ^ d) = 1 := by
    rw [hvd, map_zpow, hφ_pow, one_zpow]
  have hψ_vd : ψ (((v ^ d : (ZMod k)ˣ) : ZMod k)) = 1 := by
    rw [← unitsMap_coe, hφ_vd, Units.val_one]
  have hψ_eq := congrArg ψ hd
  rw [map_mul, map_sub, map_one, hψ_vd, sub_self, mul_zero, map_intCast] at hψ_eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ (i + 1))).mp hψ_eq.symm

private lemma divisibility_spf_aux {k m₀ p a : ℕ} {v : (ZMod k)ˣ}
    (hvm : v ^ m₀ = 1) (hm₀k : m₀ ∣ k) (hp : p.Prime)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ m₀ → p ≤ q) (hpa : p ^ a ∣ m₀)
    (g : ZMod k) {d : ℤ}
    (hd : g * (1 - ((v ^ d : (ZMod k)ˣ) : ZMod k)) = (d : ZMod k)) :
    ((p ^ a : ℕ) : ℤ) ∣ d := by
  suffices ∀ i ≤ a, ((p ^ i : ℕ) : ℤ) ∣ d from this a le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hpm₀ : p ∣ m₀ := dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) hpa
    have hpik : p ^ (i + 1) ∣ k := dvd_trans (dvd_trans (pow_dvd_pow p hi) hpa) hm₀k
    have hv_pow :=
      smallestPrimePow_cast_eq_one_aux hvm hm₀k hp hpm₀ hp_min (Nat.succ_le_succ (Nat.zero_le i))
        hpik
    exact divisibility_spf_step hpik hv_pow g hd (ih (Nat.le_of_succ_le hi))

/-- If `w` has multiplicative order `c` dividing `k`, `p` is the smallest prime divisor of `c`
with `c = p ^ a * m` and `¬ p ∣ m`, and `g * (1 - w ^ d) = d` in `ZMod k`, then `p ^ a` divides
`d`. -/
theorem divisibility_spf {k c p a m : ℕ} {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (hp : p.Prime) (hpc : p ∣ c)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ c → p ≤ q) (hcam : c = p ^ a * m) (hpm : ¬ p ∣ m)
    (g : ZMod k) {d : ℤ}
    (hd : g * (1 - ((w ^ d : (ZMod k)ˣ) : ZMod k)) = (d : ZMod k)) :
    ((p ^ a : ℕ) : ℤ) ∣ d := by
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    rw [ha_eq, pow_zero, one_mul] at hcam
    exact hpm (hcam ▸ hpc)
  have hpac : p ^ a ∣ c := ⟨m, hcam⟩
  suffices ∀ i, 1 ≤ i → i ≤ a → ((p ^ i : ℕ) : ℤ) ∣ d from this a ha1 le_rfl
  intro i hi1
  induction i, hi1 using Nat.le_induction with
  | base =>
    intro _
    have hpk : p ^ 1 ∣ k := dvd_trans (dvd_trans (pow_dvd_pow p ha1) hpac) hck
    have hw1 := smallestPrimePow_cast_eq_one hc hck hp hpc hp_min le_rfl hpk
    exact divisibility_spf_step hpk hw1 g hd (one_dvd d)
  | succ i hi1 ih =>
    intro hia
    have hpik : p ^ (i + 1) ∣ k := dvd_trans (dvd_trans (pow_dvd_pow p hia) hpac) hck
    have hwi :=
      smallestPrimePow_cast_eq_one hc hck hp hpc hp_min (Nat.succ_le_succ (Nat.zero_le i)) hpik
    exact divisibility_spf_step hpik hwi g hd (ih (Nat.le_of_succ_le hia))

private lemma divisibility_exp_aux :
    ∀ m₀ : ℕ, ∀ {k : ℕ} {v : (ZMod k)ˣ},
      v ^ m₀ = 1 → 0 < m₀ → m₀ ∣ k →
      ∀ (g : ZMod k) {d : ℤ},
        g * (1 - ((v ^ d : (ZMod k)ˣ) : ZMod k)) = (d : ZMod k) →
        (m₀ : ℤ) ∣ d := by
  intro m₀
  induction m₀ using Nat.strong_induction_on with
  | ind m₀ ih =>
    intro k v hvm hm₀ hm₀k g d hd
    rcases eq_or_ne m₀ 1 with rfl | hm₀1
    · simp
    · let p : ℕ := m₀.minFac
      have hp : p.Prime := Nat.minFac_prime hm₀1
      have hpm₀ : p ∣ m₀ := Nat.minFac_dvd m₀
      have hp_min : ∀ q : ℕ, q.Prime → q ∣ m₀ → p ≤ q :=
        fun q hq hqm ↦ Nat.minFac_le_of_dvd hq.two_le hqm
      let a : ℕ := m₀.factorization p
      let m : ℕ := m₀ / p ^ a
      have hpa_dvd : p ^ a ∣ m₀ := Nat.ordProj_dvd m₀ p
      have hm₀_eq : p ^ a * m = m₀ := Nat.ordProj_mul_ordCompl_eq_self m₀ p
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hm₀.ne'
      have hd_pa : ((p ^ a : ℕ) : ℤ) ∣ d :=
        divisibility_spf_aux hvm hm₀k hp hp_min hpa_dvd g hd
      obtain ⟨e, he⟩ := hd_pa
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hm_eq : m = m₀ := by simp [m, ha0]
        exact hpm (hm_eq ▸ hpm₀)
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_ne
      have hm_pos : 0 < m := Nat.ordCompl_pos p hm₀.ne'
      have hm_lt : m < m₀ := by
        rw [← hm₀_eq]
        exact lt_mul_of_one_lt_left hm_pos hpa_gt1
      have hmk : m ∣ k := dvd_trans ⟨p ^ a, by rw [mul_comm, hm₀_eq]⟩ hm₀k
      let v' : (ZMod m)ˣ := ZMod.unitsMap hmk (v ^ (p ^ a))
      have hv'm : v' ^ m = 1 := by
        simp only [v', ← map_pow, ← pow_mul, hm₀_eq, hvm, map_one]
      have hcop : Nat.Coprime (p ^ a) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
      let u_pa : (ZMod m)ˣ := ZMod.unitOfCoprime (p ^ a) hcop
      let ψ : ZMod k →+* ZMod m := ZMod.castHom hmk (ZMod m)
      have hψ_vd : ψ (((v ^ d : (ZMod k)ˣ) : ZMod k)) = ((v' ^ e : (ZMod m)ˣ) : ZMod m) := by
        have hvd : v ^ d = (v ^ (p ^ a)) ^ e := by
          rw [he, zpow_mul, zpow_natCast]
        rw [hvd, ← unitsMap_coe, map_zpow]
      have hψ_eq := congrArg ψ hd
      rw [map_mul, map_sub, map_one, hψ_vd, map_intCast, he, Int.cast_mul, Int.cast_natCast]
        at hψ_eq
      have hu_coe : ((p ^ a : ℕ) : ZMod m) = (u_pa : ZMod m) :=
        (ZMod.coe_unitOfCoprime (p ^ a) hcop).symm
      rw [hu_coe] at hψ_eq
      have he_eq :
          (((u_pa⁻¹ : (ZMod m)ˣ) : ZMod m) * ψ g) * (1 - ((v' ^ e : (ZMod m)ˣ) : ZMod m)) =
            (e : ZMod m) := by
        calc
          (((u_pa⁻¹ : (ZMod m)ˣ) : ZMod m) * ψ g) * (1 - ((v' ^ e : (ZMod m)ˣ) : ZMod m)) =
              ((u_pa⁻¹ : (ZMod m)ˣ) : ZMod m) *
                (ψ g * (1 - ((v' ^ e : (ZMod m)ˣ) : ZMod m))) := by ring
          _ = ((u_pa⁻¹ : (ZMod m)ˣ) : ZMod m) * ((u_pa : ZMod m) * (e : ZMod m)) := by
            rw [hψ_eq]
          _ = (((u_pa⁻¹ * u_pa : (ZMod m)ˣ) : ZMod m)) * (e : ZMod m) := by
            rw [Units.val_mul, mul_assoc]
          _ = (e : ZMod m) := by simp
      have hm_dvd_e : (m : ℤ) ∣ e :=
        ih m hm_lt hv'm hm_pos (dvd_refl m) (((u_pa⁻¹ : (ZMod m)ˣ) : ZMod m) * ψ g) he_eq
      rw [← hm₀_eq, Nat.cast_mul, he]
      exact mul_dvd_mul_left ((p ^ a : ℕ) : ℤ) hm_dvd_e

/-- If `w` has multiplicative order `c` dividing `k` and `g * (1 - w ^ d) = d` in `ZMod k`, then
`k` divides `d`. -/
theorem divisibility_full {k c : ℕ} {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (g : ZMod k) {d : ℤ}
    (hd : g * (1 - ((w ^ d : (ZMod k)ˣ) : ZMod k)) = (d : ZMod k)) :
    (k : ℤ) ∣ d := by
  have hc_pos : 0 < c := hc ▸ orderOf_pos w
  have hwc : w ^ c = 1 := hc ▸ pow_orderOf_eq_one w
  have hcd : (c : ℤ) ∣ d := divisibility_exp_aux c hwc hc_pos hck g hd
  obtain ⟨q, hq⟩ := hcd
  have hwd : w ^ d = 1 := by
    rw [hq, zpow_mul, zpow_natCast, hwc, one_zpow]
  rw [hwd, Units.val_one, sub_self, mul_zero] at hd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd d k).mp hd.symm

/-- Residue-ring form of `divisibility_full`: if `orderOf w ∣ k` and
`g * (1 - unitZModPow w d) = d` in `ZMod k`, then `d = 0`. -/
theorem divisibility_full_zmod {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) (g d : ZMod k)
    (hd : g * (1 - unitZModPow w d) = d) :
    d = 0 := by
  let d₀ : ℤ := (d.val : ℤ)
  have hd₀ : g * (1 - ((w ^ d₀ : (ZMod k)ˣ) : ZMod k)) = (d₀ : ZMod k) := by
    rw [zpow_natCast, ← unitZModPow_def, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hd
  have hkd : (k : ℤ) ∣ d₀ := divisibility_full rfl hw g hd₀
  have hz : (d₀ : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d₀ k).mpr hkd
  simpa [d₀] using hz

/-- Concrete witness on `ZMod 42` showing that for the unit `w = 31` of order `6 = 2 * 3`
dividing `42`, the power `w ^ 2` has order `3` in `(ZMod 42)ˣ`, whereas its reduction modulo
`3` is `1` (of multiplicative order `1`, strictly dividing `3`). -/
theorem divisibilityFull_reducedOrder_witness :
    ∃ w : (ZMod 42)ˣ, (w : ZMod 42) = 31 ∧ orderOf w = 6 ∧ 6 ∣ 42 ∧
      orderOf (w ^ 2) = 3 ∧
      orderOf (ZMod.unitsMap (by decide : 3 ∣ 42) (w ^ 2)) = 1 := by
  let w : (ZMod 42)ˣ := Units.mkOfMulEqOne (31 : ZMod 42) 19 (by decide)
  refine ⟨w, rfl, ?_, by decide, ?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdiv ↦ ?_
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdiv
    have hge : 2 ≤ p := hp.two_le
    revert hdiv
    interval_cases p <;> decide
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdiv ↦ ?_
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdiv
    have hge : 2 ≤ p := hp.two_le
    revert hdiv
    interval_cases p <;> decide
  · have hmap : ZMod.unitsMap (by decide : 3 ∣ 42) (w ^ 2) = 1 := by decide
    rw [hmap, orderOf_one]

end NumberTheoryLemmas

section CentralityProof

/-- For any unit `w : (ZMod k)ˣ` whose multiplicative order divides `k` and any `g : ZMod k`,
the map `x ↦ g * unitZModPow w x + x` on `ZMod k` is bijective. -/
theorem mul_unitZModPow_add_bijective {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) (g : ZMod k) :
    Function.Bijective (fun x : ZMod k ↦ g * unitZModPow w x + x) := by
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  dsimp only at hxy
  have hwy : unitZModPow w y = unitZModPow w x * unitZModPow w (y - x) := by
    rw [← unitZModPow_add hw, add_sub_cancel]
  have heq : (g * unitZModPow w x) * (1 - unitZModPow w (y - x)) = y - x := by
    calc
      (g * unitZModPow w x) * (1 - unitZModPow w (y - x)) =
          g * unitZModPow w x - g * (unitZModPow w x * unitZModPow w (y - x)) := by ring
      _ = g * unitZModPow w x - g * unitZModPow w y := by rw [← hwy]
      _ = (g * unitZModPow w x + x) - (g * unitZModPow w y + y) + (y - x) := by ring
      _ = y - x := by rw [hxy, sub_self, zero_add]
  have hsub : y - x = 0 := divisibility_full_zmod hw (g * unitZModPow w x) (y - x) heq
  exact (sub_eq_zero.mp hsub).symm

/-- Every metacyclic digraph `metacyclicCentralDigraph k w` with `0 < k` and `orderOf w ∣ k` is a
central digraph. -/
theorem isCentral_metacyclicCentralDigraph {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) :
    IsCentral (metacyclicCentralDigraph k w) := by
  rw [isCentral_iff]
  rintro ⟨p, i⟩ ⟨q, j⟩
  let f : ZMod k → ZMod k := fun x ↦ (i * unitZModPow w (-j)) * unitZModPow w x + x
  have hf : Function.Bijective f := mul_unitZModPow_add_bijective hw (i * unitZModPow w (-j))
  obtain ⟨x₀, hx₀, hx₀_uniq⟩ := hf.existsUnique ((q - p) * unitZModPow w (-j))
  have hlink_iff : ∀ x : ZMod k,
      q = p + unitZModPow w x * i + unitZModPow w j * x ↔
        f x = (q - p) * unitZModPow w (-j) := by
    intro x
    constructor
    · intro hq
      have hsub : q - p = unitZModPow w x * i + unitZModPow w j * x := by
        linear_combination hq
      calc
        f x = (i * unitZModPow w (-j)) * unitZModPow w x +
            x * (unitZModPow w j * unitZModPow w (-j)) := by
          rw [unitZModPow_mul_neg hw j, mul_one]
        _ = (unitZModPow w x * i + unitZModPow w j * x) * unitZModPow w (-j) := by ring
        _ = (q - p) * unitZModPow w (-j) := by rw [hsub]
    · intro hfx
      have hmul := congrArg (· * unitZModPow w j) hfx
      have h1 : f x * unitZModPow w j = unitZModPow w x * i + unitZModPow w j * x := by
        calc
          f x * unitZModPow w j =
              i * (unitZModPow w (-j) * unitZModPow w j) * unitZModPow w x +
                unitZModPow w j * x := by
            dsimp [f]
            ring
          _ = unitZModPow w x * i + unitZModPow w j * x := by
            rw [unitZModPow_neg_mul hw j, mul_one, mul_comm i]
      have h2 : (q - p) * unitZModPow w (-j) * unitZModPow w j = q - p := by
        rw [mul_assoc, unitZModPow_neg_mul hw j, mul_one]
      rw [h1, h2] at hmul
      linear_combination -hmul
  refine ⟨(p + unitZModPow w x₀ * i, x₀), ?_, ?_⟩
  · simp only [metacyclicCentralDigraph_adj]
    exact ⟨trivial, (hlink_iff x₀).mpr hx₀⟩
  · rintro ⟨r, x⟩ ⟨hr, hq⟩
    simp only [metacyclicCentralDigraph_adj] at hr hq
    rw [hr] at hq
    have hx : x = x₀ := hx₀_uniq x ((hlink_iff x).mp hq)
    subst hx
    exact Prod.ext hr rfl

end CentralityProof

end Papers.arxiv_2607_24962
