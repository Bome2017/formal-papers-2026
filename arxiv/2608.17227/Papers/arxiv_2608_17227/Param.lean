module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterization of Boundary Triples for Complete Tripartite 5-Cycle Decompositions

This module develops the elementary arithmetic parameterization of boundary triples $(r, s, t)$
satisfying $r \le s \le t$ and $t (r + s) = 4 r s$ for $5$-cycle decompositions of $K_{r,s,t}$,
both in the all-odd case and in the all-even case.

## Main declarations

- `Papers.arxiv_2608_17227.oddBoundary_param`: factorization of an odd boundary triple
  $(r, s, t)$ into $(h g a, h g b, h a b)$ with $\gcd(a, b) = 1$, $a + b = 4 g$, and
  $g \le a \le b \le 3 a$.
- `Papers.arxiv_2608_17227.oddBoundary_uv_identities`: block-size identities and bounds for
  $u = (a - g) / 2$ and $v = (b - g) / 2$.
- `Papers.arxiv_2608_17227.oddBoundary_equal_right_endpoint`: uniqueness of the primitive
  triple $(1, 1, 3)$ at the equal-part right endpoint $b = 3 a$.
- `Papers.arxiv_2608_17227.evenBoundary_classification`: four-family structural
  classification of all-even boundary triples up to positive integer scaling.

## Source correspondence

- `tripartite_5_cycle.tex` (`arXiv:2608.17227v1`, lines 178–268,
  equations `(7)`–`(14)`):
  - Lemma `\label{lem:param}` and equations `(7)`–`(10)`: `oddBoundary_param`.
  - Equal-part right endpoint remark (lines 240–244): `oddBoundary_equal_right_endpoint`.
  - Equations `(11)`–`(14)`: `oddBoundary_uv_identities`.
- Supporting arithmetic classification for all-even boundary triples:
  `evenBoundary_classification`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

private lemma exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ k o : ℕ, n = 2 ^ k * o ∧ Odd o := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with hev | hod
    · obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hev
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      obtain ⟨k, o, hmo, ho⟩ := ih m hm_lt hm_pos
      refine ⟨k + 1, o, ?_, ho⟩
      rw [hm, hmo, pow_succ]
      ring
    · exact ⟨0, n, by simp, hod⟩

private lemma coprime_left_of_dvd_add {g a b : ℕ} (hcop : Nat.Coprime a b)
    (hdvd : g ∣ a + b) : Nat.Coprime g a := by
  rw [Nat.Coprime]
  have hga : Nat.gcd g a ∣ a := Nat.gcd_dvd_right g a
  have hgab : Nat.gcd g a ∣ a + b := (Nat.gcd_dvd_left g a).trans hdvd
  have hgb : Nat.gcd g a ∣ b := (Nat.dvd_add_right hga).mp hgab
  exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hga hgb)

private lemma coprime_of_dvd_add {g a b : ℕ} (hcop : Nat.Coprime a b)
    (hdvd : g ∣ a + b) : Nat.Coprime g (a * b) := by
  have hga : Nat.Coprime g a := coprime_left_of_dvd_add hcop hdvd
  have hgb : Nat.Coprime g b :=
    coprime_left_of_dvd_add hcop.symm (by rwa [add_comm])
  exact hga.mul_right hgb

private lemma coprime_two_of_odd {g : ℕ} (hg : Odd g) : Nat.Coprime g 2 := by
  rw [Nat.Coprime]
  have h2 : Nat.gcd g 2 ∣ 2 := Nat.gcd_dvd_right g 2
  have hle : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) h2
  have hpos : 0 < Nat.gcd g 2 := Nat.gcd_pos_of_pos_right g (by decide)
  have hne : Nat.gcd g 2 ≠ 2 := fun h ↦ hg.not_two_dvd_nat (h ▸ Nat.gcd_dvd_left g 2)
  omega

/-- Every triple of odd natural numbers $r \le s \le t$ on the boundary $t (r + s) = 4 r s$
factors as $(r, s, t) = (h g a, h g b, h a b)$ for positive odd integers $h, g, a, b$ with
$\gcd(a, b) = 1$, $a + b = 4 g$, and $g \le a \le b \le 3 a$. -/
theorem oddBoundary_param {r s t : ℕ} (hr : Odd r) (hs : Odd s) (ht : Odd t)
    (hrs : r ≤ s) (hst : s ≤ t) (hbd : t * (r + s) = 4 * r * s) :
    ∃ h g a b : ℕ,
      Odd h ∧ Odd g ∧ Odd a ∧ Odd b ∧
      0 < h ∧ 0 < g ∧ 0 < a ∧ 0 < b ∧
      r = h * g * a ∧ s = h * g * b ∧ t = h * a * b ∧
      Nat.Coprime a b ∧ a + b = 4 * g ∧ g ≤ a ∧ a ≤ b ∧ b ≤ 3 * a := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hr)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hs)
  let d := Nat.gcd r s
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left s hr0
  let a := r / d
  let b := s / d
  have hda : d * a = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hdb : d * b = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd0
  have hd_odd : Odd d := (Nat.odd_mul.mp (hda ▸ hr)).1
  have ha_odd : Odd a := (Nat.odd_mul.mp (hda ▸ hr)).2
  have hb_odd : Odd b := (Nat.odd_mul.mp (hdb ▸ hs)).2
  have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left r s)) hd0
  have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd hs0 (Nat.gcd_dvd_right r s)) hd0
  have hab_le : a ≤ b := by
    have : d * a ≤ d * b := by rw [hda, hdb]; exact hrs
    exact Nat.le_of_mul_le_mul_left this hd0
  have h_eq1 : t * (a + b) = 4 * d * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hd0
    calc d * (t * (a + b))
        = t * (d * a + d * b) := by ring
      _ = t * (r + s) := by rw [hda, hdb]
      _ = 4 * r * s := hbd
      _ = 4 * (d * a) * (d * b) := by rw [hda, hdb]
      _ = d * (4 * d * a * b) := by ring
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp (ha_odd.add_odd hb_odd)
  have htm : t * m = 2 * d * a * b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc 2 * (t * m) = t * (2 * m) := by ring
      _ = t * (a + b) := by rw [hm]
      _ = 4 * d * a * b := h_eq1
      _ = 2 * (2 * d * a * b) := by ring
  have hm_ev : Even m := by
    by_contra hm_not_ev
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_not_ev
    have htm_odd : Odd (t * m) := ht.mul hm_odd
    have htm_ev : Even (t * m) := ⟨d * a * b, by rw [htm]; ring⟩
    exact Nat.not_even_iff_odd.mpr htm_odd htm_ev
  obtain ⟨g, hg_eq⟩ := even_iff_exists_two_mul.mp hm_ev
  have hab_4g : a + b = 4 * g := by rw [hm, hg_eq]; ring
  have hg0 : 0 < g := by omega
  have htg : t * g = d * a * b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc 4 * (t * g) = t * (4 * g) := by ring
      _ = t * (a + b) := by rw [hab_4g]
      _ = 4 * d * a * b := h_eq1
      _ = 4 * (d * a * b) := by ring
  have hg_odd : Odd g := by
    have hdab_odd : Odd (d * a * b) := (hd_odd.mul ha_odd).mul hb_odd
    exact (Nat.odd_mul.mp (htg ▸ hdab_odd)).2
  have hcop_g_ab : Nat.Coprime g (a * b) :=
    coprime_of_dvd_add hcop ⟨4, by rw [hab_4g, mul_comm]⟩
  have hg_dvd_d : g ∣ d := by
    have hg_dvd_dab : g ∣ d * (a * b) := by
      refine ⟨t, ?_⟩
      calc d * (a * b) = d * a * b := by ring
        _ = t * g := htg.symm
        _ = g * t := mul_comm t g
    exact hcop_g_ab.dvd_of_dvd_mul_right hg_dvd_dab
  obtain ⟨h, hd_eq⟩ := hg_dvd_d
  have hh0 : 0 < h := by
    by_contra hh0'
    have hh_eq : h = 0 := by omega
    rw [hh_eq, mul_zero] at hd_eq
    omega
  have hh_odd : Odd h := (Nat.odd_mul.mp (hd_eq ▸ hd_odd)).2
  have ht_eq : t = h * a * b := by
    apply Nat.eq_of_mul_eq_mul_right hg0
    calc t * g = d * a * b := htg
      _ = (g * h) * a * b := by rw [hd_eq]
      _ = (h * a * b) * g := by ring
  have hr_eq : r = h * g * a := by rw [← hda, hd_eq]; ring
  have hs_eq : s = h * g * b := by rw [← hdb, hd_eq]; ring
  have hga : g ≤ a := by
    have hst' : h * g * b ≤ h * a * b := by rw [← hs_eq, ← ht_eq]; exact hst
    have hst'' : (h * g) * b ≤ (h * a) * b := by linarith
    have hle1 : h * g ≤ h * a := Nat.le_of_mul_le_mul_right hst'' hb0
    exact Nat.le_of_mul_le_mul_left hle1 hh0
  have hb3a : b ≤ 3 * a := by omega
  exact ⟨h, g, a, b, hh_odd, hg_odd, ha_odd, hb_odd, hh0, hg0, ha0, hb0,
    hr_eq, hs_eq, ht_eq, hcop, hab_4g, hga, hab_le, hb3a⟩

/-- For odd integers $g, a, b$ with $0 < g$, $a + b = 4 g$, and $g \le a \le b$, the half
differences $u = (a - g) / 2$ and $v = (b - g) / 2$ are exact and satisfy $u + v = g$,
$3 u + v = a$, $u + 3 v = b$, $0 < u \to 3 \le a$, $0 < v$, $3 \le b$, and $b \le 3 a$. -/
theorem oddBoundary_uv_identities {g a b : ℕ} (hg : Odd g) (ha : Odd a) (hb : Odd b)
    (hg0 : 0 < g) (hab : a + b = 4 * g) (hga : g ≤ a) (hle : a ≤ b) :
    let u := (a - g) / 2
    let v := (b - g) / 2
    2 * u = a - g ∧ 2 * v = b - g ∧ u + v = g ∧ 3 * u + v = a ∧ u + 3 * v = b ∧
      (0 < u → 3 ≤ a) ∧ 0 < v ∧ 3 ≤ b ∧ b ≤ 3 * a := by
  intro u v
  have ha_sub_ev : Even (a - g) := ha.tsub_odd hg
  have hb_sub_ev : Even (b - g) := hb.tsub_odd hg
  obtain ⟨u', hu'⟩ := even_iff_exists_two_mul.mp ha_sub_ev
  obtain ⟨v', hv'⟩ := even_iff_exists_two_mul.mp hb_sub_ev
  have h2u : 2 * u = a - g := by
    change 2 * ((a - g) / 2) = a - g
    rw [hu', Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2v : 2 * v = b - g := by
    change 2 * ((b - g) / 2) = b - g
    rw [hv', Nat.mul_div_right _ (by decide : 0 < 2)]
  have hgb : g ≤ b := hga.trans hle
  have huv : u + v = g := by omega
  have hau : 3 * u + v = a := by omega
  have hbv : u + 3 * v = b := by omega
  have ha3 : 0 < u → 3 ≤ a := by omega
  have hv0 : 0 < v := by omega
  have hb3 : 3 ≤ b := by omega
  have hb3a : b ≤ 3 * a := by omega
  exact ⟨h2u, h2v, huv, hau, hbv, ha3, hv0, hb3, hb3a⟩

/-- If odd integers $g, a, b$ satisfy $\gcd(a, b) = 1$, $a + b = 4 g$, and $b = 3 a$, then
$a = 1$, $g = 1$, and $b = 3$. -/
theorem oddBoundary_equal_right_endpoint {g a b : ℕ} (hg : Odd g) (ha : Odd a)
    (hb : Odd b) (hcop : Nat.Coprime a b) (hab : a + b = 4 * g) (hb3 : b = 3 * a) :
    a = 1 ∧ g = 1 ∧ b = 3 := by
  rcases hg with ⟨l, rfl⟩
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  rw [hb3] at hcop
  have hdvd : 2 * k + 1 ∣ (2 * k + 1).gcd (3 * (2 * k + 1)) :=
    Nat.dvd_gcd dvd_rfl ⟨3, by ring⟩
  rw [hcop.gcd_eq_one] at hdvd
  have hk0 : k = 0 := by
    have h1 := Nat.dvd_one.mp hdvd
    omega
  omega

private lemma evenBoundary_even_sum_ge3 {r s t k m g h a b : ℕ} (hst : s ≤ t)
    (hb0 : 0 < b) (hab_le : a ≤ b) (hm_le : m ≤ k + 1) (hm3 : 3 ≤ m)
    (hg0 : 0 < g) (hh0 : 0 < h) (ha_odd : Odd a) (hb_odd : Odd b)
    (hab_eq : a + b = 2 ^ m * g) (hr_gh : r = 2 ^ k * (g * h) * a)
    (hs_gh : s = 2 ^ k * (g * h) * b) (ht_pow : t * 2 ^ m = 2 ^ (k + 2) * h * a * b) :
    ∃ scale r₀ s₀ t₀ : ℕ, 0 < scale ∧
      r = scale * r₀ ∧ s = scale * s₀ ∧ t = scale * t₀ ∧
      (∃ G₀ a b : ℕ, Even G₀ ∧ 2 ≤ G₀ ∧ Odd a ∧ Odd b ∧ a + b = 4 * G₀ ∧
        G₀ ≤ a ∧ a ≤ b ∧ 3 ≤ a ∧ 3 ≤ b ∧
        r₀ = 2 * G₀ * a ∧ s₀ = 2 * G₀ * b ∧ t₀ = 2 * a * b) := by
  let j := m - 2
  let p := k + 1 - m
  have hj1 : 1 ≤ j := by omega
  have hm_j : m = j + 2 := by omega
  have hk_pj : k = p + j + 1 := by omega
  let G₀ := 2 ^ j * g
  have hG₀_ev : Even G₀ := by
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    refine ⟨2 ^ j' * g, ?_⟩
    change 2 ^ j * g = 2 ^ j' * g + 2 ^ j' * g
    rw [hj', pow_succ]; ring
  have hG₀_ge2 : 2 ≤ G₀ := by
    have hp2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    calc 2 = 2 ^ 1 * 1 := by simp
      _ ≤ 2 ^ j * g := Nat.mul_le_mul hp2 hg0
  have hab_4G₀ : a + b = 4 * G₀ := by
    calc a + b = 2 ^ m * g := hab_eq
      _ = 2 ^ (j + 2) * g := by rw [hm_j]
      _ = 4 * (2 ^ j * g) := by rw [pow_add]; ring
  have hscale0 : 0 < 2 ^ p * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh0
  have hr_eq : r = (2 ^ p * h) * (2 * G₀ * a) := by
    rw [hr_gh, hk_pj]
    change 2 ^ (p + j + 1) * (g * h) * a = (2 ^ p * h) * (2 * (2 ^ j * g) * a)
    rw [pow_add, pow_add, pow_one]; ring
  have hs_eq : s = (2 ^ p * h) * (2 * G₀ * b) := by
    rw [hs_gh, hk_pj]
    change 2 ^ (p + j + 1) * (g * h) * b = (2 ^ p * h) * (2 * (2 ^ j * g) * b)
    rw [pow_add, pow_add, pow_one]; ring
  have ht_eq : t = (2 ^ p * h) * (2 * a * b) := by
    have hm_pow : 0 < 2 ^ m := Nat.pow_pos (by decide)
    apply Nat.eq_of_mul_eq_mul_right hm_pow
    calc t * 2 ^ m = 2 ^ (k + 2) * h * a * b := ht_pow
      _ = 2 ^ (p + j + 1 + 2) * h * a * b := by rw [hk_pj]
      _ = (2 ^ p * h) * (2 * a * b) * 2 ^ (j + 2) := by
        rw [show p + j + 1 + 2 = p + (j + 2) + 1 by omega, pow_add, pow_add, pow_one]; ring
      _ = (2 ^ p * h) * (2 * a * b) * 2 ^ m := by rw [← hm_j]
  have hG₀_le_a : G₀ ≤ a := by
    have hle1 : (2 ^ p * h) * (2 * G₀ * b) ≤ (2 ^ p * h) * (2 * a * b) := by
      rw [← hs_eq, ← ht_eq]; exact hst
    have hle2 : 2 * G₀ * b ≤ 2 * a * b := Nat.le_of_mul_le_mul_left hle1 hscale0
    have hle3 : 2 * G₀ ≤ 2 * a := Nat.le_of_mul_le_mul_right hle2 hb0
    omega
  have ha3 : 3 ≤ a := by
    have h2a : 2 ≤ a := hG₀_ge2.trans hG₀_le_a
    have ha_ne2 : a ≠ 2 := fun h2 ↦
      Nat.not_even_iff_odd.mpr ha_odd (h2 ▸ even_two)
    omega
  have hb3 : 3 ≤ b := ha3.trans hab_le
  refine ⟨2 ^ p * h, 2 * G₀ * a, 2 * G₀ * b, 2 * a * b, hscale0, hr_eq, hs_eq, ht_eq, ?_⟩
  exact ⟨G₀, a, b, hG₀_ev, hG₀_ge2, ha_odd, hb_odd, hab_4G₀, hG₀_le_a, hab_le, ha3, hb3,
    rfl, rfl, rfl⟩

private lemma evenBoundary_even_sum {r s t k d' a b : ℕ} (ht : Even t) (hst : s ≤ t)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab_le : a ≤ b) (hk_pos : 1 ≤ k)
    (hcop : Nat.Coprime a b) (hd'_pos : 0 < d') (hd'_odd : Odd d')
    (hr_d : r = 2 ^ k * d' * a) (hs_d : s = 2 ^ k * d' * b)
    (h_eq : t * (a + b) = 2 ^ (k + 2) * d' * a * b) (hab_ev : Even (a + b)) :
    ∃ scale r₀ s₀ t₀ : ℕ, 0 < scale ∧
      r = scale * r₀ ∧ s = scale * s₀ ∧ t = scale * t₀ ∧
      ((∃ g a b : ℕ, Odd g ∧ Odd a ∧ Odd b ∧ 0 < g ∧ a + b = 4 * g ∧ g ≤ a ∧ a ≤ b ∧
          r₀ = g * a ∧ s₀ = g * b ∧ t₀ = a * b) ∨
       (∃ g a b : ℕ, Odd g ∧ Odd a ∧ Odd b ∧ 0 < g ∧ 0 < a ∧ a + b = 2 * g ∧ a ≤ b ∧
          g < 2 * a ∧ r₀ = 2 * g * a ∧ s₀ = 2 * g * b ∧ t₀ = 4 * a * b) ∨
       (∃ G₀ a b : ℕ, Even G₀ ∧ 2 ≤ G₀ ∧ Odd a ∧ Odd b ∧ a + b = 4 * G₀ ∧
          G₀ ≤ a ∧ a ≤ b ∧ 3 ≤ a ∧ 3 ≤ b ∧
          r₀ = 2 * G₀ * a ∧ s₀ = 2 * G₀ * b ∧ t₀ = 2 * a * b)) := by
  have ha_odd : Odd a := by
    by_contra ha_not
    have ha_ev : Even a := Nat.not_odd_iff_even.mp ha_not
    have hb_ev : Even b := (Nat.even_add.mp hab_ev).mp ha_ev
    have h2_dvd : 2 ∣ Nat.gcd a b :=
      Nat.dvd_gcd (even_iff_two_dvd.mp ha_ev) (even_iff_two_dvd.mp hb_ev)
    rw [hcop.gcd_eq_one] at h2_dvd
    omega
  have hb_odd : Odd b := by
    by_contra hb_not
    have hb_ev : Even b := Nat.not_odd_iff_even.mp hb_not
    have ha_ev : Even a := (Nat.even_add.mp hab_ev).mpr hb_ev
    have h2_dvd : 2 ∣ Nat.gcd a b :=
      Nat.dvd_gcd (even_iff_two_dvd.mp ha_ev) (even_iff_two_dvd.mp hb_ev)
    rw [hcop.gcd_eq_one] at h2_dvd
    omega
  have hab_pos : 0 < a + b := by omega
  obtain ⟨m, g, hab_eq, hg_odd⟩ := exists_two_pow_mul_odd hab_pos
  have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hg_odd)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero, one_mul] at hab_eq
    exact Nat.not_even_iff_odd.mpr (hab_eq ▸ hg_odd) hab_ev
  have hm_le : m ≤ k + 1 := by
    by_contra hm_gt
    have hk2_le : k + 2 ≤ m := by omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hk2_le
    obtain ⟨t', ht'⟩ := even_iff_exists_two_mul.mp ht
    have h2k2 : 0 < 2 ^ (k + 2) := Nat.pow_pos (by decide : 0 < 2)
    have h_cancel : 2 * (2 ^ q * t' * g) = d' * a * b := by
      apply Nat.eq_of_mul_eq_mul_left h2k2
      calc 2 ^ (k + 2) * (2 * (2 ^ q * t' * g))
          = (2 * t') * ((2 ^ (k + 2) * 2 ^ q) * g) := by ring
        _ = t * (2 ^ m * g) := by rw [← ht', ← pow_add, ← hq]
        _ = t * (a + b) := by rw [hab_eq]
        _ = 2 ^ (k + 2) * d' * a * b := h_eq
        _ = 2 ^ (k + 2) * (d' * a * b) := by ring
    have hlhs_ev : Even (2 * (2 ^ q * t' * g)) := even_two_mul _
    have hrhs_odd : Odd (d' * a * b) := (hd'_odd.mul ha_odd).mul hb_odd
    exact Nat.not_even_iff_odd.mpr hrhs_odd (h_cancel ▸ hlhs_ev)
  have hcop_g : Nat.Coprime g (2 ^ (k + 2) * (a * b)) :=
    (coprime_two_of_odd hg_odd).pow_right (k + 2) |>.mul_right
      (coprime_of_dvd_add hcop ⟨2 ^ m, by rw [hab_eq, mul_comm]⟩)
  have hg_dvd_d' : g ∣ d' := by
    have hg_dvd_rhs : g ∣ d' * (2 ^ (k + 2) * (a * b)) := by
      refine ⟨t * 2 ^ m, ?_⟩
      calc d' * (2 ^ (k + 2) * (a * b))
          = 2 ^ (k + 2) * d' * a * b := by ring
        _ = t * (a + b) := h_eq.symm
        _ = t * (2 ^ m * g) := by rw [hab_eq]
        _ = g * (t * 2 ^ m) := by ring
    exact hcop_g.dvd_of_dvd_mul_right hg_dvd_rhs
  obtain ⟨h, hd'_eq⟩ := hg_dvd_d'
  have hh0 : 0 < h := by
    by_contra hh0'
    have hh_eq : h = 0 := by omega
    rw [hh_eq, mul_zero] at hd'_eq
    omega
  have ht_pow : t * 2 ^ m = 2 ^ (k + 2) * h * a * b := by
    apply Nat.eq_of_mul_eq_mul_right hg0
    calc (t * 2 ^ m) * g = t * (2 ^ m * g) := by ring
      _ = t * (a + b) := by rw [hab_eq]
      _ = 2 ^ (k + 2) * d' * a * b := h_eq
      _ = (2 ^ (k + 2) * h * a * b) * g := by rw [hd'_eq]; ring
  have hm_cases : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  rcases hm_cases with rfl | rfl | hm3
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hscale0 : 0 < 2 ^ k' * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh0
    have hab_2g : a + b = 2 * g := by simpa using hab_eq
    have hr_eq : r = (2 ^ k' * h) * (2 * g * a) := by
      rw [hr_d, hd'_eq, pow_succ]; ring
    have hs_eq : s = (2 ^ k' * h) * (2 * g * b) := by
      rw [hs_d, hd'_eq, pow_succ]; ring
    have ht_eq : t = (2 ^ k' * h) * (4 * a * b) := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      calc t * 2 = t * 2 ^ 1 := by simp
        _ = 2 ^ (k' + 1 + 2) * h * a * b := ht_pow
        _ = (2 ^ k' * h) * (4 * a * b) * 2 := by
          rw [show k' + 1 + 2 = k' + 3 by omega, pow_add]; ring
    have hg_lt : g < 2 * a := by
      have hle1 : (2 ^ k' * h) * (2 * g * b) ≤ (2 ^ k' * h) * (4 * a * b) := by
        rw [← hs_eq, ← ht_eq]; exact hst
      have hle2 : 2 * g * b ≤ 4 * a * b := Nat.le_of_mul_le_mul_left hle1 hscale0
      have hle3 : 2 * g ≤ 4 * a := Nat.le_of_mul_le_mul_right hle2 hb0
      have hne : g ≠ 2 * a := fun h_eq' ↦
        Nat.not_even_iff_odd.mpr (h_eq' ▸ hg_odd) (even_two_mul a)
      omega
    refine ⟨2 ^ k' * h, 2 * g * a, 2 * g * b, 4 * a * b, hscale0, hr_eq, hs_eq, ht_eq, ?_⟩
    right; left
    exact ⟨g, a, b, hg_odd, ha_odd, hb_odd, hg0, ha0, hab_2g, hab_le, hg_lt, rfl, rfl, rfl⟩
  · have hscale0 : 0 < 2 ^ k * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh0
    have hab_4g : a + b = 4 * g := by simpa using hab_eq
    have hr_eq : r = (2 ^ k * h) * (g * a) := by rw [hr_d, hd'_eq]; ring
    have hs_eq : s = (2 ^ k * h) * (g * b) := by rw [hs_d, hd'_eq]; ring
    have ht_eq : t = (2 ^ k * h) * (a * b) := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4)
      calc t * 4 = t * 2 ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 by decide]
        _ = 2 ^ (k + 2) * h * a * b := ht_pow
        _ = (2 ^ k * h) * (a * b) * 4 := by rw [pow_add]; ring
    have hga : g ≤ a := by
      have hle1 : (2 ^ k * h) * (g * b) ≤ (2 ^ k * h) * (a * b) := by
        rw [← hs_eq, ← ht_eq]; exact hst
      have hle2 : g * b ≤ a * b := Nat.le_of_mul_le_mul_left hle1 hscale0
      exact Nat.le_of_mul_le_mul_right hle2 hb0
    refine ⟨2 ^ k * h, g * a, g * b, a * b, hscale0, hr_eq, hs_eq, ht_eq, ?_⟩
    left
    exact ⟨g, a, b, hg_odd, ha_odd, hb_odd, hg0, hab_4g, hga, hab_le, rfl, rfl, rfl⟩
  · obtain ⟨scale, r₀, s₀, t₀, hscale0, hr_eq, hs_eq, ht_eq, h3⟩ :=
      evenBoundary_even_sum_ge3 hst hb0 hab_le hm_le hm3 hg0 hh0 ha_odd hb_odd hab_eq
        (hd'_eq ▸ hr_d) (hd'_eq ▸ hs_d) ht_pow
    exact ⟨scale, r₀, s₀, t₀, hscale0, hr_eq, hs_eq, ht_eq, Or.inr (Or.inr h3)⟩

private lemma evenBoundary_odd_sum {r s t k d' a b : ℕ} (hst : s ≤ t)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab_le : a ≤ b) (hk_pos : 1 ≤ k)
    (hcop : Nat.Coprime a b) (hd'_pos : 0 < d') (hr_d : r = 2 ^ k * d' * a)
    (hs_d : s = 2 ^ k * d' * b) (h_eq : t * (a + b) = 2 ^ (k + 2) * d' * a * b)
    (hab_odd : Odd (a + b)) :
    ∃ scale r₀ s₀ t₀ : ℕ, 0 < scale ∧
      r = scale * r₀ ∧ s = scale * s₀ ∧ t = scale * t₀ ∧
      (∃ g a b : ℕ, Odd g ∧ 0 < a ∧ a < b ∧ b ≤ 3 * a ∧ a + b = g ∧
        (Even a ↔ Odd b) ∧ r₀ = 2 * g * a ∧ s₀ = 2 * g * b ∧ t₀ = 8 * a * b) := by
  let g := a + b
  have hg0 : 0 < g := by omega
  have hcop_g : Nat.Coprime g (2 ^ (k + 2) * (a * b)) :=
    (coprime_two_of_odd hab_odd).pow_right (k + 2) |>.mul_right
      (coprime_of_dvd_add hcop dvd_rfl)
  have hg_dvd_d' : g ∣ d' := by
    have hg_dvd_rhs : g ∣ d' * (2 ^ (k + 2) * (a * b)) := by
      refine ⟨t, ?_⟩
      calc d' * (2 ^ (k + 2) * (a * b))
          = 2 ^ (k + 2) * d' * a * b := by ring
        _ = t * (a + b) := h_eq.symm
        _ = g * t := by ring
    exact hcop_g.dvd_of_dvd_mul_right hg_dvd_rhs
  obtain ⟨h, hd'_eq⟩ := hg_dvd_d'
  have hh0 : 0 < h := by
    by_contra hh0'
    have hh_eq : h = 0 := by omega
    rw [hh_eq, mul_zero] at hd'_eq
    omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hscale0 : 0 < 2 ^ k' * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh0
  have hr_eq : r = (2 ^ k' * h) * (2 * g * a) := by
    rw [hr_d, hd'_eq, pow_succ]; ring
  have hs_eq : s = (2 ^ k' * h) * (2 * g * b) := by
    rw [hs_d, hd'_eq, pow_succ]; ring
  have ht_eq : t = (2 ^ k' * h) * (8 * a * b) := by
    apply Nat.eq_of_mul_eq_mul_right hg0
    calc t * g = t * (a + b) := rfl
      _ = 2 ^ (k' + 1 + 2) * d' * a * b := h_eq
      _ = (2 ^ k' * h) * (8 * a * b) * g := by
        rw [hd'_eq, show k' + 1 + 2 = k' + 3 by omega, pow_add]; ring
  have hab_lt : a < b := Nat.lt_of_le_of_ne hab_le (Nat.ne_of_odd_add hab_odd)
  have hb3a : b ≤ 3 * a := by
    have hle1 : (2 ^ k' * h) * (2 * g * b) ≤ (2 ^ k' * h) * (8 * a * b) := by
      rw [← hs_eq, ← ht_eq]; exact hst
    have hle2 : 2 * g * b ≤ 8 * a * b := Nat.le_of_mul_le_mul_left hle1 hscale0
    have hle3 : 2 * g ≤ 8 * a := Nat.le_of_mul_le_mul_right hle2 hb0
    change 2 * (a + b) ≤ 8 * a at hle3
    omega
  have hpar : Even a ↔ Odd b := by
    have h1 : Odd a ↔ Even b := Nat.odd_add.mp hab_odd
    rw [← Nat.not_odd_iff_even (n := a), ← Nat.not_even_iff_odd (n := b)]
    exact h1.not
  refine ⟨2 ^ k' * h, 2 * g * a, 2 * g * b, 8 * a * b, hscale0, hr_eq, hs_eq, ht_eq, ?_⟩
  exact ⟨g, a, b, hab_odd, ha0, hab_lt, hb3a, rfl, hpar, rfl, rfl, rfl⟩

/-- Every triple of positive even natural numbers $r \le s \le t$ satisfying
$t (r + s) = 4 r s$ is a positive integer multiple of a primitive triple $(r_0, s_0, t_0)$
falling into one of four parametric families: odd $(g a, g b, a b)$ with $a + b = 4 g$,
$(2 g a, 2 g b, 4 a b)$ with odd $g, a, b$ and $a + b = 2 g$, $(2 G_0 a, 2 G_0 b, 2 a b)$ with
even $G_0 \ge 2$ and $a + b = 4 G_0$, or $(2 g a, 2 g b, 8 a b)$ with odd $g = a + b$ and
opposite-parity $a < b \le 3 a$. -/
theorem evenBoundary_classification {r s t : ℕ} (hr0 : 0 < r) (hr : Even r) (hs : Even s)
    (ht : Even t) (hrs : r ≤ s) (hst : s ≤ t) (hbd : t * (r + s) = 4 * r * s) :
    ∃ scale r₀ s₀ t₀ : ℕ, 0 < scale ∧
      r = scale * r₀ ∧ s = scale * s₀ ∧ t = scale * t₀ ∧
      ((∃ g a b : ℕ, Odd g ∧ Odd a ∧ Odd b ∧ 0 < g ∧ a + b = 4 * g ∧ g ≤ a ∧ a ≤ b ∧
          r₀ = g * a ∧ s₀ = g * b ∧ t₀ = a * b) ∨
       (∃ g a b : ℕ, Odd g ∧ Odd a ∧ Odd b ∧ 0 < g ∧ 0 < a ∧ a + b = 2 * g ∧ a ≤ b ∧
          g < 2 * a ∧ r₀ = 2 * g * a ∧ s₀ = 2 * g * b ∧ t₀ = 4 * a * b) ∨
       (∃ G₀ a b : ℕ, Even G₀ ∧ 2 ≤ G₀ ∧ Odd a ∧ Odd b ∧ a + b = 4 * G₀ ∧
          G₀ ≤ a ∧ a ≤ b ∧ 3 ≤ a ∧ 3 ≤ b ∧
          r₀ = 2 * G₀ * a ∧ s₀ = 2 * G₀ * b ∧ t₀ = 2 * a * b) ∨
       (∃ g a b : ℕ, Odd g ∧ 0 < a ∧ a < b ∧ b ≤ 3 * a ∧ a + b = g ∧
          (Even a ↔ Odd b) ∧ r₀ = 2 * g * a ∧ s₀ = 2 * g * b ∧ t₀ = 8 * a * b)) := by
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  let d := Nat.gcd r s
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left s hr0
  have hd_ev : Even d :=
    even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp hr) (even_iff_two_dvd.mp hs))
  let a := r / d
  let b := s / d
  have hda : d * a = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hdb : d * b = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd0
  have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left r s)) hd0
  have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd hs0 (Nat.gcd_dvd_right r s)) hd0
  have hab_le : a ≤ b := by
    have : d * a ≤ d * b := by rw [hda, hdb]; exact hrs
    exact Nat.le_of_mul_le_mul_left this hd0
  obtain ⟨k, d', hd_eq, hd'_odd⟩ := exists_two_pow_mul_odd hd0
  have hd'_pos : 0 < d' := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hd'_odd)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero, one_mul] at hd_eq
    exact Nat.not_even_iff_odd.mpr (hd_eq ▸ hd'_odd) hd_ev
  have hr_d : r = 2 ^ k * d' * a := by rw [← hda, hd_eq]
  have hs_d : s = 2 ^ k * d' * b := by rw [← hdb, hd_eq]
  have h_eq : t * (a + b) = 2 ^ (k + 2) * d' * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hd0
    calc d * (t * (a + b))
        = t * (d * a + d * b) := by ring
      _ = t * (r + s) := by rw [hda, hdb]
      _ = 4 * r * s := hbd
      _ = 4 * (d * a) * (d * b) := by rw [hda, hdb]
      _ = d * (4 * (2 ^ k * d') * a * b) := by rw [← hd_eq]; ring
      _ = d * (2 ^ (k + 2) * d' * a * b) := by rw [pow_add]; ring
  rcases Nat.even_or_odd (a + b) with hab_ev | hab_odd
  · obtain ⟨scale, r₀, s₀, t₀, hscale0, hr_eq, hs_eq, ht_eq, hcases⟩ :=
      evenBoundary_even_sum ht hst ha0 hb0 hab_le hk_pos hcop hd'_pos hd'_odd
        hr_d hs_d h_eq hab_ev
    refine ⟨scale, r₀, s₀, t₀, hscale0, hr_eq, hs_eq, ht_eq, ?_⟩
    rcases hcases with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  · obtain ⟨scale, r₀, s₀, t₀, hscale0, hr_eq, hs_eq, ht_eq, h4⟩ :=
      evenBoundary_odd_sum hst ha0 hb0 hab_le hk_pos hcop hd'_pos hr_d hs_d h_eq hab_odd
    exact ⟨scale, r₀, s₀, t₀, hscale0, hr_eq, hs_eq, ht_eq, Or.inr (Or.inr (Or.inr h4))⟩

end Papers.arxiv_2608_17227
