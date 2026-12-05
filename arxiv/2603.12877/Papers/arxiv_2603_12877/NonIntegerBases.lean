module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Niels Langeveld, "Coincidence
   of invariant measure for the alternate base transformations", arXiv:2603.12877,
   https://arxiv.org/abs/2603.12877v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12877.PushforwardDensity

/-!
# Preliminary Investigations When Both Bases Are Non-Integer Rationals

Section 4 of `arXiv:2603.12877` investigates pairs $(\beta_1, \beta_2)$ where both bases are
non-integer rationals $\beta_i = p_i / q_i > 1$:
- **Lemma 4.1**: denominator blow-up $s_n = m_n z^n$ with
  $\gcd(t_n, z) = 1$ and infinite forward orbits under $T_{\beta_1 \circ \beta_2}$ whenever
  $q_2 \nmid p_1$.
- **Remark following Lemma 4.1**: infinite forward orbit of the discontinuity $j / q_1$ when
  $q_2 \nmid p_1$ and $\gcd(j, z) = 1$, together with counterexamples refuting the prose claims
  that $q_2 \nmid j$ suffices ($\beta_1 = 3/2, \beta_2 = 4/3$, where $j = 1$ is not a multiple of
  $q_2 = 3$ yet $T_{\frac{3}{2}\circ\frac{4}{3}}(1/2) = 0$) and that
  $T_{\frac{7}{4}\circ\frac{5}{3}}(3/4) = 0$ (in fact $T_{\frac{7}{4}\circ\frac{5}{3}}(3/4) = 7/16$
  and its forward orbit is infinite).
- **Lemma 4.2**: finiteness of all four discontinuity orbits $O_{T_{\beta_1\circ\beta_2}}(1)$,
  $O_{T_{\beta_2\circ\beta_1}}(1)$, $O_{T_{\beta_1\circ\beta_2}}(j_1/q_1)$, and
  $O_{T_{\beta_2\circ\beta_1}}(j_2/q_2)$ when $p_1 = k_1 q_2$ and $p_2 = k_2 q_1$.

(Example 1 and Conjecture 1 are formalized in `Papers/arxiv_2603_12877/NonIntegerExample.lean`.)

## Main declarations

- `Papers.arxiv_2603_12877.betaComp_rat_orbit_denom_blowup`,
  `Papers.arxiv_2603_12877.betaComp_rat_orbit_one_infinite`,
  `Papers.arxiv_2603_12877.betaComp_rat_orbit_discontinuity_infinite` (Lemma 4.1 & remark).
- `Papers.arxiv_2603_12877.counterexample_remark_after_lemma41_finite_orbit`,
  `Papers.arxiv_2603_12877.counterexample_remark_after_lemma41_seven_fourths`
  (counterexamples to the prose remark following Lemma 4.1).
- `Papers.arxiv_2603_12877.betaComp_rat_orbit_finite_of_cross_dvd_of_nat`,
  `Papers.arxiv_2603_12877.betaComp_rat_orbit_finite_of_cross_dvd` (Lemma 4.2).

## Source correspondence

- `coincidence_of_invariant_measures.tex` (`arXiv:2603.12877v1`):
  - Section 4, Lemma 4.1: `betaComp_rat_orbit_denom_blowup`,
    `betaComp_rat_orbit_one_infinite`, `betaComp_rat_orbit_discontinuity_infinite`.
  - Section 4, prose remark following Lemma 4.1 (L577):
    `counterexample_remark_after_lemma41_finite_orbit`,
    `counterexample_remark_after_lemma41_seven_fourths`.
  - Section 4, Lemma 4.2: `betaComp_rat_orbit_finite_of_cross_dvd_of_nat`,
    `betaComp_rat_orbit_finite_of_cross_dvd`.
-/

@[expose] public section

namespace Papers.arxiv_2603_12877

open Dynamics Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Affine Branch Representation of `betaComp` -/

private lemma betaComp_eq_linear_sub {β₁ β₂ x : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hx : 0 ≤ x) :
    ∃ k l : ℕ, betaComp β₁ β₂ x = β₁ * β₂ * x - ((k : ℝ) * β₁ + (l : ℝ)) := by
  rw [betaComp_apply, betaMap_apply, betaMap_apply, Int.fract, Int.fract]
  have hk_nn : 0 ≤ ⌊β₂ * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hβ₂ hx)
  have hy_nn : 0 ≤ β₂ * x - (⌊β₂ * x⌋ : ℝ) := Int.fract_nonneg (β₂ * x)
  have hl_nn : 0 ≤ ⌊β₁ * (β₂ * x - (⌊β₂ * x⌋ : ℝ))⌋ := Int.floor_nonneg.mpr (mul_nonneg hβ₁ hy_nn)
  refine ⟨⌊β₂ * x⌋.toNat, ⌊β₁ * (β₂ * x - (⌊β₂ * x⌋ : ℝ))⌋.toNat, ?_⟩
  have hk_cast : ((⌊β₂ * x⌋.toNat : ℕ) : ℝ) = (⌊β₂ * x⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk_nn
  have hl_cast : ((⌊β₁ * (β₂ * x - (⌊β₂ * x⌋ : ℝ))⌋.toNat : ℕ) : ℝ) =
      (⌊β₁ * (β₂ * x - (⌊β₂ * x⌋ : ℝ))⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hl_nn
  rw [hk_cast, hl_cast]; ring

/-! ### Denominator Blow-Up and Infinite Orbits (Lemma 4.1) -/

private lemma betaComp_rat_step_denom_blowup {p₁ q₁ p₂ q₂ r p z s₀ n : ℕ} {t : ℤ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop₂ : Nat.Coprime p₂ q₂)
    (hp₁_eq : p₁ = r * p) (hq₂_eq : q₂ = r * z) (hcop_pz : Nat.Coprime p z)
    (hs₀ : 1 ≤ s₀) (ht_z : Nat.Coprime t.natAbs z) (ht_nn : 0 ≤ t) :
    ∃ t' : ℤ, 0 ≤ t' ∧ Nat.Coprime t'.natAbs z ∧
      betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ))
        ((t : ℝ) / ((s₀ * (q₁ * z) ^ n : ℕ) : ℝ)) =
          (t' : ℝ) / ((s₀ * (q₁ * z) ^ (n + 1) : ℕ) : ℝ) := by
  have hr_pos : 1 ≤ r := by
    by_contra hr0; rw [show r = 0 by omega, zero_mul] at hq₂_eq; omega
  have hz_pos : 1 ≤ z := by
    by_contra hz0; rw [show z = 0 by omega, mul_zero] at hq₂_eq; omega
  have hq₁_real : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_real : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hr_real : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hz_real : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hs₀_real : (0 : ℝ) < s₀ := by exact_mod_cast (by omega : 0 < s₀)
  let denom : ℕ := s₀ * (q₁ * z) ^ n
  have hdenom_pos : 1 ≤ denom := Nat.mul_pos hs₀ (Nat.pow_pos (Nat.mul_pos hq₁ hz_pos))
  have hdenom_real : (0 : ℝ) < denom := by exact_mod_cast (by omega : 0 < denom)
  have hx_nn : 0 ≤ (t : ℝ) / (denom : ℝ) :=
    div_nonneg (by exact_mod_cast ht_nn) hdenom_real.le
  obtain ⟨k, l, hstep⟩ := betaComp_eq_linear_sub
    (β₁ := (p₁ : ℝ) / (q₁ : ℝ)) (β₂ := (p₂ : ℝ) / (q₂ : ℝ)) (by positivity) (by positivity) hx_nn
  let t' : ℤ := (p : ℤ) * (p₂ : ℤ) * t -
    (z : ℤ) * (denom : ℤ) * ((k : ℤ) * (p₁ : ℤ) + (l : ℤ) * (q₁ : ℤ))
  have hval : betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ))
      ((t : ℝ) / ((s₀ * (q₁ * z) ^ n : ℕ) : ℝ)) =
        (t' : ℝ) / ((s₀ * (q₁ * z) ^ (n + 1) : ℕ) : ℝ) := by
    dsimp only [denom] at hstep
    rw [hstep]
    have hdenom1 : ((s₀ * (q₁ * z) ^ (n + 1) : ℕ) : ℝ) =
        (denom : ℝ) * (q₁ : ℝ) * (z : ℝ) := by
      dsimp only [denom]; rw [pow_succ]; push_cast; ring
    rw [hdenom1]
    have hp₁_real : (p₁ : ℝ) = (r : ℝ) * (p : ℝ) := by exact_mod_cast hp₁_eq
    have hq₂_real' : (q₂ : ℝ) = (r : ℝ) * (z : ℝ) := by exact_mod_cast hq₂_eq
    dsimp only [t', denom]
    rw [hp₁_real, hq₂_real']
    push_cast
    field_simp [hq₁_real.ne', hr_real.ne', hz_real.ne', hdenom_real.ne']
    rw [hp₁_real]
    ring
  have ht'_nn : 0 ≤ t' := by
    have hmem := (betaComp_mem_Ico ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ))
      ((t : ℝ) / ((s₀ * (q₁ * z) ^ n : ℕ) : ℝ))).1
    rw [hval] at hmem
    have hden1_pos : (0 : ℝ) < ((s₀ * (q₁ * z) ^ (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos hs₀ (Nat.pow_pos (Nat.mul_pos hq₁ hz_pos)))
    have hnum_nn : 0 ≤ (t' : ℝ) := by
      by_contra hlt; push Not at hlt
      have : (t' : ℝ) / ((s₀ * (q₁ * z) ^ (n + 1) : ℕ) : ℝ) < 0 :=
        div_neg_of_neg_of_pos hlt hden1_pos
      linarith
    exact_mod_cast hnum_nn
  have hp₂_z : Nat.Coprime p₂ z := hcop₂.coprime_dvd_right ⟨r, mul_comm z r ▸ hq₂_eq⟩
  have hprod_z : Nat.Coprime (p * p₂ * t.natAbs) z :=
    (hcop_pz.mul_left hp₂_z).mul_left ht_z
  have ht'_z : Nat.Coprime t'.natAbs z := by
    refine Nat.coprime_of_dvd fun d hd_prime hd_t' hd_z ↦ ?_
    have hd_z_int : (d : ℤ) ∣ (z : ℤ) := Int.ofNat_dvd.mpr hd_z
    have hd_t'_int : (d : ℤ) ∣ t' := Int.natCast_dvd.mpr hd_t'
    have hd_sum : (d : ℤ) ∣ (p : ℤ) * (p₂ : ℤ) * t := by
      have hrew : (p : ℤ) * (p₂ : ℤ) * t =
          t' + (z : ℤ) * (denom : ℤ) * ((k : ℤ) * (p₁ : ℤ) + (l : ℤ) * (q₁ : ℤ)) := by
        dsimp only [t']; ring
      rw [hrew]
      exact dvd_add hd_t'_int (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_z_int _) _)
    have hd_nat : d ∣ p * p₂ * t.natAbs := by
      have h1 := Int.ofNat_dvd_left.mp hd_sum
      have habs : ((p : ℤ) * (p₂ : ℤ) * t).natAbs = p * p₂ * t.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      rwa [habs] at h1
    exact hd_prime.not_dvd_one ((Nat.dvd_gcd hd_nat hd_z).trans (by rw [hprod_z]))
  exact ⟨t', ht'_nn, ht'_z, hval⟩

/-- **Lemma 4.1 (`\label{lem:denomblowup}`, general denominator blow-up)**:
for reduced rationals $\beta_1 = p_1 / q_1$ and $\beta_2 = p_2 / q_2$ with $q_2 \nmid p_1$, write
$p_1 / q_2 = p / z$ in lowest terms ($z \ge 2$). Starting from any rational $t_0 / s_0 \ge 0$ with
$\gcd(t_0, z) = 1$, the $n$-th iterate of $T_{\beta_1 \circ \beta_2}$ has the form
$t_n / (m_n z^n)$ with $m_n = s_0 q_1^n \ge 1$ and $\gcd(t_n, z) = 1$, so the forward orbit
$O_{T_{\beta_1 \circ \beta_2}}(t_0 / s_0)$ is infinite. -/
theorem betaComp_rat_orbit_denom_blowup {p₁ q₁ p₂ q₂ s₀ : ℕ} {t₀ : ℤ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop₂ : Nat.Coprime p₂ q₂)
    (hndvd : ¬ q₂ ∣ p₁) (ht₀_nn : 0 ≤ t₀) (hs₀ : 1 ≤ s₀)
    (ht₀_z : Nat.Coprime t₀.natAbs (q₂ / Nat.gcd p₁ q₂)) :
    let r := Nat.gcd p₁ q₂
    let p := p₁ / r
    let z := q₂ / r
    2 ≤ z ∧ Nat.Coprime p z ∧
      (∃ (t : ℕ → ℤ) (m : ℕ → ℕ), ∀ n : ℕ,
        1 ≤ m n ∧ Nat.Coprime (t n).natAbs z ∧
          (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((t₀ : ℝ) / (s₀ : ℝ)) =
            (t n : ℝ) / ((m n * z ^ n : ℕ) : ℝ)) ∧
      Function.Injective (fun n : ℕ ↦
        (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((t₀ : ℝ) / (s₀ : ℝ))) ∧
      Set.Infinite (Set.range (fun n : ℕ ↦
        (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((t₀ : ℝ) / (s₀ : ℝ)))) := by
  dsimp only
  set r : ℕ := Nat.gcd p₁ q₂
  set p : ℕ := p₁ / r
  set z : ℕ := q₂ / r
  have hr_pos : 1 ≤ r := Nat.gcd_pos_of_pos_right p₁ (by omega)
  have hp₁_eq : p₁ = r * p := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁ q₂)).symm
  have hq₂_eq : q₂ = r * z := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁ q₂)).symm
  have hcop_pz : Nat.Coprime p z := Nat.coprime_div_gcd_div_gcd hr_pos
  have hz_ge2 : 2 ≤ z := by
    by_contra hz1
    have hz_le1 : z ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz_le1 with hz0 | hz1'
    · rw [hz0, mul_zero] at hq₂_eq; omega
    · rw [hz1', mul_one] at hq₂_eq
      exact hndvd (hq₂_eq ▸ Nat.gcd_dvd_left p₁ q₂)
  have hex : ∀ n : ℕ, ∃ t : ℤ, 0 ≤ t ∧ Nat.Coprime t.natAbs z ∧
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((t₀ : ℝ) / (s₀ : ℝ)) =
        (t : ℝ) / ((s₀ * (q₁ * z) ^ n : ℕ) : ℝ) := by
    intro n; induction n with
    | zero =>
      refine ⟨t₀, ht₀_nn, ht₀_z, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨t_n, ht_nn, ht_z, hval_n⟩ := ih
      rw [Function.iterate_succ_apply', hval_n]
      exact betaComp_rat_step_denom_blowup hq₁ hq₂ hcop₂ hp₁_eq hq₂_eq hcop_pz hs₀ ht_z ht_nn
  choose t ht_nn ht_z hval using hex
  let m : ℕ → ℕ := fun n ↦ s₀ * q₁ ^ n
  have hrepr : ∀ n : ℕ, 1 ≤ m n ∧ Nat.Coprime (t n).natAbs z ∧
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((t₀ : ℝ) / (s₀ : ℝ)) =
        (t n : ℝ) / ((m n * z ^ n : ℕ) : ℝ) := by
    intro n
    refine ⟨Nat.mul_pos hs₀ (Nat.pow_pos hq₁), ht_z n, ?_⟩
    rw [hval n]
    congr 2
    dsimp only [m]
    rw [mul_pow, ← mul_assoc]
  have hinj : Function.Injective (fun n : ℕ ↦
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((t₀ : ℝ) / (s₀ : ℝ))) := by
    suffices hlt_ne : ∀ {i j : ℕ}, i < j →
        (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[i] ((t₀ : ℝ) / (s₀ : ℝ)) ≠
          (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[j] ((t₀ : ℝ) / (s₀ : ℝ)) by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hlt_ne hlt hij).elim
      · rfl
      · exact (hlt_ne hgt hij.symm).elim
    intro i j hij heq
    rw [hval i, hval j] at heq
    have hden_i : (0 : ℝ) < ((s₀ * (q₁ * z) ^ i : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos hs₀ (Nat.pow_pos (Nat.mul_pos hq₁ (by omega))))
    have hden_j : (0 : ℝ) < ((s₀ * (q₁ * z) ^ j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos hs₀ (Nat.pow_pos (Nat.mul_pos hq₁ (by omega))))
    have hcross_real : (t i : ℝ) * ((s₀ * (q₁ * z) ^ j : ℕ) : ℝ) =
        (t j : ℝ) * ((s₀ * (q₁ * z) ^ i : ℕ) : ℝ) :=
      (div_eq_div_iff hden_i.ne' hden_j.ne').mp heq
    have hcross_int : t i * ((s₀ * (q₁ * z) ^ j : ℕ) : ℤ) =
        t j * ((s₀ * (q₁ * z) ^ i : ℕ) : ℤ) := by
      exact_mod_cast hcross_real
    have hpow_split : ((s₀ * (q₁ * z) ^ j : ℕ) : ℤ) =
        ((s₀ * (q₁ * z) ^ i : ℕ) : ℤ) * (((q₁ * z) ^ (j - i) : ℕ) : ℤ) := by
      have hj_eq : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
      have hnat : s₀ * (q₁ * z) ^ j = (s₀ * (q₁ * z) ^ i) * (q₁ * z) ^ (j - i) := by
        nth_rw 1 [hj_eq]; rw [pow_add, mul_assoc]
      exact_mod_cast hnat
    rw [hpow_split, ← mul_assoc, mul_right_comm] at hcross_int
    have hden_i_ne : ((s₀ * (q₁ * z) ^ i : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hs₀ (Nat.pow_pos (Nat.mul_pos hq₁ (by omega)))).ne'
    have hmul_eq : t i * (((q₁ * z) ^ (j - i) : ℕ) : ℤ) = t j :=
      mul_right_cancel₀ hden_i_ne hcross_int
    have hz_dvd_pow : z ∣ (q₁ * z) ^ (j - i) :=
      dvd_pow (dvd_mul_left z q₁) (by omega : j - i ≠ 0)
    have hz_dvd_tj : z ∣ (t j).natAbs := by
      have h1 : (t j).natAbs = (t i).natAbs * (q₁ * z) ^ (j - i) := by
        rw [← hmul_eq, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1]
      exact dvd_mul_of_dvd_right hz_dvd_pow _
    have hz_dvd_one : z ∣ 1 := (Nat.dvd_gcd hz_dvd_tj (dvd_refl z)).trans (by rw [ht_z j])
    have hz_le1 : z ≤ 1 := Nat.le_of_dvd zero_lt_one hz_dvd_one
    omega
  exact ⟨hz_ge2, hcop_pz, ⟨t, m, hrepr⟩, hinj, Set.infinite_range_of_injective hinj⟩

/-- **Lemma 4.1 (`\label{lem:denomblowup}`, orbit of $1$)**:
for $\beta_1 = p_1 / q_1$ and $\beta_2 = p_2 / q_2$ with $\gcd(p_2, q_2) = 1$ and $q_2 \nmid p_1$,
the forward orbit $O_{T_{\beta_1 \circ \beta_2}}(1)$ is infinite, with $n$-th iterate
$t_n / (m_n z^n)$ where $p_1 / q_2 = p / z$ in lowest terms, $m_n \ge 1$, and $\gcd(t_n, z) = 1$.
-/
theorem betaComp_rat_orbit_one_infinite {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop₂ : Nat.Coprime p₂ q₂) (hndvd : ¬ q₂ ∣ p₁) :
    let r := Nat.gcd p₁ q₂
    let p := p₁ / r
    let z := q₂ / r
    2 ≤ z ∧ Nat.Coprime p z ∧
      (∃ (t : ℕ → ℤ) (m : ℕ → ℕ), ∀ n : ℕ,
        1 ≤ m n ∧ Nat.Coprime (t n).natAbs z ∧
          (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] 1 =
            (t n : ℝ) / ((m n * z ^ n : ℕ) : ℝ)) ∧
      Set.Infinite (Set.range (fun n : ℕ ↦
        (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] 1)) := by
  dsimp only
  have h := betaComp_rat_orbit_denom_blowup (t₀ := 1) (s₀ := 1)
    hq₁ hq₂ hcop₂ hndvd zero_le_one le_rfl (Nat.coprime_one_left _)
  dsimp only at h
  simp only [Int.cast_one, Nat.cast_one, div_one] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **Remark following Lemma 4.1 (orbit of the discontinuity $j / q_1$)**:
for $\beta_1 = p_1 / q_1$ with $p_1 = d q_1 + j$ and $\beta_2 = p_2 / q_2$, if $q_2 \nmid p_1$ and
$\gcd(j, z) = 1$ where $z = q_2 / \gcd(p_1, q_2)$, then the forward orbit
$O_{T_{\beta_1 \circ \beta_2}}(j / q_1)$ is infinite. -/
theorem betaComp_rat_orbit_discontinuity_infinite {p₁ q₁ p₂ q₂ j : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop₂ : Nat.Coprime p₂ q₂)
    (hndvd : ¬ q₂ ∣ p₁)
    (hj_z : Nat.Coprime j (q₂ / Nat.gcd p₁ q₂)) :
    Set.Infinite (Set.range (fun n : ℕ ↦
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((j : ℝ) / (q₁ : ℝ)))) := by
  have h := betaComp_rat_orbit_denom_blowup (t₀ := (j : ℤ)) (s₀ := q₁)
    hq₁ hq₂ hcop₂ hndvd (Int.natCast_nonneg j) hq₁ (by simpa using hj_z)
  dsimp only at h
  simpa only [Int.cast_natCast] using h.2.2.2.2

/-- **Counterexample to the prose remark following Lemma 4.1 (finite orbit of $j / q_1$)**:
for $\beta_1 = 3/2$ ($p_1 = 3, q_1 = 2, d = 1, j = 1$) and $\beta_2 = 4/3$ ($p_2 = 4, q_2 = 3$),
we have $j = 1 \ne 3k$ for every $k \in \mathbb{N}$, yet
$T_{\frac{3}{2} \circ \frac{4}{3}}(1/2) = 0$ and the forward orbit
$O_{T_{\frac{3}{2} \circ \frac{4}{3}}}(1/2) = \{1/2, 0\}$ is finite. -/
theorem counterexample_remark_after_lemma41_finite_orbit :
    (∀ k : ℕ, 1 ≠ k * 3) ∧
      betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3) (1 / 2) = 0 ∧
      Set.Finite (Set.range (fun n : ℕ ↦
        (betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3))^[n] (1 / 2))) := by
  have hndvd : ∀ k : ℕ, 1 ≠ k * 3 := fun k ↦ by omega
  have hhalf : betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3) (1 / 2) = 0 := by
    rw [betaComp_apply, betaMap_apply, betaMap_apply, Int.fract, Int.fract]
    have hf1 : ⌊(4 : ℝ) / 3 * (1 / 2)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf1, Int.cast_zero, sub_zero]
    have hf2 : ⌊(3 : ℝ) / 2 * ((4 : ℝ) / 3 * (1 / 2))⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf2, Int.cast_one]
    norm_num
  have hzero : betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3) 0 = 0 := by
    rw [betaComp_apply, betaMap_zero, betaMap_zero]
  have horb : Set.range (fun n : ℕ ↦
      (betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3))^[n] (1 / 2)) ⊆ ({1 / 2, 0} : Set ℝ) := by
    refine Set.range_subset_iff.mpr fun n ↦ ?_
    induction n with
    | zero => exact Set.mem_insert _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ih
      rcases ih with h | h
      · rw [h, hhalf]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · rw [h, hzero]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact ⟨hndvd, hhalf,
    (Set.Finite.insert (1 / 2 : ℝ) (Set.finite_singleton (0 : ℝ))).subset horb⟩

/-- **Counterexample to the prose remark following Lemma 4.1 ($\beta_1 = 7/4, \beta_2 = 5/3$)**:
contrary to the claim in Section 4 that $T_{\frac{7}{4} \circ \frac{5}{3}}(3/4) = 0$, we have
$T_{7/4}(1) = 3/4$, $T_{\frac{7}{4} \circ \frac{5}{3}}(3/4) = 7/16 \ne 0$, and the forward orbit
$O_{T_{\frac{7}{4} \circ \frac{5}{3}}}(3/4)$ is infinite. -/
theorem counterexample_remark_after_lemma41_seven_fourths :
    betaMap ((7 : ℝ) / 4) 1 = 3 / 4 ∧
      betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3) (3 / 4) = 7 / 16 ∧
      betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3) (3 / 4) ≠ 0 ∧
      Set.Infinite (Set.range (fun n : ℕ ↦
        (betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3))^[n] (3 / 4))) := by
  have hmap : betaMap ((7 : ℝ) / 4) 1 = 3 / 4 := by
    rw [betaMap_apply, Int.fract]
    have hf : ⌊(7 : ℝ) / 4 * 1⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf, Int.cast_one]
    norm_num
  have hcomp : betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3) (3 / 4) = 7 / 16 := by
    rw [betaComp_apply, betaMap_apply, betaMap_apply, Int.fract, Int.fract]
    have hf1 : ⌊(5 : ℝ) / 3 * (3 / 4)⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf1, Int.cast_one]
    have hf2 : ⌊(7 : ℝ) / 4 * ((5 : ℝ) / 3 * (3 / 4) - 1)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf2, Int.cast_zero]
    norm_num
  have hne : betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3) (3 / 4) ≠ 0 := by
    rw [hcomp]
    norm_num
  have hblow := betaComp_rat_orbit_denom_blowup
    (p₁ := 7) (q₁ := 4) (p₂ := 5) (q₂ := 3) (s₀ := 16) (t₀ := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only at hblow
  have hinf_shift : Set.Infinite (Set.range (fun n : ℕ ↦
      (betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3))^[n] (7 / 16))) := by
    have h := hblow.2.2.2.2
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hsub : Set.range (fun n : ℕ ↦
      (betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3))^[n] (7 / 16)) ⊆
      Set.range (fun n : ℕ ↦
        (betaComp ((7 : ℝ) / 4) ((5 : ℝ) / 3))^[n] (3 / 4)) := by
    rintro x ⟨n, rfl⟩
    refine ⟨n + 1, ?_⟩
    dsimp only
    rw [Function.iterate_succ_apply, hcomp]
  exact ⟨hmap, hcomp, hne, hinf_shift.mono hsub⟩

/-! ### Finite Discontinuity Orbits Under Cross-Divisibility (Lemma 4.2) -/

private lemma betaComp_rat_orbit_finite_of_dvd_aux {p₁ q₁ p₂ q₂ k₁ k₂ : ℕ} {a₀ : ℤ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hp₁ : p₁ = k₁ * q₂) (hp₂ : p₂ = k₂ * q₁) (ha₀ : 0 ≤ a₀) :
    Set.Finite (Set.range (fun n : ℕ ↦
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((a₀ : ℝ) / (q₁ : ℝ)))) := by
  have hq₁_real : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_real : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hstep_denom : ∀ a : ℤ, 0 ≤ a → ∃ b : ℕ, b < q₁ ∧
      betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)) ((a : ℝ) / (q₁ : ℝ)) =
        (b : ℝ) / (q₁ : ℝ) := by
    intro a ha
    have hx_nn : 0 ≤ (a : ℝ) / (q₁ : ℝ) := div_nonneg (by exact_mod_cast ha) hq₁_real.le
    obtain ⟨k, l, hstep⟩ := betaComp_eq_linear_sub
      (β₁ := (p₁ : ℝ) / (q₁ : ℝ)) (β₂ := (p₂ : ℝ) / (q₂ : ℝ)) (by positivity) (by positivity) hx_nn
    let u : ℤ := (k₁ : ℤ) * (k₂ : ℤ) * a - ((k : ℤ) * (k₁ : ℤ) * (q₂ : ℤ) + (l : ℤ) * (q₁ : ℤ))
    have hval : betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)) ((a : ℝ) / (q₁ : ℝ)) =
        (u : ℝ) / (q₁ : ℝ) := by
      rw [hstep]
      have hp₁_real : (p₁ : ℝ) = (k₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hp₁
      have hp₂_real : (p₂ : ℝ) = (k₂ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hp₂
      dsimp only [u]
      rw [hp₁_real, hp₂_real]
      push_cast
      field_simp [hq₁_real.ne', hq₂_real.ne']
    have hmem := betaComp_mem_Ico ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)) ((a : ℝ) / (q₁ : ℝ))
    rw [hval] at hmem
    have hu_nn : 0 ≤ u := by
      have hnum_nn : 0 ≤ (u : ℝ) := by
        by_contra hlt; push Not at hlt
        have : (u : ℝ) / (q₁ : ℝ) < 0 := div_neg_of_neg_of_pos hlt hq₁_real
        linarith [hmem.1]
      exact_mod_cast hnum_nn
    have hu_lt : u < (q₁ : ℤ) := by
      have h1 : (u : ℝ) < (q₁ : ℝ) := (div_lt_one hq₁_real).mp hmem.2
      exact_mod_cast h1
    refine ⟨u.toNat, by omega, ?_⟩
    rw [hval]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hu_nn).symm
  have hsucc_mem : ∀ m : ℕ, ∃ b : ℕ, b < q₁ ∧
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[m + 1] ((a₀ : ℝ) / (q₁ : ℝ)) =
        (b : ℝ) / (q₁ : ℝ) := by
    intro m; induction m with
    | zero =>
      rw [Function.iterate_one]
      exact hstep_denom a₀ ha₀
    | succ m ih =>
      obtain ⟨b, _, hb_eq⟩ := ih
      rw [Function.iterate_succ_apply', hb_eq]
      exact hstep_denom (b : ℤ) (Int.natCast_nonneg b)
  let S : Set ℝ := insert ((a₀ : ℝ) / (q₁ : ℝ))
    ↑((Finset.range q₁).image (fun b : ℕ ↦ (b : ℝ) / (q₁ : ℝ)))
  refine Set.Finite.subset (s := S) (Set.Finite.insert _ (Finset.finite_toSet _)) ?_
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact Set.mem_insert _ _
  | succ m =>
    obtain ⟨b, hb_lt, hb_eq⟩ := hsucc_mem m
    refine Set.mem_insert_of_mem _ ?_
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨b, hb_lt, hb_eq.symm⟩

/-- **Lemma 4.2 (general rational orbit with denominator $q_1$)**:
let $\beta_1 = p_1 / q_1$ and $\beta_2 = p_2 / q_2$ where $p_1 = k_1 q_2$ and $p_2 = k_2 q_1$ for
some $k_1, k_2 \in \mathbb{N}$. For every $a_0 \in \mathbb{N}$, the forward orbit
$O_{T_{\beta_1\circ\beta_2}}(a_0 / q_1)$ is finite. -/
theorem betaComp_rat_orbit_finite_of_cross_dvd_of_nat {p₁ q₁ p₂ q₂ k₁ k₂ : ℕ} (a₀ : ℕ)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hp₁ : p₁ = k₁ * q₂) (hp₂ : p₂ = k₂ * q₁) :
    Set.Finite (Set.range (fun n : ℕ ↦
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((a₀ : ℝ) / (q₁ : ℝ)))) := by
  have h := betaComp_rat_orbit_finite_of_dvd_aux hq₁ hq₂ hp₁ hp₂ (Int.natCast_nonneg a₀)
  rwa [Int.cast_natCast] at h

/-- **Lemma 4.2**:
let $\beta_1 = p_1 / q_1$ and $\beta_2 = p_2 / q_2$ where $p_1 = k_1 q_2$ and $p_2 = k_2 q_1$ for
some $k_1, k_2 \in \mathbb{N}$. Write $p_1 = d_1 q_1 + j_1$ and $p_2 = d_2 q_2 + j_2$. Then all four
discontinuity forward orbits $O_{T_{\beta_1\circ\beta_2}}(1)$, $O_{T_{\beta_2\circ\beta_1}}(1)$,
$O_{T_{\beta_1\circ\beta_2}}(j_1/q_1)$, and $O_{T_{\beta_2\circ\beta_1}}(j_2/q_2)$ are finite. -/
theorem betaComp_rat_orbit_finite_of_cross_dvd {p₁ q₁ p₂ q₂ k₁ k₂ d₁ j₁ d₂ j₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hp₁ : p₁ = k₁ * q₂) (hp₂ : p₂ = k₂ * q₁)
    (hp₁_div : p₁ = d₁ * q₁ + j₁) (hp₂_div : p₂ = d₂ * q₂ + j₂) :
    Set.Finite (Set.range (fun n : ℕ ↦
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] 1)) ∧
    Set.Finite (Set.range (fun n : ℕ ↦
      (betaComp ((p₂ : ℝ) / (q₂ : ℝ)) ((p₁ : ℝ) / (q₁ : ℝ)))^[n] 1)) ∧
    Set.Finite (Set.range (fun n : ℕ ↦
      (betaComp ((p₁ : ℝ) / (q₁ : ℝ)) ((p₂ : ℝ) / (q₂ : ℝ)))^[n] ((j₁ : ℝ) / (q₁ : ℝ)))) ∧
    Set.Finite (Set.range (fun n : ℕ ↦
      (betaComp ((p₂ : ℝ) / (q₂ : ℝ)) ((p₁ : ℝ) / (q₁ : ℝ)))^[n] ((j₂ : ℝ) / (q₂ : ℝ)))) := by
  have hq₁_real : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_real : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have h1_q₁ : (q₁ : ℝ) / (q₁ : ℝ) = 1 := div_self hq₁_real.ne'
  have h1_q₂ : (q₂ : ℝ) / (q₂ : ℝ) = 1 := div_self hq₂_real.ne'
  have hj₁ : p₁ - d₁ * q₁ = j₁ := by rw [hp₁_div, Nat.add_sub_cancel_left]
  have hj₂ : p₂ - d₂ * q₂ = j₂ := by rw [hp₂_div, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := betaComp_rat_orbit_finite_of_cross_dvd_of_nat q₁ hq₁ hq₂ hp₁ hp₂
    rwa [h1_q₁] at h
  · have h := betaComp_rat_orbit_finite_of_cross_dvd_of_nat q₂ hq₂ hq₁ hp₂ hp₁
    rwa [h1_q₂] at h
  · rw [← hj₁]
    exact betaComp_rat_orbit_finite_of_cross_dvd_of_nat (p₁ - d₁ * q₁) hq₁ hq₂ hp₁ hp₂
  · rw [← hj₂]
    exact betaComp_rat_orbit_finite_of_cross_dvd_of_nat (p₂ - d₂ * q₂) hq₂ hq₁ hp₂ hp₁

end Papers.arxiv_2603_12877
